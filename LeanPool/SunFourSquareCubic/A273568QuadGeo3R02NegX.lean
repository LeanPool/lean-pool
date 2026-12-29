/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R02Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R02.NegX
/-- Packed bitset 0 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask0 : Nat := sunMask% [
  "fffffffff4f5f0f081faf3e3f220aff0f091f00081f3d191f222fbf00f81f444c7ffffffff8c9bf04881ff",
  "fffff410c1f04g22/1f8c12af3e30228cfcf44d50021c10280cf0140f18888c90000c35df5d5cf88c95664",
  "c5f272ff1511d1004fc3g12/66fefff3f3b3aaf3e3f2aaafa322b3ffffff62a2a32222f32322a3a236a3g1",
  "2/32f2f3f622ff26f2a3e66fe7g13/6f4f7f8f88baaffe38a2f9fc00893f00083a28087f111f3f80183800",
  "4f3d5f5dfff8c8bg12/84008f804f8g13/4ef4fdfff2f12af3f30fa0ffbaaff34cc4f52af0ffffffff0c88",
  "f1f880f35dfff58f88f98880f1faaaff0c8cf388cffbg12/d7f5f7f1f1933bf3f3f7f7df9111935555f757",
  "9193111ff311f193911193f5f5f7bfb99b115193f3f3fff51193f15f93g12/46f4fdfff88f2af3f3032f8f",
  "8a989902018ff280810208f10200814f44c757f5f58f8889021083f262ff060081024ff3g132/3bfff3fff",
  "ffff80fb91c0fa14ecff54c4ff72a3fa70fffe3ffffff8f8fa9080fa1ff7fff0c0fa18a4ff3g19/4f0f12e",
  "f3e3076f8f8c10b11400810788812ef2f30420a1fffffff7f7f78ff88904f281fefaff040081355f93g12/",
  "46f4f5f1f4952bf7f7aaac9f88049df23eb7ffffff88fcfd010f9500149777f7f78f8c9d000495f226g26/",
  "5ff4fffff091bff3ff1fa8bfdfd4d55f81959f8999ff82f13ff2b35ff4df5ffdf59fa899ffa2f3ffb3ff1f",
  "8091ffcf93g12/defffdfaff99abfffbffffff8a8ff98a9f99ffffff8a8ff98a8fd98a8ffbdffffd8f8f9b",
  "9a8f99faafff8eaff99adf9g121/4ff4f5fff4a5aafff70fa4afc444fd0044a50284a5ffffff010ca50004",
  "a75df5f7ff8cad0006a5ffffff0484f520ffa7g12/47f5fff2f1812affe303218f931191f2859146c5c502",
  "03f1ffffff021187f7f5df8ff989020185f223fff60181024f83g12/46f4f7f0f09f2af3e726a08fffffff",
  "00808766e6f70082f788888fffffff55f5d78ff88f80c087faag27/4ffff5ffff892fffe71f3f9f9f0f91f",
  "f0f810fcf811f1ff14f1f811f0f83g12/af0ff5ff2fffff4ff50f4f83g19/6f7e5ffffffc6f4cfcefcddf6",
  "f4d5f6f4c566f7f746f4d566f4c757fdd5cffccdeefefff6fffffff4c546ffc7g12/47f5f5g12/13219fe7",
  "67ff11519f03f1890101f11111d101f5a3d5f5f5cfcb89ff2fa3f767ff151193014f83g12/66fff5f0f081",
  "aaf3e302a8cf80ffb10080814a9fa10080ffffffff208483f5f5d58f888900f081faa2ff04818111df93g1",
  "2/cffcfdf4fccf6ef7e77775dfccccfdffffff66c4c5ceccfd4444c5ffffffddffddfffffff4f6c5f7f7ff",
  "5555d5666ff7g17/df8f889bafbefaabc8fa88899a8888faa888fb988f9af8f89aaeaabfdfdddafbaaba88",
  "c89feeeffac8889eccfcg14/7fffff3f7abfaf7eff236aff4f4fdfa9da9f294a9f014fbf014a9f214abf5f",
  "dfdff9ca9f094abf276fff595f9f8dfabg12/dffdfdf5f5d57ffff777ffffd5f5d5dffddd57f5d5f5fdf5d",
  "5f5d5ffffff5ffdd5ffffff55ffd5fffffffff5d555fff7g12/4ef4fdf0f3892af3eb6222bfa222bb0f108",
  "9028f990000fbf0008911199bffffff8f888d0f0089f222ff058089004f8bg12/4ff4f5ffffff2bf3f3477",
  "4efa32abb2322afffffff1111f10100a121f0a377f7f78f88affffffff322fffd00f1414ff3g121/ef4f5f",
  "8f081fbffebfa208ff93991f820c3faa081f930f3f82081ffb193fffdddffa88bf8a889faa2fffc2091fa6",
  "fc3g13/efefff2feaf2afbe3abaaafb22abfffffff22aaa3226af33b3bbf223aab77fff7bfbbbbfffffff2",
  "2fffffffff337ff3ffffff"]

/-- Packed bitset 1 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask1 : Nat := sunMask% [
  "fffffffff4f5f0f081faf3e3f2208ff0f091f00081f39191f222f3f00f81f444c7ffffffff8899f00081ff",
  "fffff41081f04ff3g19/0f0c12af3e30220cfcf44d50001c10280cf0000f18888c90000c355f5d58f88c94",
  "444c5f232ff1511d1004fc3g12/66f6fff3f3b32af3e3f222afa222b3ffffff22a2a32222f32222a32232a",
  "3g12/22f2f3f222ff26f2a3666fe7g13/6f4f7f8f88baaffe3822f9f800093f000838280839111f3f00183",
  "8000f3d5f5d7ff888bg12/84008f804f8g13/4ef4f5fff0f12af3f30fa0ffaaaff34cc4f50af0ffffffff0",
  "880f1f880f35dfff58f88f90880f1faa2ff0c80f188cffbg12/57f5f7f1f1933bf3f3f7f5df9111935555f",
  "7139193111ff311f193111193f5f5f79f999b111193f3f3fff51193f15f93g12/46f4f5faf88f2af3f3022",
  "f8f8a889902018ff280810200f10200814f44c757f5d58f8889021081f222ff060081024ff3g132/3bfff3",
  "fffffff80fb1080fa14ecff54c4ff52a3fa30fffa3ffffff8f8fa9080fa1ff7fff0c0fa1084ff3g19/4f0f",
  "12ef3e3062f8f84109104008106808126f2f3040081fffffff7f7f78ff88904f081fefaff040081155f93g",
  "12/46f4f5f0f4952af7f78aac9f800495f236b7ffffff88fcfd000f9500149777f7f78f8c9d000495f226g",
  "26/5ff4fffff0913ff3ff1fa09fdfd4d51f81919f8999ff80f13ff2b35ff4df5ff5f59f8899ffa2f3ffb3f",
  "f1f8091ffcf93g12/cefffdfaff99aafffbffffff8a8ff98a9f99ffffff8a8ff98a8f998a8ffbdffffd8f8",
  "f998a8f99faafff8e8ff98adf9g121/4ff4f5fff4a52afff70f24afc444f50004a50284a5ffffff0004a50",
  "004a755f5f5ff8cad0004a5ffffff0404f500ffa7g12/46f5fff2f1812af3e302218f931191f2019146c5c",
  "50201f1ffffff021183f7f5df8ff989020181f223fff60181024f83g12/46f4f7f0f09f2af3e702a08ffff",
  "fff00808766e6f70080f788888fffffff55f5d78ff88f008087faag27/4ffff5ffff812fffe31f3f9f8f0f",
  "91ff0f810f8f811f1ff10f1f810f0f83g12/0f0ff1ff2fffff4ff50f4f83g19/6f5c5ffffff46f4cfcefcd",
  "df6f4d5f6f4c566f7f746f4d546f4c757f5d5cffccdeefefff6fffffff4c546ffc7g12/47f5f5g12/03219",
  "fe767ff11119f03f1810101f111119101f18355f5f58f8989ff2fa3f767ff151191014f83g12/46fff5f0f",
  "0812af3e302a08f80ff91008081029f810080ffffffff00808355f5d58f888900f081f2a2ff04818111df9",
  "3g12/cefcfdf4f4cf6ef7e75775dfccccfdffffff46c4c5ccccfd4444c5ffffffddffddfffffff4f4c5f7f",
  "7ff5555d5666ff7g15/dfdf8f889aafbefaaa88fa88899a8888faa888fa888f9af8f89aaaaabfdfdddafba",
  "aba88889feeeffac8889eccfcg14/7fffff2f7abfaf7eff234aff4f4fdf89da9f294a9f014f9f014a9f014",
  "abf5f5fdff9ca9f014a9f236fff515f9f8dfabg12/dffdfdf5f5d57ffff777ffffd5f5d5ddfddd57f5d5f5",
  "f5f555f5d5ffffff5ff5d5ffffff55ffd5fff7fffff5d555ffd7g12/46f4fdf0f1892af3eb2222bfa222bb",
  "0f1089028f990000f9f0008911119bffffff8f88890f0089f222ff040089004f8bg12/4ff4f5ffffff2bf3",
  "f34764efa322b32322afffffff1111f10100a101f0a377f7f78f88affffffff322fff500b1014ff3g121/e",
  "f4f5f8f081faffe3fa208ff93191f82081faa081f830f1f82081ff3193fffdddffa889f8a889fa22fffc20",
  "91f86f83g13/efefff2faaf2afbe3aaaaafa22abfffffff22aaa3222af3333bbf223aa377fff7bfbbbbfff",
  "ffff22fffffffff337ff3ffffff"]

/-- Packed bitset 2 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask2 : Nat := sunMask% [
  "g19/bg15/7fffffffbfff7fffffffd7fffff5g11/dg23/7g44/7f77ffff7g18/7ffffffff7fffffff7fff7",
  "f77ffff7g32/b3fffffffbffbg24/bf7fffff37ff3g13/3fff3g10/bfff7ff7g22/bbfbfffffbffbffffff",
  "ffbfffbfbffbg18/bfdg23/dffbfffffbg62/ddffffffff3fdfff5fffffdfffffbfbg15/bg23/3fbg15/7f",
  "7fff7fffff3fffffbf5fffff3fff3g13/bfffbfbg15/bg245/7g14/7ffffffff7ffdfffff7g17/dfffffff",
  "f1ff7fffffdfffff7g26/3fffffff7g11/77ff3f7g12/7g22/7g18/7ffbg23/7fffff7g29/dffffffff5ff",
  "ffffff7fffffffdfffdf77g37/bbg10/bg17/bbfffff9g17/dg11/bg10/bg50/bg12/dffdffdfffffdg194",
  "/7fffff7g17/7g35/7g29/7ffffbffffff7fffff3fffff7g35/5g17/7g29/7g13/7fffff7fff7ffdffffdd",
  "g10/dfff7fffffff7fff7g40/bg11/bfffffffff7ffbg11/bg29/5ff7g13/bg44/7fffff7g11/7g15/dg13",
  "/7g60/7g17/7g14/dffdffdffffffff7fffffdfffff7g140/7f7g29/7g11/dfffdg13/7fffff5g143/bfff",
  "ff7g11/bfffbg11/bf5fffff3fffbfdfffdffdffff1g11/5dg38/7f7g17/7fff7fffffdg17/5g182/7g11/",
  "dg23/dg11/7g148/bg17/bfffbfbfffbfffffbg11/bg13/bfffbfbg15/bg53/3fffffbg54/"]

/-- Packed bitset 3 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask3 : Nat := sunMask% [
  "g19/bg23/bg18/dg178/bffbg50/bg44/bffbfffffbffbffffffffbfffbfbffbg44/dffbfffffbg62/dg11",
  "/dfffdg11/bg17/bg59/bfdfffffffffbg13/bfffbg17/bg272/dg32/bg65/bg59/bg130/bg11/bg17/bff",
  "ffff9g17/dg11/bg61/bg12/dffdffdfffffdg302/bg116/dffffddg67/bg11/bg12/bg11/bg125/dg319/",
  "dfffdg19/dg161/bfffbg11/bg11/bfdfffdfffffff9g11/dg69/dg17/dg194/dg184/bg23/bfffffffffb",
  "g25/bfffbg17/bg59/bg54/"]

/-- Packed bitset 4 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask4 : Nat := sunMask% [
  "g19/bg23/bg11/dffffff5g170/7g10/bg26/7fffff77ff7g13/3fff7g10/bffffff7g169/ddffffffff3f",
  "dfff5g29/bg23/3fbg27/3fffffbf5fffff7fff3g13/bfffbg17/bg245/7g23/7ffdg32/dffffffffdg32/",
  "bfffffff7g11/7fff3g59/bg85/dg44/bg11/bg18/bfffffdg17/dg11/bg61/bg12/dffdffdfffffdg194/",
  "7fffff7g53/7g29/7ffffbffffff7g11/7g35/5g67/7ffffffdffffddg10/dg11/7g44/bg11/bg12/bg11/",
  "bg29/5g61/7fffff7g27/dg107/dg167/7f7g29/7g11/dfffdg19/5g165/bg11/bg11/bfffffdg20/dg38/",
  "7f7g17/7fff7fffffdg17/5g194/dg212/bfffffbg29/bg17/bg53/bfffffbg54/"]

/-- Packed bitset 5 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask5 : Nat := sunMask% [
  "g19/bg23/bg18/5g169/b7g37/7fffff77ff7g13/3g21/7g22/bffbfffffbffbffffffffbfffbfbffbg44/",
  "dffbfffffbg62/ddffffffffbfdfffdg13/bg39/7g35/bf5fffff7fff3g13/bfffbfbg15/bg245/7g59/dg",
  "41/7fffffff7g11/7fff7g37/7g21/bg130/bg11/bg17/bffffff9g17/dg11/bg74/dffdffdfffffdg284/",
  "7ffffbffffff7fffff3g89/7g13/7fffff7ffffffdg20/7fffffff7fff7g40/bg11/bg12/bg11/bg29/5ff",
  "7g13/bg44/7fffff7g27/dg13/7g261/7f7g29/7g15/dg19/5g143/bfffff7g11/bfffbg11/bfffffff7ff",
  "fbfdfffdg19/5g39/7g19/7fffffffffdg17/5g194/dg35/7g148/bg17/bfffffbfffffffffbg25/bfffff",
  "bg15/bg59/bg54/"]

/-- Packed bitset 6 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask6 : Nat := sunMask% [
  "g19/bg23/bg189/bg10/bg24/bg11/bg28/bg30/bfbg17/bfffffbg21/bg143/bg23/bfbg27/bfffffbfff",
  "ffffbfffbg35/bg347/bg23/bg59/bg131/bg10/bg116/bg314/bg215/bg24/bg635/bg11/bg11/bg515/b",
  "fbfffbfffffbg11/bg89/bfffffbg54/"]

/-- Packed bitset 7 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask7 : Nat := sunMask% [
  "g13/9fff9fbfffffb3fbfffffffff3fbbfbfffffb3ffffdffffff5g11/9fbbf95g11/bffbf9g131/3fff3f",
  "bfffbf3bfbfff7ff7fffffffbfffb777g10/33fb3g24/77ffb3g21/dg16/7fffff7ff7ff55fffffff7ff55",
  "ffffddffdf5df7dffdg22/d5g20/dff5fffff7ff7bf7ff7ff7ffffffffddd5fd7bg10/dd9dfffbb5f35dff",
  "f5ff9df9g12/7f9df3d9g16/d7fffff1fff3fbg15/7f5ffff77fff3ffffffddffbfd3ffb3g10/bb71g11/7",
  "ffb3f3g17/7g10/7bfff3733g10/31ffffbbffbf33fffff9fff7f7ff7ffffffff9ff9735g10/79ff1g138/",
  "7bfff3ffffffff7fffdf3fb97ffff75ddfffffbfff5g11/df9fbdff1fffffffff7ddfb9g25/7f5f5fff7fb",
  "ff7fbfff77fff75fb9ffbffbffffffffbfbg12/7fff9b9f7f7fffffffff791b1g18/dffffffff5f57ff7f7",
  "fbbfbffffffff33fbfffffffddfdffdf9fff5b57b7g10/bf7115g32/dg17/7fbfbfffffffdfbfbdfffffff",
  "fdfffffffbf5fffff5ffff5dfbfbbg12/7fdff5g18/dg12/bfffbg12/dbbff9ffffffdbbfffdffffffbfff",
  "bdffffdffbfffffbg14/ddbg124/dffdfffff5fffbffff7ff7g10/dfff73bfffffffffdf9dff5b95fffff5",
  "fffffdff7397ffffffff7ff7ff77g131/3fffffbfff7ffbfbffffffffb9ffff7fff7fb9fffff9fbg12/7ff",
  "ffbff3g34/dg10/b7fffff7g13/1ffb7ffff7ffffffdfffff5f9g17/5g14/7dg24/7f7fdfffffff7f7ffff",
  "fffff7f5fdf7ffff7ff7ffdffffff7f5ff5ffdfdg24/57g16/dg17/7f3fffff7fffdfffff7ffffb5f3fffd",
  "fbfff5ffff7dffff5dffffdff3fffffffff7fbff3dg26/bfbfbf3f3fbfffffffff7fbb3bf7bbff37ff7fff",
  "ffffffbbfbbfff7f7ffbbbb7bf7g10/bfb37bg31/7f7f777g15/7g11/dg11/dg23/5f7f5f7g23/dfffdfff",
  "ffffbbfbffffffffbbfbffbbffff9bdffff9fbffbfbbbfdfdfdfffffff99dfffffffffdffb9fdg25/7ffff",
  "f7g16/ddfdfffffffff7ffff9dbfffffbbfffdfdfffffffff5g10/d5fdg18/dffdfffdfdfd7ffff777ffff",
  "fff7f7dffdfd77fff7f5fdg14/5ffdf5ffffff75g16/55g16/dffdfff3f3f9ffffff7337bfff77ffdf13b9",
  "7bfffb51f5ffffffff5359bbffffffdf9fbf7f15ffffffff7591b9d9g16/dff7g11/3g10/7fffff33bffff",
  "fffdff7ffff9fbffff7fffff7ffdfbbbg154/bg10/bfbg29/bfffbbbg12/bffbg11/bbbbg25/7fffffffbf",
  "bfffbg14/77fffbg12/7ffbfbfffffffffbfbg18/77g10/"]

/-- Packed bitset 8 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask8 : Nat := sunMask% [
  "g13/9fffffbfffffb7fbg14/bg11/dffffff5g11/dffff9g17/9g135/bfbffffffffbg32/77ff3g28/bg76",
  "/dfffffdg53/7fffff7fffff7g15/bg11/ddffffff5f3fdfff5fffdfdg19/9g23/bfffbfbg17/7ffffffff",
  "f3fffffffdfffff7fff3g13/1g14/bff7g249/7ffffffff7fffff7ffbfffff7ffdg23/dg17/dg30/dg17/7",
  "fff7fffbg35/dg15/7g29/dfffffff7g38/5g16/dfdg54/bg42/dg73/bfffbg23/bg31/bg133/7g11/7g15",
  "/3g19/7g15/3f7g11/7fff7g131/7fffffffff7ffffbg14/7fff7ffdfffffdg14/7fffffff7g66/7g84/7g",
  "21/7f7fff7g17/7f5g70/7fffff7g14/bg23/dfffffdg159/7f7f7f7g15/7g11/dg11/dg23/df7fff7g23/",
  "dg29/bg23/dfdfdfffffffbfdg41/7g49/bfffdg23/5g37/7f7g21/7f7g21/7fffffff5g17/dg72/ddg17/",
  "dg15/dg289/bg29/bg35/bg25/bg15/bfbg31/7g10/"]

/-- Packed bitset 9 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask9 : Nat := sunMask% [
  "g13/9fffffbfffffbg17/bfffffbfffffdg18/dffff9dg16/9g131/3fffbfbg27/bg13/77fbbg24/7fffbg",
  "76/dffdffdg23/5g33/bg35/ddffffffff3ddfffdffdffdg14/dff3f9g136/7ffff7777g20/bfbg12/7ff7",
  "g11/d737g11/dff1g143/bg24/dg23/dffffdg16/bg60/bg10/bg12/7fffffdfff7g11/3b3g35/7g24/dff",
  "fffffdfffff5g17/5g51/7g25/dfffffffbg12/dg18/7fdffdg35/bg42/dffffdg24/dg134/7fffbffff7f",
  "f7g15/bg19/7fffff7ffffffff73f7ffffffff7ff7ff77g131/3fffffffff7g25/bdfffffdg14/7g53/b7f",
  "ffff7g37/dg17/5g14/7dg24/7g11/7g22/7g12/7fdff5g29/57g57/bdg22/ddffffdg18/dg26/bfbfbfff",
  "3g19/bg25/7f7ffffff7bf7g14/7bg35/777g27/dg11/dg23/df7fdf7g53/bg12/dfbfffffbbfdfdffffff",
  "fffbddg84/bfffffbg28/dfdg30/7fffff7g24/dg16/5ffdffffffff75g16/ddg23/3f3fbffffff73g17/b",
  "fffbfbg11/77bbbg14/77ffffffff7ff3bbfbg58/dfffffffdfbg172/bg42/bffffbbg28/bfbg25/7fffff",
  "ffffbg23/bg15/bg44/"]

/-- Packed bitset 10 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask10 : Nat := sunMask% [
  "g13/9fffffbfffffbbg16/bffffff7ffffdffffff5g16/9dg16/dg137/bg30/7g10/73fb7g28/bg76/dfff",
  "ffdg23/dg23/5fffff7fffbg35/d9fffffb5f3fdfff5g25/9g23/7fffffbg23/7g11/dfffff7ffb3g13/1g",
  "14/bg252/7g23/7g86/7g17/bffbffffffffbg68/dfffff7g25/dg12/5ff7g13/75g98/dg55/bg77/bg133",
  "/7g11/7g15/7g19/7g15/7f7g147/3fffffffff7g19/7fff7fbdfffff9g14/7fffffff3g75/7g14/bg17/5",
  "g40/7f7fdfffffff7f7g15/7g17/7f5fffffffdg277/7f7g15/7g23/dg23/dg42/bg16/bbfffffbg16/dfd",
  "fdfffffff99dg82/bfffffffbffffdfdfffffffffdg11/dg23/dfffffffdfffff7f7g17/7fff7f5g19/df5",
  "fffffff5g17/dg23/bfbf9fffffffbbg16/bfffbf9g12/d9bbg14/bdg10/bbbg22/7g53/7fffff7g172/bg",
  "35/bbbg15/bg12/bbg56/7fffbg15/bfbg42/"]

/-- Packed bitset 11 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask11 : Nat := sunMask% [
  "g13/9fffbfbffffff7fbg14/bfffffbfffffdffffff7g11/dfbbfd5g16/9g131/3fff3fbfffff7ffbg32/3",
  "7ff3g24/7fffbg39/7g23/d5ffffddffff7ffffffdg22/d5g465/bfffbg16/bbfffffffddg21/dfdffdg13",
  "/ddfbg26/7f5f7g19/7fff9fffffbg27/bb9g15/7bg30/7fff7f7g25/dfdg11/7g16/ddg50/7fffbffffff",
  "fdffffdg24/dffff5dfffbg13/7fdg51/dbfff9fffffffbg16/dg29/dbg137/bg23/bg17/bg17/7g17/7g1",
  "31/7g36/dfffffdg14/7g116/5g42/7g32/7ff7fffffffff7f7ff5g29/77g34/7f7fffffffffdg10/bg23/",
  "ddffffdg12/7fffffdg140/7f7f777g27/dg11/dg23/df7g27/dg14/bffffffffbffbffbfffff9fdffffdg",
  "10/dfdg10/ddg15/dg49/dfdg14/ddg11/dg22/ddg27/dfdg33/dfdg27/5g17/dg23/7f7fffffffff7g13/",
  "7fdg19/77g17/75fffffffffdfffffdg49/bbg31/dffbbg154/bg47/bg29/bg35/bfbfffbg19/bg15/bfbf",
  "ffffffffbg21/7g10/"]

/-- Packed bitset 12 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask12 : Nat := sunMask% [
  "g19/bfffff33fbg14/3ffffff7ffff5fffff55g16/15fbffffffff7bffffdg134/bffbg30/7ff7f7bff7f7",
  "3ff7g13/3ffffff3fffffffbffffff7g21/bbg11/bg17/bg12/bfffdfbfffdg23/dbfffffbg22/7fffbf7f",
  "fffbg28/d9ff3fd95f3fdfff5g13/bffffffbffff9fffbg25/bfbf7g26/3ff3f5fbf3f539f3f7fff7fffff",
  "ff179bbfffffff7f9bfffffbbg245/7ffffffff7g14/7fffff7ffbff7fffff3g16/bdffffffff9g30/9fdf",
  "ff3fff77fffff77g10/bffbffffffffbff3g19/7fffffffbg13/3g23/dfffff7ffffffff77g19/dfffffff",
  "d5ff7g13/555fdg40/bg11/bg17/bbfffff9fffffbg11/dg11/bg43/bg30/bff9ffbffdfffffbg16/b9ffb",
  "fffffbffffbg239/7f5fdfffff7f3bbfffffff7fffffff7fff7g14/91fff7g12/b1bfffbffff7d1fffbffb",
  "bg19/7f1fffbf3f7f7b3bg14/7fff7ffdfffff9bfffffffff7f5f7fffffff3d1fffbbg37/bffffff7ffffb",
  "g21/5ffdfffff1ff9g17/5ffdff7g13/bg20/7f7fdg25/7g13/7fffff5fff7fdfdg13/7fffffff5g251/7f",
  "7f7f7g15/7fff7fffffdf7f7f7g31/5f7fffffff7g19/dfffdfbfbffffbg16/bbfffffbff9g15/dfdfffff",
  "ff99db9g37/7f7bffbfffff3b7g25/bf5b7fdf7bffbf5fdfdfffffffff5bbff77fff5b5g31/dfffff7f7g1",
  "7/7fff7fffff5f5fff5fffffffffdf5fffffff5fffdfffffffff7fffdg25/bbdfffffffbbbbg14/bbfbfff",
  "fffbfddffdfd9dfbg14/b9b9fbbbffffbbbffdg33/7ff7g26/1fff7f1fffffffff7f7g14/37ffff95fffff",
  "ff3g129/dbdffffffffbbbg15/bfbbfffffbfffbf9ffbbfffffdfdffffffffbfbdffbbffffb9bffffffbg1",
  "9/7fffffffbg25/3fffff3fffffffffbfbf7fff7g36/"]

/-- Packed bitset 13 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask13 : Nat := sunMask% [
  "g26/7g16/bffffff7g11/5g169/bg33/7ffff7fffff73g16/7ffffffbg37/bg11/bg17/bg47/bfffffbg33",
  "/bg28/d9g10/dg17/bffffffbg34/bg30/7ffff5fffff73g28/7g264/7g23/bg76/77fffff7g23/bg22/7g",
  "60/7g29/5g61/bg11/bg17/bg117/bg29/bg388/7ffffffdg28/7ffffffbg37/bg11/bg21/7g35/7g13/bg",
  "356/7g17/7g11/7g35/5g59/bbg82/bfffff7bg34/7fffffdg23/5g41/7g17/7g35/7g222/3g155/bg17/b",
  "g17/bg23/bg129/"]

/-- Packed bitset 14 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask14 : Nat := sunMask% [
  "g19/bg23/3ffffff7ffffdfffff75g16/5dg16/dg137/bg30/7g10/73g16/7ffffff3fffffffbffffff7g6",
  "9/dfffffdg23/dg29/7fffbffffffbg28/d9ffffff5fbfdfff5g13/bg11/bg29/bg30/3ffff5fffff73ffb",
  "g13/dg14/bffffffbg245/7ffffffff7g23/bg35/bg41/7fffff77g10/bg11/bg30/bg37/dfffff7ffffff",
  "ff77g28/5g18/dg54/bg17/bbg79/bg30/bg35/bg10/bg239/7f7fffffffff7fbg15/7fff7g15/3g17/dg1",
  "1/9g27/7fffffbfff7ffffbg14/7fff7ffdg20/7fffffff7fffffbbg71/5g11/bg17/5fffff7g38/dg53/d",
  "g275/7f7f7g15/7fff7fffffff7f7g33/dfffffffff7g32/bg16/bbfffffbg18/dfdfffffffdddg82/bg24",
  "/dg10/bdg37/7g23/7g21/dfffffffffdg43/bbdfffffffbbfbg14/bffbg15/9dg17/dfffbbbffffbbbffd",
  "g79/7g16/37g143/dbfffffffffbbbg33/bbg22/bbfffff9bffffffbg53/bg23/7g36/"]

/-- Packed bitset 15 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask15 : Nat := sunMask% [
  "g61/75g16/7g155/bg41/77g16/7ffffff3fffffffbg140/bffffffbg28/d9g10/dg17/bg41/bg35/5ffff",
  "f57ffff7g26/bg261/7g23/bg83/7g23/bg83/7g28/d5g172/bg36/bg29/bfffffbg244/7g11/7g41/7g53",
  "/7fffffbfffff7ffbg38/7g11/7fffffbbg37/bg11/bg33/bg394/7g29/7g35/dg35/bffffffbg97/bffbf",
  "ffffbbg29/bfffffbg28/dbg317/3g250/7g53/7g40/"]

/-- Packed bitset 16 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask16 : Nat := sunMask% [
  "g19/bfffffb3fbg14/bg11/dffffff5g16/9g17/dg137/bg35/7fffff73ff7g13/3ffffffbfffffffbffff",
  "ff7g69/dfffffdg53/7g39/d9ffffff5f3fdfff5g13/bffffffbffffbfffbg25/bfbg33/5fbfff7fbf3g13",
  "/bfffbfffffffffbbfffffbbg245/7ffffffff7g14/7ffffffffbg26/dffffffffdg30/dfffffffff77fff",
  "ff77g22/bg30/bg13/bg29/7g29/dffffffff5g16/dfdfdg40/bg11/bg17/bbfffffdg17/dg11/bg77/9g2",
  "9/9ffbg10/bg241/5fffffff7fffbfffffff7g11/7g15/1g17/5g11/1g27/7f3fffff3f7ffb3bg14/7fff7",
  "ffdfffff9bg11/5f7fffffff7f7ffffbg37/bg11/bg54/dff7g13/bg22/7g27/7g13/7fffff5fffffdfdg1",
  "3/7fffffff5g251/7f7f7f7g15/7fff7fffffff7f7g33/5f7fffffff7g19/dg12/bg16/bbffffffff9g15/",
  "dfdfffffff9fdf9g39/7g37/bfff7fffffffbfffdfdfffffffffdfffff7fffff5g37/7f7g17/7fff7fffff",
  "dg17/5fffffff5fffdg13/dg144/7g30/7g11/7g16/37g154/bg17/bffbfffffbfffbffffbbg22/bbfffff",
  "bfffffffbg27/bg25/bfffffbfffffffffbfbg42/"]

/-- Packed bitset 17 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask17 : Nat := sunMask% [
  "g15/7f3fbf7f7g11/7fffffffbd7f1fbf7fbfddfffff77f7ffffffffdffbfdg12/77fff97g26/b7ffff7ff",
  "ffffff77f737f7fff7f7ff37f7fbffffff3777ff7ff7f7fffffbg12/3f77ffbffffbg23/3fbffffffffbg1",
  "9/33fffbbfffffb77ff3g24/7fffbg28/dfffbfff79fffbfd55ff7f9ffb3b3d5f7f1d5ffffddfff77ffbfd",
  "f5g20/bd5fbfff7g24/bfbffffff9ff9ffffffffddfffdbbf9ffffffff9ddfffffffffddfffdbff9f9g12/",
  "bffffff9fffbg21/3f3fbf3fff7ffffd5f5f7f5f5f757f1f331fffbffffffb3f7f3fffffffff9fbf5f5f7f",
  "ffffffff1fff5fffbg240/7bfff7fffffffd5fff3fffb37fdff57ddfffbg17/9fdg15/7d5g30/5f77fffff",
  "77ffffdfd5f737f9f157dbf1bff3fb9g17/bffbf97g11/7ff5bfbffffbg21/df77ff7f7fffdfffdddg15/d",
  "fdffffffff77f7g17/dg43/bffffff1fffbfdfdff75fffb59fdff9fffffdg12/5ffff5g66/dfdfffdbffbd",
  "ffffffbbdfffdfdfffffffffdfffffbg23/9bg133/7f7fffff73ff7bfff77ff3ff7bg13/bfffffbg17/7ff",
  "7f7ffffff3ff7ff7g26/7fffffff7bffbbffffff7fff7fffffff7bff3fbffffffbff3g11/bfbfff7f7ffff",
  "fffff3bfbffffbg21/3ffffffff3ff3bfffffff7ff3f77ff7f735d3ff9dddfffffffffdf5f79ff9g60/bff",
  "f5ff7fffffdffdfff3ffffbg11/bg17/7g12/bg26/7ffffffffdffdfffffdfff7f5fdfffdfd7ff7fffffdf",
  "fffffff5ffffdg24/57g34/1ff5ffff77ff5ff1ff5ff9f97ffbfbbg11/dff5f5dffbf9g12/7f71ff9f7ffb",
  "g21/3fffff3f75fffffdffff75ff3b37fffff7ff3ffffffff7ff7f3fff7f7fffbfb7ff7f7g12/7ffffbg21",
  "/dfffff7f7f7f7g23/dfffdfdfffffffffdfffdfffffff5f7f7fffffffdf7fff7g133/7fbfff7g17/dfdff",
  "d5f9fff7fbfffdfffffffbfffdfdg20/d5g29/dff7fffff77fffff7f7ffffffff77f7fff5fdg14/7g11/75",
  "g17/dg25/7ffffffff7ff7fff77fff5ff5fddfffff75d5ffffffff777g15/7ff5ffffffff7dffff557g45/",
  "bbfbbffffffff9dbff9dg16/9ffbg20/ddg133/bg21/bfffbfbfbfbfbfbfbfffffffffbfbg27/bfffbfffb",
  "g25/bg23/bfffbg12/73fffbg30/73fffbffffff"]

/-- Packed bitset 18 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask18 : Nat := sunMask% [
  "g19/bg23/bg189/bg10/bg24/bg40/bg32/bg17/bfffffbg107/bg57/bg23/bfbg27/bfffffbfffffffbg1",
  "5/bg286/bg108/bg11/bg47/bg131/bg10/bg18/bg97/bffbg419/bg107/bg24/bg215/bg23/bg23/bg83/",
  "bg299/bg310/bg216/bfbfffbfffffbg101/bg60/"]

/-- Packed bitset 19 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask19 : Nat := sunMask% [
  "g19/bg23/bfffbfbfffffdg21/bfdg17/9g28/7g13/7ff7bg11/3g17/7g10/bg12/3fffffbg28/3fbfffff",
  "fffbg32/7fff7g24/7fffbg37/dg12/dg11/dddffffdg10/dfdg21/dg43/dfffffffffdfffdfbg11/ddg10",
  "/dfffffffdf9g19/9g353/bg16/bfffbbfffffffddfffbg17/9fdg16/dg31/5f77fffff7ffffffff7f7b7f",
  "ff9ffffffbff7ffbg20/bf97g11/7ff5bfbg26/dff7ff7g27/dfdg11/7g17/dg54/bffffff7g109/bffbdf",
  "ffffffbdfffffdg40/bg135/7ffffffbfffbfffffffbfffbg49/bg140/3ffffffffbffbg11/7ff7ffffffd",
  "dfffbdddfffffffffdf5ff9ff9g155/7g32/7ff7g14/5g29/7g35/5ff5g11/9fffffffb7fffffbg14/5ffd",
  "ffffdg12/7fffff9g134/dfffff7f7f7f7g23/dfffdfdfffffffffdg11/dg11/df7g137/7fffff7g17/dfd",
  "fffffffff7fffffdg11/dg23/dg29/dg17/7g15/dfdg45/dg25/7ffffffff7ff7g11/7fdg19/77g15/7ff5",
  "ffffffff7dffff5dg46/bbfbbffffffff9ffffbdg16/9ffbg21/dg133/bg25/bg21/bg29/bg33/bg23/bff",
  "fbg13/3g34/7bg10/"]

/-- Packed bitset 20 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask20 : Nat := sunMask% [
  "g19/bg23/bfffffbfffffdffffff7g11/dffffdg17/9g135/3g10/bg32/77ff3g28/bg64/dg15/dfdg21/d",
  "g59/bg11/ddg10/dfffdfffdf9g19/bfffbg23/3fbfffff7fffffffff7f7fff7fffff3f3g11/3fff3g11/b",
  "f7g17/dfffbg245/7ffffffff7ffffffff3fffff7ffdg23/dg17/dg30/5f7fffffff7fffffff7fff7fff3g",
  "33/bf9g15/5fffffffbg21/dfffff7g29/dg11/7g17/dg43/bg10/bg42/dg73/bg11/bdfffffdg40/bg145",
  "/7g53/7g11/7g137/3g11/3bg10/7fffff7ffffdffffddg10/df5g161/7g21/7f7g95/7ffff77fffff7fff",
  "ffffbg23/dfffffdg15/1fffffffbg135/7f7f7f7g27/dg11/dg23/df7g137/7g49/bfffdg22/d5g47/7ff",
  "fffffff7fffff7fdg45/dg59/7g47/dg289/bg29/bfffffffbg53/bg17/bg42/"]

/-- Packed bitset 21 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask21 : Nat := sunMask% [
  "g19/bg57/bg47/bg42/bg16/bg12/bfffffbffffbg23/bg10/bg65/bg32/bffffbfffbffffffffbg52/bff",
  "fbg28/bfbfffffffffbg47/bfbg23/bg349/bg16/bfffbg13/bg17/bg71/bg14/bffbg20/bfbg16/bfbfff",
  "fbg142/bg116/bffbg56/bg349/bffffffffbffbg23/bffbg17/bg305/bg41/bffffbg347/bg342/bbffbg",
  "13/bg17/bg158/bg35/bg41/bg33/bg41/bg35/bfffbffffff"]

/-- Packed bitset 22 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask22 : Nat := sunMask% [
  "g112/a2ffff222fff232fff222ffff22ffffag10/262fff27efffbaffff262fff223fff2affffff3ffff3a",
  "fff263fff2f2fff2afff0282ff02a0f1f2b8f00288f88f82f8f28ffffffff19392f20fcefcffcff002a4f7",
  "46cffffff6ff47e3f3ffb2f222e0f8ff90f0478ff46644f4466cf4f6fcfcfec4f45f5efeffeffccfcfffce",
  "cffffffeffffcff446f4f646f5f55756f547cff77f7ffffff4f4c654f4664ff0f2f0f0f2f2f2f2fff1f2f2",
  "f0fff0f8f2f8f8fffff2f2fffff3fbf9fffff0f2f0faf2f9f8fef2f3f3fff3fff2f2f2f0f0fff9f1f3fff3",
  "b332f2aa22faf222f2f266f66f62faf22afaafaff6e6fffffffafafbaffaafaafaaaabfaaeaaffbbafffff",
  "f2f2263ff2b27ff2222fff46c0ff023ffffff0f82f00f40f20f8f209f88f8ff08221f2824af8fb8ff0032f",
  "fffff1ff0223f12387f33f3ff222f2f08218f8fa8ff8f24ffffff0ffff40fcf640f9ff41f9f3f8faffffff",
  "fff0faf64af8fbcff8fae0fff249fcffcaf9f3c7fbff7afaf2f8fafbd6faf2ffff8a8ffffffbf9fb98f88a",
  "8ff98f8afag11/88f8cfa8acafaffaff89ef8fa8a8dfccecaf98b8g12/8f88adff8aa8ff003fff003fff5f",
  "ffff80ffff00ffffcf3fff88ffff88ffff203fff8fbfffa8bfff203fff003fff12fffffbffff233ffff83f",
  "ffffffffc12f8f9f22afef22cff124af81f09f8f208f89f9ff99318fa125af8fb8ffcf668ff1ff9f8120af",
  "913cbfb3f3ffffffff89ff8f8130ff8020ffb226af8f248f82208fa0f09f9f318f88g10/a02faf8fb8ff80",
  "228fa020bffafeaf9038fff7f7afa32a8f88318f88a8ff88b89fc8baffcffdfffab8ff99f98f8fbfcff8fc",
  "ff8abcffa9bfefcffcff88bf8fa8f8bf88b8af9cfcbfbbfbafaabaffffff8f88b9ffffff9f513b8f6f628f",
  "602a8fc0f28fdf229fc8faffffff8fe8feafcfbaff51378f6022ff4822afff3aff7bf3af6226af6a27af40",
  "f2ffaaaa3f33373f2f222f22223f33f33fff37fffffffffa222f2626afafbffff2226f22223f2223efbaba",
  "3fb3f32f22fa6f6ef7ff2222ff31711ff13f5f5ff5ffffff5f5df51f9f31df9dffff19b19fb9bdbf9fbbff",
  "333fffffff9f1131ffffff3f33f33f333b1f19315f1335ffffff8f00220f0f202f03208f40f00fcf208f88",
  "f8ff4de4ff222caf8fb8ff082fcf66641f0020ffffff3f33g14/2f1022ff2fe21f3f730f2f600f2f6f4f6f",
  "f40faf608faff8ff6f65ffffffefafffffafeaffffff1faf602f3f7c3f3ff33fff730f2ff10f2f60ff1068",
  "0f086e0f0f680f00680ff0f80f8f688f88f8ff08682f626eaf8ff8ffffff1f20fcffffff2f10f83f33fb2f",
  "226a8f08ff2f016affffff0f00330f0f2f1f1533ff88f80f8f2f8f8ff8ff88f80f202faf8fb8ff00220f20",
  "201f0020bf10383f33f32f26222f2af30f0020ff66662f2226ff2f22ff2622ffffffafbff2ffaafaff2b22",
  "ffffffefeffeff22a32f2226ff66662f32bag12/3f3b333f333bff0f208f12232f8ff0ff12200f02f2ffff",
  "ffcfcffcffffff4ffa24af8ff8ff82ff0f223f9ff222af9afafff7ff3f22221f0e211ff331ff8aaa9f88ab",
  "ffffff8f88aa8f88feaf8faaffffffff88aa8faaafaf8fbaffaabag12/af98bfbfbfffbfbfbb8fa8af8f88",
  "aaff67660f20362f2f220f20280f20f00faf208fa8f8ffff228f20f4afafb8ff20ag13/6ff47f3f33f36f6",
  "6f60f2831ffffffff036f2f01220f0fa20f01a21f01f20f8f22af8dfaff09220f21a7af8fbaff81228fa12",
  "21f01262f1f3abfbbfbffffff0f09230f0f23g110/80240f00220f8f204f0f280f00ff1f8f208f8ff8ff49",
  "201f7135af8fb9ff00268faca81f00216f1038bf33f32f23224f4c658f042ffff2f20ff0f30ffff00ff1f0",
  "8ff8f90ffff0affafffff8f01ff1f5affff9fff0f2affafa1ff0f0aff8f83ff3f32ff2f28ff8ff0ff0f0ff",
  "1f2fff0822ff0f2fff0020fff1f0ffffffff88f8ff4e20ff2424ff8fbaff0022ff2822fff4e6ff9abaff33",
  "f3ff222fffffffff0020ff0020ff0026ff0f2fff0220fff4f0ffffffffc8f8ff88a8ff6c64ff8fb8fff022",
  "ffa8a8ff102fff1238ff33f7ff2622fff829ff88a8"]

/-- Packed bitset 23 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask23 : Nat := sunMask% [
  "g112/22ffff222fff232fff222ffff22ffff2g10/222fff27afffbaffff222fff223fff22ffffff3ffff32",
  "fff222fff2f2fff22fff0280ff02a0f0f290f00288f88f80f8f28ffffffff19390f20fcefcffcff002a4f6",
  "46cffffff6ff47c3f3ffb2f222a0f0ff90f0038ff44644f44664f4f6fcfcfec4f44f5efeffeffccfcfffce",
  "cffffffeffffcff446f4f646f5f55756f547cff77f7ffffff4f4c654f4464ff0f2f0f0f2f2f2f2fff0f2f0",
  "f0fff0f8f2f8f8fffff2f2fffff3fbf9fffff0f2f0f2f2f9f8faf2f3f3fff3fff2f2f2f0f0fff1f1f3fff3",
  "3332f22222f2f222f2f226f66f62faf22afaafaff6e6fffffffafafbaffaafaafaaaabfaaaaafbbbafffff",
  "f2f2223ff2b23ff2222fff4640ff023ffffff0f00f00f00f00f8f208f88f8ff08200f2024af8fb8ff0032f",
  "fffff1ff0202f10383f33f3ff222f0f08218f8fa8ff8f24ffffff0ffff40f8f240f8ff41f9f3f8f8ffffff",
  "fff0faf24af8fbcff8fae0fff249f8ffc2f9f3c3fbff72faf2f8f8fbd2faf2ffff8a8ffffff9f9fb98f88a",
  "8ff88f8afag11/88f88fa8acafafbaff89af8fa8a8dfccecaf98b8g12/8f88a9ff88a8ff003fff003fff1f",
  "ffff00ffff00ffff8f3fff88ffff08ffff203fff8fbfff88bfff203fff003fff10fffff3ffff233ffff83f",
  "ffffffff812f8f8f22afaf228ff1208f81f08f8f208f89f9ff99318fa125af8fb8ffcf668ff1ff9f8120af",
  "9138bfb3f3ffffffff89ff8f8130ff8020ffa2228f8f208f80208f80f09f9f318f88g10/a02faf8fb8ff80",
  "228fa020bffafaaf9038fff7f7afa3228f88318f88a8ff88b88f88baffcffdfff8b8ff99f98f8fbf8ff8f8",
  "ff88b8ffa9bfefcffcff88bf8fa8f89f88b8af98f8bfbbfbafaabaffffff8f88b9ffffff9f51338f4f228f",
  "40228f40f28fcf228fc8faffffff8fe8feafcfbaff51338f6022ff4022afff3aff73f3af6222af6a238f40",
  "f2ffaaaa3f33332f2f222f22223f33f33fff33fffffffffa222f2226afafbffff2222f22223f2223afbaba",
  "3f33f32f22f26f6ef7ff2222ff11311ff13f5f5f75ffffff5f55f51f9f319f99ffff19319fb9bdbf9fb9ff",
  "333fffffff1f1131ffffff3f33f33f33331f19311f1131ffffff0f00220f0f200f00200f00f00f8f208f88",
  "f8ff4c64ff2024af8fb8ff002f4f64641f0020ffffff3f33g14/0f0020ff2f621f3f730f2f600f2f6f4f6f",
  "f40faf608faff8ff6f65ffffffafafffffafeaffffff1f2f602f3f783f3ff33fff730f2ff10f2f60ff0068",
  "0f006a0f0f680f00680ff0f80f8f688f88f8ff08682f226eaf8ff8ffffff0f20f8ffffff2f10f83f33fb2f",
  "226a0f087f0f0168ffffff0f00330f0f2f1f1131ff88f80f8f2f8f8ff8ff88f80f202faf8fb8ff00220f20",
  "201f00202f10383f33f32f22222f2af30f0020ff66662f2222ff2f22ff2222ffffff2faff2ffaafaff2a22",
  "ffffffefeffeff22232f22227f66662f323ag12/3f3b333f3333ff0f200f02230f0ff0ff02200f02f0ffff",
  "ffcfcffcffffff0ff224af8fb8ff02ff0f223f1ff220af9af8fff7ff2f22220f0a211ff331ff88aa8f88ab",
  "ffffff8f88aa8f88fa8f8faaffffffff88aa8fa8afaf8fbaffaabag12/af98bfbfbffbbfbfbb8f88ab8f88",
  "aaff66660f20322f2f220f20200f20f00faf208fa8f8ffff220f20f4afafb8ff202g13/6ff47d3f33f36f6",
  "6f60f2831ffffffff012f0f01220f0f220f01220f01f20f8f228f89faff09220f2127af8fbaff01220f212",
  "21f01222f1f3abfbbfbffffff0f09230f0f23g110/00200f00220f0f200f0f200f00ff0f8f208f8ff8ff08",
  "201f3135af8fb9ff00228fa8a81f00212f10383f33f32f23224f4c650f002ffff2f20ff0f30ffff00ff0f0",
  "8ff8f90ffff0affafffff8f01ff1f5affff9fff0f2affafa1ff0f02ff0f83ff3f32ff2f28ff8ff0ff0f0ff",
  "0f2fff0022ff0f2fff0020fff0f0ffffffff88f8ff0820ff2024ff8fb8ff0022ff2020fff464ff98b8ff33",
  "f3ff222fffffffff0020ff0020ff0022ff0f2fff0020fff0f0ffffffff88f8ff88a8ff6464ff8fb8fff022",
  "ffa8a8ff002fff1038ff33f3ff2222fff821ff88a8"]

/-- Packed bitset 24 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask24 : Nat := sunMask% [
  "g125/bfffffag11/eg29/6g51/2feffdffbff7g11/dffdfffffffffbf9ffffffffcfffff42eafff6ecg20/",
  "6aeeg14/effffff4eeff4fffffefeeffffffffeffeffccfcfffcedg14/46effffeg10/5g18/eeg17/afff2",
  "fafff3fafffffffffefafff8fffff3fefffffbfff9fffff2fafffffefffafefff7fbfffffffff2fag124/5",
  "fffff1afffffffffbff2ffffffffbfacff99faffb9ebfff9afffffffff33b2fffffffff1aaff53bfffffff",
  "ff73affff9ag24/4ffefe6ffffffffdg17/efefffcfffffcffeffffe4ffeffcg14/eg29/bfb9g14/ag11/b",
  "ff8ffefffffeg17/efecg22/afffffffff91g10/5fffffbg11/dfbfffffffff9bfffff9bfffffbffff9bff",
  "ff7ffffb1bfff33g11/3bffff9bfffffffffdfffffffaaffffa2fffff6ffffffff9ffdffbffbg10/afff9f",
  "bfffdfe6ffffffffbfa8ff9fbg27/8affffffbeffffffffafbfffffffffdffdffeeg10/e6ffffffbffff2b",
  "6fff7f5fffafeg14/e7fefffabg10/cfffff8bag10/bag10/bffff8fcfffaffffffbg10/8bffffefcfffcf",
  "9fffcg11/abbg21/5ffff6ff6ff7g11/dffeffdg11/edg18/effffce6g14/e6e7fffeefffffffffaffffff",
  "3ffff2fefff3g24/befffffffffaffffff3fffff7efffffefffbbg10/63g17/5g13/5g20/9dffffddf5ffb",
  "fffff9fbfffb3bfffffffffb1b1g14/b3bbfff9bg17/aaffffafff3fa2g14/dffcff7ff4ff7fefffbfffff",
  "1fafffffe4ffffe5g47/3ff2fefffffffffbfffffeffaff7ff7g14/affbg10/efff3g14/3g14/d4g10/9ff",
  "8ffbffaffffffff9fecffbff8ff9ce8fff6efff9g23/94g17/eg17/8bbffag17/afaffffff8ffb8faffb9b",
  "fffafbffffdeefffeecffecedffbabfffffffffeeeefffag10/eeg10/2faaff6fa2g11/effabfeff3be2ff",
  "ffffffefffffbbbbfff7e6ffefeeff32g17/bbg17/efffefffffffeeg14/effcg10/efffffffffe7g12/ee",
  "g14/77feffffefffffffff8afffff8abg20/8fafffffffff9affffaaafff8fbfffaebag14/98bg11/bbfff",
  "ceg21/3fffff3fbbg15/dfdffffffff3bffffbfbg33/7ffffff9bg10/3fffff3beffafbaffaffag10/beff",
  "affaff3bf6ff23ffffaffffff3bffff7f6ffe3ffff3fbg16/bbg117/cffffffbbbffdfb9ffefeeffffffff",
  "cfacffcffcffdbe8fffbbfffcfffffceeefffeecfffeedffdbbfffffffffebaffffeg118/bfffffffeeffa",
  "fafff2fag15/aafeff7eeefff6afffafbfff23fffffeeefff6eeffbabfffffffff22eg15/c4fffff8aefff",
  "fffff7ff7g20/98e8ffffffff8fbffff0a2ffffffffb1bfff92bfffffffff26a2fff9bfffffff"]

/-- Packed bitset 25 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask25 : Nat := sunMask% [
  "g125/bfffffbg41/6g59/bg29/bffffffffefffff7ffbffffeeg22/eeg34/eeg11/efffcfdg21/6eg35/eg",
  "23/afffffefffffffffefbfff9fffffbg11/9fffff2fafffffefffbg17/afag144/6g14/dg23/7ff6g11/e",
  "ff7g151/b9g14/eg17/eg23/efecg32/b1g30/bg23/bg16/9ffff33g11/bbfffffbg23/aefffff6fffffff",
  "f9fffffbg13/afff9fffffdfeg15/9fbg57/dffdg14/efffffffbfffffbffffff5fffffeg14/eg38/ag15/",
  "cg12/bg10/cbffffffcfffcfffffdg11/efbg122/bg13/eg39/affffff7fffff7g10/bbg10/ebg138/efff",
  "fff2g17/eg10/efffbfffffbfeffffff4fffff5g47/bffffeg39/bg13/efff3g14/bg15/dg228/aaffffe2",
  "g11/effbbfeg27/7e6ffefeeg22/bg29/eeg71/effffefffffffffbg29/8fbfffffffffbfffffafafff8fb",
  "fffbfbbg14/99bg11/bbffffeg46/dfdg14/bfbg83/bfffbfffffbfffff2g13/bfffffffffe7ffff3fbg17",
  "/bg138/effffffffefbeffeffeg10/bfffeffffffeeeffffeefffeeg141/bg13/afffffeg15/bag12/afff",
  "ffbfffbbffffffeefffeeeffbbbfffffffffaaeg36/7g23/bg15/bbg10/bbffffbbg10/eabg12/"]

/-- Packed bitset 26 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask26 : Nat := sunMask% [
  "g230/dfffff7g11/dffdfffffffffbg10/dg35/eafeg47/efffffdg80/3fffff3g23/bg11/9g17/bg164/7",
  "g17/eg33/5g52/eff7g32/dg14/dg20/eg32/bg104/5fffffbg53/bfffff3g29/dg14/afffff7ffffffff9",
  "g23/9g23/9g29/aag16/ag11/dffdfffeg31/dg59/bg71/bg44/dfffffdg36/cg16/eeg34/3g35/bg23/bg",
  "11/eg65/bg23/b1g17/bfbg32/7ffbg17/eg29/7g146/ddg10/bg17/9fffffbffffffdg10/9g161/eeg16/",
  "eff7g14/bbfeg27/7f7ffeg74/cg53/eg14/8g29/ag11/9bg10/9g23/98g13/bg26/3g24/dg16/bg65/aff",
  "fffbg23/bfffff3g23/eg143/dg14/bffeg11/effcffdffdffdbg25/dffffffffdbg10/ebg124/bg17/2g1",
  "7/beg16/bg18/effffbeg10/eeg34/7g23/bbg10/9g24/bg10/ag15/"]

/-- Packed bitset 27 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask27 : Nat := sunMask% [
  "g227/eg35/bg83/eg11/efffffcg80/3fffff3g11/efffff8fffff3g11/9g17/ag17/eg146/2g11/eg11/b",
  "g80/effeg50/eg17/eg32/9g29/bffffffffeg17/eg53/bg23/bg35/3g29/dg14/afffffeffffffff9ffdg",
  "20/9g23/9g59/dffdg35/dg39/efffffefag11/ag17/cg27/efefffeg17/efbg21/dffff7ffeg14/dfffff",
  "dg36/cg16/eefffffeg28/3g35/ag23/bg11/eg18/5g34/9fffffdff7ffbg42/bfbfffbg19/bffffffff7f",
  "f2g14/dffeff7ff6g23/6g56/ag20/bg38/bg14/bg14/dcg10/dff8ffbffaffffffff9ffcffbff8fffffaf",
  "fffffff9g24/dg17/eg118/eeg16/eff6g11/effbbfefffff6ffffffffeg12/7f6g59/eg14/effcg53/eg2",
  "1/bfbg20/9g11/9fffffbfffff8g23/98g13/bfffeg22/3fffffbffbg15/dfdffffffff3fffffbg42/bg22",
  "/bfffffaffag11/efffffbff3ff6ff3fffffag14/6ffeg143/dffffffbfbffffffffeg11/effeffcg17/cg",
  "12/efcfffefffffbg10/ebfffffeg118/bffffffffeffbfffffag17/aag16/ag12/efefffeffffbag10/ea",
  "g34/7g23/9ffbg26/b1ffffbbg10/aefbfffbffffffff"]

/-- Packed bitset 28 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask28 : Nat := sunMask% [
  "g230/dg17/dffdg11/dffffffffdg35/6ffeg44/effefffffdfffffdg32/dg41/7g41/dg35/7g126/5g19/",
  "7g27/dg23/5feg15/7g31/4fffff7g50/effcg14/eg32/dg29/dg29/cg32/d5g10/dg60/5fffff7g11/7g1",
  "6/dg14/6fffff7ffffffffdg23/dg23/dg59/dffdg14/eg20/5fffffeg170/dg17/edg23/cf6g14/e6f7g2",
  "6/6g77/6g164/efffffdff7g20/4fffff5g140/d5g10/dg17/dg12/dg10/dg24/7g40/eg17/effffffffcf",
  "ffdfffffdg17/efcffeefdg14/eefeg26/6ffefffff7g11/efffffeg27/7f6ffeffeff77g118/77feg134/",
  "7g24/dg52/7g65/7g29/7g149/dffdg14/effcg11/dg27/effffdg149/eg24/efeg29/efffefeg14/eeg17",
  "/5g71/5g32/"]

/-- Packed bitset 29 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask29 : Nat := sunMask% [
  "g219/effeffefeffdg20/dffffffffdfffffffffefdffcg30/efe6feg14/eff6ffeffeffffffffeg17/dff",
  "eg38/dffdfffff7g128/bg15/6fag11/bfffefbg15/efbg17/aeg16/aeg17/dg16/dg20/effdg14/cg15/c",
  "g17/efffffeg13/6g11/6ffcff7g26/bfffffbffeg11/dg11/cfffff7ffefffffeg14/9ffffffffdg29/dg",
  "26/dg26/dg11/cg17/8g23/9g11/bg17/afffffbg29/dg14/2g14/bg23/9ffeg14/bfffff9g17/dg11/aef",
  "bffffffffafffef9ffbffffffffbfffefbdg16/bg14/9fffeffffbefbg12/efcg14/efffffeg11/bffffff",
  "ffbffffffffeffbg26/bffbfffffbffeffbffbefbg33/efeg17/dg15/effffeg15/cg16/e6f7g21/7fffff",
  "fffefbg33/eg25/beffffb7ffffb6ffeffeg14/7ff7ff7ffff5g32/bfffffbffbg14/bdffffffff7ff7f3g",
  "26/eeffffdff9efeffbg11/defddfcffddffffffffeffffag14/eg255/7ff7ffff9fff7f9g11/bfffff9ff",
  "fff9dff7fbfffffdg15/7fb5ffff95ffffffff7fbfff7g49/bffag12/effffeg14/e7g34/cff8g11/8ffbf",
  "fbg12/efdffdg12/efdff8g20/9ffbffffffffaffaffdg11/aeffffeeffffffffefeg11/ag11/bffffffff",
  "fefbffbg21/cg10/bffbefeeg13/66ffeffffffffeg16/deffdfeg12/effffag18/7g17/7g19/efffffaff",
  "6ffbffbg17/bffffff7fbffffffffeg11/3ffafff7fbffafffffbffffff7g121/dff7ffe6ff7ffff76fcg1",
  "1/eg11/ddff7ff7ffeg20/5ff7ff4fffff7f76fe7ff6ffeg11/7f6g12/6ffff3g11/deffffffffdff7ff7f",
  "feffff9g11/bfff5fffffffbfff7f36ff7f2eg34/bg17/afffffffff7fffffffag11/bfffefffffefaffff",
  "fffffeg23/6feffffffffaff3g17/bg14/bffbg26/b7g11/effffffff"]

/-- Packed bitset 30 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask30 : Nat := sunMask% [
  "g219/efffffefeffdg20/dffffffffdg11/dg35/e6feg20/eg11/eg17/dffeg38/dg263/dg20/eg33/dg49",
  "/7ffeff7g47/dg20/efffffeg137/8g53/afffffbg29/dg14/2g14/bg23/9g23/9g17/dg11/aeg10/bffff",
  "f9g50/9fffeffffbeg16/cg20/eg11/bg17/eg29/bg56/eg17/dg36/eg16/e6f7g32/bg59/bg11/bg24/7g",
  "40/bg23/bdg46/dfffffeffbg11/dg38/eg258/7ffff9fffff9g11/bfffff9fffff9dffffbfffffdg17/b5",
  "ffff97g64/bffag33/7g49/cg23/dg213/dfeg74/efffffafffffbg29/bg23/eg161/cg11/eg11/ddg29/d",
  "fffffdg10/eg164/bg33/efffffeg11/eg23/6feffffffffbg20/bg14/bg51/"]

/-- Packed bitset 31 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask31 : Nat := sunMask% [
  "g222/effffeg23/dg77/7g35/eg41/dg281/eg33/cg17/eg19/7g17/7g47/dg11/cg257/ag165/eg55/bg4",
  "7/bg17/beg110/7f7g30/eg77/eg20/7g65/dg11/7fbg27/efffffffbfffffbg11/dfffdfdg288/7g41/7g",
  "26/5fffff5g14/7g52/ag33/7g37/bg11/ag18/eg46/bg105/dg13/bg17/76ffeffffffffeg185/7g124/7",
  "fff6g65/5fffffcfffff7fffff7g19/7g12/effff7g11/deg11/7g26/dfffffffbfffffb6ffff3eg52/bg3",
  "3/eg41/6feg29/bg45/7g20/"]

/-- Packed bitset 32 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask32 : Nat := sunMask% [
  "g227/eg23/dg56/effeg14/efffffeg11/eg17/dffeg38/dg155/bg11/bg41/bg53/dg20/effdg30/dg37/",
  "7g14/eff7g26/bg41/efffffeg23/dg29/dg53/dg29/9g23/9g29/bfffffbg29/dg14/ag14/bg47/9g17/d",
  "g23/bg17/bfffffbdg40/bg17/eg20/eg11/bg17/eg29/bg17/bg56/dg78/7g10/bg59/bg11/bg65/bg23/",
  "bdg13/bg32/dfffffeg17/dg431/bffag33/7g34/cg14/affbffbg14/dg41/9g11/afffffdg17/eg11/eg2",
  "3/bg36/dg13/bffeg14/7g110/effffffffeffbffbg17/bg29/3ffag14/bg128/dff7g14/cg23/dg30/5ff",
  "fff5g10/eg18/7f7g17/3g11/dg39/5g13/bfffffbg35/bg17/ag75/7feffffffffbff3g17/bg66/"]

/-- Packed bitset 33 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask33 : Nat := sunMask% [
  "g251/dg77/7g77/dfffff7g237/dg37/eg33/dg49/6fffff7g47/dg11/cfffff7g23/dg227/6g93/eg67/d",
  "fffefffffeg227/7f7g30/eg95/7ff7ff7ffff7g57/dffffffff7ff7f7g27/eg386/7ff5fffff7ffffffff",
  "7g58/eg33/7g37/dg30/effffdg53/eg125/7g12/eg17/effdfeg36/7g254/eg257/7g65/6feg75/7g20/"]

/-- Packed bitset 34 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask34 : Nat := sunMask% [
  "g219/dfffff5feff9fffff3ffbffffffffeff8g20/dffcg32/affefffff9ffffffffeff6ffcg11/effeg11",
  "/effcffcg32/7fffff5g17/7g11/8g11/afffff3g11/efffffcfffff2g29/ag17/eg29/bffaff3ff6fffff",
  "fffbff3fffffeg14/bffbg11/affbg20/bff3ff7g15/dg10/bffaffffffffbffaffbdf8ff9dfbffffffffb",
  "ffcg15/dg25/9g11/6g11/dffeff7ffffffffbfffffag11/bff7ff8ffeg11/effefffffbg11/efffffbffd",
  "fffffffffdg10/bff9g26/affbffffffffeffeg14/edfffffdg16/ag17/dg11/bg17/dfffff9g29/3fffff",
  "1g29/cg11/effafffff6ffffffffaff0ffefffff9ff3ffbff7ff8ff8g20/9g17/8g11/ag32/dffag20/dg1",
  "1/9g26/8ff9g11/efffffefffffdfffffbg17/cg17/cg11/8g23/ag20/d5ffffeffeffeffeg11/7ffdg30/",
  "df6fffdg16/efffffeff7g15/7g10/2g35/eg23/bg11/afffff6g18/dg28/bffffffdf7ffbfffffbffbg14",
  "/b5g19/bffbffbg17/7ffdffbff6ff2ffffffffeff2ffcffeffcff7ffffffffeffag11/6ff7g143/ddfeff",
  "cdffffaff9ffaffaffffffffeffdffbdf8fffdg10/8ff8g21/dg136/eff6g14/eff6g14/bffag14/effeg1",
  "1/efff7g34/8ffeffdffffffff8ffbffag14/cg17/8ff8g15/7ffff9g11/afffff5ffdg14/cdg10/effeg2",
  "0/8ffbffffffff9g23/9dg13/bg14/e7f6ffffffffafffffaffag14/edfcffffffff3ff7ffag41/3ff1g14",
  "/eff7ffaffeff2ff2ffffffffaffafffffbff7ff3ff3ff7ffeffag11/2ffag23/3g119/dff7ffd5f7ffdff",
  "fffeg11/eff6ffffffffcdf7fffff7ffcg12/dfefff5ffffd5g10/eg18/7f6fffdfffffffcfffff6g11/4f",
  "ffffffffdf7g11/dg11/efff5g19/eg14/bfffffeffeffffffff2ffag14/adffffeffbffffffffaffaffff",
  "fffffdfffff5ffffbg11/eg23/cff6ffffffff3ff3g15/dfag14/8ffafffffffffdfaff35g16/affffffff",
  "bffffff"]

/-- Packed bitset 35 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask35 : Nat := sunMask% [
  "g225/7feg20/eg98/eg98/bfffff3g11/eg11/3g29/ag17/eg29/bffaffbff6g35/bg11/effbg20/bg35/b",
  "g23/bg11/cg15/dg52/eff7g26/bff7ff9ffeg11/effeg17/eg29/bff9g26/bffbffffffffeffeg14/eg77",
  "/bg35/1g29/cg14/afffffeg11/5g14/bff7ff8ff8g20/9g29/eg128/bg35/cg11/eg23/bg21/5fffffffe",
  "ffeffeg11/7g39/dg16/eg24/7g10/3g35/eg23/bg11/ag62/7ffbfffffbffbg14/b5g19/bg23/7fffffff",
  "f6ff2ffffffffeff7ffffffffdff7g23/6g161/bffaffaffffffffeg23/affag158/eg17/eff6g32/effeg",
  "11/eg53/cfffffeg32/effcg15/7g76/9g11/9g23/bg14/bg26/bfffffbffbg26/3fffffbg62/7ffbfffff",
  "2ff2g20/7ff3ff7ff7ffeffag14/ag143/dg17/eg14/7g20/dg14/efff5fffff7g10/eg18/7fffffdg65/5",
  "g34/bffffffffeffffffff2ffag32/affag15/7g43/6ffffffff7ff3g35/ag11/effb5g16/ag15/"]

/-- Packed bitset 36 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask36 : Nat := sunMask% [
  "g227/eg20/effdg56/effeg14/efffffeg11/eg17/dffcg32/7fffff5g17/7g137/bg53/bg23/7g18/dg29",
  "/dfcffddg29/dg52/eff7g26/bg41/eg32/9g134/dg29/bfffff3g29/cg11/effag14/affdg44/9g17/cg1",
  "1/ag35/bg59/cg20/efffffdfffffbg17/cg29/9g23/ag21/7ffffefffffeg17/dg36/dg16/eg24/7g10/3",
  "g59/bg11/bfffff7g59/bg23/b5g46/dffbffeffbg14/dfffffcg410/7g14/bffag33/7g34/cg14/8ffbff",
  "bg14/dg41/9g11/afffffdg17/edg10/eg59/bg143/eg11/affbg17/bff7g29/ag23/7g119/dg17/eg54/5",
  "fffff5g10/eg18/7g13/cfffff7g11/dfffffffffdg29/5g43/eg11/bg51/7g43/effffffffbff3g17/bg2",
  "9/bffbg33/"]

/-- Packed bitset 37 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask37 : Nat := sunMask% [
  "g225/5feg20/eff9g65/dg134/3g11/eg11/6g80/effbg74/bff7g54/dg55/dg26/eff7g26/bg41/efffff",
  "fffdfffffffffdg13/dg26/eg53/eg89/1g29/dg14/eg14/eff9ffffffffdg35/9g17/cg11/bg95/cg32/b",
  "g71/ag21/7fffffffeffeg71/eg35/3g59/bg11/bg24/dg35/dffffbg68/7ffdfffff6ffbffffffffeffbf",
  "fffffffcg26/7g164/bffbffffffffeg206/7g101/cfffffbg56/9g17/dg18/dg10/eg59/bg47/bffbg26/",
  "3g47/7ff5g26/affbffffffffeffbg182/dg17/eg48/dg11/7g10/eg18/7g41/dg64/bffffffffefffffff",
  "faffbg95/7g11/3g84/"]

/-- Packed bitset 38 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask38 : Nat := sunMask% [
  "g225/7feg23/dg20/dffcg32/effeg53/cg80/bfffff3g17/dfffff3g29/bg150/dg31/effddg13/cg15/d",
  "g52/eff7g35/eg32/eg32/9g41/eg68/bg23/9g29/3fffff3g29/dg14/afffff7ffffffffbffdg14/bffff",
  "f9ff8g20/9g17/dg11/ag68/dg26/cg20/eg11/bg17/cg17/dg11/dg23/bg21/dg10/eg17/dg36/dg16/eg",
  "24/7g10/3g59/bg11/bfffff7g59/bfffffbffbg14/b5g46/dfffff6ffbg14/dffeg29/7ff7g155/bffbff",
  "bffbg14/bffbg14/bffbg176/eff7g14/bffag33/7g34/eg14/cg41/cg57/dg34/9g11/9g23/9dg13/bg51",
  "/dg10/3fffffbg41/7g23/affeffaffbg17/bff7fffff7ffffffffag11/7ffag23/7g119/dffffff5g10/e",
  "g23/dg11/dg18/5ffffd5g10/eg18/7g19/7g11/dfffffffffdg13/dg15/5g19/eg14/bg17/2ffbg14/bg1",
  "7/bffag15/7ffffbg38/effffffff3ff3g17/bg14/9ffag14/3g17/ag15/"]

/-- Packed bitset 39 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask39 : Nat := sunMask% [
  "g120/7ffff77ffffeg24/7g22/77g16/7fffffe7fffff7ffffeg14/dfffffdffeffffffffdffdffffffffd",
  "ffdffffffffdg26/effffffffeffeg14/77g16/cffeffffffffeffefffcfdfffdfdg32/5ffcff77g17/6fc",
  "ff5g11/7fffff7g35/dg23/7fffff7fffff7g126/5g14/6fdff6g17/effffff7fffffeg20/5fe7f5ffcfff",
  "ff7fff7ff6fffffeffffdffcfffffffff7ffff66fcff6g30/efdg14/5fffffdffdffcfffff7ffefffefeg2",
  "3/dg29/dffdffffffeg22/dg20/dffffffffcffc4g10/dfffffcg53/e4fffff6g10/e7g16/ddg13/6g18/e",
  "ffdg11/7ffffdg12/7g10/d5feg14/dfffeffff6fffeg10/cff4ffceg10/dffdfffcg29/7f5fffefeffd4f",
  "cg14/cffffffcfcg140/dffefffefeg12/eg14/7fffffcfefffffeff7fffffe6f7g11/6ffeg11/6ff6ef7f",
  "f6g30/eg13/7ff7ff6ffffffffefffff7ff6ffeefeffffffff6g12/7ffff5g14/dffdg20/dg17/75fdffff",
  "ffff77f7ffffffffdfff7ff7f7g14/5fffff4ffeg12/effefefffdfdff77ffeg13/77ffff6ffcffffffff7",
  "7g130/ddg16/dg11/dg23/dg41/dffffffdg14/7f5fff7f5dg22/ddffff7g17/77ff7f77ffff57ffffffff",
  "7f7fff7g13/6eg10/6ffeg21/efeg12/eg14/7f7ff66fe7f77g14/7fffff7ff7g14/7g10/eg12/effffcff",
  "ffff7fffffeg13/77fffffffefffffeffffff7f77fe7fffff7ff7g112/6g11/6ffeefecfeffffffffeffce",
  "ffdfeg12/eg23/7g11/7f6ffeefeg11/6g11/6g35/7g23/6fffff7g15/efeg131/effeffcffeffffffffcf",
  "fcffffffffdffdg29/dffdffdffffffffeg125/7g11/efffff6eg19/effffffff77g16/7ffffffefefffef",
  "fff77ffff66g11/6feffc5g16/4g20/dg14/dg26/cff77ffff6g14/c"]

/-- Packed bitset 40 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask40 : Nat := sunMask% [
  "g251/dg11/dg47/eg47/efffdfffffdfdg279/5g19/7g17/eg33/5feg15/7g31/6fffff7g47/5fffffdg77",
  "/dg29/dg33/5g71/5fffff7g11/7g31/7g125/dg35/5fffffeg177/efeg33/cfeg15/6f7g269/efffffdg2",
  "9/dg315/7fffff7g49/eg23/eg27/7f7fffffffff7g95/7fffffffeg15/7feg155/dfffdg301/eg17/cg11",
  "/dg29/dg189/7g41/7g17/5g37/dg66/"]

/-- Packed bitset 41 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask41 : Nat := sunMask% [
  "g251/dg399/dg37/eg33/dfeg42/7g10/7g30/eg22/dfffffdfffff7g95/dg33/4g71/4fffff7g11/7g193",
  "/dfffffefffdfdg186/eg20/efeg15/6f7g195/dfdfffffffff7f7g54/effffeg12/eg22/cg264/7g53/7f",
  "f7fffff7ffffffff7g58/eg12/eg22/efff7g62/effffdg12/eg22/eg17/eg159/dfeg36/7g512/7g35/7g",
  "107/7g20/"]

/-- Packed bitset 42 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask42 : Nat := sunMask% [
  "g230/dg17/dffdffffffffdg11/dg35/effeg32/eg11/eg47/dg29/dg53/dg162/dg16/dg20/eg33/dfeg4",
  "7/6ffcff7g32/dg14/5fffffdg14/eg92/dg32/dg11/dfffffdg89/dg14/6g38/dg23/dg30/eg16/cg50/d",
  "g176/dg42/cfeg14/e6f7g26/eg77/eg32/5g57/5fdg44/dg26/eg35/dg140/ddg28/dg23/dg96/dg29/7f",
  "ffff7g67/eg27/7f7ffeffefff7g67/dg35/eg17/eg159/dg82/eg59/eg161/cg11/effeffffffffdg35/d",
  "g11/eg143/eg30/7g23/efffffeg10/eeg55/dg14/dg35/eg15/"]

/-- Packed bitset 43 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask43 : Nat := sunMask% [
  "g263/dg99/dfffffffdg57/eg236/7ffff7g17/effffff7fffffeg20/5feg15/7ffffffffeg23/7g35/eg1",
  "6/7fffffdg77/dg29/dg105/7fffff7g11/7g53/dg11/7g17/7g11/5g97/5fffffeg179/eg33/efeg15/6f",
  "7g11/6g23/7g47/7g35/7g144/effffefffffdffffffeg22/dg243/dg151/eg12/eg14/7f7fffffffff7g2",
  "0/7ff7g38/effffcg12/eg22/eg17/eg141/dg17/dg50/7g500/7g41/7g11/7g109/e"]

/-- Packed bitset 44 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask44 : Nat := sunMask% [
  "ff8f8fff8faff8df8ffbafefffffffff9f8ff88ffff8affff8cf8ff88f8ffcaf8fffffffff9f8ff88f8ff8",
  "af8ffa9f8ffcff8ffccg119/22aff332aafaaffaffffffff22f2ff22f6fafffafe6fe6f222a2f733b3fa22",
  "e6fff6b2f222aaff2aa2fffffff272a2fffffffff0c0fff0c0fff0c8ffffe2fff2f2fff2f2fff0f0ffffc3",
  "fffff5fff0f2fff0c0fff8f4fff2eafff0c8fffffffffcc8fff2cffffefff0c08fff319ff41288fa2fe2f6",
  "22f2ff8280f080f1f00f82fffffff008f2f4808ffc28c4ff80c0fffffff22fa2fff888f84280fdccfcffff",
  "ffff1f82f01f9afa3fe2f2fffafffffff01ff6f4ffc6f01ffff01f93f63ff3fa3fc6ffbfa2f01f8ff9ff8a",
  "faff8af27feafddffef0ff80ffff80ffffcffefff6f2fff2ffff88f8fff0f0ff82f8ff88ffff84f6ffb2f8",
  "ffccffff80f0ff8af6ffc4f8ff88f0fff0fffffcf88aa8ffceccfffffffaafeafaaafafffb99f999f9f88f",
  "8af88f8af89f88feaabafaaeefffaafafaaaaaff8888f8c898ffde88fffffff8a08fff208ff830f8fb3ff3",
  "ffffffff66c4f222f2f82f82f0ef84f22080fffffff9b1dfffa080f1319df021d0f8b888f06ff2fceffcf1",
  "9191ff1991fffffffb3fffff33f3ff33bff155f1fbbffbf3ff91f33fb3f555d5f931d5fff191f1f199f119",
  "91fffffff15391ffddfdf28080ffffffff3888fa2fe2f222f2ff17b1f200f1f00f83f00f80f80c80f40080",
  "fffffffff280f31999f88084g13/cfcfcf4cfdcff8fb8fffffffbfffaf22ffaff5f99f11ff9f00f9af00f9",
  "8f0ff98f40f9af83fdcffafbafffffff00f98fccfdff04ff8fccffcfcdcccffaaaaf89988faffeafffffff",
  "f8a8ffcccfcfcdfcffc8f88f88888fcc888fbaaeeff888ff98888ff8888f8a8f8f9dbf9fcccfef4f4cfff4",
  "4dcf676eefeefe6f7f7f6ff46e4f557f5f44fc6f55ff5fffffff644c4fffffffffcccfffffff55cc4fcecc",
  "cf446c4fcccfcf6a2e3ff22e2fff6eafb3ff3f332ffff3ae2ff66f6f2ffe2ff7ff3ff2aeffe22e2fa33f6f",
  "ff2e2f222faf262e2faaaeafffffffeeefef6e4c5fffffff2b2fbfaafe3f6a2f3fffffff280f3f28f87f28",
  "f99f2a089ff8281faafcfffd4c5f28089fa80f1fa9889fada89ffcefdf28f86fff483f2548afa2fe2f266f",
  "2ff46c6fa04f2f60f82fa8f8bf3148ff60482fa34c6ff9f93f2f4fff204c2fffffffff6f2feccfeff988ef",
  "f0082fff08afa2fe2f2f2f2fffffff200faf64fc6fa1f82f20882febafffa20c6ff8082f2008af222a2faa",
  "c8af242c2ffddfff88480fffc90f0d4a8faafe2faa7f2ff8680f484f0f08f82f08fa0f084a0f49480f8afc",
  "4ff8482f2848af0cf80fffffff0c680feeefeg109/6e2a2ffaaa2f2faaafaafe2ffffffffa2a2f2b2f2faa",
  "fa2fffffff2a2a2fffffffaf2e6ffaaeafffffff2a2a2feefeef2f2aafefffef090c8ff9d99f210f8fa2fe",
  "af222faff8f8ff000f8f00f8af88f88f02088fffffff9f1dffff0a8g13/999f9f042c8fcccfcf89888ff99",
  "99fffffffbbffbffaafaff8e88fffffffa8ffeff8f88ff8988ff9999f8a8ecffc8a8f89888fcecccffffff",
  "fcceccfffffff2c884ff0f80f11a8ffa2ff2f33ff3fffffff088f0fffffff80ff2ff0884f6888ffaaaf6ff",
  "f8f2f0f8c8f44ccffc8888f44b80fffdfff0b290ff2094f8b899fa2ff2f222f2ff2290f020fff02f92f02f",
  "90f02090fffffff820f4fffffff430f8f8a490f8a898f2f2f0fcecfcf0c0c0fffffff0f088fa2fe2f22ff2",
  "ff22f2ff22f2f0ff82f0ff80f4c5c4f40080fe20c4ff8080f00088f00080f88988f8caf8fcccfcff9080ff",
  "0080ff1399ff2fe2ff22f3ff22a2ff01g12/80ff0880fff084ff28c4ff808fff22aaff22a2ff8988ff628f",
  "ffdcfcf0c0ffff88fff454fffa6ffffafaffff02fff262fff00ffff00ffff004fff400fffa22ffff80fffa",
  "aafff000fff888fff2f2fffcccffff8280ffff84ff1188ffafe2ff22f2ff0b81ff04g12/80ff0080ff91bf",
  "ffaae6ff8080ff8288ff0080fff888ffffffffccfcf08080ff1082f454cdfa6fe2f22ff2ff0681f0f0f0f4",
  "0f82f00f82f12f80f44080f920c4ff9080f223aaf2f180f88c88f15391feccfc"]

/-- Packed bitset 45 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask45 : Nat := sunMask% [
  "ff8f8fff8f8ff89f8ffaafefffffffff8f8ff88ffff88ffff88f8ff88f8ffc8f8fffffffff8f8ff88f8ff8",
  "8f8ff88f8ff8ff8ffccg119/22aff232aafaaffaffffffff22f2ff22f2fafffaf66fe6f222a2f733b3fa22",
  "e6fff2b2f222aaff22a2fffffff262a2fffffffff0c0fff0c0fff0c8ffffe2fff2f2fff2f0fff0f0ffffc3",
  "fffff5fff0f0fff0c0fff0f4fff2e2fff0c8fffffffff8c8fff2cffffcfff0808fff119ff01088fa2fe2f2",
  "22f2ff0280f000f1f00f82fffffff000f0f4008ff820c4ff8080fffffff22fa2fff888f04280fcccfcffff",
  "ffff1f82f01f9afa3fe2f2fff2fffffff01ff2f4ffc6f01ffff01f93f63ff3f83fc6ffbfa2f01f8ff8ff8a",
  "f8ff8af27fa2fcdffef0ff80ffff80ffffcffefff6f2fff2ffff88f0fff0f0ff82f8ff88ffff80f6ffb2f8",
  "ffccffff80f0ff88f4ffc4f8ff88f0fff0fffffcf88888ffccccfffffffaafeafaaafafffb99f999f9f88f",
  "8af88f88f88f88feaabafaaaefffaafafaaaaaff8888f88898ffca88fffffff0a08fff208ff030f8fb3ff3",
  "ffffffff66c4f222f2f02f82f02f80f02080fffffff931dfffa080f13199f02190f8a888f06ff0fceffcf1",
  "9191ff1191fffffffb3fffff33f3ff33bff111f1fbbffbf1ff91f33fb3f555d5f931d5fff191f1f199f111",
  "91fffffff15391ffddfdf08080ffffffff1088fa2fe2f222f2ff1391f000f1f00f83f00f80f00080f40080",
  "fffffffff080f11199f00080g13/cfcfcf4cfdcff8f98fffffffafffaf22ffaff1f99f11ff9f00f9af00f9",
  "8f0ff98f40f98f82fdcffafbafffffff00f98fccfdff04ff8fccffcfcccccffaaaaf89988faffeafffffff",
  "f8a8ffcccfcfccfcff88f88f88888fc8888faaaeeff888ff88888ff8888f888f8f9dbf9fcccfcf4f4cfff4",
  "4d4f676eefe6fe6f6f7f6ff46c4f555f5f44fc6f55fd5fffffff444c4fffffffffcccfffffff444c4fcccc",
  "cf446c4fcccfcf2a2e3ff22e2fff2eafb3ff3f222ffff22e2ff66f6f2ffe2ff3ff3ff22eff622e2fa23f6f",
  "ff2e2f222faf222e2faaaeafffffffeeefef6c4c5fffffff2b2fbfaafe3f2a2f3fffffff280f1f28f83f28",
  "f91f28081ff8081faafcfffc4c5f28089f280f1fa8889faca89ffccfdf28f82fff483f2148afa2fe2f226f",
  "2ff46c6f204f2f20f82fa8f8bf2048ff60482fa24c6ff9f93f2f4fff20482fffffffff6f2feccfeff888af",
  "f0082fff08afa2fe2f2f2f2fffffff200f2f64fc6f20f82f20082feaafffa20c6ff8082f2008af222a2fa8",
  "88af24282ffddfff08480fff490f09488faafe2f2a7f2ff8680f084f0f08f82f08f80f08480f48480f8afc",
  "4ff8480f08488f08f80fffffff0c680feeefeg109/2a2a2ffa2a2f2f2aafaafe2ffffffffa2a2f2a2f2f2a",
  "fa2fffffff2a2a2fffffffaf2e6ffaaaafffffff2a2a2feefeef2e2a2feeffef08088ff9999f010f8fa2fe",
  "af222faff8f8ff000f8f00f8af88f88f00088fffffff931dffff088g13/999f9f04288fcccfcf88888ff99",
  "99fffffffbbffbffaafaff8a88fffffff88ffaff8f88ff8988fd9999f8a8ccff8888f88888fcccccffffff",
  "fcceccfffffff08880ff0f80f0188ffa2ff2f33ff3fffffff008f0fffffff00ff0ff0880f4088ffa2af6ff",
  "f8f0f0f888f44ccff88888f04b80fffdfff0a090ff2090f8b899fa2ff2f222f2ff2290f020fff02f92f02f",
  "90f02090fffffff820f4fffffff020f8f02090f8a898f0f290fcecfcf08080fffffff0f088fa2fe2f22ff2",
  "ff22f2ff22f2f0ff82f0ff80f445c4f40080f820c4ff8080f00088f00080f88988f8caf8fcccfcff8080ff",
  "0080ff1199ff2fe2ff22f3ff22a2ff01g12/80ff0080fff080ff20c4ff808fff22aaff22a2ff8988ff428f",
  "ffccfcf080ffff88fff454fffa2ffffafaffff02fff222fff00ffff00ffff000fff400fff820ffff80fffa",
  "aafff000fff888fff2f2fffcccffff8080ffff80ff1188ff2fe2ff22f2ff0381ff00g12/80ff0080ff119f",
  "ff22e6ff8080ff0088ff0080fff888ffffffffccfcf08080ff0080f454cdfa2fe2f22ff2ff0281f0f0f0f0",
  "0f82f00f80f00f80f40080f820c4ff8080f223aaf0f180f88888f15391fcccfc"]

/-- Packed bitset 46 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask46 : Nat := sunMask% [
  "g13/dg35/ddffffdbffffdg18/dffffdbfffffbffffdffffffdg130/bg12/7ff7g17/7ffffffff7g23/3g1",
  "4/7g15/1f3g41/7fffff3fff1fbfff9g23/dfbg21/5fffdfffffbffffffbg28/99ff7ffb5fffd3ff5g13/b",
  "7ffffffdfff9ffffffdg14/3fffffffbfff7g25/d9ffff99ff3ff7fffff3ff7ffffffff5g14/bfbfffbffd",
  "g14/5g11/7g29/dfffffdg11/dg23/dg11/dg131/7ffffffff7ff7ffffffff7ff7fffff7ffbff7ffffffff",
  "bg23/bffbg21/dfdg14/73ffff77g10/bffbffffffffbff3ffffffff3ff5g14/39g17/dfdg15/dfdfbffff",
  "fbbbffff77g19/5ffbff1ff3ff9g15/dfdg21/dfdg119/bfffffffbg30/9ff9fb9ffdfffff9ffbg11/dffd",
  "ff9fffffbff9fbfffbffdg26/7g20/7ff7fd5g11/75fdg19/dddg13/7ffddfdg127/bffffffbbg16/bff7g",
  "14/b3ffffbg12/dffff9fffffd9fbg11/dfffffffff7f7fffdfffffff7fbf7g22/9g17/b5f7fffffffffdf",
  "ffb9g14/7g15/bg17/3g16/7ff7ff1ff3fffbf3ffbbffff31f7ffffffff5dffff33g13/3g17/9fffffdg35",
  "/9g11/9fffffdg25/bfffbg233/9fffffffbfffffbb7g16/3ffbffbff9fbb3fbfffffffdg23/dbff9fbfff",
  "bg15/bf9fffffffbffffffbbg22/bff9ffffffffb9f9fdfdfdffffffffddfffdfdfffffffffdg23/dfffff",
  "bfffffb3g22/dffffffbfffffbfffffbg12/dfdfdfdfffdbdfdfdg19/7f7g11/7g23/7g11/7g27/7g13/7g",
  "23/dg15/7f7g13/dfff5fdf7f5fdfdfdfffdf5fffffffffdfdfffffffdfffdfdg19/5f3g11/7ff7g32/1ff",
  "ffffff3g17/3ffffffff9fffffffffdfdg119/dfffdfdffffffffbg26/bfffbf9ffbbfffffbg13/dffb9ff",
  "fff9f9fffffffffdfdg32/7ff7ffffffff3ff3ffbffbffbff3ff7fffff7ff7g23/bg12/"]

/-- Packed bitset 47 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask47 : Nat := sunMask% [
  "g248/7g29/7g108/dfffffdg23/dg27/dfffffbffffffbg28/ddfffffb5g21/bfffffffdg33/bg35/dffff",
  "ff7g17/dg275/7g102/7ffff7g54/bg39/bfffffbbfffff7g29/7g209/dg23/dfffffdg263/bg35/bbg22/",
  "9fffffd9g29/dg11/7g41/5g11/dg88/bg17/5g378/7g29/7g33/dg35/bffffffbg42/dg10/ddfffdfdg39",
  "/bfffffb3g35/bg29/bg102/7g214/bg144/dg71/dfffffdg122/"]

/-- Packed bitset 48 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask48 : Nat := sunMask% [
  "g278/7g56/7g41/7fffff7g57/7g16/bg32/7ffb7g67/7g26/9fffffdff3ff7g17/5g14/bg23/7g11/7g21",
  "5/7g11/7ffffffff7ff7fffff7g38/bffbg59/bg11/bg11/7g62/bg26/7ffffffff7g206/bg41/bg62/5g1",
  "1/75g199/7g14/b3g28/d9fbg23/7g11/7g26/9g20/7g45/bg49/3g20/7g80/bg11/bg285/7g106/bg35/b",
  "ffbfffdg10/ddg52/7g35/bg29/bg24/7f7g11/7g23/7g93/7g29/dfffffdg61/7ff7g68/bg135/dg43/bf",
  "ffbfffffbg23/bfbg47/7ffffffffbffbg11/3g11/7g23/bg12/"]

/-- Packed bitset 49 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask49 : Nat := sunMask% [
  "g278/7g54/1g53/1fffffdg23/dg23/7g16/bg35/b7g63/bg29/dffffffdfffff7fffff7g35/dg263/7g19",
  "0/bfffffbbg35/3g323/77g40/ddg129/bg42/bbg28/d9g184/bfffff77g10/7g377/b7g39/dg59/bfffff",
  "fbg35/bffffffdg57/bfffffb7g35/bg29/bg178/dfffffdfdfffffdg21/dg121/dg125/dg89/dg110/"]

/-- Packed bitset 50 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask50 : Nat := sunMask% [
  "g248/7g29/7g54/5g53/5fffffdg23/dg23/5g16/bg29/dfffffb5g29/dg64/9fffffdfffff7g17/5g275/",
  "7g11/7g47/bg42/7ffff77g10/bg89/bfffff7g29/7g503/bbg34/b3g28/d9g64/dg101/7g17/bg17/5g37",
  "8/7g16/7g89/bg23/bg18/dg10/ddg88/bg18/dg10/bdg185/dg17/dg35/5g16/7g204/dg77/dg46/7g11/",
  "3fffffbg11/7g45/"]

/-- Packed bitset 51 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask51 : Nat := sunMask% [
  "g225/7g10/bffbffffffffeffag14/6ffefffffffff7fbfff7g31/ag11/7g23/7fffff6g23/efffffcffff",
  "f4g39/7g16/3ffeff27feffe7f6ffffffffaffeffffffffaffefff7g34/6g17/9fffffdffeffbff2fffffa",
  "g17/eff7fffffdffbfffffbfffffeffffffffbg14/bff7ffeg17/2g17/3fffff8g11/bfffffafffffcffff",
  "fag29/bg32/effeffbg17/cffeffaffeff9ffcfffffeg14/ag11/efffffdffcffffffffb5fffff7g10/3ff",
  "7g20/2ffbfffff6ffeffcg32/bffaff6g14/3ff9ffbg14/3ff3g14/bg11/bffbfffffdfffff5g29/dfffff",
  "fffdg17/affbffbff3ffdff3ffffffff8ffbffeff7ff8ff9fffffdg14/9g138/dg19/bg35/8g11/eg23/af",
  "ffff9fffffffff7g13/effeffefffffeffd7g29/5feg26/efffffeffeffffffffbfffffbg11/3fffff3g23",
  "/7fffffeg23/2g11/ag18/5f7g23/7g14/dfffffbffbffbffbfff7g16/97g13/bffdffbg17/3ffdffeff2f",
  "f2fffffbffcff6ffffffff0ffaffaffbff9g14/6g29/2g17/affffffff7ffffffffag14/7g35/6g17/6ff2",
  "ffffffffdffbffffffffdffcffaffbffefffffcffdffffffffaffaffbffaff8ff8fffffag14/8g20/cg117",
  "/7f3g17/6ffffffffeff2g20/bffbfffffffff7f6g20/eg23/9dfbffdffcfffffaff37fbg23/affaffag38",
  "/4ffcg14/9ffbffffffffbffbffaffeg26/9ffbfffdg16/bg32/7ffbff2ffffffff2ff2fffff3g20/2ffff",
  "faffefffdfffffff6g23/aff7ff5fffffffff7f3ffb7f7ffffffff2ff2ff27fefff7g10/7ffbff6ffaffaf",
  "fafffffffff7g148/9ff3g14/aff2ffa7g28/cffcfff5fcg14/a7g13/affeg12/7ffff9dg10/7g11/d7g10",
  "/1fffff3fffff9ffffff5g16/bg11/bg17/bffbfffffeffffffffaffafff7faffeffbg20/aff8fff5fffff",
  "ffefffffffff7g13/bg14/d5f7ffdff7ffdffffffff3ffffffffd7f3ffffffff9ffbfffff7fffffbfff5ff",
  "fff5f7ffffffffb7g13/bg12/"]

/-- Packed bitset 52 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask52 : Nat := sunMask% [
  "g236/bg29/6g92/6g23/efffffcfffffcg39/7g16/3fffffbffffff7f7g27/7g64/bg35/dffbg35/bg41/7",
  "fffffcg17/efffffcfffffeg152/bdg16/3ff7g20/7g47/bffbg38/3g107/bff7g23/7ffeff9fffffdg14/",
  "dg138/dg55/cg11/eg23/efffffdg23/effeffeg39/5feg44/bg17/7fffff3g29/eg23/7g11/eg18/7g25/",
  "7g29/bfff7g31/bg23/7fffffeff2ff6g20/7ffeffafffffdg14/6g29/7g17/ag68/7g20/3g23/dffaffff",
  "feffffffffdg14/bffaffeffafffffag14/dg20/dg117/7g19/6g11/6g33/7f6g20/eg32/cfffffefff7g7",
  "3/dg32/affeg26/dffbfffdg55/bffffffff3g29/3g77/effeffeffeg20/effeffeffeg158/bg17/aff6ff",
  "eg29/cffcfffffcg29/ag21/dg10/7g12/7g10/7g11/dffffff5g28/bg26/effffffffaffefffffeg26/ef",
  "f8fffdfffffffeg39/5fffffff7g11/7g11/7g23/bfff5fffff5f7g23/bg12/"]

/-- Packed bitset 53 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask53 : Nat := sunMask% [
  "g225/7g25/bg14/7g50/bg77/4g69/7g64/7g26/eg38/dffbg35/bff7g44/9g11/bg11/cg98/bffffffffe",
  "g32/effffffffdffffffffb5g40/6ffbg50/7g119/dg32/3ffffffffeffbfffff7ffeff9g20/dg194/cg11",
  "/eg23/eg15/7g13/eg15/7g130/eg35/ag18/dg46/bffffffffbg35/bg23/7g23/7ffffffff6ffbffbg20/",
  "6g29/3g17/eg89/3g50/effbffffffffeffag159/7g55/bg11/eg53/cg38/effeg38/5ffdg62/dg101/3ff",
  "fffeg14/6g29/7g53/bffffffffeffeg158/dg53/cg60/dg23/7g76/bffffffffeg44/effag59/7g47/bff",
  "fffffffdg11/7g13/bg12/"]

/-- Packed bitset 54 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask54 : Nat := sunMask% [
  "g266/6g92/7g29/efffffcg39/7g22/37fffff7f7g27/7g61/eg38/dffbg35/bg179/efffffeg35/dfffff",
  "fffbg41/7ffbg44/bffbg17/bfffffbg14/3ff7g29/bfffffdfffff5g29/dg35/7fffff3g14/eff7ffeffb",
  "g159/dg55/cg11/eg23/efffffdg23/eg45/5feg44/bg23/3g23/7fffffeg23/6g11/ag18/dg25/7g23/bf",
  "ffffbfff7g31/bg23/3g32/7ffaffaffbg17/6g29/3g17/ag17/eg71/3g11/bg20/effffffffdg20/effaf",
  "ffffag35/dg117/7fbg53/bg11/eg170/affeg26/dffffffdg55/3g17/7g20/2fffffeffeg11/6g23/afff",
  "ff7g224/bg23/eg29/cffefffffeg14/eg36/dg23/7g10/7fffff3fffffdffffff5g46/bg53/effffffdg5",
  "5/7g47/bfff5fffff5g25/bg12/"]

/-- Packed bitset 55 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask55 : Nat := sunMask% [
  "g236/bffbffffffffeffeg14/6ffeg11/bg77/eg35/4g56/3g11/eg23/effffff7g58/dffeffbff6g32/df",
  "fbfffffbg14/bg14/bg47/cg11/bfffffefffffcfffffag29/bg32/eg29/affeff9ffefffffeg14/bg11/e",
  "g17/bdg43/bg116/bg53/dg29/dff7ffffffffdffbffffffff8ff9g20/9g138/dg19/bg35/cg11/eg23/ag",
  "29/effeffeffffffffdg30/5feg26/eg35/3g35/eg23/bg11/eg18/5g40/dfffffbfffffbffbfff7g31/bg",
  "23/3ffdffeff2ff2g20/5fffffafffffbg14/6g47/bg98/dg11/dffdffaffbffffffffcffdg17/eff8ff8f",
  "ffffag173/6g11/6g35/eg20/eg32/cfffffeg29/effeffeg59/bffffffffbffbg32/9ffbg20/bg47/3ffb",
  "g26/3fffffbffffffdg64/affag23/bffefffffaffag158/9g17/ag35/cffdfff5feg14/bg14/ag15/7fff",
  "ffdg53/5g46/bffffffffeffffffffaffag32/aff8fffdg55/7g11/7g20/dg14/bfff5fffffdg10/bg14/b",
  "g12/"]

/-- Packed bitset 56 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask56 : Nat := sunMask% [
  "g224/6g26/7g17/7g26/7g20/7g17/3g11/eg11/6g23/2fffffafffffeg45/7g10/3fffffbffffffff7g23",
  "/7fff3g29/bfffffbg16/9ffffffffeffbffeg26/9fffffdff3ffffffff3g11/7g14/bfffffbffdg122/ef",
  "ffffffbfffefbfffeg17/efffffff9fffafffbfag27/bfag13/bbbfffffbfffffffffb3ff7g11/7fffffff",
  "f7ffffffff7g37/bb9fbg14/bffbff9ffbg14/bff7g29/bffffffff7ff7g32/dffffffbfbg13/baffffb37",
  "f7fff7f7ffffffff7fffff6ff7fbeffbfffffbg153/dg15/bg35/bfffefffffffffbfeg21/9fefbfbfffff",
  "dfefdfdg13/effeffeg25/d5g12/7feg37/dcdffffbfffffbg17/bffffffffeg11/effffffffeffffffffe",
  "ffbffeffffffffeg10/bfffeffffffffeffeg19/bbffffffff7g25/bfffbfff3g28/d9fbg23/7ffffffffb",
  "ff6g23/eff8g14/efffff6g29/7g14/ebfag11/efbf7feg17/efffffafbeff6fffbffffebfeffffffff6g1",
  "6/bfff3g11/bfffffffdfffeffbfffffeg23/9ffaffeffefffffafdaffeffffffffcg16/dffffffeg114/b",
  "fbfffbfafffffffbeffeg11/eg11/afffffffbfffbfffffffff3g22/effefbfbfbfffffff9fbffff9g10/b",
  "affffbb7g16/7g10/bg11/dg29/dg29/bbfffffaffeg33/dfbg50/2ff3fffffffb2ff7fb7ff7g20/2fffff",
  "effeffffffffeff6g20/affafffff7g115/dfdfffffffffdfffefffff7fffff6fff7f6g11/efffff6fdfff",
  "6fdf5fefff5f6g19/dfffefdg12/b9g16/effeffeg29/cffag39/bfffffdfeffffffff9dfffdfdfffb6fff",
  "fbfffffff7g10/7g10/9cffffff5ffffeg11/eg10/98dfffbffffffcdg17/dffffafffffag29/effffffbf",
  "fffabg10/eg12/bg17/9fbffdff7fdfdfffbg13/7f7g11/bfddffff9fff3fff5fffdf1g21/9fdfbf9fbfff",
  "fddff"]

/-- Packed bitset 57 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask57 : Nat := sunMask% [
  "g224/7g216/7g16/bg36/7g94/9fffffdg11/3g11/7g23/dg263/7g71/dg59/7g35/dffffffbg267/bg53/",
  "dfdg45/ddg12/7g39/dddg202/ddg64/9g66/bg53/bfffffbg10/7g359/dg16/bb7g27/bg11/dg66/bg36/",
  "dg52/7g16/b7g65/bg184/df5fffffdg21/dg18/b9g101/dg125/dg95/bg104/"]

/-- Packed bitset 58 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask58 : Nat := sunMask% [
  "g251/7g17/7g47/7g41/6g23/6fffffefffffeg62/bffffffff7g23/7fff7g52/dffffffffeg38/dffbg35",
  "/bfffffbg161/eg11/efffffeg44/bg41/7g47/bffbg17/bfffffbg14/bff7g29/bg11/7g65/7g23/7ffff",
  "fbg159/dg55/eg11/eg23/eg29/eg45/7feg38/efffffbg23/bg29/eg23/eg23/eg32/7g89/7g35/effag2",
  "0/6g29/7g33/7feg17/efffffeg17/eg29/bg11/bg20/eg23/bfffffeffefffffag14/cg23/eg116/bg29/",
  "eg23/bfffffffff7g22/effffffffbg14/dg125/affeg33/dg55/3g17/7g20/afffffeffeg11/6g23/afff",
  "ff7g224/bdg22/eg29/cffeg56/ddg34/7g11/cffffff5g28/eg11/eg29/ag29/eg59/dff7g23/7g23/3ff",
  "f5fffff5g25/bg12/"]

/-- Packed bitset 59 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask59 : Nat := sunMask% [
  "g458/bg36/3g29/bg22/dg47/dg11/3g11/7g244/bbg41/7g71/dg17/bg41/7g42/bg22/77g16/7fffffef",
  "ffffeg214/bg41/bg13/dg59/7g40/edg58/eg23/eg10/bg12/eg95/ddg64/ag120/bg141/dg187/7g22/e",
  "g16/9fbffffdg46/bg78/ag36/dg52/eg16/bg24/ag17/eg148/dg11/dg49/5fffff5g27/dg12/b9g22/eg",
  "78/dg10/dffffdg11/bg18/7g10/bdffffff7ffffeg22/9cffffbffffffeg29/eg36/bg47/9ffffdg54/5f",
  "ffff3g23/dg11/dff"]

/-- Packed bitset 60 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask60 : Nat := sunMask% [
  "g383/2fffffafffffeg62/bg32/7fff7g94/dfffffdffbg20/7g14/bfffffbg224/bbfffffbg13/7g11/7f",
  "fffffff7ffffffff7g38/b9fbg17/bg20/bff7g29/bg11/7g80/7ffffffff7ffeffbfffffbg209/eg11/eg",
  "23/eg15/dg13/eg45/7feg44/bg23/bg29/eg23/eg56/7g29/bfffbg28/d9fbg23/7g11/6g23/eff8g20/6",
  "g29/7g15/bfag41/efffff6fffbfffffbfeffffffff6g20/3g11/bg11/eg35/afffffefffffbg284/b7g10",
  "6/affeg33/dg70/7g23/3g168/dg13/efffff7fffff6fff7f6g11/efffff6fffff6fff5fefffdf6g38/b9g",
  "19/effeg32/eg182/eg36/bfffffbg23/bg47/7f7g11/bg11/3fff7fffff7g25/bg12/"]

/-- Packed bitset 61 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask61 : Nat := sunMask% [
  "g44/bfffffefffffag17/9g158/bfffffbffffffff2ffeg11/aff6feeffffffff3fbbg34/ag16/4f6fff6e",
  "fffffeg10/ef6g10/e7fffff5fffffefff4eefffcfcfff6effffdg11/ceffff6eg10/4affff5fffff6afff",
  "ffffffa6f6ffe6beffffffff3faeffffffff8ffeffa4affffce5ff8cecg15/cadfff6ag23/bbfffff3g23/",
  "7ff1fffff9fbbff3ffbffffffffbff3ff1fbg12/bg16/ag11/effffff6fffff2ffffbcg10/abffffa8ffff",
  "acffffbaffffedffffa8ffffbg11/a8g122/b8g19/3ffffffff6eg10/7ff7ffeff7fffffdg14/a8b1ff39b",
  "fffffffffbab9g14/b1bffffffbg14/33f3ff73bfffffffffbffbfffff1ffbfbbg11/5fff9b1fffbg17/bb",
  "fffffffffafag11/bdfffffeff3ff7ff1ffdg16/afff8facff5fbg11/a4ff1fbg51/affbffdffdg11/effc",
  "fffffffb8ffffbffffffcffeffag14/cg18/cfffffffag11/afffffffffebg17/b8fffffcffffbffffefef",
  "ffcfffffdbg10/cf9g21/5fffffffeffffe6fff7f6ff57f7g14/5g11/44eefffffffffceeg14/eceefff6e",
  "fffffffffa2effff3ffffffefffffffff32fffffag12/efffffffffafefff63fffff3fffff2efff3bg10/e",
  "aeg16/5g11/7fbg11/7g14/bff7ff9ff9fffffdff93bg17/bfffffffffd9bbfffbbfffffffffafaffffff7",
  "ffffafffffe6ffeffeg14/7ff6ff8fafff9fffff2faeffffe6ff9fb7g32/bfeffffaf2fff9fbffffeffffb",
  "fbg14/7ff7g10/eaffbag10/98efff5dg10/bdfbfffaefffffffffbceffffcfffffcf8fffffaffaffaff9e",
  "fcffffffffbfefffafeaffaffafffcfbffffecfffcefff9dg17/eeg117/e2affffaf2fffaaaffffe2fffff",
  "ffffaf6g10/a2g21/2e6ffabeag14/efeffff3bg22/efcffffeeff77g25/cffefecg35/dfff6eg16/bfbg1",
  "1/bffbefaff8ebcffffffffbfffffafa8ff8fa9ffbfbbfff8fcffeeeeff9dbg16/eeg11/bg11/bffffffff",
  "f3ffbg23/bffbfbfffbfbg10/dfbg14/bdfdffffbg16/1f7fff9bffffff6ff2ffeff23b6ffffffff3fb6ff",
  "2ff6ffaffefffffffff1f6g27/bg10/e2eg10/6eeffffeaff2fffffa2feg10/aafffffaffffffff73bbfff",
  "aeeffb7bfff3bbfffffffffbbbbfffag10/b2affff1f3g10/e2ffffffff22b6g20/dffdfff4eefff8e6ff8",
  "0ag15/89a8fff6eg117/bfbffffffefff9afffffeaffbafaffbbbdg16/aaffffa8ffb9bffffaeefffcf8ff",
  "bbbg10/8b8g14/eeeffffff3fffeeffffff3ff3ff3ff2eb7ffffffff3fa3ff6fe7ffbfbbff7bbffffee7ff",
  "bbb3ff3bbg10/eabfffbffffffff"]

/-- Packed bitset 62 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask62 : Nat := sunMask% [
  "g248/7g17/7g11/3g54/5f7g41/7fffffffff5fffffdg23/dg23/5fffff7g40/dfffffb5g29/dg64/1ffff",
  "fdfffff3ffbg29/bg35/7g29/dg41/dg143/7ffffffff7g11/7ff7fffff7g38/bff9g38/7fffff7g11/bff",
  "bg23/7g53/dffffffffbfffff7g29/5g17/1g188/9g41/9g243/7fbg29/7g14/93g28/d9fbg23/7g11/7g2",
  "3/7ff9fffffdg14/7g53/bg26/7ff7g14/bg17/5g44/dg53/dg279/7g25/dg41/dg38/bg17/bfffffbff9f",
  "fdfffffbffbfffdfdffffffff9dg118/bdfdg21/5f7g11/7fffffffff7g13/7fffff7g15/dg53/7g10/3ff",
  "ffff7g13/bfffffbffffffff7bfbg14/3bg10/bbfbg21/5g53/5g178/bbg25/bffffffffbbg16/bg12/bfb",
  "g44/7g11/3ffbff7ff7fffffffffbfffffff7g36/"]

/-- Packed bitset 63 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask63 : Nat := sunMask% [
  "g239/bffffffffeg17/6g14/bg77/eg23/eg11/cg68/eg11/bg11/8g107/bffbfffffbg29/bg35/6fffff2",
  "fffffcg11/bfffffcfffffcfffffag29/bg122/bg29/eg101/3g17/bg11/bg53/eg23/bff7ff9ffdg20/8f",
  "fdg20/9g53/eg32/ag11/eg20/eg38/ag35/cg11/eg23/bg21/5fffffffeg11/6ffdff7g56/eefffffeg10",
  "/abfffffbg16/3g29/affffffbg16/bbg10/ebg17/7g25/7g17/7ffbffdfffffffff3g29/bfbfffbg19/7g",
  "11/6g20/7ff6ffafffffbg14/6g80/7ff7g32/7g44/cfffffaffefffff9ffcffffffffbffffffffeffaffa",
  "fffffbg14/9g137/eeg13/efffff2g11/6g11/6g21/2f6g20/effffffbg25/cfffffeff77g25/cffeffeg3",
  "9/eg17/bfbg11/bffbefeff9g11/bg11/9ffbg20/9dg52/3ffbg26/bg35/bg24/3f7g11/6ff2ffeffag11/",
  "3ff6ff2ff7ffaffefffffffff7g29/bg148/eff6g23/dfff4fefffefeg20/ebfafffeg118/bffffffffeg1",
  "1/afffafag23/efffffafffbfffffafeffffffffbbg11/afbg14/eefffffff7g11/3fffff3g14/bffbg11/",
  "bfffbfffffeg10/3bg11/efbfffbffffffff"]

/-- Packed bitset 64 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask64 : Nat := sunMask% [
  "g266/eg110/5fffffefffffefffffcg62/bg29/dffffff5g67/7g32/dffbg20/7g14/bg35/6g11/eg17/cf",
  "ffffcfffffeg173/7fffffffffeg10/7ff7fffff7fffffdg32/bafbg38/7g17/bg89/bg29/effdg20/dg15",
  "8/eg35/cg11/eg23/bg29/eg45/4feg26/eeg70/eg35/eg44/7g17/7g15/3g29/bfbg23/7g11/6g23/6ffa",
  "fffffdg14/6g45/afag15/bg16/7ff7g11/ag20/7g44/cg17/eg17/afffffefffffbg161/2g11/6fffffff",
  "ffef6g11/ag21/2f6g20/eg38/efff7g25/cg63/bfbg14/befeg26/dffbfffffbg14/ddg52/3g65/bg24/7",
  "f7g11/6fffffefff7g13/6fffffeg185/6fffffffffefeg23/dfffffffffeg25/ag131/eg11/efffbfeg29",
  "/8fffbfffffbfeg21/bfbg23/7g14/7ff7fffef7ffffffff3ffbffeffffffffbfffffffffef7ffffffff7g",
  "12/efbg12/"]

/-- Packed bitset 65 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask65 : Nat := sunMask% [
  "g50/efffffeg17/9g158/bg29/bff6fefffffffff3fbbg51/4feg10/eg23/eg16/6fffffcfcg21/eefffff",
  "eg36/7g26/9fffffbffffffffdff9ffdg161/6fffff6fffffeg10/ebffffafffffbffffffeg10/a8ffffbg",
  "11/aag143/bffffffffeg17/eg23/effdffbfbfffffffffbfbg39/73g16/bg11/bfbg16/9bg23/bg23/bff",
  "ffffeffbg25/bfff8fffff5g13/beff1g77/efffffffbfffffbffffffcfffffeg14/eg26/eg11/ag28/bg1",
  "6/efefffdfffffdg11/efbg136/eg10/3g28/affffff3fffff7fffff3efff3g11/ebg138/affffff6fffff",
  "eg17/6ffbfafff9g13/e6ffffb7g47/bffffeg21/7ff7g14/bg13/efff5g14/bg29/8g11/efffffeg10/eg",
  "16/dfbffffecffffeg23/eg126/effffaaffffe2g11/eg10/e2g21/6e6ffefeeg14/efefffffbg29/eeff7",
  "7g106/befeg14/bfffffafafff8fbfffbfbbg14/9dbg17/eg63/bfbg33/bfffffffbg16/7g238/eg23/dff",
  "ffffeeffffeeffffeeg15/ebag132/effffafffffeffffafeg22/afffffbfffbbbffffeeefffefeffbfbg1",
  "0/abag28/effffffbffbffbg14/bfebffffffffbffffffbbfffffffffbbbfffbfbg25/"]

/-- Packed bitset 66 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask66 : Nat := sunMask% [
  "g12/4040f122623200443880f03280f238f351714f423fa8ccbff3623295513900c03075557fffffff5444",
  "7400cf318ff8fdff51ffffffff8fe8f80f4f200f4020cf44678ff0a80f406f0f402fafccbfffe3620f4221",
  "1fd131g12/1f40340ffff1g18/31dff1a8dfac344fa0b15ff3ffffff2f6fe0ffffffeccffff26fa2204fa0",
  "f0cfbg13/304fa0a2cff1fffffdg12/b8c8ff1040a8144020d04222d0ff293240e41f40ffb8ccbff2622f1",
  "0482fffffffdfddffffffff1040205ccf65bffaff9171ffffffff8042f080402080f4208f4022c0ff28a26",
  "266fff22fa8ccfff2622280c024f1d131d555ffffffff90402080cff18ff8f9g108/b171g14/3042f23151",
  "f3a8f0fff0f0faaecffaff48ffa8ccfff262f22240f22fc0f2755fffffffff30c3f222eff3affafad7d5ff",
  "ffffff44cff444c46f55d5f5d5c466dffd7f46c4644fc46fecccfffee66e44c46546c4645fd5ffffffff5f",
  "c4644fcf65cffcff99fbffffffff88c8f8c8c8a8ffffff89c8aa8ffaaacac8e8cfccefaaccbfffffff8cc8",
  "ff8ac9acg12/98c8af9bdfb99ff8f89fd1ffffffff4fc4f42fc4200fc0208ad022a2ff6803c2602fe22faa",
  "cfbfffe322ffffff02c1f057f57fffffff12f02002ff21ffffff91d1ffffffff00d8f222f22200d02299d9",
  "fb98f02affffff0ff06fa8dcbff2f22f02d023ffffff55d57g19/affffaf15g10/44ff4f14f24ff4f20f04",
  "f23f4ff6cf64f60ff6f2ff8dfbffffffffa5ff0f4cf20g14/5ff1f0cf21fffff8f151g14/4053a00051a18",
  "051a2f0f1aa1371f1ff51afaadfffff73a20059a000d1a075d5ffffffff1051f208dfafffffffd1f5fffff",
  "fff804cf0ffffff8f4562915533c0f428c644648f442fa8cfbff2662f80542080d424dff57fffffff9f442",
  "080cf218ffcf8b77fffffffffa26ff2a26f72a26f66g12/a26ff2af6f6feaeffff2ef62a66f62a2eff2f77",
  "fffffffffb26ffaa6ff67affffag108/9151ffffffff2273ff405f608fdbecffffffaaf36a2271604f516f",
  "e8ddfff2736200516000d164ddddg20/8ff9f8f5f1g10/48f2fcc8eff55462f66662f4f2eaf75177ff406f",
  "fefcfff6626affc8faf5f17ff557fffffffff44062ffcf63fffcfef777ffffffff5f57ff57557ff7777fd5",
  "557fddffff57557f5f557ffddfffffffff555f7ffffffff5577fffffffff557f55dfffffffffb171ffffff",
  "ff00e0f00f6020f06024806f6289f8e88ae8e80f6c2fa8ecbff27222f0602044e664g12/50602200ef218f",
  "f8f8ff7fffffffff6e62f2fa6f222af222aaf222aaf32e2a62622f622faefebffaeaae2a6322aaeaab7f77",
  "7fffffff3a62223bff33bffbfbdg11/0fe1f40f61a4af67a68f61a68ff9ac1f71ffcfedafaffdbfff63a60",
  "fe1a68fe1a45f77ffffffff5f65f62fefa78ff9fd995fffffffff00f0f2ffffff004022a14fa680f23a024",
  "fef0f402faaccbff2622200402f08c1225f557fffffff10442244cf67aff8faf373ffffffffb373f311513",
  "1ffffff995133ddf57d3373f31ff33fb9ddbfffffff1f593fffffff777f7fffffff55557599dff9dffdg14",
  "/99ddff91517f9f517f9f513f93f13fb3737f9f5dbffffffff3733fbbfbff99d13fd5577fffffffff513f9",
  "1df3f9fffffd155ffffffff4044f044447444f465c0642fc4f468dbfdf9g13/36e23ffcfa840c5af5755ff",
  "ffffff54c46440cf21dffdf9bffbffffffff88caf9ecfeecffffff88caaaeafaaa8efae88ffbafa8cebffe",
  "eeeeffffff88eaacdddg15/cccffd8ffff8g108/bf51ffffffff6fc0fc2f40282fc038af402aaff0286f46",
  "6c2f402fefefbfffe22a2f622affc46eff777fffffff3f4068afcf39aff8faf151ffffffff4444f44040a0",
  "c8f8a8ffffffd1f1bdcaeae8ffffffe8ccfff2f2a2ffffff48c0afddddffffffff7f40f041cff1cff8f8"]

/-- Packed bitset 67 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask67 : Nat := sunMask% [
  "g12/0040f122623200403080f03280f038f351710f403fa8ccbff2623211513100c03055557fffffff5444",
  "7400cf318ff8f9ff51ffffffff8fc8f80f4f200f4020cf44678ff0280f406f0f402fafccbfff63220f4021",
  "1fd131g12/1f40300fdff1g18/315ff1a8cfa8204fa0b15ff3ffffff2f4fe0ffffffeccffff26fa2204fa0",
  "f0cfbg13/304fa020cff1fffffdg12/98c8ff10402010402090402290ff291240601f40ffb8ccbff2622f1",
  "0402fffffffdfddffffffff10402054cf65bffaff9151ffffffff8040f080402080f0208f402280ff28a26",
  "262aff22fa8ccfff26222804020f1d131d5557fffffff90402080cff18ff8f9g108/b151g14/2040f23151",
  "f3a0f0fff0f0faaacffaff40ffa8ccfff262f22040f22fc0f2755fffffffff3041f222eff3aff8fad5d5ff",
  "ffffff44cff444c46f55d5f5c4c466dff57f46c4644fc46fecccfff6e66644c46544c4645fd5ffffffff5f",
  "c4644fcf65cffcff99f9ffffffff88c8f888c8a8ffffff88c8aa8ff8a88ac8e8cfccefa8ccbfffffff88c8",
  "ff88c9a8g12/98c8af99dfb98ff8f89fd1ffffffff46c4f40fc0200fc02082d02282ff2802c0602fe22faa",
  "cfbfffe322ffffff02c1f057d57fffffff12f02002ff21ffffff91d1ffffffff00d0f222f22200d02299d9",
  "fb80f02affffff0ff02fa8dcbff2f22f00d023ffffff55d57g19/affffaf15g10/44ff4f04f20ff4f20f04",
  "f23f4ff6cf24f60ff4f2ff8dfbffffffff05ff0f0cf20g14/5ff1f0cf21fffff8f151g14/0051a00051a18",
  "051a2f0f1a81351f1ff51afa8dfbfff73a20051a000d1a05555ffffffff1051f000dfafffffff91f5fffff",
  "fff8044f0ffffff8f452091553380f428c644648f442fa8cdbff2662f80542080d420dff57fffffff9f442",
  "080cf218ffcf8b37fffffffffa26ff2a26f72a26f62g12/a26ff2af6f6faaeffff26f62a26f62a2eff2f77",
  "fffffffffb26ff2a2ff63affffag108/9151ffffffff2273ff005f608fd9e8ffffffa2f36a0251600f516f",
  "a8ddfff2736200516000d160ddddg20/8ff9f8f5f1g10/40f2fcc8eff44062f66262f4f06af75173ff406f",
  "fcfcfff66262ffc8faf5f17ff555fffffffff44062ffcf63fffcfef777ffffffff5f55ff55557f77777fd5",
  "557fddffff57557f5f557ffddfffffffff555f7ffffffff5557fffffffff557f55df7ffffdff9171ffffff",
  "ff0060f00f6020f06020806f2288f8a88ae8e80f602fa8ecbff27222f0602044e464g12/10602000ef218f",
  "f8f8ff77ffffffff2a62f2fa6f222af222aaf222aaf32a2a62622f622faafebffaeaaa2a6322aaeaab7f77",
  "7fffffff3a62223bff33bffbfbdg11/0f61f40f61a42f63a68f61a68ff1ac1f71ff8fe9afaffdbfff63a60",
  "f61a40fe1a45f75ffffffff5f65f42fefa78ff9fd915fffffffff00f0f2ffffff004022804f2280f03a024",
  "f6f0f402fa8ccbff2622200402f00c12255557fffffff10402244cf678ff8fab373ffffffff3373f311513",
  "1ffffff915133d5f57d3373f31ff13fb9ddbfffffff1f513fffffff777f7fffffff55557599dff9dffdg14",
  "/99d9ff91513f9f513f9f513f91f13fb3737f9f513ffffffff3733fbbfbff91d13fd5557fffffffff513f9",
  "1df3f9fffffd155ffffffff4044f044447444f465c0442fc0f428dbfdf9g13/26623ffcfa840c52f5555ff",
  "ffffff54446440cf21dffdf9bffbffffffff88caf9ccfeecffffff88caaaaafaaa8afae88ffbafa8cebffe",
  "eeeeffffff88caa8dddg15/cccffd8ffff8g108/bf51ffffffff2f40f82f40282f4038af402aaff0286f44",
  "6c2f402fafcfbfff622a2f622affc46cff777fffffff3f40282fcf39aff8f8f151ffffffff4444f44040a0",
  "c8f8a8ffffffd1f1b9cac8e8ffffffe8ccbff2f2a2ffffff40c0afddddffffffff5f40b040cff1cff8f8"]

/-- Packed bitset 68 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask68 : Nat := sunMask% [
  "g12/dcedffffffffdcfdffdffdg10/ddfdffeffffddfffffefffffffffdcfdfdfdddfffffffffcfdfdfeeg",
  "21/efedff7ffff7ffffffef4df7ffffffffdfffffcdffefddffffeff77fffffffddfdg15/dfd6ffffdg18/",
  "7dfff7fefffffccfeffd5ff7ffffff7ffff5ffffffeddffff6fff7g24/7dfff5g25/eecfff6ffffdc46ffd",
  "54ef7ddfffff7d5f7ffd5fffdfffffe6efffdg23/df5effeeg243/76fff7777fffeef6fff6f6g10/eeffff",
  "fffffe66g14/777g10/effff6feg21/4cefffffffff5fd5ffd5c4ffdfffff57d5ffffccffeffcffffe6ff5",
  "fd5ffcecdg17/4ff5feg21/cceffffeg20/efffffffffcfffeg17/decffdg13/dffeg25/4ff5f7fff7f76f",
  "cfefced5f7f6ffef57dff5fff7ffefdg15/dfeffd7ff5ffffffff7effe5fffffdg18/5cfcf776f7f7fddcf",
  "ffdddfffcfceg10/cfffffffff6f6g14/7fd5g39/ceg11/7ffffffff7ffffefffdff5g20/dfffffeg22/eg",
  "29/efffffcfdeffffffffcfdeffffdfdffddffffdg10/dddfffeg17/cfdfffdg23/eecg11/dffffdffffef",
  "eefffdffffffdffffdfffffeeffffddfffefcg17/ceffeeg21/eefff7f7fff7e77feg14/7fff7g13/eg17/",
  "7g16/e6g130/7ff7g23/7ff7ff7f7ffd7fffdddg11/7ffddfdg46/7g10/55feff66ff7f4ffeff7dff7ffeg",
  "28/55g39/5ff7g14/ddfdffddffffdffdfffff7fffdg10/5dg11/dg16/7g23/5df5f7fffffff575fff7fff",
  "ffdfdffdffffdfffdg15/df5ffddfffdg12/7dffff55fffdg128/edfffff7ffff77ffff65f7g14/edfffff",
  "dg16/efffff77g11/5f7g25/dfcfffffffff5cceffdfffff5fffff7dffffffcffffdcffffeefffdddfffdc",
  "dffffddg15/deg24/7ff7ff7g14/dffdg11/7ffffddffffffff5fddffffffff7f7fffffffff7ffdffdg24/",
  "dfdfffff7ffdf75ffff77fff7f7fffff7fffffdg27/57g15/d5g23/deefffefffff5f4fff566fff4f5ffff",
  "fdfdg13/76eg15/755fffffffffdf4fdf6effdg36/efeg21/eg17/cdeg21/cdeg129/efeeffffffffefeff",
  "fefeeg17/eg22/eeg17/effefeg21/6ffef776ffffeefeeg32/6feg32/77g10/"]

/-- Packed bitset 69 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask69 : Nat := sunMask% [
  "g50/eg11/eg10/eg17/efffffeeg63/efffffffeg64/efffffeffeg25/effffffeg61/efffefffffeg36/e",
  "eg30/effeeg264/eg10/eeg10/eeg34/eg157/efffffffffeg43/eg37/eg12/effeg13/eg36/effeg28/ef",
  "ffeg17/efeg11/efffffffffeg394/efffeg67/eg267/eg441/eg400/eg77/eeg63/eg17/eg23/efeg132/",
  "eg35/eg41/eg33/effffeeffeg32/eg46/"]

/-- Packed bitset 70 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask70 : Nat := sunMask% [
  "g120/efffff7g11/eg23/eg10/77g10/dg18/6g28/7ffffffffcfffffdg14/dffffffffdffffffff7g29/7",
  "g36/dfcfffffffffdffffffffdffffd5g10/6eg29/5ffffeg243/7ffff7ffffffeg31/67g14/7f7g15/efe",
  "g21/cg11/dfdfffffcfffdfffffffdfffffcfffefffffffefffdfffffcfcg21/7feg49/efffffffffcg21/",
  "dfcffdg16/eg28/7g62/7ff7ffffffff7g34/77ffff7fffdfffffdfffffceg10/cg26/7ff5g173/dg29/dg",
  "23/dg134/effff7fffff7eg71/eg134/7g35/7fffffdg11/7fffffdg72/efffffffffeg29/7g39/dff7g14",
  "/dg14/dg50/7g23/dg83/7g170/dg22/effffff7g11/5f7g138/7g17/dffdg16/ddg20/7g11/7ffdg38/df",
  "fdg23/dg83/dffffeffffffdfffffdfdg14/7g17/7g12/4ffffeg41/eg41/eg216/eg17/effffeg117/"]

/-- Packed bitset 71 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask71 : Nat := sunMask% [
  "g13/cg11/eg18/dffdfffffffdffffffeg16/dg11/cfffffeg22/efffff7g11/efeg21/efffffffefff7g2",
  "9/6g23/7ffff7fefffffeefeg25/effffff6fff7g24/7g30/efdfffeffffde6g10/dffffffddffffd5fffd",
  "ffffff6efffdg23/df5effeg244/7ffff77f7fffeffffffff7g22/67g14/7g17/6g159/efffffffffcfffe",
  "g17/dfdg16/dffeg25/7ff7f7fffff77g12/7g40/7ff7ffffffff7g29/7ffff77ef7f7fffdfffdfffffefe",
  "g11/cfffffffff6f6g14/7ff5g159/effeffffffffeffefffffffffdg40/eg136/effff7fffff7ef7feg67",
  "/eg131/7ff7g35/7fffdfdg11/7fffffdg72/efffdg75/7ff7g29/dfffff7g44/7g37/7dfffffffffdfdg1",
  "1/dg15/df5ffdffffdg12/7dffff75g133/dfffff7ffff77g23/dfffffdg23/7g11/7g137/7ff7ff7g14/d",
  "ffdg11/7ffffddffffffff7g11/7g11/7ffdg27/dfdg35/dg27/5g17/dg23/dfffffefffffff6ffffeffff",
  "5f5g21/77g18/5fffffffffdfffff6g40/efeg21/eg17/cg23/edg144/eg24/eg23/eg17/eg26/6fffff7e",
  "ffffeefeeg32/6feg32/7g11/"]

/-- Packed bitset 72 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask72 : Nat := sunMask% [
  "g138/eg23/eg81/eg93/eg11/eg71/eg255/eg67/eg23/eg17/eg17/efffefffffffefffffffffeg49/eg2",
  "5/efffffffffeg43/eg37/efffffeg23/eg93/eg81/eg25/eg307/efffeg327/efffffffefffffffffeg39",
  "5/eg155/eg275/eg47/eg35/eg41/eg197/eg11/efffefeg103/eg79/"]

/-- Packed bitset 73 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask73 : Nat := sunMask% [
  "g125/d5g11/cfffffcfffecg12/eg11/4fffe55ffff5g12/dffffe7g25/dfffffdffeffffffffdg14/dfff",
  "fffffdg11/7fefffcg20/6g32/cffeffffffffeffedffffdfffdfdff76fffffcffffffffdg31/cffffffeg",
  "236/7fcff6g17/efffffffffdffeffdg14/7fc5f67f5g14/e6fefffeg19/cffc5fceg32/efdeffffffff4f",
  "e6ed5fc6fcdfdfffffffffdff6efffefeg21/dffddfdffeg28/efeg11/cfffffdfdffcg16/efffdfffffff",
  "fcg20/eg13/efffffeg10/eeg21/e7fffff7g11/7efffffeg24/7fffef6ffffffdfdfffdffceeffffffdff",
  "4ffefdcffffffffcff4f7ffffffdfd5g20/effffeg14/7ff5ff4g19/eg11/efffdg11/7ff5fffff6g22/ef",
  "fffffdg138/dfdfffcffefeffdfffdf75ffffdg12/4eefff4f6dg11/dff4f7efefeffffffeg14/6ffeff7f",
  "feg30/eg13/6fefffeg20/eeg10/eg122/7g30/dfdff7fffffdfffffffff5f75f57fdff5g44/6fffffeg11",
  "/efefffffeg11/eg15/eg11/7g41/5fff5f5fffffffffdfdfffdg13/7fffffdfffffffff5f7g11/57g11/d",
  "ff7g25/efff7f7ff7ffffffefffeeeffeeeffffffff7eeg15/66ee7fe7f6g15/eee7fffffeffefeg14/6ff",
  "eg12/effffefffffeffffff7f7fffeffeffffffff6f67e6ffffffff77g40/efff5f7dfeg12/cffdfefffff",
  "fdffdefeg13/e5efdfeffe5f77ffffffff5ff5fefffffffffdfdg122/7fffdfddffffffffdfdfffdffdg16",
  "/ddg32/5ffdffffdg30/dffffffffdg17/df7dg23/5ffdf77g11/5ffffffffdg127/cg17/cg15/dfffffff",
  "feg16/eeffdfdg149/efffff6eg10/efeefffeeeffffffff77eg15/7feefffefeff77g11/6eeffeffffffe",
  "feg14/4fffff4dg19/dg14/dg23/ddg11/5f6ffcffffffdfc"]

/-- Packed bitset 74 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask74 : Nat := sunMask% [
  "g126/7g11/efffffefffecg12/eg11/6g10/5g18/7g34/effffffffdg14/dffffffffdg11/7g26/7g35/eg",
  "12/dffffdfffdfdfff7g46/effffffeg236/7ffff6g27/dg22/c5ff7f5g14/eefefffeg23/5ffeg32/effe",
  "ffffffffefefffdfceg17/eefffefeg25/dg35/eg11/cfffffdfdffcg16/efffdffffffffeg75/7fffff7g",
  "43/7fffef6ffffffdfdffffffceeffffffdffcffffdcffffffffdffdg10/d5g25/eg40/eg11/eg15/7g31/",
  "effffffdg140/dffffffeffffdffffff5ffffdg12/5fffff4g17/4g28/6g53/6g27/eg10/eg122/7g41/df",
  "ffffffff7f77fffffff5g44/7g17/efefffffeg11/eg15/eg11/7g41/7g15/dfdfffdg19/dfffffffff5f7",
  "g11/5g15/7g133/6g15/effffefffffeffffff7g17/6f67g10/77g40/effffffdg29/dg17/7ffffefffff7",
  "7g11/5g11/dg128/dffdffffffffdfdfffdffdg16/ddg32/5ffdffffdg30/dffffffffdg20/dg23/5ffff7",
  "7g11/5ffffffffdg127/eg17/eg24/eg16/eeg154/effffffeg10/effefffffeg33/efeg15/effffefffff",
  "fefeg21/dg19/dg39/dg23/dfc"]

/-- Packed bitset 75 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask75 : Nat := sunMask% [
  "g174/dfffffdffff5g53/eg23/dg83/eg23/dg294/7ffff6g17/eg12/eg23/7g23/eg23/5g35/eg17/5fff",
  "fddg15/eg67/eg11/dfffffdffffdg16/eg12/cg144/dfffefffffffdfffffeg11/dg11/dg23/effffeg40",
  "/eg11/eg24/eg174/dg11/dg29/dg52/eg30/eg40/eg11/eg155/dg24/7ffff5g395/eg12/eg76/eg12/ef",
  "fffeg10/efeg22/eg12/7ffffeg138/dg17/dg53/7g281/dg29/dg352/c"]

/-- Packed bitset 76 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask76 : Nat := sunMask% [
  "g125/d7g11/cg23/eg11/5ffff7dffff5g18/7g34/eg23/dffffffffdg38/eg35/eg11/efffffdfffdfdg5",
  "7/eg236/7ffff6g17/efffffffffdffeg19/e5ff7f5g15/efffffeg22/c5g35/eg11/7fffffdfeffcg16/e",
  "fffeg26/dg36/eg11/dfffffdffffcg16/efffdffffffffcg75/7fffff7g11/7g31/7g12/dfdfffffffeff",
  "fffffdfffffefdfffffffffdg13/dg21/effffeg17/5g53/5fffffeg29/dg138/dfdfffdffeffffffffdff",
  "dg17/7fffffcg17/6g31/eg36/eg41/eg10/eg153/dfdff7fffffdg12/7fffffff5g62/efefffffeg99/dg",
  "23/dfffffffff7g14/7g56/efffefefffeeffffffff7eeg16/7fffff7f6g15/eee7fffffeffefeg17/eg12",
  "/effffefffffeg24/7ff7f7ffffffff77g49/eg45/7g23/7feg138/dffdffffffffdfdfffdffdg16/dg33/",
  "7fffffffdg59/7g29/7g167/eg47/dg174/eeefffffffff7eg22/efeg15/6efffeffffffefeg81/dg23/df",
  "c"]

/-- Packed bitset 77 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask77 : Nat := sunMask% [
  "g125/dg12/eg10/dg35/5g53/eg23/dg83/eg12/dffffdfffffdg18/dg275/7ffff6g17/eg36/7g16/efff",
  "fffeg22/d5g35/eg17/dffffcg12/dg34/ddg33/eg13/dfffffdffffcg29/eg34/efffffeg11/eg41/efff",
  "ffeg24/7g12/dg35/dg40/eg17/dg22/eg11/eg47/effffffdg239/eg83/eg155/dg29/5g64/efffffeg11",
  "/eg85/dfffffdg29/dg179/effffeg108/dffffeg12/eg17/dfffff7g11/5g143/dg11/dfffffdg53/5g48",
  "4/efffffeg35/eg29/eg107/c"]

/-- Packed bitset 78 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask78 : Nat := sunMask% [
  "g120/effffc7fffffffefecefffffefffecffffff6f6fffefffffffefe66ffff5fffff5g14/effe6g23/75",
  "fff7fffffef76fecfddg14/dffffffedcffff77fe6fffff4f5g16/7d6fe7g34/eedf6fe5ffeffeffffedff",
  "fdfddf55ffffedffff66efdffdg10/dfffffffffdf44e6g12/dg11/cffffcfffff6cffff4efeffecdfffcg",
  "12/edcfffff6ff6cdfff5fddffdg12/df4ff6g121/7f5g14/77f7f67775f7edfffffdfdg11/dffedfdffff",
  "67f6ffffffefc5fe755g10/dc7f667g10/d7g16/77ffef5fffffddcg11/dfff4fcfffefffffffefef4dfff",
  "fc7cfeg13/dfcfefcg23/ddfffdg12/efefffcfffeeffdffdcfcfffefeg15/cfcfecg12/ddcfeg16/7g11/",
  "5f5fff7f7fff5f5ffdffffffffdffdffdg25/7d7f5f7f7g11/5f7g24/effff6ffffe6effff6dfdfffffffe",
  "effffffcfffffefdfffffffefcg13/dg28/7g17/7ffffffeff4fddffffdg12/effffdg15/5f5fff6g14/df",
  "fff7g11/7f7g15/7f7f6fffff7cdfffefdfdg11/5ffeffffffff7ffcdfdf6e5f5f6fff5fffffffffdfdffd",
  "dg119/7g10/e7fffef7ffffe76ffeg24/efeffffffffefffffeefeffff77g11/7fffe7g119/7g10/77f7ff",
  "f7fff6cfffecffffffefffeeffffffff55fffdddffffffef4df5f4e5dde5g31/7g15/7ffffeff77feeffff",
  "fffdffeeg19/7efeefffffff5fffff55g10/d5ff7g13/7f7ffffffff5ff7fffffffff777ffdddfffddffff",
  "ffddff7f77fffddfffffffff5dg11/557g14/55g11/7f7ffffffff45f5fffffffff76ce4edefffcdfdecff",
  "fdfdcf6cfffffffff7ffe6fdf5f4c5e6e5g12/5d64e667g22/6ff7feffffe6efffeeeffffeefffeeffffff",
  "7f7g15/6ff7f6efeeef7f77ffffffff7f6fef7g26/dfffff7e6ff77f7g21/dfffffdg11/5ffffefefff77g",
  "10/75f7g25/dfdffffffffeffceeedcffeefffffffdfffffeeffefccffffeeeeedfdffefefeeffddg10/cf",
  "eeedg28/7g11/dfffffdffdfdg14/ddg20/7g11/5f5dffdg24/dfdfff7ffffdf75ffdfffffdffdffffffff",
  "df7dg20/dff5fff577g14/d5g11/7g11/5fffcf7fffef7fffffdeffffdfffcfffffdg13/77ffffffffcf5d",
  "ffff75g10/dcffef7g40/ddeffffffeffffffffdfffffffeeffffeefffffffffdeeg20/ddg140/eg17/eef",
  "ffffffffeg10/effffffffefffeeeg14/eeeeg13/7fdfffffffff7fdffffffe6fffcecg17/dfffffffffcf",
  "ff7feeefffffffffdfffffdg26/"]

/-- Packed bitset 79 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask79 : Nat := sunMask% [
  "g120/efffff7g11/efffffffffedffffff6fefffefffffffefe77ffff5fffffdg18/6g23/7ffff7fffffff",
  "fefeg25/efeffff77ff7g24/7fffe7g36/df6fffffeg15/dfd5g10/6eeg28/deg481/dfffefffffffcfcff",
  "feg17/cfcffdg13/dffeg28/5f7fff7f7g17/dg35/dfff7g11/5f7g29/7fffff7g24/dg31/dg98/5g66/eg",
  "23/eg11/dfffffeg23/dg131/eg11/e76g52/7g16/e7g130/7ff7g34/dfffffddg11/7f7fffdg57/77g10/",
  "dffeg20/7ffeg14/75g10/dfff7g24/7ff7g32/7ff7g14/5g29/7g37/7dffffffffdg11/dffdg17/5fddff",
  "ffdg12/7fffff7g23/6ff7fffffff7efffefefffffffffefffffff7g20/7f7ffffff7ff7g14/7g32/7f7ff",
  "77g53/7g11/7f7g138/7g17/dffdfdg14/ddg20/7g11/7ffdg27/dfdg35/dg20/dffdfff5g16/ddg35/7ff",
  "ffffeffffdfffdg19/77g17/7g10/dfffff7g42/effffffeg16/eefffffeg10/eeg20/dg170/eg23/eg17/",
  "eg41/eeg32/7feeg43/"]

/-- Packed bitset 80 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask80 : Nat := sunMask% [
  "g125/d7g11/efffffeffffeffffff6fffffeg11/6ffff7fffff5g18/7g43/dg23/dg74/effffffffeffeff",
  "fffdg285/5g14/7ffff6g27/dffeg19/c5fe7f5g15/6g29/7g11/dg17/dfffffeg11/4fffffdfcfeg17/eg",
  "30/dg36/eg17/dfdfecg16/eg88/7fffff7g11/7g26/effff7fffff6ffffffdfdg15/cfffffffdffffffff",
  "fcg13/dg59/dg38/5fffffeg60/dffffffffdg11/dg14/dffdfffffdg194/eg41/eg131/7g37/7fffffdff",
  "fffffffdffff5ffdff5g110/7g30/7ffffffff5g17/dfdfffdg13/7fffffdfffffffff5g13/57g14/7g23/",
  "6g17/efefffeffffeffffffef6eg17/7feffe6e7g15/eeeg29/eg12/effffefffffeg24/6ff7f6ffffff7f",
  "77g49/eg45/7ffffffefff77g11/7g152/dfffffdffdg38/7g11/7g47/dfffffdffdffffffffdf7dg20/df",
  "f5ffff7g165/dfeg41/eeg181/eg29/efffeeeg15/eeg16/dg71/dfffffdg26/"]

/-- Packed bitset 81 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask81 : Nat := sunMask% [
  "g120/efffff7g11/efffffeg11/6fffffeg10/76ffff7g24/6g24/7g42/effff77g31/eg35/efffffffffe",
  "g29/7ffffffdg10/dg11/cceg25/eg19/efffddfffdg13/ddfffff7fffcdfffdffdffdg14/4ff7g138/7ff",
  "ff7g30/efffffff7ff7ffffffffcfff777g11/cff76g151/eg15/cfefffeg17/dfefedg13/dffeg88/7fff",
  "7f7g11/5g26/effff7fffff7g24/cfffffffdg23/dg64/dg12/effffdg15/5fffff7g14/dffff7g40/efff",
  "fffdfdg11/dffeg11/cdfdfffffdfffffdfffffffffdfdffddg174/eg22/77g16/7g131/7fffffffff7g32",
  "/dg14/5fffff5g47/7ffffeg14/dg42/7g10/d7ff7g24/7g24/dg17/dg10/5dg11/5f7g14/77g22/eg17/e",
  "fefffcdg10/cfecg17/dfddfeeedg13/decefeg33/e7ffffffeg35/eff7f7ffefef7ff7g48/eg53/eg15/7",
  "7g44/eg19/eeffefcfffffffffedfdg10/ddg14/edg28/7g17/dffdfdg36/7g11/7f7dffdg24/dg22/dg11",
  "/dg23/dff7fff5g16/d5g23/7g18/eg28/77g17/7g16/7g42/eg15/dfffffffeg18/eg162/eg28/eg23/ee",
  "g15/eeg27/7ffffffffe7g84/"]

/-- Packed bitset 82 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask82 : Nat := sunMask% [
  "g126/7g11/efffffefffedffffff6fffffeg10/76g10/5g18/6g28/7ffffffffeffdffdg14/dffffffffdf",
  "fffffff7g29/7g36/dfeg18/dfffff7g10/7g30/dg248/7ffff7ffffffeffffffffdg11/dfffffdffff77g",
  "10/c5ff7f5g15/6g29/7fffffdfffffffcg15/efefffeg11/4fffffdfcg19/efdg51/efffffffffefffeg1",
  "7/dfcffdg16/eg88/7fffff7g43/7fffff7ffffffdfdfffffffefffffffdfffffffdfffffffffdg13/dg56",
  "/dg108/cffffffffdg11/dg14/cffdfffffdg17/dffdg143/efeg47/eg21/eg170/7ffffdfffffffff7ff7",
  "fffffff5g70/eg39/7g39/dg19/dfffdg19/dfffffffff5g13/dg15/7g80/7fffff7f7g18/7g41/eg17/7g",
  "17/eff7ffffffff7f77g77/dg22/effffff7g11/5g140/7g11/dfffffdffdg16/ddg20/7g11/7ffdffdg35",
  "/dffdffdg20/dg20/dff5g64/effffffffdfffffdg14/7g17/7g59/eg24/eg16/eeg20/dg194/eg17/eg12",
  "2/"]

/-- Packed bitset 83 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask83 : Nat := sunMask% [
  "g24/dffffddg13/dg21/dfdffffffffdffdfffffffffdg11/dffffdg18/7ffffdffffffefdg11/dfffffff",
  "ffeg10/7g11/5g23/dg23/7fffffdfffffdffdg23/dffffffff7ff4g26/7fffffdfffffdg23/ddfcffddff",
  "fffdg13/cg15/dg31/effdg240/7ffff7g38/7fffffefffffcfff7f5g17/efffeg19/efff5fffffdfdffff",
  "fcg11/dfffffcfffeg11/efefffcfcg23/efffeg19/efffdg17/efffefffffffffcfeg13/cfcfffcfcffdg",
  "16/efffdffdg30/efefffefffefefffefffffffffefefeg19/efff7g11/7fffefffffeg24/77ffff7dffff",
  "fdfdg23/dfffffffffdfdfffffffff7fdg41/eg11/effdg10/eg11/eg15/5g31/effffffdg26/dfffffdg4",
  "1/dg23/dg35/cfffffdfffffffefffdg11/dg11/5g29/dg23/7ff7fffff7eg52/7g152/7g35/dfffffdfff",
  "ffffff7f7ffffffff5ffdg21/dffffdg14/6g17/efefffffefffffffffefeg15/eg11/7g13/eg27/7g15/d",
  "fdfffdg19/dg23/5g257/efff5fffffefefffffffffdg17/eg10/74fffffcfefff7f7fffffffff5ffff7g1",
  "38/dg17/dg19/dg21/7f7fffffffff5g11/dg23/dfffffdfffffdg49/7g21/dg28/dfffffdg32/7ff7g14/",
  "7g14/7fffffdfffffdg14/eg17/cg197/efffffffffefefffefeg21/eg11/efefffffeg23/efffeg22/7g1",
  "1/dg35/7g41/d"]

/-- Packed bitset 84 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask84 : Nat := sunMask% [
  "g138/eg23/eg187/eg23/eg47/eg323/eg23/eg17/eg17/efffeg17/efeg23/eg23/eg25/efffffffffeg2",
  "3/eg19/eg37/efffffeg19/efffeg19/eg155/eg25/eg215/eg91/eg339/efffffffffeg395/eg11/eg47/",
  "eg479/eg17/eg197/eg11/efffefeg41/eg141/"]

/-- Packed bitset 85 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask85 : Nat := sunMask% [
  "g138/eg23/eg22/5g86/dg11/7g63/dfdfffffffffdg13/dg15/dg31/eg243/7ffff7g50/efff7f7g21/eg",
  "19/efff5g31/dg15/efefffdfcg23/efffeg23/dg31/dfeg13/cfffffdfdffdg20/dg33/efefffefffefef",
  "ffeg11/efeg35/7fffefffffeg24/7ffffffdfffffdg25/dfffffffffdfdg11/dg41/eg11/eg13/eg11/eg",
  "15/5g31/effffffdg134/cg13/efffdg11/dg65/7ff7fffff7g53/7g260/6g19/efffffeg11/eg15/eg11/",
  "7g41/7g15/dg25/dg23/5g257/efffffffffefefffffffffdg17/eg17/dfefff7f7fffffffff5g143/dg17",
  "/dg19/dg23/7fffffffff5g41/dfffffdg49/7g21/dg127/eg215/efffffffffefffffeg23/eg11/eg31/e",
  "fffeg22/7g89/d"]

/-- Packed bitset 86 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask86 : Nat := sunMask% [
  "g126/7g11/eg23/eg22/5g47/7g14/dg23/dg11/7g26/7g36/dfcfffffffffdg13/eg47/eg243/7ffff7g5",
  "0/cfff7f5g17/eg23/efff5g13/cg17/cfffeg11/efefffdfcg23/eg27/dg21/efffffffffdg15/cfdfffd",
  "fdffdg16/efffdg134/77ffff7ffffffdg35/dg11/7g43/eg11/eg13/eg11/eg15/5g65/dfffffdg65/dg4",
  "1/dfffffffefffdg11/dg11/5g53/7ff7fffff7eg52/7g204/7g55/7g17/efffffffeg11/eg15/eg11/7g4",
  "1/7g15/dfdfffdg19/dg23/5g257/eg11/eg47/efffff7g14/7g138/dg17/dg19/dg21/7f7fffffffff5g4",
  "1/dfffffdg49/7g107/7g41/eg17/eg197/eg17/eg35/eg29/eg26/7g90/"]

/-- Packed bitset 87 in the quad geo3r02neg x certificate. -/
noncomputable def certificateQuadGeo3R02NegXMask87 : Nat := sunMask% [
  "g138/eg23/eg22/7g47/7g50/eg65/eg71/eg243/7g49/efffffffff7f7g17/eg23/efff7g47/efefffffe",
  "g23/eg45/efffeg25/eg65/efefffefffefefffeg11/efeg35/7fffefffffeg24/77ffff7g98/eg11/eg13",
  "/eg11/eg189/eg95/7ff7fffff7eg52/7g260/6g19/efffffeg11/eg15/eg11/7g41/7g65/7g257/efffff",
  "ffffefeg39/6fffffffefff7f7fffffffff7g203/7f7fffffffff7g97/7g149/eg215/eg15/eg23/eg11/e",
  "feg29/eg26/7g90/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R02NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R02NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R02NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R02NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R02NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R02NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R02NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R02NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R02NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R02NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R02NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R02NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R02NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R02NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R02NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R02NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R02NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R02NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R02NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R02NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R02NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R02NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R02NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R02NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R02NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R02NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R02NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R02NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R02NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R02NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R02NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R02NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R02NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R02NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R02NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R02NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R02NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R02NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R02NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R02NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R02NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R02NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R02NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R02NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R02NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R02NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R02NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R02NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R02NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R02NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R02NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R02NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R02NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R02NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R02NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R02NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R02NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R02NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R02NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R02NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R02NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R02NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R02NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R02NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R02NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R02NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R02NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R02NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R02NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R02NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R02NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R02NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R02NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R02NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R02NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R02NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R02NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R02NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R02NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R02NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R02NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R02NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R02NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R02NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R02NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R02NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R02NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R02NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [25257, 207114, 75783, 39160, 58951, 115800, 27264, 59006, 25330, 129780, 118145, 86, 51593,
    59205, 207898, 168018, 25787, 92983, 25536, 237, 76681, 277655, 31692, 8339, 8367, 8373, 316,
    28834, 20403, 224056, 8289, 102641, 25556, 506, 47151, 145147, 95151, 26039, 51681, 20310,
    230855, 28480, 207907, 70282, 25812, 85253, 198579, 173658, 120006, 130475, 48005, 59667,
    74680, 145232, 48409, 8886, 217556, 39392, 271499, 39745, 27560, 91317, 85527, 39676, 80266,
    1527, 71678, 107460, 141242, 59573, 70441, 192713, 71684, 9310, 60006, 157553, 1337, 1477,
    9129, 52356, 1282, 91473, 94477, 93076, 261501, 145415, 45998, 129607, 207962, 203281, 241339,
    36581, 231793, 52349, 46226, 154603, 269131, 144431, 163217, 131074, 27679, 806, 157599,
    168115, 95727, 236062, 207983, 138181, 276700, 9903, 9497, 85371, 100609, 154817, 253525,
    31951, 207984, 26393, 154622, 27474, 20932, 60382, 145390, 102604, 168278, 21284, 287524,
    165798, 165682, 39698, 52329, 205989, 104529, 70908, 31914, 85580, 70980, 228269, 222673,
    237031, 52869, 70502, 27614, 54304, 275954, 130411, 32514, 77512, 218557, 208067, 198773,
    92450, 10806, 91386, 1705, 237579, 100489, 2066, 173832, 11055, 158196, 61002, 207088, 154897,
    146786, 271234, 243997, 257570, 10466, 34017, 207419, 259141, 3525, 71880, 214203, 61557,
    10228, 27850, 77811, 25695, 35280, 207364, 71729, 91397, 205941, 199036, 1729, 10971, 2049,
    22299, 151936, 199445, 52965, 208047, 223909, 85840, 29562, 203553, 208154, 129139, 40138,
    53065, 100549, 45880, 208175, 151589, 110973, 54619, 154389, 146277, 46345, 78122, 63870,
    117248, 83753, 158622, 232569, 72869, 208220, 143655, 122161, 81117, 143494, 111909, 12709,
    208234, 13631, 139056, 78283, 280498, 152711, 103061, 131146, 124133, 271213, 72483, 144594,
    137194, 76185, 80426, 4809, 190569, 208134, 155155, 179217, 3334, 180644, 199152, 137833,
    61385, 204176, 180416, 23215, 208266, 40226, 37332, 36902, 276306, 60670, 143628, 97041,
    80665, 208474, 12025, 97130, 93660, 97168, 41346, 191476, 206128, 40687, 208569, 4008, 119241,
    199305, 117274, 50995, 111093, 204908, 62550, 117293, 13961, 26902, 79295, 249815, 62580,
    214525, 63905, 208327, 13492, 97432, 47680, 146481, 86679, 245041, 76329, 208357, 265576,
    96850, 147368, 120824, 199755, 49114, 72311, 83878, 208617, 182338, 37143, 120846, 22115,
    12917, 87181, 41613, 138877, 269245, 269250, 208124, 199050, 85667, 26643, 54554, 116971,
    123123, 208451, 219627, 163845, 23420, 208281, 11423, 185180, 32046, 269304, 157976, 12062,
    36972, 228971, 158013, 91459, 181016, 53800, 206108, 3625, 97222, 188492, 206543, 48953,
    63287, 208558, 103339, 221772, 138673, 63902, 239506, 184201, 117316, 168413, 130579, 72236,
    151684, 12620, 248395, 175741, 41486, 146530, 147332, 182228, 55504, 94706, 50306, 287537,
    63633, 278162, 203485, 3237, 46316, 138555, 29716, 72027, 142286, 172087, 181531, 245125,
    96440, 116587, 86475, 185187, 208509, 87218, 208521, 138644, 29780, 182061, 86521, 208653,
    208300, 124108, 55064, 124421, 109457, 111646, 37058, 62509, 244818, 63488, 63965, 103040,
    14019, 122658, 182377, 175961, 73241, 87726, 223633, 208863, 103633, 191568, 208873, 30868,
    208880, 208896, 30905, 137448, 280606, 167459, 225447, 98227, 159448, 14614, 287567, 179432,
    287569, 287588, 287607, 209013, 209027, 98415, 14758, 106094, 238129, 166949, 143908, 5616,
    106140, 218845, 65202, 5672, 264139, 257211, 287617, 108224]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [237420, 209075, 102228, 223183, 287639, 209110, 209135, 155488, 15007, 166290, 287662, 209162,
    287671, 209183, 287680, 209189, 287697, 220174, 272558, 287719, 15066, 155561, 250194, 15082,
    108328, 98824, 84259, 159969, 42619, 287741, 31016, 193724, 276274, 209286, 191966, 200757,
    42645, 287756, 106572, 88212, 125594, 88235, 56221, 200860, 24228, 287764, 164514, 174283,
    73549, 209355, 142632, 267045, 226123, 125786, 129037, 196613, 287782, 42973, 193906, 140072,
    192065, 274749, 205420, 56588, 287793, 287815, 201016, 287838, 219018, 284405, 141989, 43413,
    209577, 209584, 192160, 130936, 209616, 287848, 80099, 133573, 28074, 155661, 166367, 287864,
    143564, 148953, 136012, 209744, 201455, 266338, 67260, 287887, 252926, 56844, 285595, 209807,
    38115, 78678, 7119, 144894, 67391, 149146, 128634, 113725, 33111, 136484, 240776, 287902,
    113852, 209886, 287908, 195419, 170920, 114010, 195469, 209942, 287920, 239723, 197524,
    247211, 209977, 44083, 210042, 187542, 149232, 135707, 217812, 7520, 205623, 287939, 167654,
    210096, 35797, 210121, 24621, 287954, 68042, 201760, 287969, 210140, 287992, 161659, 177612,
    288002, 288020, 210147, 17236, 251261, 49248, 161800, 288042, 188808, 243422, 245592, 46722,
    288062, 210309, 50636, 90241, 260377, 166422, 17781, 114967, 210342, 288068, 234309, 175094,
    210390, 162100, 210476, 183148, 288081, 174619, 190323, 127328, 58336, 251430, 268426, 49741,
    99416, 115260, 210678, 24866, 35400, 94101, 27145, 210703, 188160, 221289, 263005, 192468,
    119700, 184302, 99528, 150117, 288100, 222573, 90791, 227591, 196829, 181761, 162593, 210744,
    31595, 268116, 288113, 279389, 178384, 210758, 288136, 288153, 115522, 19324, 19420, 45386,
    74346, 288168, 210864, 210905, 171620, 288184, 74395, 288198, 127952, 227987, 74443, 239271,
    79102, 69633, 288219, 82729, 267995, 102531, 211011, 288235, 216216, 81863, 69831, 39144,
    212382, 118134]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [36304, 69883, 204284, 35119, 8140, 8161, 69946, 25344, 35163, 59024, 231876, 35844, 123719,
    75798, 92689, 115822, 198014, 20098, 36333, 222, 228178, 59241, 116026, 70136, 185596, 70167,
    104143, 59387, 184939, 85164, 204292, 121994, 80393, 8319, 143012, 28851, 59532, 118527,
    85272, 79593, 351, 36504, 185657, 32313, 214127, 189854, 36471, 154590, 50806, 70533, 131028,
    28808, 38743, 45698, 192646, 436, 20494, 171815, 116326, 1453, 197467, 189017, 10004, 141214,
    29081, 91173, 237447, 49496, 1407, 116773, 47439, 8988, 85385, 141282, 83016, 28647, 21139,
    9109, 203245, 213081, 288244, 10241, 219725, 59125, 95262, 1106, 205887, 92814, 85510, 49983,
    74818, 20977, 85356, 123107, 1671, 60265, 11705, 75257, 110581, 194414, 53319, 10430, 212575,
    118993, 46069, 10589, 10600, 123633, 212589, 265560, 142269, 103148, 118746, 97028, 86425,
    211258, 232491, 274226, 4274, 211940, 47312, 9518, 21362, 59765, 35263, 166508, 39694, 110311,
    59758, 92707, 82244, 211213, 26095, 39804, 221694, 21816, 234920, 277435, 26183, 53262,
    151989, 272344, 146081, 244446, 206058, 145810, 245915, 116268, 33713, 96125, 116297, 171890,
    30237, 116930, 82000, 212133, 191253, 278021, 11320, 111385, 85985, 95350, 31865, 29697,
    199793, 141406, 29742, 94235, 86409, 191334, 157960, 219660, 254024, 167218, 37397, 189238,
    230955, 212616, 240932, 54868, 61630, 211386, 13886, 103268, 213598, 63360, 107947, 30536,
    279310, 184096, 13998, 199671, 40968, 122177, 71157, 166134, 62826, 86694, 91700, 245638,
    246398, 156558, 194782, 215079, 117568, 257234, 140427, 255408, 283342, 256235, 263601,
    101237, 98934, 288260, 288273, 90440, 288295, 239768, 253503, 211690, 165112, 184317, 121601,
    212937, 213910, 127910]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [3, 31662, 288313, 49821, 51792, 74525, 45716, 94458, 120316, 277490, 231902, 59830, 52413,
    30008, 230683, 26355, 3112, 27413, 92862, 104728, 91609, 199697, 147260, 97582, 187087,
    283394, 288333, 277622]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [74525, 188997, 59081, 25470, 31662, 8248, 109795, 20871, 49475, 59504, 277490, 76907, 118604,
    25415, 25612, 120316, 123876, 213146, 48350, 39346, 9077, 59830, 102906, 130387, 231467,
    61538, 85923, 268335, 152176, 54633, 92862, 91609, 111483, 271905, 140626, 288333, 171258,
    234339, 288342, 231714]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [51792, 25470, 49821, 35555, 31662, 288313, 8248, 109794, 115850, 120316, 59504, 277490, 112449,
    45716, 150807, 70925, 123876, 1899, 208182, 97582, 118604, 52413, 52426, 3112, 27413, 213670,
    151502, 61538, 128256, 268335, 152176, 118715, 141525, 92862, 104728, 91609, 211372, 62526,
    191411, 147246, 199697, 147260, 271905, 288357, 140626, 171258, 128794]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [3, 35099, 33422, 92337, 74525, 188997, 49516, 9077, 48350, 39346, 59830, 230683, 231467,
    213120, 217250, 112100, 213146, 123302, 177451, 288382, 277622]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [36304, 47951, 8140, 25470, 20188, 70042, 115822, 75798, 74525, 36333, 35134, 32690, 59081,
    70200, 231876, 91148, 8248, 36384, 49906, 32432, 82268, 188997, 31784, 79323, 59241, 192646,
    189166, 70163, 173481, 25612, 211151, 45735, 70533, 36504, 39346, 70095, 59154, 272317, 82886,
    185657, 109904, 8805, 207932, 288398, 276354, 70559, 48350, 189854, 214127, 52129, 79593,
    237447, 49475, 229175, 28789, 38764, 36471, 102906, 71049, 10004, 36667, 45706, 189188, 1130,
    236551, 20921, 82993, 203245, 131043, 74766, 29081, 82786, 171815, 71072, 50912, 59721, 1582,
    77042, 130387, 9824, 33597, 28808, 142184, 47312, 198698, 21681, 213081, 129694, 288244,
    83484, 71328, 1035, 92402, 116773, 22154, 76109, 48050, 49983, 39805, 21412, 204640, 116113,
    75257, 10321, 155199, 211331, 136087, 54493, 204755, 154743, 23269, 211258, 4029, 232491,
    50300, 40868, 211308, 33957, 245995, 47286, 59765, 92814, 1157, 8988, 39558, 52494, 228317,
    240801, 143066, 193688, 204174, 41227, 229089, 199069, 237586, 2359, 10134, 75389, 1864,
    96315, 268335, 26254, 54593, 116930, 29697, 103148, 167226, 169593, 40639, 192887, 224771,
    146351, 259077, 13919, 112349, 279469, 211289, 83240, 194342, 249933, 213608, 131753, 224988,
    21347, 52801, 45965, 82244, 53163, 54297, 26199, 205053, 71407, 54434, 231467, 2374, 2439,
    118993, 37325, 175294, 116297, 116503, 146260, 147521, 147013, 54649, 205952, 13087, 29665,
    92862, 199547, 91609, 182118, 237787, 182138, 37397, 189238, 230955, 2642, 185911, 13894,
    151606, 146366, 131514, 197650, 77658, 147141, 279310, 152412, 138763, 213735, 184096, 224871,
    12452, 179155, 83812, 40968, 61764, 223461, 175816, 111929, 109497, 105414, 167270, 104944,
    197240, 146570, 55577, 180305, 13701, 165555, 288406, 130046, 211468, 6565, 113178, 43430,
    197970, 254750, 205503, 257234, 220433, 177217, 211492, 288429, 220531, 254984, 153342, 92100,
    28163, 288441, 155804, 7069, 136459, 288452, 215376, 16572, 170864, 243040, 233854, 205526,
    249079, 89378, 285646, 288464, 114468, 17030, 7622, 157224, 17076, 252997, 244241, 211620,
    205668, 195732, 17420, 24755, 24768, 17643, 288490, 234339, 221164, 178035, 239768, 211701,
    90725, 285133, 241566, 239821, 221329, 188194, 253118, 221445, 288496, 19433, 19595, 127910,
    288521, 231714, 99964, 183479, 102297, 279081, 211849]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [204284, 35119, 8161, 69946, 59024, 123719, 8221, 115824, 115871, 222, 228178, 20098, 70140,
    51786, 8319, 118527, 85272, 154328, 85164, 120316, 32313, 143483, 28851, 83016, 20486, 190689,
    184913, 94156, 59532, 79959, 206016, 118604, 141206, 59125, 49496, 96178, 110060, 1453, 59758,
    92707, 196336, 1218, 28647, 77450, 11705, 229485, 2192, 10600, 10241, 171890, 54633, 48657,
    12737, 145612, 35263, 166508, 212089, 47439, 116056, 21139, 198672, 110311, 85385, 76022,
    116140, 110143, 38743, 53262, 110647, 245543, 86228, 213120, 37239, 261512, 116268, 30239,
    32030, 31865, 142702, 212618, 53864, 46142, 55185, 13318, 105202, 263686, 229438, 274226,
    22793, 219410, 91700, 245638, 91725, 249614, 87077, 194782, 286153, 117568, 172999, 174333,
    195472, 114492, 285680, 17566, 288537, 212058, 212426, 288550, 288574, 90826, 288588, 39117,
    288342, 154486, 288597]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [25240, 35119, 20196, 8221, 115790, 51736, 20098, 74589, 45689, 51786, 47967, 266583, 8315,
    198508, 120316, 224068, 20486, 288622, 33451, 28476, 102375, 184913, 85594, 28345, 91156,
    253509, 96178, 145325, 21098, 118604, 49496, 85494, 100313, 21322, 181591, 77450, 234887,
    154328, 70112, 59532, 198633, 100351, 1899, 85625, 196336, 136740, 38743, 52277, 10350, 3422,
    50849, 116268, 93601, 219411, 129623, 27371, 190689, 75069, 116056, 59636, 38897, 198752,
    79959, 207185, 91545, 61962, 1826, 130782, 76264, 246377, 111397, 11996, 142702, 104735,
    169069, 232235, 13318, 46358, 55357, 229438, 146401, 63453, 97458, 158798, 102169, 76059,
    211958, 249614, 116727, 41536, 211980, 63630, 147407, 112673, 24185, 286153, 133513, 192276,
    172999, 174333, 288630, 288640, 277000, 217389, 261444, 210241, 202031, 104381, 288342,
    268502]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [204284, 25240, 31662, 59024, 69946, 8161, 115871, 35555, 45689, 82234, 266583, 51786, 70140,
    47967, 8319, 143012, 118527, 20494, 120316, 8873, 28476, 28851, 70873, 85594, 234887, 59125,
    49496, 190689, 110060, 1899, 145325, 277490, 206016, 228178, 118604, 203226, 96178, 212089,
    85625, 196336, 21322, 11705, 245543, 11193, 96581, 274226, 219411, 12737, 219203, 166508,
    47439, 1453, 136740, 38743, 253955, 53260, 151989, 110647, 181684, 136105, 76264, 22460,
    111397, 11996, 212618, 55185, 13318, 46358, 147118, 229438, 111076, 206443, 40851, 211958,
    249614, 280901, 288663, 288685, 172999, 67051, 195472, 114492, 68006, 68155, 149486, 44486,
    285680, 243285, 17566, 202031, 253731, 252387, 39117, 210806, 288342, 19620, 203003]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [35119, 32242, 20196, 8161, 69946, 59024, 115824, 80365, 115790, 109795, 20098, 45689, 20715,
    79837, 118527, 70136, 74589, 85272, 288622, 154328, 33451, 59456, 83016, 21322, 107485, 32305,
    91156, 59532, 184913, 213641, 47254, 10600, 33422, 9077, 110060, 33257, 8319, 70112, 141214,
    253509, 1453, 85385, 198752, 77450, 54327, 181952, 45910, 122476, 47517, 27371, 79336, 198633,
    71063, 145612, 166508, 31720, 52712, 47439, 116056, 118167, 38897, 92433, 118686, 79959,
    52277, 40008, 207185, 229485, 232014, 91545, 61361, 84945, 83060, 213120, 2413, 37239, 47459,
    116268, 37292, 288692, 82000, 13064, 23343, 32030, 31865, 11996, 142702, 104735, 142549,
    212618, 55185, 13318, 204869, 55357, 263686, 137273, 136844, 97458, 260532, 22806, 104206,
    76059, 91725, 87077, 63630, 286153, 288663, 51108, 174333, 238590, 170951, 277000, 215488,
    57544, 288550, 267743, 288588, 288342, 183442, 255984, 120236]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [36304, 204284, 25240, 8140, 31662, 69946, 25470, 8161, 35555, 115850, 115822, 20098, 75798,
    59024, 36333, 92689, 51786, 8248, 115871, 228178, 272317, 49906, 189166, 118527, 118604,
    82268, 70167, 70140, 45735, 25612, 288313, 49475, 94156, 28851, 198429, 32313, 237447, 20494,
    213525, 151018, 173481, 120316, 185657, 190689, 59504, 8873, 70873, 102906, 59125, 45706,
    79593, 96178, 1453, 33597, 28808, 180376, 49496, 47439, 8988, 59591, 196336, 1218, 10004,
    38743, 91173, 95262, 116773, 212089, 1899, 20921, 276687, 82993, 203245, 277490, 118223,
    76109, 166508, 21139, 212524, 9109, 116127, 213081, 206016, 11705, 287097, 46041, 118738,
    96581, 50300, 112449, 1106, 245995, 110060, 59758, 52494, 76022, 92707, 1582, 75257, 213658,
    151989, 110647, 71438, 151560, 212575, 11193, 128256, 212589, 268335, 171890, 23269, 54633,
    265560, 11320, 219725, 11378, 94235, 111027, 146325, 55185, 219690, 260431, 146351, 105202,
    214470, 107888, 274226, 194342, 40868, 211308, 123466, 191411, 249933, 97494, 33957, 9518,
    39694, 45965, 116140, 82244, 77046, 53163, 253955, 193441, 193688, 230984, 156939, 136087,
    206062, 26199, 237586, 245915, 10134, 245543, 189918, 116268, 61538, 33713, 37325, 154070,
    116297, 116930, 147521, 288708, 208182, 23357, 92862, 29697, 199807, 97015, 219660, 232235,
    169593, 212618, 211258, 54868, 61630, 34189, 172536, 211386, 13886, 53864, 213596, 155035,
    40666, 3993, 46373, 147118, 229438, 13919, 124471, 78192, 62526, 211289, 279310, 199671,
    12579, 152507, 169638, 40968, 173529, 147246, 61764, 122177, 86670, 271905, 62826, 91700,
    211958, 249614, 93779, 212397, 15698, 141969, 43430, 288663, 177093, 257234, 220433, 172999,
    220531, 254984, 288357, 140626, 260060, 67592, 195472, 67915, 210021, 244692, 114492, 7604,
    187673, 288730, 255298, 211620, 288739, 68155, 285680, 243285, 134543, 213781, 98934, 212948,
    288756, 213296, 118880, 288773, 288574, 90826, 19199, 245608, 39117, 213910, 204050, 127910]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [30, 69883, 25344, 33413, 222, 104143, 189854, 35844, 198014, 50806, 121711, 36471, 141206,
    171815, 235684, 85356, 26616, 130963, 47312, 52370, 49983, 70925, 141282, 83016, 152391,
    30536, 97582, 52413, 240801, 26095, 1671, 27413, 53319, 10430, 83545, 204174, 41227, 86228,
    152087, 10589, 10600, 123633, 103268, 26864, 232491, 4274, 100944, 156558, 68008, 263601,
    161858, 81802]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [33413, 231876, 32690, 31784, 82234, 188997, 35134, 47967, 59081, 130963, 36384, 50806, 171815,
    36439, 123112, 21322, 214127, 36471, 91374, 94163, 39525, 1309, 85594, 129694, 10600, 71072,
    70925, 39859, 85625, 2084, 10342, 3366, 30106, 123633, 158236, 259623, 30536, 51440, 189188,
    79252, 92814, 49983, 70692, 21681, 240801, 168344, 21412, 145325, 9425, 53260, 41227, 40497,
    45857, 288785, 169054, 146260, 123438, 118715, 111397, 11996, 97028, 237787, 189238, 141563,
    103268, 237730, 144539, 55357, 206443, 40851, 26864, 77658, 77674, 232491, 138763, 109501,
    274845, 220513, 187181, 67051, 288812, 68008, 165658, 149486, 68338, 101237, 234339, 183984,
    252387, 81802, 288342, 203003]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [30, 69883, 25344, 33413, 222, 25533, 142196, 33434, 35846, 151038, 50806, 121711, 123112,
    219235, 82234, 35171, 130963, 91374, 36460, 70319, 52370, 70925, 39859, 27413, 259623, 30536,
    59099, 39525, 85625, 10342, 53260, 222387, 214086, 181737, 10600, 123633, 288785, 237730,
    40851, 124494, 82646, 71157, 97582, 283397, 68008, 24651, 68338, 161858, 81802, 288830]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [25344, 231876, 222, 188997, 36504, 59081, 214127, 104143, 85272, 189854, 192646, 50806, 59387,
    141206, 70533, 171815, 36471, 47312, 142184, 59532, 137780, 83016, 235684, 49983, 21681,
    240801, 1671, 53319, 10430, 86228, 10600, 54593, 103148, 263686, 152391, 30536, 198698, 59765,
    92814, 221694, 110626, 204174, 41227, 244446, 145810, 231467, 40200, 1864, 10589, 123633,
    82000, 111385, 86399, 167226, 103268, 237730, 46142, 206443, 232491, 4274, 100944, 179155,
    211942, 104913, 91725, 87077, 215075, 27087, 187181, 140427, 288464, 68008, 165658, 101237,
    90440, 234339, 234427, 121601, 288342]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [36304, 35119, 8140, 69946, 20098, 35163, 70042, 33422, 115822, 74525, 80365, 59024, 185596,
    115824, 198014, 8319, 154328, 49926, 231876, 109795, 49906, 188997, 185607, 192646, 59241,
    222, 150807, 189166, 118527, 82197, 104143, 8855, 91156, 45735, 70136, 211151, 121994, 28851,
    163138, 207704, 39346, 59387, 59532, 32313, 168657, 59456, 48350, 185657, 351, 94458, 85272,
    8805, 70559, 189184, 85385, 138202, 70533, 52129, 184913, 138233, 36471, 77015, 35965, 26423,
    142849, 189854, 59788, 31892, 20977, 203245, 33257, 21445, 9077, 245995, 52712, 1453, 118167,
    236551, 92433, 189017, 51467, 28808, 214127, 50741, 50806, 59830, 1253, 145612, 1130, 205887,
    92814, 75998, 71088, 1157, 21257, 246002, 116113, 130387, 10600, 85923, 29081, 237447, 47312,
    22154, 21362, 47286, 35263, 230683, 71072, 47439, 211213, 79959, 11705, 248243, 54327, 229089,
    46069, 53612, 237606, 53661, 212591, 171890, 224571, 141214, 21347, 198698, 92402, 9518,
    102906, 59765, 166508, 49983, 45957, 207718, 21681, 123107, 1582, 83016, 118686, 222203,
    75257, 221694, 277435, 26183, 272344, 146081, 194414, 53319, 156910, 47749, 244446, 84945,
    145810, 54493, 213120, 37239, 47459, 261512, 212575, 1864, 116268, 118993, 101763, 10691,
    40214, 10241, 45910, 116930, 82000, 141406, 169069, 213146, 191334, 54839, 122476, 192887,
    46142, 48657, 47517, 263686, 116727, 235614, 12889, 46507, 13701, 54220, 95262, 1106, 79336,
    52801, 9065, 224119, 74818, 48464, 52730, 168750, 213081, 141282, 229485, 50058, 61308,
    232014, 85810, 110626, 110647, 266404, 41227, 54434, 231467, 217250, 54593, 30239, 147521,
    23269, 156975, 191253, 11320, 219721, 96965, 13064, 23343, 31865, 199793, 142702, 97015,
    131624, 167226, 189238, 212616, 240932, 124661, 55185, 13318, 146351, 214470, 55305, 80736,
    146366, 214374, 211274, 213157, 280390, 197650, 263434, 62445, 207328, 137273, 156987, 107947,
    232491, 4274, 136844, 138763, 211940, 22806, 213608, 86694, 103500, 146519, 104913, 197240,
    78246, 55562, 190778, 175827, 144713, 2973, 169187, 146648, 11616, 194782, 215079, 211451,
    15717, 286153, 206864, 288832, 6614, 254750, 117568, 51108, 73673, 6958, 170661, 266425,
    288441, 238590, 288848, 288452, 67423, 215376, 288868, 209935, 238753, 213221, 215488, 57544,
    281079, 177511, 285680, 256235, 288382, 288550, 7879, 218151, 260328, 260921, 68438, 202162,
    149888, 156046, 270484, 44821, 134783, 202213, 156056, 157377, 171258, 171331, 234339, 288295,
    239768, 285133, 24897, 27159, 288891, 213296, 118880, 288588, 288906, 288342, 128935, 288926,
    231714, 234743, 279081, 211851, 203059, 157483]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 35099, 204284, 69875, 135296, 280074, 20180, 35844, 184939, 60265, 92337, 10004, 143012,
    405, 70167, 102353, 8988, 1071, 50969, 222387, 2192, 86228, 2413, 265560, 112100, 95350,
    86425, 230955, 211258, 156558, 170864, 177451, 277622, 36079]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [20196, 8163, 20188, 36333, 75798, 228178, 28344, 59081, 35142, 33451, 32690, 32755, 20389,
    74589, 8520, 32748, 91148, 20715, 207932, 213641, 45716, 135296, 38764, 107485, 49475, 223967,
    8875, 116056, 33597, 47254, 35134, 45760, 288622, 109904, 37325, 268335, 40264, 8248, 20871,
    1407, 8990, 76007, 52494, 116855, 205053, 75389, 86228, 181952, 146260, 4029, 70112, 253509,
    39558, 21412, 204640, 129694, 198752, 76907, 40008, 206992, 199069, 2413, 146882, 61578,
    175294, 254024, 230955, 211258, 167209, 55982, 151606, 3998, 108958, 48962, 204869, 261602,
    147094, 4230, 50300, 111135, 97447, 104902, 76059, 109497, 167270, 146570, 63630, 213391,
    113178, 43430, 257234, 252930, 217408, 215782, 120146, 267650, 211690, 257553, 34928, 213462,
    288928, 19517, 127910, 154486]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [204284, 8161, 25470, 20180, 36333, 36384, 123719, 228178, 75798, 32690, 59081, 143483, 95828,
    82268, 94156, 85164, 38764, 8875, 131043, 173483, 35134, 49475, 70167, 47179, 198618, 10004,
    8248, 45698, 20494, 79593, 116773, 60265, 33597, 76907, 38743, 20871, 49496, 1407, 116056,
    8988, 52494, 77042, 1218, 205053, 249284, 60638, 268335, 212133, 77581, 32328, 39558, 76007,
    110143, 129694, 288244, 206016, 2192, 75389, 86228, 37325, 265560, 32030, 92862, 29697, 91609,
    219660, 254024, 230955, 211258, 212169, 108958, 259077, 4029, 229438, 50300, 40868, 61764,
    245638, 76059, 156558, 130046, 43430, 257234, 187181, 140427, 126856, 217408, 114492, 239821,
    288574, 127910]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [3, 35099, 154041, 20188, 20196, 8163, 32690, 143012, 20246, 135296, 280074, 213927, 51702,
    32755, 240400, 49475, 32748, 205053, 45760, 20389, 145520, 145451, 21412, 218543, 129694,
    198752, 219253, 29257, 199069, 2413, 146882, 40264, 77581, 156558, 130195, 126844, 243282,
    171134, 267650]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [40, 8140, 25355, 198454, 32256, 70042, 35517, 154530, 59006, 185, 20450, 74589, 51818, 27291,
    59081, 266583, 234887, 70105, 28844, 20403, 33451, 36374, 32728, 429, 59144, 70202, 8315, 258,
    506, 20644, 224068, 8520, 27371, 145147, 51848, 51679, 28480, 51905, 185597, 198575, 59309,
    32275, 82835, 229197, 74792, 33529, 20725, 198429, 70367, 198579, 82886, 70559, 288622,
    100269, 213064, 110292, 1130, 21362, 168278, 47409, 48050, 123826, 9310, 70596, 198698, 50890,
    39676, 80264, 198633, 21556, 1363, 151782, 129680, 20932, 288955, 163275, 75069, 59721, 20977,
    207720, 9136, 70967, 85549, 38897, 943, 100313, 118686, 48735, 198640, 198773, 9065, 26338,
    84864, 39558, 52869, 240123, 145486, 104490, 9818, 28809, 70650, 95189, 39572, 3095, 102734,
    50912, 171939, 9129, 59636, 77125, 287524, 198748, 77042, 196336, 52277, 198672, 151126,
    52377, 249181, 52730, 82457, 85625, 1182, 121690, 118223, 35891, 1253, 156454, 168153, 83398,
    144604, 179069, 181912, 230356, 266404, 30056, 204174, 2252, 10117, 61062, 83060, 74953,
    40484, 29294, 131585, 46081, 124637, 40577, 29660, 145452, 207364, 157695, 1958, 124230,
    154857, 198921, 61246, 288973, 92750, 31994, 242014, 77899, 163805, 198963, 26185, 288979,
    53462, 199050, 84945, 1826, 206526, 54434, 199059, 10466, 136105, 146130, 80612, 214203,
    212568, 189918, 54522, 204747, 48808, 38984, 198998, 100526, 110859, 123638, 10645, 37300,
    241422, 169300, 199008, 62039, 13064, 23357, 71506, 72019, 54807, 237785, 269304, 189240,
    54848, 75457, 75473, 214450, 194418, 175664, 199116, 97363, 75537, 146409, 32537, 102141,
    151661, 102153, 199349, 37654, 22738, 4593, 199402, 79750, 14053, 75142, 137231, 289006,
    154093, 21768, 38947, 179217, 198991, 110623, 110887, 91545, 29548, 246236, 199190, 155259,
    91555, 180416, 71944, 82289, 23165, 172024, 212589, 199212, 47477, 61578, 289021, 146982,
    172327, 30237, 230747, 11895, 86355, 217307, 100801, 111397, 22557, 71521, 199817, 289025,
    199509, 131497, 169324, 124661, 289054, 13203, 116599, 117100, 54898, 271291, 53800, 78057,
    13832, 29795, 261550, 72764, 55042, 55068, 86587, 3867, 111549, 144117, 199257, 208558,
    189059, 261662, 50233, 168498, 112349, 56029, 244596, 131718, 199125, 151635, 63470, 289064,
    5032, 186107, 118792, 240590, 240951, 83248, 124524, 123249, 29947, 116702, 76070, 116716,
    96850, 104944, 112677, 37145, 83889, 63707, 77807, 199413, 185995, 3080, 198885, 199445,
    110511, 52965, 199152, 32820, 173918, 206033, 2374, 199220, 119149, 119167, 172383, 96943,
    111366, 71501, 199793, 11996, 103148, 104735, 138028, 142709, 199552, 34135, 213140, 86010,
    172495, 80897, 36972, 41280, 199232, 185187, 119212, 34209, 244004, 199593, 119056, 83168,
    101787, 37035, 208653, 92595, 119216, 191476, 40287, 105202, 63902, 62495, 239506, 112375,
    13961, 116661, 152370, 63410, 163971, 103016, 123482, 199766, 3006, 87177, 83951, 12958,
    83977, 61219, 191171, 110581, 213105, 23033, 71826, 154734, 214406, 37345, 40619, 208509,
    199843, 138644, 4888, 63211, 40639, 53973, 131911, 62509, 211289, 97447, 2934, 12825, 141432,
    142329, 143199, 289072, 284277, 93156, 289090, 199900, 97849, 158917, 199920, 289118, 141765,
    34478, 199982, 199996, 200032, 105633, 200076, 219177, 101133, 164145, 139316, 289133, 200092,
    249981, 225233, 200106, 14253, 218577, 94277, 289150, 236845, 214723, 242418, 132357, 200265,
    191596, 248005, 276392, 248177, 261883, 176140, 289153]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [236656, 132551, 289172, 200319, 200320, 289192, 197133, 200374, 176233, 189771, 200394, 5687,
    200419, 65315, 14847, 65352, 84216, 166961, 274532, 289207, 125387, 282914, 200467, 200693,
    289217, 289232, 5834, 109409, 200726, 157103, 191914, 251960, 160085, 176581, 289261, 106534,
    148493, 106562, 66109, 278317, 200841, 88235, 289266, 229688, 200860, 289287, 170245, 189367,
    200867, 175010, 66261, 66305, 66333, 273587, 289297, 289320, 137639, 125915, 200911, 144856,
    287793, 66594, 6456, 200997, 201020, 66668, 15785, 176990, 50447, 56708, 289340, 56733,
    201081, 265150, 289353, 130098, 258126, 289362, 207582, 201231, 222532, 128547, 289389, 24513,
    165597, 32650, 289404, 28163, 239677, 197324, 226530, 67345, 128634, 113634, 289412, 177389,
    174416, 279136, 201516, 149188, 190147, 73751, 16486, 271228, 183826, 187314, 288630, 289427,
    289454, 289463, 136490, 133938, 113833, 164777, 67560, 126601, 161116, 230795, 289473, 217762,
    113884, 73839, 209912, 237438, 89153, 185361, 161247, 95034, 289502, 181330, 113968, 286851,
    135834, 113987, 247136, 201552, 206280, 78715, 289515, 287920, 216985, 89378, 161346, 89467,
    7389, 289531, 289549, 289559, 57516, 215534, 114255, 201641, 165615, 57584, 149287, 258363,
    215554, 201686, 287939, 201711, 201733, 212790, 201760, 289572, 44399, 243195, 44405, 201808,
    201850, 187716, 289585, 149478, 201914, 204526, 177694, 289602, 201962, 206292, 68379, 76558,
    78785, 68400, 279933, 7920, 74105, 50636, 289624, 202191, 117856, 240395, 157376, 144972,
    84692, 106607, 234273, 202329, 289641, 215852, 289658, 262704, 289671, 289687, 287054, 289698,
    188033, 68761, 202432, 58371, 289714, 218934, 202508, 95116, 202521, 289738, 106810, 289745,
    18671, 171548, 173437, 38556, 162491, 119980, 202627, 115272, 24857, 202684, 213451, 234446,
    153682, 192468, 118894, 202773, 181459, 240029, 69270, 202794, 49753, 289764, 45219, 216113,
    289778, 202851, 102281, 202869, 252425, 267897, 202896, 127803, 107132, 251661, 150565,
    255981, 247879, 289803, 289810, 74457, 115664, 211874, 289837, 135224, 50731, 289854, 45503,
    19859, 289862, 203087, 165399, 212382, 115761, 171791, 150761]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [204284, 25257, 39160, 27260, 74525, 20196, 58951, 237, 8248, 47967, 129780, 25801, 231876,
    35134, 91148, 32690, 35525, 25330, 20310, 20369, 203226, 8373, 59069, 154328, 47151, 8285,
    198508, 59154, 31784, 28476, 192646, 39346, 26309, 52117, 8689, 190991, 229175, 36414, 144400,
    45689, 28690, 235879, 100441, 204588, 102331, 92402, 77149, 9824, 207983, 1337, 21412, 9717,
    84781, 76889, 236551, 191005, 52801, 116056, 82900, 194191, 130387, 9974, 31720, 240801,
    75083, 27734, 76754, 804, 218653, 116127, 33984, 50834, 70777, 1157, 192713, 59573, 70433,
    204640, 224180, 123868, 131034, 21322, 47641, 47286, 59765, 75998, 70692, 100609, 122335,
    136740, 180376, 136087, 205053, 71407, 181529, 71063, 92450, 21284, 28582, 28737, 36583,
    175236, 22227, 131152, 60545, 107605, 248260, 29484, 204704, 102776, 11651, 10100, 61962,
    145781, 53022, 231467, 77512, 54493, 23103, 204755, 172432, 163408, 32046, 107854, 54080,
    152281, 117316, 168403, 152412, 83288, 22154, 168827, 145325, 35280, 91397, 71263, 204970,
    54297, 54304, 85848, 229089, 174896, 208158, 2413, 259141, 47459, 21904, 263761, 26250, 71973,
    23269, 224462, 205068, 175453, 36954, 237080, 92862, 23420, 62143, 80665, 182118, 157976,
    180954, 2602, 102951, 40655, 13318, 189957, 33873, 204869, 4029, 204884, 138697, 4973, 107946,
    21984, 83240, 23573, 194342, 272363, 63426, 63453, 63905, 180978, 213735, 175680, 232516,
    111805, 144176, 39805, 101751, 1978, 3185, 222204, 207185, 248272, 146790, 110626, 61322,
    110669, 235730, 51344, 181684, 75389, 2439, 155244, 104653, 100549, 289876, 191255, 146277,
    199523, 105035, 163446, 214348, 158003, 100859, 158269, 204809, 204826, 158277, 248352, 13866,
    172537, 86521, 249421, 138669, 103268, 237730, 103282, 158599, 279469, 204917, 138982, 214515,
    130583, 97424, 23603, 108029, 218608, 289902, 289918, 87413, 205120, 186167, 286415, 208750,
    205157, 219852, 94766, 144765, 206238, 208896, 64553, 87797, 190650, 250058, 125295, 207472,
    204354, 81333, 64790, 237166, 64883, 5422, 289932, 245188, 137494, 289943, 205340, 204378,
    181221, 139816, 289959, 248582, 43292, 6501, 6565, 205443, 206864, 203844, 274894, 289979,
    205503, 24419, 289989, 201201, 211492, 148723, 290007, 84512, 183887, 183891, 170864, 189476,
    277000, 95021, 287354, 290027, 170977, 290043, 217389, 205526, 82710, 188701, 205564, 201585,
    140777, 205574, 122272, 89585, 261444, 260630, 262541, 7622, 84581, 17076, 137775, 136711,
    205686, 210157, 257306, 251237, 68182, 234101, 267518, 167702, 290055, 68246, 253103, 290071,
    211690, 211701, 257271, 241544, 90725, 241566, 290093, 244708, 290110, 205765, 290119, 107107,
    216858, 127836]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20098, 35555, 20188, 25536, 207898, 51723, 27318, 27264, 115800, 82234, 36333, 59205, 51786,
    138005, 70112, 115790, 237447, 272317, 91156, 25812, 49906, 20494, 32432, 45735, 48409, 85088,
    205887, 8339, 173658, 8927, 95884, 47312, 79206, 100351, 157620, 9903, 31692, 189166, 39745,
    71678, 1477, 91473, 116089, 205897, 50929, 108814, 205904, 190689, 245995, 102906, 1282,
    49983, 71225, 52329, 198752, 181591, 61894, 102042, 3207, 207088, 248243, 154897, 34017,
    29665, 29716, 142702, 53712, 54768, 208220, 279310, 211308, 141175, 91317, 71680, 52494,
    52661, 231432, 168750, 168458, 205941, 155135, 173822, 151158, 151936, 146042, 131225, 22340,
    86833, 213120, 61485, 63075, 11845, 189336, 37325, 11927, 208461, 29697, 91609, 12027, 142286,
    116587, 184563, 54884, 206108, 3678, 184522, 105099, 13840, 188492, 93495, 13894, 137250,
    111093, 249815, 141644, 103593, 82048, 64337, 290132, 208880, 290159, 290172, 106140, 106159,
    106165, 213194, 133513, 274151, 288640, 226804, 249079, 290178, 44162, 210390, 248497, 24866]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [20085, 25270, 20098, 35555, 70028, 82234, 59201, 51786, 94363, 27318, 81, 51723, 70112, 207912,
    36627, 8766, 20494, 181803, 115790, 91152, 39500, 20615, 224030, 77115, 144164, 79206, 50136,
    52777, 28404, 20715, 190689, 25470, 109835, 203260, 196327, 131061, 79351, 55207, 129729,
    141175, 130963, 32867, 59830, 25694, 71225, 110316, 131110, 9197, 21429, 79930, 130480, 79662,
    22334, 248243, 198080, 207407, 40150, 86351, 29874, 137250, 61666, 78217, 108872, 205820,
    141644, 111178, 111808, 205887, 203366, 131135, 237031, 183679, 168750, 205989, 60738, 77408,
    218969, 175259, 10313, 158171, 146042, 151426, 237517, 3366, 171996, 38970, 22358, 206774,
    2351, 243949, 168979, 198836, 38994, 37325, 197089, 91609, 53712, 13146, 105042, 13195,
    167331, 185814, 203622, 111663, 61681, 35274, 22733, 132068, 128374, 199960, 103593, 93899,
    232724, 235800, 143961, 191020, 213194, 15965, 194043, 140315, 193132, 290193, 121593, 241224,
    17139, 129770, 68671, 290219, 290229, 178348]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [20085, 25270, 35555, 70028, 272317, 82234, 51786, 32432, 36627, 20494, 77115, 49906, 20615,
    109835, 45735, 35212, 219225, 224030, 8339, 27460, 79206, 52777, 22186, 85614, 25470, 32361,
    190689, 145645, 50136, 189166, 141234, 91473, 231432, 131077, 205897, 79351, 11362, 259613,
    185951, 59830, 52413, 85594, 145629, 116814, 21429, 165798, 79662, 181591, 205989, 155135,
    3207, 154897, 207407, 208281, 12027, 95369, 78217, 108874, 234994, 205820, 111725, 129729,
    111808, 32867, 76698, 93384, 102906, 25694, 39859, 1309, 52494, 70953, 131135, 25755, 120627,
    173822, 155163, 10313, 204453, 77937, 253955, 196374, 245694, 241253, 3366, 38970, 206776,
    168979, 63075, 37325, 197089, 232132, 147521, 205952, 91609, 13146, 183703, 13195, 179092,
    204305, 79989, 185814, 111663, 147141, 249815, 138446, 22733, 132068, 205137, 93899, 97967,
    84016, 232724, 147763, 236472, 239588, 106165, 290241, 23909, 192160, 113861, 290193, 121593,
    276564, 216011, 290261, 135130]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [81876, 20085, 25270, 20098, 25536, 20188, 35157, 27318, 109795, 8766, 138005, 115790, 59201,
    181803, 224056, 20464, 70112, 49906, 237447, 85088, 28404, 189166, 77115, 109835, 25694,
    85614, 27460, 203260, 48501, 79930, 130480, 11362, 188499, 20715, 59830, 205887, 1477, 131110,
    79959, 22334, 86351, 105042, 167331, 163686, 111178, 91156, 45735, 47312, 102906, 166508,
    131135, 168750, 60845, 3207, 185084, 146042, 61002, 237517, 207088, 248243, 71270, 38970,
    198836, 263191, 38994, 208451, 13091, 12027, 13146, 97313, 203622, 108872, 234994, 147160,
    205810, 141644, 132068, 128374, 199960, 103593, 82048, 196456, 143961, 213194, 287815, 194043,
    290219, 290274]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [20085, 27260, 25257, 47950, 32210, 27237, 25270, 49897, 32238, 81, 94363, 51799, 224030, 70028,
    32242, 47967, 25470, 91148, 25363, 123591, 118144, 203180, 27318, 25503, 70187, 81950, 31691,
    79192, 8766, 82740, 36637, 181803, 48369, 59154, 109835, 290290, 51723, 51756, 102562, 198521,
    59099, 203200, 75909, 32867, 39500, 28476, 92793, 212068, 145129, 222169, 129124, 20310,
    196975, 52117, 8443, 190991, 104152, 229177, 47254, 45689, 32690, 32361, 231286, 59069,
    144400, 52777, 52302, 79662, 79351, 50834, 48555, 79206, 76754, 9197, 20884, 39814, 203404,
    28754, 77115, 207912, 48527, 50136, 74746, 9717, 76889, 26108, 145301, 196327, 21326, 47151,
    51944, 203333, 59830, 203260, 22154, 118253, 1692, 45973, 82908, 145499, 168750, 192646,
    104593, 21347, 71063, 1464, 145558, 131034, 4835, 10313, 2066, 38970, 102788, 86351, 138638,
    128374, 21121, 25694, 39549, 59581, 70692, 75083, 27734, 21429, 123860, 31973, 60738, 102776,
    189738, 155144, 131308, 248272, 158197, 76231, 156939, 61322, 110669, 40523, 207407, 61108,
    155244, 181737, 147505, 71973, 224462, 216336, 138584, 105042, 163862, 157991, 29357, 167331,
    49626, 48656, 55207, 77578, 40655, 138697, 131703, 107946, 72206, 175680, 232516, 100981,
    188499, 111805, 199759, 141696, 25927, 93384, 60026, 145364, 21117, 59771, 110012, 27683,
    110371, 26066, 116056, 203344, 96036, 71225, 144176, 203366, 131135, 131110, 120627, 116814,
    151018, 198860, 154378, 1945, 236109, 77408, 131160, 243981, 217234, 222204, 158171, 203430,
    193690, 123945, 53425, 207381, 198080, 171996, 137837, 61385, 131413, 11158, 75372, 181684,
    61981, 54493, 243949, 40150, 3567, 61548, 180286, 30198, 10169, 29068, 197089, 228898, 163526,
    166727, 172038, 199496, 11346, 175638, 13195, 245122, 12250, 40271, 212169, 79989, 2805,
    185814, 203622, 78186, 239489, 78199, 256999, 61666, 72857, 35274, 83242, 63905, 22733,
    111142, 132068, 40903, 111178, 111755, 107722, 62872, 11577, 136277, 41536, 13645, 34413,
    12966, 218608, 290319, 290326, 232606, 225165, 132177, 290342, 290362, 158981, 105537, 266815,
    97967, 84016, 207472, 152868, 65044, 207488, 290376, 78424, 65268, 235800, 290392, 197719,
    181221, 132895, 65938, 290413, 217597, 160255, 143961, 289959, 246662, 205447, 203844, 290429,
    274894, 51109, 257388, 211492, 133597, 15965, 264415, 290445, 95774, 67602, 281550, 189476,
    228633, 226948, 264628, 290461, 195673, 290473, 290495, 128747, 285664, 243233, 98971, 68671,
    223901, 290229, 24905, 31594, 290509, 19983, 258813]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [204284, 231876, 58951, 35157, 74525, 25801, 20196, 35134, 8373, 154328, 91152, 20715, 203226,
    116113, 31784, 100441, 145325, 26309, 10100, 248243, 13146, 181529, 141644, 111808, 51786,
    120361, 205885, 92450, 28582, 185677, 224180, 35280, 101747, 21743, 248260, 91270, 175259,
    1770, 223906, 237517, 3366, 71270, 22358, 206774, 157644, 2413, 259141, 290512, 138414,
    105035, 182118, 32046, 179092, 124389, 78217, 168403, 204341, 289932, 239588, 204378, 43292,
    33089, 155603, 136711, 179945]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [51542, 8111, 91152, 25579, 287, 20715, 82810, 20196, 32711, 123615, 21196, 74757, 272314,
    45735, 95792, 20395, 85279, 76834, 223825, 166599, 896, 51786, 25402, 79842, 20681, 52410,
    21743, 290512, 13146, 203153, 47194, 120361, 185677, 216251, 35280, 173725, 175259, 22358,
    72641, 137800, 85667, 163518, 248697, 138414, 235047, 182118, 179092, 124389, 102993, 152258,
    5121, 272405, 290530, 232737, 205379, 33089, 290550, 255119, 207081, 58872]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [204284, 8111, 20130, 35555, 35134, 184045, 82234, 203226, 82810, 25579, 32711, 51786, 272314,
    8285, 85279, 219264, 95792, 20681, 59559, 118569, 223825, 22186, 165798, 203277, 228262,
    290512, 211394, 229466, 121784, 31784, 205885, 92450, 1453, 145629, 96051, 1653, 168458,
    21743, 82471, 248260, 91270, 10100, 144478, 223906, 22358, 218557, 151294, 138414, 235047,
    105035, 179092, 129174, 279469, 78217, 111725, 204341, 111808, 272405, 239588, 33089, 155603,
    290550, 7640, 268932, 207606]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [51542, 81876, 8111, 58951, 154328, 35157, 20238, 20715, 50, 20196, 48320, 91152, 45735, 82810,
    59201, 272314, 95792, 85279, 28582, 20395, 396, 28870, 100441, 896, 236551, 107485, 21743,
    248243, 52410, 216251, 101747, 100635, 53355, 248697, 100591, 13146, 179092, 102993, 5121,
    103593, 214699, 205379, 43292, 33089, 120236]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [204284, 20085, 32218, 20130, 27260, 25257, 25270, 35555, 74525, 94363, 70028, 35134, 25330,
    20310, 82234, 118144, 224030, 25579, 25363, 203226, 25470, 59154, 79192, 47967, 59099, 263661,
    48369, 95865, 36637, 129124, 28476, 109833, 20615, 20681, 36414, 32867, 190991, 59559, 32361,
    219264, 51786, 8285, 130963, 31784, 52777, 20884, 82908, 207986, 231978, 59069, 207912, 52302,
    79662, 207324, 203344, 1453, 28582, 165798, 196327, 131034, 136740, 205989, 77115, 92402,
    92450, 25694, 203366, 70692, 75083, 50136, 21412, 76754, 22186, 9197, 229208, 224180, 145325,
    105035, 105268, 93384, 59830, 173764, 1464, 27734, 116814, 180376, 103179, 91609, 62453,
    40297, 61666, 83242, 168403, 205820, 128374, 145676, 48555, 79206, 52801, 203260, 102906,
    22154, 205885, 192713, 8988, 70953, 21429, 1653, 155115, 155135, 131160, 248260, 204704,
    102776, 189738, 10100, 10313, 222204, 54304, 229505, 181684, 77513, 54493, 207407, 218557,
    185111, 259141, 61110, 168979, 102788, 188324, 173974, 119041, 86351, 290512, 138414, 175453,
    138584, 169066, 235047, 163446, 230955, 179092, 48656, 259613, 138697, 239489, 78217, 108874,
    204917, 72927, 152412, 63905, 208309, 138446, 102127, 130583, 211394, 111725, 129729, 188499,
    204341, 185417, 111805, 111808, 70873, 110012, 110371, 85594, 198860, 31973, 154378, 60738,
    168458, 146735, 243981, 218969, 175259, 4835, 53144, 131308, 144478, 248272, 193690, 241253,
    3366, 38970, 61322, 22358, 110669, 165514, 157644, 208158, 54462, 207420, 166667, 61548,
    100549, 37325, 197089, 119038, 146277, 228898, 163526, 124264, 116971, 95335, 183703, 13195,
    117033, 63150, 29357, 138638, 40655, 13318, 79989, 185814, 204884, 279469, 111663, 180978,
    4309, 40903, 290569, 132214, 290584, 93899, 261773, 257341, 269444, 97967, 84016, 207488,
    5530, 290376, 239588, 139500, 106165, 207516, 181221, 194742, 222246, 205443, 43360, 203844,
    290429, 289979, 257389, 201201, 211492, 15965, 193132, 67571, 67602, 270060, 189476, 262436,
    228633, 290193, 226948, 84581, 7640, 121593, 241224, 290473, 203980, 290605, 195728, 68182,
    222069, 129770, 290055, 68671, 290612, 290625, 216011, 241544, 207606, 244708, 290654, 207638,
    227668, 290662, 290675]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [25240, 8248, 91148, 25801, 237, 20537, 144392, 8373, 222169, 8339, 8689, 219225, 52117, 35212,
    20494, 197451, 272317, 20369, 144400, 165437, 59573, 32711, 47151, 102331, 52413, 1692, 82861,
    116127, 185951, 83288, 141234, 156863, 60582, 77937, 204464, 158226, 36954, 192646, 168835,
    39859, 52894, 1309, 76020, 39805, 145629, 122335, 116241, 71710, 36583, 21322, 82471, 204970,
    218730, 221655, 253955, 245694, 198080, 110626, 168291, 63075, 263761, 232132, 138566, 95369,
    181531, 246264, 206443, 62534, 72206, 232516, 124956, 4401, 289902, 290691, 220095, 192160,
    16559, 206921, 268928, 290705, 276564, 256254]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [8111, 32238, 32242, 91148, 25801, 8766, 51799, 70187, 198521, 95851, 81950, 222169, 145129,
    51723, 76822, 75909, 39500, 32690, 45689, 144400, 52117, 70317, 32711, 47151, 229177, 141234,
    223825, 1692, 203404, 79930, 31691, 192646, 51756, 96051, 82861, 123860, 145301, 118614,
    71973, 158226, 131703, 232516, 229466, 104593, 203333, 21121, 26066, 144176, 131135, 76020,
    145629, 145558, 74746, 79351, 50834, 21326, 77408, 72525, 21743, 82471, 84929, 204464, 151426,
    198080, 259560, 61361, 243949, 40150, 167191, 163518, 184175, 175638, 95369, 105042, 55207,
    72857, 72206, 119931, 175680, 111142, 124956, 100981, 107722, 272405, 290362, 187023, 274894,
    268932, 128747, 31594]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [8111, 25240, 31662, 138004, 145129, 8766, 168006, 51799, 95851, 144392, 27452, 20537, 222169,
    76822, 219225, 204543, 70317, 45689, 197451, 165437, 80382, 32690, 20494, 32711, 52413,
    141234, 1692, 82861, 203404, 145164, 35212, 104593, 168835, 21121, 71710, 77937, 204464,
    184175, 117344, 20369, 31691, 75029, 51756, 20716, 32772, 96178, 203333, 71062, 1309, 39780,
    131110, 76020, 39805, 145629, 145558, 116241, 28737, 21322, 118614, 207827, 151896, 2084,
    253955, 245694, 198080, 11737, 35922, 232132, 290727, 246264, 131703, 206443, 40851, 62534,
    72206, 23603, 124956, 4401, 273803, 172901, 268932, 290705, 264744, 98934, 290219, 251643]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [20196, 91148, 25801, 237, 8766, 181803, 51799, 144392, 95851, 39500, 8373, 51723, 222169,
    145129, 20494, 27318, 45689, 32690, 141175, 28404, 26309, 116127, 20369, 144400, 197451,
    52117, 229177, 76889, 47151, 1692, 203404, 192646, 51756, 59573, 48527, 79930, 123860, 79351,
    50834, 40150, 71973, 138566, 55207, 232516, 83288, 104593, 203333, 21121, 45973, 39805,
    145558, 74746, 21326, 77408, 82471, 60578, 155144, 158197, 76231, 151426, 123945, 198080,
    171996, 259560, 243949, 2413, 214431, 181529, 105042, 290737, 203622, 206443, 175680, 111142,
    111178, 4401, 289902, 290342, 290362, 289932, 65268, 143961, 289959, 217607, 274894, 24419,
    268932, 290219, 290261]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [81876, 20085, 27260, 20098, 49897, 25270, 81, 58951, 94363, 224030, 50, 20196, 206559, 27318,
    25801, 109795, 231876, 154328, 35157, 141175, 130963, 25363, 59201, 203170, 91148, 25503,
    115790, 45735, 181803, 192646, 396, 59099, 28554, 91156, 290290, 212068, 102562, 20715, 92793,
    190991, 47151, 100273, 59363, 45689, 32690, 28404, 104152, 144400, 277655, 258820, 25927,
    21333, 45786, 79959, 107485, 70112, 183679, 100441, 168750, 116113, 47254, 20395, 118253,
    76889, 896, 236551, 21326, 77115, 47286, 131110, 95273, 75083, 9717, 131028, 136740, 21098,
    52672, 59830, 71063, 205887, 39549, 27734, 9197, 79930, 82908, 107506, 36583, 137043, 22334,
    241950, 181529, 207147, 107854, 77578, 188499, 77369, 104593, 21347, 70880, 25694, 8998,
    59581, 1464, 101747, 77396, 60738, 77422, 185724, 107605, 10313, 1770, 237517, 248243, 53355,
    198080, 38970, 147505, 30198, 198836, 197089, 216406, 86351, 130434, 13146, 32046, 157976,
    105042, 147028, 48657, 55207, 4029, 263693, 40812, 204919, 132064, 108029, 111178, 175361,
    108883, 9664, 59765, 48501, 166508, 49983, 165494, 1157, 109992, 116056, 1351, 144176, 203366,
    131135, 151802, 154378, 266626, 1978, 204970, 118989, 141344, 222204, 146042, 248272, 203430,
    146790, 152027, 171996, 71270, 110669, 85667, 61548, 22409, 104653, 29068, 191215, 71973,
    224462, 166727, 29320, 55885, 182118, 105129, 199079, 167331, 40271, 111560, 158599, 290737,
    146357, 204869, 203622, 239491, 26882, 108872, 35274, 206590, 206649, 63426, 63453, 180978,
    141644, 232516, 128374, 121784, 56060, 54148, 146693, 5121, 230964, 64034, 218608, 64120,
    216451, 290362, 103593, 82048, 164224, 98227, 290376, 289932, 235800, 205340, 143922, 167509,
    93175, 143961, 289959, 191020, 43292, 213194, 287815, 206864, 203844, 6640, 206451, 274894,
    181306, 24419, 43565, 126107, 193128, 192381, 98971, 101873, 290219, 211690, 211701, 239781,
    290229, 90725, 24897, 290765, 241566, 244708, 290110, 18979, 205765, 290274, 121601, 39097,
    101474, 290675, 216841, 107107, 127836, 47567, 19851, 120236]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [51542, 204284, 25257, 35134, 74525, 8766, 49906, 20188, 48320, 28476, 20369, 59154, 31784,
    8285, 92536, 21412, 47967, 1477, 138005, 59111, 79336, 120645, 185084, 95729, 191255, 237080,
    289918, 205120, 290771, 5422, 244871, 246662, 241544]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [51542, 25257, 107449, 85088, 20238, 8766, 48369, 25470, 28476, 51799, 47967, 51756, 109835,
    48320, 214127, 59154, 196975, 31691, 75909, 32867, 222167, 204119, 294, 51944, 48555, 203388,
    102790, 105179, 203669, 203200, 52410, 203260, 27560, 21121, 70692, 52777, 74746, 145499,
    216251, 59788, 144469, 223906, 206992, 123945, 95729, 180286, 10169, 212169, 48962, 95389,
    105537, 186190, 246662, 33089, 68671, 19983]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [27237, 204284, 25257, 35134, 20369, 74525, 8248, 36637, 8766, 28476, 51799, 59154, 196975,
    21412, 47967, 8285, 48369, 52801, 52777, 130387, 25470, 31784, 109835, 51756, 32867, 70692,
    50136, 74746, 185677, 84781, 52302, 145325, 102776, 123945, 203260, 21121, 237031, 21429,
    20884, 224180, 196327, 131160, 248260, 218969, 91429, 207381, 206746, 61322, 180286, 263761,
    105035, 158515, 29874, 212169, 72206, 83242, 111805, 205120, 105537, 93899, 207472, 181221,
    246662, 194043, 264415]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [51542, 35134, 107449, 207114, 25470, 35556, 20188, 49906, 20369, 48320, 51756, 8766, 74525,
    20238, 115978, 294, 214127, 196967, 33190, 92536, 203200, 75909, 222167, 230877, 217072,
    85088, 168021, 141194, 52410, 203260, 21121, 173763, 204619, 145499, 216251, 59844, 144469,
    171974, 31846, 11882, 13152, 207206, 95389, 205120, 109380, 267026, 246662, 33089]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [204284, 39160, 35555, 25470, 173481, 25330, 8180, 32662, 82234, 51786, 272317, 76681, 45698,
    219203, 8285, 51679, 47967, 59069, 70200, 8315, 8339, 20537, 118604, 35212, 20494, 28834,
    20403, 76698, 49906, 32432, 36384, 82268, 49475, 70163, 25612, 266583, 51652, 51909, 28345,
    48359, 48409, 219225, 197451, 130475, 120316, 20615, 33529, 198429, 190689, 102331, 36414,
    32361, 39276, 36471, 8886, 9664, 116773, 102906, 31914, 1282, 75998, 95994, 60006, 219264,
    96178, 92402, 39676, 80264, 76109, 71680, 100603, 116814, 804, 204640, 168115, 77811, 173764,
    8988, 45957, 85625, 145629, 122335, 165798, 145325, 38743, 205989, 47641, 48727, 32772, 21117,
    52801, 52494, 70692, 85594, 28737, 28690, 191005, 110241, 39698, 219235, 9974, 36130, 79206,
    21120, 100351, 198672, 52349, 1899, 21412, 1649, 82993, 9824, 136740, 21322, 180376, 59636,
    70873, 52413, 60382, 75069, 1309, 141234, 76022, 60098, 77367, 85371, 222673, 35280, 219308,
    10806, 236109, 100736, 253944, 138481, 108814, 205904, 26470, 204453, 131193, 219333, 193688,
    11093, 3422, 206062, 137837, 46041, 151544, 71888, 155244, 123112, 185707, 32478, 207154,
    168458, 205941, 143110, 138524, 131152, 143779, 204970, 288973, 96090, 60582, 218730, 190571,
    155155, 217234, 268316, 29182, 198044, 77941, 156720, 10342, 253955, 144478, 193456, 3366,
    257428, 85840, 136087, 249406, 152078, 10134, 2374, 54477, 136105, 2386, 213670, 61485,
    219545, 63075, 96315, 212589, 124264, 116971, 208461, 111397, 22573, 91609, 208281, 111437,
    214234, 63150, 112225, 219690, 40666, 204884, 12415, 211289, 77658, 208220, 168413, 152412,
    50300, 40868, 138763, 102127, 130805, 204341, 97582, 49073, 33957, 254098, 173822, 102776,
    53163, 135347, 131308, 26185, 61256, 2084, 53260, 54297, 199461, 245694, 198991, 54329,
    154897, 275954, 131225, 290798, 219350, 182087, 61548, 96121, 230379, 37325, 268335, 154743,
    172327, 23269, 182040, 199488, 29665, 92862, 138566, 138028, 86399, 97068, 169324, 219043,
    230955, 12062, 184965, 96440, 229380, 2511, 2520, 91459, 97130, 206108, 173899, 34189, 13820,
    4888, 29795, 219395, 172536, 211386, 86587, 55078, 47789, 48953, 206145, 13318, 83722, 175531,
    46358, 55357, 199305, 107689, 40787, 62479, 206443, 40851, 72869, 163961, 75537, 147141,
    63905, 5032, 249933, 111725, 4389, 194353, 130598, 111832, 37674, 83812, 12579, 128478,
    169638, 86679, 48177, 219411, 111909, 219699, 245501, 12709, 219532, 61246, 93584, 50849,
    263761, 190727, 10228, 192800, 147521, 173974, 146277, 11882, 11927, 112138, 96394, 219631,
    55885, 29697, 219660, 232235, 54868, 54884, 100859, 172525, 244004, 204824, 158277, 119056,
    163876, 12128, 37451, 218483, 63203, 55033, 237796, 104791, 77578, 214470, 136270, 124439,
    51223, 124471, 184201, 83240, 204917, 249815, 4216, 40313, 4309, 213735, 109476, 39039, 62624,
    244818, 118792, 129729, 77320, 130002, 86670, 63526, 131751, 211958, 109501, 48701, 37190,
    245915, 228395, 54561, 151589, 110973, 168858, 53705, 23357, 62143, 53840, 35721, 97187,
    105099, 37035, 55068, 144673, 192887, 214399, 143598, 108005, 242094, 62685, 147644, 64212,
    132160, 132214, 166806, 164122, 199936, 205157, 199982, 214642, 223124, 125073, 14162, 219767,
    219779, 84016, 223698, 219852, 290804, 169716, 144755, 214723, 179363, 186297, 205245, 218810,
    98170, 290819, 290841, 14550, 248007, 5325, 219919, 64712, 232724, 290855, 132510, 84081,
    205271, 64938, 290878, 290891, 219199, 105987]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [14726, 5471, 65119, 176270, 5530, 5544, 159546, 290910, 209019, 5579, 194616, 147933, 189763,
    220005, 220026, 220045, 220058, 214898, 200413, 290172, 220069, 220095, 30946, 65222, 106165,
    236696, 264151, 200444, 65380, 290918, 281803, 290932, 204378, 23899, 290946, 65429, 290964,
    220099, 209094, 290989, 291001, 291012, 190072, 148224, 91892, 84243, 264200, 65756, 287719,
    185444, 291037, 218594, 221931, 56213, 190811, 205354, 15472, 212397, 225933, 265620, 209347,
    24248, 190817, 233373, 160361, 226123, 291048, 56408, 220282, 291070, 92917, 262167, 235368,
    43010, 269762, 274749, 291080, 250515, 6345, 289320, 125915, 144856, 282691, 209516, 274845,
    203846, 201062, 291098, 209584, 291118, 291121, 201083, 291145, 290429, 197970, 126045,
    130936, 201127, 177077, 192276, 192294, 220410, 220421, 277375, 220479, 16084, 289389, 256589,
    220527, 220531, 220554, 222017, 220569, 285559, 67051, 277572, 43674, 220601, 143564, 140435,
    16134, 220614, 88789, 244967, 220687, 153342, 242959, 126365, 290445, 140626, 230795, 260060,
    270060, 262405, 16559, 84539, 170887, 281563, 287354, 290027, 267424, 291167, 189507, 217785,
    263410, 283397, 89265, 220745, 134149, 211526, 89337, 289515, 291169, 263322, 121576, 114241,
    134236, 210021, 283901, 7480, 57603, 134332, 50553, 279847, 134340, 270244, 260143, 220816,
    44261, 255278, 226948, 68029, 265495, 136504, 245281, 220896, 211626, 220917, 291192, 264669,
    291208, 195732, 220934, 149486, 290705, 155917, 276564, 167702, 291217, 221033, 195785,
    221040, 161685, 264744, 223873, 243285, 153476, 264798, 270370, 255477, 17566, 149745, 211665,
    262649, 68338, 121180, 264839, 221113, 291242, 270586, 98934, 195978, 221120, 202379, 288295,
    18214, 68761, 119980, 202627, 213871, 221244, 202684, 291255, 221274, 90725, 291270, 243704,
    188160, 150023, 221289, 99528, 239821, 221329, 288584, 221350, 181469, 135005, 69321, 180057,
    218463, 291293, 221370, 221379, 221404, 288136, 19199, 167921, 275627, 221445, 25029, 19289,
    162721, 251643, 135130, 183416, 221461, 204050, 178617, 19595, 190448, 32201, 267924, 19620,
    288186, 45445, 231714, 221482, 150440, 221513, 128008, 203040]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [36304, 20081, 25240, 207114, 74541, 31662, 33413, 58959, 35171, 168006, 115850, 27264, 230855,
    115822, 237, 25787, 25536, 31692, 8161, 8367, 59099, 25579, 59205, 33434, 8248, 115831, 75798,
    47151, 28851, 189166, 49496, 130963, 94146, 25812, 70378, 59504, 207907, 20426, 280077, 36439,
    45735, 85253, 223595, 36333, 207898, 51712, 36460, 79252, 192687, 121711, 39392, 25937, 31951,
    26393, 1218, 107460, 85527, 154622, 33597, 36581, 70502, 102643, 212089, 77046, 228269, 10004,
    9903, 94163, 71678, 70925, 39859, 39694, 207984, 196336, 27474, 203281, 9518, 184084, 25695,
    1527, 52894, 82425, 28889, 116127, 26411, 174840, 277490, 75882, 77926, 154070, 94235, 111027,
    13894, 105202, 214525, 74804, 39525, 245995, 118221, 71062, 59758, 70441, 116140, 291301,
    2030, 151936, 151989, 189723, 222704, 30106, 214086, 146120, 34017, 29277, 138242, 188324,
    55779, 116297, 54619, 54674, 265560, 199807, 118738, 54749, 219636, 245125, 206128, 124421,
    260431, 3993, 232569, 259623, 62526, 77674, 274226, 194342, 211308, 123466, 110292, 1035,
    157553, 39745, 27560, 102830, 59591, 70831, 82244, 1582, 237031, 91477, 212524, 85580, 10971,
    21768, 92845, 75257, 193441, 230984, 110647, 48738, 29562, 291314, 257570, 10466, 101768,
    181737, 169012, 180435, 243960, 26254, 116930, 123438, 232132, 60670, 108857, 122538, 118715,
    208182, 219725, 158236, 11378, 35342, 104976, 158520, 169593, 182138, 211258, 11436, 144539,
    122471, 206543, 78093, 221772, 146351, 280385, 46373, 109457, 147118, 158655, 141612, 131702,
    13961, 279310, 271905, 223461, 120784, 41040, 145896, 56117, 73501, 112785, 125594, 222762,
    160251, 166989, 174283, 142632, 286679, 84369, 287793, 141969, 43413, 257497, 43430, 192160,
    193062, 246843, 259875, 260649, 177093, 222515, 257234, 220433, 291331, 254984, 288812,
    216680, 165996, 67592, 209882, 282081, 135684, 123339, 7604, 288730, 189580, 24651, 288020,
    243202, 251261, 134543, 196763, 175094, 115100, 210457, 212819, 174619, 291346, 291368, 24866,
    210703, 288756, 288100, 118880, 291384, 39117, 210799]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [30, 20310, 25533, 20098, 198454, 25344, 115800, 506, 8373, 51160, 142196, 39446, 25257, 35846,
    280354, 33230, 237447, 150943, 9550, 110060, 109809, 115876, 70319, 185657, 85236, 129780,
    92689, 228178, 52370, 39573, 25640, 21139, 9147, 80800, 83011, 103107, 123633, 169054, 124494,
    239506, 62580, 173529, 147246, 7520, 205668, 272117, 81802, 288830]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [81889, 40, 74525, 20310, 8373, 25257, 91148, 109833, 39446, 31784, 204303, 203226, 150935,
    50912, 234887, 75029, 59081, 198773, 82861, 241339, 198454, 28476, 36627, 51160, 115915,
    110012, 84864, 198658, 52329, 80457, 100313, 118614, 246236, 77549, 39573, 25640, 49983,
    116241, 145424, 221599, 21472, 85638, 199445, 51344, 2333, 80620, 45857, 62017, 166706,
    228898, 157942, 11986, 117033, 55181, 93754, 199315, 141643, 123505, 261444, 205668, 273075,
    210181, 167103, 234339, 288830]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [30, 74525, 25533, 129780, 35846, 39446, 75029, 198454, 31784, 234887, 204303, 51160, 36627,
    142196, 237447, 203226, 150943, 115915, 109809, 154323, 70319, 70623, 33230, 8492, 168835,
    135320, 204478, 86595, 249937, 115876, 52370, 39573, 166508, 25640, 84864, 82861, 198658,
    80280, 83011, 103107, 85638, 218221, 123633, 77549, 54602, 288692, 154389, 55181, 211274,
    173529, 78567, 291399, 210181, 260230, 272117, 288830]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [30, 40, 74525, 20310, 25257, 39446, 506, 115800, 142196, 31784, 8373, 203226, 28476, 59081,
    110060, 50912, 234887, 21681, 118145, 115871, 70908, 154817, 208047, 77512, 154389, 77692,
    200924, 167654, 281183, 68006, 205668, 68155, 288830]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [40, 20081, 20130, 32218, 25240, 74525, 31662, 25355, 25257, 35171, 81912, 20310, 70042, 35134,
    154530, 138004, 25363, 168006, 25579, 59154, 198454, 203226, 145164, 234887, 130963, 20681,
    75029, 165437, 109833, 214128, 31784, 36637, 82886, 70367, 263661, 115915, 204543, 36439,
    100269, 70596, 20450, 59081, 59099, 28476, 82861, 123794, 174840, 145424, 131034, 70105,
    20716, 9366, 229208, 118614, 39780, 70953, 71710, 38897, 207986, 196336, 221599, 118686,
    94163, 198698, 71062, 22154, 39859, 110012, 50912, 102830, 84864, 76754, 28889, 22186, 100313,
    21472, 207324, 131600, 199315, 145676, 9518, 52894, 116140, 9136, 151790, 198748, 119041,
    142269, 81978, 11986, 35342, 208488, 237787, 151661, 23603, 93384, 168835, 102734, 198773,
    92450, 48050, 25640, 1529, 1453, 207720, 39805, 116241, 77125, 31973, 155115, 131262, 146735,
    3185, 185085, 100489, 72551, 198937, 204704, 204464, 198080, 173918, 51344, 181684, 246236,
    35922, 85879, 80620, 168979, 29277, 21904, 101768, 146260, 118709, 158226, 175453, 199793,
    199817, 142709, 94235, 199551, 169066, 163446, 54807, 290727, 189240, 163857, 124661, 117033,
    179092, 75473, 29357, 124420, 259613, 138697, 62453, 259623, 152308, 62534, 78217, 151635,
    138446, 211394, 146431, 124956, 111808, 249181, 26338, 50136, 25755, 166610, 157734, 96104,
    147448, 208134, 4835, 21768, 207185, 151989, 196374, 91545, 138334, 206033, 61322, 48738,
    229505, 230456, 30106, 1826, 2333, 118275, 77257, 185111, 166667, 131580, 123638, 172024,
    241422, 224353, 232132, 29650, 54674, 108857, 228898, 116206, 246377, 95335, 97039, 80897,
    211258, 208558, 204305, 217959, 4062, 175664, 199116, 97363, 111663, 185951, 191411, 163718,
    185417, 37654, 111805, 291413, 231852, 291437, 289072, 139137, 64242, 205137, 208750, 290584,
    23785, 200036, 291452, 261773, 97967, 5616, 65181, 291456, 273803, 291482, 84216, 194742,
    231758, 160251, 282960, 252670, 200924, 200947, 192160, 195006, 78567, 43541, 193408, 291492,
    288812, 183826, 270016, 284696, 89153, 265896, 123505, 67997, 290473, 206921, 268928, 203980,
    273075, 204526, 290055, 206292, 202329, 179923, 115096, 120181, 58304, 270617, 127353, 291515,
    271412, 118880, 290654, 256254]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [27264, 25801, 8248, 237, 28851, 39446, 204303, 27452, 218168, 222355, 20369, 28403, 70317,
    35597, 36374, 115822, 36333, 207898, 8289, 8367, 51712, 36583, 8373, 82835, 8689, 8925, 79252,
    228269, 45735, 59688, 189016, 51160, 189166, 8935, 70433, 9386, 32895, 277490, 39648, 206606,
    193441, 104976, 214348, 260431, 240590, 39525, 47393, 39573, 217969, 192713, 198658, 38814,
    77046, 4809, 246041, 214084, 206522, 271455, 155228, 188324, 243960, 77549, 173866, 82001,
    184175, 36940, 86355, 118738, 163429, 254094, 23428, 46373, 147118, 123466, 214525, 12471,
    269444, 6721, 222515, 216680, 209888, 7622, 243202, 17310, 175094, 174619, 247679, 39117,
    210799]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [92295, 27260, 25270, 118144, 35597, 39446, 224030, 204303, 222355, 144392, 27452, 429, 70317,
    80382, 222169, 229197, 59559, 36333, 95865, 82835, 76822, 207898, 36374, 70463, 52377, 59688,
    52730, 52777, 189016, 79192, 32728, 39525, 48555, 39573, 28582, 76231, 10645, 102788, 172468,
    51160, 8373, 154323, 48369, 207912, 198640, 50890, 47393, 25694, 192713, 59721, 203344, 1168,
    39694, 82457, 52869, 38814, 21429, 52302, 77042, 189738, 248272, 40523, 234940, 180416,
    110859, 188324, 146982, 108621, 86355, 224463, 217307, 138414, 157942, 103179, 138584, 163429,
    199100, 72927, 158917, 269444, 200092, 200867, 258126, 222515, 67571, 127729]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [92295, 35862, 69946, 8248, 237, 39446, 204303, 51875, 70061, 222355, 25446, 70317, 35597,
    28403, 80382, 109809, 218168, 207898, 36333, 222169, 8689, 79252, 45735, 70463, 8925, 59688,
    52730, 102837, 189016, 277490, 51160, 189166, 154323, 82955, 52777, 52302, 273745, 39648,
    193441, 224463, 163586, 104976, 108874, 39525, 47393, 39573, 59721, 1168, 59591, 82244, 1594,
    198658, 38814, 9386, 32895, 77046, 39909, 206606, 246041, 180639, 76231, 29238, 214084,
    156757, 271455, 281577, 23079, 102788, 188324, 173866, 36940, 107773, 157942, 138584, 217521,
    254094, 111443, 23428, 229362, 260431, 138750, 131981, 123466, 269444, 291523, 43442, 134417,
    243202, 175094, 196839]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [27260, 91148, 8248, 25801, 237, 429, 27452, 20369, 70317, 33451, 8689, 229197, 52117, 36374,
    32728, 82835, 185, 8373, 95865, 79252, 70433, 45735, 70463, 198579, 52377, 59688, 52777,
    36583, 183703, 214348, 52730, 206526, 2439, 10645, 102788, 108874, 62562, 189166, 48555,
    192713, 59721, 1168, 82457, 75083, 27734, 28582, 21429, 70967, 77042, 116127, 151835, 77899,
    199445, 248272, 54434, 151487, 271455, 10466, 110859, 188324, 27850, 146982, 86355, 138414,
    157942, 138584, 163429, 104976, 199100, 131981, 214515, 240590, 158917, 199920, 257341,
    269444, 5687, 222246, 271131, 161247, 7622, 244708]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [20081, 25240, 74525, 25286, 20138, 81889, 31662, 74541, 35862, 33413, 35171, 204303, 168006,
    81912, 69946, 234887, 198454, 8248, 138004, 25579, 109775, 33432, 115822, 115831, 51875,
    25446, 145164, 154323, 39446, 100208, 109833, 28851, 75029, 203226, 36627, 70378, 28403,
    51160, 70061, 20426, 130963, 115915, 109809, 115876, 218168, 31784, 280077, 59504, 35597,
    70317, 214128, 35134, 8689, 150935, 8563, 36439, 36460, 8925, 154622, 36333, 207898, 100269,
    145342, 70105, 79252, 82861, 9366, 9386, 32895, 118614, 168835, 102734, 28893, 22186, 236058,
    189016, 36686, 145424, 94163, 20716, 8935, 110012, 198658, 77046, 228269, 203281, 21176,
    273745, 221599, 45735, 8492, 9518, 47393, 92450, 25640, 212089, 59688, 217969, 174840, 83011,
    70502, 189166, 39525, 245995, 25695, 116140, 38814, 207986, 204464, 29277, 166667, 10218,
    54674, 35342, 259623, 163718, 39573, 71062, 39859, 52894, 84864, 70441, 82425, 116241, 39648,
    131248, 72551, 207827, 181916, 291301, 118989, 193441, 229505, 30106, 246236, 35922, 155228,
    172024, 23187, 82001, 232132, 184175, 108857, 228898, 224463, 123122, 157942, 94235, 217521,
    104976, 23428, 117033, 144539, 158386, 124420, 260431, 217959, 105202, 259613, 131702, 40836,
    123466, 208318, 124956, 223103, 185417, 252743, 184532, 121711, 9936, 145676, 71202, 39747,
    9065, 102830, 59591, 39694, 39780, 52749, 110384, 82244, 50136, 25755, 1594, 154811, 85580,
    168827, 151790, 866, 145949, 168157, 224526, 179009, 206606, 100489, 246041, 74920, 204704,
    86169, 206615, 2030, 21768, 85638, 218221, 151989, 230984, 138334, 61322, 48738, 230456,
    152061, 74953, 214084, 77257, 80620, 54522, 101768, 10595, 54581, 62017, 188324, 243960,
    77549, 123438, 29650, 163551, 172351, 118709, 107773, 81978, 11378, 11986, 118738, 165763,
    254094, 97039, 219632, 111465, 124661, 229362, 22594, 122471, 55181, 204305, 119233, 4062,
    147118, 107698, 129390, 158655, 244604, 232474, 138750, 191411, 175370, 112413, 97484, 61764,
    112465, 122185, 76329, 103534, 271088, 94265, 289072, 143207, 87501, 261773, 291523, 216485,
    268820, 176233, 266854, 65181, 291456, 291482, 291542, 291561, 141969, 43421, 43442, 259875,
    78567, 291399, 88761, 223769, 291492, 288812, 113852, 165996, 243004, 209888, 123505, 16655,
    261444, 291568, 57792, 7604, 226974, 291591, 291606, 243202, 210181, 245729, 260249, 234101,
    17310, 38311, 290055, 206292, 291623, 44665, 212426, 90137, 202329, 175094, 167103, 58304,
    213273, 270617, 249105, 127352, 291519, 118880, 39117, 288830, 210799, 290679]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [30, 36304, 92295, 58959, 31692, 8161, 35846, 207907, 115850, 27264, 142196, 47151, 25812,
    36514, 59205, 178, 36340, 59527, 71710, 102643, 49496, 52830, 26393, 33597, 10004, 9903,
    23079, 54619, 52370, 103107, 156893, 36775, 189723, 137795, 55779, 63333, 274226, 111808,
    223461, 254984, 17139, 251261, 291368, 272117, 239179]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [40, 92295, 32218, 25355, 20310, 166041, 154530, 59154, 36514, 25363, 70463, 178, 20450, 59081,
    59527, 70596, 36340, 277997, 204543, 263661, 102837, 76754, 76894, 28825, 118686, 163586,
    169066, 11436, 152308, 28476, 22154, 1529, 82955, 59721, 70953, 77121, 198937, 2150, 1826,
    51344, 71438, 271455, 23079, 21904, 123638, 54602, 116206, 246377, 175453, 199817, 179092,
    75473, 62534, 199315, 146431, 104862, 111808, 231852, 269444, 14750, 195006, 270016, 134417,
    183979, 272117]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30, 92295, 25812, 25363, 95479, 207907, 36514, 27264, 70463, 223015, 204568, 253249, 178,
    47151, 36340, 102643, 59527, 49562, 102837, 224207, 10004, 20450, 28386, 211194, 263661,
    52370, 23079, 152308, 274226, 20261, 142818, 123149, 80457, 103107, 165717, 100636, 10971,
    156893, 29238, 266404, 83545, 118275, 116206, 116641, 63333, 77642, 62534, 279310, 146431,
    111808, 223461, 14750, 106103, 27069, 276924, 201626, 283413, 134417, 272117, 239179]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [40, 25536, 58959, 8161, 25257, 237, 27264, 20310, 20369, 31692, 25812, 59154, 207907, 36581,
    28476, 33597, 100313, 8289, 21904, 54619, 158520, 179092, 274226, 214525, 20450, 123149,
    22154, 1529, 71710, 80457, 21472, 3185, 4809, 29486, 147448, 266404, 189723, 51344, 71438,
    118275, 23079, 138242, 241422, 54602, 116297, 60670, 116206, 175453, 237787, 75473, 116641,
    152308, 62534, 279310, 194342, 199315, 111808, 208703, 291645, 216680, 270016, 181330, 183979,
    291368, 272117]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [40, 74525, 8140, 25240, 25257, 27264, 58959, 25801, 91148, 234887, 85088, 237, 25536, 20310,
    8248, 51681, 207898, 70042, 35134, 8373, 59154, 20369, 70105, 31692, 45735, 51736, 59081,
    31784, 28476, 203226, 189166, 173658, 8289, 8689, 8927, 52117, 36439, 82886, 79252, 36333,
    231432, 9818, 28927, 33597, 198579, 198698, 287524, 181879, 205897, 50912, 228317, 228269,
    52329, 203281, 28809, 9903, 198773, 85580, 145486, 174832, 241339, 181591, 102604, 91317,
    39859, 52894, 22186, 9386, 9332, 136585, 129680, 36583, 145645, 59573, 70433, 91473, 39805,
    85549, 77042, 207986, 21472, 39656, 20932, 39745, 168278, 71678, 84864, 52661, 70967, 198748,
    196336, 157695, 60487, 1705, 214525, 22154, 25695, 71072, 52869, 71710, 116127, 46002, 50929,
    1718, 72471, 185084, 100489, 11651, 22299, 71328, 51344, 206776, 181684, 246236, 231467,
    223061, 34017, 80612, 185131, 21904, 172432, 237787, 189240, 214348, 13894, 22644, 4973,
    179140, 117316, 194342, 92450, 120627, 100313, 207372, 91397, 237579, 3185, 4809, 198948,
    208134, 10100, 199445, 193441, 179217, 146786, 266404, 26199, 229089, 10466, 23165, 146260,
    123122, 100785, 11996, 29716, 104976, 172495, 23428, 291651, 32046, 169593, 182138, 211258,
    124661, 117033, 158050, 75519, 208558, 217959, 109457, 232569, 37589, 4113, 259613, 152281,
    175664, 131702, 78217, 62562, 77692, 131718, 186092, 279310, 211308, 97432, 97447, 81117,
    219490, 192713, 82244, 144314, 156863, 76185, 248260, 204704, 181912, 75257, 207185, 196384,
    208047, 206033, 189727, 257570, 259141, 101768, 100549, 27850, 26254, 232132, 108857, 228898,
    246377, 199793, 103179, 54745, 23412, 199551, 142286, 181531, 116587, 185187, 119202, 34209,
    175657, 3725, 13840, 13866, 86521, 3801, 72765, 138669, 30404, 237730, 37514, 146351, 199315,
    138446, 61723, 83288, 289902, 139137, 242302, 216471, 272432, 208703, 132181, 129478, 289118,
    208750, 200009, 291666, 175905, 97967, 291694, 182377, 94766, 87726, 242397, 206238, 64553,
    216536, 87797, 291700, 207472, 147781, 132622, 249561, 30943, 106140, 291721, 291732, 65291,
    291751, 102228, 291456, 282914, 200467, 23909, 14899, 112785, 170271, 174283, 228498, 142632,
    259839, 200924, 287793, 43430, 192160, 193062, 56761, 274151, 205503, 257234, 220433, 216680,
    287902, 288640, 67592, 89151, 181330, 123505, 206280, 205526, 78713, 82710, 188701, 197524,
    201585, 7330, 290178, 291767, 210042, 213025, 285646, 244198, 261444, 167654, 275467, 7604,
    7622, 68006, 153447, 244241, 223279, 205668, 289585, 68182, 290071, 179923, 175094, 68731,
    174619, 74177, 120181, 58304, 264974, 248497, 291368, 291515, 288100, 118880, 162593, 291788,
    210799]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [36304, 20081, 31662, 207114, 231876, 115800, 8161, 115822, 25787, 39446, 118145, 75798, 59205,
    28851, 316, 143012, 107460, 214127, 506, 129780, 192646, 51712, 94163, 36627, 71062, 52198,
    51440, 157553, 25640, 277490, 288244, 94235, 252778, 207907, 9518, 1527, 39694, 21681, 31951,
    154070, 118738, 144539, 229438, 259623, 123466, 47151, 25812, 52356, 27560, 48050, 59591,
    70502, 151936, 11055, 174858, 77512, 223391, 11193, 116297, 37332, 54619, 116930, 276306,
    60670, 54674, 158236, 35342, 219632, 185180, 208490, 158520, 167226, 146325, 147118, 32539,
    232491, 274226, 179155, 125594, 222515, 114492, 288020, 291804, 251261, 234339, 24866, 210703,
    39117]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [20085, 31662, 25355, 81912, 185, 154530, 20450, 224068, 109835, 36374, 94163, 506, 70367,
    32728, 36627, 47151, 229197, 168006, 51440, 33451, 102734, 82861, 76754, 52198, 198454, 20725,
    100269, 70777, 110012, 192646, 1157, 52730, 32895, 77149, 203297, 204588, 183703, 138697,
    252778, 9518, 52377, 59721, 26338, 116241, 151790, 9366, 38897, 194191, 118686, 72551, 85879,
    223391, 47477, 158226, 175453, 199817, 142709, 208488, 167226, 179092, 131981, 102141, 179155,
    115915, 258, 145676, 71062, 48050, 110371, 39558, 59591, 1453, 82457, 75083, 168827, 155115,
    29484, 77899, 151989, 248272, 52965, 91549, 22340, 199190, 29277, 204747, 110859, 10645,
    46081, 241422, 224353, 146982, 119038, 54674, 95335, 71521, 104735, 219632, 163446, 111465,
    204305, 79989, 4062, 185951, 274226, 191411, 151661, 111808, 291413, 291437, 199920, 290241,
    175010, 200947, 6721, 270016, 113861, 89153, 170977, 57584, 291819, 291836, 273075, 222069,
    290055, 206292, 244708]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [20081, 31662, 207114, 25355, 81912, 154530, 59205, 20450, 35171, 115822, 33413, 28403, 20716,
    107460, 109835, 39446, 36374, 28851, 75798, 25812, 218168, 70367, 168006, 94163, 138128,
    102734, 110012, 82861, 51712, 207907, 20725, 198454, 36627, 25640, 32895, 100353, 221599,
    142709, 260431, 59099, 115915, 8367, 9518, 71062, 39694, 52749, 8968, 28889, 116241, 9366,
    277490, 288244, 206606, 72551, 188324, 154070, 54619, 81978, 158236, 175453, 118738, 208488,
    158520, 179092, 93754, 117274, 259623, 1527, 49983, 85527, 102830, 59591, 38897, 70502,
    155115, 246041, 29486, 3223, 151936, 151989, 174858, 91545, 30106, 214084, 2333, 118275,
    29277, 10595, 241422, 243960, 173866, 116297, 116930, 54674, 116206, 95335, 268341, 11378,
    35342, 219636, 111465, 144539, 4062, 147118, 274226, 123466, 191411, 151661, 12452, 291413,
    291437, 64242, 291452, 214699, 141969, 56744, 78567, 222515, 165996, 57584, 273075, 291804,
    251261, 115100, 234339, 68707, 270617, 24866, 291384, 39117]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [207114, 25355, 115800, 231876, 32690, 28403, 115822, 20196, 20188, 154530, 45689, 59205, 20450,
    118145, 107460, 75798, 214127, 185, 91156, 25812, 36374, 506, 47151, 224068, 59309, 129780,
    1527, 33451, 39346, 229175, 142184, 52356, 3095, 102734, 236551, 52144, 192646, 154328, 47286,
    59765, 1157, 21681, 230413, 77149, 145781, 61062, 83060, 20725, 21347, 1130, 48050, 52749,
    237031, 70980, 84781, 194191, 107605, 54430, 32514, 223391, 47477, 37332, 54619, 13064,
    182118, 157976, 21984, 26902, 199125, 13492, 12452, 8367, 39558, 240801, 21556, 100609,
    204588, 70502, 154857, 40453, 81988, 77899, 10321, 83484, 91549, 84945, 1826, 85879, 199190,
    130782, 198836, 289021, 116930, 205952, 93601, 104735, 158520, 158003, 86475, 41280, 53800,
    199843, 97222, 41346, 30367, 55016, 103268, 107854, 117274, 62495, 116661, 32537, 138982,
    151661, 179155, 208880, 290159, 250058, 291850, 245188, 213194, 6501, 254750, 67560, 173207,
    89153, 277000, 211536, 226804, 249079, 211637, 288020, 251261, 253103, 104381, 24866]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [74525, 20098, 8140, 35119, 58959, 20188, 20196, 85088, 138005, 32662, 70042, 80365, 33422,
    32690, 59201, 92698, 231876, 25801, 211151, 109795, 192687, 74589, 154328, 33451, 224056,
    20369, 141175, 70202, 8315, 316, 26309, 45760, 20389, 49906, 45735, 49475, 36551, 223967,
    35134, 35525, 51652, 206559, 20715, 82786, 91156, 100273, 102331, 32275, 168657, 39346,
    109918, 59309, 288622, 207932, 271499, 36420, 258820, 59667, 189184, 59765, 166508, 240801,
    183679, 39666, 80264, 205887, 47286, 70112, 59581, 52722, 70433, 39805, 21552, 9310, 60006,
    48501, 228317, 21681, 52349, 47312, 1130, 1157, 213641, 196896, 214153, 92495, 9717, 116113,
    130387, 28789, 75135, 173702, 276354, 9129, 203306, 168131, 184490, 178947, 104167, 163205,
    224119, 181879, 1073, 28758, 93336, 236551, 203245, 129694, 26423, 33687, 288955, 35891,
    52661, 120645, 20849, 204640, 131028, 79959, 107485, 47254, 21098, 151126, 92390, 31720,
    75998, 71072, 84781, 38897, 32373, 9824, 52570, 118686, 70650, 79336, 21362, 116056, 76889,
    198752, 1253, 49983, 28737, 168750, 102042, 91227, 185084, 198937, 146934, 10691, 61578,
    146260, 52801, 22154, 214265, 1978, 76170, 3185, 1729, 173500, 143787, 204970, 107605, 96099,
    223505, 199152, 110626, 204174, 122082, 205053, 54493, 47459, 53612, 263191, 10218, 47477,
    26250, 37332, 82000, 276306, 71063, 163275, 207364, 266626, 143045, 39979, 223394, 208130,
    207185, 229485, 213105, 23033, 248243, 116855, 21900, 206033, 95729, 266404, 85840, 47749,
    84945, 229089, 3525, 1864, 85667, 198836, 263761, 108837, 204755, 54593, 147521, 191255,
    13064, 13087, 214213, 100801, 80665, 22612, 4029, 214374, 47517, 87302, 261602, 62445, 86610,
    72991, 32996, 132122, 223425, 97615, 208595, 63630, 112673, 83889, 145949, 168157, 224420,
    2084, 61002, 123454, 50058, 207088, 203543, 85810, 71270, 188297, 85857, 121442, 199069,
    208158, 75389, 175618, 2413, 199170, 163819, 151546, 204747, 10228, 175294, 181952, 23269,
    83560, 138555, 93601, 32030, 26777, 55885, 80887, 142702, 104735, 23420, 104751, 54768, 13152,
    181529, 124661, 54898, 258872, 184522, 29780, 12128, 147028, 2813, 77607, 77629, 56012,
    137250, 56029, 104837, 81117, 97458, 179165, 291864, 32556, 37674, 72236, 135484, 252739,
    49055, 96674, 104206, 164013, 102169, 111929, 104902, 76059, 104913, 109497, 147306, 245503,
    83332, 63973, 180305, 4613, 34413, 77807, 207154, 10971, 278059, 53218, 77993, 63066, 258776,
    119149, 11882, 172432, 199547, 237785, 116585, 271291, 53800, 206108, 211372, 3678, 216365,
    55016, 199079, 111549, 155023, 111560, 55235, 13318, 77589, 214470, 97363, 107947, 112371,
    32539, 194342, 50300, 211308, 63462, 147164, 97432, 102141, 224871, 144561, 26931, 77320,
    151684, 263162, 21621, 33946, 111946, 87077, 87097, 55504, 147368, 111987, 55529, 22870,
    22888, 4634, 131776, 269072, 216312, 62001, 53705, 86010, 158003, 184563, 100859, 111501,
    97168, 53840, 86921, 35721, 54922, 4892, 188472, 138669, 55037, 37464, 48657, 151606, 214490,
    204869, 50995, 21984, 138982, 206671, 214515, 138763, 175361, 124524, 152523, 184618, 111972,
    41129, 261252, 291885, 214537, 81226, 214588, 291890, 64212, 105509, 291912, 103593, 87482,
    82048, 200011, 214672, 256691, 186232, 174962, 175945, 179358, 169716, 257821, 172691, 206211,
    208896, 225403, 214784, 64723, 109380, 105935, 204354, 164270, 109124, 291924, 84097, 5422,
    290891, 250111, 78424, 291948, 214896, 137494, 98476, 108224]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [42339, 143926, 65450, 42486, 106321, 287662, 291952, 291981, 209137, 235998, 291999, 264200,
    246581, 106420, 209244, 196582, 246626, 215004, 153084, 292004, 88197, 88208, 24185, 200860,
    130046, 276810, 252872, 226045, 143532, 133416, 43145, 56545, 205420, 213194, 120909, 287815,
    269838, 6533, 6565, 276876, 259857, 66668, 206864, 292025, 215167, 136879, 215177, 288832,
    6614, 56708, 56733, 209577, 209584, 43443, 292033, 274894, 254750, 207556, 292052, 277528,
    24419, 66869, 274955, 254840, 292064, 6850, 66958, 166367, 201283, 292083, 174333, 292107,
    250763, 292118, 220581, 292131, 140479, 292156, 292175, 220614, 136012, 226371, 292190,
    247026, 92120, 160834, 28140, 67315, 144894, 288452, 226540, 144900, 292205, 212000, 89019,
    161019, 133887, 289425, 292214, 250977, 215365, 215376, 182775, 292238, 161189, 123320,
    287908, 183867, 170864, 94986, 167036, 113923, 215427, 262436, 277000, 190905, 218077, 217389,
    292253, 226804, 197524, 292269, 135677, 7364, 215488, 44005, 76519, 292277, 205574, 114268,
    161600, 203941, 126844, 215599, 123339, 89804, 292302, 292311, 17030, 264587, 17420, 292329,
    292347, 292357, 212019, 171048, 227118, 114742, 210241, 280145, 114808, 212058, 114844,
    291240, 218151, 215765, 156022, 215782, 202191, 120146, 292381, 215802, 17762, 141103, 202231,
    270513, 127220, 210342, 292398, 215823, 84711, 202260, 58071, 235946, 267698, 292412, 215852,
    243508, 162060, 292427, 38434, 210497, 58371, 292434, 215897, 202521, 210633, 215962, 34924,
    292453, 212286, 292465, 35400, 255832, 90725, 210703, 263005, 24897, 192468, 153729, 271377,
    99586, 216070, 288588, 244708, 268112, 290274, 118010, 221379, 216121, 288136, 212288, 288928,
    292481, 107107, 127803, 216185, 127836, 292503, 288906, 156630, 104056, 253375, 247747,
    150360, 270935, 28247, 231714, 183442, 128958, 288198, 292519, 234779, 94121, 292537, 239271,
    135224, 25180, 292548, 216220, 217949]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [81876, 75783, 39160, 32242, 207114, 8163, 25330, 86, 27318, 25257, 51593, 45716, 28344, 25492,
    20246, 20407, 31692, 51774, 25536, 25787, 506, 751, 52129, 189166, 79837, 35142, 198495,
    192646, 35911, 32305, 375, 153999, 47151, 25808, 92983, 332, 181803, 121994, 163138, 32748,
    173658, 723, 85272, 82205, 59286, 230877, 48005, 150836, 213927, 217556, 59490, 59532, 184913,
    36471, 211213, 145570, 51889, 188997, 8805, 9645, 70559, 157599, 71109, 181849, 80280, 168390,
    212319, 240400, 45957, 49569, 48109, 9497, 275729, 21347, 145612, 47439, 70953, 80515, 203405,
    191004, 9903, 219285, 28449, 25662, 237447, 9518, 206342, 168278, 222673, 1282, 52712, 1527,
    52621, 22164, 91473, 241339, 36581, 131002, 277435, 158172, 214127, 49549, 52356, 26327,
    47715, 92450, 31914, 71678, 85385, 21284, 118167, 31951, 91397, 116817, 221694, 191225, 26183,
    173832, 77098, 122445, 54619, 30239, 40883, 141214, 245995, 198698, 92402, 59830, 39745,
    27560, 48050, 165494, 8990, 20977, 1477, 145451, 237031, 145500, 165798, 71729, 109558, 26442,
    205941, 237579, 151852, 138519, 199036, 179007, 100489, 81988, 40008, 138277, 222203, 146042,
    158196, 232014, 156910, 130411, 245109, 101763, 104653, 237606, 212591, 85923, 40214, 22492,
    217286, 147013, 156975, 40639, 40264, 276534, 124421, 3998, 83753, 4230, 278111, 211401,
    62626, 81134, 235583, 22806, 147288, 112557, 112627, 249857, 100406, 33290, 21117, 27679,
    70908, 198773, 141234, 151082, 218180, 60141, 826, 70502, 35280, 46243, 154842, 218730, 11651,
    52965, 179217, 53319, 208033, 223909, 54327, 53065, 27850, 191215, 208266, 175304, 40226,
    45910, 232372, 111347, 129981, 123123, 13091, 72027, 276730, 212616, 208558, 158607, 199269,
    46345, 48962, 103377, 146366, 131514, 103394, 80996, 280390, 158622, 241981, 63902, 40828,
    34333, 26902, 204917, 206653, 280433, 208220, 152391, 234994, 152414, 249792, 136844, 63905,
    111135, 83804, 147218, 105374, 152540, 259682, 292571, 103500, 249892, 249913, 76347, 91725,
    141680, 235614, 152652, 213391, 12917, 146648, 199438, 219831, 30849, 14373, 30868, 166252,
    64751, 292591, 143908, 250128, 155455, 223183, 292605, 42412, 292612, 254474, 292638, 42529,
    246551, 172753, 91893, 106380, 65718, 292640, 159908, 168547, 148390, 133086, 286153, 201016,
    236356, 203844, 140191, 246803, 43413, 215275, 192258, 254812, 194043, 201231, 288685, 292659,
    262291, 93243, 266338, 238590, 273622, 128634, 67423, 89007, 210390, 189652, 249104, 257553,
    285133, 119700, 184302, 288100, 213462, 217919, 45331, 248070, 288342, 270913, 292685, 69517,
    234743, 178692, 127952, 268733]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [35099, 3, 82189, 115800, 27264, 35163, 207898, 20464, 198014, 178932, 92786, 20302, 351, 59275,
    31892, 207704, 145147, 1705, 102641, 25556, 1412, 50912, 123107, 806, 70980, 206503, 9345,
    60765, 189882, 4809, 190569, 122476, 105209, 197622, 252571, 179432, 292694, 207866, 289226]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [40, 35157, 198454, 115792, 45689, 20644, 75823, 141194, 115790, 207898, 8285, 150915, 79312,
    8520, 222344, 616, 52019, 28552, 213547, 35507, 20310, 27375, 145147, 196915, 85218, 896,
    91148, 51818, 36382, 135853, 47409, 100441, 33613, 943, 31827, 463, 396, 151143, 39558,
    207720, 85580, 45786, 21322, 1705, 124240, 25894, 85761, 110887, 105209, 39228, 1071, 52494,
    806, 130480, 178967, 248772, 76185, 60560, 91549, 224324, 269304, 54848, 55181, 163686,
    218006, 55377, 232569, 40812, 62550, 131718, 116661, 218140, 151635, 180978, 103016, 151661,
    41536, 197622, 22115, 54206, 196456, 292716, 238068, 137974, 15785, 261422, 211690, 241566,
    210758, 248553, 192563]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [27264, 35163, 115800, 45689, 115790, 141194, 185596, 8285, 222, 8339, 207898, 59275, 102641,
    76681, 82268, 207704, 8248, 207907, 74680, 94477, 59024, 616, 178932, 26393, 145147, 26039,
    52019, 85580, 100441, 154622, 20310, 25556, 120004, 8886, 110887, 91549, 122476, 91148, 463,
    151143, 1071, 39558, 207718, 1705, 76185, 60560, 54304, 180644, 208175, 232569, 107460, 625,
    50912, 52494, 806, 70980, 31827, 20932, 189882, 4809, 190569, 275954, 3334, 116268, 288692,
    141406, 97015, 62143, 269304, 203590, 78122, 41774, 211274, 218006, 109457, 111646, 263686,
    218140, 151635, 180978, 83773, 158798, 143494, 236994, 146519, 120846, 22115, 87181, 238068,
    207866, 220174, 15066, 194782, 287764, 15717, 176916, 257234, 261422, 190873, 56862, 211690,
    241566, 45090, 292730]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [35099, 3, 40, 69883, 178932, 92786, 115792, 20224, 25507, 33613, 91173, 896, 20464, 70401,
    27375, 142677, 76007, 207720, 172141, 240203, 248772, 60560, 4809, 63360, 40812, 165550,
    151635, 180978, 105309, 197622, 102228, 139571, 292743, 98894]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [81876, 40, 27260, 39160, 25270, 32242, 198454, 35157, 25355, 50, 27318, 207114, 115790, 45716,
    45689, 168021, 20450, 91148, 59111, 141194, 185, 506, 192646, 35911, 8520, 59144, 27375, 328,
    47151, 51848, 20781, 145147, 181803, 33529, 28552, 82205, 214127, 36382, 129585, 866, 35517,
    74792, 230877, 212068, 20725, 52029, 249181, 48050, 74593, 51818, 135853, 50890, 70953,
    100441, 198748, 191004, 396, 207720, 131135, 118167, 45786, 896, 943, 136740, 92337, 100406,
    47409, 171939, 118253, 79930, 194221, 116167, 52277, 9497, 77367, 198633, 27560, 109992,
    76113, 204619, 60141, 36583, 141325, 179069, 224324, 122445, 248801, 269304, 111178, 63605,
    33290, 21347, 92536, 165494, 8998, 39558, 1182, 27707, 190620, 138519, 60845, 91270, 285284,
    26185, 179217, 118333, 77098, 110887, 104653, 87202, 191215, 197089, 131497, 13146, 32046,
    157976, 54848, 105042, 13195, 207147, 214450, 55207, 158599, 77578, 97317, 199269, 51364,
    63902, 40812, 40828, 35274, 206649, 188499, 37758, 4593, 59830, 20985, 1464, 144176, 131110,
    21326, 156454, 157695, 71263, 143110, 218746, 191171, 242014, 10879, 141269, 40008, 21770,
    146042, 52965, 205008, 22334, 237517, 91549, 91555, 110859, 23187, 29068, 71973, 29660,
    163540, 216406, 96943, 23357, 182118, 199232, 41302, 78057, 75528, 41718, 86540, 72764, 55042,
    216435, 193815, 163686, 290737, 203622, 194418, 263693, 211289, 131718, 204919, 116661,
    206590, 63453, 163971, 136834, 180978, 103016, 111135, 29923, 29947, 116702, 155375, 207206,
    95389, 41536, 13637, 199766, 224988, 216374, 64011, 3006, 4640, 146693, 164018, 139101, 64034,
    218608, 289088, 32602, 97915, 290771, 139348, 216515, 248177, 78352, 196456, 98433, 200394,
    65352, 205340, 93175, 159908, 289217, 235297, 289287, 143961, 137580, 200961, 137974, 88594,
    236356, 203844, 6640, 258126, 292752, 292782, 32650, 261422, 267743, 101873, 211690, 211701,
    99402, 290229, 241566, 267897, 292799, 289803, 120236]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [35556, 25536, 35142, 52129, 217068, 8285, 237447, 375, 59532, 168390, 189166, 25662, 723,
    51889, 141214, 70559, 95167, 52356, 95884, 85272, 145500, 52224, 8768, 91317, 217215, 1477,
    237031, 218246, 60560, 158172, 223909, 156975, 23343, 32860, 3998, 4216, 92402, 39745, 206342,
    10806, 46243, 109558, 26442, 280380, 199036, 11651, 77913, 144469, 158196, 237606, 27850,
    86355, 13091, 12027, 276730, 158244, 13840, 13866, 276534, 96637, 235002, 240951, 141694,
    144713, 63633, 12917, 289916, 268802, 132564, 56117, 6435, 191041, 292812, 194043, 238590,
    292823, 217915, 248553, 192563]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [51542, 69875, 35556, 81, 35142, 107449, 48320, 203170, 20238, 216870, 25662, 25927, 145452,
    240123, 154530, 94363, 59099, 154630, 104152, 222167, 52410, 95273, 75083, 102625, 86351,
    32860, 130963, 104593, 75069, 240203, 77422, 118989, 158172, 144469, 168165, 100526, 71944,
    31846, 217307, 229582, 13866, 292833, 79750, 289916, 216451, 218577, 233194, 191914, 267026,
    246662]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [81, 25536, 207898, 28476, 154530, 52129, 20310, 234887, 8285, 59099, 20644, 25662, 190991,
    95167, 145452, 77042, 237447, 70559, 154630, 77115, 104593, 26338, 82457, 806, 158172, 75069,
    21284, 95273, 75083, 60738, 144469, 180416, 100526, 241422, 86351, 32860, 108872, 27460,
    217552, 144400, 206342, 91317, 1548, 50912, 84864, 1477, 237031, 217573, 100313, 46243,
    218693, 203430, 54304, 171974, 91429, 168165, 71944, 111332, 86355, 217307, 13091, 130434,
    71506, 72019, 3603, 13840, 13866, 167331, 50233, 239491, 75537, 83240, 168403, 152414, 40896,
    87177, 289916, 199974, 268802, 290376, 191914, 181787, 267026, 191041, 203876, 194043, 238590,
    292851, 24857, 247877, 248553, 19859]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [51542, 69875, 35556, 81, 35142, 375, 168390, 20224, 20246, 25662, 70559, 25927, 141214, 95167,
    8768, 1192, 246220, 59099, 52356, 52410, 237031, 95273, 826, 145500, 23343, 32860, 79750,
    52377, 91317, 145543, 217215, 102625, 218246, 173725, 10806, 46243, 207183, 60560, 77913,
    158172, 144469, 156975, 111332, 13091, 276730, 158244, 13840, 197622, 289916, 233194, 292869,
    267026]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [81876, 25287, 39160, 198454, 115800, 25330, 27318, 115790, 25257, 45689, 20310, 207898, 8285,
    28844, 25536, 8248, 91148, 20644, 506, 224068, 8520, 52129, 28476, 95827, 79837, 189166,
    192646, 27371, 35517, 51848, 92983, 51889, 47151, 217068, 173658, 102375, 203226, 185, 230877,
    120004, 36414, 74680, 136646, 184913, 207962, 59286, 36471, 168390, 237447, 188997, 135853,
    214127, 145147, 8927, 231793, 616, 70559, 48050, 896, 9795, 156445, 51810, 217556, 1282,
    213547, 253254, 194221, 9903, 52277, 9497, 49549, 70282, 95167, 165494, 21284, 21412, 145629,
    287524, 100441, 191004, 241339, 21322, 95884, 52356, 92402, 1477, 60141, 806, 130480, 175236,
    189336, 108883, 198698, 198633, 102906, 47409, 92450, 50912, 192713, 237031, 36581, 20932,
    157695, 100489, 22299, 179217, 110623, 104653, 11845, 116503, 22475, 13091, 269304, 157976,
    54848, 232569, 180978, 4593, 21347, 39745, 206342, 71678, 91317, 39558, 1337, 207720, 52494,
    91473, 10806, 46243, 91397, 199036, 76185, 190569, 218746, 171967, 242014, 198963, 146042,
    223909, 146790, 110887, 120498, 29660, 246377, 23357, 11996, 131497, 32046, 40639, 192887,
    158607, 152235, 193815, 55377, 107689, 116661, 4216, 234994, 63453, 40968, 152652, 83949,
    245995, 198773, 20985, 144176, 60487, 71263, 1705, 156863, 61246, 218730, 11651, 138277,
    52965, 146081, 237517, 155199, 54304, 3334, 91549, 147501, 22340, 91555, 23165, 71506, 71521,
    11423, 53712, 12027, 72027, 172495, 173988, 182118, 189240, 93695, 117162, 107854, 131514,
    280390, 197650, 111646, 131718, 143655, 199125, 279310, 168403, 63426, 165873, 152414, 151635,
    130579, 151661, 158798, 83812, 203645, 152540, 236994, 232283, 249857, 208357, 104944, 41536,
    224988, 32574, 87181, 138877, 5121, 208668, 289902, 292892, 87413, 205120, 289088, 272432,
    231729, 200032, 139366, 94766, 290159, 218810, 64790, 280606, 132564, 292896, 143908, 292916,
    280680, 102228, 98824, 190099, 266948, 215019, 288406, 289297, 287793, 286153, 200997, 15785,
    43430, 282746, 292930, 254812, 220433, 213400, 292955, 194043, 288685, 292669, 92100, 275917,
    261422, 28163, 128621, 128634, 292975, 129656, 136989, 289658, 290071, 210390, 58304, 18233,
    211690, 211701, 221173, 31544, 241566, 45090, 162593, 210758, 253118, 288496, 275688, 19595,
    292685, 292979, 127952, 189689, 289803, 289862, 120236]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [75783, 69946, 27264, 35157, 32242, 45716, 25492, 75798, 51593, 25787, 207114, 36333, 207907,
    59241, 35911, 332, 76681, 59532, 8886, 31692, 8339, 150836, 145500, 77042, 26393, 82197,
    25812, 85272, 8805, 94477, 154622, 158172, 86, 275729, 92536, 48109, 20407, 141214, 107460,
    625, 70953, 211213, 70980, 232014, 180644, 271522, 30239, 40264, 83753, 70163, 27560, 145612,
    102604, 70908, 76109, 25695, 52712, 47439, 118167, 85580, 165798, 31951, 82993, 205989,
    219285, 39909, 205941, 205904, 237579, 179007, 4809, 81988, 54264, 40008, 158196, 206992,
    116268, 53065, 100549, 37325, 45910, 129981, 208474, 212616, 208558, 199269, 3998, 50233,
    109457, 62550, 34333, 26902, 83240, 249815, 208220, 152391, 97377, 136834, 143494, 192896,
    83878, 235614, 144713, 63633, 22115, 30868, 166252, 106140, 181199, 133086, 201016, 288663,
    235428, 254984, 238590, 149146, 267743, 249104, 285133, 288342, 82729]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [40, 27260, 25270, 45716, 32242, 35157, 59111, 25355, 36333, 154530, 51679, 20450, 328, 234887,
    20464, 20407, 35911, 36382, 74792, 52029, 31784, 181803, 249181, 26338, 47967, 74593, 396,
    20725, 92536, 171939, 79930, 100313, 224324, 141194, 59154, 59144, 50890, 75069, 118253,
    77042, 136740, 60845, 10879, 122445, 248801, 13146, 179333, 185995, 27291, 27560, 70953,
    118167, 196336, 943, 131276, 288973, 204704, 21816, 110859, 71944, 191215, 197089, 86355,
    217307, 208558, 199269, 163686, 261662, 203622, 12352, 75537, 83240, 136834, 216374, 3006,
    289918, 199974, 290771, 139348, 196456, 293006, 159908, 289217, 106503, 106534, 181787,
    143961, 265662, 293019, 238590, 292851, 279136, 267743, 196849, 292799, 279081, 19859]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [27260, 75783, 27264, 74697, 75798, 198508, 207114, 76685, 36333, 234887, 20450, 51679, 51736,
    20403, 74792, 36382, 32432, 8886, 8339, 31784, 70095, 8805, 26338, 185597, 25812, 625, 50890,
    27474, 100313, 59144, 396, 21022, 194191, 77042, 145325, 271522, 47967, 31692, 107460, 85272,
    3095, 76109, 75069, 171939, 196336, 943, 82993, 136740, 83398, 198885, 40008, 100518, 111093,
    199695, 185995, 70163, 20725, 198672, 85625, 85580, 70980, 31951, 205989, 46002, 168458,
    131276, 151158, 100549, 37325, 22565, 208474, 169593, 208558, 163686, 261662, 50233, 279469,
    75537, 26902, 83240, 249815, 163971, 211401, 235583, 143494, 61764, 72264, 152615, 12709,
    167270, 216374, 3006, 22115, 41613, 182377, 207472, 290910, 245188, 106140, 106503, 200757,
    133513, 201310, 238590, 262704, 104381, 285133, 279389, 292799, 82729]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [40, 75783, 35157, 32242, 45716, 75823, 74697, 25492, 59111, 35142, 141194, 207114, 332, 20450,
    35911, 20407, 59532, 31692, 222344, 74792, 82205, 181803, 150915, 145500, 36382, 20725, 8805,
    85272, 28552, 31951, 224324, 74593, 141214, 59144, 396, 50890, 92536, 8998, 27707, 70953,
    45786, 9423, 136740, 248772, 158172, 118333, 77098, 245109, 122445, 271522, 53065, 124421,
    179333, 26327, 27560, 52712, 1182, 1464, 204619, 59636, 8975, 211213, 118253, 118167, 85580,
    943, 178967, 151852, 179007, 60560, 81988, 10879, 40008, 54327, 71942, 191215, 13146, 86540,
    276534, 208558, 77578, 199269, 3998, 163686, 62550, 34333, 26902, 136834, 241277, 144713,
    63633, 216374, 4640, 54206, 185994, 139348, 196456, 159908, 133086, 65938, 216589, 276274,
    106534, 143961, 137974, 88594, 201016, 238590, 7089, 56862, 189652, 285133, 213462, 292799,
    82729]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [81876, 69875, 40, 75783, 39160, 35157, 32242, 35556, 8163, 45716, 25536, 20224, 115790, 75823,
    168021, 27318, 20246, 207114, 45689, 35142, 141194, 79837, 31762, 332, 28344, 27375, 375, 723,
    25507, 222344, 51792, 189805, 163138, 20464, 20407, 181803, 85272, 35911, 135853, 59532,
    213927, 217068, 230877, 82205, 237447, 168390, 70559, 36182, 25662, 51889, 207984, 191004,
    943, 51818, 189166, 95120, 36382, 95167, 60126, 70953, 76867, 203405, 896, 214127, 141214,
    49549, 92337, 396, 47409, 151143, 207720, 211213, 118167, 826, 145500, 9423, 76113, 204619,
    60141, 130480, 9497, 245109, 206653, 74593, 100406, 33290, 206342, 9246, 1527, 217215, 1192,
    145451, 45957, 237031, 151082, 33613, 218246, 138519, 77913, 138277, 116817, 26185, 158172,
    144469, 122445, 104653, 54561, 217286, 156975, 13091, 13146, 276730, 40812, 40297, 4216,
    180978, 40896, 105309, 111170, 141680, 52356, 59830, 39745, 26327, 27560, 31914, 145543,
    192712, 8998, 27707, 144176, 85385, 131110, 8975, 156450, 109558, 26442, 191171, 141269,
    154089, 40008, 146042, 158196, 85761, 208033, 77098, 237517, 54329, 71942, 22460, 237606,
    212591, 85923, 91292, 22492, 197089, 147013, 112100, 123123, 32860, 173988, 182118, 199232,
    41302, 13840, 75526, 41718, 55042, 257745, 40828, 34333, 204917, 116661, 213702, 4230, 96637,
    22005, 165550, 218140, 235002, 165873, 152414, 151635, 249792, 136844, 2860, 103016, 199341,
    81134, 188499, 155375, 4486, 13637, 292833, 152638, 224988, 197622, 49126, 4640, 54206,
    199438, 164018, 193892, 168547, 139702, 292869, 56117, 218329, 56349, 258126, 191041, 292812,
    218336, 179685, 166327, 254812, 257234, 218364, 201231, 292782, 261422, 189652, 211690,
    213462, 217919, 192563]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [35099, 3, 86, 91173, 25257, 52129, 33304, 275729, 59286, 173658, 9518, 47715, 154842, 81988,
    11651, 63360, 62626, 5710, 139571, 148390, 98894]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [204292, 198454, 47097, 25355, 25270, 20781, 91148, 25786, 50, 74792, 212068, 79930, 63605,
    59024, 198495, 171939, 85440, 95273, 206590, 79750, 59144, 52377, 52860, 27570, 102625, 92750,
    145990, 285284, 21770, 204660, 110887, 216406, 13195, 181016, 239491, 131718, 249820, 50273,
    151661, 207206, 72325, 179208, 146693, 98433, 200394, 233554, 192258]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [25257, 52129, 8285, 198454, 25270, 91148, 25787, 463, 145147, 212068, 79930, 31827, 8415,
    59144, 51848, 74792, 85440, 62626, 59286, 173658, 275729, 9518, 48050, 241339, 11651, 21770,
    277435, 118333, 204660, 110887, 131718, 158659, 151661, 146693, 223945, 200394, 192258,
    194043, 238590, 128634]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [35099, 25270, 20781, 47097, 204292, 25257, 59024, 74792, 59490, 79930, 70326, 9518, 52377,
    155084, 47715, 39899, 52860, 102625, 131718, 249820, 151661, 72325, 179208, 79750, 218586,
    223945, 98894, 262791]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,7,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,5,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,7,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,5,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,3,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,3,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,1,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,3,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,1,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,1,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,7,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,5,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,7,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,5,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,3,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,3,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,1,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,3,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,1,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,1,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (1,0,3) (-2,1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-1,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-3,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-1,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-3,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,-1,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-5,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-7,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-5,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-7,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,-3,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-1,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-3,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-1,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-3,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,-1,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-5,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-7,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-5,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-7,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,-3,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (1,0,3) (-2,-1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,7,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,5,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,7,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,5,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,3,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,3,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,1,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,3,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,1,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,1,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,7,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,5,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,7,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,5,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,3,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,3,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,1,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,3,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,1,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,1,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (1,0,3) (-2,1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-1,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-3,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-1,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-3,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,-1,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-5,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-7,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-5,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-7,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,-3,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-1,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-3,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-1,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-3,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,-1,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-5,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-7,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-5,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (1,0,3) (-8,-7,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (1,0,3) (-4,-3,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (1,0,3) (-2,-1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,0,0) (0,1,1) R02.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,0,0) (0,1,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo3.R02.NegX
