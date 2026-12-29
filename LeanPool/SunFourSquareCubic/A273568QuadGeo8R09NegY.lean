/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R09Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R09.NegY
/-- Packed bitset 0 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask0 : Nat := sunMask% [
  "fa0fccfedd98ff8d23fe231ffb3d22fa2fa8fa8922faa7d9fb9902fe414efff5a8fabd00fa83ffffff15fb",
  "1105faf1g12/02fa2f5ffb11dfff55fffffff8fa99g12/99fb993f373715171111173f3f333bg12/555755",
  "3f9f511313f3f11391111393115711f11311111b35ff7777ffffff11133ff1f311ffffff33b33ff51311ff",
  "ffff13131f99fbb911171d555f5f1113f1777f7fffffff13d3f5ff131f139751f353f131131551139111d7",
  "15333373111f111f1311g12/55f311df5755f7f777f53311fffffffd5f5ffffffffc4645fe7667ffffffff",
  "66fffeeeeffec645fdd755fec665fe46f5fc4655fc46d5fffffffd57f5ffffffff5755fffffffe667ffcf6",
  "f5ffc645fee677fccefdfffffff04a0ffcfecff05e1ff45e4ff05a2ff26a2ffc4a0ff15bfff15b1ff8ceef",
  "f64ffff0fb1ff84a8ff34efffffffff04e0fffdb9fffffffff6a2ff0fe0fff4f4ff6ee7ff9eaffffffff46",
  "56ffceffcf5f464f46464f57577fffffff664f6f46464f57575f57d75f4646ff66465fffffff47f64f5757",
  "5f474e4f5f575fffffff4f476fffffffef6e6f6fef7ff6f65fffffff00864fbbffbbffffff20a601003621",
  "ffffff22272300461511171f888ecf0206f1200f1111179999df99311ff3100ef11f5711ffffff4446ffcc",
  "ffcdffc64522ae33f08611ffffff0002ff8cfe893f0605ffffff22323bf2222b20f3f100c205f113f10f86",
  "4502c2f1f00211000281a3f6231f1311082a411f5f11ffffffc4466fc0f203cf46473fb3b3f02211ffffff",
  "31f31f9bff99ff171511171f33333333333b31131f115397ffffff119f519313f1bf1311111b913f571ff5",
  "5755555ff51f131fffffff191b3f55f75dff577533b333f11311fffffff2666ffafeabfaeeaff66623f377",
  "33f6666ff6ef23ffe627fb773bf2f663f366fff27633faefabf36e23f37733f36e23ff7733fffffff6766f",
  "f2f623fffffff6e673f26f73g150/aa8a8faafa8ff2161d22f709fa12292322af3a0249bbdbbd335319229",
  "649ffffff6202392302f9a3464b3353192a4a093f1319ffffff23022f63f209ef664d76e67ff60219fffff",
  "f4446ffccfeff755ef7f446f74456f76666ffecceff444eff7777f7ffffff4f46ff64f7f744c6ffffffff5",
  "d57f744cef75f5ff7ffffff4446fffff6ffdff7f7e6f6f7ff46f7ffffff000b0f88fa89101e05ffffff00f",
  "f2f222a6f200a81226a27155b11c88ec9ffffff600b11000f8f8f4e41131b11800a819f5b11ffffff223af",
  "f4ffba1ef6e6766ee7ff00f11ffffff40020ffcfe8f51171544ff0144122162322b62a22b45464f53131f4",
  "08641f60ff1644e5550828151573f555755400a015f1311ffffffe2266f40f231cf466573a23bf00293fff",
  "ffff9fa8f89fe895746f501468167766f33737b2162012142055d575511d7711362f1214a1111539501464",
  "111fb110f4f091f5311ffffff23622f41f201ffffff23e233g12/02220f88fa8f98ae8f00f60f003a2f222",
  "22fa8af8f00620f11331f40ef4f1262ff20a21f0f23ff41661f113b1f042b0f1ff3ffffffff2222ff5ff21",
  "fcfe66fa2a23ff2f25ffffffff192af98fafbf016271016f1021a2133337b22322395d335bfbbbb00966f4",
  "2f2f1ffffff0013f189dfa9151335001f213f1f3fffffff0112ff40f265cf5665abbabbf01f31ffffff816",
  "21fffffff11f61521260f89faa923222ba9fa8901620511339311ff510322f1212211052a8101660111331",
  "1032a033f3b33fffffff5222f67f6e7df775727a2f3f56e55ffffff722a2ffafacb1086070406031113332",
  "2266bff0303006227911713119753f202f3200f1310128f8f460f9d9b9b004e43ff1313ffffff22262ff2f",
  "223df5757eefffff0021ffffffff1221ff8fa8df02e0df02e0ff4766df62a2bf223aff0620df13719f0a67",
  "9fafaf9f8aed9f02289f3f609f93319ffffffff3f19fffffff2262ff2f2fbffffffffa2fbf12219ffffff0",
  "f022f8afaaf33262701f62311f33322a26b2a422f04422711373320fe634223f3ffffff8c8aab01f663555",
  "777444e671f3333ffffff2102af44f223df577732a2f3f88ebbg150/9d9f9fdfffdf9d9fff9d9f9f9d9bbf",
  "bfbbffbfbbbfffffff9f9b9f9dffdfdfdfffbd9b9f9d9bffdddf9fffffff9d9bbfbfbbbfffffff9d9bbfdd",
  "fbbfdfdfdffffffffd9b9g151/00420fa8faa9100605004607001f3162222b201f09004a05113311008641",
  "f646fdffffff222fa301cf01d75755222a2bbf333fffffff044aff40f201cf464522b233f04211ffffff1f",
  "0e4f9bfbf91f5e45100e41101a6132aa6b300a41baebef191b51108e45ffffff320a5110fad3114e4195fb",
  "51304f6f1f1bd1ffffff700eff50fa41dfff4533bb73g12/cccedfcefedffccedfccceddcfdefdeeeeffec",
  "effdeccedfdddfddccfeddcfcefdeceedfcdceddcdcedddfffddfcceddffdfddffffffcceeffcdfedddffe",
  "ddfeeefffcceddfffffff5575fffffddf557d7f55f55ffffffff7ffff55755ff5755f55755f5d755f757f7",
  "f55755fd57d5f55755f55755f55f55g13/5577ffff775ff775df7f77ff57755ffffff00231f88ffc930270",
  "500278100f321ffffff22232304630f113311f8afe94667fdfc6755f02781036701f33333ffffff3f3373f",
  "fffff00232f40f305cf676532a3f3f0f311ffffff"]

/-- Packed bitset 1 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask1 : Nat := sunMask% [
  "fa0fccfecd98fe8d22fe231ffb3122fa2ba8fa8922fa2799fb9900fe4146fef5a8fa9900fa81ffffff11fb",
  "1100faf1g12/00fa2f5ffb11dfff55fffffff8fa99g12/99fb9933373711171111133f33333bg12/555755",
  "1f97511313f1311311111391115711f11311111b117f7777ffffff11133f51f311ffffff33b33ff11311ff",
  "ffff11131f99fb9911171555575f1113f177777fffffff1153f5ff131f119751f313f13113111113911157",
  "11333333111b111f1311g12/51f311df575577f777f11311fffffffd575ffffffffc4645fe6667fffffffe",
  "66fffeeeeffc4645fd5755fcc645fe46f5fc4655fc46c5fffffffd57f5ffffffff5755fffffffc466ffcf6",
  "f5ff4645fee677fcceddfffffff04a0ffcfecff04e0ff44e4ff05a2ff26a2ff04a0ff15bfff15b1ff8cecf",
  "f64efff0fa1ff04a8ff14efffffffff04a0fff5b1fffffffff4a2ff0fa0fff4e4ff6ee7ff8caffffffff46",
  "46ffcefecf56464f46464f57577fffffff664f4f46464f57575f57d75f4646ff66465fffffff47f64f5757",
  "5f464e4f5f575fffffff46466fffffffef666f66ef7ff6f65fffffff00060fbbffbbffffff000601001621",
  "ffffff22262300460511171f888ecf0206f1200f1111179199df991117f1000ef11f1711ffffff4446ffcc",
  "fecdcf464522a633f00611ffffff0002ff88fa891f0605ffffff223223f2222b20f2f1004205f113f10f86",
  "410202f1f002110002812366231f1311000a011f1f11ffffff44466f40f201cf464533b333f00211ffffff",
  "11f31f99fb99ff171511171f33333333333b31131f115315ffffff1197511313f13f13111113911f571f55",
  "5755555ff51f131fffffff11133f55f755df575533b333f11311fffffff2662ffafeabfaeeaff26623f377",
  "33f6666ff26f23ff6627f37733f2e663f266fff26633faeeabf36623f37733f26e23ff7733fffffff6666f",
  "f2f623fffffff2e633f26f33g150/aa8a8faafa8f32060d22f609f2122922222b220209bbdb9d331319228",
  "649ffffff2202192202f9234609331319220a093f1319ffffff22022f62f209ef464d66e67ff20219fffff",
  "f4446ffccfeff5446f7f446f74456f76666ffecceff4446f77777f7ffffff4646f764f6f74446f7ffffff5",
  "557f7444ef75f57f7ffffff4446fffff6f7df57f766e6f7ff46f7ffffff000a0f88fa89100e05ffffff00f",
  "f2f222a2b200a01226a27111b11888ec9ffffff200a11000f8f0f4e01111b11000a011f1b11ffffff222af",
  "f4ffa01ef6e6766ee77f00f11ffffff40020fc8fa8f51171540ff0140122162222b62222344464f51131f4",
  "08641f20ff164465540028151571f555755400a015f1311ffffff62222f40f201cf464562a233f00211fff",
  "ffff9ca8f89fa895546f501460167766733733b21420101420555575511d7510342f121421111539101460",
  "11153110f4f011f5311ffffff23622f41f201ffffff23e233g12/00220f88fa8f98ae8f00f60f00322f222",
  "22fa8af8f00620f11331f00af4f0222ff20221f0f22ff01660f11331f002a0f1f33ffffffff2222ff4ff20",
  "fcf664f22a23ff0f21ffffffff0122f88faf9f016250016f100122133333b223223115335bbbbbb00966f0",
  "2f2f1ffffff0012a189dea9111331001f211f1f3fffffff0012ff40f221cf5665aababbf01f31ffffff012",
  "20fffffff11f60501260f89baa923222ba9aa8901620511331111b7510322f121221101228101660111331",
  "1012a013f3333fffffff1222f67f667df775523a2f3f56655ffffff22222ff8fa8b1006070006031113332",
  "2222bff0203004207111313119753f202f3200f1300028f0f460f999b9b000a03ff1313ffffff22222f62f",
  "223df5757eeeefff0021ffffffff0220ff8fa89f0260df0260ff4766df2222bf2222bf0620df13319f0a64",
  "9faaaf9f8aa99f02289f16609f13319ffffffff3f19fffffff0222ff2f2fbffffffffa2fbf02219ffffff0",
  "f022f88faab32262700f62311f33322222b20022f00422711133300f6630202f3ffffff888aab01f623555",
  "777444e671f1333ffffff00022f40f223df577722a2f3f88abbg150/9d9b9fddffdf9d9fff9d9f9f9d9bbf",
  "bfbbbfbfbbbfffffff9d9b9f9d9fdfdfdfffbd9b9f9d9bff9ddf9fffffff9d9b9fbfbbbfffffff9d9bbfdd",
  "fb9fdfdfdffffffffd9b9g151/00020f88fa89100605000601001f2122222b200f01004205111311008641",
  "f646f5ffffff222fa3014601555755222a233f333fffffff0002ff40f201cf464522a233f00211ffffff1f",
  "0a4f99fbd91f0e45100e41101a61322a6b300a41baeaef111b51108e41ffffff300a5110fac1114e4111fb",
  "51100f4f1f1b51ffffff100aff50fa41dffe4533bb73g12/cccedfccfedddcceddccceddccdefdeeeeffec",
  "ceddcccedddddfddccceddcecefdecceddccceddcdcedddddfddcccedddfdfddffffffccceffccfeddcffe",
  "ddeeeefffcceddfffffff5575ffdffddf55755f55755fffffff7777ff55755f55755f55755f5d755f757f5",
  "f55755f557d5f55755f55755f55f55g13/5577ff5f755ff5755f7f777f55755ffffff00230f88fb8910270",
  "5002701003321ffffff22232300630f113311f8afc94667f5646755f02381016701333333ffffff3f3333f",
  "fffff00232f40f301cf674522a3f3f0f311ffffff"]

/-- Packed bitset 2 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask2 : Nat := sunMask% [
  "fa0fccfedd98ff8d23fe231ffb3d22fa2fa8fa8922faa7d9fb9902fe4146fff5a8fabd00fa83ffffff15fb",
  "1105faf1g12/02fa2f5ffb11dfff55fffffff8fa99g12/99fb993f373715171111173f3f333bg12/555755",
  "3f97511313f3f11391111393115711f11311111b35ff7777ffffff11133ff1f311ffffff33b33ff51311ff",
  "ffff13131f99fbb911171d55575f1113f1777f7fffffff1353f5ff131f139751f353f13113155113911157",
  "15333373111f111f1311g12/55f311df5755f7f777f53311fffffffd5f5ffffffffc4645fe7667ffffffff",
  "66fffeeeeffe4645fd5755fec665fe46f5fc4655fc46d5fffffffd57f5ffffffff5755fffffffe667ffcf6",
  "f5ff4645fee677fccefdfffffff04a0ffcfecff05e1ff45e4ff05a2ff26a2ff44a0ff15bfff15b1ff8ceef",
  "f64ffff0fb1ff04a8ff34efffffffff04e0fff5b9fffffffff6a2ff0fe0fff4f4ff6ee7ff9eaffffffff46",
  "56ffceffcf5f464f46464f57577fffffff664f6f46464f57575f57d75f4646ff66465fffffff47f64f5757",
  "5f474e4f5f575fffffff4f476fffffffef6e6f6fef7ff6f65fffffff00064fbbffbbffffff202601003621",
  "ffffff22272300461511171f888ecf0206f1200f1111179999df993117f3100ef11f5711ffffff4446ffcc",
  "ffcdff464522ae33f00611ffffff0002ff8cfe893f0605ffffff22323bf2222b20f3f1004205f113f10f86",
  "450242f1f0021100028123f6231f1311002a411f5f11ffffff44466f40f203cf46473fb3b3f02211ffffff",
  "31f31f9bff99ff171511171f33333333333b31131f115397ffffff119f511313f13f13111113913f571ff5",
  "5755555ff51f131fffffff111b3f55f75dff577533b333f11311fffffff2666ffafeabfaeeaff66623f377",
  "33f6666ff66f23ff6627f3773bf2f663f366fff27633faefabf36623f37733f36e23ff7733fffffff6766f",
  "f2f623fffffff6e673f26f73g150/aa8a8faafa8f72161d22f709f212292322af320249bbdbbd335319229",
  "649ffffff6202392302f923464b335319224a093f1319ffffff23022f63f209ef664d76e67ff60219fffff",
  "f4446ffccfeff7556f7f446f74456f76666ffecceff4446ff7777f7ffffff4f46ff64f7f74446ffffffff5",
  "557f7444ef75f5ff7ffffff4446fffff6ffdff7f766f6f7ff46f7ffffff000b0f88fa89101e05ffffff00f",
  "f2f222a6f200a81226a27155b11c88ec9ffffff600b11000f8f0f4e41131b11000a811f5b11ffffff223af",
  "f4ffba1ef6e6766ee7ff00f11ffffff40020ffcfe8f51171544ff0144122162322b62222b45464f53131f4",
  "08641f60ff164465550028151573f555755400a015f1311ffffff62266f40f231cf466573a23bf00293fff",
  "ffff9fa8f89fe895746f501468167766f33737b21620121420555575511d7711362f121421111539501464",
  "111fb110f4f091f5311ffffff23622f41f201ffffff23e233g12/02220f88fa8f98ae8f00f60f00322f222",
  "22fa8af8f00620f11331f40ef4f1262ff20221f0f23ff41661f113b1f042b0f1f73ffffffff2222ff5ff21",
  "fcf666f22a23ff2f25ffffffff112af98fafbf016271016f102122133337b223223155335bfbbbb00966f4",
  "2f2f1ffffff0013f189dfa9151335001f213f1f3fffffff0112ff40f265cf5665abbabbf01f31ffffff016",
  "21fffffff11f61521260f89faa923222ba9fa8901620511339311f7510322f121221105228101660111331",
  "1032a033f3b33fffffff5222f67f6e7df775727a2f3f56e55ffffff72222ffafacb1006070406031113332",
  "2266bff0303006227111713119753f202f3200f1310128f0f460f9d9b9b004e43ff1313ffffff22262ff2f",
  "223df5757eefffff0021ffffffff1221ff8fa8df0260df0260ff4766df6222bf223aff0620df13719f0a67",
  "9fafaf9f8aed9f02289f3f609f13319ffffffff3f19fffffff2262ff2f2fbffffffffa2fbf12219ffffff0",
  "f022f8afaaf33262701f62311f33322226b22422f04422711373320f6634223f3ffffff8c8aab01f663555",
  "777444e671f3333ffffff2102af44f223df577732a2f3f88ebbg150/9d9f9fdfffdf9d9fff9d9f9f9d9bbf",
  "bfbbffbfbbbfffffff9f9b9f9dffdfdfdfffbd9b9f9d9bffdddf9fffffff9d9bbfbfbbbfffffff9d9bbfdd",
  "fbbfdfdfdffffffffd9b9g151/00420fa8faa9100605004607001f3162222b201f09004205113311008641",
  "f646fdffffff222fa3014701575755222a2b3f333fffffff044aff40f201cf464522b233f04211ffffff1f",
  "0e4f9bfbf91f5e45100e41101a61322a6b300a41baebef111b51108e45ffffff320a5110fad3114e4115fb",
  "51304f6f1f1bd1ffffff700eff50fa41dfff4533bb73g12/cccedfcefedffccedfccceddcfdefdeeeeffec",
  "effdeccedfdddfddccfeddcfcefdeceedfcdceddcdcedddfffddfcceddffdfddffffffcceeffcdfedddffe",
  "ddfeeefffcceddfffffff5575fffffddf557d7f55755ffffffff77fff55755ff5755f55755f5d755f757f7",
  "f55755f557d5f55755f55755f55f55g13/5577ffff775ff775df7f77ff57755ffffff00231f88ffc930270",
  "500278100f321ffffff22232304630f113311f8afe94667fdf46755f02781036701f33333ffffff3f3373f",
  "fffff00232f40f305cf676532a3f3f0f311ffffff"]

/-- Packed bitset 3 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask3 : Nat := sunMask% [
  "fffedg11/ddg15/efffffeddg11/dffffdg10/afdfffeg19/dg15/affffff7bffffdg10/bf9g150/bff7g1",
  "4/dg10/9g12/dg26/bffdffffdg17/bg23/dfff7fdfff7fffff7fdg10/5g11/cg21/eeeg15/ef6ffffefff",
  "fefdffff6g24/dg10/7g10/eg23/ee0g11/5g34/bbfffffeg10/b1g21/ceag23/efffffffffee7fffeafff",
  "fffffef76g11/65fff5fffff777fffffffffefffffff5fffffffffdfdfefeeg17/6ffffffffefcfcg13/ef",
  "ffefffffffefeeffefff7ffff6ffffffffefe6cg21/766dffffffffef6f9fff3fdfffffcf8fffcfaeffff5",
  "f1bdff7fdg12/9f9ff9dfd79fffffffcffeg11/7ddffeeffffa6fbg296/eeg11/efffffffbfffffbffefff",
  "ffeg20/bffeefffffefbffefffffeffbffffffffeefbfffffbfffffffffeg16/eg159/afbfeg21/3b2bfff",
  "7afffffffbfffbfbffbffffbf7bffffffef673fef67ffaffffbffffffafebabfff37bffffffbff3ffffff7",
  "bffffffffe77fffe7g28/5fffef77ffef77ffffdfffcg17/cfffffeff7ffcff7g14/cfdfffdfdfffffffff",
  "dg11/dff7fffff7ffff57g152/ef665g10/77fffffffcffaafef76ffffefefffffcfdffbbfefff6bffafff",
  "ef4e7dffefffdf5fffffffffefeeefdff75dffffffeff7fffffff9ff56fdfff77fff1g21/dffffddf7ff9g",
  "14/efcdefff0ddffffddfff7bffffffff7f19ffffffeffffbffffffcfeg15/efffafffff0g29/5g11/dg16",
  "/7ffffffdfffff7g11/5g10/77g10/7g12/dffff7g11/7g11/7ffffff7ffff7g11/eg11/efffffffdcf5ef",
  "dff7ffffffeg20/cg11/df5fffefdfffffffffcfdffdg12/efffffeffffdcf5fffeffeffff5fffffffffbf",
  "7f3fffffffdfff7fbf3fffcfffbfaf6abffffeffafff3ffffbbfffff7g31/efeaffbfff3g13/eg13/eg17/",
  "6e6fffffffdff75ffffffbffffffbf26ffffdf7fbfff3f9fffbfffffffffabffbf6ffbffffff9f57ffffff",
  "ffbffefbff93g12/bfffffffdf5fdfffffffff12g11/eg13/dfffffffffefffffag25/bfffffffffef9fff",
  "efffffff9g35/bg17/bg296/bf9fffffffdfffff9fffffdfdffffffbg14/bffbff9g13/dbdfdfdfffdfdff",
  "fffffffdf9bbfbfbbbfffffffbfffbfffffffdfdfdfffffffff9bg152/ef6e6g10/6edff5fffffdf7dff66",
  "efffdffdefff6dfffffdg18/ef6fffffefffffffffeffeeg19/efff7g15/5ffdffffffffafcg11/4fff1ff",
  "9ffffffffbfffffef6fffffeffffffdffff6fffffffffdf59g26/bfdg23/ddg18/efeedg11/dfffdffdg14",
  "/efffffffffdffffdcfffffcfeeffefefdfcfcffdffcffdffffffffdedfffdfffffffffcfffffeg14/eg34",
  "/5g25/ddg10/dfffffffff5fddff5ffdff7g11/dfddg23/dff7g14/dg22/5dfffffd9ffff9g12/8fff0fdf",
  "fffdffffffdfffffffffddffffffaffff9g12/bfff7bffffffbfffffffff0fdffffdg18/"]

/-- Packed bitset 4 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask4 : Nat := sunMask% [
  "fffedg11/ddg15/afffffeddg11/dffff5g10/afdfffeg19/dg15/affffff7bffffdg10/bf9g150/bff7g1",
  "4/dg10/9g12/dg23/bffbffdffffdg17/bg23/dfff7fdfff7fffff7fdg10/5g11/cg21/eeeg15/ef6ffffe",
  "ffffefdffff6g24/dg10/7g10/eg23/6e0g11/5g34/bbfffffeg10/b1g21/ceag23/6fffffffffee7fffea",
  "ffffffffef76g11/65fff5fffff777fffffffffefffffff5fffffffffdfdfefeeg17/6ffffffffefcfcg13",
  "/efffefffffffefeeffefff7ffff6ffffffffefe64g21/766dffffffffef6f9fff3fdfffff8f8fffcfaeff",
  "ff5f1bdff7fdg12/9f9ff99fd71fffffffcff6g11/7ddffeeffffa6fbg296/eeg11/efffffffbfffffbffe",
  "fffffeg20/bffeefffffefbffefffffeffbffffffffeefbfffffbfffffffffeg16/eg159/afbfeg21/332b",
  "bff7afffffffbfffbfbffbffffbf7bffffffef673fef67ffaffffbffffffafebabffb37bffffffbff3ffff",
  "ff7bffffffffe77fff67g28/5fffef77ffef77ffffdfffcg17/cfffffeff7ffcff7g14/cfdfffdfdffffff",
  "fffdff7ffffffffdff7fffff7ffff57g152/ef665g10/77fffffffcffaafef76ffffefefffffcfdffbbfef",
  "ff6bffafffef4e7dffefffdf5fffffffffefeeefdff75dffffffeff7fffffff9ff56fdfff77fff1g21/dff",
  "ffddf7ff9ff7g11/efcdefff0ddffffddfff7bffffffff7f19ffffffeffffbffffffcfeg15/efffafffff0",
  "g28/75g11/dg11/7ffff7ffffffdfffff7g11/5g10/77g10/7g12/dffff7g11/7g11/7fffff77ffff7g11/",
  "eg11/efffffffdcf5efdff7ffffffeg20/cg11/df5fffefdfffffffffcfdffdg12/efffffeffffdcf5fffe",
  "ffeffff5fffffffffbf7f3fffffffdfff7fbf3fff8fffbfaf2abffffeffafff3ffffbbfbfff7g31/afaaff",
  "bfbf3g13/efffffff7fffffeg17/6e6fffffffdff75ffffffbffffffbf26ffffdf7fbfff3f9fffbfffffff",
  "ffabffbf6ffbffffff9f57ffffffffbffefbff93ffffffffbfffbfffffffdf5fdfffffffff12g11/eg13/d",
  "fffffffffefffffag25/bfffffffffef9fffefffffff9g35/bg17/bg296/bf9fffffffdfffff9fffffdfdf",
  "ffbfbbg14/bffbff9g13/dbdfdfdfffdfdfffffffff9f9bbfbfbbbfffffffbfffbfffffffdfdfdffffffff",
  "f9bg152/ef666g10/66dff5fffff5f7dff66efffdffdefff6dfffffdg18/ef6fffffefffffffffeffeeg19",
  "/efff7g15/5ffdffffffffafcg11/4fff1ff9ffffffffbfffffef6fffffeffffffdffbf6fffffffff5f59g",
  "26/bfdg23/ddg18/efeedg11/dfffdffdg14/efffffffffdffffdcfffffcfeeffefefdfcfcffdffcffdfff",
  "fffffdedfffdfffffffffcfffffeg14/eg34/5g11/7g13/ddg10/dfffffffff5fddff5ffdff7g11/dfddg2",
  "3/dff7g14/dg22/5dfffffd9ffff9g12/8fff0fdffffdffffffdfffffffff5dffffffaffff9g12/bfff7bf",
  "fffffbfffffffff0fdffffdg18/"]

/-- Packed bitset 5 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask5 : Nat := sunMask% [
  "g53/dffffdg12/dg23/dg22/7bffffdg12/9g179/bg12/dg34/dg17/bg29/dfff7fffff7fdg10/dg11/eg3",
  "9/effffffeg11/6g24/dg46/e0g46/bbfffffeg11/5g21/deg24/eg10/eg14/eff7g11/7g30/5fffffffff",
  "dfffeg29/eg21/efffffffefefffefff7ffff7ffffffffeffeeg37/9fff3fdfffffcf9fffefbeffffff7g1",
  "9/bfbfffdfffdfffffffdg15/dfffeefffffeg325/bg53/bg17/bg190/eg28/7g24/7g15/67g23/77g17/7",
  "fffffffffe7g46/77ffffdg36/7g16/dg30/7fffff7ffff57g152/eg14/77fffffffcffbffff76g12/dfdf",
  "ffbg16/efdffefffdf5fffffffffeffeffdff75dg17/9ff57fdfff77g59/0dffffffdfff7g11/5dffffffe",
  "g11/cg27/0g29/5g41/7g11/5g40/7g23/7ffffff7ffff7g32/dfdfffff7g41/7fffffdfffffffffdg29/d",
  "f5g11/5fffffffffbfff3g27/6fbfffffffbfff3fffffbfffff7g37/bfff7g46/e7g10/77g21/dfffbfff7",
  "fbg29/df5fffffffffbffefbfff3g20/df5fdg10/2g41/ag25/bg11/dfffefffffff9g35/bg17/bg298/9g",
  "28/bg14/bffbffbg19/dfffdfdfffffffffdf9bffbffbffffffffbfffbfffffffdfdfdfffffffff9bg155/",
  "e7g10/6g16/76ffffffffefff7g43/effeg20/eg173/effedg49/cg11/efffdfffcfffffcffdffffffffde",
  "g35/eg60/ddg10/dg11/ddff5ffdff7g38/dff7g14/dg22/7fffffffdffffbg12/8fff0fdffffdg16/ddff",
  "ffffag17/bfff7bffffffbfffffffff0fdffffdg18/"]

/-- Packed bitset 6 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask6 : Nat := sunMask% [
  "g33/eg19/dg15/efdfffeg215/7g38/dg76/dfff7fdfffffffff7fdg22/eg39/effffffeg11/eg24/dg21/",
  "eg24/e3g46/bbfffffeg11/5g47/eg15/eaffffffffef76g11/67g29/5fffffffffdfdfeffeg17/6g38/ef",
  "feffeffffffff6g10/eeeg23/eg17/bg15/beffff5f5g54/dffefffffeeg299/eg11/eg47/eg224/efffeg",
  "23/effff7g24/7fffffffef67ffff67g23/77g17/7fffffffffeg39/efffffff77ffffdfffeg17/efffffe",
  "ffffffff7g58/57g152/efeg12/77fffffffcffbafff76g14/dffbbg15/6efdffefffff7g15/dff75dg17/",
  "dff56fdffffffff3g55/0fffffffdfff7fffffffff7f5fffffffeg39/0g29/7g53/5g22/7g17/7g23/7g11",
  "/7g34/dfffff7g87/df5g11/5g11/7f3g19/cfffbfbf7fbfffffffbfff7fffffbfffff7g41/7g13/eg31/6",
  "e6g10/77g13/bf26ffffdfffbfff3f9fffbfffffffffabg17/7g17/3g20/df5g12/2g41/ag37/dg364/bg2",
  "8/bg14/bffbffdg13/dg27/bffbg20/dfdg11/9bg154/6e7g10/6g16/66g40/7fffffeg33/eg19/7g11/eg",
  "29/bg111/efeeg44/dffffdcg11/efefdfffefffffeg33/eg75/ddg10/dfffffffff5fddffffffff7g38/d",
  "g17/dg30/9g17/8fff0fdffffdg16/ddffffffeg17/bfff7g17/0fdffffdg18/"]

/-- Packed bitset 7 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask7 : Nat := sunMask% [
  "fffeg29/efffffffdg11/dg15/efdg63/bfdg153/7g14/dg10/dg12/dg76/dfffffdfffffffff7fdg22/eg",
  "39/effffffeffffefdffffeg24/dg45/eeag46/bffffffeg11/dg21/eeag33/eeg16/77g11/77fff7fffff",
  "77g18/5fffffffffdfdfefeg27/efeg27/efefffeffffffff7g10/eeeg22/efdg12/9fffbfdfffffcf8fff",
  "ffbeffffdg21/9fbffdg29/dffeeffffeeg299/eg11/eg47/efffffeg23/eg198/eg21/7ffffff7g32/ef6",
  "77ffff7g14/efefeffff77g17/7fffffffffefffffe7g28/5fffff7fffefffffffdfffcg17/efffffeff7f",
  "ffff7g14/cfffffdfdg21/dg13/57g154/eg21/cffafffffeg14/dg17/efcefdffeg21/dfffddg17/dffde",
  "fdffffffffbg21/dffffdg28/0dffffffdfff7g11/7g19/dg27/0g172/eg11/eg10/7effff7g41/7g47/7f",
  "fffffeffff7fffffffffbfff3g13/bfffffdfffffbffabfffffffbfff3ffffbffffff7g34/bffbg49/6e6f",
  "ffffffdff77g13/bf36ffffdfffbfff7f9g41/bffeffff93g20/df5g11/12g11/eg23/efffffag37/dfffe",
  "g358/bfbg13/9g14/bg14/bffbff9g13/dfdg19/dfbbbfbfbbg20/dfdg11/9bg154/7e7g10/6ffff7g11/7",
  "6ffffffffefff7g43/effeg20/efff7g27/ag17/dg11/bg35/dg77/eeg16/dffdg24/dffffdeg15/dfffef",
  "ffffeg13/dfffdg15/eg14/eg34/5g25/ddg10/dfffffffff5fddff7fffff7g13/ddg23/dff7g14/dg23/d",
  "ffffff9ffffdg12/afff0fdffffdg17/dg24/bfff7g17/0fdffffdg18/"]

/-- Packed bitset 8 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask8 : Nat := sunMask% [
  "g53/dffffdg12/dg23/dg22/7bffffdg12/bg168/dg10/9g12/dg29/dffffdg17/bg29/dg22/5g11/eg39/",
  "eg13/dg29/dg47/9g53/eg11/9g23/bg33/eg61/5g13/eg59/efffffefff7g17/eg35/7fbfff3fffffffff",
  "9fffefbfffffffbg19/bfbfffffffdg23/dfffeg326/bfffffbg41/bg11/bg17/bg190/eg21/3fffffffbg",
  "11/bg47/bfffff7g17/7fffffffffeg35/5fffff7g11/dg95/5g177/cg21/dfdfffffeffffbffaffffffff",
  "dffefffffdg19/ddg17/9ffdffdg36/dffffdg16/dfffff0ddffffddfff7bg10/5g12/bffffffdg27/0g19",
  "5/7fffff7g41/7g59/7fffffffffbfff3g13/bf3fffffffffbf6fbfffffffbfff3g11/7g37/bfff7g47/7g",
  "18/bffffffbf3fffffdf7fbfff7fbg17/bffffbg48/df5fdg78/bg11/9g11/9g35/bg17/bg298/9g13/9g2",
  "9/bfffffbg17/dfdfffffdg15/bg23/dfdfdfffffffff9g157/6g15/5fffffdffdff7fffffdfffefff6dff",
  "fffdg60/efff7g41/eg29/eg11/6g11/5dg28/dg23/ddg22/dg15/dffdg30/cg11/efffdfdfcffdffcffdg",
  "10/dg95/ddg10/dg12/dff5ffdg41/dff7g44/d9ffff9g12/8fff0fdffffdffffffdfffffffffddg24/bff",
  "f7bg16/0ffffffdg18/"]

/-- Packed bitset 9 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask9 : Nat := sunMask% [
  "g29/dfffefffffefffffbfffffbfdfffff5fffffffffefdfffef7g39/bfdfffff5g164/175g21/dffd7f7f",
  "7g10/7g10/9f77ffffffffdfffffdffdg18/bf9bdg13/7fff55ff7775g10/55g10/dg11/cfffffefffffff",
  "ff6effffeeg12/dfffefeffffeffff6fdfffeeg24/dg16/effffeeffffeg17/5e4g28/b3fffcg11/db9fff",
  "ffeg11/5g46/e6fffffffffefffffeaffffffff7f77g11/75fffdfdg15/dfff7ff75ffff75g45/5f5g34/7",
  "ffffffffefc6cg13/afefaffffeedffffffffe7ffbfffbdffff1fafffffefaeffff5f5fff57fdg20/77bg2",
  "1/d77dffefffffc6ddg296/66g11/effffeg11/67ffffeff7fff6fffff7fffffff7ffeeffff7ff7ffeffff",
  "f6ff7g15/7f7g15/eg10/eg159/efcecg17/ddffffef7f66eg12/dff575f6fdf6fffffff6f467d6f66ffff",
  "feg16/d75dg12/6ffe4dffffffffefffffc6fdg23/7ffcfffeffeg10/ceff6ffeffff77f7ffffffefefff6",
  "ff7ff6fd6g20/7f7ff7g15/eg16/56f7g150/7f975g10/75fffff9ffffffdffbbbg15/133g15/7f757ff7f",
  "77f77g14/7f1315g15/b3dff5775ffffffff1f9g10/edg10/effefefffeffeg10/eeff6ffa0fffffff7fdf",
  "7fffffff6f4e5fffffff6g38/a0fffffffefeg15/3ffe6g10/eefafffffefffef2ff2ag16/75f6fff4ffff",
  "fff7ff67fffffff7ff7g14/3ff3g23/67g10/65fffffffffd6g11/6f7fffffdffdefdff77fffff6f7fff7g",
  "14/effeg50/7ffeffef56fdefffffff5g13/5g13/bfffaffffffdafff2fffffffbfff5dbfff97ffff55fff",
  "fffefff77g28/77g12/efffe7ffff7g19/7f6e6g10/647bfffbfffffff3f266fffc7f7bffa3fbf1f37bf9f",
  "dfffaag10/dfffff67g16/1fd7g15/e67ff5ff7ffffffff025fffffffff7eg23/effffeaffffe7fffffafd",
  "ffffffffeg11/eefdfffffdfff7g16/7g18/ag16/62g300/dg13/bg11/bffbg14/bffbdfffffdg11/dg25/",
  "bffbbg34/b9g151/6f6e7g10/eg14/6f667fffffff6ffe7ffff777g18/6f7ff7efeg17/77g14/6fff7g15/",
  "7f77ffffffff8g14/7ffcg11/abffffeg11/1bf7ffbff7ffffffff7ff7ffffffff7g18/bg17/bf7g24/efc",
  "edg11/dfffcfddffffffefeeffffeg11/dffdefffffffeeffffffdfefcffdefeg17/dfdg13/effeddg41/7",
  "ffdfdg23/ddffffd5ffffd7ffffffff5fd5ff5ff5ff7ff7g35/dfffffdffffffff7fd5ffffff6f6f5g12/d",
  "g11/dffffffffefffafff0fff7fddg14/6f5dff6ffd6f6g15/3f7f7g13/efff0defeffdg18/"]

/-- Packed bitset 10 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask10 : Nat := sunMask% [
  "g33/eg19/dg15/efdfffeg43/dg171/7g115/dfff7fdg11/dg62/efeffffeg11/eg46/eg24/e7g33/dg11/",
  "dbbfffffeg11/5g47/eg15/eag154/eeeg22/eg18/bdffff3fffffffffaeffff5f5ffffffdg22/bg24/dff",
  "efffffeeg299/eg59/eg224/efffeg23/efff67eg15/777fefff7fffffffef67ffff67g23/77g17/7fffff",
  "ffffefffffe7g28/dfffeffeg10/dfffefffffff77ffffffffefefffeffffffffeg58/56g202/937g15/7f",
  "fdfff7ffff7g18/75g18/dff57fdffffffff1g55/0g11/7fffffffefefdfffffffeg39/0g28/e6g28/3eg2",
  "3/5g10/eg11/7g17/3g23/6g11/67g30/dffdfffff77g88/57g10/5g13/7g13/bg11/bfffbfffffffbfff5",
  "dffffbfffff5g41/7g13/eg31/6e6g25/bf26ffffdfffbfff3fbfff3fffffffffag18/7g36/6fff5g11/1a",
  "7fffffffff7g24/effffeag13/dffffffffeg14/dg62/6g315/bg11/bffbg14/bffbg44/bffbbg34/bg154",
  "/6f7g27/66g17/77g21/7fffffeg33/eg31/ag17/dg11/ag17/1g29/7g63/efeeg16/dffdg26/dffdeg15/",
  "dfffcfffefeg19/dg13/efffddg44/dg25/dg11/dfffffffff5fddffdffdff7g38/dg17/dg48/afff0g23/",
  "5g25/bfff7g17/0g25/"]

/-- Packed bitset 11 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask11 : Nat := sunMask% [
  "g45/bg13/5fffffffffefdfffef7g47/7g258/bffbdg17/57fff777g10/77g69/effffffdffffeg138/dg4",
  "7/eg16/ag174/ag40/effffffdg29/bg34/eg337/7fffeg13/7g11/7g11/7g17/7g214/eg37/6ff6ff7ff6",
  "fffffeg17/77g13/6fff6g16/6g32/eg17/7ffeg14/effffffff7ff7ffeg283/57ff7f7fff7g14/7ff7g90",
  "/0fffffff7fff7fffffffeg11/eg39/0fffffffeg35/efffffeg29/7fffdg10/effffffff7ff7g14/3ff3g",
  "35/6g31/dg17/7g72/7ffffffff7g42/bg23/7dg10/77g10/77g29/7g17/7ffff7g61/bffbg55/7g16/77g",
  "15/b7g52/ag23/eg420/dg11/dg64/bbg196/e7g25/7g41/6fff7g191/ddg39/effffffdfffffffeg21/dg",
  "13/efffdg47/dg47/d5fffff5fffff7g102/bfff0g23/7g25/3fff7g17/0g25/"]

/-- Packed bitset 12 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask12 : Nat := sunMask% [
  "g45/bg13/5fffffffffefdfffff7g39/bfffffff5g207/7g10/bf77g58/57fff7f5g10/77g62/efeffffef",
  "fffefdg51/eeffffeg53/dg19/eg11/dg57/eg179/efag39/aeffffdfdg51/dffdffefffffeeg316/eg20/",
  "7fff7g25/7ffefffffeff7g33/eg10/eg182/dffffeg18/dg18/6fe67dfff6fffffeg32/7fff5fffffffff",
  "efffffe6g28/cfffeg13/dg21/efeffffff7ff7ff6g283/dg45/bffffdg11/bg27/efefffeg20/b0ffffff",
  "f7fdf7fffffffeffeffffffffeg38/a0fffffffefeg33/afffffefffeg25/6fffcfffffff7ff6ffffffff7",
  "ff7g53/6g31/dffdg14/7g18/eg61/defdg40/ag23/5g11/5g11/7g47/eg70/b3g15/bg55/77ffdg11/bf7",
  "g52/bg23/eg47/ag17/ag314/bg39/dg11/dg64/bbg197/7g25/6ffff7efeg37/7g17/77g170/dfddg30/e",
  "g15/dfefffffeg35/effedg47/dg35/dg11/d5fffff7fffff7g53/7g52/0g21/ef7dg46/0g25/"]

/-- Packed bitset 13 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask13 : Nat := sunMask% [
  "g33/efffffefffffbfffffffdfffff5fffffffffefdfffff7g47/7g165/7g25/dg15/7g73/dfff7fdg11/d",
  "g22/cg15/7fffffeeg16/efeffffeffffefdffffeg24/dg27/eg18/eeg33/cg12/bbfffffeg11/dg57/eg1",
  "7/77g11/75fffdg17/dffffff75g88/7g10/eeeg22/eedffffffffeg13/bfffffffffaeffffdfdg29/bg21",
  "/dffdffefffffeeg298/eeg11/eg16/efffffeg35/efffffeg47/eg159/efffeg23/efff77g13/dfff7g14",
  "/ef477feff7g22/d75dg16/5dffffffffefffffc7fdg23/7ffdfffeg13/dg12/7f7ffffffefffffeff7ffe",
  "ff7g22/7g35/57f7g166/dg15/bbbg16/bbg18/dg28/ddg17/dffdffdffffffffbg12/eg11/effefffffff",
  "feg11/effffff0g11/7fffffffef6e7fffffffeg39/0g58/3g17/7ffffffdg10/7g11/7g17/3g23/7g11/7",
  "g11/eg11/ef7fffffdffdefdfffffffffef7g80/5g11/5g13/7g13/bg11/afffbfffffffbfff5fffffbfff",
  "ff5fffffffefff7g43/eg31/6e6g10/757g12/bf26ffffcff7bffb3fbfffb7ffffffffag35/1g19/67ffdg",
  "11/12g11/eg29/ag11/bg23/eg65/ag314/bg11/bg17/bffbg18/dg25/bfffbg34/bg154/6e7g10/eg16/6",
  "6g12/7ffff7f7g18/ef7ff7ffeg37/7g15/7ff7ffffffffag14/7ffdg11/bfffffeg14/7fffff7g11/7g47",
  "/7g24/effeg12/dfffdffdg29/deg15/dfefffffeg19/dfdg13/eg46/7ffdg25/ddfffff7ffffdffffffff",
  "f5fd5ff7ff7ff7ff7g35/dg17/dffffffef6g14/dg11/dffffffffefffffff0ffffffdg14/6ffdff6fffef",
  "6g17/7f7g13/efff0dffeffdg18/"]

/-- Packed bitset 14 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask14 : Nat := sunMask% [
  "f2fafffffeg13/7fffffdfffafffcfefdfffbf7f9fbfdfffff5fefffff8fefdf6fff7fffffff5fbf7g27/b",
  "fffffff5fffffffafafdg15/bffffb737ffffff7d577f7f7g15/7557777f9ff573fffff13795777fff7f77",
  "f7f51b577f3bf5ff7f7g14/1ff35ffffff77f7ffff1397ffffff7bb37fbffbffb9b75d7fff5ffdf7fd7fff",
  "7ffffffffbf3fdffffff3ffffdfbf7fff9bfddg12/3bb37ff9bfdg19/7df35dfff75dfff77ffff75dg10/7",
  "ffffffffceff5g14/7ffffeeeeffeef67fdfffffeeff5fe6ef7fc6e55g28/ddg13/efefffffff5ffeefffe",
  "eefdffffffff6aeffffefffdde9fff5fcffffffff7fabffdcecffd5ffff55bbfffcg10/5ff9fffffffff7g",
  "10/56e8g27/cfcff7eeg14/7777g10/d75fff5fdf77577fffffff77dfffff575f77ff7fffffff7777ff775",
  "75g13/77577f7f7fff7f7f7g21/7f7f7fff7ff7f75fffffffaeafeg13/afaf8decffedffffffeeeffffcef",
  "fdbdbfbfae8ffffeafffac8f9dg12/bfbfffbcafffffffbg21/cfddeeefffffcfddffffff7f7fffeffefff",
  "fc65dffffff6e777ffee67f6cf7fdfffffffd57fd6fcffdeeeefffc575deeeeffffffff7f775f6f6e5fff5",
  "f5dg12/ecf65fef465f7ff7ffff775dffffff33f37fbfffffff9f9d3f171f77777f7f777f77f7fff9df97f",
  "fffff739ff5bf33f7ff5755f77ff7fffffff55757f57ffd3f331g21/dffd77f777f71315fffffffaeeefff",
  "fffffaeeafffefbffffffffeeefffeefefffeffffbffbffag11/bfebffeefffffeefffbfffffbeeafffffb",
  "g14/afeafffffffffeffffag154/afaaefeffffff3971f2fff2dff5f7d3333bffffffffbdbbd77777g13/6",
  "6063df7f6ffef6effbbfbff2a7a8dff935dg12/63f23ffffffff7e67ff6869dffffff6666ffeffefff5dff",
  "7ff47f7655ff7eefeffeccefffdcfff7777f7ffffff6f67ff66f7f766e6ffffffff7f57ff64eef77f5g18/",
  "6ffffffffe6f7f7ff57f7g153/bg10/9f9dffffffffdfffffbbbfffffffffdfdfff9bbfffbg13/ddg14/df",
  "dfffffffff9b9dg15/bfdffdffdffffffffbbbg13/affefff7c6f56f6fa76777ff33737f65f6cff94f057d",
  "57f533dff5b36ff76f6e777777ff6f67f731fb77ffffff7f77g14/63f20dffffff67e677g159/affbffaff",
  "f0bef73f3ff5667ff5ffffff66fef7fdfbffbffbff23bfff66fef7ffffff6e7ff7efffff757ff7767ff7g1",
  "8/e4fff5ff7ef5effefff23g10/3f67ffffffff3f61dafff8fffffed23f23g10/74533fbb733fff5b3f3f7",
  "23f63777fee7g12/23ff273ffbg14/6ff6e7fff757fffffff7fe55ffffff767e6ffffafff7d7573ff71777",
  "577732367fffd7c7fa732fff5f77bb9ffff232f7329f17g12/bffbdff27ef7ff1f9g14/2f227ffdfdffeff",
  "fff2121fffffffff7f7ffffafff8ae8g14/72a3ffeefeffa6bfff9bfbdf2affdfffffff8aedffeeeeg10/b",
  "5fffffffff3f1dg13/2feg17/a3dffffffff3a6ffffeg12/27f7ff77f3bf7ffeffeffe7fa7fbbfbffaffff",
  "fb3g10/efeeffffef7f77f77fefeefff3bbg21/7f77f6fef7fabebg151/bfbg15/bg11/bg17/bf9bffbg11",
  "/bddf9g19/bdbbffbfbfbg16/bbfffdfdg163/22626faffaffbf8e056f4767e4df75f6667f74dfcdf84b05",
  "7df775f29ff5g12/667fe76feff7ff5757227a3g20/0ff05ff575577ff77f36295ffffffbf2f6fbfffffbf",
  "df557f0fc5755f7532af7f7dcfc5ffefef791f7576eff7ffffff320f55f6ffff7fffffbdffdfffffff7fff",
  "ddg22/5d7fff77g12/efefffeffefffcdedfefdfddffffffeeeefffefffffddfdffddffdeg15/dfefefffe",
  "feefffffffffcefdfffdfdg13/edfeddfffefffefefffecfddfffffff7f7fffffffffdf7d7ffffd5g21/7d",
  "5f5f7f7f7fffff7f7f7f5f7d5fff7f7fff7f7fffffff5ffdg24/dg13/7f7d5fffffff2637ffffffff5f7f5",
  "ff67f5f4f765fffffffee7e7fd6b0ff577fdg13/c6775fe6fe7ff67fff37377ffffffff737g14/0f305ff6",
  "765g18/"]

/-- Packed bitset 15 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask15 : Nat := sunMask% [
  "f2fafffffeg13/7fffffdfffafffcfefdfffbf7f9fbfdfffff5fefff7f8fefdf6fff7fffffff5fbf7g27/b",
  "fffffff5fffffffafafdg15/bffffb737ffffff75577f7f7g15/7557777f9ff573fffff13795777fff7f77",
  "f7f113577f3bf5ff777g14/1ff35ffffff77f7ffff1317ffffff3bb37fbffbffb9b75d7fff5ffdf7fd7fff",
  "7ffffffffbf3fdffffff3ffffdfbf7ffb9bfddg12/3bb37ff9bfdg19/7df35dfff75dfff77ffff75dg10/7",
  "ffffffffceff5g14/7ffffeeeeffeef67fdff7ffeeff5fe6ef7fc6e55g28/ddg13/efef7fffff5ffeefffe",
  "eefdffffffff6aeffffefffdde9fff5fcffffffff7fabffdcecffd5ffff55bbfffcg10/5ff9fffffffff7g",
  "10/56e8g27/4fcff7eeg14/7777g10/d75fff5f5f77577fffffff77dfffff575f77f77fffffff7777ff775",
  "75g13/77577f7f7fff7f777g21/7f7f7fff7ff7f75fffffffaeafeg13/afaf8decffedffffffeeeffffcef",
  "fdbdbfbfae8ffffeafffac8f9dg12/bfbfffbcafffbfffbg21/cfddeeefffffcfddffffff7f77ffeffefff",
  "fc65dffffff6e777ffe667f6cf7fdfffffffd57fd6fcffdeeeefffc575deeeeffffffff7f775f6f6e5fff5",
  "f5dg12/ecf65fef465f7ff7ffff775dffffff33f37fbfffffff9f9d3f171f7777777f777f77f7fff95f97f",
  "fffff339ff5bf33f7ff5755777ff7fffffff55757757ff53f331g21/dffd77f777f31315fffffffaeeefff",
  "fffffaeeafffefbffffffffeeefffeefefffeffffbffbffag11/bfebffeefffffeefffbfffffbeeafffffb",
  "g14/afeafffffffffeffffag154/afaaefaffffff3971f2fff2dff5f7d3333bffffffffbdbbd77777g13/6",
  "2063df7f6ffef66ffbbfbff2a7a0dff135dg12/63f23ffffffff7e67ff6061dffffff6666ffeffefff5dff",
  "7ff47f7655ff7eefeffeccefffd4fff7777f7ffffff6f67ff66f7f766e6ffffffff7f57ff64eef77f5g18/",
  "6ffffffffe6f7f7ff57f7g153/bg10/9f9dffffffffdfffffbbbfffffffffdfdfff9bbfffbg13/ddg14/df",
  "dfffffffff9b9dg15/bfdffdffdffffffffbbbg13/affefff7c6f52f67a76777ff33737f65f6cff94f057d",
  "577533dff5336ff76f6e777777ff6f67f731fb77ffffff7f777g13/63f205ffffff67e677g159/affbffaf",
  "ff0bef73f3ff5667ff5ffffff66fef7fdfbffbffbff23bfff66fef7ffffff667ff7efffff757ff7767ff7g",
  "18/64fff5ff7ef5effefff23g10/3f67ffffffff3f615afff8fffffed23f23g10/74533f3b733fff533f3f",
  "723f63777fee7g12/23ff273ffbg14/6ff6e7fff757fffffff7fe55ffffff767e6ffffafff7d7573ff7177",
  "7577732367fffd7c7fa7327ff5f77bb9ffff232f7321f17g12/bffbdff27ef7ff1f1g14/2f227ffdfdffef",
  "ffff2121fffffffff7f7ffffafff8ae8g14/72a3ff6efeffa6bfff9bfbdf2affdfffffff8aedffeeeeg10/",
  "b5fffffffff3f1dg13/2feg17/a3dffffffff3a6ffffeg12/27f7ff77f3bf7ffeffeffe7f27fbbfbff2fff",
  "ff33ff7fffffffefeeffffef7f77f77fefeefff3b3g21/7f77f6fef7fabebg151/bfbg15/bg11/bg17/bf9",
  "bffbg11/bddf9g19/bdbbffbfbfbg16/bbfffdfdg163/22626faffaffbf86056f4767645f75f6667f74dfc",
  "df84b05757775f29ff5g12/667fe76feff7ff5757227a3g20/0ff05ff575577f777f36215ffffff3f2f6fb",
  "fffffbfdf553f0f45755f7532af7f75cfc5ffefef391f7576eff7ffffff320f5576ffff7fffffbdffdffff",
  "fff3fffddg22/5577ff77g12/efefffeffefffcdedfefdfddffffffeeeefffefffffddfdffddffdeg15/df",
  "efefffefeefffffffffcefdfffdfdg13/edfeddfffefffefefffecfddfffffff7f7fffffffff5f7d7ffffd",
  "5g21/7d5f5f7f7f7fffff7f7f7f5f7d5fff7f7fff7f7fffffff5ffd7g23/5g13/7f7d5fffffff2637fffff",
  "fff5f7f5ff67f5f4f765fffffff6e7e7fd630ff577f5g13/c6775f66fe7ff67fff37377ffffffff737g14/",
  "0f305ff6765g18/"]

/-- Packed bitset 16 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask16 : Nat := sunMask% [
  "g23/7g29/dfffff5g11/dfffff7g47/7g164/bg26/dg24/bg29/bfbf7fffbfdg23/5dfffffdg11/dg38/7f",
  "ffffeg17/eg11/efdg29/dg45/eg35/efffff5g25/dg21/efag33/eg17/7g13/7fff7fffff7g11/dfffff7",
  "f7g39/5f7fff7fffff7f7g29/7g13/efeg21/eg13/eg15/afffffffag27/bfbfffffffbg27/eg305/eg29/",
  "efffffeg35/efffffeg11/eg35/eg159/afbg15/effffdff7fffff7g11/dfbdg18/ef4f7dg12/bfffffaf7",
  "fadffdf5dg16/7fffffffffef7fffdffdg23/7ff5ff7ff7ff7ffffffffdfffffdffffffff7ffffffefffff",
  "efffffeg13/7fffeffff7ff5g35/5ff7g167/dg16/bfffffffffdfdg24/dg16/dfffffffff9f9dg17/dffd",
  "ffdffffffffbg26/7effff7g22/0ffffff7fffff7ffffffefff77g17/7g28/0g186/7fffff7ff7ff7g11/7",
  "g32/7ff7ffffffff7ff7ff7ff7g23/7ff7g11/7g27/bg11/bfffbg11/5g23/7g75/7g13/77g11/7bf3ffff",
  "fdff7ffff7ffffff7bf9fffffbffffffff7g16/dfff7fffff1fdg21/dg11/1g68/dg372/bg17/bg11/bg17",
  "/bg21/dg25/bfffbg187/ef6g13/65ff5ff7ffdff5ff6fffffdfffff5f65fffff5g18/ef7fffffeff7ff5f",
  "77eg27/6g15/7g11/6g29/bfffffcg29/5g75/eg19/dffdg29/deg15/dfeg21/dfffdfdg13/eg46/7fffff",
  "7g22/d5fffff7g16/d5fffff7fffff7g10/dg24/dg17/dffffffff6g14/5ff7ff5fffff5ffffffffefffff",
  "7f0ffffffdg14/6ff5ff6ff7ff6fffffff77g28/0fff6ff5g18/"]

/-- Packed bitset 17 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask17 : Nat := sunMask% [
  "fffag29/afffffefffffbg13/5g27/bf7g27/bfffffff5g166/7g29/7g51/bf7fffffdg23/7fffff7g57/e",
  "eg16/eff5fffeg61/5ffeg18/aeg28/bbfffcfffffdg48/eeg27/dfffffeeg14/7ff7g16/dfdg15/dfffff",
  "d75g37/7fd77f7g53/efefeg13/afefafefffedffffffefeg15/afffffffag21/bfbfffbg31/dfffefeg39",
  "/effffffff7ff7ff7g14/efeffdefeg21/7ff7ff6g31/d7g166/efeg15/efbfffffffffeeffffefffffeg3",
  "5/eeg12/ag22/eg10/eg159/afeaeg13/afffadffdffd7ff7g10/dbbdg30/efeeffbfffff2ffaag19/7ffb",
  "3fffffffffeg35/dfffeg11/efdeffffdg15/eg23/7fd7ffeg26/eg202/bg11/dg74/dffdg41/efffeffff",
  "ffffb7fefffffffcf0g31/efffff7ffb7g28/a0fffffffefeeg161/eg19/dfffffdfffffffffef7g47/7g2",
  "9/5fffefdfffeg18/7g13/afffafffffff2fff7g11/7fffffff7g35/afff2g19/6fffefffff7g19/7fff7g",
  "27/b77g10/b3fffffffbf9fffffbg21/bffbdffffff7g22/77ffdg53/eaffffefffffebg41/bg29/eg314/",
  "bg17/bg11/bg59/bffbg194/2fe37g15/eg12/77g10/b37g30/efefffffffff2ffa3g23/37g168/eg17/ef",
  "dfddg30/eg23/eg15/dg19/effeddg46/dg23/ddg35/7g10/dg24/dg26/eg41/eb0g70/b0dffe77dg18/"]

/-- Packed bitset 18 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask18 : Nat := sunMask% [
  "f3g57/dg65/dg43/dff7f7g23/7fffff7bg23/5ff5f7g35/77g17/bg23/dffffffff7g26/bg23/bff7ffff",
  "fdg20/dff7fffff7fffff7g26/efff5g28/e7g11/5fefff7g59/5g40/dffffffff7ffbg56/5ffcg32/7g16",
  "/77g22/77ff7g17/7g13/77g22/77ff7f7g33/7f7fff7g13/eeg16/bfffbfefffefffffffeeg16/affffff",
  "eg82/7fffffeg10/dffffff6eff7fffff7f7g17/6g29/7fff7f6fffdg20/dffdfffff7f7g17/77g15/d7ff",
  "f5f77ff7f7fff7ff7ffffffffdfffffff77fff5fffff7g19/5ff77f5fffdg29/d77ff7g35/bg71/ag23/ag",
  "169/afffffeffffff7ffff2fff2fffff7d77g14/bdg36/bbffff2fff8g19/ebff3g25/66g11/7fff7fffff",
  "767fff7feffffeeg22/6g23/7fffff64fff7g31/7fff7g173/dg107/dg24/eg15/a7fffffffbg14/07g13/",
  "bfff7g19/bfff7g24/ebff0g11/7g170/2fff7fffff7fffff5fffffff7fff7g19/6fff7g19/5fff7g25/df",
  "ffffffffdg19/bg11/bfffdafff8ffffffd6bg14/e5ffffff3bfff5g30/afffa7g18/efffeg25/77g15/77",
  "fff577fff77f7ff7g11/7fffffffbffffff7fff7g18/bfffdff7fff7g22/7g38/ag20/7g53/5g26/bg50/a",
  "7f7fff7fffffffeffffffffa7fffffffafffffbg27/7feffeg30/7g162/bg17/bg11/bg87/bg169/33ffff",
  "bg11/6fff67f4ff75f7ff7f76ffffffff15fffffff2fff5g23/7ffffdf26ffbg20/dff4fffffff77fff7g3",
  "4/cffffffffbg14/eg38/dffdg55/efffffeffffffeffffffffdg14/eg16/eg60/dffdg26/7g15/7fffff7",
  "g22/dffffffff7g27/7fffffff5ffdg62/7fffdfffffffdfffdg16/0g38/3ff7g26/bff0fffff7dg18/"]

/-- Packed bitset 19 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask19 : Nat := sunMask% [
  "fbg47/9g17/bg221/bg20/5ffdg35/bg29/9ffdg20/dff5fffffdg32/deg22/eefefffffeffdffffffefff",
  "feg38/dg14/eg42/dfffffffeg15/efcfffdffffdg41/defeg29/dg20/7g12/dg31/7ff7g18/dg16/7df7g",
  "11/7g29/7g15/eg21/eg11/efeg15/afafffffafffffbg31/bg21/eg35/cfffffffffeefffffeeg21/efcf",
  "ffefefffffdg19/dfefffdfffdfdg13/efffdfffdfdg165/eg35/eg53/eg195/bfag10/7ffffafff2fffff",
  "fff7g12/dfbff7g17/ecg15/bbffffaaff8fff9f5g14/bff7g11/7g26/5dfffffdffffddg11/dfffffdfff",
  "f7g41/5ffffffdg203/9g17/bg11/dg53/9g23/dg39/efffag13/efffcfffff0g71/0g314/bg11/bffffaf",
  "ff8fffffffabffbg11/effbffffbbffffbbfffffbg22/abffafbg17/efffefffffdg20/6g11/7dfffbg11/",
  "b6bfffffdfdfffff7fffffffbf9g11/9g19/dff6ffffff9fdg17/6fffdfdg68/bg17/bg47/ag50/eg14/ef",
  "feffffffffbfffffafffffbg32/efffffbg187/bfbg15/bg29/bfffffbg13/dg22/dffffbfbfbg21/dfdg1",
  "64/7g16/efdf6ffddffff6ffffffdfffffdfeffdfffff6g30/dfffe6g23/cff6g27/efffffffffbfdfffff",
  "ffeffdfffffaafffffefcfffffeff9fffffeeg27/bdffdg11/dg23/dfffff7g15/eg10/ddfffffdg16/eg1",
  "6/eg25/eg17/dg15/eg30/7g44/dff5g11/7g29/5ffdg50/ag11/dg11/cg11/eefefffff0g20/eeg11/eff",
  "ffbff7g26/8ff0fffefeg19/"]

/-- Packed bitset 20 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask20 : Nat := sunMask% [
  "fbg10/99ffbfbfff7bg10/bfffffddbfffbffffffddfffffdffffdbbffbdd5g45/bdfffdffffffffbfffbg",
  "163/3ff7fdfff5ffffff9f7g10/9g11/93fffff3fff9bbffddd1fff9g13/dffdbg19/5ff59ffffddf7g20/",
  "7ffffffffdff7g20/eefefffffeffdffffffeffffe7fffffefdffdg26/dg14/effffffffdffeg18/efbfff",
  "fffff7ffbg27/5ffff5fffffcg11/eff9ffffffff77g10/46fag20/4g11/eeg16/eg44/eg14/efffffeffd",
  "g75/efeg19/eg13/efefbfffbfffffffefafffffbffbafbfbbbfbffbg12/bfbffbbffffbg12/efffefffef",
  "efffefffffbg10/eg22/effffffeefffffffffcfdfddffffffcfcfffcfeffdffdfdfcdcffdffffffdfdffd",
  "cfefdfffdfddg12/efffdfcfffdg165/eg29/efffffeg23/eg11/efffffeg11/eg35/eg159/bfbfaffffff",
  "ff7ff3fffffffff3ffbf3ffbffe6fffbfffbff7fffff3bffbffffffe66f7fa3fffbffffffb37f7fae7fabf",
  "fbf7bg13/3ff7bff7ffff7ef7ff73ffbg19/5ffffff5fffff5fffefffffffdfffcfdffff7g10/cf7fffeef",
  "fffc5dg15/c5ffffdf5g21/dfffffe7ffffff5g165/dbffbfffffffefffffffffbbfeefefefdfcfdbffffe",
  "afffbfeaff9eecffdfb8ffdffffffdffffdffffffff9fd9g12/eafff9ffcffdffefffffbffbg18/dfffffd",
  "fffddg11/bffff4fefff0ddffffddffffbdffff9ffff7fdffffdffffffdffffdg28/0g173/eg11/7ffffff",
  "fff7fffff7fffffff6g33/7fffffffefff7f7fff7fffff7f7g17/6fffffefffffffff7fffffffffbf7f3g1",
  "1/3fbf3f7f9fffffbf6fbfffffffbf7f0fffffff9fffffbf2fffbfaf9fdf2g17/efafbf3g19/efdf7fdg20",
  "/67f6fffffffd5ff7fffbffb9ffffbb63fffff5f5f9fff7fdfffffb7fffbffffffb73f7bbd1fffffffffdd",
  "ffffd4ffffff1fdg19/df5fdffeffffff1g22/3g17/7fffff6g29/bfff9fbfffbf7fffffbg29/2fffbg13/",
  "3fffbg10/2ffffffff3ffffffff7ffffffffafffffeff6fffffbff1fffff8fffffbg11/dfffff7ff6ff5ff",
  "7ffdffefffff7g14/6ff6ffffffff6fffffbg154/bfbfbfffffff9fffff9fffdf9fdg21/9fffffbdffffdf",
  "ffffbf9fdf9d9g15/ddffffbfbg21/dfdfdg165/7f6fffffffdfffffdf5f7fdfdffdfe7fffffdffdcfffed",
  "ddfffdeefffffefffdffffffefffffffff6fdf5f7deeg22/efff7fcf5fedffffffff7g21/9fff6fff7fff9",
  "f3ffdffffffff4f6dbfffeff9fffffeg10/bb1f59bbffffffff6f9dfff9ffffffff7fdg23/cdg20/eg10/d",
  "ffffdfdffdcfdffdffffffffefffffffffddfffdeg15/dfcdcffdffefffdffffdfeffffffdffdg25/eg17/",
  "7ff7g17/5g21/df5df5fffffddffff7fffff7df5dfddffdf7ff7ffffffff5ffddg23/dfffffff7ff7ff7g1",
  "1/aag10/9ffffdffffd8ffff9fffffffeefff8fff0fdffffdffffffdffffdfeefddfbaffbffef7ffbbf7bg",
  "25/8ff0fffefedfefffffbg10/"]

/-- Packed bitset 21 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask21 : Nat := sunMask% [
  "fbg10/99ffbfbfff7bg10/bfffffddbfffbffffffddfffffdffffdbbffbdd5g45/bdfffdffffffffbfffbg",
  "150/bg12/3ff7fdfff5ffffff9f7g10/9g11/93fffff3fff9bbffddd1fff9g13/dffdbg19/5ff59ffffddf",
  "7ff7g17/7ffffffffdff7g20/eefefffff6ffdffffffeffffe7fffffefdffdg26/dg14/effffffffdffeg1",
  "8/6fbffffffff7ffbg27/5ffff5fffffcg11/6ff9ffffffff77g10/46fag20/4g11/eeg16/eg44/eg14/ef",
  "ffffeffdg75/efeg19/eg13/efefbfffbfffffffefafffffbffbafbfbbbfbffbg12/bfbffbbffffbg12/ef",
  "ffefffefefffefffffbg10/eg22/effffffeefffffffffcfdfddffffffcfcfffcfeffdffdfdfcdcffdffff",
  "ffdfdffdcfefdfffdfddg12/efffdfcfffdg165/eg29/efffffeg23/eg11/efffffeg11/eg35/eg159/bfb",
  "faffffffff7ff3fffffffff3ffbb3ffbffe6fffbfffbff7fffff3bffbffffffe66f7fa3fffbffffffb37f7",
  "fae7fabff3f7bg13/3ff7bff7ffff7ef7ff73ffbg19/5ffffff5fffff5fffefffffffdfffcf5ffff7g10/c",
  "f7fffeeffffc5dg15/c5ffffdf5g21/dfffffe7ffffff5g165/dbffbfffffffefffffffffbbfeefefefdfc",
  "fdbffffeafffbfeaff9eecffdfb8ffdffffffdffffdffffffff9fd9g12/eafff9ffcffdffefffffbffbg18",
  "/dfffffdfffddg11/bffff4fefff0ddffffddffffbdffff9ffff7fdffffdffffffdffffdg28/0g173/eg11",
  "/7fffffffff7fffff7fffffff6fffff7g27/7fffffffefff7f7fff7fffff7f7g17/6fffffefffffffff7ff",
  "fffffffbf7f3g11/3fbf3f7f9fffffbf6fbfffffffbf7f0fffffff9fffffbf2fffbfaf9fdf2g17/6fafbf3",
  "g19/efdf7fdg20/67f6fffffffd5ff7fff3f7b9ffffbb63fffff5f5f9fff7fdfffffb7fffbffffffb73f7b",
  "b51fffffffffddffffd4ffffff1f5g19/df5fdffefffff71g22/3g17/7fffff6g29/bfff9fbfffbf7fffff",
  "bg29/2fffbg13/3fffbg10/2ffffffff3ffffffff7ffffffffafffffeff6fffffbff1fffff0fffff3g11/d",
  "fffff7ff6ff5ff7ffdffefffff7g14/6ff6ffffffff6fffffbg154/bfbfbfffffff9fffff9fffdf9fdg21/",
  "9fffffbdffffdfffffbf9fdf9d9g15/ddffffbfbg21/dfdfdg165/7f6fffffffdfffffdf5f7fdf5ffdfe7f",
  "ffffdffdcfffedddfffdeefffffefffdffffffefffffffff6fdf5f7deeg22/efff7fcf5fedffffffff7g21",
  "/9fff6fff7f7f9f3ffdffffffff4f6dbfffeff9fffffeg10/bb1f59bbffffffff6f9dfff9ffffffff7fdg2",
  "3/cdg20/eg10/dffffdfdffdcfdffdffffffffefffffffffddfffdeg15/dfcdcffdffefffdffffdfefffff",
  "fdffdg25/eg17/7ff7g17/5g21/df5df5fffff5dffff7fffff7df5dfddffdf7ff7ffffffff5ffddg23/dff",
  "fffff7ff7ff7g11/aag10/9ffffdffffd8ffff9fffffffeef7f8fff0fdffffdffffffdffffdfeef5dfbaff",
  "bffef7ffbbf7bg25/8ff0fffefedfefffffbg10/"]

/-- Packed bitset 22 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask22 : Nat := sunMask% [
  "fbg10/dg29/bg11/dg11/bfffffddg46/dfffdffffffffbg196/9g11/9bfffffbg10/dbg17/dg56/7fffff",
  "fffdg23/eefeg15/effffeffffffffdg29/dg14/eg83/eg14/9fffffffff7g10/dg23/cg12/eg76/efffff",
  "fffdg77/eg35/efbfffbfffffffffbfffffbfffafffbg19/bfbg31/eg339/efffffeg23/eg11/efffffeg4",
  "7/eg316/dg12/5g11/dg34/dg17/dffffffdg35/5g177/efffffffffbg11/dfffffffeaffffffafffeffff",
  "ffbag23/9fdg14/eg40/dg27/4fefff0fffffffdfffffdfffffffff7fdg45/0g195/7fffff7g41/7g59/7g",
  "13/3g41/3g15/afffffffbg51/7g22/eff7fffffffdg11/dfffffbeffffffff5f9fff7g19/bg23/dffffff",
  "fffdg19/dfffdg92/bg41/ag17/bg14/bg26/bffffffff7g14/bfffffbg56/7g14/bg154/bfffbfffffffd",
  "g41/bdffffdfffffbfffdfdd9g21/bfbg21/dfdfdg167/efffffffdg18/e7fffffdfffcfffeg14/eg10/eg",
  "41/efff7g15/7g25/eg21/6f6fffffeffffffffeg14/5g29/dg23/cg32/dg24/eg15/eg15/dfcfcfffffeg",
  "17/dg91/dfffffffffdg17/dg16/dffdg50/ag22/9g17/8fff0g68/8ff0fffefeg19/"]

/-- Packed bitset 23 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask23 : Nat := sunMask% [
  "g40/ddg11/dg17/df7g45/bffffdg12/bg179/9g12/bg11/bg36/dfffbg19/dfffdfffffdg31/dg23/eefe",
  "ffffffffdffffffeffffeffffffefdg29/dg45/eg46/dg20/9g20/defag33/eg16/eg59/eg84/eg35/efff",
  "bfffbfffffffefafffffbfffffffbbg18/bfbffbg26/efffffeg305/eg29/efffffeg35/efffffeg11/eg3",
  "5/eg159/bfbg23/3ffbffffbfffffffbfffbg43/aeffabffff7bg16/7bffffffffef7g26/5ffffff5fffff",
  "7fffefffffffdfffeffffff7g10/efffffefffffe7g16/edffffffdg28/7ffffff5g177/efffffffffbbff",
  "efefffffcg15/afffefcffdffeg23/9fd9g17/9ffdffdffffffffbg49/cfefff0dfffffdfffffbg10/7g47",
  "/0g195/7g47/7g59/7fffffffffbg15/7fbfffffbfffffbfffbfffffffbfff1g19/bfffbg25/bg27/dg20/",
  "67g10/5ff7ffffffbbffffbb63fffffdfdfbfff7fffffffbg11/bffffbg19/dffffff9g23/5fdffeffffff",
  "1g22/7g23/6g77/7fffbg13/7fffbg19/7g35/dfffffdg35/dg196/bfbg15/bg29/bfffffbdg10/bfdfdg2",
  "0/dffffbfbg23/dfdg165/7g17/5fffffdffdfe7fffffdffdefffedfdfffdg18/eg17/eeg22/efff7g15/7",
  "g25/7g21/efefffffeffffffffeg12/df59g28/dg23/ddg20/eg10/dffffffdg17/eg15/eg15/dfefeffff",
  "feg10/effffffdg28/eg62/ddfdfffffdg12/dfddg19/dffddg23/dg25/eag20/dfffff9fffffffeefffff",
  "ff0ffffffdg14/effdffeg40/dff0fffeffdg18/"]

/-- Packed bitset 24 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask24 : Nat := sunMask% [
  "fbg32/bfffffdfbfffbg19/bbffbg53/dffffffffbg167/bg17/7g10/bg11/b3fffff3ffffbg24/dg23/dg",
  "41/dg23/eefefffffeffdffffffeffffe7fffffffdg44/eg72/5ffffdfffffcg11/eff9g74/eg44/eg14/e",
  "fffffeffdg75/eg21/eg13/efffbfffbfffffffefafffffbfffafffbg19/bg31/efeg20/eg22/effffffee",
  "g21/efcfffefefffffffdg23/dfffdg15/efffdfefffdg165/eg35/eg41/eg364/dg12/5g11/dfffffdfff",
  "f7g12/7g28/5ffffff5g35/5g177/efffffffffbfffffefefdfcfffffffefffffffafffeg31/9g15/effff",
  "fffcg61/cfefff0g23/7g47/0g195/7g71/7g35/7g55/8g23/bg23/bg23/efffffdg20/6g11/dg16/b6fff",
  "fffffdfbfff7fffffffbg11/b7ff7g14/dfffff7g89/7g29/bg47/bg17/3g23/bg23/effeffffffff9ffff",
  "f8fffffbg17/7ff7fffff7ffdg41/bg154/bfbg23/dg21/bfffffbdg10/bfffdg25/bfbg23/dfdg165/7g2",
  "3/dffffe7fffffdfffefffeffdffffeefffffeg20/7fffdf7g25/efff7g15/7g21/bg13/7g15/bfffeff9f",
  "ffffeg10/bb7f5g11/7fbdg12/7g25/dg21/eg10/dg24/eg15/eg15/dfffffffffeg17/dg91/dff7g11/7f",
  "ffff7g23/5ffdg38/7g11/abg10/9g23/eefffffff0g20/eeg11/ef7ffbbf7g26/8ff0fffefeffffffffbg",
  "10/"]

/-- Packed bitset 25 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask25 : Nat := sunMask% [
  "g12/b9ffbg17/bfffffdfbfffbg19/bfffbff5g50/dffffffffbg185/7g10/bg11/b3fffff3ffffbffffff",
  "7g17/dg23/7g41/dg23/eefeg15/effffeffffffffdg44/effffffffdg63/dg10/cg14/9g44/cg11/eeg76",
  "/effffffffdg75/eg37/efbfffbfffffffffbfffffbfffafffbg19/bfffffbg17/efffefffffefffffffff",
  "bg10/eg22/effffffeefffffffffefdfffffffffefcfffefefffffffdffdcg19/dfffdg15/efffdfefffdg",
  "165/eg29/efffffeg35/efffffeg47/eg316/dg12/dg11/dfffffdg17/7g10/5dg16/dffffff5g28/7g184",
  "/efffffffffbfffffefefdfcfffffffefffffffafffffeg29/9g87/efff0g23/7g47/0g209/6g33/7g11/7",
  "f7fffffffff7f7g17/6g15/7g11/7g13/bg27/7fbg15/2fffffffbfff7g19/bg27/7g22/6g11/dg16/b6ff",
  "ffffff5fbfff7fffffffb7g10/bfff7g14/dg41/eg173/bg26/7g14/bfffffbg17/7ff7ff7ff7g26/7ff7f",
  "fffffff7fffffbg154/bfbfffffffffbg11/bfdg27/bdg10/bffffffddg21/bfbg191/7g28/e7fffffdfff",
  "efffefffffffeefffffeg10/efffffffff7fff5f7g25/efff7fef5fefffffffff7g21/bg11/bfbg11/7f7f",
  "bfffeffffffffeg10/bfff5g11/7fbdg12/7g25/dg32/dg40/eg15/dfefcfffffeg17/dg28/eg62/7g23/7",
  "g56/7ff7g14/eag43/0g21/efdg14/bbf7g26/8ff0fffefeffefffffbg10/"]

/-- Packed bitset 26 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask26 : Nat := sunMask% [
  "30f9446fcc44ffffffa8c8ccf09f64388a44a888fcf088cfffffff2f8f442288f664ccc42f886f6fcff4b0",
  "8846g12/24fc54ffffffa8facc278944ffffff62a844ffffff60cf4f2faf0fffffffaecf8f688f2f328f0f",
  "fffffff08f0fffffff2f8f4f22cfff64cfcf2fff2f6fcfff608f0f248f0fffffff3c8f1g13/2eaf2f62aff",
  "f60af0fe08f0ff28144af998cg12/e08f24b18f04e888fcf191f5ffffffa28f65b280f4f5d755ef88edfff",
  "fffa08006a48024ffffffbf9414ffffffa08424a68104e6ef66a0ff04e08f043189c5g12/aaeaaf608fa5f",
  "08a852088fff08885ffffff608fe52688f564ccc5af88af6fcff52ff8f7ac988dffffff248c9fffffff208",
  "88d6688856fc885208885ffffff2183ecafc0acg12/63fffe3182aefffffff180acffffff618fec77dffd6",
  "5c5ecff80fd6fc4fc3193bf65c4ecffffff65c4feffffff2180ac2781ace180ac3191bde1bfac31955f7ff",
  "f5fffffffb9d9df719f7ff1ff5ff991fff1915g13/3391ff75d55fbf917fffffff3191ff7fd55fffffff35",
  "975fffffff31b15f37b15f71915f39f15ff59f5fe889ccaf88fdffffffa8e88ce98fbcb88afca889fcg12/",
  "a8ffccea88fcecdeccaf88adffdcfca8889ebc888cg18/aca88cfe889ce8ac8cedcecce88f8c209544efc4",
  "44ffffffaaeaee62af6631826431d1f5f084ffffffff20af4422c0fc65c4543f917d6fc4fc20a05f24804f",
  "ffffff248454ffffffa8a8cc37915f62a04420cff4fccf44ffffff6ff77effffffecddde64df747fd75477",
  "f7fff4df54ffffff64ff5466d5f474d5546fd57d6ff7f665dd5664d574ffffff74f5f4ffffff64d5d4effd",
  "fc64d55f64d554e4df5ff0c1453fe3afffffffb8ca8d71cf25f4c64730e0f5f1c005ffffff34cf65ffffff",
  "74dff5bfc8bd7fc4f530c01734c105ffffff35d515ffffffbaf88d3fea2f70c80f70f205f0ff05g144/a88",
  "9cc2f800fffffffa9c8ac608f24308204b88ffff0c804g12/aa88fc64e44c2f806d6fc4f42080f624800ff",
  "fffff24c654ffffff20800426f0f4748005f4c444ffffff248946ff888effffffa8c98e62af27b192276fc",
  "4f6f580f6ffffff209f462281f664c4463f802fffffff22a226248006ffffff248416fffffff0a006fffff",
  "f608007ffffffef8f062191446fd464ffffffabfaff619f2f75de4423b2f6f39004ffffffa99fccf7d4f67",
  "5d5552f922d6fd4f421d006ad988cffffff25f414ffffff2f900427b40469f004219304e19f043193f5g12",
  "/bbfbfd719ff5b99bfdbb9bfdf5d7f5ffffff319ff5ffffff75f7f53f93ff7fd7ff319ff735d3f5ffffffb",
  "d9ffdffffff3593fdbf9fff7193f57193fff19ff520815faf888ffffffffac8ff608fffb3820fa0f0fff08",
  "00g13/22afff66e44f3f913f6fc4ff20802g13/64841fffffff288f0f36828f62a22fffffffe0af0fa881c",
  "4af8084ffffffafe88ce08fa4f7eee6a080f4f6efe7ffffffe18fc4b391f5f4c6c4af80adefd4f4b08886f",
  "480f4fffffff484d4ffffffa88084a68fa6e28084a180c4e08faf3081442f8005ffffffa8c88c64cf64b88",
  "a8c20c0f4f0cf94ffffff22af662280f466c664af88ad6fc4f431911774cf44ffffff249414ffffff20812",
  "43e8004608004ffffffe08ff4f1c1442f810fffffffacc98ce88fec32bb262f81f4f08124ffffff319f553",
  "3d1f566e7662fa92dffffff208106a48f04ffffff359515ffffff22894426810460a146208104ffffff33d",
  "155ff9115g12/7f9f35339315fffffff3b337ffffffbb9fdd33b3f777d555bf99bf7ff7f7339397f79115f",
  "ffffff795f5ffffff379515bf999d739555339f15f39f15ffd55fff800g14/19f3ff1860ff2a2fff0c00ff",
  "ffffff0ff4ffffffff4c44fff99bfffffffff802ff4800ffffffff4841ffffffff0800ff6810ff08cfff08",
  "2aff09f8f22a3e6efe6e6ffffffabeaae62efa67fa2a622e2fff6a2a6ffffff2aafeff2b2fe66ffe62fa2e",
  "f6fe6f626a2a626e6a6ffffff2eafb6ffffffa6a2a666e6e6eaaafe22a2a6e2afa6ff81c4ff8244fffffff",
  "fccfcff8f64ffc6ffff80f4g14/8f44ff90f6ffe44eff917dffffffffc8f6ff8064ffffffff8f56fffffff",
  "f8044ff8444ff804cffa044ffcf443191d53f9315ffffffb9d9fdffffff319f1531f1fdg12/75dfd53391f",
  "57dd5553f913fffddfdffffff3591f7ffffff75d5f5ffffffb1911d37919571915531931fff9f952081442",
  "f8004ffffffa8c88c608f2430864420f0f4f18214ffffff208f662faff674f4443fa22fffffff60805g13/",
  "248f94ffffffa8a8ccf6818460c00420c004e2af26218154afaaaeffffffabeaaef1df357193152184f4f1",
  "8004fffffff38ff423b6f667f666af9f2d6fe5f4298006f5c004ffffff3dd515ffffff218f0427804fe190",
  "05afc004e18f4422a1442f800fffffffb8c88c658f2430f20420c0f4f8af8cffffffa8cfccf280ff66e666",
  "af803f6fc5fca8888f2c8024ffffff359535ffffffa2a26e66f454719f35288004f08f04b591552fb226ff",
  "fffffcddccffffff749204a490f4f49004ffffff24bf65f690f464d44faf98ad6fd4f464b086249f04ffff",
  "ff759515ffffff249004f6b204ffffffe4df44ef9f4475f1756ff384ffffffecf9acffffff74f30464f1f4",
  "f4f304ffffff66ff6feef9fe75f5556ff12d6ff5f4f4f51f64f106ffffff66f7b6ffffffe4f104ffffff64",
  "f14d64f30ce6ff2625cf5c2fcf4cfffffff9c89c61cf6c71c62cfffffff1c00cfffffff1cf4c27c0fc75c4",
  "4cafc8adfffffff1c00e2dcf0cg18/2fc00c67c44c71c0fcfffffff1cf0f"]

/-- Packed bitset 27 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask27 : Nat := sunMask% [
  "20f9446fcc44ffffffa8c8ccf08f64308a442088f4f0884fffffff2f8f442288f464cc442f886d6fcff420",
  "8846g12/24fc54ffffffa8f8cc268844ffffff208844ffffff208f4f2f8f0fffffffa8cf8f608f2f308f0f",
  "fffffff08f0fffffff2f8f4f228fff64cf4f2fff2f6fcfff208f0f248f0fffffff248f1g13/26af2f62aff",
  "f208f0fe08f0fa08144af888cg12/e08f24b08f04a888fcf191f5ffffffa08f44a280f4f5d555af88adfff",
  "fffa08006a48004ffffffaf8414ffffffa08004a68004e6ef66a0ff04e08f042089c5g12/aaeaaf608fa53",
  "08a852088f5f08885ffffff208fc52288f564ccc52f88ad6fcff52ff8f7ac888dffffff248c9fffffff208",
  "8852688856f8885208885ffffff2181ec2f80acg12/63fffe3182acfffffff180acffffff218fec77dffd6",
  "5c4ecff80fd6fc4fc3191bf65c4ecffffff65c4fcffffff2180ac2780ac6180ac3191bde18fac31915f7fd",
  "f5fffffffb9d9df719f7ff1ff5ff191fff1915g13/3391ff75d55f3f917fffffff3191ff7fd55fffffff35",
  "955fffffff31915f37915f71915f31f15ff19f5fa889ccaf88fcffffffa8c88ce88facb88afca888fcg12/",
  "a8ffccaa88fcecccccaf88adefccfca8888eac888cg18/a8888cfe888ce8888ceccccce88f8c2081446fc4",
  "44ffffffaaeaee62af663082443191f5f080ffffffff208f442280f464c4443f917d6fc4f420804f24804f",
  "ffffff248454ffffffa888cc37915f608044208ff4e4cf44ffffff6ff776ffffffecdddc64df747fd75477",
  "f7f7f4df54ffffff64df5466d5f464d5546fd57d6ff7f664d55664d554ffffff64d5f4ffffff64d554eedd",
  "dc64d55f64d554e4df5f30c1453fe227ffffffb8c88d70cf2574c64530c0f5f0c005ffffff30cf45ffffff",
  "74cff5bfc8ad7fc4f530c00734c005ffffff35d515ffffffb8f88d3fe22770c00f30f005f0ff05g144/a88",
  "9cc2f800fffffffa8c88c608f24308204a88ffff08004g12/aa88fc64c4442f802d6fc4f42080f624800ff",
  "fffff248414ffffff20800426f0f4608004f4c444ffffff208146af888effffffa8c88e62af263082066fc",
  "4f6f080f6ffffff208f462280f664c4462f802fffffff22a226248006ffffff248416fffffff08006fffff",
  "f608006ffffffef8f062191446fd444ffffffabfafe619f2f75d64423b2f6f19004ffffffa99fccf7d4f47",
  "5d5552f902d6fd4f4219006ad988cffffff25f414ffffff2f900427900461f004219004e19f043193f5g12",
  "/b9dbfd719ff5b99bfdb99bfdf5d7f5ffffff319ff5ffffff75d7f53f93fd7fd7ff319ff73593f5ffffffb",
  "d9ffdffffff3193f5379fff7193f53193fff19ff520814faf888fffffffa8c8ff608fff30820f20f0fff08",
  "00g13/228fff64c44f3f913f6fc4ff20800g13/24841fffffff208f0f26800f62a22fffffffe08f0fa081c",
  "4af8084ffffffafc88ce08fa4f6e6e6a080f4f6efe6ffffffa08fc4b391f5e4c4c4af80adefc4f4a08086f",
  "480f4fffffff48494ffffffa08084a68f84e08084a08084e08f8f2081442f8004ffffffa8c88c64cf64b88",
  "a8c2080f4f08f04ffffff22af662280f464c444af88ad6fc4f431911764cf44ffffff248414ffffff20800",
  "4268004608004ffffffe08ff4f081442f810fffffffa8c98ce88fac32a3262f81f4f08104ffffff319f553",
  "391f566e7662f812dffffff208106248f04ffffff359515ffffff208104268104608104208104ffffff339",
  "1553f9115g12/7f9f35339315fffffff3b337ffffffbb9fdd33b3f777d555bf99bd7ff7f7339117f79115f",
  "ffffff795f5ffffff339115bf999d739115339f15f39f15ffd55fff800g14/19f3ff0820ff2a2fff0800ff",
  "ffffff0ff4ffffffff4c44fff99bfffffffff800ff4800ffffffff4841ffffffff0800ff6800ff080fff08",
  "00ff08f0f22a3e66fe6e6ffffffaaeaae62afa63fa2a622a2fff2a2a6ffffff22afeff2a2f666efe62fa2a",
  "f6fe6f622a2a626a2a6ffffff26afb6ffffff22a2a666e6e6eaaafe22a2a6e2afa6ff8144ff8044fffffff",
  "fc8fcff8f64ffc6ffff80f4g14/8f44ff80f4ffc444ff917dffffffff80f6ff8044ffffffff8f54fffffff",
  "f8044ff8044ff8044ff8044ff8f443191553f9115ffffffb9d9fdffffff319f1531f1f5g12/75df553391f",
  "575d5553f913dffddfdffffff3591f5ffffff75d5f5ffffff31911537911571911531911fff9f152081442",
  "f8004ffffffa8c88c608f2430820420f0f4f08004ffffff208f442faff664f4442fa22fffffff20800g13/",
  "248f14ffffffa8888cf68004608004208004e2af26218144afaaaeffffffabeaae719f353193152180f4f1",
  "8004fffffff18ff423a2f667e6662f8f2d6fc4f4218006f58004ffffff359515ffffff218f0427800f6180",
  "042f8004e18f042081442f800fffffffa8c88c608f2430f2042080f4f88f8cffffffa88fccf280ff66e666",
  "2f802d6fc4f4a8888e248004ffffff359515ffffff22a22666f444719f15208004e08f043591552fb226ff",
  "ffffecdcccffffff3492042490f4f49004ffffff249f44f690f464d44faf98ad6fd4f4249006249f04ffff",
  "ff359515ffffff249004f69004ffffff64df44ef9f0475f1556ff104ffffffecf98cffffff74f30464f1f4",
  "f4f104ffffff66ff6feef9fc75f5556ff12d6ff5f4f4f10f64f104ffffff66f736ffffff64f104ffffff64",
  "f10464f104e6ff2621cf4c2fcf0cfffffff9c88c61cf2c31c20cfffffff1c00cfffffff1cf4c23c0fc65c4",
  "4cafc8adfffffff1c00e25cf0cg18/2fc00c67c44c61c0fcffffffe1cf0f"]

/-- Packed bitset 28 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask28 : Nat := sunMask% [
  "30f9446fcc44ffffffa8c8ccf09f64388a442888fcf088cfffffff2f8f442288f664ccc42f886f6fcff430",
  "8846g12/24fc54ffffffa8facc278944ffffff62a844ffffff60cf4f2faf0fffffffaecf8f688f2f328f0f",
  "fffffff08f0fffffff2f8f4f22cfff64cfcf2fff2f6fcfff608f0f248f0fffffff3c8f1g13/2eaf2f62aff",
  "f60af0fe08f0ff28144af998cg12/e08f24b18f04e888fcf191f5ffffffa28f65b280f4f5d755ef88edfff",
  "fffa08006a48024ffffffbf9414ffffffa08424a68104e6ef66a0ff04e08f043189c5g12/aaeaaf608fa57",
  "08a852088fff08885ffffff608fe52688f564ccc5af88af6fcff52ff8f7ac988dffffff248c9fffffff208",
  "88d6688856fc885208885ffffff2183ec2fc0acg12/63fffe3182aefffffff180acffffff618fec77dffd6",
  "5c5ecff80fd6fc4fc3193bf65c4ecffffff65c4feffffff2180ac2781ace180ac3191bde1bfac31955f7ff",
  "f5fffffffb9d9df719f7ff1ff5ff991fff1915g13/3391ff75d55f3f917fffffff3191ff7fd55fffffff35",
  "975fffffff31b15f37b15f71915f39f15ff59f5fe889ccaf88fdffffffa8e88ce98fbcb88afca889fcg12/",
  "a8ffccea88fcecdeccaf88adffdcfca8889ebc888cg18/aca88cfe889ce8ac8cedcecce88f8c2095446fc4",
  "44ffffffaaeaee62af6631826431d1f5f084ffffffff20af4422c0fc65c4543f917d6fc4fc20a05f24804f",
  "ffffff248454ffffffa8a8cc37915f62a04420cff4fccf44ffffff6ff77effffffecddde64df747fd75477",
  "f7fff4df54ffffff64ff5466d5f474d5546fd57d6ff7f665dd5664d574ffffff74f5f4ffffff64d5d4effd",
  "fc64d55f64d554e4df5ff0c1453fe3afffffffb8ca8d71cf2574c64730e0f5f1c005ffffff34cf65ffffff",
  "74dff5bfc8bd7fc4f530c01734c105ffffff35d515ffffffbaf88d3fea2f70c80f70f205f0ff05g144/a88",
  "9cc2f800fffffffa9c8ac608f24308204b88ffff0c804g12/aa88fc64e44c2f806d6fc4f42080f624800ff",
  "fffff24c654ffffff20800426f0f4748005f4c444ffffff248946ff888effffffa8c98e62af273192276fc",
  "4f6f580f6ffffff209f462281f664c4463f802fffffff22a226248006ffffff248416fffffff0a006fffff",
  "f608007ffffffef8f062191446fd464ffffffabfaff619f2f75de4423b2f6f39004ffffffa99fccf7d4f67",
  "5d5552f922d6fd4f421d006ad988cffffff25f414ffffff2f900427b40469f004219304e19f043193f5g12",
  "/bbfbfd719ff5b99bfdbb9bfdf5d7f5ffffff319ff5ffffff75f7f53f93ff7fd7ff319ff735d3f5ffffffb",
  "d9ffdffffff3593fdbf9fff7193f57193fff19ff520815faf888ffffffffac8ff608fff33820f20f0fff08",
  "00g13/22afff66e44f3f913f6fc4ff20802g13/64841fffffff288f0f36828f62a22fffffffe0af0fa881c",
  "4af8084ffffffafe88ce08fa4f7eee6a080f4f6efe7ffffffe18fc4b391f5f4c6c4af80adefd4f4b08886f",
  "480f4fffffff484d4ffffffa88084a68fa6e28084a180c4e08faf3081442f8005ffffffa8c88c64cf64b88",
  "a8c20c0f4f0cf94ffffff22af662280f466c664af88ad6fc4f431911774cf44ffffff249414ffffff20812",
  "43e8004608004ffffffe08ff4f1c1442f810fffffffacc98ce88fec32bb262f81f4f08124ffffff319f553",
  "3d1f566e7662fa92dffffff208106248f04ffffff359515ffffff22894426810460a146208104ffffff33d",
  "155ff9115g12/7f9f35339315fffffff3b337ffffffbb9fdd33b3f777d555bf99bf7ff7f7339397f79115f",
  "ffffff795f5ffffff379515bf999d739555339f15f39f15ffd55fff800g14/19f3ff1860ff2a2fff0c00ff",
  "ffffff0ff4ffffffff4c44fff99bfffffffff802ff4800ffffffff4841ffffffff0800ff6810ff08cfff08",
  "2aff09f8f22a3e66fe6e6ffffffabeaae62efa67fa2a622e2fff6a2a6ffffff2aafeff2b2fe66ffe62fa2e",
  "f6fe6f626a2a626e6a6ffffff2eafb6ffffff26a2a666e6e6eaaafe22a2a6e2afa6ff81c4ff8244fffffff",
  "fccfcff8f64ffc6ffff80f4g14/8f44ff90f6ffe44eff917dffffffffc8f6ff8064ffffffff8f56fffffff",
  "f8044ff8444ff804cffa044ffcf443191d53f9315ffffffb9d9fdffffff319f1531f1fdg12/75dfd53391f",
  "57dd5553f913fffddfdffffff3591f7ffffff75d5f5ffffffb1911d37919571915531931fff9f952081442",
  "f8004ffffffa8c88c608f2430864420f0f4f18214ffffff208f662faff674f4443fa22fffffff60805g13/",
  "248f94ffffffa8a8ccf6818460c00420c004e2af26218154afaaaeffffffabeaaef1df357193152184f4f1",
  "8004fffffff38ff423b6f667f6662f9f2d6fe5f4298006f5c004ffffff3dd515ffffff218f0427804fe190",
  "05afc004e18f4422a1442f800fffffffb8c88c658f2430f20420c0f4f8af8cffffffa8cfccf280ff66e666",
  "2f803f6fc5fca8888f2c8024ffffff359535ffffffa2a26e66f454719f35288004f08f043591552fb226ff",
  "fffffcddccffffff7492042490f4f49004ffffff24bf65f690f464d44faf98ad6fd4f464b086249f04ffff",
  "ff759515ffffff249004f6b204ffffffe4df44ef9f4475f1756ff384ffffffecf9acffffff74f30464f1f4",
  "f4f304ffffff66ff6feef9fe75f5556ff12d6ff5f4f4f51f64f106ffffff66f7b6ffffffe4f104ffffff64",
  "f14d64f30ce6ff2625cf5c2fcf4cfffffff9c89c61cf6c71c62cfffffff1c00cfffffff1cf4c27c0fc75c4",
  "4cafc8adfffffff1c00e2dcf0cg18/2fc00c67c44c71c0fcfffffff1cf0f"]

/-- Packed bitset 29 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask29 : Nat := sunMask% [
  "g21/efdg21/bg13/5fffffffffef5fffeg11/bf7g35/7g186/eg22/dffffffbffff5g10/d7effffdffffff",
  "bfffd7g28/bfeffff7g39/eg37/5fffeffffffd5fffeg13/7g35/7ffffddg66/7g11/6fffefffffff6ffeg",
  "36/efffffffefffbg11/bg163/effeefeg29/bfffdffffafffffecdg12/bffbg38/effffdfffeeg31/eg11",
  "/7ffff7g12/bffff5bg10/57ffffdffffff3g47/3ffff7fffff7g22/dfeg11/7fffffffffdg11/ddffffff",
  "fff7d5effffdg10/d7g17/5g18/efffdf7ff7f7g27/eg14/7ffff7fffa3fffffff3fff77g11/7ffffff7ff",
  "6f77ff777g16/37g10/eg23/37g166/edefffeg16/bbdg18/6ff6edfff6fd7ffeff3ff3g19/dg10/0g11/d",
  "dfff66g31/eg20/eg23/7ff7ff6ffffffff7g95/7ffff7g16/ddffffff7fff57ffffff7ffff7ffffd7g16/",
  "35g10/3fffff77ffff9dfffb37ffff37g23/dg47/57ff7ff7ff7ff7ffff7g17/dg24/7ff7fffffff5g24/e",
  "g21/0g19/efffff7fffffefffff3fff7g17/7g11/0fffffffefffbg31/effefdefffeg29/ddfffbfffff6f",
  "ffff7fffff7f7bffbd7g17/7g10/9ffffff7ffffffbff6efffffbg24/dg12/7ffff7g21/eff6ffefffffff",
  "f6ffff77ff7f7g33/6fffffffdg34/edffffeg17/7dg10/75g11/7g16/77g28/efffff77g10/67g51/bfff",
  "fffffbfffddffffff7fff75ffffff7ffff73ff3d7g28/7g11/dfffff77ffff55g45/ag23/eg17/3g35/7g1",
  "1/2g26/effeeg23/afffffffbg20/efffffeffbffbg18/bg25/bffeafffffbg29/eg34/efffffeeffff7g1",
  "3/7g17/7g10/effff6f7ffffdffff6efffffd7g54/7fffd7g10/d77g34/7g10/bffffff7ffffdf3ffb3fff",
  "ffb7g189/e7g19/6ff6ffefffffeffffffff77g17/3g11/bg11/bg179/ddg30/bffffffffaffffffdfeffe",
  "fdeg39/dffffeg19/dg18/eg22/7fffffdffffff7g11/7ff7d56ff7fd6ff7f7fff7g19/7g23/dfff7g54/0",
  "g13/bffffffff77feg45/0g23/1f"]

/-- Packed bitset 30 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask30 : Nat := sunMask% [
  "g45/bg13/5fffffffffef5fffeg49/7g221/5g65/7g81/effffffdffffeg54/dg83/eg47/eg23/bg208/ef",
  "fffffcg64/eg49/7g30/7ffffdg54/3ffff7g30/eg34/dg11/5g54/eg58/7fffe7g24/7fffffffff7f7g27",
  "0/6ff6effff6fffffeg36/6g16/6g32/eg20/eg26/7g112/7g16/ddffffff7fff57g46/bg11/dfffffb7ff",
  "ffbg72/57ff7fffff7g50/7ff7fffffffdg46/0g19/eg51/0fffffffeg35/efffffefffeg29/dg22/7g36/",
  "dg16/6g31/dg17/7g81/7g42/efffffeg17/7dg10/77g11/7g46/efffff77g136/7g11/dg11/ddg45/ag23",
  "/eg53/7g239/7g49/7ffffdg71/dg11/df7g59/3ffbbfffffbg190/e7g71/bg191/ddg39/ag13/dg40/dg9",
  "4/7d5fff7fdfffff7g51/7g54/0g22/77g47/0g23/9f"]

/-- Packed bitset 31 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask31 : Nat := sunMask% [
  "g21/eg23/bg13/7g11/dg275/7g10/d7g53/7g39/eg37/7fffeg61/7fffffdg66/7g11/6fffeg47/efffff",
  "ffefffbg11/bg169/eg29/bffffffffaffffffcg60/dg53/7g29/7g60/3ffff7g28/dg13/7fffffffffdg2",
  "2/7d5g35/7g18/efffdf7ff7f7g27/eg23/e7g24/7fffffffff7f7g22/77g34/77g166/efeg45/eg47/eg4",
  "9/eg20/eg134/7ffff7g24/7fff57g34/75g10/bg11/9ffffff7ffff77g23/dg57/7g25/dg24/7ff7fffff",
  "ff5g46/0g19/eg51/0fffffffefffbg31/effefdefffeg52/7f7g23/7g10/dffffff7fffffffff7g31/dg1",
  "2/7ffff7g24/7g16/7g107/dg11/7g11/7g53/7g11/7g76/7dg46/7g23/5dg45/ag77/7g11/3g180/eg78/",
  "7g10/effff6f7ffffdg67/7ffff7g10/d7g35/7g17/7ffffff7fffffffffb7g190/7g19/6ff7g36/7g11/b",
  "g11/bg179/dg95/dffffeg61/7g24/7ff7d5g11/7g23/7g23/dfff7g54/0g22/77g47/0g23/1f"]

/-- Packed bitset 32 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask32 : Nat := sunMask% [
  "g21/efdg21/bg13/7fffffffffefdg15/bg37/7g221/7g10/d7g17/7g28/bffffff7g39/eg37/7fffeg61/",
  "7fffffdg66/7g11/6fffeg47/efffffffefffbg181/eg29/bffffffffafffffecdg12/bffbg43/dfffeg32",
  "/eg11/7ffff7g17/7g11/5g12/bg47/bg10/7g22/dg13/7fffffffffdg22/7d5g17/7g17/5g18/efffdg34",
  "/eg49/7fffffffff6f7fff777g16/77g10/eg23/37g166/efeg20/bbdg21/eedg12/bg22/dg10/cg11/ddf",
  "ffeeg31/eg155/7ffff7g24/7fff57g17/7g16/75g10/3g11/dg11/77g71/7fffffffff7ff7ffff7g53/7g",
  "24/eg21/0g19/eg17/3fff7g17/7g11/0fffffffefffbg31/effefdefffeg34/bg17/7f7bffbf7g17/7g10",
  "/9ffffff7ffffffbffeffffffbg24/dg17/7g24/7g16/77ff7f7g101/dg11/7g11/7g17/7g35/7g63/bfff",
  "fffffbg15/7g13/3ff3g30/7g23/5g46/bg41/3g35/7g11/ag180/eg34/efffffeeg18/7g17/7g10/effff",
  "6f7ffffdffffeefffffd7g59/7g10/d7g35/7g10/bg23/b7g190/7g19/6ff6g18/7g17/7g11/bg192/dg99",
  "/eg19/dg41/7fffffdg18/7ff7d5fffffffff7f7fff7g43/dg58/0g22/77g47/0g25/"]

/-- Packed bitset 33 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask33 : Nat := sunMask% [
  "g45/bg13/5fffffffffef5g15/bf7g35/7g221/7g29/7g35/7g77/5fffeffffffd5g17/7g35/7ffffddg82",
  "/eg47/eg11/bg175/efffeg31/bffffffffeffffffcdg12/bg41/effffdfffeg32/eg11/7g17/bffffdg11",
  "/dg12/3g81/dg13/7fffffffffdg11/ddfffffffff7d5g16/d7g40/dg54/7g29/7fffffffff7f7fff777g2",
  "21/deg22/dg18/7ff6edg46/4g11/ddfff67g31/eg44/7g14/7g95/7ffff7g16/ddffffff7fff57g11/7ff",
  "ffd7g28/bg11/dfffff77ffffbg24/dg47/5ffffff7ff7ff7ffff7g45/7fffffffdg24/eg21/0g19/eg11/",
  "efffff7fff7g29/0fffffffefffbg31/efffffefffeg29/dffffbfffff6g11/7ffbffbdg29/9g16/6fffff",
  "fbg24/dg12/7ffff7g21/effeg17/7ffff7g33/efffffffdg59/dg11/5g11/7g53/7g63/bffffffffbfffd",
  "g11/77g12/bffbdg29/7g11/dfffff7fffffdg46/bg23/eg17/bg47/ag241/7g35/7ffffdg11/dg59/d7g1",
  "0/d7g46/bg23/bg191/7g31/efffffffff7g29/bg191/ddg46/dfffffffeg39/dffffeg19/dg41/7fffffd",
  "g21/7d5g11/7g47/dfff7g54/0g22/77g47/0g23/9f"]

/-- Packed bitset 34 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask34 : Nat := sunMask% [
  "g21/afdg21/ag13/7fffffffffefdg15/ag35/bf7g190/e5g29/7g10/d5g16/e7fffff5g22/affffff7fff",
  "feg72/7g35/dg22/bffffff7ffffadg58/bfffffff7g11/6fffeg13/3fffbg29/efffffffefffafbfffbff",
  "fffbg169/effffdg24/bffffffffafffffecdfffffffffeffbffbfffffbg24/8ffffbbffffffdfffeg26/e",
  "fffff6g11/7ffff7g17/7bg10/5g12/eg35/bg11/bg10/7g22/dg13/7fffffffffdg16/5fffff5d5g18/7f",
  "f7fdg11/5g12/efffffeg38/ecdfffff5g15/c2dg23/5fffffffff6f7fff677fffff7g10/d5g10/8g23/15",
  "g165/beffffffdg15/aadg12/bffefffffecdg12/bffag18/ddg10/cg11/cdffffeg31/6g11/7ffffffff8",
  "g17/5g20/affaff3ff3g74/7g11/7ffff7fffffdg18/7ffd57g16/b7fffbfdg10/55g10/3g11/9dg11/7g2",
  "3/dfffff5g17/dg21/7g11/7ff7ffff73ff7f7g11/dg12/bg22/5g66/efffcg13/3fffbg17/dg11/9fbfff",
  "bfefffag31/effacdefffe7g33/1g17/7f7bffaa7fff3f5g10/d5g10/9faffff7ffffffbffeffffffbg23/",
  "ed6fff65ffffff7ffff7ffffbdffffff7fff77ffffff7ffe6g12/77ff3377g16/7g10/2ffffag19/5g23/d",
  "fffffdg17/dg11/7g11/7g17/7fffffdg29/7g42/7fff7g37/7ff57dg12/7ff7g19/dg10/5g23/5dg45/82",
  "g22/57g16/3fffff7g12/7g16/33g10/aag25/effeeg23/afffffffbg26/effbffbbfbg35/efffffbffaff",
  "ffffbg29/67g29/7fff6fffff6cg16/ef7fff7g12/57g10/effff7f7ffffcffffeefffff77g21/bg32/7ff",
  "ff7bff9fffff5d5g18/bff3g13/7g10/bfbff7f7ffffddg10/b5g24/6fff65g24/7fff7fffffff7ff5f5g1",
  "2/6fff7g18/7g10/effff3b7efffadg40/7g17/7g19/6ff6g18/7ffff3g12/7g11/bfeff67fefffbg179/e",
  "g22/d7dg10/77fff5ffeff66g10/7ff6ff6e7g16/77g10/6ffff67g11/effffff5g23/dg17/7ffff7dg18/",
  "7ff555fffffffff7f7fff7g30/5g12/dg11/7g63/4fffff4g74/"]

/-- Packed bitset 35 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask35 : Nat := sunMask% [
  "g21/eg23/bg13/7g11/dg15/bg259/7g10/d7g17/7g35/7g77/7g65/7fffffdg58/bfffffff7g11/6g17/3",
  "g41/efffbg11/bg169/eg29/bffffffffaffffffdg13/bffbg35/bbg55/7ffff7g29/7g48/bg11/bg33/dg",
  "13/7fffffffffdg22/7d5g35/5g18/eg38/eg23/efdg23/7fffffffff7f7fff677g17/5g10/dg23/55g312",
  "/eg20/eg38/effeg92/7ffff7g24/7fff57g17/7g16/75g10/7g11/9g12/7g23/dg57/7ff7ffff7g17/dg3",
  "5/5g66/efffdg13/3g33/dfbfffbfefffbg36/dg39/bg17/7f7bffbf7g17/dg10/dffffff7ffffffbfffff",
  "ffffbg24/dg12/7ffff7ffffbg19/7g16/77ff377g28/7ffffbg43/dg23/dg11/7g11/7g17/7g35/7g88/7",
  "dg12/7ff7g19/dg10/7g23/5dg45/ag23/7g17/3g35/3g11/bg26/effeg32/bg29/bffbg38/efffffbffbf",
  "fffffbg60/7fffeg25/7g17/7g15/7f7ffffdg72/7g10/d7g35/7g12/bffff7ffffdg11/b7g24/eg29/7ff",
  "f7fffffff7ff7f7g12/6fff7g35/b7eg83/6ff7g18/7g17/7g23/bg216/7fffffffff77g13/6ff6f7g33/6",
  "7g60/7fffffdg18/7ff7d5g11/7fff7g43/dg75/efffff7g74/"]

/-- Packed bitset 36 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask36 : Nat := sunMask% [
  "g21/afdg21/ag13/7g27/bg259/7g11/7g17/7g35/7g143/7fffffdg66/7g11/7g17/3g41/eg185/eg29/b",
  "g16/dg12/bffbg43/dg30/efffff6g11/7ffff7g18/bg10/7g48/bg11/bg47/7g32/7f5g35/5g18/eg40/d",
  "g47/7g11/7fffff7g17/5g201/bg62/bffbg80/6g20/eg38/effeg92/7ffff7g24/7ffff7g17/7g17/dg23",
  "/dg11/7g23/dg57/7fffffff7g17/dg35/5g84/3g35/bfffffeg38/bg41/bg17/7f7bffff7g17/dg24/bg3",
  "4/dg17/7g24/7g16/7fffbg19/7g15/bg19/5g71/7g17/7g35/7g42/7g46/dg12/7ff7g19/dg35/dg45/ag",
  "23/7g17/7g35/3g11/bg26/effeg32/bg29/bffbg38/efffffbffbg67/7g29/7g17/7g17/7g39/bg37/7bf",
  "fbfffff7f5g48/bff7f7fffffdg11/5g24/eg59/eg41/eg83/7g388/dg17/7g39/7f7fff7g43/dg11/7g69",
  "/7g74/"]

/-- Packed bitset 37 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask37 : Nat := sunMask% [
  "g45/ag13/7g27/ag35/bf7g431/7g330/eg29/bg32/bg35/bfffffffdg36/6g11/7ffff7g17/7bg82/7g36",
  "/7g26/7g43/5g12/efffffeg40/dg59/7fffff7g219/bg38/bg26/bg19/dg23/dg48/7ffffffff8g17/7g2",
  "3/eg92/7g52/7g17/7g35/7g81/7fffffff7g30/bg22/7g120/bfffffeg38/bg41/3g19/7g23/dg12/bg11",
  "/bg34/d6ffff5g11/7g12/7g28/7fffbg35/ag19/7g89/7g35/7g42/7g62/7g19/dg81/8g41/7g35/7g11/",
  "bg26/eg35/bg32/bg38/efffffbffbg67/7g29/7g17/7g17/7g17/7g21/bg37/7g60/bff7f7fffffdg11/7",
  "g24/eg98/bffeg137/efffffeg328/dg17/7g39/7f7g47/dg11/7g144/"]

/-- Packed bitset 38 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask38 : Nat := sunMask% [
  "g45/bg13/7g27/bg35/bf7g221/7g29/7fffff7g29/7g113/dg29/7fffffdg58/bfffffff7g29/3g41/eff",
  "fbg11/bg169/eg29/bffffffffag20/bffbfffffbg29/bbffffffdfffeg32/6g11/7ffff7g17/7bg82/7g2",
  "2/dg13/7fffffffffdg46/7fdg11/5g12/efffffeg38/eddg21/eg35/7f7fff677fffff7g11/5g34/15g16",
  "5/beg24/dg36/bffag19/dg22/ddffffeg31/6g11/7ffffffffeg41/eg92/7ffff7g47/7fffbg12/77g22/",
  "dg12/7g81/7ff7ffff77ff7g49/7g84/3g35/bfffbfefffbg34/bg41/bg19/7bffbf7fff3f5g11/dg24/bf",
  "ffffffffbg24/dg17/7g41/77ff3f77g32/ag67/dg11/7g29/7g35/7g42/7fff7g55/7ff7g19/dg34/5dg4",
  "5/a6g40/3fffff7g12/7g16/37g10/aeg25/efffeg23/bfffffffbg29/bffbffbg35/efffffbffaffffffb",
  "g29/6g30/7g29/7g17/7g17/7ffffdg11/77g21/bg32/7ffff7g30/bff3g26/bfffffffffddg10/b5g24/e",
  "fffeg25/7g29/7fff7g34/3f7eg45/7g17/7g41/7g17/7g23/bg179/eg36/7g24/7ffef7g16/77g15/e7g1",
  "1/effffffdg23/dg17/7ffff7dg33/7f7fff7g43/dg11/7g63/eg80/"]

/-- Packed bitset 39 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask39 : Nat := sunMask% [
  "g54/2g32/eg14/effffdg12/ag47/6g29/3fffff3g29/2g35/6g11/eg34/6g11/efffff7g17/eg23/6g17/",
  "eg17/6fffff6g11/6g29/5ffffff7g10/7g12/7ffff7g23/7fffffdg29/7fffffdg57/7ffffffffefffff7",
  "g26/7fffff4g26/aff7g14/eg44/dfffff7g14/3ff7g23/5fffffdffffffff7ff7g14/bff7ff7fffffbg32",
  "/efceffffcg11/eg12/affffefffefeg21/cfeg33/efefffffdfffeg44/7g17/effff63ff7feg15/7fffff",
  "fff6ff5ffffffff6ff7f4g15/7ff7ffffeg11/6g23/eg12/7g10/4ffffff6fffff7ff7f7g15/7fffffdfef",
  "ff5f5ffffff7ff7f4g12/effffe6g10/eeg26/efdfffff5fffffffffdfffff6f5g33/7f7fff6f7fffff5g2",
  "7/eg11/eg170/bffefffffffeg15/efcg12/bffefeg21/eg19/cg15/efefffffffffeg26/affffe7g11/6f",
  "fdfefffefeg15/7feg21/efe7ff7ffffffffeffffeg72/7ffff7fffff7ffffffbg10/7g15/7f7fffff7bff",
  "dg11/7f7g18/7ffff7g11/7g18/bg26/7f7ffffffbg26/7fffffff7fff7g26/bg22/7g24/6g35/7g26/4g1",
  "4/6g17/bfffff6g11/eg34/dg29/7fff7f7g17/7fffdfffff5f5g11/dg12/bg11/bg34/c6ffff4ffffffff",
  "fef6g12/7g26/7fffff7f77g11/7ff7f5g15/efeg17/7g18/ag10/cffffff6ffff6fff7f5ffffff3ffff73",
  "ff7f7g21/7f6bffffdg24/bffff66ffff6fffffeg30/7g29/bg32/7g17/7fdg12/bg10/dbg56/6g41/6fff",
  "ff4g11/7g17/7g11/eg26/affffefffffeffffffeffeg50/bffeffffffffeffffeg12/effffeffffffbffe",
  "fefffffeg41/6g17/6fffff6g23/6g17/6g17/6fffffcg11/6g18/bffffdg15/dg14/7ffff73ff7f7g24/b",
  "ff5g26/bfffff7ffff5g11/7g18/affffeeffffcg24/2ffff6g42/7ffff4g15/7f66ffffebffefeg35/7g1",
  "1/6fffff7g11/63ffff7g23/efffff7ffffff7ffff7g12/afffffeg11/effffeg167/cg15/cf6fffef4fff",
  "fffeffff7fffff6g21/ef6g12/7ffff7g15/eg14/effffeg23/dg15/df6fff7g19/eg15/7f7ffffffeffdf",
  "fffffff6ff7feg18/effffdfffffefffff6g63/eg59/6g20/"]

/-- Packed bitset 40 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask40 : Nat := sunMask% [
  "g87/eg80/6g29/7fffff7g29/7g82/7g59/7g35/7g107/7fffffdg29/7fffffdg72/7g32/7g110/3ff7g23",
  "/7g32/bg11/bg35/effffdg24/bffffffffeg23/eg43/dfffeg44/7g22/7bg29/7g52/7g36/7g23/7ff7g2",
  "9/7fdg11/5g12/efffffeg38/efdfffff5fffffffffdg43/7fff6f7fffff5g239/dg39/eg19/dg15/eg11/",
  "eg26/efffff7g11/7ffdg23/7g23/eff7ff7g86/7ffff7g47/7g17/7g35/7g89/7g53/7g24/6g35/7g59/b",
  "fffffeg80/7g19/7fffffffff7f5g11/dg12/bg11/bg34/d6ffff5g11/7g12/7g34/77g32/eg19/7g29/dg",
  "17/dg11/7g27/7f7g35/7g42/7g29/bg32/7g32/bg110/6fffff7g29/7g11/eg26/eg116/eg67/7g29/7g1",
  "7/7g17/7g17/7g23/dg30/7ffff7g30/bff7g26/bg10/dg11/7g24/eg29/7ffff7g63/7f7effffffffeg31",
  "9/dg15/dfffffffdg11/7g27/ef7g17/7g15/eg43/dg15/df7g41/7g47/dg11/7g144/"]

/-- Packed bitset 41 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask41 : Nat := sunMask% [
  "g87/eg19/dg60/6g35/3g65/7g11/eg178/7g95/7g78/7g26/7g32/aff7g14/eg50/7g14/3g26/7g32/bff",
  "fff7fffffbg35/eg62/eg43/dfffeg44/7g22/73g65/7g16/7g36/7g23/7g46/5g59/dg23/5g35/7fffff7",
  "g243/efdg12/bffeg23/eg19/dg15/eg38/eg26/eg41/eg92/7g10/7g59/7g18/7ffff7g11/7g81/7g38/b",
  "g47/eg35/7g59/bfffff6g11/eg112/dg12/bg11/bg35/6ffff5g11/7g45/7f7g33/eg19/7g45/7f7g39/7",
  "f7g35/7g125/dg81/6g41/6g35/7g11/eg26/eg113/bg70/7g29/7g17/7g17/7fffffdg11/7g59/7g60/bg",
  "10/5g11/7g24/eg101/eg137/efffffeg11/eg316/dg57/7g61/7g144/"]

/-- Packed bitset 42 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask42 : Nat := sunMask% [
  "g87/eg14/effffdg12/eg47/eg35/3g65/6g46/eg35/eg41/eg17/efffffeg41/7ffffff7g10/7g12/7fff",
  "f7g59/7g105/7g32/eff7g80/3g26/7g17/7g20/7g40/ceffffcg11/eg23/eg21/eg35/efefffffdfffeg4",
  "4/7g22/7g42/7ff7f4g15/7ff7g53/7g10/5g12/7g41/7ff7f5g18/7g38/efdfffff5g15/6g35/7f7fff6f",
  "7g33/eg11/eg173/efffffffeg15/efcg12/bffefeg21/eg19/cg15/efeg59/efffffeg17/eg36/effffeg",
  "72/7g10/7g17/7g15/7g23/7f7g23/7g93/7g149/eg163/dg60/6ffff4g11/6g47/7g12/7ffff5g15/efeg",
  "36/eg17/6ffff6fff7f7g12/bffff7g21/7f6g35/66ffff6g117/7fdg23/dg57/6g41/eg35/7g38/eg10/e",
  "g77/eg17/eg59/6g17/7fffff6g23/6g17/6g17/7fffffcg71/7bffff7g65/5g71/7g47/5g15/7f7g78/3g",
  "59/efffffeg202/6g17/7g27/ef6g12/7ffff7g15/eg43/dg57/7g20/7ff7g161/6g20/"]

/-- Packed bitset 43 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask43 : Nat := sunMask% [
  "g87/eg19/dg90/7g35/3g35/7g46/eg35/eg23/eg17/eg17/efffffeg41/7ffffff7g10/7g12/7ffff7g59",
  "/7g63/7ffffffffeg38/6g26/eff7g65/7g14/3g26/7g35/7ff7g38/efceffffcg11/eg12/ag10/eg21/ef",
  "eg41/dg48/7g22/6fffffeg24/7ff7g13/cg15/7ff7g53/7g10/5ffffff7fffff7ffff7g41/5g18/7g38/e",
  "fdfffff5g15/6g41/6f7fffff7g27/eg182/bg10/eg17/cg12/bffffeg41/cg54/afffff7g16/efffffeg1",
  "7/eg24/7ff7g13/eg72/7ffff7fffff7ffffffbg28/7ffffffbg16/7g23/7g57/7g122/eg62/eg163/dg60",
  "/6ffff4g11/6g12/7g34/7g33/efeg36/ag10/cffffff6ffff6fffff5g12/bffff7g24/bg34/66ffff6g66",
  "/bg134/6g41/efffff6g29/7g38/eg17/eg83/effffeg59/6g17/7fffff6g23/6g17/6g17/6fffffdg30/b",
  "g35/7ffff77ffff7g24/bff7g32/7ffff5g30/bg35/bg68/7g61/6fffff7g11/6g29/efffff7g11/7g18/e",
  "g202/6fffef4ffffffeffff7g27/ef6g17/7g15/eg43/dg243/7g20/"]

/-- Packed bitset 44 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask44 : Nat := sunMask% [
  "f3fbg33/deefff1dbg10/cffdg20/effff59bg15/dfffdfffffffffbffff8bfdg18/62ffeg20/cdf6g17/a",
  "fffffff7fdf5f72g22/759f5f6fff0g27/bfff62bg11/9f8ff2ff77g19/4cff7fffffffceffff3fff7ffff",
  "ffffcf77faag22/59f57ffffbfffffffff9fb7fffffffdaf3ff68f77ffef77g12/77ffeg13/eeeeeg13/6f",
  "eefff6efe7ffffff66efe576eef7g18/7ffff7effecdfffffffceg13/df66eef5efeeddg13/3f3efeff6g1",
  "4/eg18/1d7ffffffff6fcfeg21/eeffffffff7ff6effffffff5cg15/27c3ffe5cfbg13/33b7ff7g11/b9df",
  "df75df7ffffffffddffff1d35g13/37b7g20/3193ff7fff5ffffffff59g15/37b77f71bf5fffffffffdfdf",
  "eefbffaffaffffffffacfa9dedfffdfffffffcg16/aeffcffebag17/effbfbbffbffb9g26/e9affecbe9df",
  "fffffff9f9d73b7f7eff7g14/66ef6fffffff75d7fff0g10/22ef45baebg20/33b37f6ff34ffffffff59ff",
  "dfffffff9bbdf37937f62b755ffffffffcfcfffffff6g12/cdfdf6fdf7fffffff77f7fff5df5fffffff66f",
  "f557ff7f7g19/5ff577ff7fdfffffff5fff5fffffffdd7ffeffffd64d75fffffffffdfdff2efe7fff3ffff",
  "fffffeeabff7fff7fffffff6effff7e3fffffffffeefeg21/eef7f3f377ffff37fffffff7ff37fffffffbf",
  "aafffea7ff3ef7g11/ag145/aebbefbffbffffffffa9fbadecdfedfffffffcdffff8dbbdg36/b9dbffaffa",
  "8ffffffffcfffdfffffffbbeafaefafdfcdeddg12/66eff7fffeffffffffeccfff76eff7ffffffefcef7f5",
  "c7f7g12/7fe7f7g18/7ff7f76ff6f7fffffff4cff7ffffffffe6g26/33b3777ff7g14/7dff7fffffff77f7",
  "f7f3d3f5ffffffbbdfddg23/7f3dfd7bffb9dfffffff5ff35ffffffffb33f37b7777df757ffffffff9f9df",
  "3f7f7g13/bfffdf5dg11/dffff5d7f7g37/19ff7g13/ddffdffffffff97ffff9fffff97g13/dffffffaffa",
  "fffffffffbeaff65efffffffffe5f7fff1ff0g13/33ag17/efff35bb7g14/58f3ffffffffbff0f3f8fff63",
  "a23fffffffffaf8faaa3e7ag11/affafdecefeffffffffdg16/efefcdb3b3f7g17/7b1bbd7fff2f5ffffff",
  "f4aff5ffffffffaf8fafaff7f2a29dffffffffafaff3bbf76g12/8dffd6efff5fffffff7fef7f4dfffffff",
  "ff62fff776fef7g18/759bf77ffff5g19/ddfff7e9ef5e19afdffffffff9ffdf3f7772ffbffffffffadfb8",
  "ffdffedg13/5f765ffffff33ff55b3f3f7g24/afff27g22/4f37fb7565f357g12/77f777fff3g14/7fff77",
  "g13/3f337ffffffbbffdff3f3f7g18/33f3d7fff757g21/73fbfffff73f7dg11/dffff77ffffbg28/e7fff",
  "0c35ffffffffaffdg27/b37ffff2fffffffff48f7fffffffffe6ffffa37g15/9fff22a3efeff6ffffffffe",
  "bffaf77g10/66e6fff6efafffffff2aefeffabg17/eeff37b3ff6ffeeg25/67e7g16/afafffe7e7fff6g16",
  "/cf67ffffffffc6f7g17/7fff6f7g20/dff7fff6g10/cff7ffffffffeeefffc677ffc65fffffffffcfcfbb",
  "ffff7ff7ffffffffb9fbfdg30/77ffd577f7f7g24/bff3f7g11/5fffffffdf33fbffbfd71f355g10/9dg14",
  "4/33b37faffag15/5ff75ffffff75d6f7f1db15fffffff3cff5g20/eff7fddfdffff21dfffffffddf35fff",
  "ffff9cf8f37b37ff1bbd5ffffffffefeg151/effefffffffffcdfddg13/cdg15/eeg25/eg12/ddfffffffd",
  "dg10/ddedffefeg16/dffd77fbf77g12/dfbfdg13/5f7f7f7f39dffffff77fffffffbg19/7fffffffff39f",
  "fffffff7ffbffffffffdffdffffffffdfffdg10/bff7ff7g14/deg25/0g15/ebg30/0g21/e30ff7e77ff3f",
  "3g10/ef8f"]

/-- Packed bitset 45 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask45 : Nat := sunMask% [
  "f3fbg33/deefff1dbg10/cffdg20/effff59bg15/5fffdfffffffffbffff8bfdg18/62ff6g20/cdf6g17/a",
  "fffffff7fdf5f72g22/759f5f6fff0g27/bfff62bg11/9f8ff2ff77g19/4cff7fffffffceffff3fff7ffff",
  "ffffcf77f2ag22/59f57ffffbfffffffff9f37fffffffdaf3ff68f77ffef77g12/77ffeg13/eeeeeg13/6f",
  "eefff6efe7ffffff66efe576eef7g18/7ffff7effecdfffffff4eg13/df66eef5efeeddg13/3f3efeff6g1",
  "4/eg18/1d7ffffffff6fcfeg21/eeffffffff7ff6effffffff5cg15/27c3ffe5cfbg13/33b7ff7g11/b9df",
  "df75df7ffffffffddffff1d35g13/37b7g20/3193ff7ff75ffffffff59g15/37b77f71bf5fffffffffdfdf",
  "eefbffaffaffffffffacfa9dedfffdfffffffcg16/aeffcffebag17/effbfbbffbffb9g26/e9affecbe9df",
  "fffffff9f9d73b7f7eff7g14/66ef6fffffff75d7fff0g10/22ef45baebg20/33b37f6ff34ffffffff59ff",
  "dfffffff9bbdf37937f62b755ffffffffcfcfffffff6g12/cdfdf6fdf7fffffff77f7fff5df5fffffff66f",
  "f557ff7f7g19/5ff577ff7fdfffffff5fff5fffffffdd7ffeffffd64d75fffffffffdfdff2ef67fff3ffff",
  "fffffeeabff7fff7fffffff6effff7e3fffffffffeefeg21/eef7f3f377ffff37fffffff7ff37fffffffbf",
  "aafffea7ff3ef7g11/ag145/aebbefbffbffffffffa9fbadecdfedfffffffcdffff8dbbdg36/b9dbffaffa",
  "8ffffffffcfffdfffffffbbeafaefafdfcdeddg12/66eff7fffeffffffffeccfff76eff7ffffff6fc6f7f5",
  "c7f7g12/7fe7f7g18/7ff7f76ff6f7fffffff4cff7ffffffffe6g26/33b3777ff7g14/75ff7fffffff77f7",
  "f7f3d3f5ffffffbbdfddg23/7f3df57bffb9dfffffff5ff35ffffffffb33f37b7777df757ffffffff9f9df",
  "3f7f7g13/bfffdf5dg11/dffff5d7f7g37/19ff7g13/ddffdffffffff97ffff9fffff97g13/dffffffaffa",
  "fffffffffbeaff65efffffffffe5f7fff1ff0g13/33ag17/efff35b37g14/58f3ffffffffbff0f3f8fff63",
  "a23fffffffffaf8faaa3e7ag11/affafdecefeffffffffdg16/efefcdb3b3f7g17/7b1bbd7fff2f5ffffff",
  "f4aff5ffffffffaf8fafaff7f2a29dffffffffafaff3bbf76g12/8dffd66fff5fffffff7fef7f4dfffffff",
  "ff62fff776fef7g18/759bf77ffff5g19/ddfff7e9ef5619afdffffffff9ffdf3f7772ff3ffffffffadfb8",
  "ffdffedg13/5f765ffffff33ff5533f3f7g24/afff27g22/4f37f37565f357g12/77f777fff3g14/7fff77",
  "g13/3f337ffffffbbffdff3f3f7g18/33f3d7fff757g21/73fbfffff73f7dg11/dffff77ffffbg28/e7fff",
  "0c35ffffffffaffdg27/b37ffff2fffffffff48f7fffffffffe6ffffa37g15/9fff22a3efeff6ffffffffe",
  "bffaf77g10/66e6fff6efafffffff2aefeff2bg17/eeff37b3ff6ff6eg25/67e7g16/afafffe7e7fff6g16",
  "/cf67ffffffffc6f7g17/7fff6f7g20/dff7fff6g10/cff7ffffffffeeefffc677ffc65fffffffffcfcfbb",
  "ffff7ff7ffffffffb9fbfdg30/77ffd577f7f7g24/3ff3f7g11/5fffffffdf33fbffbfd71f355g10/9dg14",
  "4/33b37faffag15/5ff75ffffff75d6f7f1d315fffffff3cff5g20/eff7fddfdffff21dfffffffddf35fff",
  "ffff9cf0f37b37ff1b3d5ffffffffefeg151/effefffffffffcdfddg13/cdg15/eeg25/eg12/ddfffffffd",
  "dg10/ddedffefeg16/dffd77f3f77g12/dfbfdg13/5f7f7f7f39dffffff77fffffffbg19/7ffffff7ff39f",
  "fffffff7ffbffffffffdffdffffffffdfffdg10/bff7ff7g14/deg25/0g15/ebg30/0g21/e30ff7e77ff3f",
  "3g10/ef8f"]

/-- Packed bitset 46 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask46 : Nat := sunMask% [
  "g39/efffffbg13/dg27/bg29/bfffffffdg209/7g10/77g28/77g28/7fffff77g57/eg18/e5fffef7g23/7",
  "g33/ef5ffffddg70/eg31/7ffeg72/dg22/75g13/7g23/7ff7ff7fff5g35/dg31/affebfeg29/affffffff",
  "eg20/bfffffbg39/ddg10/9dg24/eg11/7ff7g14/affffdbffbg20/3ff3ff6ffbg23/bfffff7g42/dg13/7",
  "ff7ffffffdg11/dd7ff7g24/d77ffffdg29/dffffdg34/ebg22/3g12/eg22/ef7fff377ffff37g21/eg24/",
  "bg163/afffadefffeg16/bbdg36/bfffffaffa8g22/ebg11/ddg48/effeg20/7ff7g20/7fffffeg26/eg62",
  "/7ffff7g16/ddg23/7ffffd7fffbbdg21/b3fffff77ffffdg11/9dg23/dg119/dg24/eg11/efffffffff0g",
  "37/bffb7g29/0fffffffeffabg11/bg168/dg15/ef7g21/ef7g23/7fffff5g27/efdfffefdg11/dg18/aff",
  "f8g23/7dffffff3fff55g30/afff27g22/efffff75g63/33fffffffbfffdffff7g20/bffbdfffffdg23/7g",
  "11/dg11/dg46/bg41/bg29/eg332/bffffdg34/d57ffff7g24/bffbg23/bbffffffdg16/bdg189/b37g45/",
  "a3g23/bg10/bg180/ddg30/eg26/eg35/edffffeg19/dg45/7fdffffff7g28/7g47/dg58/0g16/bg30/ag2",
  "2/b0g10/bg12/9f"]

/-- Packed bitset 47 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask47 : Nat := sunMask% [
  "g317/7g28/77g28/d7g28/3fffff77g107/7fffffdg29/7fffffdg66/6fffeg34/6g26/aff7ffefffbg35/",
  "df7fff7g17/5g13/7ff7g20/7ff7ff7g32/77fffffdg11/dg25/effffdg24/afffeffffeg20/bg45/ddg36",
  "/6g11/7g17/effff7bg23/bfffff6g16/dg58/df6g11/7fffffffffdfffffffefffff7ff7g24/df7ff7fdg",
  "11/5g12/efffffefffdg34/efffffff7g51/ef7fff777fffff7g10/77g10/ag23/ag163/efffefeffffdg1",
  "6/bdg36/bg22/dg10/effffeffffffddg36/7g38/7g104/7g11/7ffff7g41/7ffffd7g16/77g10/3g11/dg",
  "102/7g75/eff6g21/0g37/3fff7g17/7g11/0fbfffffefffbg11/cg25/efffeg25/efffeffff7g19/7bfff",
  "dffff7f5g11/dg10/9g23/bg24/d6ffff5g11/7g42/7ffff77g32/eg49/dg17/dg11/7g65/7g42/7fff7g2",
  "5/bg29/3ff7dg29/7fbg21/dg47/7g40/7fffff6g12/7g16/77g37/efffeg23/afffffffafffeg22/effbf",
  "fffffffeg26/eg21/ag29/6g30/7fff6g25/7fff6g13/7g10/effff6f7ffffdg11/cg24/dg35/77ff7g26/",
  "bff7g13/7g10/bfbfffffffffddg10/bdg172/77g11/7ffff7g46/6g12/77g10/bg192/dg30/eg26/eg41/",
  "eg19/dg23/dg17/7g12/7g28/7g34/dg12/dg58/0g71/0g25/"]

/-- Packed bitset 48 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask48 : Nat := sunMask% [
  "g39/eg67/dg64/6g17/afffffff7g33/7f7g35/7g46/7g17/7g70/7fffff77ffff77g30/effeg14/6ffeg1",
  "4/efffef7ffff7g24/effeg26/6ffef7ffffddg66/6fffeg34/6g26/6ff7g26/7g17/7fff7g16/75g13/3f",
  "f7g20/7ff7ff7g29/7ff77f7fff5g36/deffffdg24/afffeg25/bg45/9dg48/7g17/6fff6fbg29/6ff7g13",
  "/dg12/7ff7ff7fff7g19/7g17/7fff7fffffff7fffffffff5fffffff7fff7f7ff7f7g41/5g17/d7ff75g22",
  "/7g11/efffffff7g15/7g35/efffff777fffff7g22/bffffe7fffff7g175/bfffaffffffdg16/bdg36/bg2",
  "2/dg10/bg43/efffff7g65/7ff6g23/6g62/7ff7f7fffff7ffffffbg28/7fffff7bg26/7bf7ff7f7ffffd7",
  "g57/7g71/7g11/7g38/eg21/0g37/bfff7g29/0g10/73g19/bg47/efffeg48/dg12/eg46/dfffff5ffffff",
  "fffef7g47/7g33/efdfffffdg18/3g11/afffafffffedg16/75ffffff3fff77bff7f7g24/ag27/5ffffff5",
  "7ff777g21/7g14/7fff7g16/73fffffffbg29/3ff7g30/bg10/7g60/7g46/eg12/7g10/effffff7g37/eff",
  "fag13/effeffffffbg34/eg11/eg26/eg32/6g18/6g34/6g29/6g23/eeffff67fffffdg19/7ff7ffffffff",
  "bg35/7ffff77ff7f7g24/bff7g13/7fffffffff73ffffffdg168/bg21/77fffffffff6f7ffff57g11/7g46",
  "/77g10/dg11/dg166/eg13/dg30/eg26/eg41/eg26/7g16/dg15/7fffff7g37/7g34/dg12/dg58/0g71/0f",
  "fff77g19/"]

/-- Packed bitset 49 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask49 : Nat := sunMask% [
  "g37/dfeg45/5g39/dg43/cff6g25/7fff7f7ag23/5ff5f7g35/73g41/cfff7fffffffcfffffffff7g10/7f",
  "fag53/dff7fffff77ffff77g51/effffffe7g10/e7fefef7g59/7ffffddg21/eg48/eg34/6eg25/7ffffff",
  "5g40/75ff7ffffffffdfffffff77g13/77f7g20/77f7ff7g29/7ff77f7fff5g31/acffbfedfffdfffffffe",
  "g16/afffeffeg22/bfffffffffdg32/dff9dg48/7df7g14/6fff7g31/6ff75g20/dffdffff77f7ff7g33/d",
  "ffff7fff7fffffff77ffffffff5fffffff77ff777ff7f7g19/5ff57fff7fdg29/d75f75g34/ebg35/eg22/",
  "efffbffffffffbg20/bfeag187/afffaffffffdfffffffeffffffffbdg36/bbffffafff8g20/bffbg34/ef",
  "fffffffecffff76fff7ffffffeffefffffff7g15/7g20/7fffff7ff6f7g21/6g50/7g12/7fff7fffff5fff",
  "ffffbg27/7f3ffd7bfff9g23/bf7ffff7fdffd7g162/bffeg14/edg11/df7ffffff0g13/bbg22/bdff7g26",
  "/bff0ffffffffbf73g176/8fffffefff5fffffff7fef7g21/ef7g19/5fff7g25/dfffffffef5f9fffdg30/",
  "afffaffdffedg16/65ffffff33ff77b3fff7g24/afff27g22/ef7ffffdg42/7fff7g16/73fffffffbbffff",
  "f3f7g20/bfffdg29/bffffffff7ffdg59/7ffffffffag32/7g28/eg44/ebffaf77g10/66ffffffffafffff",
  "ffeaffeffbg19/eff7fffffeffeeg25/6g185/bdg70/bg24/dffbffffffdg168/bg18/5ff75ffffff7df6f",
  "fffff55fffffff3fff7g23/7ffffdffff63g20/dff8ffffffff1ffd5g165/efffffffffcg17/cg16/eg26/",
  "eg41/eg39/dg25/7dfffffff77g27/7fffffffff7dg20/dffdffffffffdfffdg31/dg26/0g47/2g23/0fff",
  "f77g19/"]

/-- Packed bitset 50 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask50 : Nat := sunMask% [
  "3f6f800f7f823g16/60f4f888fcfadff7f9aafeffa6f6fb30f4f9g12/00f4f8aafefa22fffe11fdff44f5f",
  "c31ffff88f5ff57f5fd08f4f864f4fdffffff20ff03f2fff201fcf20cfc22f4ff4620fc5a02fcf2cffe8f2",
  "2fe226ffe66g18/11fd1f22fe6222ff2600fe8f44fc4691ff1ffffffff4fce648fc12f4fce7ffffff81f60",
  "29afdf881f5ff88f420c4fff4a0f418a8f4f2fff622a2fe22affeabb0f450ffffffaffeab88f440aefeeaa",
  "afefe80f40fd4f444b1ff1f88f44ff6f6668ff410c4f4c5ffffff00f68000f5f0ffffff28f42f55ff5561f",
  "4184ff4f2eff62322f6222ff6223ffff0ffffffaff63300f404ffffff22f62688f40f44f4f633ff7f18f40",
  "f66f6f628fc1445f4c5g12/4cf5f423f6f24cf4f444ffc420f41a10f4f2dfff4022f62222f62f30f4f1g12",
  "/00f62022ff62e7f66600fc0f55ff5511ff1f2af62f44f44408f4104ff4cdffffff11f71f11f7ff15f7ff9",
  "9f73f55ff5ffffffff1f7fffff71ff3ff3f3ff73f33f77fffffff3ff7bf11f71f73f7ff33f73f11f79ff5f",
  "75f1fff9f1fff1f77f77f19ff3f77f7ffffffff84f71f94f5f885f4f88cf438c5ff5ca4f6fc94f4faeff6f",
  "ae6f6feaff72fb4ff48ffffffbff73b8ef458a7fe6affffffc4f40fc4f44cffffff9df51fc4f4ce8efc18c",
  "4f6cfffffff70f66450f5f051f4f8g13/0f45850f4fbdfff44f2f66272f66ff8fcc8ffffff7ff673d0f440",
  "ffffff72fe6ff0f44f54f4f453ff5f59f55f54f6447af67g13/99ff9931f5f111f5f159f53155ff5dfffff",
  "f11fff7dfff15ffffff33ff33bff55fffffffbfffff51f51133fff7ffffff15f71f55f55599ffdf1ff5ff5",
  "5f57519f51555f5d7ffffff21f62013f5f101f4f00ff4f055fff521f43801f4ffcff621ffffff27f622f9f",
  "defffffff2ff62389fea823f672f3fe2621f62fffffff57ff7f0bf42f45f46409ff3f45f4e5fffffffff64",
  "4f0f5f8fff6f2f8f421f4ff46f4f41af0f4f2fff600f2f62ff2f622f1f571fffffffff62bf0f40ff2f6f2f",
  "2f72ff2f62ff4f444f1ff1ff9f51ff4f444f8f418f4f4cdg18/bbffff89ffafdcffccbbfd9988fdfacfff9",
  "8eaffaabaffaab8fdc8g10/ab88ff88aefffaabffafaaffafcdfdccddffdfaaffafccfdef89fd9fccfdcdf",
  "fffff05f602f4f5f221f4f228f46244ff46a8fcbaf0f4f2cfff4222f62222f62230ff42ffffff3ff73f00f",
  "502ffffff3af62644f4cf44f44657ff5f0ff40f6cf44619f553g12/11f7b311f7f333f7f359f5bf55ffd73",
  "1ff9b51f5f3dff79333f7b333f7bbf1f5f3ffffff3ff7b311f593ffffffb3f7bf1ff59fd5f7d711ffff19f",
  "5bf77f7f799fd9355ffd7ffffff91ff9991f5f9b3f5f999f5b9d5ffdfb9fddb93f5fbdff799f3f7bbb3f7b",
  "fb1f5d9ffffffbff7fbdff5ddf3f7fbffffffd1ff9fd5f7dd91ff9fddf5fff5f5df9ff599dff5ddffffff8",
  "8f60088fdfa89f4f0fff733ccff4fb9f55988f4ffefff00eaf6a2aaf6f2f8f441ffffffbfff3388f500aef",
  "662aafeae98f40fecf54499ff1f88ff0fccf44488ff1fedfccfffffff88ff8888fff8fbfefa8efca8ddffd",
  "decfcdc88fdfaffffffaaffeaaffeaab8ffd8ffffffbfffbf88ff8afbfffbfbfeaeaafeafccfcdcbbff9f8",
  "8ff8fccffcc99fd99ccfccdfffffff4fe00ffffff1ffdf14cfce44cff44a8fc9c00fcf2cffe0faafeaf33f",
  "f3b3ffc40ffffffaffeab00fc0832fe6222ff2620fcaf55fd5511ff1fccfe4f4cfc4409fc3044fcc5fffff",
  "f00f63f00f5f02df4f18ffca8ccffcc60f45841f4f2cfff4422f62222fe2231f551ffffff2ff6f302f410f",
  "fffff22f62622fe2f4fff4411ff1f0ff40f44fff63af63244f4c5ffffff55f75513f5f111f5f119f5f15ff",
  "f5531fd19ffffffdff711b3ff33b3f7fbf1f551g10/bb1ff55133f773ffffff99ffdffff57511ff1f99ff9",
  "f5df5d519f59155f5d5ffffff10f6028afffa23f7f2ffffff4fff4620f61a2ff7f2cff60222f662eefeee3",
  "0f642ffffff2fff2302f60223f66622f62601f61f44f74611ffff4ff64f44f746g24/d1fdfb4ffdfa48ff2",
  "a64ff4effffff40fdfacfff0a6aff2afffffff9fd5bffffff6fff2b40ff0f66ff6e62ffaf72ffaf44fdce5",
  "1ffffc8fd0f44fd4fffffff46fdffffffff21f78001f7f00ff5f08dfdaf4dff4fffffff09f7f2cff70023f",
  "7222ff763f1f5f2ffffffbfffab09f50023fff223f7f641f50f45f54411ff1f09f54f65f54409f550g12/1",
  "1f71144f7f411f5f108f422f4ff5460ff5801f4fafff622aafeaa22f62231f571fffffffff62300ff0062f",
  "6f2a3f62600fc0f4ff444ffffff08f52fccfccc08f410c4f4c5ffffff15f7999dfdfd15fff19df5f1fffff",
  "f35f519f5f5f3ffffff37f73bbfffbb35fd51ffffff3ff7f315f5f177f773bfff3715f55f55f55515ff1f1",
  "dfd1f55f555fdff3155f5d5ffffff21f60021f5f021f4f42ff722fdff4431f51929f4f6eff600e7f766a3f",
  "66671f440ffffff2ff66721f402abffea23f62631f53f7ff44733ff1ffff40ff5f54c2ff4d06ff6e7fffff",
  "f88fef8fcfdffaffefa88fcf8ccfffca8fcfc88fcfacffef8aafefag18/affefb88fcf8aefeffffffff88f",
  "cfffcfcfcb9ffff88fcfffcfcfccffcf8ecfcfdffffff1df7110cf5f4fdf4f00cf4204cfff4ecf45c8cf4f",
  "2fff6102ff6232ff6f23cff4fffffffaff6230cf40f6ef666fffffffcf40f4cf4461fff1f0cf40ffcf6c4f",
  "fffffccfccfffffff11f71111f7f11ff5f319f5f155ffd5ffffff11f5ffdff75f33ff3333f733b9fdd9fff",
  "fff3ff73311f711ffffffbbffbfffffff75f5dd1fff3f5df55fddfdff19f51155f5d5ffffff90f602b2fff",
  "29ff4f1d8f424d4fff4b0f418f0f4f2dfff00b2ffa3ffffffb8ffc8ffffffbff66390f400b2f662b2f6269",
  "0f40fd6f44493ff1f98fc0fd4f44499fd99d6f4c5ffffff"]

/-- Packed bitset 51 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask51 : Nat := sunMask% [
  "f6f800f5f823g16/20f4f888fcfadff7f9aafeff22f6fa30f4f8g12/00f4f8aafefa22fffe11f5ff44f4fc",
  "11ffff08f4ff55f5fd08f4f844f4fdffffff00fe02f2fff201fcf208fc22f4ff4620fc1a00fcf2cffe0f22",
  "fe2266fe66g18/11fd1f22fe6222fe2600fc0f44fc4611ff1ffffffff4fc4608fc12f4fcc7ffffff80f600",
  "88fdf881f4ff88f420c4fff4a0f41880f4f2eff622a2f622aafeaab0f440ffffffaffeab80f400aafeeaaa",
  "fefe80f40fc4f44491ff1f88f40fe6f6668ff410c4f4c5ffffff00f60000f5f0ffffff08f42f55ff5520f4",
  "180ff4f2eff62222f6222ff6223ffff0ffffff2ff62300f400ffffff22f62600f40f44f4f433ff3f08f40f",
  "66f6f608f41044f4c5g12/44f5f423f6f24cf4f444ff4420f41800f4f2cfff0022f62222f62f30f4f0g12/",
  "00f40022ff6266f66600f40f55ff5511ff1f2af62f44f44408f4104ff4c5ffffff11f71f11f7ff11f7ff19",
  "f73f55ff5ffffffff1f7ffdff71f33f73f33f73f33f77fffffff3ff73f11f71f33f77f33f73f11f71f55f7",
  "5f1fff1f1ff71f77f77f19f71f77f7ffffffff84f60f84f5f885f4f88cf428c4ff4ca4f4f884f4faeff6fa",
  "e6f6feaff62fb4ff48ffffffbff73b84f408a6f66affffff84f40fc4f44cffffff9df51fc4f44c8cf418c4",
  "f4cdffffff50f64050f5f051f4f0g12/70f45850f4f2dfff4072f66272f66ff8fcc8ffffff7ff66350f440",
  "ffffff72f66f50f44f54f4f451ff5f59f55f54f4447af67g13/99ff9911f5f111f5f119f53155ff55fffff",
  "f11fff3dff711ffffff33f7333ff55fffffffbfffbb11f51133f773ffffff11f51f55f55599ff9f1ff5ff5",
  "5f55519f51155f5d5ffffff01f62001f5f001f4f009f4f055ff7521f43801f4ffcff620ffffff23f622b9f",
  "cefffffff2ff62389fca823f662f3f62601f42fffffff55ff7f09f42f45f46409ff3f45f4e5fffffffff64",
  "4f0f5f0f3f6f2f8f420f4ff44f0f418f0f4f2fff600f2f62ff2f622f1f551fffffffff623f0f40ff2f6f2f",
  "2f62ff2f62ff4f444f1ff1ff9f51ff4f444f8f410f4f4c5g18/bbfffb88fdafccffccb9fd9988fdfacfff8",
  "8aaffaaaaffaab8fdc8ffffffafffab88fd88aaffeaaaffaeaaffafccfdccddffdfaaffafccfdcf88fd9fc",
  "cfdcdffffff00f602f0f5f201f4f208f42244ff46a8fc9af0f4f2cfff0222f62222f62230ff42ffffff3ff",
  "73f00f402ffffff22f62644f44f44f44655ff5f0ff40f44f44619f513g12/11f79311f5f333f7f319f5bf5",
  "5ffd731ff9b11f5f3dff79333f7b333f7b331f5d3ffffff3ff7b311f593ffffff33f7b71ff59f55f5d711f",
  "fff19f59f77f7f719f59355ffd7ffffff91f79991f5f991f5f999f5b9d5ffddb9fd9991f5fbdff799b3f7b",
  "bb3f7bbb1f5d9ffffffbff7bbdff5ddb3f7fbffffff91ff9fd5f5dd91ff9fddf5dfd5f5dd9ff599dff5ddf",
  "fffff88f60088fdf889f4f0bbf733ccff4fb9f51988f4ffcff600aaf622aaf6f2b8f440ffffffbff73388f",
  "400aaf662aafeae88f40fccf44499ff1f88ff0fccf44488ff1fccfccdffffff88fe8888fdf8abfefa88fca",
  "8ddffddecfcdc88fcfaffffffaafeaaaffeaab8ffc8ffffffbfffbb88ff88bbfffbaafeaeaafeafccfccc9",
  "9ff9f88ff8fccffcc99fd99ccfccdfffffff0fe00ffffff1ffdf14cfc6444ff44a8fc9800fcf2cffe0faaf",
  "eaf33ff333ffc40ffffffaffeab00fc0022fe6222fe2600fc0f55fd5511ff1f4cfc4f44fc4408fc1044fcc",
  "5ffffff00f60f00f5f001f4f08ffca8ccffcc20f41800f4f2cfff4422f62222f62231f551ffffff2ff6f30",
  "0f400ffffff22f62622f62f4fff4411ff1f0ff40f44fff42af63244f4c5ffffff55f75511f5f111f5f119f",
  "5f155ff5531f519ffffffdff71133f73333f73331f551ffffffbfffbb1ff51133f773ffffff99fd9f5ff55",
  "511ff1f99fd9f55f55519f51155f5d5ffffff00f60288fffa23f6f2ffffff4fff4620f61a0ff6f2cff6022",
  "2f622eefeee30f642ffffff2fff2300f60222f66222f62600f60f44f64611ffff4ff64f44f646g24/51fdf",
  "b4ffdfa48fd2a44ff4effffff40fdfacfff0a62ff2affffff71fd5bffffff6fff2b40fd0f66ff6e62ff2e6",
  "2ff2f44fd4e51ffff48fd0f44fd4effffff44fdffffffff01f70001f5f00ff5f089fdaf45ff4fffffff01f",
  "5f2cff70023f7222ff72231f5f0ffffffafffab01f50023f7f223f7f601f50f45f54411ff1f09f50f45f54",
  "409f510g12/11f71144f5f411f5f108f420f4ff4420ff1800f4f2eff622aafeaa22f62231f551fffffffff",
  "62300ff0022f6f222f62600f40f4ff444ffffff08f40fccfccc08f41044f4c5ffffff15f7119dfdf915fff",
  "11df5f1ffffff35f519f5f5f3ffffff37f733bfffbb35f551ffffff3ff7f315f5f137f77337f73715f51f5",
  "5f55515ff1f1df51f55f555fdff1155f5d5ffffff21f60021f5f021f4f02bf62265ff4431f51921f4f2eff",
  "60067f66623f62231f440ffffff2ff62321f400abfeea23f62631f51f6ff44431ff1ffff40f65f4442ff41",
  "067f6e7ffffff88fef8ccfdffabfefa88fcf8ccfffca8fcf888fcfacffef8aafefag18/affefb88fcf8aaf",
  "effffffff88fcffccfcfc99ffff88fcffccfcfc8ffcf8ccfcfdffffff1df7110cf5f0fdf4f00cf4204cfff",
  "46cf45c0cf4f2cff6002ef6222ef6f23cff4fffffff2ff6230cf40f2ef662fffffffcf40f4cf4441dff1f0",
  "cf40ffcf444ffffffccfccdffffff11f71111f5f11ff5f119f5f155ff55ffffff11f5ffdff71f33f73333f",
  "733b9fdd9ffffff3ff73311f511ffffffbbffbfffffff55f5551fff1f5df55fddfddd19f51155f5d5fffff",
  "f90f600b2f7f29ff4f098f420d4fff4b0f41890f4f2dfff00b2ff22ffffffb8ffc8ffffffbff62390f400b",
  "2f662b2f62690f40fd4f44491ff1f98f40fd4f44499fd99d4f4c5ffffff"]

/-- Packed bitset 52 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask52 : Nat := sunMask% [
  "3f6f800f7f823g16/60f4f888fcfadff7f9aafeff26f6fb30f4f9g12/00f4f8aafefa22fffe11fdff44f5f",
  "c31ffff08f5ff57f5fd08f4f864f4fdffffff20ff03f2fff201fcf20cfc22f4ff4620fc5a02fcf2cffe8f2",
  "2fe226ffe66g18/11fd1f22fe6222ff2600fe8f44fc4611ff1ffffffff4fce648fc12f4fce7ffffff81f60",
  "29afdf881f5ff88f420c4fff4a0f418a0f4f2fff622a2fe22affeabb0f450ffffffaffeab88f440aefeeaa",
  "afefe80f40fd4f444b1ff1f88f44ff6f6668ff410c4f4c5ffffff00f68000f5f0ffffff28f42f55ff5561f",
  "4184ff4f2eff62322f6222ff6223ffff0ffffff2ff63300f404ffffff22f62608f40f44f4f633ff7f18f40",
  "f66f6f628fc1445f4c5g12/44f5f423f6f24cf4f444ffc420f41a10f4f2dfff4022f62222f62f30f4f1g12",
  "/00f62022ff6267f66600fc0f55ff5511ff1f2af62f44f44408f4104ff4cdffffff11f71f11f7ff15f7ff1",
  "9f73f55ff5ffffffff1f7fffff71ff3ff3f3ff73f33f77fffffff3ff7bf11f71f73f7ff33f73f11f79ff5f",
  "75f1fff9f1fff1f77f77f19ff3f77f7ffffffff84f71f94f5f885f4f88cf438c5ff5ca4f6fc94f4faeff6f",
  "ae6f6feaff72fb4ff48ffffffbff73b8ef458a7fe6affffffc4f40fc4f44cffffff9df51fc4f4ce8efc18c",
  "4f6cfffffff70f66450f5f051f4f8g13/0f45850f4fbdfff4472f66272f66ff8fcc8ffffff7ff67350f440",
  "ffffff72fe6ff0f44f54f4f453ff5f59f55f54f6447af67g13/99ff9931f5f111f5f159f53155ff5dfffff",
  "f11fff7dfff15ffffff33ff333ff55fffffffbfffff51f51133fff7ffffff15f71f55f55599ffdf1ff5ff5",
  "5f57519f51555f5d7ffffff21f62013f5f101f4f00ff4f055fff521f43801f4ffcff621ffffff27f622f9f",
  "defffffff2ff62389fea823f672f3fe2621f62fffffff57ff7f0bf42f45f46409ff3f45f4e5fffffffff64",
  "4f0f5f8fff6f2f8f421f4ff46f4f41af0f4f2fff600f2f62ff2f622f1f571fffffffff62bf0f40ff2f6f2f",
  "2f72ff2f62ff4f444f1ff1ff9f51ff4f444f8f418f4f4cdg18/bbffff89ffafdcffccbbfd9988fdfacfff9",
  "8eaffaabaffaab8fdc8g10/ab88ff88aefffaabffafaaffafcdfdccddffdfaaffafccfdef89fd9fccfdcdf",
  "fffff05f602f4f5f221f4f228f46244ff46a8fcbaf0f4f2cfff4222f62222f62230ff42ffffff3ff73f00f",
  "502ffffff3af62644f4cf44f44657ff5f0ff40f6cf44619f553g12/11f7b311f7f333f7f359f5bf55ffd73",
  "1ff9b51f5f3dff79333f7b333f7bbf1f5f3ffffff3ff7b311f593ffffff33f7bf1ff59f55f7d711ffff19f",
  "5bf77f7f719fd9355ffd7ffffff91ff9991f5f9b3f5f999f5b9d5ffdfb9fddb93f5fbdff799f3f7bbb3f7b",
  "fb1f5d9ffffffbff7fbdff5ddf3f7fbffffffd1ff9fd5f7dd91ff9fddf5fff5f5df9ff599dff5ddffffff8",
  "8f60088fdfa89f4f0fff733ccff4fb9f55988f4ffefff00eaf6a2aaf6f2f8f441ffffffbfff3388f500aef",
  "662aafeae98f40fecf54499ff1f88ff0fccf44488ff1fedfccfffffff88ff8888fff8fbfefa8efca8ddffd",
  "decfcdc88fdfaffffffaaffeaaffeaab8ffd8ffffffbfffbf88ff8afbfffbfbfeaeaafeafccfcdcbbff9f8",
  "8ff8fccffcc99fd99ccfccdfffffff4fe00ffffff1ffdf14cfce444ff44a8fc9c00fcf2cffe0faafeaf33f",
  "f3b3ffc40ffffffaffeab00fc0832fe6222ff2620fcaf55fd5511ff1f4cfe4f4cfc4409fc3044fcc5fffff",
  "f00f63f00f5f025f4f18ffca8ccffcc60f45841f4f2cfff4422f62222fe2231f551ffffff2ff6f302f410f",
  "fffff22f62622fe2f4fff4411ff1f0ff40f44fff63af63244f4c5ffffff55f75513f5f111f5f119f5f15ff",
  "f5531fd19ffffffdff71133ff3333f7fbf1f551g10/bb1ff55133f773ffffff99ffdffff57511ff1f99ff9",
  "f5df5d519f59155f5d5ffffff10f6028afffa23f7f2ffffff4fff4620f61a2ff7f2cff60222f662eefeee3",
  "0f642ffffff2fff2302f60223f66622f62601f61f44f74611ffff4ff64f44f746g24/51fdfb4ffdfa48ff2",
  "a64ff4effffff40fdfacfff0a62ff2afffffff1fd5bffffff6fff2b40ff0f66ff6e62ffaf72ffaf44fdce5",
  "1ffff48fd0f44fd4fffffff46fdffffffff21f78001f7f00ff5f08dfdaf45ff4fffffff01f7f2cff70023f",
  "7222ff763f1f5f2ffffffbfffab09f50023fff223f7f641f50f45f54411ff1f09f54f65f54409f550g12/1",
  "1f71144f7f411f5f108f422f4ff5460ff5801f4fafff622aafeaa22f62231f571fffffffff62300ff0062f",
  "6f223f62600fc0f4ff444ffffff08f52fccfccc08f41044f4c5ffffff15f7999dfdfd15fff11df5f1fffff",
  "f35f519f5f5f3ffffff37f73bbfffbb35fd51ffffff3ff7f315f5f177f7733fff3715f55f55f55515ff1f1",
  "dfd1f55f555fdff3155f5d5ffffff21f60021f5f021f4f42ff722f5ff4431f51921f4f6eff60067f76623f",
  "66671f440ffffff2ff66721f402abffea23f62631f53f7ff44733ff1ffff40ff5f54c2ff4d06ff6e7fffff",
  "f88fef8fcfdffaffefa88fcf8ccfffca8fcfc88fcfacffef8aafefag18/affefb88fcf8aefeffffffff88f",
  "cfffcfcfcb9ffff88fcfffcfcfccffcf8ecfcfdffffff1df7110cf5f4fdf4f00cf4204cfff46cf45c0cf4f",
  "2fff6102ff6232ff6f23cff4fffffff2ff6230cf40f6ef666fffffffcf40f4cf4461fff1f0cf40ffcf6c4f",
  "fffffccfccfffffff11f71111f7f11ff5f319f5f155ffd5ffffff11f5ffdff75f33ff3333f733b9fdd9fff",
  "fff3ff73311f711ffffffbbffbfffffff75f5dd1fff3f5df55fddfdff19f51155f5d5ffffff90f602b2fff",
  "29ff4f1d8f424d4fff4b0f418f0f4f2dfff00b2ffa3ffffffb8ffc8ffffffbff66390f400b2f662b2f6269",
  "0f40fd6f44493ff1f98fc0fd4f44499fd99d6f4c5ffffff"]

/-- Packed bitset 53 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask53 : Nat := sunMask% [
  "bbffffeffffeabg16/61f6f8a9fcfafff7f9ffffffaffffb3ffeg20/bbfffbfffffef9fdffedfdfcffffff",
  "aff7ff7ff5fd79f5f9g13/2fff3fffffafbfffafffffffcff47f2fffafbfdfbfffe8g11/66g21/d9ff7ff7",
  "3f6ff26fffffffcfcg15/6fef6fbfffbg13/3fff2fffffag13/4fff6f0fe5af8fcfbfffe62g10/effafffe",
  "g15/cc3fffffbfefefef0fffffcfcfefffffffcff6ff7ff66ffff77g12/6ffffffff7ffffffff7ff77f7ff",
  "f55ffffffeffcfffff667ffffff6fff677ffff7g15/ee7ffffff6ff667effccfeffcg11/44f6ff6f7fffdd",
  "dg18/6ff7ffffffff6cf4fffffffff4f69fbcfcffffffdfffffff2effaffff7g17/eafb7ffffe7f6efe4fc",
  "8ffdffffbdffbfffffff64f5cg19/3fffff3ff7ffbg11/77ff5ffffffffbfffffff71g13/33f7g20/7ff7f",
  "ffffffff7f79fffffffbfffbfbfff3f77f77f7bff3g13/aefffffffffaaffff8acfdbaedffdcacfffcbcff",
  "fafffffaffffffafffaffefffeg15/ddbbffffbffffffeeffaffeg10/bdfddffcfddefffd99g12/7efff67",
  "ff7fffffffcg13/cff7c7df5g14/7eff7g24/6ffffff7fff7ffcf75ffcfdfcfffffffdf55f7df75f7ff77g",
  "19/7g11/7df57775ff5dffffff75fff7ffff55ffffff77ff77fff7g21/7fff7fffffff5ff5ffdfdfffdfff",
  "ffffdff7ff5757df55g14/bfffafffffbfffffffffefafffffffffefefbfffffffeg12/aeg21/efafbfffb",
  "ffffbffbfeag14/bfeaffffefffbffbg24/bfffffbfbf773f7fff7f5f75bg10/59g13/3f7g17/dg11/77ff",
  "ffffffdfdfdfdfffff9f55ff5f557f9fdd9g24/bbffffadffaffdfffdbbff9faaffffffff98g12/bafffeg",
  "16/8abffffbafffafafffafedfffcfdffffaaffbffcfdeg19/27fff2fff7fabbffff28f46374ff46aafefb",
  "f0fcf2fffff2ffffff22fff23ffff6g24/7ef666effccfecfcfeffffffaff64fecfece79f553g12/33fff3",
  "ffffffbbfffbffffff7fffdf75ffdff1fff3fff793ffffff33ffbbg21/d93ffffffbfffbffff59ffdffffb",
  "dfffffff7bf77f7f7fdfdd7g13/3fffbbff7fbbbfff9bbfdbbf5ffdfb9ffdbb3f5fbfff79bffffffb3ffbf",
  "bbg19/ddff3fffbfffffff1ff9ffdfffdfffffffff5fff5ffdffff7bg19/afffffaffffffff73ffcff4fff",
  "ffffb9f5ffffff0g14/ag19/dcfbfff7fffffffb9f6fffcfdffbdffbfa8ff0fecfccff9ff1g14/afffafff",
  "ffbfffffafffffffdffdffcfedcf8fdg18/eefag20/cafffffffffeeefeffeffcfcfcg10/cffcffcef9ffd",
  "9g17/2g11/9fcfcf6fefff4fffffff3fef2fffefffffffff3fffbfffef7g15/dfaf7fff7fffffff0fcg15/",
  "cfffffcfcf4f9fdf3g13/3ffff2ff7ffaffff9affcaffdffcc63f67a6ff4f6ffff64ffffff33ff33b3f7f7",
  "g15/d9affffff27ff26a7fefffffffffdffffeff44f67fff67ff733g12/77fff7fff7fbbffffb3ffff37ff",
  "f75f3ff7bfffffffff791ffffffbbfffff3f7f7g18/33f773ffffffbbffdfffffffbfffbffbffbffffddff",
  "ff5ddg25/bg17/1ff1g10/e3g41/7ff6fefff1fe1ffcg13/effffff4g36/a6bffaa77g10/62fffbffffbbg",
  "13/bg20/af7g12/2ffag19/67ffeg163/bbfffb6ff7febbfff938f5f2f4ffff62ff58a9fdfafff736fffff",
  "f23ffb237f7f7g24/a7f776a0ff1feffdfcffffffacf53fecfddcg18/b7ffffbfffffbfffffbdf5fffffff",
  "f35f71g19/bfffbf3g23/77ff7fbfffbg14/dffbffdfd9f77f7fffdff3g13/33ffff3ffffbffffff6ff766",
  "fdfff4ffffff29f4ffffff55ffffffa3ff66fbg20/a2ffffff2ff63eb1ff3ffffcffbffffffff40ffdfddd",
  "7ff5d1g12/aag10/bfffffaafcffffffffa8feg11/eg35/dffbg12/8fcfffcfdffbfffffaafefffcfcffff",
  "fdg31/efcfceefdffffecfedcfcfcfeffffddffffffeffffefeg19/ccg14/cfcfffcfcfeg13/efeeeg18/7",
  "3fff37ffffbfffffb79fff377fff7ffffff73f7fffff7dg14/bg20/93g10/bg20/dffdffffffff9fdb9g13",
  "/ag17/cf5g12/1ff8f5ffffff0g14/bg23/3f77ff6f76g17/bff8fd0ff4f74ff9fd9g13/"]

/-- Packed bitset 54 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask54 : Nat := sunMask% [
  "bbfffbeffffeabg16/61f6f8a9fcfafff7f9ffffffaffffb3ff6g20/bbfffbfffffef1fdffedfdfcffffff",
  "aff7ff7ff5fd79f5f9g13/2fff3fffffafbfffafffffff4ff47f2fffafbfdfbfffe8g11/66g21/d9ff3ff7",
  "3f6ff26fffffffcfcg15/6fef6fbfff3g13/3fff2fffffafbg11/4fff6f0fe5af8fcfbfffe62g10/effaff",
  "feg15/cc3fffffbfefefef0fffffcfcfefffffff8ff6ff7ff66ffff77g12/6ffff7fff7ffffffff7ff77f7",
  "fff55ffffffeffcfffff667ffffff6fff677ffff7g15/ee7ffffff6ff667effccfeffcg11/44f6ff6f7fff",
  "dddg18/6ff7ffffffff6cf4fffffffff4f69fbcfcffffffdfffffff26ffaffff7g17/eaf37ffffe7f6efa4",
  "fc8ffdffffbdffbfffffff64f5cg19/3fffff3ff7ffbg11/77ff5ffffffff3fffffff71g13/33f7g20/7ff",
  "7fffffffff3f79fffffffbfffbfbfff3f77f77f7bff3g13/aefffffffffaaffff8acfdbaedffdcacfffcbc",
  "fffafffffaffffffafffaffefffeg15/ddbbffffbffffffeeffaffeg10/bdfd9ffcfddefffd99g12/7efff",
  "67ff7fffffffcg13/cf77c7df5g14/7eff7g24/6ffffff7fff7ffcf75ffcfdfcfffffffdf55f7df75f7ff7",
  "7g19/7g11/7df57775ff5dffffff75fff7ffff55ffffff77ff77fff7g21/7fff7fffffff5ff5ffdfdfffdf",
  "ffffff5ff7ff5757df55g14/bfffafffffbfffffffffefafffffffffefefbfffffffeg12/aeg21/efafbff",
  "fbffffbffbfeag14/bfeaffffefffbffbg18/7fffffbfffffbfbf773f7ff77f5f75bfffffffff751g13/3f",
  "7g17/dg11/77ffffffffdfdfdfdfffff9f55ff5f557f9fdd9g24/bbffffa9ffaffdfffdbbff9faafffffff",
  "f98g12/bafffeg16/8abffffbafffafafffafedfffcfdffffaaffbffcfdeg19/27fff2fff7fabbfffb28f4",
  "6374ff46aafefbf0f4f2fffff2ffffff22fff23ffff6g24/3ef666eff4cfecfcfeffffffaff64fecfece79",
  "f553g12/33fff3ffffffbbfffbffffff77ffd775ffdff1fff3fff793ffffff33ffbbg21/d93ffffffbfffb",
  "ffff59ffdffffbdfffffff7bf77f7f7fdfdd7g13/3fffbbff7fbbbfff9bbfdbbf5ffdfb9ffdbb3f5fbfff7",
  "9bffffffb3ffbfbbg19/ddff3fffbfffffff1ff9ffdfffdfffffffff5fff5ffdffff7bg19/afffffafffff",
  "fff73ffcff4fffffffb9f5ffffff0g14/ag19/d8fbff77fffffffb9f6fffcfdffbdffbfa8ff0fecfccff9f",
  "f1g14/afffafffffbfbfffafffffffdffdffcfedcf8fdg18/eefag20/cafffffffffeeefaffeffcfcfcg10",
  "/cffcffcef9ffd9g17/2g11/9fcfcf6fefff4fffffff3fef2fffefffffffff3fffbfffef7g15/dfaf7fff7",
  "fffffff0fcg15/cfffffcfcf4f9fdf3g13/3ffff2ff7fbaffff9affcaffdffcc63f67a6ff4f6ffff64ffff",
  "ff33ff3333f7f7g15/d9affffff27ff26a3fefffffffffdffbfeff44f67fff67bf733g12/77fff7fff7fbb",
  "bfffb3ffff37fff75f3ff3bfffffffff711ffffffbbfffff3f7f7g18/33f773ffffffbbffdfffffffbfffb",
  "ffbffbffffddffff5d5g25/bg17/1ff1g10/e3g41/7ff6fefff1fe1ffcg13/effffff4g36/a6bffaa77g10",
  "/62fffbffffbbg13/bg20/af7g12/2ffag19/67ffeg163/bbfffb6ff7febbfff938f5f2f4ffff62ff58a9f",
  "dfafff736ffffff23ff3233f7f7g24/a7f736a0ff1feffdfcffffffa8f53fecfddcg18/37ffffbfffffbff",
  "fffbdf5ffffffff35f71g19/bfffbf3g23/77ff7fbfffbg13/bdffbffdfd9f77f7fffdff3g13/33ffff3ff",
  "ffbffffff6ff766fdfff4ffffff29f4fffff755ffffffa3ff66fbg20/a2ffffff27f636b1ff3ffffcffbff",
  "fbffff40ffdfddd7ff5d1g12/aag10/bfffffaafcffffffffa8feg11/eg35/dffbg12/8fcfffcfdffbffff",
  "faafefffcfcfffffdg31/efcfceefdffffecfedcfcfcfeffffddffffffeffffefeg19/ccg14/cfcfffcfcf",
  "eg13/efeeeg18/73fff37ffffbfffffb79fff377fff7ffffff73f7fffff7dg14/bg20/93g10/bg20/dffdf",
  "fffffff9fdb9g13/ag17/cf5g12/1ff0f5ffffff0g14/bg23/3f77ff6f72g17/bff8fd0ff4f74ff9fd9g13",
  "/"]

/-- Packed bitset 55 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask55 : Nat := sunMask% [
  "fbg29/bfffffbg22/7g59/7fffff7g18/6g23/cff6ff2g26/6g26/7ff7ff6g53/3g23/5fffff7ff7ffag23",
  "/ag29/eg23/cff7fffff7fffff7g59/eg11/eg71/dg32/dg11/effbfbeg20/eg32/7ffeff7g22/7fffeg19",
  "/7fffff7g17/77ff7g17/3g13/37g22/7g12/7g22/7fff7f7fff3g13/eeg16/aeffbfeg11/beg16/afffef",
  "feg22/bg45/bg19/7g24/eff7f7g17/7fff7g31/7fff7g20/dff5fffff5f7g23/7g11/7dff7f7fff7fffff",
  "fff7ffffffff5fffffff77g29/7g11/7ff7g25/7fff5g71/eg35/bg23/eg11/bg175/adffaffdffffbbffb",
  "fbaffffffffbg37/bfffffafffag19/eaffbg25/77g16/7dffff75g64/7g347/ag15/3ffdg10/bbfffffff",
  "f0g37/bfff7g25/ebff0fffffcfffff1g176/cfffffeg11/3g17/3g29/7g11/7g17/cg29/3ffff2g11/aff",
  "faffdffef63ff7g11/6fffffff33ff7fb3g28/27ff2ff7g16/efff6f7g23/77g16/7fffff7fff7ff3ff7g1",
  "9/bbfffff3g22/33g38/dfffffdg47/3g53/7ffffffff7ff7g61/ebffag13/e2ffffffffbg14/bg35/7g22",
  "/efffeg163/bfffffeg11/bcfffffdffffeeffffag17/eg59/ecffbfefffdg163/33ffffbg11/6fff6ffdg",
  "10/3bffffffff5ffffffff3g38/3g23/5fffffff7g17/ag17/eag10/aag52/bg29/eag47/cg10/eefffffe",
  "ffffffffdfffffffeg89/73ffff7g11/79g16/73ffffffffdg14/bg32/bg20/dffdg26/eg17/eg26/0g14/",
  "bg23/3ff7fffff6g23/0fffff4fffff9g13/"]

/-- Packed bitset 56 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask56 : Nat := sunMask% [
  "g37/dfcfeg43/bg17/dfdfcg12/7fffff7bfdfdg40/7g17/8g47/2g26/efffffbg41/efff6fffffff8ffff",
  "fffff7g10/effefffeg41/efffffffcff6fffff66ffff77g41/5ffffffeffeffffffe7ffffffefffef7fff",
  "f7g24/effeeg22/ddf6ffef7fffdddg66/efffeg25/bffffffff6g26/6ff5eg56/bfffffff7dg13/7g23/7",
  "ff7g30/3f7ff77f7bff3g32/cfdbeeffffcffffffbcfffeg12/afffeffefffeg55/efddefffd9dg48/7g17",
  "/7fff7g31/7fff7g10/dfcfffffffffdff7ff77f7ff77g32/dffff7g11/7fffffffffd5ffffff7ffff7g43",
  "/dfdg11/dfffffdff7df5dg34/efeg57/eg12/bg23/bffffeg182/adffbffffffdffffffbeffffffff9cg3",
  "6/bfffffffffbfffffffedfffcfffffffaffbffcg40/acffef7eff66g11/efffff6ffffff2g10/6g24/7ff",
  "666g21/ecfffffff7df55g50/9fffffff7f7ffffffbbg27/7g10/bffffffffdg13/7bf7ff7f7fdfdd7g31/",
  "bg17/bfffffff7fffffffffbg47/dg17/dfffffff7g39/eg20/ag14/eg22/bfff7g14/eg20/cff9ff1g50/",
  "dfdg18/eg44/cfcfdg10/cffcffcff9ffddg37/efff4fffffffbfefeg13/bg33/7g25/cfffffcfcfcf9fdf",
  "7g30/affdafffffecffffffeffdfeffffecffffffbbg34/efffaeg21/ddffffffeffffbg37/7fff7g16/7b",
  "7ffffffbbfffffffff7g18/7bfff7g28/bfffffdffff5g102/7ffffefffffffffdg13/eg44/ebffag13/6a",
  "ffffffffbg37/7g35/6fffeg181/b8fdfeg12/edfdfefff7bfffffff7ffff67ffff7g27/7f6fffffffffdf",
  "efffffffcf53fecfddcg198/7df5ffffffd5fffffffbfff6g23/7g10/7efffffffffdg11/5effffddf7ffd",
  "dg31/aafdg62/bg18/dfdfffffffffafefffcfeg59/cfefffffdffffffeg50/dg17/efeg37/dg16/7ff7ff",
  "ffffdg47/bg20/dffdffffffffdfdfdg31/dg19/5g54/6g22/daffcff6ff9fdbg13/"]

/-- Packed bitset 57 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask57 : Nat := sunMask% [
  "g33/efeeffcfefffffdg15/eg31/efdfdffedg25/dfdg51/dfffffeg13/eg21/dg23/cg17/efeg19/7fffe",
  "g19/7fffefdfffeg29/eg31/dfffffdfffeg13/7fffeg36/7ff7fffffff5ffffffeffcfffff6f7ffffffef",
  "ffff7ffff7g15/effffffff6ff6f7effcg20/6ff6f7fffdfdg30/7ffdg32/eg26/eg11/6ffeffcg20/6ffd",
  "g20/7g59/7g59/7ff7ff7g18/eg17/dfdg19/eg12/effffffefffeg15/dg14/eeg23/efdfefffdfdg12/7f",
  "fff6g29/c7g17/7g28/effffff7g35/7ff7g32/7fffff7g11/7g10/5ffffff77fff7g25/7g11/dfffffdfd",
  "g17/5ff7ff5g47/eg11/eg35/eg35/efffffeg183/dfffffdfffdg17/cg13/efffeg30/effffffdfffcfff",
  "ffffefffffcg22/77g17/dfffffdg28/77g34/7g30/dffff7ffdg197/5fffff7g35/dg47/7g39/cg73/eff",
  "feg17/dfeg21/eg23/dfffffcfefdfffdg53/efffefffffcfcfdg23/dg17/6g19/efff4fffffffffefeg13",
  "/7g27/ef7fff7fffffffcfcg15/efffffefefefffff7g33/dfffdffffeffefeeffcfefffffcg33/dffffff",
  "ffeffffeeg23/effffeg19/7fff7g12/7ffff7fffffff7g13/7f5g13/7fff7g19/7f7f7g33/dg65/eg45/e",
  "fefffdfeg17/eg44/7g17/6g47/7g12/eg22/67g184/7ffff7ffffff6efffeeffffeg12/67fff677fff7g2",
  "9/6effffffffdfdfffffffeffffecfdfcg37/df5ffffffff7ff7g26/7g23/7g77/7ff7f7g12/7ff5ffffff",
  "f5ffffffe7fff6g23/eg11/efdfffffffdg15/dfdfd7ff5f5g13/eg19/dffffffffeefeg11/eg35/dg33/e",
  "fefffcfeg50/effffcfffdfefffffdffffffeffffeg39/dfffffdfeg36/77g16/7dg16/7ff7g105/eg19/7",
  "g17/5g47/7fffff7g27/5fffffffdg14/"]

/-- Packed bitset 58 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask58 : Nat := sunMask% [
  "g60/7g65/7g18/7g26/5ff7g26/7g62/6g23/7g23/5fffff5ff5g80/efffff7ff7fffff7g13/7g17/7fff7",
  "f7fff7fffffffeg17/efffff7g35/eg33/dg31/7g125/7g23/77ff5g31/77g59/7ff7f7fff7g14/eg10/eg",
  "41/effffffeg34/eeg23/eg53/cff7f7g17/7fff7g31/7fff7fffff7g23/df7fff7g31/7dff7f7fff7g56/",
  "7g11/7ff7g23/7f7fffdg179/7ff7fffff7g89/5ff5fffffdg32/dfffffdg89/efffffcg22/77g17/dffff",
  "75ff7g25/77ffff7g29/7fff7g26/dffdf7fff5g185/dfffffdg89/dg31/eg12/cffdg91/ecffdfffffdg3",
  "8/dffdffcffdg26/eg35/eg32/dg38/eg29/7g29/7g11/6g17/efffffeg52/efffffeg53/efffffeg17/eg",
  "29/77g16/7fffff7fff7ff7ff7g26/7g26/7g89/5g56/efffff7ff7g61/7g17/6g47/7g12/6g22/e7g184/",
  "7ffffff4ffff66ff7feg17/67ffff77g32/7fe7g16/eeffffecffdg181/7fff7g13/7g17/efff7g31/6fff",
  "7ff7ff7g20/dffdf7fffdg134/cg52/eg23/eg89/77g16/7dfffff7g10/7g108/eg32/dg50/7g29/efffff",
  "5ffdfffffdg13/"]

/-- Packed bitset 59 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask59 : Nat := sunMask% [
  "f3g29/bf6g11/7g11/6ff77g23/bfefefffffeffffff65f7fcg12/77f7ff2ffffdfdg11/8g19/dffffffff",
  "33ffffaffffefffeg11/efeg30/6ffffeffffffedfcfefdg16/6ffffeg13/3g27/ef9fffff9g27/eg23/eg",
  "13/5fffeg13/7fffefffffefdg11/3g16/3bfffffffff7f3ffff7ffffefffff7g11/e7ffff7g17/7g11/6g",
  "12/bbg10/76fff6bg35/7g11/aff6g23/eg35/6g14/bg11/6ff5g21/3g58/77g25/7g15/5f7g14/77f7ff7",
  "g18/cg17/dfffdeffffcfcfeffbcfffeg19/efffeg15/cfffffefeg31/efcfebffffdeffeg44/7g28/eg15",
  "/dffffffff7g14/5f4g12/7ff7ff7g18/dg16/7ffffdg12/75fff7fffff5fffffff7fff7g21/7fff7g16/7",
  "5f5f5fdg11/df5fd7g40/dfffff5fff6g11/6g11/6g23/efffff6f6fffff7g27/4g11/cfdg168/bdffffff",
  "fffebbg15/cg13/efffeg19/efffeg13/dfffcfdg11/cffffbffffffcg11/5g16/bdfffffffffeaffefff6",
  "fffefffffefffffff7fffff6fffeg24/7ff6ffffffff65f4feg13/cf5ff3g18/5g28/75ffff71fffffffff",
  "7fffffff3f7fff7fff7g15/5f7fffffffff7fffffffff5f7f7f9g10/77f7f7fffff7fdg11/3g16/bbf5fff",
  "fffffb9g13/7fffffffff3g25/5fff7g17/dffffbbg11/df5ffbffffffffdg69/eg19/dfffefefffffeg14",
  "/b9g11/dfeg51/dffffbdg47/bg17/dfdfdbbg11/dffffbffffdfdfdfdfffffff4g27/4fffffffbfff6g13",
  "/3g25/efff2fef6fffff6fffffffdfff5fbg11/cfefcfffff4g13/9g16/bffdfffffffefcffffeffffefff",
  "ffeg33/dg13/eg13/dg10/ecfffebffffefdfdfffffffff5g29/1g13/7f5fffffffbfffff7fff7g19/3fff",
  "7g15/7f5f9g10/7dfdf5fffff5fffdfdg37/0g13/6g11/eg23/7fffffefffff6fffffffffdfffff9g13/7g",
  "39/9fffffffffeffffffe8fffeg60/edfffef9g10/ecfdffffffffeefdg29/dg19/6g15/7f7fffff6g15/7",
  "f7fffff6fff7feg11/4g15/5f4fffffcg30/39fff7ffffff6effffedfffefff6fffffffff7f6f677fff7g2",
  "7/6ffffffff7ff4f6g12/ecfcfcffffffecfefdfffffff7g16/bdf5f5ffffff7ff7fff5fff7g18/77g23/7",
  "fff7fffff7ffffff75fffffdg11/5f5f5fffffffdfdfdfffffff9g16/3g17/6dg17/3ffff7g41/7g18/7ff",
  "ff2g18/8g16/b9fdfdfffffcaafefffcfffefffffcg33/dfffefeg20/bbg11/cfefcffffffeffcfdg36/ef",
  "fefffffff6fffef4g11/67g26/ef6g12/6ffcf6g15/effffffffeffdfffffffff5g16/7df5f5g12/75g43/",
  "7g20/77f7g27/dfffdg25/9f7fffffffff4f7g27/eg25/6fffff6g15/bg11/7feg20/"]

/-- Packed bitset 60 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask60 : Nat := sunMask% [
  "g31/bg53/bg16/effffcg66/3bg58/7g35/7g46/efffffffbg27/eg41/eg17/eg47/7ffffff7g10/7g12/7",
  "ffff7g17/7g37/efff7g51/6g59/6g26/eff5g80/7g26/7g35/7ff7g40/deffffcfffffffefffeg19/efff",
  "eg15/dg39/efdfefffffdg48/7g53/7g14/dfcg15/7ff7g40/dg12/7g10/5g57/dfdg15/dff7g40/dfffff",
  "5fff6g11/6g41/7f7fffff7g27/cg182/bg10/ebbg15/cg13/efffeg41/cg13/eg40/bg10/ebffefffffff",
  "efffffeg17/eg24/7ff7ffffffffeffdfeg18/7g47/7fffff7bfffffffff7fffffffbg25/df7g39/7f7fff",
  "ff7g30/bbg10/bbg13/7fffffffffbg149/eg19/dg167/dfdg23/dg41/4fffffffbfffeg13/bg33/7g31/e",
  "fefcfffff5g30/bg10/effffffeffffefffffeg33/dg13/eg29/eg49/bg23/bg29/bg21/dg15/dfdfffffd",
  "g57/6g47/6g29/7g39/bg16/eag82/eg64/eg23/eg27/7feg11/eg15/5fcfffffdg30/bbg11/effffeffff",
  "efff6g13/67ffff7g27/6g11/cfeg12/eefcfcg36/bg11/7ff7g26/7g62/5g56/eg18/bg106/bbffffffff",
  "febffefffefffefffffcg33/dg39/efeg53/efffffffefffff5g11/7g29/7g15/dg17/eg41/dfdg139/bg1",
  "24/"]

/-- Packed bitset 61 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask61 : Nat := sunMask% [
  "g31/bg28/7g24/bg16/7g71/bbffffeg65/eg23/6g46/efffffffbg27/eg41/eg23/eg30/bbfffffffff7f",
  "bffff7ffffefffff7g11/eg117/eg170/7g44/7g20/7g41/effffcfffffffefffeg19/efffeg21/efeg45/",
  "eg44/7g68/5f4g18/7g53/7g10/5g54/7ff5f5g18/7g46/5g15/6g41/6f6g45/cfdg179/ebbg15/cg13/ef",
  "ffeg19/efffeg17/cg65/ebg10/efffffeg13/efffeg36/effdfeg72/7bfffffffff7fffffffbfffffffff",
  "7g15/7f7g21/7f7g23/7g30/bbg25/7g35/7g123/eg23/efeg161/dfdg27/dfdg35/4fffffffbfff6g13/b",
  "g29/afeg19/5g54/bg10/effffffeffffeg89/efffdg39/bg23/bg29/bg19/7fdg81/6g41/eg75/bffffff",
  "fffeffffffeafffeg65/eg25/efdg49/6g17/7fffff6g23/6g17/6g23/eg30/bbg16/effffefff6g13/eff",
  "fff7g39/dg27/efefdg24/bg83/7g77/eg18/bffff7g41/7g23/6g194/efffffff6fffff4g11/7g27/ef6g",
  "12/7ffdf7g27/dg89/7g20/7g34/dg150/"]

/-- Packed bitset 62 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask62 : Nat := sunMask% [
  "fbg29/bg169/efeg45/eg39/3g27/efffffffbg69/eg37/3g16/3bfffffffff7f7ffff7g10/7g11/eg102/",
  "7g38/eg146/7g44/7g62/effffefffffffeg23/efffeg21/efeg90/7g68/7f6g73/7fffffffff7fffffff7",
  "g29/7g19/7f7g65/7g15/6g11/eg29/7f6g216/bg10/ebbg15/eg13/efffeg19/efffeg17/eg37/7g27/ea",
  "g16/efffffff7fffff6g40/effffeg72/73fffffffff7fffffff3f7fff7fff7g39/7g25/7g30/bbf7fffff",
  "fffbbg13/7fffffffff7g29/7g119/eg23/eg231/6g25/3g106/bg10/effffffeg10/eg97/7g29/3g23/bf",
  "ffff7fff7g19/3fff7g99/6g11/eg29/eg75/bfffffffffeffffffeag69/eg95/7fffff7g23/7g17/7g54/",
  "bffff7ffffffefffffeffffffff6g11/6fefffff7g41/7g37/7g16/bg11/7ff7fff7g22/77g40/7g77/6g1",
  "8/3g46/7g42/ag17/bg10/abfefffeg49/eg86/eg16/6g11/6g47/6g37/7g16/7ff7g80/7g60/bg11/7f7g",
  "110/"]

/-- Packed bitset 63 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask63 : Nat := sunMask% [
  "g103/dg85/eg11/efeg45/cg39/7g27/efdfffffdg27/eg37/5fffeg54/7g10/7ffffff7g10/7g11/e7fff",
  "f7g17/7g11/6g66/7g38/eg35/6g110/7g44/7g20/7g18/cg22/effffefffffffcg23/efffeg15/dg49/dg",
  "48/7g53/7g35/7g18/dg16/7g17/75fffffffff5fffffff7fff7g25/7g16/75f5f5g18/7g50/6g11/6g11/",
  "eg23/efffff7g247/cg13/efffeg37/dfffcg37/5g27/eeffefff6fffffffffefffffff7fffffffffeg24/",
  "7ff6ffffffffeffefeg18/7g182/7fffffffffdg13/7fffffffff7g25/dfff7g17/dg101/eg113/dg71/df",
  "dfdg23/dg41/4g25/7g75/7g13/dg27/efdffffeg10/eg33/dg13/eg49/7g29/7g13/7f5g13/7fff7g19/7",
  "fff7g99/6g11/eg35/6fffffffffdg69/effffffeeg64/effffeg129/7g68/7ffff7ffffff6fffffefffff",
  "fff6g11/6fe7ffff7g27/6ffffffff7ff5f7g37/7g19/7ffffffff7ff7g26/77g40/75g58/7g17/6dg17/7",
  "g46/7g23/7g18/eg28/eefeg140/eg16/5g11/67g28/7g15/df6g37/5g16/7ff7g14/7g65/77g61/7g71/7",
  "g50/"]

/-- Packed bitset 64 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask64 : Nat := sunMask% [
  "99bfff113fff91bf9f1fff1fffffffff3f1ff33f1fdf3f1ff9bf9f917fff1f3f9f133f1f193f1g19/99bfb",
  "g13/99ffff11bf1f713f1f9bbfffffffff622fff400fffc8af8f444f4f420f0f602fffca8f8fffffff440f",
  "0f480fff515f9f62ff0f456f4ff55f5f44ff2f402fff540fag17/0f440fff400f0f7f3fffffffff003fff0",
  "22fffd1bf9f002f1f012f0f212f4faaaf8fcf2f0fc02f0f00ffff8aef8f1f3f1f012f0fffff5ffffffff8f",
  "f8g19/98ff0f222f0ff02f2f133g10/08ffff28ffff08f9ffffffff40f0ffffffffa8f8fff0f0ff00f0fff",
  "0ffff10faff3ff5ff9ff9ff44f5g14/88fag14/aff2ff19f1ff0ff8ff31fffffffff1f1fff4c4fff8e8f9f",
  "8c0f8ffffffffcffcf0e2f8fcf0f8f6c1f8f8cffff4c0f8f0e0f8ffffffffd5fff0cff8ffc4fcfcc8fag14",
  "/effff0c0f8f4c4fcf3f3fffffffff1a1fff131fff9f9f8ff23f2f321f0ff6ff1f5e7f4fff3f2ff21f0f13",
  "1fff121fff161f4f9b9f8ff65f5f52df0f321fff323f2g19/523f2f531f0f131fffffffffaeafffffffffe",
  "eefefaeafbfafafafffffffbeafafefafafeeafafafaffffebfafafbfafafafag11/efbfffbfaeafag13/a",
  "effeffeafaffeafafffbfffffffff4c5fff4c4fffeccfdf4cff5f4e4f5ffc6f5f5f5f5fffffff4c4fdf4c6",
  "fff4ccfdf4e5f5f4dff5ffcff5f5cff5f4f5f5f4d4f7g13/ccff5f4c4f5f7e6f7f5f5fffffffff311fff54",
  "4fffffffff200f0ff22f2f202f2f820f0fcf0f4f600f0f000fff840f8f5f4f4f010f1ff44f5f019f4ff40f",
  "ff000f2g19/0f0f0f444f4f1f1fffffffffafafffbfbfffffffffafafafafafafafffafafafafefafbfffa",
  "fafag11/afafafffefag11/afefafafafafag13/afffefafafafefafbfbfbg10/20ffff20ffff08ffff00f",
  "0ff22faff02f0ffa2f0fff8f8ff15f1ff98fffff0f8ff20f0ff10f8ff44f5ff49f2ff08f0ff00f2g20/10f",
  "4ff88f8ff3g10/000fff4fffff848f8f000f0f153f1f312f8f222fffdf1f1f444f4f111fff000f8f464f6f",
  "010f0ff44fff009f2f001f0f008f6g13/aaff3f000f0f410f0f931fffffffff555ffff13fff919fff111ff",
  "f115fffb9ffff131fffdf1fff711fff191fff115fff13ffff911ffff5ffff119fff111fff591g15/9fffff",
  "999fff511g15/001fff44cfff80df8f000f8f024f8f212f8f420f8fdf3f9f551f9f000fffffffff020f8f0",
  "11f8ff44fdf019f8f200f8f020g16/affaf222fef540f8f337g15/8f9fff8f8f8fffffff8f8f8fffaf8faf",
  "afafcf8f8fdf8f8f8fafff8f8faf8fff8f8f8f8fffdfdf8f9f8f8fcf8f8f8fag13/8fffaf8f8f8fcfaf8fb",
  "fbg15/91ffff80fffff0ff0ff0ff0fb1g10/cfff0fc4ff4f90ffff8fffcfafff6f89ff2ff4ffff80ff0fff",
  "ffff80g16/88ff0f88ff8fc0ff0ffbg11/02ffff00ffff08fcffffffff00f4ff02f4ffa0f4fffff4ff00f4",
  "ffc4ffff0ffcfff4f4ff10f4ffccfdff19f5ff10f4ff48f6g17/4ff10f4ff00f4ff3g10/1f6fff102fff90",
  "af8f102faff02f0ff02f8f122f2fdfaf0f506f2f102fff54efcf1f2f0f112f0ffeefff55ff5fffffff322f",
  "2g13/98ffff12ff0f502f0f177g10/80fff1f1ffff88f8f088f8f282f8f283f8f8a8fafef0f8ff90fff091",
  "fff080f8f0a8f8f0b0f8ffddfdfffffff081f8f2a2g15/88ff8f480f8f5c0f8f1b1fffffffff445fff805f",
  "ff809fcf101f5f111f5f323f6f131f5fcfff4fc65f5f911fff111fdf029f5f091f4fffffff88ff4f445fff",
  "f99g15/89ff6f1f1f5fdcdfcf531fffffffff50afff182fffb2afaf102f0f103f0f3f2f0f132f0fff2fff5",
  "02f0fffffff10ff8f122f0f91af2ff46f5f10ff0fffffff102f2g13/98ff0g13/333fffffffff000fff444",
  "fff80cf8f080f4f200f1fffffff020f0fcf0f8f412f0f08ffff511fbf120f0f011f0ff45f5f0f9f0f88cf8",
  "f222f2g13/89ff0f054f0ff0ff0ff31fffffffff113fff193fffd5ffdf95ff1f133f1f333fff133fffdf7f",
  "5f513f5f5f3fff1f7fff133f1f113f1ff57f5f11bf1f113f1f99bfbg13/99ff1f113f1f51ff1g13/100fff",
  "020fff908fcf10ff0f000f0f66ff4f030f0fcf0f4f400f0f002fff040faf020f0f090f0fffffff00ff0ff0",
  "0f0f222f2g13/8aff0f0a0f8fcf8f8g13/8caffff42fffc4efcf042f0f153fff242f1f062f0fcf2f0f44af",
  "0f2e2fff242f8f262f2f15af0ff4ef5f04bf0f8c2f0f2f2f2g13/dcffcffe2f2f553f9f173fffffffff111",
  "fff010fffffffff454f4f210f4f213f4f131f3fcf0f0ffd6f4f011fff810f8f030f0f030f0ff54f5f019f1",
  "f090f0f01ff2g13/89ff5f411f0f410f0f1b1fffffffff0f0fff880fff889fdf4a0f4f191f5ff93f5f9f3f",
  "5fef2f6f688f4f4c4ffff9ffdf0a0f4f2b3f6ffe4f5f0cff4f2a2fff280f6g13/88ff4f482f5f490f6f5f5",
  "fffffffff0f0fff088fffa88f8f0c0f8ff80f0fe8affffa2f2fff0f1ffa2f6f88g10/1b3f1f090f0ffccff",
  "f4cdf4fffffff4c5g15/99ff1f480f0f480fff9b9fffffffff010fff050fffaf8f9f014ffff3af1f656f5f",
  "030f1fcf2f1ff30f5f010fff010f9f034f1f810f3ffd4f5ff19f1f210f1f23ff3g13/89ff1fffffff411f3",
  "f131g10/01ffff01ffff08ffff44ffff1ff1ffffffffa0f0fff0f0ff04f0ffffffff0ff8ff20f0ffffffff",
  "55f5ff2bf2ff66f6g20/8ff0ff10f0ffcff8ff31fffffffff"]

/-- Packed bitset 65 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask65 : Nat := sunMask% [
  "99bfff113fff91bf9f1fff1fffffffff3f1ff33f1fdf3f1fd9bf9f113fff1f3f9f133f1f113f1g19/99bfb",
  "g13/99ffff113f1f513f1f9bbfffffffff622fff400fffc08f8f444f4f400f0f602fffca8f8fffffff400f",
  "0f400fff511f9f42ff0f454f4ff55f5f40ff0f400fff400f2g17/0f400fff400f0f7f3fffffffff002fff0",
  "02fff91bf9f002f0f002f0f202f0f8aaf8fcf2f0f402f0f00ffff88af8f1f3f1f012f0fffff5ffffffff8f",
  "f8g19/88ff0f002f0ff02f0f133g10/00ffff00ffff08f8ffffffff00f0ffffffffa8f8fff0f0ff00f0fff",
  "0ffff00f8ff3ff1ff9ff9ff44f5g14/88fag14/8ff0ff11f1ff0ff0ff31fffffffff1d1fff4c4fff8c8f8f",
  "0c0f8ffffffffcffcf0e0f8fcf0f8f4c0f8f8cffff0c0f8f0e0f8ffffffffd5fdf0cff8ffc4fcf8c8fag14",
  "/effff0c0f8f4c4fcf3f3fffffffff121fff131fff9f9f8ff23f2f121f0ff2ff0f565f4fff3f2ff21f0f13",
  "1fff121fff121f0f9b9f8ff65f5f129f0f121fff323f2g19/121f0f521f0f131fffffffffaeafffffffffe",
  "eefefaeafafaeafafffffffaeafafefafafeeafafaeaffffeafafaeafafafafafffffffeeffefbfbfbfaea",
  "fag13/aeffaffeafafeeafafbfbfffffffff4c4fff4c4fffcccfdf4cff5f4c4f5ffc6f5f5f5f5fffffff4c",
  "4f5f4c4fff4c4fdf4e4f5f4dff5ffcff5f4cdf5f4f4f5f4c4f7g13/ccff5f4c4f5f6e6f7f5f5fffffffff1",
  "11fff444fffffffff000f0ff22f2f202f0f020f0fcf0f0f400f0f000fff000f8f4f4f4f010f0ff44f5f009",
  "f0ff00fff000f2g19/0f0f0f444f4f1f1fffffffffafafffbfbfffffffffafafafafafafafffafafafafef",
  "afafefafafag11/afafafffafafffefffffbfafafafafafafag13/afffafafafafefafafbfbg10/00ffff0",
  "0ffff08ffff00f0ff22f2ff02f0ff20f0fff8f8ff11f1ff88fffff0f8ff20f0ff10f0ff44f5ff09f0ff00f",
  "0ff00f2g20/00f0ff88f8ff3g10/000fff0fffff808f8f000f0f111f1f202f0f222fffdf1f1f444f4f111f",
  "ff000f8f464f4f010f0ff44fff009f0f000f0f000f2g13/aaff2f000f0f400f0f131fffffffff555ffff11",
  "fff919fff111fff111fffb9bfff131fffdf1fff511fff111fff111fff13ffff111ffff5ffff119fff111ff",
  "f111g15/9fffff999fff511g15/000fff444fff808f8f000f8f000f8f202f8f020f8fdf1f9f511f9f000ff",
  "fffffff020f8f010f8ff44fdf009f8f000f8f000g16/affaf222faf400f8f333g15/8f8fff8f8f8fffffff",
  "8f8f8fffaf8fafafafcf8f8fcf8f8f8f8fff8f8f8f8fff8f8f8f8fffdfdf8f9f8f8f8f8f8f8fag13/8fff8",
  "f8f8f8fcf8f8fbfbg15/91ffff80fffff0ff0ff0ff0fb1g10/cfff0fc4ff4f80ffff8fff8fafff2f81ff0f",
  "f4ffff80ff0fffffff80g16/88ff0f88ff8fc0ff0ffbg11/00ffff00ffff08fcffffffff00f4ff02f4ff20",
  "f4fffff4ff00f4ff44ffff0ffcfff4f4ff10f4ffccfdff19f5ff00f4ff00f6g17/4ff00f4ff00f4ff3g10/",
  "1f2fff102fff90af8f102f0ff02f0ff02f0f122f0fdf2f0f502f0f102fff546fcf1f2f0f112f0ffeefff55",
  "ff5fffffff322f2g13/98ffff10ff0f502f0f133g10/80fff1f1ffff88f8f080f8f080f8f282f8f8a8f8fc",
  "f0f8ff80fff080fff080f8f0a0f8f090f8ffddfdfffffff080f8f2a2g15/88ff8f080f8f480f8f1b1fffff",
  "ffff445fff001fff809fcf001f4f111f5f223f6f131f5fcfff4f445f4f111fff111fdf021f4f011f4fffff",
  "ff00ff4f445ffff99g15/88ff4f1f1f5fccdfcf131fffffffff102fff102fffb2afaf102f0f102f0f3f2f0",
  "f122f0fff2fff502f0fffffff10ff8f122f0f112f0ff46f5f10bf0fffffff102f2g13/98ff0g13/333ffff",
  "fffff000fff444fff808f8f000f0f000f0fffffff020f0fcf0f0f400f0f00ffff111f9f020f0f010f0ff44",
  "f5f0f9f0f888f8f222f2g13/88ff0f000f0ff0ff0ff31fffffffff113fff113fffd5ffdf11ff1f113f1f33",
  "3fff133fffdf7f5f513f1f1f3fff1f3fff133f1f113f1ff57f5f11bf1f113f1f99bfbg13/99ff1f113f1f5",
  "1ff1g13/000fff000fff808f8f00ff0f000f0f64ff4f020f0fcf0f0f400f0f000fff000f8f020f0f010f0f",
  "ffffff00ff0ff00f0f222f2g13/88ff0f000f0fcf8f8g13/8caffff42fffc4efcf042f0f153fff242f0f06",
  "2f0fcf2f0f442f0f262fff042f8f262f2f052f0ff46f5f04bf0f042f0f2f2f2g13/ccffcff62f2f553f1f1",
  "73fffffffff111fff010fffffffff454f4f010f0f212f0f131f1fcf0f0ff54f4f010fff010f8f030f0f010",
  "f0ff54f5f019f0f010f0f01ff2g13/89ff0f010f0f410f0f131fffffffff0f0fff080fff888fcf080f4f19",
  "1f5ff93f5f1b1f5fef2f6f480f4f4c4ffff9ffdf0a0f4f2b2f6ffc4f5f08ff4f2a2fff080f6g13/88ff4f0",
  "80f4f480f4f5f5fffffffff0f0fff080fff888f8f080f0ff80f0fa8affffa2f2fff0f0ffa2f2f08g10/1b1",
  "f1f090f0ffccfdf4cdf4fffffff4c4g15/99ff1f080f0f480fff1b1fffffffff010fff010fff8f8f9f010f",
  "fff10f1f656f5f030f1fcf0f1ff10f1f010fff010f9f030f1f010f1ff54f5ff19f1f010f1f23ff3g13/89f",
  "f1fffffff410f1f131g10/00ffff00ffff08ffff44ffff1ff1ffffffff20f0fff0f0ff00f0ffffffff0ff8",
  "ff20f0ffffffff55f5ff2bf2ff66f6g20/8ff0ff00f0ff8ff8ff31fffffffff"]

/-- Packed bitset 66 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask66 : Nat := sunMask% [
  "fbg10/99ffbg17/3ffbff1fffffbff9ffff95ffff9ffffff3ffffddg40/dfffff9fff9g33/afag13/ea6ff",
  "fffafag13/ef3g10/7ffffe7ffffffff7ffffffff33fffff7g19/2fffffffe6ff6g15/bfffffffffd9bg19",
  "/7ffbbfdfdfbfffffffff95fffffbg10/d7g17/9ffdg19/99ff5fffbf5g32/edg22/ecfcfff7f6g14/d4g1",
  "0/dg24/dg16/effffffdf5ffeffeg26/edg22/effffff9ffffdfffffcg11/eg11/ddg17/dg16/eg11/eefe",
  "g25/9g33/2ff7ffff97ffff9afffff6ffffdffffff6ff7ffbffbfb3ffffffff7g23/3ff7ff7g13/bg13/ef",
  "eg21/afafefbfffffffffefafffffbg25/efbg23/efffefffafafffefeg14/eg11/ccg16/eeg16/dffffdf",
  "efffddcfffffdfffddg10/dfffffdfffdfffdg15/dfffdfdfdfdg19/b3bg27/bb3f3ff33f3fff3ffffbfff",
  "fbfbfffbf3fffff7ffff7fffff7ff7fffffffff3fffff7f7g21/3f3g21/eg35/efag27/efffffeg13/efff",
  "ffbg23/efffffffffeg304/7g10/dddg23/9fffdf1ffff1ffff9f1fff915ffffbfffff55g15/913fffff5g",
  "21/9ffffff7g17/2g11/cdg17/6ffff21fffff3ffff5fffff40g16/57ffff66ffffbbffff13fffff5g23/2",
  "ffffeeg47/afffffffefefbfefffffffefafffefafffffffffefeg13/eg25/efffffefefefefefeg25/9g1",
  "7/bg11/cfff0fdfffff9fffff9g23/9g29/afff0g182/eeg17/2fbff62fffffbfbffffffff62ffff6eg10/",
  "76ffffeefffffff7fffffffff7f7g23/2g20/a3g10/8ffbg27/1f9ff9g11/c0ffffaffffff4ffffddfdfff",
  "fffffbffbfff7g19/8fff0f8g20/6g10/dcffeg13/beff7ff7ff5fdfff4fdfffff95g11/6g16/9dffefd7g",
  "26/6ffffffffeffeg14/bbg34/33f3fff7ffff3g17/bg20/7g26/bff3g25/bag10/b8ffbg20/aff0fdfff8",
  "fd1ffff9effffd9g10/ddfffff4ff5fdfff7f99ff9g25/9fff1ff6g160/beafffffffff9c8g16/effffffa",
  "fffefbfffdfffffacafffdcdfffffdfffcdcg45/afafbg20/eg11/eg17/eff3g11/2ff7g11/7fffff6g20/",
  "6fffffbfffff7g14/effefffff2ff7g18/7g29/7f7fffdf7fcfdfcffdffffdddffffd5fffffffffeffffff",
  "d5f5fdddf7g25/cdff5fcf5f4fffff7g25/98g24/3f7fff3f6ff9ffffdcfffffdg17/eff5f9dffefffffff",
  "ff7g23/2f5fffeg17/6g10/cdfeg23/efff7f5fffffffeg13/7fffcfcffffccfffdfdfefffffffff5g19/7",
  "fffffffeeeg16/3bg13/bg27/bf3ff7ffffffaffff3fffff7efffffefffffef7ffffffff3bfbfffff7g14/",
  "bff7ffffffff7ff7g14/abg10/88g22/aef3fff9f0g14/9fffffecg10/ddf5ffbbf2g26/8ff0fff8f2ffef",
  "feg13/"]

/-- Packed bitset 67 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask67 : Nat := sunMask% [
  "g34/3ffbffbfffffbffffffff7g11/bg56/dg200/bg16/b5fffffbg29/9g23/bg66/efefff7feg15/eg59/",
  "dfdg33/dg22/effffffdg10/cg11/eg30/dg16/eg11/eefeg59/eg14/efffffeg76/bg37/afafffbffffff",
  "fffefafffffbg25/efbg23/efffefffefeg20/eg12/dg16/eeg23/efffffeg31/dfffdg19/dg171/eg35/e",
  "fag27/efffffeg13/efffffbg23/efffffffffeg316/ddg23/dfffffdg16/7g12/5g23/5g28/7g17/6g30/",
  "effff2ffffffbg35/effffbbffffbbg29/effffeeg55/efffffeg15/ag25/eg25/eg349/3fbff6ffffffbf",
  "bffffffff6bffff6g26/7fffffffff7f7g23/eg21/7g13/bg27/3f9g15/ag11/6g19/bg27/5fdg20/6g11/",
  "dg16/beff7ff7ff5fffff7fffffffb5g29/dg41/eg173/9g23/aff0fffffdffffffffefffffbg26/7ffdff",
  "dg32/6g160/bfbfffffffffbf8g23/ag15/acfffffeg12/cg45/efeg167/7g29/7f7fffdg16/ddg23/7f7f",
  "ffdf7g29/7fff5g33/b9g30/3f6ffffffffdg26/7fbdg12/7g23/6fdg21/7g10/ddg57/efcfffffeg17/5g",
  "19/7ffffffffeeg17/bg13/bg27/bfbfffffffffbffffbg29/bffbg32/7ff7g14/ebg10/b8g29/bfcg20/e",
  "eg16/bbfeg33/cfeffeffeg13/"]

/-- Packed bitset 68 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask68 : Nat := sunMask% [
  "g34/3ffbff1fffffbg20/bg56/dg35/bg14/bg50/7g35/3g11/7g26/bg20/7ffbffdg14/5fffffbg29/bff",
  "dg20/dff5fffffdg59/efffffeg77/dg32/eg23/eg11/dfffffcg11/eg122/eg14/eg82/bg53/eg35/bg23",
  "/efffefffffeg20/eg29/eg17/dg44/dg23/dg209/ag53/bg23/eg326/dg35/7g41/5g53/3g11/dg23/3g1",
  "1/5fffffdg29/bfffffbg92/efffffefffffffeg59/eg75/0g71/0g314/bg11/9ffbg29/bff9g17/bg23/b",
  "ffbg23/efffffdg20/6g28/beff7ff7ff5fffff7fffffffb7g125/3g11/bg17/bg89/bg23/aff2fffffeff",
  "bfffffefffffbg17/7ffffffff7g199/bg11/bcg40/adfffffeg58/eg201/7g14/dg32/7g32/dff7g37/bg",
  "27/7fffff6ffbfffffcg26/7fbdg38/dg32/cg32/dfffffffeg90/7g44/7ff7g11/7g20/7ffffffff7g53/",
  "ag11/8g23/affbfffff0g20/eg14/7ffbff7g26/8ff0fffffeg19/"]

/-- Packed bitset 69 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask69 : Nat := sunMask% [
  "bbffff7g27/3ffbff9fffff3ff9ffbfb3ffff3g59/7fffdf7fff1g14/7fffffbg23/2g17/5ff7ffffffff9",
  "g20/7ff5ff7ff0fffff6ffag17/4g11/1g14/2fffffbfffff1fffffcff5ffffffff7ff7ffaffdfffff4fff",
  "fffff2fffffag29/bg23/cff4fffff4fffff7g53/cfffff6g71/6fffff5fffffdg19/6ffffffefffffcffc",
  "ffffffffeffff2eff8fffffff7dffffaeg29/dfffffdffcfeeffag19/6fffcfffffdg13/7bffff3fffffbf",
  "fffffbffbg13/7fffffffff3ff3ff3fffffff33g20/7f73ff5f33ffff33ffbg19/7fff7f7fff1g13/aeg11",
  "/effffaeffbg13/beg14/bfaffffffeg34/afffag23/efffffbg14/effff7ffffffeffff7eff7ffffffffe",
  "ff7f7fffdffffffffdffff7ffffffdg22/7dff5f7fffdfffff7g14/cff5fffff5f7g17/33ffff7g11/39ff",
  "1fffffffb3ffffb3ff9fffffdfffffff73ffffbg24/1fffff5ffff33ff3g19/7fff5f7fff5g35/bg17/ag1",
  "1/bg41/ag23/eg11/bg26/7fffffdff3ffffffff7ff3fffffdfffff9ff5ff3g29/7ff5ff7ff5ff9g29/5g1",
  "9/22g11/5ffff2cff2fffffff33ffbf32ffffffff1f77ff7ff3g28/31ffff28ff8f22ff6g13/aaff3f6fff",
  "6g19/77g10/b1ffff39g10/bbffffb3g10/71ffff3bffff3g29/31ffff7g47/2bffff6ffffffdg16/2bffb",
  "ffbff8fffffbf7dffff2bg28/3bffdfa9ff8g23/af6fffef7fff9g19/eg29/efffafffff8fffffbfefffff",
  "eg35/efffbg13/efffffefffcfffff9g19/bbffffb8fffffaff2fffffffbbg14/0ffdff7fbaffffbg23/bd",
  "g10/aag16/aaff0fefffcfffff1g176/ag11/afffff3g11/bfffff2fffff6g23/7g11/2g17/eg29/bffffb",
  "ffffff9ffffadff8fffffff6bffbg11/eff9ffff2bffffb9g28/2bffaf2g17/efffcf7g23/76ffffafffff",
  "b6ffff3eg11/6ff7f37ffdfffff6fffff7fb7ffffb7g22/bfffdff6g26/6fffffdfffffdg14/2fffffbfff",
  "ff2fffff8ff0g11/3fffffcffffffff9ffbffffffffcg23/1ff5ffffffff2ff7g17/8g38/3ffffebff6g13",
  "/a2ffafffffaffbffbfaafffffbg26/7fffffffa2ffag19/efff6fffff3g157/bfffffafffffbcffffbcff",
  "9fffffffeeffffafffffffffdfffffbfafffffbdg23/dffdfffffbfaeffbg13/afffbfefffdfffff9g157/",
  "33g16/6fff6ffffffff7ff7f33ffbfffff8ffdff7fa3ffffa1g20/7fb1ffdf2bg23/9ff5fffffdf7fff5g1",
  "3/affffffbffffb8ffffeeffcffffffffbg14/effbffffeeg28/bdffdffffffffaffeg23/dg19/eg12/cff",
  "ffecffcfffffffeefffffeffefffffdfffffffeg30/dg11/eg17/dffdg25/33ffff3fffffbfffff39g16/3",
  "3ffbffffffff3ff7f33ffff31g20/7fffffff31ff9g19/b9ff5g11/bg14/afffffbfffff0fffffcg17/aff",
  "8fffff0g14/1g20/7ff3ff7g26/8ff0fffff4fffff9g13/"]

/-- Packed bitset 70 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask70 : Nat := sunMask% [
  "fbg32/3ffbff9fffffbff9g10/bg63/dg101/7g35/7g11/7g14/3g11/1ffffffff5g11/7ffbffdg20/bg29",
  "/bg23/dff5fffff5fffff7g53/cfffff6g77/5g32/effffffffcg14/eg11/dfffffeg44/bg23/cg65/7ff7",
  "g11/7g26/dg35/7fffff7g13/beg11/eg23/eg16/affffffeg38/bg23/eg20/eg29/eff7g14/dg38/5ffff",
  "fdfffff7g14/cff5fffff5g19/b3g16/bfff1g14/3ff9fffffdffffffff7ffffbg24/dfffffdffffbfff3g",
  "23/5g41/bg17/ag53/bg23/eg169/bg17/afffafffffffbbffbffag46/bbffffbbff9fbfff7g14/bff7fff",
  "ff7g20/7g11/5g35/7g41/7g65/dg16/bbfffffbg11/dffffeg29/bbffffb9g28/eg69/dg53/bg65/2g23/",
  "0g67/efff0g11/7g212/6fffff6g53/eg29/bg11/9ffffafff8g23/eff9ffffbfffffbbg28/bbffbfbg17/",
  "efffeg26/6g11/6ffffbg12/eff7fffffdfffff6fffffffb7g28/bfffdg29/6g47/1g11/3g14/bg38/5g68",
  "/3ffffffff6g14/affafffffaffbfffffefffffbg26/7g35/7fffff7g157/bg17/bfffbg31/ag41/bfffbg",
  "19/efffdg164/7g20/7g11/7ff7ffffffffdffdfffff7g26/7ffdffdg26/dff5fffffdg31/bfffffffffeg",
  "23/effbfffffeg28/bdffdg35/dg32/cffffffffdg14/effffffffdfffffffeg90/7g47/7g11/7g29/7g53",
  "/ag11/8g23/aff9fffff0g38/bff7g26/8ff0fffff6g19/"]

/-- Packed bitset 71 in the quad geo8r09neg y certificate. -/
noncomputable def certificateQuadGeo8R09NegYMask71 : Nat := sunMask% [
  "bbffff7g30/bg16/bfffff3g59/7fffff7g102/5ff7ff2fffff7g47/3g11/bg17/7ff7ffag23/ag29/bg23",
  "/cff7fffff5fffff7g59/6g110/efffffcg11/efffffeg17/eg38/efffffbg23/cg19/7fffff7g39/7g13/",
  "77g22/77ffdfffffff77g22/7fff7f7fff7g13/aeg16/aeffbg13/beg16/affffffeg38/bg29/bg19/7g24",
  "/eff7f7g17/7g35/7fffffffff7g14/cff5fffff5f7g17/77ffff7g11/7dff7ffffffff7fffff7ffffffff",
  "dfffffff77g29/5fffff7ffff77ff7g25/7fff7g35/bg71/ag23/eg11/bg157/aeg16/2dff2fffffff33ff",
  "bf3affffffffbg37/b9ffff2bffaf3fff7g13/ebff3g25/77g16/7dg34/7fffff7g29/77ffff7g237/dg53",
  "/bg29/bg19/bfffffbbfffffbff2g23/0g13/bg23/bdg10/bbg16/ebff0g11/3g176/eg17/3g17/7g29/7g",
  "11/3g17/eg29/bg11/bffffadffafffffff6bg14/efffffff3fffffbbg28/2bffaf3g17/efffef7g23/76g",
  "11/effff7g12/6ff7g11/efffffffbffffff7g22/bfffdff7g26/6fffffdg38/effeg11/3g53/5ffffffff",
  "3ff7g56/bffffebffeg13/e2ffffffffafffffffeefffffbg35/3ffbg19/efffeg163/bfffffeg11/bcg10",
  "/eeffffag17/ag41/bfffbg13/efffbfefffdfffffbg157/33g16/6fff6ffffffff7ff7f33ffffffff9fff",
  "fffff7g29/dffdf2bg23/dff5fffffdf7g17/ag11/bfffffeeffeffffffffbg14/eg37/bdffdffffffffbg",
  "26/dg19/eg12/efffffcg10/eefffffeffffffffdfffffffeg60/dffdg25/77ffff7g11/7dg34/77g35/7g",
  "53/ag11/afffffeg17/affffffff0g38/3ff7g26/8ff0fffff6fffffbg13/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R09NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R09NegYMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R09NegYMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R09NegYMask3
private noncomputable def m2c0 : Nat := certificateQuadGeo8R09NegYMask4
private noncomputable def m3 : Nat := certificateQuadGeo8R09NegYMask5
private noncomputable def m4 : Nat := certificateQuadGeo8R09NegYMask6
private noncomputable def m5 : Nat := certificateQuadGeo8R09NegYMask7
private noncomputable def m6 : Nat := certificateQuadGeo8R09NegYMask8
private noncomputable def m7 : Nat := certificateQuadGeo8R09NegYMask9
private noncomputable def m8 : Nat := certificateQuadGeo8R09NegYMask10
private noncomputable def m9 : Nat := certificateQuadGeo8R09NegYMask11
private noncomputable def m10 : Nat := certificateQuadGeo8R09NegYMask12
private noncomputable def m11 : Nat := certificateQuadGeo8R09NegYMask13
private noncomputable def m12 : Nat := certificateQuadGeo8R09NegYMask14
private noncomputable def m12c0 : Nat := certificateQuadGeo8R09NegYMask15
private noncomputable def m13 : Nat := certificateQuadGeo8R09NegYMask16
private noncomputable def m14 : Nat := certificateQuadGeo8R09NegYMask17
private noncomputable def m15 : Nat := certificateQuadGeo8R09NegYMask18
private noncomputable def m16 : Nat := certificateQuadGeo8R09NegYMask19
private noncomputable def m17 : Nat := certificateQuadGeo8R09NegYMask20
private noncomputable def m17c0 : Nat := certificateQuadGeo8R09NegYMask21
private noncomputable def m18 : Nat := certificateQuadGeo8R09NegYMask22
private noncomputable def m19 : Nat := certificateQuadGeo8R09NegYMask23
private noncomputable def m20 : Nat := certificateQuadGeo8R09NegYMask24
private noncomputable def m21 : Nat := certificateQuadGeo8R09NegYMask25
private noncomputable def m22 : Nat := certificateQuadGeo8R09NegYMask26
private noncomputable def m22c0 : Nat := certificateQuadGeo8R09NegYMask27
private noncomputable def m22c450 : Nat := certificateQuadGeo8R09NegYMask28
private noncomputable def m23 : Nat := certificateQuadGeo8R09NegYMask29
private noncomputable def m24 : Nat := certificateQuadGeo8R09NegYMask30
private noncomputable def m25 : Nat := certificateQuadGeo8R09NegYMask31
private noncomputable def m26 : Nat := certificateQuadGeo8R09NegYMask32
private noncomputable def m27 : Nat := certificateQuadGeo8R09NegYMask33
private noncomputable def m28 : Nat := certificateQuadGeo8R09NegYMask34
private noncomputable def m29 : Nat := certificateQuadGeo8R09NegYMask35
private noncomputable def m30 : Nat := certificateQuadGeo8R09NegYMask36
private noncomputable def m31 : Nat := certificateQuadGeo8R09NegYMask37
private noncomputable def m32 : Nat := certificateQuadGeo8R09NegYMask38
private noncomputable def m33 : Nat := certificateQuadGeo8R09NegYMask39
private noncomputable def m34 : Nat := certificateQuadGeo8R09NegYMask40
private noncomputable def m35 : Nat := certificateQuadGeo8R09NegYMask41
private noncomputable def m36 : Nat := certificateQuadGeo8R09NegYMask42
private noncomputable def m37 : Nat := certificateQuadGeo8R09NegYMask43
private noncomputable def m38 : Nat := certificateQuadGeo8R09NegYMask44
private noncomputable def m38c0 : Nat := certificateQuadGeo8R09NegYMask45
private noncomputable def m39 : Nat := certificateQuadGeo8R09NegYMask46
private noncomputable def m40 : Nat := certificateQuadGeo8R09NegYMask47
private noncomputable def m41 : Nat := certificateQuadGeo8R09NegYMask48
private noncomputable def m42 : Nat := certificateQuadGeo8R09NegYMask49
private noncomputable def m43 : Nat := certificateQuadGeo8R09NegYMask50
private noncomputable def m43c0 : Nat := certificateQuadGeo8R09NegYMask51
private noncomputable def m43c450 : Nat := certificateQuadGeo8R09NegYMask52
private noncomputable def m44 : Nat := certificateQuadGeo8R09NegYMask53
private noncomputable def m44c0 : Nat := certificateQuadGeo8R09NegYMask54
private noncomputable def m45 : Nat := certificateQuadGeo8R09NegYMask55
private noncomputable def m46 : Nat := certificateQuadGeo8R09NegYMask56
private noncomputable def m47 : Nat := certificateQuadGeo8R09NegYMask57
private noncomputable def m48 : Nat := certificateQuadGeo8R09NegYMask58
private noncomputable def m49 : Nat := certificateQuadGeo8R09NegYMask59
private noncomputable def m50 : Nat := certificateQuadGeo8R09NegYMask60
private noncomputable def m51 : Nat := certificateQuadGeo8R09NegYMask61
private noncomputable def m52 : Nat := certificateQuadGeo8R09NegYMask62
private noncomputable def m53 : Nat := certificateQuadGeo8R09NegYMask63
private noncomputable def m54 : Nat := (sunMask% ["g4320/"])
private noncomputable def m55 : Nat := (sunMask% ["g4320/"])
private noncomputable def m56 : Nat := certificateQuadGeo8R09NegYMask64
private noncomputable def m56c0 : Nat := certificateQuadGeo8R09NegYMask65
private noncomputable def m57 : Nat := certificateQuadGeo8R09NegYMask66
private noncomputable def m58 : Nat := certificateQuadGeo8R09NegYMask67
private noncomputable def m59 : Nat := certificateQuadGeo8R09NegYMask68
private noncomputable def m60 : Nat := (sunMask% ["g4320/"])
private noncomputable def m61 : Nat := (sunMask% ["g4320/"])
private noncomputable def m62 : Nat := certificateQuadGeo8R09NegYMask69
private noncomputable def m63 : Nat := certificateQuadGeo8R09NegYMask70
private noncomputable def m64 : Nat := certificateQuadGeo8R09NegYMask71
private noncomputable def m65 : Nat := (sunMask% ["g4320/"])
private noncomputable def m66 : Nat := (sunMask% ["g4320/"])
private noncomputable def m67 : Nat := (sunMask% ["g4320/"])
private noncomputable def m68 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [9955, 157742, 102994, 52530, 48813, 48213, 66776, 69673, 27056, 220091, 180173, 310124, 100780,
    301592, 195245, 239547, 45185, 293770, 78926, 125487, 63175, 279562, 111537, 100663, 193322,
    64448, 26752, 266352, 285629, 27226, 157826, 68311, 44637, 268024, 94081, 199364, 142043,
    94299, 69875, 53452, 142076, 10367, 44576, 199420, 128496, 111322, 27717, 293182, 79400,
    233561, 221352, 52629, 10650, 147124, 303832, 682, 300189, 64613, 331584, 10731, 115486,
    280755, 287201, 138733, 53608, 221954, 315696, 163352, 142162, 36040, 49976, 44104, 10561,
    94622, 150971, 125760, 150545, 42606, 139320, 70473, 242274, 228031, 327124, 108829, 125216,
    10894, 107105, 61642, 784, 235289, 179236, 259361, 80279, 210910, 357138, 52728, 267658,
    61803, 115852, 319307, 208783, 49405, 150582, 49409, 161811, 319325, 385134, 268083, 195219,
    35123, 299011, 63307, 104486, 300270, 150442, 150495, 104425, 53998, 158905, 266477, 79949,
    64914, 44767, 284659, 189481, 109464, 64395, 80561, 108754, 49882, 107966, 35264, 1119, 63277,
    80361, 115760, 70779, 27937, 12163, 38979, 70879, 112497, 240976, 128730, 71014, 299071,
    290980, 68535, 1744, 325737, 151318, 13913, 28944, 331644, 101344, 221166, 159115, 82113,
    361565, 313064, 82242, 175916, 103703, 254937, 151556, 223634, 123372, 188315, 104641, 236723,
    222717, 159007, 200122, 193562, 114996, 261343, 2707, 71759, 331623, 294246, 400881, 82097,
    294479, 315712, 127779, 103660, 255670, 255715, 4063, 40090, 160913, 13170, 243654, 158608,
    152163, 266760, 254978, 139409, 73097, 130210, 80879, 14282, 117466, 317661, 54977, 129529,
    130086, 127698, 12610, 200791, 180409, 293230, 180525, 140115, 314956, 112416, 12712, 97403,
    211061, 272584, 170145, 188248, 3826, 236481, 46297, 136656, 375453, 284807, 81831, 200934,
    226563, 206351, 310198, 250287, 81964, 54140, 13834, 201623, 179437, 49750, 30864, 159052,
    43041, 160831, 209110, 13014, 198516, 2264, 14140, 73057, 223309, 208286, 124973, 71457,
    46859, 80891, 242425, 315082, 83420, 311585, 140722, 112812, 244066, 218323, 301971, 3500,
    320114, 162344, 4893, 325804, 46634, 361425, 303227, 250717, 223451, 325243, 325310, 131341,
    205810, 325813, 201463, 285452, 97281, 303975, 331692, 103421, 180572, 96245, 128646, 286828,
    36239, 49732, 185805, 13628, 300373, 200948, 300395, 186375, 180596, 36251, 168901, 112680,
    163867, 63350, 68445, 164079, 177404, 2963, 164120, 322567, 54908, 63245, 222643, 131662,
    16481, 170240, 302320, 168596, 84517, 35708, 312972, 17859, 31208, 83172, 181365, 357179,
    290916, 282643, 248287, 282669, 402660, 243867, 302169, 143348, 74423, 83449, 312692, 5414,
    236838, 4275, 98005, 50934, 316710, 105604, 15431, 50988, 4559, 4655, 46508, 82685, 5572,
    304878, 170485, 131130, 206680, 397885, 164342, 262149, 300553, 229796, 255953, 108858, 14586,
    281060, 46614, 124989, 83851, 83865, 14625, 325062, 171040, 55396, 54688, 200592, 47120,
    85324, 201396, 51156, 84092, 171119, 143657, 55537, 294415, 16230, 105232, 30574, 200721,
    74090, 206189, 279426, 112855, 223512, 282711, 98399, 103872, 84301, 228141, 111371, 81840,
    116302, 329647, 112469, 211870, 303187, 211934, 84431, 140378, 162156, 159207, 153156, 83127,
    123712, 241244, 115064, 170317, 244315, 72379, 143934, 143308, 55714, 65383, 123396, 325287,
    3067, 43172, 56348, 181378, 149212, 48561, 152475, 55854, 379425, 294795, 190151, 107495,
    72537, 179522, 288308, 304813, 166365, 4435, 31351, 14489, 201296, 249534, 315731, 316934,
    31468, 105684, 272945]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [46539, 132153, 331675, 136879, 108330, 151946, 151961, 85026, 152000, 412513, 364970, 212403,
    123798, 126315, 209372, 123435, 331551, 117202, 141000, 327336, 294380, 29189, 4976, 260638,
    50335, 195440, 123468, 123472, 98407, 364380, 29899, 212214, 273019, 116864, 389400, 97733,
    97769, 83212, 107404, 151670, 153212, 102178, 300491, 140777, 66811, 29038, 188500, 73738,
    31340, 201289, 368312, 170897, 209234, 43251, 159451, 151861, 344142, 200522, 31507, 147512,
    15705, 62419, 147840, 244159, 140523, 16019, 40463, 163272, 117264, 294385, 126397, 316732,
    394456, 315786, 244471, 144931, 302191, 213155, 133150, 337445, 292578, 18761, 251023, 191071,
    401007, 285008, 362619, 315816, 118572, 404120, 402760, 325852, 251098, 133338, 383602,
    331839, 315194, 295593, 331845, 315204, 201857, 255070, 323055, 86715, 133411, 256276, 305400,
    401069, 188679, 426148, 57001, 312315, 182267, 86904, 258651, 419387, 331930, 235803, 145617,
    57152, 383211, 285056, 57189, 145691, 253084, 424273, 331974, 47294, 138013, 334958, 374477,
    102450, 320287, 188722, 389879, 332031, 334689, 305674, 223926, 330414, 332047, 207001,
    148817, 208571, 124084, 228463, 57483, 57517, 65942, 133827, 57521, 388341, 133848, 191296,
    41535, 194578, 202622, 220925, 336035, 332163, 327768, 332211, 171938, 146252, 332265, 245122,
    57817, 332281, 323439, 357280, 167703, 332316, 274865, 325967, 98945, 412529, 363902, 182912,
    219152, 306065, 389252, 179655, 248401, 74882, 106248, 249802, 332374, 234316, 119107, 98992,
    323568, 258712, 323611, 411325, 57883, 388479, 374856, 7047, 128080, 258735, 358343, 349234,
    88215, 110685, 318205, 291820, 407940, 301011, 119326, 106259, 231132, 227328, 283485, 332517,
    58323, 214495, 235583, 192027, 332550, 44457, 234344, 332611, 330048, 58535, 21716, 260575,
    328025, 332652, 275361, 260581, 88883, 316959, 395794, 332703, 326037, 388556, 332716, 172985,
    126685, 207432, 271856, 183630, 124181, 289221, 358558, 382801, 173089, 419633, 384673,
    332736, 208382, 430308, 33154, 259903, 320317, 119958, 264169, 401435, 99210, 165188, 59032,
    33199, 154931, 338913, 22318, 220281, 275741, 316449, 407272, 22400, 384961, 33382, 22469,
    352942, 412782, 235180, 173377, 285120, 332812, 257234, 316784, 417277, 332838, 99324, 314060,
    245820, 360840, 22797, 353010, 257309, 215303, 332905, 332940, 332949, 162669, 328584, 388586,
    177752, 281235, 23028, 276027, 173795, 348296, 429115, 418952, 23165, 388608, 369502, 411892,
    416968, 238314, 406892, 128324, 8681, 120860, 90553, 110964, 405127, 8799, 173951, 432731,
    332960, 289374, 343742, 192717, 332988, 184277, 192748, 380854, 333002, 203526, 269249,
    270533, 174059, 322133, 342324, 51734, 121127, 429140, 90608, 307299, 297301, 361033, 9168,
    215742, 215752, 195109, 9206, 203711, 203749, 23729, 23746, 349544, 349607, 429154, 360129,
    422729, 68067, 349646, 321809, 166641, 421851, 276530, 326188, 232203, 333119, 33624, 318728,
    418504, 177231, 33634, 174353, 364941, 333136, 37297, 166693, 303732, 91240, 370274, 333152,
    91265, 297561, 333178, 197208, 121421, 333189, 66090, 329033, 208600, 48392, 48403, 33730,
    9600, 333225, 160144, 404577, 339586, 210471, 166735, 204275, 178740, 310403, 307823, 179916,
    77438, 429172, 216380, 24611, 103998, 48746, 219614, 330652, 291294, 238585, 146308, 146325,
    134356, 216487, 300158, 238594, 315481, 388751, 246582, 77998, 371238, 216577, 385465, 324619,
    216629, 216662, 225937, 336901, 129641, 141561, 386957, 368176, 386171, 388788, 253488,
    388816, 78231, 52096, 326281, 324659, 188069, 25347, 165625, 134878, 258081, 318978]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -2, 1) (1, 0, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [298190, 298204, 333344, 315648, 368238, 259025, 25534, 204623, 122369, 333372, 409755, 285377,
    92735, 315507, 238952, 405236, 258113, 260002, 185339, 378683, 232985, 324808, 269808, 333411,
    233022, 375569, 217012, 424963, 392568, 106805, 66177, 157226, 429186, 62904, 333461, 157258,
    330708, 149780, 135410, 360279, 138516, 135426, 392026, 141772, 383219, 169366, 333519,
    239189, 165793, 61230, 333542, 333567, 126884, 246927, 247655, 374632, 139797, 403174, 175478,
    357470, 100371, 240342, 333578, 93449, 122728, 161206, 66264, 429218, 100487, 333648, 388937,
    249456, 324933, 66294, 227957, 375597, 353697, 423476, 149884, 26398, 78597, 329597, 302970,
    258380, 227793]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -2, 1) (1, 0,
  1) c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -2, 1) (1, 0, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2c0 : List Nat :=
  [43, 315669, 26617, 37543, 157744, 34400, 105, 100653, 34505, 108705, 53431, 48478, 43589,
    260689, 46038, 48883, 157810, 123048, 150257, 285, 34684, 26853, 43855, 64468, 10491, 69367,
    269869, 270368, 112121, 34620, 397, 38869, 115415, 94014, 34707, 124440, 68245, 103036,
    310419, 312790, 10395, 94127, 42766, 529, 94320, 104089, 123060, 303877, 315968, 249574,
    269597, 266524, 208678, 147204, 335144, 287355, 27804, 136240, 300278, 266506, 150680, 227,
    107781, 479, 300229, 266641, 49127, 112049, 150430, 109187, 10601, 129455, 303795, 70107,
    368869, 368545, 158125, 260992, 39319, 80291, 310711, 125703, 150853, 11037, 11828, 70857,
    39557, 42974, 236313, 39446, 139954, 252755, 115691, 27570, 35084, 79627, 272419, 63323,
    258414, 53718, 236082, 10915, 129993, 28372, 267674, 80113, 45869, 293949, 269631, 11126,
    150786, 72783, 49576, 101543, 80510, 150950, 260868, 34849, 63280, 30721, 36016, 39654,
    243597, 211842, 82975, 44194, 39744, 188444, 294000, 80081, 268255, 95331, 101085, 45391,
    124517, 281645, 28544, 95534, 1698, 61771, 158151, 268140, 12774, 211788, 81932, 81947,
    198212, 341063, 66530, 301625, 105435, 300464, 4131, 143387, 186416, 159280, 16801, 344126,
    4852, 17208, 47033, 319407, 35022, 260920, 160790, 3702, 28512, 129971, 199753, 111849, 53806,
    286832, 151023, 280388, 208182, 185745, 13415, 294281, 304124, 193926, 260216, 130304, 13520,
    109675, 357486, 68425, 142925, 320596, 158973, 151392, 128774, 54264, 81257, 405396, 285693,
    71715, 400381, 55672, 229469, 30930, 95886, 71946, 82311, 176048, 108965, 400907, 209611,
    116787, 104974, 50632, 218233, 218248, 14381, 113124, 72366, 262039, 291366, 65059, 162197,
    123769, 73530, 116951, 105555, 310249, 30061, 84839, 151799, 17035, 169285, 315033, 161023,
    85016, 132231, 41186, 40384, 181106, 159533, 302677, 144539, 143664, 206160, 84235, 85554,
    149101, 181217, 303084, 30675, 267225, 74580, 10779, 128638, 49892, 1592, 101588, 101088,
    70560, 37979, 266674, 222036, 130110, 104626, 14720, 248873, 124959, 322520, 1907, 254922,
    247117, 206266, 253875, 269650, 222781, 277908, 39711, 45312, 81183, 151427, 37946, 314983,
    300585, 115970, 13781, 290125, 343933, 346734, 209080, 55611, 2786, 36277, 36315, 201676,
    241312, 71384, 73010, 209560, 151505, 373565, 291580, 255325, 73076, 67457, 130048, 316689,
    81574, 35682, 36431, 300630, 226613, 153111, 95963, 300445, 178963, 176100, 31191, 229891,
    322611, 190367, 82531, 112739, 84556, 65366, 48548, 170041, 175933, 125846, 211977, 348518,
    40878, 15216, 351922, 16757, 73636, 29991, 313081, 252866, 16890, 15304, 334476, 61937, 67235,
    201253, 180716, 16918, 197661, 301944, 229567, 295038, 36567, 268430, 163240, 35732, 143451,
    178338, 38400, 132171, 82695, 375464, 179578, 262166, 85847, 282596, 38527, 223459, 161631,
    40500, 110344, 105215, 18142, 74026, 158879, 302561, 334918, 55574, 313150, 206193, 168974,
    182009, 86405, 56726, 227009, 18725, 313257, 86491, 110442, 365613, 425113, 365637, 375870,
    413441, 316253, 310952, 313321, 243217, 234095, 311295, 191088, 283087, 401102, 191123,
    274390, 133537, 310819, 423201, 376384, 110606, 182794, 134003, 87820, 128993, 20613, 182864,
    327811, 164819, 214239, 159680, 291755, 296272, 415122, 227208, 303399, 172307, 418776,
    154012, 364531, 418797, 306284, 7153, 254206, 7693, 21904, 22355, 22377, 192438, 33359, 59224,
    22446, 328309, 352918, 106424, 275942, 184071, 285840, 315915, 394840, 238251, 372313, 128351,
    419594, 372345, 393243]
private theorem eq2c0 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -4, 3) (1, 0, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [161715, 33529, 60106, 184419, 335065, 174275, 297376, 232446, 370319, 204227, 91457, 297757,
    307772, 204344, 371504, 386247, 91620, 315941, 246615, 422786, 232783, 399428, 430932, 292065,
    122202, 142585, 49066, 314645, 78526, 122457, 298304, 334153, 404756, 93020, 334166, 329331,
    62934]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -4, 3) (1, 0, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -4, 3) (1, 0, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [100633, 37654, 94228, 34447, 68234, 27164, 43676, 107092, 10091, 124464, 235277, 69737, 94048,
    53515, 178919, 111563, 205469, 27788, 28703, 109442, 253609, 64491, 69788, 126932, 10473,
    79251, 48251, 39433, 34490, 103011, 26741, 303104, 70080, 11696, 222010, 282296, 100752,
    303769, 68339, 279276, 48875, 11067, 35117, 104547, 243543, 4746, 334858, 27124, 64038, 94941,
    12122, 49636, 43923, 61722, 68517, 70647, 125155, 271515, 42911, 201019, 181280, 180876,
    218318, 126295, 66357, 28050, 115745, 1262, 123244, 108382, 11254, 39879, 1238, 972, 45305,
    208717, 29341, 369120, 357752, 348626, 177325, 158320, 270911, 338082, 14145, 227823, 169951,
    138756, 211956, 55744, 412968, 125265, 118057, 130817, 236872, 159363, 28646, 15624, 367117,
    153065, 62083, 171572, 113890, 415953, 149595, 391672, 413138, 274881, 299651, 253216, 345177,
    257212, 8109, 235059, 302210, 337740, 240630, 114604, 317014, 307827, 106755]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -8, 7) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [69647, 26665, 69618, 100633, 34518, 94228, 199404, 37654, 10091, 107092, 45719, 124464, 78866,
    70001, 78861, 27164, 69737, 178919, 10473, 64491, 39433, 34490, 299007, 148687, 94941, 211460,
    222010, 34667, 282296, 126932, 303769, 27700, 279276, 11067, 11696, 49110, 4746, 56025,
    205395, 48513, 764, 28050, 217729, 71091, 123244, 43923, 95652, 115829, 287448, 125155,
    181280, 4254, 126295, 27124, 66357, 28505, 12334, 68517, 95023, 11254, 39879, 163790, 80078,
    96213, 170656, 169860, 54817, 12805, 117405, 169681, 40062, 351901, 169951, 270109, 29908,
    55744, 412968, 300350, 118057, 40306, 218318, 159363, 181681, 36596, 105109, 309147, 15624,
    367117, 153065, 5251, 62083, 208322, 237039, 362633, 415953, 149595, 397569, 391672, 19713,
    278408, 405118, 114604, 405224, 360201, 93132]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -8, 5) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [26665, 69618, 136219, 94228, 37654, 63129, 157842, 107092, 199404, 64535, 45719, 69737, 27164,
    69788, 78860, 34561, 10473, 61678, 53515, 49360, 78866, 385419, 253609, 26995, 222010, 48251,
    34490, 53409, 48513, 148687, 101558, 104547, 70306, 68274, 211460, 279276, 12122, 11067,
    35117, 260931, 12805, 64491, 1507, 71091, 43923, 11696, 68517, 115829, 39879, 125155, 36112,
    327196, 104879, 284750, 354418, 4254, 370683, 66357, 189311, 1134, 44090, 1467, 158424, 37904,
    243543, 80078, 369120, 54817, 45485, 178116, 12428, 54460, 158594, 261407, 227823, 259193,
    249591, 116498, 118057, 40306, 236872, 339707, 159363, 270953, 126295, 223074, 153065, 356706,
    18997, 310615, 391672, 334687, 234238, 365899, 182974, 253188, 299651, 428010, 427474, 240630,
    386626, 106755]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -8, 5) (1, 0, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [93891, 112235, 69618, 34447, 68234, 157842, 94228, 43676, 63129, 136219, 69788, 26995, 53515,
    178919, 27788, 94837, 26741, 40565, 52571, 49360, 217632, 157947, 10473, 61678, 385419, 53409,
    287317, 70080, 48251, 27124, 68339, 279276, 1101, 11067, 104547, 260931, 4746, 66357, 148687,
    1507, 49636, 35117, 44090, 61722, 266598, 45305, 217585, 112936, 271515, 201019, 340929,
    322710, 180020, 180876, 118057, 334858, 370683, 3515, 68278, 115745, 151035, 108382, 198628,
    208247, 70647, 1238, 972, 243543, 369120, 357752, 250177, 348626, 158320, 270911, 54460,
    227823, 149009, 284750, 259193, 14398, 211956, 83365, 354418, 412968, 376081, 218318, 284887,
    131113, 158848, 367117, 153065, 186737, 362632, 391672, 334687, 274913, 214397, 299651,
    253216, 317480, 257212, 8109, 302210, 326127, 114604, 345756, 106755]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -8, 7) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [43, 66873, 69647, 26665, 69618, 37543, 100653, 157744, 34400, 105, 34505, 108707, 10097, 10091,
    64491, 46038, 285, 48478, 124440, 266321, 78866, 26853, 308, 27164, 43589, 269869, 397, 69737,
    37654, 126932, 10132, 157810, 48513, 107092, 150257, 310417, 123060, 34561, 45719, 34490,
    34620, 299007, 103036, 109187, 42766, 479, 107781, 10395, 26792, 227, 104089, 260729, 37691,
    34667, 300229, 211460, 210778, 95023, 70306, 48493, 150430, 277848, 293838, 125703, 841,
    368869, 368545, 72783, 71091, 169230, 1467, 53718, 115691, 125155, 80078, 28025, 269597,
    12334, 11696, 268140, 222010, 314940, 375409, 205395, 3702, 158125, 10601, 198486, 293949,
    79627, 280388, 79806, 139954, 317565, 37997, 181267, 291580, 10779, 35022, 294000, 49576,
    80510, 34849, 30721, 1639, 68517, 281645, 267674, 39879, 61771, 945, 217695, 44860, 27915,
    260920, 217729, 1592, 101588, 101085, 53806, 45391, 70560, 151023, 28410, 39557, 1800, 163790,
    185745, 112049, 36112, 140068, 268112, 12805, 400381, 266995, 137018, 400907, 143107, 73076,
    284750, 13385, 73614, 302650, 40306, 273499, 56025, 304904, 160790, 150786, 28505, 49892,
    150853, 101068, 199753, 111849, 107982, 28714, 13423, 304124, 96192, 196487, 170656, 322520,
    302499, 169860, 1907, 247117, 130403, 36172, 211788, 29573, 304677, 45485, 177958, 249719,
    46340, 178116, 82046, 36277, 169681, 55670, 71384, 82311, 304258, 209560, 61910, 280786,
    97641, 270109, 36431, 29908, 177086, 268671, 189795, 162197, 294599, 344126, 43220, 181681,
    315033, 132171, 41186, 304573, 313034, 110344, 85554, 208322, 237039, 128630, 11037, 43923,
    101088, 70857, 266641, 53902, 37904, 127502, 136526, 188269, 112415, 104626, 14720, 101271,
    206266, 222781, 277908, 117405, 314983, 285693, 81947, 346734, 71725, 300604, 104879, 197265,
    50478, 4010, 40062, 95845, 270764, 351901, 128657, 38040, 176056, 149152, 149949, 316689,
    300630, 73215, 95963, 218233, 180850, 113124, 218265, 228243, 101981, 14437, 322611, 190353,
    85631, 15187, 320665, 139461, 4254, 116951, 243881, 29991, 84774, 16882, 74535, 180716,
    229567, 267071, 67279, 4571, 244104, 36567, 333750, 36596, 236902, 315103, 17208, 179572,
    132289, 201363, 40384, 159533, 262166, 85847, 46684, 282596, 38527, 113505, 105215, 74026,
    367117, 206160, 138863, 150126, 36856, 5251, 303084, 206193, 168974, 56726, 274121, 315148,
    335165, 322979, 413441, 310952, 213346, 234095, 247361, 254741, 244788, 425150, 397569,
    320421, 310793, 274386, 57111, 133537, 270487, 356924, 19713, 194593, 335238, 115274, 333926,
    6764, 134003, 20458, 388393, 329763, 283270, 182864, 302380, 291755, 296272, 153783, 153828,
    392134, 303399, 219191, 182974, 74910, 364531, 329983, 349260, 154155, 369833, 306284, 418809,
    58395, 21552, 278408, 21904, 155440, 431781, 8571, 372313, 405118, 307126, 372345, 195010,
    186573, 370319, 307772, 329111, 77585, 356435, 254225, 389328, 342568, 299837, 269377, 431628,
    301718, 425751, 246615, 324645, 406321, 292065, 397706, 375639, 60976, 33905, 78526, 424630,
    122459, 298304, 234813, 138987, 93020, 350129, 34092, 93112, 93132, 34242, 217370, 298842,
    129653]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -4, 1) (1, 0, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26617, 315669, 160675, 78861, 178919, 94228, 34684, 26689, 69367, 64468, 43855, 312790, 10473,
    38869, 112121, 303877, 124464, 27138, 53431, 94014, 70001, 79378, 266524, 39433, 42523, 11899,
    270368, 148687, 249574, 129455, 11828, 26911, 315968, 115415, 27700, 123244, 36016, 105555,
    403202, 287355, 80081, 35084, 300278, 11067, 95652, 28544, 63323, 1218, 42974, 258414, 193926,
    158973, 44198, 312892, 181280, 142262, 244009, 270412, 309147, 161023, 11126, 35053, 95547,
    260992, 80291, 221125, 405396, 286959, 211842, 241312, 71946, 73010, 169951, 126090, 226613,
    153111, 127604, 55744, 262039, 300464, 412968, 300350, 16757, 16787, 310249, 16918, 159363,
    3283, 126295, 38400, 82695, 85016, 40500, 149101, 153065, 62083, 5754, 86405, 118538, 362633,
    145341, 19189, 191088, 149595, 198921, 310819, 126601, 110606, 358177, 87820, 341620, 274881,
    159680, 415122, 368449, 418797, 335065, 315941, 405224, 25265, 335468, 25436, 284396, 360201,
    404756, 265885, 62934]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -8, 3) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [69606, 38773, 34329, 195208, 160675, 34684, 217471, 43709, 26911, 26689, 63112, 69367, 155,
    27138, 124464, 64535, 157964, 70001, 26654, 34655, 115400, 44554, 148673, 27334, 284639,
    285984, 115415, 293814, 293850, 30700, 1181, 105555, 42523, 100740, 158082, 79646, 11828,
    44090, 163889, 42974, 252755, 260931, 72048, 181280, 142262, 4239, 305030, 31908, 61749,
    35053, 68497, 1164, 70980, 95547, 303062, 322487, 221125, 286959, 327196, 67387, 211842,
    73010, 83033, 299487, 163429, 229891, 300464, 116498, 300350, 4160, 16787, 310468, 310249,
    180676, 137357, 346772, 270412, 40500, 153065, 313151, 118538, 337786, 110606, 341620, 274881,
    396918, 368449, 253188, 424344, 415530, 335468, 284396, 396662, 26463]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -8, 1) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [38773, 195208, 34329, 52544, 37509, 160675, 217471, 94234, 199404, 79101, 136219, 34655, 26654,
    26689, 27138, 157964, 64535, 115400, 94320, 70001, 114947, 44090, 43709, 11828, 42745, 284639,
    44554, 30700, 12122, 35053, 189311, 158082, 70980, 208784, 80291, 27570, 193926, 285984,
    94441, 249574, 1164, 163889, 95547, 29428, 327196, 142262, 144031, 305030, 201443, 244182,
    31908, 1543, 1507, 11067, 37979, 260931, 303062, 83033, 299487, 236636, 163429, 181649, 16787,
    270412, 262138, 370683, 304543, 108459, 36823, 40500, 211206, 258584, 326709, 310615, 113937,
    213550, 198921, 210828, 302704, 368449, 253188, 424344, 312487, 7754, 252701]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [315665, 136219, 78860, 48883, 34684, 270370, 529, 10491, 199404, 64535, 53431, 112121, 303876,
    94320, 68245, 38869, 70001, 42745, 114947, 266524, 27570, 42951, 247086, 94014, 27334, 129455,
    11828, 44090, 266506, 136366, 284639, 315968, 61678, 66357, 12122, 1507, 260931, 80291,
    211842, 39118, 80081, 28512, 35084, 1164, 163889, 28544, 63323, 39446, 258414, 35453, 369120,
    193926, 200911, 320596, 158973, 151392, 229300, 73010, 83033, 71442, 370683, 249574, 45869,
    189311, 11067, 39148, 104619, 95534, 208182, 42974, 260992, 142925, 81769, 54817, 327196,
    300587, 241312, 71946, 66530, 226612, 153111, 96739, 31191, 181649, 72366, 262039, 300464,
    116498, 16801, 14474, 295038, 4852, 85016, 322359, 201443, 149101, 55574, 267225, 62083,
    365613, 310615, 313321, 191088, 310819, 423201, 110606, 358177, 87820, 20613, 415122, 253188,
    418797, 7693, 423347, 396398, 243059, 335065, 422786, 405382, 404756, 62934]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12c0 : List Nat :=
  [69618, 157744, 63129, 66873, 26665, 136219, 48478, 266321, 64535, 199404, 43595, 270370, 38931,
    308, 46038, 269869, 78860, 35173, 136228, 10132, 125131, 43776, 70214, 514, 79101, 34561,
    48513, 34490, 34620, 45719, 37583, 104089, 310417, 94441, 322417, 315968, 303876, 272002,
    49360, 28173, 158077, 285673, 109370, 333715, 104162, 369532, 136366, 114947, 277848, 80078,
    319342, 27763, 300229, 188238, 115691, 260931, 205395, 106984, 100697, 270032, 1312, 286077,
    80291, 27570, 66357, 303762, 49329, 35018, 101005, 35084, 95331, 49916, 281645, 140037,
    287973, 175805, 272391, 39110, 72783, 44090, 95416, 895, 53718, 163741, 129156, 52803, 208843,
    208784, 103225, 79702, 28512, 39148, 104619, 53894, 320059, 945, 115745, 80510, 189311, 1134,
    199753, 124517, 115912, 136347, 139954, 45984, 222297, 28466, 101558, 150844, 39553, 1034,
    34898, 273304, 196535, 29855, 1592, 34849, 30721, 111849, 286834, 169230, 37979, 158424,
    37904, 158151, 68548, 36112, 97469, 327196, 67409, 284716, 166285, 151461, 83033, 82354,
    96539, 400907, 31019, 284750, 341015, 40306, 237224, 12122, 1543, 35980, 1507, 101571, 1520,
    11067, 1164, 101088, 1639, 267674, 1698, 142998, 188269, 369120, 14720, 29428, 81769, 320596,
    302518, 12805, 187082, 104877, 169709, 36300, 317590, 180020, 151185, 71359, 55672, 84399,
    226827, 95886, 151477, 299241, 357217, 110076, 291570, 80847, 143107, 158663, 206601, 220816,
    65059, 40966, 414042, 74535, 4508, 262138, 273499, 319407, 288142, 144399, 250548, 294740,
    128638, 101068, 63280, 115829, 80899, 127502, 54108, 196487, 322520, 270776, 2471, 64987,
    200911, 327176, 180547, 253875, 130424, 143055, 54817, 72826, 310212, 180491, 229300, 280911,
    185813, 167266, 304683, 285693, 81932, 300587, 284703, 290125, 178116, 400381, 282507, 186912,
    16415, 269674, 248003, 158594, 176056, 268562, 280786, 217695, 13302, 244298, 36431, 181649,
    165869, 322611, 249591, 175933, 116498, 354418, 65086, 374603, 17959, 164595, 116951, 294599,
    84805, 43220, 30018, 110190, 4528, 229583, 321298, 55877, 158804, 151932, 4852, 370683,
    212393, 313034, 98177, 181106, 262182, 144341, 132433, 261816, 137539, 112835, 62482, 137589,
    201443, 74026, 85459, 244182, 223074, 55574, 208322, 68497, 71042, 12665, 130403, 142133,
    322536, 151427, 45485, 81406, 164132, 38040, 138764, 322605, 261920, 284762, 180876, 113124,
    218265, 167430, 242352, 277972, 96739, 221387, 282575, 72366, 143269, 73397, 262039, 65427,
    419464, 212015, 292948, 41034, 252866, 365432, 14474, 339707, 46475, 30112, 125993, 267886,
    267071, 4512, 367308, 143408, 270953, 4679, 194224, 84926, 333750, 117081, 218342, 143451,
    85016, 132221, 209652, 190435, 322359, 209314, 36729, 262166, 15835, 110294, 85223, 117850,
    190490, 185886, 181563, 85266, 98264, 62455, 144424, 55442, 187830, 327359, 162372, 218164,
    144539, 30628, 30675, 271427, 117333, 393710, 86302, 248695, 285527, 182064, 287048, 423930,
    372164, 211206, 322979, 310615, 86548, 213346, 191123, 230516, 397569, 196856, 234206, 211219,
    419947, 254545, 422129, 263118, 323175, 423656, 224025, 224035, 20023, 213802, 389215, 111754,
    389225, 202601, 210828, 394315, 333926, 67728, 20458, 405101, 20613, 182864, 389244, 388405,
    327811, 415122, 392134, 398816, 182974, 253163, 389279, 224665, 404350, 253188, 289035,
    312487, 405970, 416533, 336155, 254212, 33002, 162586, 187252, 281723, 58856, 356102, 394840,
    372313, 189421, 334041, 372345, 195010, 243059, 77058, 428139, 366411, 328809, 174275, 321112,
    429051]
private theorem eq12c0 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -4, 1) (1, 0, 1)
  c12c0 = m12c0 := by decide +kernel
private noncomputable def c12c450 : List Nat :=
  [307435, 121247, 210430, 412328, 370319, 297747, 232514, 403663, 216280, 366494, 384285, 386626,
    77585, 254225, 249298, 249313, 349917, 257748, 354363, 422754, 279972, 403705, 121950, 331269,
    407377, 134528, 368142, 284292, 425751, 219776, 285281, 325490, 225990, 146473, 235918,
    308118, 33831, 397706, 210529, 66766, 375638, 162861, 405382, 324750, 342945, 281543, 141690,
    298304, 100221, 234813, 382857, 138987, 308485, 146787, 319090, 334166, 239242, 239267,
    374517, 354369, 337068, 93374, 242763, 135832, 282074, 327098, 334191, 252701, 260556, 302940,
    124338, 325599, 375225, 335405, 175682]
private theorem eq12c450 : m12c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -4, 1) (1, 0,
  1) c12c450 = m12 := by decide +kernel
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -4, 1) (1, 0, 1)
  (c12c0 ++ c12c450) = m12 := (fastChain eq12c0 eq12c450)
private noncomputable def c13 : List Nat :=
  [43, 93891, 315665, 105, 37543, 34505, 53431, 285, 10491, 529, 27164, 125501, 68274, 64491,
    94320, 107092, 397, 68245, 260719, 109187, 61678, 458, 53409, 53515, 108705, 269589, 69788,
    124440, 70306, 236160, 93986, 199221, 157808, 123060, 42951, 211460, 249574, 129455, 42745,
    260729, 39446, 48251, 107896, 63102, 157842, 10395, 26995, 368545, 101543, 158125, 112049,
    150257, 293756, 107781, 103036, 49576, 79627, 39654, 42974, 80113, 164109, 104191, 198486,
    39017, 293949, 80081, 209417, 151023, 28410, 70857, 1800, 61771, 268140, 243543, 151392,
    37946, 13792, 177958, 82138, 82311, 66530, 212449, 273329, 95963, 132171, 56025, 41186, 30284,
    10601, 10779, 217729, 49892, 150768, 11696, 70560, 150979, 28544, 63323, 95534, 142086,
    304124, 193926, 13520, 124959, 142925, 140068, 206266, 222781, 126981, 71725, 340929, 341063,
    169681, 384866, 82082, 40062, 54460, 116729, 73010, 209560, 259193, 108981, 201240, 153111,
    130669, 14411, 229891, 190367, 163187, 73312, 304757, 110144, 143387, 320665, 73636, 193778,
    152603, 36613, 17208, 197517, 40384, 159533, 282596, 38527, 110336, 206160, 149101, 313150,
    356706, 267225, 56726, 274390, 57111, 133537, 310819, 389493, 388393, 87820, 296272, 303399,
    316320, 154012, 364531, 220932, 202892, 21904, 428010, 285840, 238173, 184120, 60106, 403560,
    91457, 307772, 329111, 24532, 134195, 134258, 307971, 235856, 422786, 277432, 64334, 62934]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -8, 3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [43, 37509, 38764, 160675, 166769, 34329, 52544, 105, 26654, 74, 34505, 34400, 108707, 10091,
    10097, 69737, 78866, 124440, 61664, 64491, 126932, 34473, 260749, 61579, 34655, 94320, 299007,
    380, 211460, 37683, 397, 268140, 293934, 403191, 150257, 34884, 28410, 222010, 39446, 112049,
    164109, 43709, 48875, 368545, 226557, 70980, 95547, 1800, 42745, 180245, 116001, 56025,
    260729, 10601, 198486, 49892, 79627, 129888, 151023, 163889, 11505, 1467, 314940, 48493,
    375409, 325690, 193926, 143039, 209443, 140068, 46340, 82046, 82311, 147326, 61910, 269686,
    250443, 302650, 41186, 110336, 284784, 285984, 27915, 10779, 44029, 150786, 95120, 158082,
    53806, 11696, 95534, 28714, 185745, 80043, 235467, 125155, 304124, 36095, 223104, 81072,
    169860, 112967, 268112, 206266, 71725, 300600, 40062, 270764, 209560, 299487, 67457, 130048,
    163429, 341090, 163187, 255768, 180716, 190179, 4571, 73914, 36613, 315033, 108459, 98171,
    30284, 40384, 61976, 282596, 322681, 350929, 208986, 274121, 407671, 326709, 247301, 368371,
    113937, 113999, 19189, 57111, 19713, 388393, 387719, 303399, 371672, 316320, 164956, 183487,
    21904, 411112, 403515, 347528, 423347, 307772, 356435, 426486, 33905, 308756, 355204, 413847]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -8, 1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [69606, 93891, 38764, 34329, 166769, 74, 52544, 42581, 26960, 208466, 125501, 61664, 107004,
    64491, 49303, 380, 211460, 381633, 199668, 79884, 37558, 205426, 34655, 260719, 10383, 125579,
    279255, 26995, 103130, 10851, 48493, 64107, 63985, 403191, 112049, 180289, 142086, 282303,
    254351, 124924, 115632, 127271, 43709, 198486, 368545, 45292, 95120, 11037, 129888, 54023,
    46001, 243534, 243543, 164109, 10601, 39017, 107190, 35840, 150768, 45391, 1671, 104753,
    28714, 107896, 271544, 112967, 143039, 130156, 286943, 116001, 211564, 266775, 196597, 284784,
    26792, 95263, 70980, 70857, 95534, 61771, 53681, 158050, 125155, 325690, 357752, 223104,
    13520, 81072, 2482, 142915, 209443, 247117, 236468, 46279, 201579, 158456, 54112, 13792,
    71725, 163111, 39739, 151139, 82136, 40062, 340888, 169923, 270764, 116729, 14161, 140297,
    269686, 131616, 170760, 341090, 160975, 147677, 83114, 261970, 304757, 110144, 109013, 73560,
    240770, 271595, 15962, 294683, 190544, 211168, 186440, 237205, 199953, 5051, 193848, 72744,
    295009, 313150, 189950, 350929, 112891, 274121, 327674, 240007, 336006, 389493, 371672,
    164896, 164956, 415687, 383922, 425172, 403515, 369249, 204176, 204225, 77374, 195969, 421499,
    423537, 356434, 25945, 61293, 217263, 298675, 308756, 359668]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -8, 1) (1, 0, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [93895, 27, 37509, 315665, 166769, 105, 34505, 74, 42581, 129688, 26816, 26960, 140004, 125501,
    142063, 529, 49303, 37558, 157808, 53409, 69788, 68245, 61678, 34825, 52589, 68278, 129455,
    108705, 279247, 260719, 249574, 397, 123060, 208131, 293957, 64107, 199221, 125579, 39654,
    115632, 34554, 43709, 279255, 54079, 104547, 80113, 68296, 34739, 104075, 26995, 458, 385419,
    45292, 243543, 112049, 211492, 164109, 150257, 380, 42951, 260157, 35117, 124924, 28544,
    303719, 39017, 70801, 150768, 151023, 150979, 199770, 1671, 104753, 79540, 61771, 142086,
    109432, 325690, 80696, 254922, 206266, 151392, 13792, 340929, 163111, 209080, 384866, 39739,
    82136, 116729, 82311, 48315, 41186, 31631, 181543, 368545, 209417, 11696, 123521, 63323,
    54023, 199738, 268140, 166238, 127271, 193926, 13520, 30770, 68425, 286943, 81119, 206388,
    54305, 249719, 55611, 151139, 82082, 217797, 164081, 54460, 142955, 81541, 67457, 35682,
    304757, 55762, 110144, 73560, 40984, 36613, 132171, 152777, 30284, 40384, 15962, 279411,
    123836, 294683, 261837, 186440, 110336, 149101, 193848, 313150, 197796, 56726, 408753, 108533,
    274390, 57111, 295856, 19835, 133694, 333877, 19905, 337495, 114229, 389493, 57936, 154012,
    164956, 220932, 210163, 202892, 336238, 179713, 21904, 203235, 285840, 238364, 204176, 329111,
    235856, 325433, 92416, 78211, 331577]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -8, 3) (1, 0, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [93891, 315669, 26617, 157744, 69618, 63129, 105, 34505, 108705, 45719, 157808, 150257, 35173,
    78860, 38931, 26960, 285, 260719, 43589, 38924, 53409, 136219, 136228, 43855, 529, 205395,
    157842, 270370, 10395, 10491, 69788, 69367, 94400, 70214, 458, 79008, 104075, 269869, 68245,
    64535, 63102, 397, 142063, 68278, 34739, 94320, 49303, 140004, 94837, 123060, 53515, 322417,
    53929, 34825, 249574, 101558, 53770, 109187, 199221, 48251, 319342, 287954, 287347, 125602,
    27804, 39017, 217605, 115632, 161345, 211492, 107781, 93986, 303795, 279276, 10680, 129455,
    335144, 287973, 112049, 109432, 157947, 26995, 66357, 385419, 208784, 68296, 163741, 61678,
    260157, 287317, 125579, 101005, 95331, 150768, 104547, 293957, 53718, 49916, 272419, 286077,
    49360, 310711, 101543, 35084, 1134, 270032, 286832, 108382, 266598, 260906, 1034, 39446,
    103394, 260931, 49568, 125703, 150844, 70801, 35117, 124924, 124517, 63323, 139954, 80113,
    95069, 243543, 45984, 209417, 147229, 150853, 30721, 11067, 111849, 101088, 70560, 1698,
    340929, 217805, 150786, 1507, 151023, 28544, 95534, 208182, 39654, 268140, 166238, 2323,
    36112, 322520, 151392, 223158, 285693, 206388, 67375, 201642, 249719, 12428, 384866, 82082,
    82138, 53004, 71359, 36315, 188444, 30931, 54460, 108965, 83365, 129346, 40306, 3196, 370683,
    132231, 47033, 30284, 63985, 28466, 80081, 28512, 34849, 35980, 140030, 63280, 123521, 115912,
    199770, 1671, 36016, 39553, 37979, 158151, 188269, 369120, 193926, 124959, 30770, 240480,
    286911, 254922, 151427, 226759, 250651, 37946, 327196, 45485, 209080, 322710, 180020, 55672,
    284716, 82311, 176056, 53011, 66530, 291570, 81541, 67457, 284750, 52760, 35682, 50632,
    180850, 73286, 65059, 354418, 110144, 44297, 376081, 16801, 320178, 4852, 85016, 41186,
    181106, 98224, 181543, 144341, 144424, 226540, 55439, 250548, 322661, 187838, 137589, 327359,
    158848, 302677, 144539, 62017, 149101, 356706, 30675, 117333, 74196, 294000, 64162, 115745,
    357752, 13520, 196487, 357486, 12665, 1907, 68425, 81769, 206266, 320596, 250177, 54817,
    116183, 180491, 229300, 209062, 81932, 300585, 13792, 284689, 290125, 300600, 163111, 400381,
    371381, 67409, 151461, 95886, 14145, 248003, 96539, 268562, 299241, 227823, 280786, 169951,
    136591, 294100, 81574, 143152, 17839, 226612, 273333, 95963, 300445, 322605, 110096, 131702,
    229891, 190367, 249591, 112739, 84556, 151649, 72366, 304757, 170041, 73420, 176135, 55762,
    262039, 348518, 116498, 83394, 45533, 4158, 236676, 40966, 40984, 130817, 311182, 48930,
    84974, 193778, 284887, 152603, 169281, 151932, 36613, 132171, 3430, 197517, 315107, 40384,
    159533, 262166, 334193, 190474, 117850, 17451, 294683, 144399, 261837, 210804, 62476, 293544,
    237224, 153531, 61986, 210787, 38527, 105169, 161629, 40500, 110336, 74026, 218164, 223074,
    84235, 282467, 55574, 159593, 186737, 178228, 313150, 267225, 158895, 74580, 84334, 98580,
    182009, 237322, 65800, 56726, 335809, 5824, 5855, 362632, 311480, 401102, 230516, 274390,
    57111, 133537, 241529, 310819, 383500, 271729, 323175, 133694, 182560, 333877, 19905, 337495,
    224025, 111754, 213817, 251399, 87820, 20613, 263583, 327811, 159680, 415122, 274913, 303399,
    154012, 364539, 194776, 254206, 393158, 336238, 259858, 203235, 89218, 203279, 317480, 361511,
    415471, 257212, 328309, 302811, 219419, 389654, 352978, 238052, 326127, 285840, 347969,
    347412, 238251, 184419, 9301, 174275, 297376, 403560, 433523, 204176, 91457, 234591, 204344,
    329111]
private theorem eq17c0 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -4, 3) (1, 0, 1)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [386247, 386626, 235856, 425751, 422786, 329253, 92416, 411295, 235918, 78211, 234813, 33988,
    308485, 334166, 366934, 62934, 334313, 122628, 100358, 354369, 334437, 337068]
private theorem eq17c450 : m17c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -4, 3) (1, 0,
  1) c17c450 = m17 := by decide +kernel
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -4, 3) (1, 0, 1)
  (c17c0 ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [27, 100612, 48162, 37543, 100633, 100653, 34322, 61611, 269597, 34447, 43676, 44557, 112235,
    104191, 68234, 123076, 104089, 46038, 26853, 38869, 103036, 45806, 368545, 52571, 147204,
    115691, 124440, 249500, 28360, 28372, 48618, 267674, 252755, 103212, 39319, 34707, 39126,
    80510, 1101, 79627, 226554, 70857, 42974, 45305, 112936, 151097, 201019, 35018, 11042, 11828,
    150979, 28404, 66980, 151035, 208247, 44805, 28437, 972, 80174, 294281, 247117, 348626,
    405396, 211788, 178116, 39744, 142224, 277884, 175933, 83429, 143387, 334858, 164305, 38400,
    15610, 82695, 161023, 15659, 310264, 171085, 131292, 179951, 41233, 123836, 240435, 261451,
    132680, 105215, 181217, 227009, 253188, 214397, 428225, 224953, 345346, 154866, 89245, 313898,
    184120, 33529, 176551, 260466, 370319, 297757, 385295, 92503]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -8, 7) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [66873, 66316, 37543, 100653, 199404, 34561, 125501, 48478, 53431, 104191, 123076, 269597,
    46038, 288005, 34707, 104089, 27763, 34490, 38869, 26853, 103130, 368545, 125131, 37583,
    186887, 10915, 129156, 147204, 49636, 70857, 45969, 124440, 272002, 34620, 10601, 300229,
    42974, 188238, 39319, 115691, 303719, 103036, 52803, 80510, 79627, 11696, 44090, 281645,
    267674, 115829, 81947, 341063, 96739, 206160, 10779, 11126, 72783, 189311, 158125, 199753,
    1154, 150979, 28404, 39148, 280388, 37904, 127502, 294281, 304683, 54305, 71715, 104879,
    178116, 36277, 73010, 269674, 400907, 143107, 31019, 259193, 209611, 72206, 300630, 218248,
    175933, 300464, 143387, 292948, 73636, 15610, 17208, 179578, 319407, 322371, 186440, 261451,
    282596, 105215, 244182, 181217, 303084, 227009, 423930, 283087, 334940, 296272, 253188,
    345346, 398336, 184071, 184120, 60106, 370319, 297747, 307772, 284292, 298304, 404756, 382857,
    25945, 370620]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -8, 5) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [27, 66873, 48162, 74, 100633, 125501, 61611, 112235, 52571, 34561, 37558, 272002, 104089,
    44557, 266321, 26816, 42581, 38869, 253597, 279856, 34554, 129156, 279255, 368545, 279583,
    115691, 37583, 293192, 10914, 52803, 95416, 37904, 124492, 10634, 80510, 189311, 104753,
    267674, 303719, 193532, 15962, 300229, 28543, 1101, 95120, 68497, 1164, 150979, 158139, 48618,
    39148, 79540, 28437, 80174, 127271, 80696, 282495, 304683, 54305, 178116, 81462, 143107,
    31019, 72206, 175933, 292948, 334858, 261703, 84993, 132221, 212622, 15659, 152777, 132433,
    279411, 123836, 393710, 295856, 253188, 214397, 254838, 428225, 348029, 370319, 265105,
    388897]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -8, 5) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27, 66873, 48162, 100633, 61611, 34322, 125501, 10003, 112235, 48479, 52571, 252724, 123076,
    104191, 44557, 272002, 34707, 26816, 38869, 253597, 205441, 37583, 279856, 10914, 103212,
    10080, 293192, 53757, 48618, 252755, 64583, 30700, 39126, 42640, 279583, 226554, 267674,
    42974, 112936, 193532, 127510, 98104, 261451, 11126, 28543, 1101, 28360, 1154, 150979, 28404,
    104753, 39148, 208247, 44805, 28437, 80174, 127271, 294281, 45431, 80696, 282495, 348624,
    151097, 163402, 239586, 294083, 211559, 72206, 412968, 166860, 334858, 164305, 38400, 261703,
    84993, 15608, 375464, 15659, 310264, 178373, 131292, 179951, 209384, 132680, 105215, 393710,
    198821, 227009, 423930, 87022, 211229, 367500, 230801, 182720, 428225, 37125, 224953, 385295,
    238713, 404756, 388897]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -8, 7) (1, 0, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [69618, 52544, 34329, 160675, 66873, 26665, 37509, 66776, 205395, 27164, 10097, 26752, 34655,
    308, 10132, 279562, 64491, 108736, 310417, 115400, 208661, 43776, 106984, 64535, 205426,
    46038, 125131, 79101, 34932, 10303, 285984, 299007, 10383, 94441, 783, 68311, 43709, 111322,
    94966, 79400, 27423, 11229, 27717, 300179, 277848, 10714, 27915, 44015, 335478, 63985, 248829,
    271363, 193397, 79338, 571, 250110, 285673, 226477, 27700, 142111, 35018, 95321, 30700, 44021,
    108762, 279585, 1134, 243576, 107130, 28505, 289969, 285697, 42745, 267658, 39385, 271397,
    46018, 49918, 226557, 64694, 228054, 188238, 179232, 385134, 188163, 303062, 1543, 44090,
    1752, 11537, 301777, 64010, 312833, 142086, 284639, 260931, 53965, 142818, 94996, 272420,
    28714, 136296, 80043, 320053, 48493, 125155, 80078, 254351, 128730, 115818, 163889, 267674,
    46001, 388260, 193481, 945, 242274, 64754, 39530, 1164, 129888, 68535, 1800, 95438, 39067,
    79559, 166007, 70980, 71014, 53902, 39319, 205537, 95218, 111849, 43923, 63307, 115829,
    158082, 150849, 63277, 63280, 1639, 261048, 95547, 1741, 303975, 325690, 36110, 189994, 68497,
    267686, 149049, 35487, 209019, 314956, 272571, 112967, 54241, 71571, 117405, 250231, 304683,
    13781, 357780, 113051, 96327, 30864, 341063, 178116, 166994, 163602, 83033, 82354, 81453,
    128657, 14161, 331066, 299241, 123667, 54977, 101068, 3788, 2413, 282404, 140125, 147307,
    81024, 170687, 270776, 12680, 209443, 206266, 335544, 2547, 1939, 123556, 101733, 292295,
    127753, 169610, 115970, 107993, 187082, 97507, 163923, 13861, 96358, 325035, 253630, 321284,
    28944, 237046, 163590, 36300, 151139, 14025, 329647, 300418, 228196, 2973, 164132, 14103,
    30975, 38040, 40698, 211564, 36356, 335580, 143107, 124973, 139409, 316689, 223662, 44860,
    123372, 140360, 72187, 394222, 55714, 123396, 73397, 316165, 44276, 50875, 175946, 84774,
    305030, 74535, 255784, 253933, 339707, 105600, 117011, 4508, 212748, 159445, 113449, 85223,
    132433, 116559, 47120, 144399, 299999, 187838, 180771, 29400, 170656, 194004, 249517, 188426,
    116208, 71621, 330287, 97495, 169909, 340632, 168901, 49758, 243715, 2776, 200184, 247163,
    50495, 40062, 177406, 175810, 38288, 3016, 14113, 40090, 248931, 303177, 140188, 187762,
    400907, 206542, 73057, 335587, 105367, 14317, 72219, 137042, 170760, 294521, 341090, 322605,
    273019, 117995, 137139, 163187, 83187, 181365, 15166, 319462, 143934, 127311, 105467, 65427,
    40890, 139444, 181378, 128931, 372244, 166862, 4275, 300502, 15237, 116951, 302650, 287221,
    41034, 144031, 272918, 15318, 31269, 30018, 166365, 181681, 67279, 15490, 43251, 209637,
    236902, 220844, 288365, 83680, 195727, 344161, 108459, 56025, 68752, 322359, 15677, 178152,
    117107, 240506, 164371, 326701, 46634, 85821, 186035, 293544, 85350, 55442, 30399, 209395,
    96066, 171119, 14674, 50335, 16210, 138863, 201502, 17709, 200721, 294740, 208322, 143055,
    82855, 103434, 197629, 71725, 226774, 151222, 226827, 280786, 217695, 304696, 152224, 300630,
    290181, 163429, 113110, 411229, 130627, 278079, 84467, 302320, 181649, 282575, 115064, 102043,
    65383, 40845, 127876, 50165, 335610, 163579, 294599, 162230, 164635, 161568, 310468, 294825,
    125932, 250675, 151775, 310500, 368312, 335616, 229583, 371580, 4601, 280417, 98048, 218342,
    5578, 170973, 304878, 83672, 268703, 335648, 206703, 171213, 152030, 326864, 185886, 237205,
    123446, 294370, 194335, 62003, 85459, 256029, 131395, 322860, 322681, 152101, 208310, 161640]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [350929, 84301, 112891, 138887, 237039, 12869, 149152, 162105, 83088, 218265, 159207, 188459,
    242352, 159227, 83172, 104983, 162162, 271600, 170081, 321418, 162342, 162364, 153427, 228429,
    335667, 72658, 295011, 206193, 85906, 422110, 43350, 144598, 331734, 331747, 113674, 86140,
    268798, 362443, 351691, 393710, 86302, 378887, 256158, 118419, 335749, 139645, 302177, 182064,
    295381, 335795, 171662, 335833, 244567, 315808, 5868, 315148, 262777, 69093, 5908, 337671,
    218742, 305307, 211206, 368371, 305365, 383602, 315204, 213346, 305400, 302014, 407054, 86780,
    237545, 389820, 57036, 312315, 6336, 262978, 244843, 202131, 255106, 397569, 19404, 331930,
    274386, 87042, 19444, 171798, 133577, 349022, 19611, 331962, 249669, 383502, 213652, 263118,
    305659, 337214, 19964, 416874, 288842, 213802, 335990, 111754, 87397, 125374, 213810, 336006,
    336026, 325147, 327699, 219005, 57483, 395166, 406718, 326907, 133848, 194578, 210828, 365815,
    263426, 149634, 66659, 394315, 336035, 389037, 32467, 310834, 182716, 302704, 336048, 332180,
    6764, 237840, 296125, 146252, 302755, 172153, 271159, 309714, 274814, 325925, 187852, 381946,
    389244, 408577, 427284, 327852, 182926, 426737, 74806, 331129, 405058, 87949, 182948, 371411,
    354026, 411972, 253163, 119101, 119107, 323568, 88035, 371672, 358286, 388479, 288948, 99011,
    214323, 166509, 224665, 358330, 231055, 384622, 389958, 291820, 349260, 164956, 7171, 424358,
    374181, 251666, 312487, 253263, 291417, 335005, 249808, 428702, 7265, 7309, 335253, 323712,
    414948, 58184, 178464, 75417, 119548, 398878, 379945, 321315, 7396, 253648, 7420, 275174,
    286330, 380578, 256892, 326546, 338689, 196929, 289085, 364644, 388034, 429341, 259200,
    287100, 413214, 426961, 431601, 332541, 256916, 287120, 58402, 245498, 426178, 183422, 381059,
    330048, 336159, 406014, 335338, 327984, 336207, 278408, 7752, 21755, 183487, 210156, 422641,
    88925, 395794, 333990, 202938, 214593, 271849, 264014, 341833, 425896, 418347, 374338, 336277,
    173089, 22178, 192262, 192275, 328223, 390105, 192318, 192336, 328247, 154931, 66699, 428082,
    162669, 155465, 66724, 353034, 161691, 59385, 316048, 336380, 336393, 22998, 342040, 330230,
    336412, 336422, 297235, 303024, 155580, 337757, 90555, 188962, 336475, 195783, 336486, 367976,
    417581, 59714, 422346, 76852, 8964, 195000, 238483, 9019, 413584, 413796, 336581, 156018,
    276282, 234447, 90608, 316837, 374429, 336604, 336620, 9151, 336650, 428139, 203668, 257495,
    203688, 339275, 99712, 23729, 328783, 335063, 162767, 9370, 156151, 9392, 360129, 426232,
    321893, 336694, 221815, 91011, 186573, 321809, 276508, 342360, 336719, 333119, 345608, 176551,
    349707, 156296, 431890, 211353, 299776, 91265, 280222, 24181, 165464, 48392, 401629, 216099,
    430625, 162797, 276674, 412813, 199162, 336778, 297711, 24322, 9666, 336794, 404577, 9766,
    178746, 315628, 336819, 77330, 42075, 156600, 179916, 176992, 24487, 195969, 77513, 216352,
    216380, 165585, 412371, 24651, 389328, 249313, 301274, 297890, 342546, 383456, 354363, 111115,
    47877, 24905, 280644, 160248, 336879, 216531, 92220, 232722, 300167, 249373, 336892, 243084,
    302275, 405366, 394260, 336901, 336912, 176632, 329253, 386957, 326262, 326599, 278884,
    232843, 386140, 134816, 210510, 160288, 252463, 258081, 336979, 315648, 33921, 221021, 428964,
    42409, 185350, 148558, 242709, 374500, 298557, 52408, 93208, 415609, 418568, 233194, 93262,
    354181, 394130, 42459, 26023, 384478, 298586, 337068, 334457, 337075, 210612, 327098, 350233,
    141904, 157447, 382630, 325125, 63040, 226382, 420866, 334575]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -2, -1) (1, 0,
  1) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [185549, 308756, 327021, 302940, 142686, 324972, 314858, 337142, 386657, 413847, 42500, 412503,
    93798, 337152, 208096, 169162, 205372]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -2, -1) (1,
  0, 1) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -2, -1) (1, 0, 1)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23 : List Nat :=
  [43, 69606, 52530, 102994, 108707, 195208, 69647, 38773, 48813, 26654, 34505, 78866, 48478,
    34684, 94164, 26911, 69673, 10091, 124440, 34420, 180173, 26689, 107004, 34667, 217471, 63112,
    155, 79176, 53452, 125487, 397, 10389, 104089, 129664, 69836, 142076, 44554, 48513, 34620,
    100740, 260749, 10731, 193322, 103225, 293850, 34490, 43595, 27138, 293838, 45719, 169408,
    115415, 27105, 104257, 138733, 10601, 198486, 293814, 78926, 94234, 35818, 70019, 10563,
    266321, 195245, 64060, 126932, 61579, 10675, 260920, 46072, 61749, 115691, 45185, 42523,
    128537, 44580, 151023, 61642, 284655, 259247, 108829, 70473, 69737, 150257, 293875, 52640,
    252755, 52728, 1346, 12122, 35397, 35416, 368545, 48598, 34884, 101571, 11696, 28410, 94643,
    189481, 222004, 27745, 42541, 68477, 272042, 160790, 217729, 35053, 72783, 80510, 293904,
    70879, 12334, 79949, 96134, 11794, 158206, 299071, 52803, 1289, 1520, 35997, 150971, 199753,
    11042, 45391, 105258, 158938, 1058, 369460, 235415, 96192, 188313, 36112, 80691, 222717,
    97403, 247117, 229408, 314991, 46340, 221162, 193607, 164079, 292893, 61910, 124657, 167352,
    142262, 217717, 152241, 123703, 48548, 248287, 74448, 3151, 4239, 73614, 31340, 267886, 4512,
    132707, 244182, 31908, 294415, 53976, 115778, 49568, 79704, 80361, 30721, 53806, 115768,
    95023, 80427, 115912, 39557, 38979, 1467, 40549, 49976, 42592, 142125, 188269, 304124, 28743,
    180525, 169860, 101271, 180562, 242011, 123303, 71544, 198189, 286828, 101304, 344232, 13645,
    178829, 167266, 253955, 294176, 327196, 45485, 331623, 82046, 2796, 4010, 281490, 68687,
    38273, 84399, 55691, 35656, 67429, 312848, 299487, 223309, 73097, 67457, 299498, 130210,
    80879, 272900, 167147, 177086, 299257, 211943, 83127, 322611, 241244, 261980, 147697, 83354,
    190378, 176135, 84621, 16673, 419464, 226934, 236838, 180716, 346772, 201289, 15431, 270412,
    267180, 36823, 170566, 163272, 113505, 117264, 195440, 123468, 302561, 367117, 206160, 285452,
    16271, 30574, 54743, 5251, 282711, 248247, 301680, 258551, 196809, 331345, 287048, 337786,
    322952, 315194, 331845, 323073, 401069, 191296, 57680, 115274, 422577, 41551, 332265, 390209,
    355756, 396918, 396135, 296272, 303399, 128078, 323609, 253188, 256718, 258735, 424344,
    301011, 241613, 155440, 297119, 388586, 173951, 307126, 404520, 195010, 390255, 297792, 77535,
    356435, 24817, 285236, 121911, 134527, 371025, 428941, 216577, 176609, 298038, 299911, 386266,
    375639, 25517, 25534, 175515, 227957, 45139, 373460, 26398, 371366, 355204]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [100653, 157742, 26994, 34400, 235260, 303, 69367, 109187, 148673, 227, 107781, 161327, 240719,
    269869, 124464, 26925, 293748, 10367, 199420, 70001, 44637, 287209, 94622, 71091, 37654,
    128496, 11828, 35248, 223620, 236638, 105555, 285629, 10779, 71518, 150869, 180263, 73763,
    199448, 10232, 63140, 293781, 69875, 294000, 129529, 150786, 101588, 101085, 39649, 161811,
    319325, 36172, 303939, 286959, 13749, 67387, 300604, 159052, 36277, 103703, 36334, 291580,
    211934, 162156, 190353, 85631, 302627, 55760, 250443, 320665, 162197, 18002, 140812, 294795,
    5446, 31360, 14489, 85554, 313151, 223512, 413441, 310952, 274776, 20767, 291755, 368449,
    219191, 340788, 134281, 51886, 385465, 399448, 136120]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [100643, 74, 94245, 26994, 34400, 129738, 259172, 69367, 44563, 53636, 26925, 287209, 39462,
    233548, 124464, 37654, 69875, 380, 240719, 123244, 39649, 266967, 239547, 10232, 10779, 95468,
    71516, 35248, 180263, 179442, 236638, 15058, 199448, 293781, 100899, 129529, 44593, 161421,
    150869, 79646, 103385, 161811, 369339, 97388, 81072, 303668, 13749, 250271, 300604, 36277,
    72028, 236811, 389547, 55760, 250443, 18002, 140812, 30091, 31360, 313151, 413441, 372461,
    316598, 383827, 274776, 381916, 263558, 20767, 291755, 368449, 164851, 296443, 254146, 179208,
    134281, 91872, 385465, 134583, 399448, 308778, 314879]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [74, 38845, 34400, 94245, 26994, 129738, 208502, 44563, 124464, 69875, 380, 114947, 180231,
    39462, 233548, 123244, 39649, 165980, 266967, 180937, 239547, 10779, 71516, 150869, 235289,
    179442, 236638, 374603, 64448, 293781, 136320, 129529, 11067, 79646, 103385, 403191, 161811,
    369339, 2433, 151318, 255697, 39604, 72028, 163559, 50574, 73180, 243826, 236811, 290916,
    258517, 18002, 230040, 30091, 31360, 74102, 149506, 383827, 381916, 312436, 296443, 254146,
    179208, 349408, 347528, 204332, 238551, 134281, 91872, 285410, 308778, 136120]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [74, 157742, 34400, 235260, 129738, 303, 100663, 44637, 37654, 227, 10367, 199420, 69875, 380,
    114947, 94622, 158077, 287201, 235289, 80291, 175916, 266352, 239547, 10779, 71518, 1507,
    403191, 180263, 319325, 27570, 266967, 179442, 223620, 29855, 103703, 236636, 293781, 136320,
    294000, 129529, 150844, 270032, 11067, 161811, 112049, 36172, 200122, 300600, 159052, 151318,
    36277, 39604, 36334, 291580, 211934, 304757, 250443, 320665, 162197, 374603, 18002, 140812,
    5446, 230040, 30091, 210993, 14489, 303084, 413441, 335238, 383827, 381916, 302271, 385465,
    399448, 353697, 423476, 308778, 136120]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 69606, 102994, 108707, 38773, 74, 195208, 26654, 34684, 34667, 26911, 235277, 38845, 34505,
    94164, 155, 26689, 79176, 78866, 217471, 34420, 208502, 107004, 63112, 94135, 94245, 26994,
    94127, 45719, 112236, 129738, 53452, 286008, 69836, 27105, 44554, 142076, 44563, 129664,
    48513, 115415, 150281, 10232, 100740, 260749, 61579, 34620, 293781, 43595, 126932, 198486,
    293834, 10601, 180223, 43649, 293814, 233548, 380, 266335, 195245, 69875, 35818, 293850,
    37766, 94234, 239547, 64060, 10675, 128537, 37583, 46072, 10563, 222004, 39462, 69737, 42523,
    150869, 299129, 39649, 165980, 161811, 299034, 259247, 44580, 70662, 44593, 35416, 71516,
    64884, 94643, 177860, 52640, 70342, 299052, 42541, 1346, 61749, 123244, 28410, 103385, 235415,
    11794, 108829, 147235, 272042, 260920, 72783, 299071, 49568, 293904, 104444, 45284, 199753,
    11042, 11696, 38989, 158938, 150442, 293971, 180245, 39413, 205920, 266967, 221162, 72028,
    73367, 258471, 48556, 315082, 189819, 152434, 65465, 190402, 31360, 160790, 35397, 217729,
    35053, 52803, 48598, 35964, 34884, 101571, 150971, 79646, 115768, 49928, 299078, 105258,
    39557, 95534, 189278, 104384, 127029, 292431, 2433, 2470, 179442, 13927, 81362, 292893,
    123703, 261906, 327364, 15058, 4114, 97826, 299540, 223437, 163221, 230040, 31340, 267886,
    117045, 4512, 233916, 72653, 84172, 14696, 195440, 31908, 294415, 313151, 70589, 53968, 45216,
    115778, 79704, 80631, 1507, 229068, 80224, 53806, 35123, 158277, 95023, 80427, 115912, 1786,
    1467, 40549, 36040, 142125, 130086, 369339, 200783, 304124, 28743, 169817, 13485, 64828,
    96192, 81072, 97403, 303668, 340043, 229408, 71548, 198189, 101304, 43035, 13645, 163088,
    243596, 310181, 42911, 13749, 250271, 72914, 243646, 201661, 255697, 4010, 82097, 193607,
    14885, 200271, 223287, 35656, 67429, 312848, 229351, 130471, 163559, 50574, 61910, 142262,
    48543, 123346, 13360, 299498, 211888, 272900, 116826, 168930, 194125, 243826, 147653, 299510,
    167147, 304411, 50684, 261980, 236811, 389547, 261996, 147697, 258517, 83354, 153230, 190378,
    175933, 42922, 74423, 226934, 300133, 40948, 18002, 337609, 109868, 316553, 3222, 30091,
    270412, 4961, 250607, 137655, 338179, 302561, 367117, 206174, 16271, 54743, 5157, 206861,
    282711, 262294, 149506, 431152, 295530, 145280, 372461, 401069, 133964, 390209, 355756, 43387,
    270279, 396135, 248390, 128078, 296443, 214291, 254146, 323609, 358271, 256718, 424344,
    301011, 306258, 21220, 297119, 128250, 391901, 348296, 307126, 357061, 340279, 423365, 399194,
    68123, 204332, 238551, 257748, 290592, 134281, 91872, 285236, 121911, 47863, 315481, 216520,
    77945, 299897, 354304, 176609, 298038, 390314, 386266, 25517, 217390, 285410, 37440, 26398,
    350858, 371366, 355204, 122978, 254308]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [298906, 69647, 52530, 10091, 53536, 69367, 259172, 27138, 397, 124440, 48884, 37654, 103225,
    70019, 64501, 53636, 368545, 37586, 199448, 45185, 10731, 45391, 284655, 124464, 78942, 27788,
    10779, 95468, 12122, 161421, 180263, 115691, 27745, 40673, 217717, 68716, 100899, 80510,
    129992, 35248, 151023, 150979, 293875, 112330, 288020, 42592, 48271, 188269, 29379, 375424,
    405457, 101271, 286828, 253955, 101761, 164079, 109553, 167352, 73240, 152241, 322611, 241244,
    299274, 176135, 84621, 84658, 15216, 73614, 180716, 113505, 117264, 200690, 413441, 274776,
    381916, 296240, 20767, 296272, 303399, 164851, 301040, 390255, 185034, 399407, 399448, 319014,
    25534, 308778]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26581, 69647, 78782, 52530, 27138, 61554, 37644, 70184, 48884, 157885, 49283, 124440, 123184,
    37586, 69367, 45185, 129715, 53636, 261250, 124464, 78942, 53653, 100978, 161421, 45391,
    95468, 100899, 368545, 129992, 79949, 39536, 205705, 35248, 112330, 150526, 42592, 48257,
    188269, 12643, 375424, 405457, 321399, 71796, 312186, 166325, 167314, 389022, 109553, 299216,
    243297, 116436, 36465, 68716, 113505, 117264, 68794, 74102, 5251, 296240, 20767, 296272,
    292761, 203465, 319014, 25534, 308778]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [26581, 38764, 69647, 94183, 78782, 49283, 70184, 48884, 37644, 34490, 157885, 269872, 136361,
    37586, 53636, 28587, 180231, 129715, 311042, 101206, 39536, 42870, 115711, 150526, 260988,
    164079, 261250, 256079, 158758, 205595, 100978, 28073, 150844, 205705, 49976, 403191, 48257,
    84382, 321399, 71796, 166325, 167314, 389022, 109553, 243297, 101931, 116436, 152241, 143804,
    102020, 290901, 108045, 152538, 74102, 327741, 87961, 336510, 292761, 203465, 334077, 433382,
    429383, 297953, 185640]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [38764, 48119, 27138, 52530, 48884, 104089, 138733, 124440, 70019, 45185, 157885, 103225,
    129715, 39102, 180231, 260988, 311042, 28587, 158050, 27564, 374603, 12122, 368545, 79949,
    45391, 151023, 1058, 42592, 222717, 321399, 164079, 166325, 39604, 147326, 143144, 217717,
    5251, 78942, 78926, 28073, 49976, 403191, 188269, 375424, 198503, 101271, 151427, 101761,
    151318, 167314, 389022, 109553, 243311, 73240, 152241, 190025, 322611, 123391, 290916, 262016,
    226638, 84621, 419464, 15216, 262071, 108045, 152538, 113505, 74102, 287048, 433382, 185034,
    260556, 241941]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43, 26581, 69606, 43546, 48119, 38773, 38764, 108707, 74, 195208, 26654, 34667, 94183, 38845,
    155, 129664, 34490, 26994, 217471, 45719, 48884, 69836, 129715, 94245, 44563, 637, 100881,
    233548, 43649, 45868, 61579, 198486, 42523, 35818, 308865, 10563, 44580, 157885, 380, 150281,
    64060, 269872, 27489, 69875, 79295, 52715, 37583, 311042, 211520, 39462, 125661, 180289,
    64884, 142806, 293926, 180231, 27564, 45284, 158267, 103385, 177860, 355278, 78926, 48598,
    95106, 115768, 71083, 28587, 260988, 403191, 63190, 147235, 71516, 101206, 158238, 35964,
    34884, 11042, 53757, 151036, 158938, 49976, 39413, 130323, 389022, 110059, 73180, 196597,
    322611, 290901, 190402, 64783, 272042, 61749, 28073, 268214, 115778, 240976, 150844, 96114,
    79646, 101602, 299078, 1786, 39557, 205848, 43967, 105267, 369339, 375259, 205920, 12665,
    228324, 198503, 303668, 42911, 248003, 39604, 72028, 109553, 201213, 243311, 143144, 109003,
    116826, 261906, 117581, 212295, 290916, 261996, 55104, 140436, 316553, 3222, 4528, 36823,
    137655, 16241, 285452, 17714, 54743, 5157, 74102, 3664, 152113, 239547, 100978, 35397, 45216,
    80631, 1507, 158277, 95015, 49950, 95534, 1467, 36040, 293971, 104384, 136955, 13520, 112597,
    243626, 199831, 81072, 169860, 97403, 101271, 261315, 71548, 39939, 320473, 206379, 284689,
    294239, 266967, 179442, 71796, 343387, 16417, 167314, 233704, 312848, 130471, 268560, 116001,
    61910, 299487, 80847, 228098, 101931, 72227, 262304, 17839, 95943, 195695, 168930, 190025,
    143804, 147653, 168592, 299510, 170259, 15095, 236811, 167162, 167490, 117747, 248966, 108045,
    140453, 164292, 270412, 170444, 233916, 164647, 337628, 83628, 41139, 152538, 72653, 261470,
    149970, 4948, 109064, 259287, 250607, 16271, 30628, 16326, 350917, 45612, 206861, 262294,
    273729, 391284, 262527, 431152, 270450, 133325, 341501, 86715, 428627, 206928, 355542, 419970,
    327741, 20280, 87535, 409887, 148841, 267770, 355756, 270279, 182881, 87961, 318302, 251763,
    275226, 433382, 330110, 174593, 204332, 185034, 398549, 281943, 252223, 238551, 45069, 390451,
    290592, 91853, 134396, 429383, 121911, 324586, 297953, 424536, 386266, 285377, 122800, 122822,
    372414, 217390, 260556, 235006, 350862, 355204, 185640, 34288, 241941, 427019]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [102994, 34420, 78866, 44554, 94127, 180223, 293834, 79176, 63112, 48875, 293850, 112236,
    169408, 293814, 94234, 208502, 100740, 114947, 34620, 242098, 27105, 49568, 78942, 115415,
    142076, 35053, 199753, 79949, 38979, 39649, 235289, 303892, 42592, 11794, 48543, 152241,
    123703, 64448, 260920, 299071, 101558, 70879, 11037, 80427, 115912, 299129, 61642, 52640,
    189131, 27570, 188269, 68548, 304124, 13645, 151427, 36251, 167044, 13927, 164079, 300612,
    209560, 13302, 13360, 73240, 123391, 261980, 132707, 4961, 401069, 326923, 248390, 68123,
    257748, 134281, 285236, 371366]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [102994, 69647, 45181, 78782, 34420, 49283, 44554, 94127, 79176, 104352, 26911, 293814, 136361,
    208502, 37644, 100740, 266352, 79112, 94234, 205595, 10232, 103045, 27105, 142076, 34620,
    70670, 35053, 199753, 39649, 115711, 150526, 48257, 152241, 123703, 261980, 256079, 115747,
    35225, 35980, 205705, 28410, 80427, 299129, 303703, 11109, 108829, 142125, 304124, 127029,
    84382, 243646, 13927, 164079, 209560, 54547, 236455, 73082, 223634, 326512, 272900, 85620,
    102020, 109868, 218032, 31340, 158758, 197667, 190180, 211110, 4961, 63255, 401069, 326923,
    248340, 248390, 126781, 134281, 61434, 389112, 373488]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [69647, 45181, 9955, 293732, 69673, 26911, 100740, 266352, 44732, 104352, 64448, 208502, 10047,
    66942, 136361, 63112, 103045, 158099, 229039, 27570, 116875, 205595, 79112, 220329, 147229,
    1689, 303711, 12042, 150526, 147190, 48257, 179485, 123383, 63253, 54057, 35225, 35980,
    205705, 28562, 11109, 95202, 200783, 2470, 189573, 205713, 209560, 288281, 236455, 101432,
    73082, 326516, 217707, 105388, 190033, 85620, 102020, 150082, 112764, 109868, 218032, 158758,
    197665, 190180, 15487, 211110, 55191, 4961, 63807, 85434, 262232, 181635, 3655, 141120, 45616,
    248340, 248390, 281120, 126781, 134281, 419362, 285397, 324927, 325599]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [9955, 166769, 34420, 111515, 123088, 69673, 26911, 266352, 79176, 48875, 104352, 208502, 64448,
    103045, 266524, 136361, 293732, 34620, 270046, 199753, 205705, 147144, 79880, 205595, 79112,
    44665, 140305, 147229, 163885, 1689, 303703, 61642, 95202, 235289, 303892, 42592, 304124,
    179485, 123391, 63253, 1501, 95120, 101558, 35225, 70877, 35980, 104594, 11109, 163075, 27570,
    149033, 68548, 170145, 164079, 304008, 341079, 13302, 130028, 105388, 217976, 131732, 83127,
    85620, 150082, 73346, 284775, 218032, 197665, 190180, 196219, 15487, 55491, 181635, 189950,
    390733, 196771, 142542, 248340, 281120, 156729, 126781, 419362, 318978, 324927, 325599,
    389112]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38c0 : List Nat :=
  [195208, 166769, 38764, 52530, 74, 102994, 26654, 48813, 78860, 180173, 514, 43595, 139832,
    208652, 34473, 94164, 266321, 94299, 125487, 34420, 45185, 44563, 193322, 78926, 34490,
    107004, 129664, 104089, 79176, 45719, 235260, 239547, 64448, 34561, 100697, 53452, 48513,
    34620, 61579, 61611, 37583, 103130, 69875, 211460, 103225, 279255, 42541, 380, 10601, 70019,
    109370, 260729, 114947, 198486, 48875, 45757, 138733, 193385, 150318, 109464, 169408, 39494,
    158151, 45921, 35818, 163352, 115778, 189311, 270046, 38979, 39045, 70879, 112252, 208783,
    210910, 128638, 199753, 11042, 158938, 49976, 28587, 104486, 187738, 27570, 42523, 268214,
    52803, 80510, 70779, 44665, 34884, 11696, 1312, 52640, 235289, 403191, 53718, 39413, 180289,
    115691, 48598, 101558, 79949, 286834, 115760, 189481, 1058, 293926, 150531, 163741, 95023,
    11505, 95534, 61642, 115852, 158050, 222297, 1501, 150844, 115912, 104619, 243534, 180245,
    268083, 42592, 63190, 311076, 170145, 54112, 221162, 39604, 116001, 54594, 84040, 35123,
    40549, 36040, 68548, 13485, 97469, 180446, 111371, 310218, 167266, 284703, 151318, 13913,
    67158, 282507, 164079, 186912, 84399, 30931, 95886, 269674, 13302, 236636, 299498, 130214,
    262356, 300133, 65465, 374603, 73614, 113200, 55104, 286240, 267886, 15538, 67509, 85201,
    62455, 139136, 211168, 304627, 340685, 136320, 1289, 80361, 11067, 101088, 188269, 223104,
    13520, 199831, 81072, 97403, 180562, 140089, 286943, 112647, 198189, 101304, 151427, 158456,
    250271, 14840, 112680, 240751, 3993, 209110, 331644, 322710, 164118, 322567, 248003, 67429,
    268560, 80847, 123346, 101931, 268178, 40771, 322611, 261970, 72366, 212275, 82579, 315082,
    65413, 16717, 252866, 107495, 316553, 3222, 126276, 4512, 4528, 315731, 152538, 72653, 152559,
    168629, 73914, 280516, 147801, 132112, 337420, 143553, 61976, 330369, 56115, 299977, 325804,
    83865, 294915, 83902, 209372, 261816, 56149, 226517, 190544, 73983, 338179, 285452, 74102,
    189950, 62068, 1507, 1520, 1856, 64972, 127502, 180409, 199800, 136955, 2471, 101271, 266901,
    12404, 72826, 200921, 166978, 284805, 286828, 320473, 45485, 36251, 104877, 268294, 81338,
    63371, 322732, 125748, 194125, 261920, 168592, 137116, 83127, 123391, 236811, 73346, 290916,
    117658, 147697, 16654, 279372, 84621, 131867, 288292, 56348, 419464, 236838, 163221, 152475,
    40968, 73560, 218323, 50934, 16882, 365432, 31340, 108045, 30091, 164647, 316934, 84926,
    151869, 344142, 261685, 56444, 320097, 320718, 320122, 108862, 4893, 66858, 36729, 15856,
    312651, 15884, 40429, 83849, 190500, 218456, 85266, 46684, 260638, 195440, 54743, 30628,
    45612, 206861, 262294, 97281, 285527, 337445, 309341, 56750, 287048, 392811, 404120, 315160,
    431152, 322979, 323055, 86715, 113999, 401069, 310652, 369704, 360212, 57152, 19713, 316757,
    102450, 182489, 118600, 263155, 251341, 87353, 240007, 388341, 20280, 313459, 67728, 323379,
    267770, 390209, 381916, 387719, 355746, 269091, 254782, 323611, 301011, 154416, 339918,
    159855, 380248, 380260, 263955, 367092, 418877, 88908, 413905, 306494, 316959, 47502, 281723,
    271856, 58930, 33154, 241613, 349408, 388586, 155635, 120952, 23400, 285195, 59708, 369452,
    195010, 77058, 336630, 203711, 186291, 326188, 91088, 358854, 33624, 333136, 337295, 62767,
    121247, 37297, 114664, 297561, 193134, 208600, 264940, 174593, 204363, 185023, 156680, 411152,
    236267, 238551, 156729, 349917, 330652, 257748, 91853, 285236, 426486, 324586, 315481, 92174,
    428850, 329201]
private theorem eq38c0 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -4, -1) (1, 0, 1)
  c38c0 = m38c0 := by decide +kernel
private noncomputable def c38c450 : List Nat :=
  [428941, 379323, 176609, 240287, 289779, 33831, 175068, 134909, 424536, 318978, 409755, 135136,
    146679, 122438, 390464, 176758, 354369, 210853, 217263, 298627, 221950, 363812, 217390,
    325599, 331305]
private theorem eq38c450 : m38c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -4, -1) (1, 0,
  1) c38c450 = m38 := by decide +kernel
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -4, -1) (1, 0, 1)
  (c38c0 ++ c38c450) = m38 := (fastChain eq38c0 eq38c450)
private noncomputable def c39 : List Nat :=
  [43, 69606, 38773, 108707, 63129, 78866, 34400, 157742, 48213, 34505, 69673, 10091, 260749,
    142076, 69737, 233561, 61664, 37691, 195245, 10563, 10731, 293770, 128537, 397, 266352, 27138,
    126932, 104257, 1119, 293875, 37934, 39462, 80291, 136219, 129529, 72783, 319325, 259247,
    150257, 115745, 35053, 368545, 299071, 45292, 53998, 11037, 53806, 28410, 124517, 37979,
    45984, 11794, 108829, 70473, 369339, 46340, 2796, 209560, 175916, 162197, 4559, 53976, 104444,
    79627, 45391, 222004, 158077, 27745, 79884, 304124, 180525, 196487, 169860, 322487, 71544,
    81831, 180491, 200122, 197392, 63350, 82046, 35656, 136744, 229351, 147326, 61910, 303187,
    130048, 168930, 170027, 176135, 250443, 83438, 255768, 65220, 170566, 5157, 282711, 248695,
    274121, 247301, 303399, 128078, 102604, 183013, 349193, 231008, 424344, 364863, 347528,
    423347, 356435, 278761, 121911, 134445, 300158, 216577, 386266, 385944, 285377, 136120,
    371366, 355204]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [43, 69606, 43546, 38773, 108707, 235277, 78866, 94245, 34505, 34684, 129738, 94234, 260749,
    44554, 142076, 293850, 69737, 69836, 94127, 293834, 45868, 155, 136376, 10563, 233548, 39649,
    128537, 293770, 150281, 71516, 205848, 260988, 259247, 27105, 10675, 272042, 35416, 368545,
    35964, 45391, 180231, 39462, 180937, 195245, 293814, 35053, 299071, 64884, 53806, 222004,
    165980, 11794, 375259, 147326, 261906, 4239, 113505, 109064, 126932, 53976, 104444, 45284,
    158238, 79627, 28410, 80427, 39557, 299052, 105295, 369339, 304124, 28743, 180525, 236741,
    229408, 71544, 13645, 101173, 197392, 82046, 255697, 292893, 72028, 167314, 35656, 109553,
    241135, 130471, 163559, 61910, 243311, 73180, 168930, 143804, 196597, 290901, 261996, 107464,
    190378, 248287, 189819, 111927, 40948, 18002, 337609, 140453, 270412, 36823, 250607, 16271,
    17714, 5157, 282711, 133338, 419970, 409887, 263524, 270279, 128078, 254146, 424344, 179208,
    433382, 204332, 290592, 121911, 429506, 386266, 217393, 285410, 136120, 371366, 355204]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [43, 69606, 43546, 38773, 235277, 9955, 94245, 37558, 69673, 199578, 69836, 103045, 61664,
    111515, 208502, 139906, 52715, 233548, 129527, 80291, 70047, 136347, 39462, 39174, 79884,
    96114, 71083, 205848, 177860, 355278, 266352, 101602, 266524, 299462, 35840, 70936, 101206,
    140305, 147229, 35980, 64884, 28410, 53757, 49650, 260894, 205886, 180231, 260988, 80139,
    109331, 64707, 261006, 255601, 158077, 96160, 270873, 130015, 97606, 243796, 243311, 228098,
    357808, 288328, 3664, 35032, 158238, 95120, 44049, 158035, 163885, 79646, 39553, 227848,
    11103, 286161, 222004, 147144, 45984, 303892, 266875, 28743, 196487, 198503, 169860, 322489,
    242026, 142863, 71181, 81139, 30854, 180491, 300587, 343387, 151477, 72028, 110059, 130471,
    61910, 341079, 95943, 109003, 105388, 217976, 168930, 196597, 85620, 261996, 107464, 5364,
    198605, 83386, 189819, 237130, 111927, 46939, 18002, 84740, 162247, 337609, 270402, 64206,
    248044, 196219, 233916, 15487, 211110, 108052, 83628, 113319, 137655, 55536, 16271, 17714,
    5157, 63253, 322700, 248695, 133338, 428627, 409887, 148313, 270279, 281120, 424344, 99548,
    386226, 385825, 204332, 138931, 45069, 290592, 429383, 121911, 293419, 25321, 424039, 232879,
    122822, 324927, 281362, 241941]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [69606, 38773, 43546, 157742, 26960, 63129, 9955, 48213, 37558, 63175, 94245, 199364, 270370,
    27056, 69673, 142076, 199578, 35173, 61664, 136219, 10851, 115745, 293770, 71083, 80291,
    266352, 70047, 136347, 49405, 39462, 108829, 199668, 79884, 272002, 129529, 1119, 96114,
    45391, 124517, 39174, 65086, 70936, 158238, 37979, 266524, 94808, 37934, 104162, 175805,
    180547, 299462, 175916, 243796, 195245, 126932, 35840, 79702, 45292, 95120, 64914, 1034,
    45984, 303892, 158077, 125216, 71548, 159007, 200122, 39739, 151477, 97606, 354418, 212403,
    144375, 112497, 299071, 53998, 35980, 227848, 35264, 11103, 71042, 147144, 150545, 27763,
    369120, 196487, 12665, 271544, 2482, 322489, 201579, 242026, 81139, 81831, 180491, 12822,
    300587, 13792, 54140, 325737, 63350, 292893, 243654, 96539, 50141, 303187, 80879, 217976,
    31182, 284762, 196597, 278103, 5364, 66811, 29034, 15487, 211110, 367308, 108052, 110294,
    181563, 15962, 250717, 176975, 294683, 319364, 322812, 272962, 109064, 16206, 17714, 31950,
    248695, 224025, 148313, 364732, 328238, 328915, 369249, 364941, 297625, 310403, 423537,
    134356, 409309, 371238, 216577, 424039, 386266, 61293, 290793, 324927, 205170, 217393, 385047]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [69606, 43546, 9955, 38764, 10025, 111515, 208502, 199404, 94245, 94319, 10047, 69673, 233548,
    266321, 107004, 303690, 64491, 42581, 514, 26960, 208466, 103045, 44563, 64448, 293732, 34655,
    310, 129678, 266352, 10132, 268024, 115400, 208661, 64155, 48513, 267984, 111322, 107098,
    308865, 125587, 198486, 279886, 376006, 39304, 688, 70047, 103225, 291005, 322437, 279255,
    53583, 280755, 240719, 408046, 220329, 142111, 69005, 260154, 35818, 138733, 66359, 70229,
    79880, 63190, 37997, 303062, 35438, 95202, 104162, 27570, 279855, 140061, 11109, 266524,
    28437, 64694, 95025, 94808, 187738, 255601, 317565, 180289, 124893, 39174, 44021, 128638,
    53902, 303892, 163075, 11609, 199668, 290860, 163731, 163885, 49974, 150680, 205537, 101206,
    208752, 28592, 53913, 54057, 30700, 268214, 254351, 270046, 147229, 35980, 169590, 104753,
    28585, 11082, 260988, 189131, 28073, 286834, 150760, 95513, 27960, 179232, 279295, 222528,
    388260, 28490, 290980, 45284, 96114, 71083, 44049, 30725, 101602, 70980, 11103, 319307,
    322460, 189529, 68377, 95362, 266477, 61803, 95023, 12163, 158238, 140305, 150844, 158267,
    28562, 95534, 158393, 35225, 95263, 95331, 70541, 101558, 130323, 149132, 45422, 147293,
    228324, 322489, 2547, 138768, 71181, 71548, 81139, 71557, 351901, 39604, 110059, 116001,
    341079, 211564, 111425, 13302, 130028, 123346, 72104, 209227, 272057, 46267, 103421, 200011,
    61853, 270776, 81724, 272584, 270873, 196499, 250177, 284805, 310218, 277909, 179298, 300393,
    179390, 179317, 104877, 108002, 151300, 193579, 209483, 28898, 46169, 186688, 293257, 304008,
    273304, 166994, 107937, 112469, 95886, 43101, 268560, 243796, 168547, 400907, 124657, 80847,
    228098, 151552, 284736, 123372, 167370, 206601, 128684, 125748, 131616, 290181, 147653,
    127087, 179485, 322611, 212480, 152320, 317672, 17959, 144375, 255984, 190544, 211168, 187540,
    294389, 63253, 316732, 112891, 62068, 97280, 127502, 2379, 223104, 209433, 242384, 29420,
    140125, 299331, 188313, 12665, 101271, 209443, 81773, 180572, 116152, 66413, 242026, 110019,
    128646, 123318, 28622, 206416, 284689, 250271, 357780, 28886, 271557, 3993, 67158, 282507,
    261178, 62215, 196463, 116302, 220510, 151139, 229468, 117438, 169923, 164118, 322565, 266739,
    151477, 97606, 168543, 267052, 50574, 206542, 217695, 71457, 80891, 123667, 14313, 195695,
    105388, 153158, 190033, 83114, 97714, 143904, 196597, 74372, 249591, 236811, 290901, 151670,
    212295, 261996, 185953, 5364, 279372, 178296, 127465, 131867, 118040, 16717, 233773, 351911,
    268357, 66557, 217885, 15216, 125283, 15237, 159287, 16780, 152475, 84740, 383531, 252866,
    117747, 255788, 31280, 151752, 164292, 64206, 197665, 248044, 371580, 341038, 55333, 330369,
    190490, 83851, 401986, 126313, 294915, 152860, 177455, 171040, 261816, 294683, 267152, 319364,
    261450, 322661, 17509, 212104, 30410, 124910, 55491, 209395, 73983, 201443, 3628, 294992,
    16308, 322681, 44355, 189950, 130416, 126059, 12903, 151108, 96373, 159115, 84399, 164156,
    162076, 44860, 105367, 217976, 153129, 322597, 83088, 160975, 72320, 212214, 83127, 170272,
    124714, 85620, 104991, 131799, 15166, 97836, 175935, 302169, 223372, 137240, 139446, 97881,
    130778, 170849, 73560, 97988, 193766, 162261, 294795, 250474, 305030, 286240, 66828, 4420,
    30061, 201266, 108045, 126268, 158758, 31395, 132050, 126276, 196219, 15487, 164647, 211110,
    108052, 309107, 15512, 273190, 334207, 98213, 85201, 98235, 261786, 188377, 171016, 102255,
    199930, 18096, 369271, 56149, 176975]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [397857, 62455, 47124, 237205, 208301, 117900, 105169, 63654, 302557, 194335, 262232, 218164,
    256029, 244182, 17693, 285452, 322860, 200763, 50366, 5148, 295009, 199989, 74211, 168901,
    161915, 322732, 72227, 140631, 17839, 226612, 163429, 167134, 31182, 341090, 299257, 72366,
    143269, 170033, 44278, 237130, 163221, 107495, 206013, 117761, 43220, 147478, 166365, 117806,
    132011, 30091, 83587, 261422, 267071, 200483, 229579, 152538, 159445, 126300, 164369, 131226,
    164747, 200641, 322812, 325243, 161629, 68794, 18174, 17709, 17729, 150126, 112853, 350929,
    367400, 126430, 273893, 352062, 431677, 390723, 331747, 32063, 371968, 419227, 171436, 406833,
    190788, 305166, 147961, 139572, 319591, 390806, 362500, 253788, 118419, 322895, 322899,
    404093, 133150, 274068, 274088, 56717, 56750, 247293, 335833, 392811, 404120, 315160, 230394,
    5910, 305316, 249014, 270450, 417835, 341501, 209775, 138899, 63815, 322979, 322997, 400674,
    315219, 182255, 267268, 355528, 86715, 397911, 290413, 254741, 237528, 323114, 309466, 323139,
    323158, 213673, 102454, 323173, 267750, 376332, 383682, 145885, 383710, 133709, 359927,
    133725, 224025, 390838, 150012, 382733, 219005, 395166, 380418, 251409, 32389, 327718, 219042,
    313454, 149634, 133934, 407102, 148313, 395181, 220592, 359787, 149650, 230833, 323379,
    207279, 6837, 354686, 274766, 32571, 428196, 167667, 323439, 387719, 355746, 182860, 323484,
    361458, 224374, 426737, 198305, 256638, 371411, 230961, 281120, 248400, 153861, 323526,
    323537, 312476, 341677, 111997, 214317, 323557, 323572, 390905, 323609, 411325, 57883, 126617,
    433624, 427822, 394649, 346900, 403298, 253210, 88200, 424358, 163488, 323702, 167817, 335253,
    323712, 285804, 332398, 183177, 323766, 313688, 323782, 75469, 384590, 340135, 164997, 251848,
    75602, 115280, 256892, 326546, 338689, 418817, 380616, 21442, 433202, 21954, 214632, 323904,
    425898, 89064, 326027, 323930, 214669, 264041, 22011, 245621, 124177, 323948, 323957, 192262,
    390956, 58990, 323971, 219298, 89273, 165188, 125385, 323997, 275665, 367006, 214859, 283666,
    428833, 194837, 391793, 177721, 338913, 356767, 394737, 306689, 186968, 363124, 220281,
    347937, 22469, 159956, 397720, 51592, 354499, 364774, 173363, 186832, 173377, 178528, 391027,
    386315, 416152, 59357, 108170, 245768, 361525, 120407, 247435, 424395, 301108, 324213, 242218,
    283846, 339938, 326100, 243013, 402861, 99397, 215286, 324297, 90067, 398071, 324309, 120661,
    349408, 324329, 215397, 316079, 287866, 324348, 324361, 269216, 431781, 297171, 372056,
    238220, 184158, 109139, 324383, 186546, 128301, 8628, 90369, 343229, 247492, 99548, 264411,
    264419, 360875, 403515, 8680, 402333, 243273, 358641, 324412, 174353, 337295, 279460, 62767,
    299776, 225481, 178729, 207781, 414984, 48392, 197252, 232382, 324453, 324494, 216099, 62768,
    63917, 420604, 404564, 370305, 24320, 9666, 204258, 281427, 385825, 24406, 121645, 9752,
    271206, 373263, 370323, 329125, 248525, 187401, 371511, 77374, 24487, 166750, 385016, 271352,
    216296, 77541, 408199, 324499, 324521, 238551, 91853, 426318, 426731, 429383, 104011, 225795,
    47877, 324586, 121950, 324604, 402205, 342641, 428850, 329201, 42222, 301718, 227577, 219751,
    216594, 243084, 134563, 284292, 216644, 371254, 134614, 317206, 278813, 278828, 324629,
    398437, 324645, 325490, 270353, 342785, 392523, 388844, 232841, 269440, 293419, 324659,
    232848, 424039, 412658, 324677, 134870, 278910, 324691, 269456, 269473, 336979, 298176,
    265603, 122369, 255567, 277241, 52202, 424173, 122507, 52408, 175384, 429086, 176768, 389391,
    226141, 433634, 324816]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -2, -1) (1, 0,
  1) c43c450 = m43c450 := by decide +kernel
private noncomputable def c43c900 : List Nat :=
  [354369, 353620, 290793, 217204, 217228, 93472, 122716, 217263, 329503, 138644, 176924, 324927,
    185549, 252701, 68185, 327070, 372414, 387118, 329532, 217390, 324933, 217393, 149884, 401937,
    141987, 78597, 136104, 122953, 235659, 26425, 329597, 210696, 314862, 391183, 93845, 325002,
    337152]
private theorem eq43c900 : m43c450 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -2, -1) (1,
  0, 1) c43c900 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -2, -1) (1, 0, 1)
  ((c43c0 ++ c43c450) ++ c43c900) = m43 := (fastChain (fastChain eq43c0 eq43c450) eq43c900)
private noncomputable def c44c0 : List Nat :=
  [66873, 34329, 166769, 48213, 74, 124417, 125131, 34490, 43776, 52571, 125501, 180173, 26995,
    103009, 270370, 37558, 78860, 42523, 103063, 125487, 44576, 107762, 104089, 78926, 298999,
    68311, 205426, 249, 310417, 285984, 61664, 26715, 64543, 282303, 123088, 380, 279566, 70019,
    69875, 27423, 239547, 94014, 63985, 34780, 48875, 193322, 293182, 178755, 10505, 186887,
    163048, 106984, 271363, 35173, 381633, 571, 250110, 79457, 28714, 209419, 10618, 107190,
    128617, 129527, 11428, 10851, 1312, 285697, 11924, 79101, 37583, 189311, 166007, 80291, 35032,
    11971, 11846, 61642, 293926, 136347, 261006, 285652, 70936, 63277, 79646, 44090, 95279, 79657,
    36016, 39553, 220362, 115852, 243534, 320053, 287973, 260931, 175805, 52803, 28208, 49918,
    95199, 128730, 95416, 39148, 280399, 205848, 36040, 227848, 45984, 35840, 43683, 70716, 43943,
    54023, 1034, 150582, 142086, 38103, 95120, 158082, 68497, 1507, 158905, 111849, 35123, 129888,
    1639, 142806, 260892, 158151, 403191, 39583, 170145, 163602, 269674, 158602, 284731, 116922,
    337392, 1501, 48598, 44665, 101571, 11505, 104619, 199736, 199800, 314956, 81072, 2482,
    414029, 29468, 180547, 196577, 72826, 13605, 292295, 179356, 250060, 12805, 97507, 103621,
    325737, 151318, 221162, 2973, 16415, 248003, 299462, 83033, 147631, 299498, 130227, 46859,
    54594, 113110, 355315, 117658, 73397, 315082, 116498, 56335, 262356, 50875, 153264, 40968,
    56115, 325804, 290240, 209372, 299999, 187838, 144544, 5240, 208322, 1543, 45233, 39385, 1289,
    158035, 101068, 124924, 63200, 115691, 68548, 112597, 271544, 12680, 2471, 198503, 142133,
    201579, 142884, 54241, 103434, 71571, 101304, 54264, 193562, 13734, 72892, 112680, 193680,
    300407, 43978, 177269, 209110, 211824, 317590, 292893, 40090, 62293, 235486, 176056, 331066,
    151539, 206566, 38390, 229492, 35682, 170760, 278103, 294548, 102043, 83212, 290916, 348518,
    128697, 50815, 374603, 164595, 181444, 294597, 310468, 365432, 30001, 180676, 273146, 30018,
    4508, 67295, 84897, 255949, 153427, 83865, 15908, 132433, 372510, 132572, 239918, 62480,
    132680, 209714, 181635, 284784, 50412, 84301, 223527, 80561, 1164, 325690, 180525, 97403,
    112967, 117376, 201591, 136650, 286943, 286828, 12798, 185795, 152129, 300587, 30864, 178937,
    28944, 291543, 291558, 30931, 164132, 81453, 83055, 378072, 357217, 143107, 335591, 107389,
    269686, 162105, 237113, 74353, 127576, 123391, 73346, 226638, 96798, 16646, 270163, 17949,
    65115, 85684, 153311, 15318, 14474, 15351, 179545, 190402, 125932, 62312, 180728, 315731,
    316934, 159401, 117825, 321298, 152559, 113319, 311638, 151869, 15884, 40429, 46634, 187531,
    144341, 15962, 186035, 237190, 144391, 206813, 126359, 272962, 109064, 294380, 85871, 29189,
    270972, 325813, 267189, 171132, 127898, 252974, 117906, 129374, 195440, 223074, 30628, 31950,
    45612, 206193, 84261, 322700, 186078, 85999, 132849, 18317, 221545, 230155, 383197, 86140,
    236062, 331788, 118241, 86302, 248695, 285527, 309341, 337671, 218742, 391210, 305365, 325862,
    392966, 6085, 118600, 64419, 400331, 330826, 405849, 240007, 111746, 57483, 230768, 172082,
    358177, 267770, 202724, 172184, 346832, 420338, 325925, 325936, 269091, 296342, 74882, 292208,
    254782, 75033, 374827, 371672, 164956, 374181, 119427, 393095, 119479, 58164, 286085, 352766,
    245397, 58184, 178468, 256784, 296548, 275226, 291889, 428916, 326037, 172923, 325168, 390963,
    296797, 328215, 33154, 328238, 214795, 192318, 22653, 398336, 302210, 173614, 354568]
private theorem eq44c0 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -4, -1) (1, 0, 1)
  c44c0 = m44c0 := by decide +kernel
private noncomputable def c44c450 : List Nat :=
  [90099, 326134, 309941, 168051, 179761, 326147, 23053, 249173, 418944, 406892, 326188, 358854,
    33624, 234528, 433655, 257595, 121233, 184760, 297625, 264904, 121441, 297654, 115350, 340767,
    330110, 156680, 246488, 330652, 366562, 276987, 326236, 92174, 176624, 385474, 325514, 232879,
    326298, 318978, 413389, 409755, 68174, 135136, 315533, 252642, 135672, 326320, 242763, 334457,
    298627, 327098, 266145, 325599, 271317]
private theorem eq44c450 : m44c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -4, -1) (1, 0,
  1) c44c450 = m44 := by decide +kernel
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -4, -1) (1, 0, 1)
  (c44c0 ++ c44c450) = m44 := (fastChain eq44c0 eq44c450)
private noncomputable def c45 : List Nat :=
  [27, 93895, 199364, 157746, 48813, 157742, 48822, 46038, 220091, 160675, 66776, 63129, 301592,
    26816, 69622, 63175, 34554, 272002, 142076, 175732, 125579, 45185, 53452, 253597, 79400,
    107105, 260719, 43709, 42606, 125155, 300179, 37934, 236321, 150545, 11823, 28146, 49303,
    1058, 115745, 112497, 79949, 64914, 284659, 104486, 65086, 326701, 14674, 70779, 28512, 53998,
    70879, 115912, 44767, 71014, 189481, 80043, 243543, 82354, 226843, 372244, 341015, 116951,
    137521, 46654, 186440, 304627, 131341, 56507, 294740, 35084, 1105, 150782, 11067, 199753,
    63307, 267674, 13485, 239619, 46279, 97469, 200921, 81831, 180491, 13792, 164079, 40062,
    151364, 107346, 82242, 340888, 14113, 83011, 73050, 303187, 239835, 140360, 31092, 316165,
    4275, 98275, 250717, 226517, 17714, 178228, 326501, 182009, 336026, 325334, 20280, 365815,
    67728, 146252, 409553, 407940, 301011, 281723, 89164, 155465, 425172, 285183, 345608, 114664,
    401629, 315628, 216280, 195969, 77488, 371238, 394260, 254878, 350795, 205047, 210612, 66264,
    205170, 359668, 169162]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -8, -1) (1, 0, 1)
  c45 = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [195208, 52544, 26665, 38773, 100612, 160675, 108705, 66776, 10097, 46038, 48813, 180177, 27072,
    69618, 94164, 308882, 79400, 45719, 236289, 10383, 34912, 10332, 61579, 79295, 300179, 28505,
    95482, 79027, 114947, 287235, 208652, 43709, 68268, 104352, 53757, 303703, 10303, 49303,
    95453, 1689, 94638, 66789, 70322, 115654, 259247, 125155, 80078, 242274, 112497, 80510, 80631,
    34884, 272420, 104594, 158938, 1016, 301777, 236321, 235289, 312833, 79559, 42606, 11823,
    82354, 326701, 46654, 80361, 64884, 79949, 11042, 71014, 49950, 109331, 80043, 64707, 96160,
    13485, 3788, 272571, 13539, 30854, 12926, 40062, 239797, 290151, 49783, 14161, 248931, 243311,
    95943, 190347, 282461, 372244, 46939, 65465, 116951, 55104, 83628, 55180, 73858, 15856, 85821,
    83902, 14674, 294740, 3664, 79112, 45879, 2281, 39530, 1134, 163793, 1520, 63280, 163889,
    63307, 95547, 189481, 165980, 293971, 266875, 149049, 143023, 3796, 196487, 209019, 54809,
    311076, 239619, 115970, 187082, 128810, 72028, 304276, 201222, 124973, 316689, 262335, 294521,
    248257, 15095, 163187, 167162, 212275, 107464, 65427, 40890, 116936, 111927, 341015, 302650,
    272918, 16882, 140436, 253933, 357808, 218032, 190180, 241148, 293544, 137655, 17714, 350917,
    326501, 331734, 196771, 369390, 133338, 428627, 262867, 326730, 242035, 20280, 365815, 427985,
    138143, 197938, 67728, 146252, 270279, 416437, 402097, 325372, 390636, 154386, 260607, 390067,
    326755, 281731, 155465, 388586, 155565, 99555, 345608, 337305, 427211, 216061, 69309, 33788,
    315628, 290592, 428941, 394260, 33831, 285892, 185640, 241941, 427019]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -8, -3) (1, 0, 1)
  c46 = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [111266, 26581, 26820, 107879, 108705, 66776, 43848, 157746, 180177, 164, 160675, 10332, 293647,
    272002, 38809, 34913, 34554, 61579, 79027, 52715, 10784, 94638, 79918, 266345, 94164, 53702,
    136361, 109358, 69622, 104352, 284659, 49270, 150326, 1377, 104594, 208247, 66789, 66942,
    10451, 385419, 281559, 266848, 1477, 80527, 80631, 71014, 115829, 303703, 27754, 70434,
    280885, 71994, 95453, 11666, 136413, 64884, 272420, 158139, 63323, 107082, 271500, 30854,
    311108, 68625, 243647, 226581, 243311, 239835, 326516, 180653, 248257, 273368, 282461, 167162,
    85658, 83628, 241148, 109932, 288258, 304627, 14674, 79112, 66888, 95482, 39530, 38962,
    260867, 163793, 140030, 195344, 163889, 53757, 49950, 1689, 229039, 266873, 13485, 3796,
    243143, 54108, 209019, 254922, 81782, 13584, 200950, 189289, 12926, 12937, 270012, 73050,
    158680, 209598, 130270, 116824, 212275, 272918, 140436, 326673, 357808, 190180, 212748, 55180,
    326701, 98285, 253562, 55484, 223069, 137655, 17714, 181214, 178228, 3655, 117350, 47196,
    32088, 6014, 230428, 87202, 57289, 391239, 223891, 427985, 263408, 138143, 146252, 325372,
    414956, 275200, 154386, 325382, 326755, 281731, 231613, 203205, 356434, 290592, 399368,
    285892, 156975, 285397, 238978, 280285, 277520, 205025, 234941, 157503, 185640, 427019,
    353836]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -8, -3) (1, 0, 1)
  c47 = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [111266, 93895, 27, 298906, 157742, 107879, 164, 180177, 157746, 48813, 43848, 10332, 373548,
    108705, 175732, 26820, 45719, 266345, 253597, 236289, 34554, 272002, 260719, 34913, 10561,
    69622, 236321, 66942, 26741, 281559, 37920, 70282, 385419, 11666, 1105, 81516, 112497, 95482,
    35084, 284659, 784, 80043, 44148, 84362, 179437, 243311, 239835, 209598, 180653, 186440,
    250544, 266848, 35900, 1377, 260867, 1308, 79949, 104594, 208247, 303703, 369120, 272703,
    3796, 243143, 254922, 142915, 81782, 13539, 325769, 280885, 12937, 270012, 261155, 243647,
    226581, 163374, 303187, 31092, 65086, 116936, 255758, 29104, 381383, 137521, 131277, 98285,
    31740, 62446, 152920, 304627, 253562, 131341, 186060, 56507, 178228, 226732, 117333, 87200,
    391239, 145963, 336030, 325334, 148303, 20280, 245276, 412100, 111501, 421485, 238683, 329242,
    238796, 325562, 157503, 359668]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -8, -1) (1, 0, 1)
  c48 = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [26581, 66873, 26665, 108705, 160675, 52544, 34329, 48119, 66776, 125131, 74, 26994, 38845,
    26911, 34490, 43848, 45181, 10414, 38925, 208652, 94083, 34554, 34667, 94183, 27072, 103009,
    27095, 37623, 44580, 180177, 42523, 48884, 100740, 10332, 79027, 61579, 150281, 61664, 129715,
    285984, 299007, 783, 68311, 79457, 27423, 69875, 34938, 49303, 68268, 64543, 34912, 79295,
    380, 10834, 104352, 52715, 69836, 79093, 205426, 136361, 109358, 205595, 95547, 27564, 66942,
    45879, 128730, 293926, 229039, 125661, 129527, 240976, 39530, 281645, 151036, 79918, 79112,
    95321, 1477, 163826, 11428, 267674, 1689, 36040, 301777, 177860, 150526, 403191, 39385, 80631,
    79646, 115818, 53757, 39148, 303703, 227848, 243534, 104384, 115654, 166007, 46654, 149331,
    187838, 37583, 35018, 267658, 35032, 45233, 158082, 95218, 1507, 111849, 64884, 95416, 293889,
    280399, 71014, 115829, 205848, 12092, 158151, 43967, 293971, 79559, 81782, 292295, 116824,
    162105, 113110, 56115, 126344, 239547, 12201, 1543, 80561, 48598, 95199, 63277, 205705,
    129888, 44090, 163889, 272420, 103385, 39557, 28714, 267686, 282377, 303975, 369339, 199800,
    205920, 254910, 81126, 236524, 14866, 109530, 239797, 290151, 163602, 248003, 288281, 40698,
    233704, 101432, 143107, 209584, 271413, 170760, 73240, 168930, 15095, 282461, 123391, 167162,
    15318, 31269, 180711, 140453, 151775, 117825, 190199, 241148, 73858, 85154, 41209, 132433,
    372510, 299999, 288258, 65726, 47150, 14674, 284784, 5227, 178228, 152113, 61749, 101068,
    151069, 1647, 49950, 3796, 112415, 104626, 12680, 12700, 254674, 198503, 13539, 325650, 30854,
    81181, 185795, 71621, 112680, 12926, 12937, 270012, 68625, 325215, 197264, 50469, 325741,
    151318, 163386, 104885, 220174, 221162, 40062, 107346, 44189, 187610, 164081, 400356, 187115,
    351646, 130015, 72028, 130463, 378072, 303177, 151539, 206566, 243297, 38390, 158680, 326516,
    180653, 40147, 127846, 168592, 117581, 190347, 163187, 150082, 73346, 181365, 236708, 56385,
    294825, 140436, 190402, 218032, 125932, 4508, 161983, 127106, 190180, 212748, 51003, 55180,
    55191, 36738, 132383, 132408, 144399, 55476, 4948, 96066, 294370, 18133, 117308, 131371,
    170591, 137655, 17714, 181635, 30628, 62052, 152069, 350917, 3655, 45612, 3664, 319562, 18212,
    288392, 32088, 254361, 357930, 244594, 337671, 249035, 230477, 255071, 56953, 19757, 423185,
    87202, 57289, 334489, 240007, 406718, 326901, 427985, 138143, 148841, 395766, 172082, 267770,
    363878, 248340, 305977, 325925, 270279, 87961, 249808, 325372, 414956, 269161, 338602, 154386,
    380578, 390067, 326755, 326772, 281731, 257175, 328223, 192318, 192336, 183728, 154931,
    337305, 427211, 297625, 232416, 297681, 91439, 216380, 424481, 390451, 290592, 126781, 259126,
    24905, 399368, 285892, 219930, 419362, 285920, 92640, 25577, 285397, 93208, 249445, 122553,
    280285, 267604, 419170, 243110, 334457, 205025, 210612, 211404, 122800, 122822, 234941,
    111248, 34288, 281377, 93798, 241941, 427019]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -4, -3) (1, 0, 1)
  c49 = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [126922, 100612, 166769, 124417, 180173, 69618, 38773, 10097, 310417, 271363, 37558, 10563,
    123088, 48875, 139906, 27700, 39462, 10383, 10303, 111564, 285697, 78926, 311042, 100881,
    95453, 28505, 147144, 312833, 3788, 108762, 1501, 95120, 158277, 61642, 136347, 115852, 2471,
    82508, 294355, 106984, 44665, 49918, 1134, 34884, 158043, 158099, 11042, 208823, 158938,
    40549, 375259, 304187, 170145, 193562, 317590, 167093, 82354, 331066, 248931, 284731, 248257,
    131732, 55104, 310468, 253933, 159401, 194222, 41139, 167507, 209372, 293544, 337392, 138863,
    54743, 159598, 5240, 331734, 230155, 133325, 118600, 330826, 111754, 20280, 187852, 196331,
    219182, 121911, 210510, 382630, 104022]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -8, -5) (1, 0, 1)
  c50 = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [63056, 126922, 100612, 69647, 26654, 69622, 10097, 38773, 260668, 310417, 94215, 271363, 45721,
    199513, 39462, 10383, 161260, 111564, 64060, 27700, 10303, 311042, 100881, 44593, 3788,
    389022, 70670, 108762, 34884, 261048, 80383, 158277, 269911, 52651, 61839, 201213, 115778,
    158043, 136413, 158099, 142806, 158139, 208823, 1467, 158938, 12042, 312833, 48257, 169860,
    80732, 304187, 200241, 13142, 261248, 54566, 236455, 211929, 109003, 278060, 278079, 282521,
    299510, 83172, 144031, 137296, 243944, 186605, 15995, 293544, 85434, 138863, 54743, 320207,
    331734, 133325, 209788, 103897, 178437, 24532, 265204, 121911, 185602, 104022]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -8, -7) (1, 0, 1)
  c51 = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [48100, 63056, 69647, 340027, 69622, 27135, 166769, 38809, 26884, 199513, 266627, 37558, 26715,
    293647, 63323, 53702, 48257, 303, 45764, 111564, 247941, 10451, 311042, 64726, 282303, 123088,
    161260, 157885, 100881, 1289, 34884, 80383, 158283, 158139, 48951, 158938, 147434, 260906,
    61839, 201213, 137101, 293544, 267195, 266848, 44665, 158043, 136413, 101571, 158099, 112545,
    64921, 284659, 208823, 12040, 127409, 107082, 80732, 13580, 200241, 195865, 243661, 201222,
    54566, 30996, 38366, 284731, 236636, 160952, 151603, 282521, 44255, 137296, 36530, 147503,
    243944, 41120, 209357, 15995, 65264, 85434, 281100, 138863, 54743, 85999, 133325, 220193,
    37299, 207795, 216287, 138931, 265204, 121911, 210555, 277520, 141847]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -8, -7) (1, 0, 1)
  c52 = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [63056, 111266, 166769, 157746, 260668, 180173, 27135, 38809, 69622, 37558, 26715, 48875, 80527,
    139906, 282303, 49270, 161260, 247941, 10451, 293647, 303, 123088, 1289, 44665, 158139,
    284659, 63323, 53702, 201213, 337392, 62480, 106984, 111564, 34780, 266848, 95120, 266627,
    95279, 142806, 52651, 320053, 311108, 209372, 267189, 426, 49918, 136413, 53887, 140030,
    158099, 127409, 260906, 61642, 136347, 115852, 107082, 243143, 2471, 180547, 13584, 193562,
    72892, 84382, 284731, 236636, 137296, 15468, 159401, 288344, 281100, 47196, 85999, 18953,
    330826, 328247, 265204, 353561, 277520, 141847]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -8, -5) (1, 0, 1)
  c53 = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9937]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -4, -3) (1, 0, 1)
  c54 = m54 := by decide +kernel
private theorem sp54 : fastSparse 24 30 m54 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9937]
private theorem eq55 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -4, -1) (1, 0, 1)
  c55 = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [27, 93895, 9955, 69622, 157742, 63102, 205395, 136228, 514, 125501, 111545, 26960, 10491,
    26995, 37583, 94014, 64155, 142076, 68274, 272002, 49303, 260719, 64535, 303, 26816, 34739,
    35173, 193322, 136219, 270370, 53452, 293192, 253597, 79495, 322417, 34825, 125579, 279251,
    169467, 123161, 284613, 10634, 28173, 287954, 271363, 272331, 688, 376002, 107190, 408046,
    49329, 111329, 813, 103394, 249964, 196029, 259361, 895, 208784, 11345, 290860, 163741,
    287973, 11609, 109432, 64107, 175805, 303719, 286077, 287986, 79994, 64694, 150582, 222297,
    79884, 94643, 1034, 327126, 243543, 261006, 45284, 35123, 127271, 39174, 260939, 1543, 112497,
    35084, 53998, 95120, 11067, 104753, 128638, 70801, 39553, 101647, 1105, 270032, 30721, 37979,
    54023, 209417, 49916, 1134, 28360, 44767, 36016, 95534, 205848, 79702, 35980, 150768, 124924,
    64914, 53757, 1698, 28466, 30700, 70779, 70716, 286834, 28490, 43907, 1507, 95416, 284659,
    158151, 1154, 199738, 260906, 158905, 71042, 189586, 13520, 36112, 189994, 299179, 12665,
    392635, 62159, 193532, 142915, 327168, 45440, 180547, 327241, 71544, 284805, 12844, 250651,
    54305, 179437, 176047, 68687, 317590, 217797, 151185, 186912, 107346, 72990, 164081, 16415,
    5358, 236189, 13170, 139051, 43101, 256052, 96539, 268562, 82447, 71471, 335591, 38391, 53071,
    16646, 102115, 56350, 354418, 65086, 341015, 44297, 255758, 109013, 164595, 40966, 84974,
    55228, 193778, 143470, 382932, 85016, 65652, 66619, 241405, 36650, 151946, 300553, 41186,
    327225, 152000, 181106, 261753, 361643, 153427, 15962, 98275, 31740, 294683, 186440, 317810,
    62482, 96076, 56507, 16206, 137655, 131399, 30628, 226732, 43342, 310311, 208322, 369134,
    357752, 229317, 142839, 286911, 101675, 241204, 222717, 254922, 68425, 112969, 188248, 39918,
    127738, 81119, 101304, 310212, 277909, 200950, 179306, 300395, 12822, 206337, 261343, 13792,
    81964, 43970, 163111, 151108, 2043, 261580, 61877, 237074, 322710, 82136, 200226, 71359,
    273304, 284716, 13149, 38316, 268332, 241001, 164132, 14101, 82265, 95886, 208928, 63235,
    62289, 158594, 176048, 103703, 46408, 206566, 46859, 284750, 130270, 35682, 129346, 116922,
    65059, 236693, 241276, 190128, 300502, 244056, 73552, 40306, 244066, 149224, 82677, 186942,
    284887, 136879, 110248, 132221, 397885, 209302, 108330, 190435, 197517, 31586, 116536, 325804,
    282132, 278220, 152911, 132543, 132557, 98264, 55418, 132572, 369271, 250544, 113485, 322661,
    141000, 61986, 131341, 147564, 85836, 163264, 144539, 201502, 223092, 63493, 149101, 194346,
    5249, 313150, 249610, 350929, 117333, 112891, 12610, 36110, 45422, 266690, 54108, 180525,
    196487, 147293, 80696, 104641, 272584, 247116, 12390, 322536, 286943, 54817, 124624, 325650,
    254910, 13605, 179371, 322554, 229300, 189289, 67102, 327196, 206401, 290125, 193680, 300407,
    325737, 63350, 285510, 151139, 291543, 67409, 103660, 82222, 30931, 322565, 151477, 235486,
    315020, 30980, 149152, 97618, 292509, 223634, 67481, 83365, 348518, 116498, 74407, 109852,
    195437, 4158, 268357, 408420, 50218, 170485, 3381, 151932, 41180, 3408, 152665, 30234, 148795,
    149281, 152777, 171213, 98177, 115167, 17245, 132383, 15833, 83849, 144341, 200592, 279411,
    38503, 51180, 294380, 270972, 16188, 4976, 143657, 284922, 132722, 223074, 5629, 200763,
    50366, 193848, 36854, 186737, 112855, 152101, 5240, 178228, 271427, 293230, 29428, 236731,
    104795, 222783, 250060, 300585, 186903, 175885, 162076, 81453, 357217, 303187]
private theorem eq56c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [14292, 140722, 261703, 147816, 84993, 209314, 15978, 62476, 199953, 327359, 152052, 102340,
    282467, 373582, 393710, 182009, 248695, 98626, 335772, 327523, 285558, 56717, 331345, 5800,
    268888, 118521, 18782, 392811, 218711, 423930, 285008, 5855, 374713, 407710, 396824, 32197,
    230516, 408753, 65898, 108533, 274374, 429021, 145557, 196856, 274390, 391667, 234206, 133562,
    114099, 327596, 349022, 291054, 145691, 253084, 267366, 248323, 295856, 287848, 383500, 6656,
    390205, 323175, 102477, 87200, 118600, 87231, 330807, 271762, 19835, 254570, 145885, 358034,
    337214, 133725, 402055, 299631, 260335, 327674, 142508, 145969, 390836, 114229, 327689,
    228463, 336026, 325334, 20269, 327718, 32420, 419970, 133872, 408089, 197891, 57645, 327744,
    182716, 138179, 237844, 313503, 253752, 323379, 302751, 134011, 202724, 68873, 325664, 287570,
    138202, 254782, 119101, 296450, 302777, 159734, 411325, 358264, 110655, 402209, 288961, 7059,
    352685, 352701, 344913, 258735, 403298, 191771, 7114, 420041, 114299, 325978, 327920, 327943,
    126626, 191868, 287696, 287113, 287120, 67923, 327983, 58535, 315382, 365338, 183487, 328029,
    332652, 359611, 252124, 210163, 255250, 187660, 202892, 328095, 328096, 179713, 235833,
    202901, 33067, 328128, 99059, 89038, 369865, 231565, 47535, 257129, 214702, 154710, 267511,
    348029, 318395, 390961, 386289, 219291, 328238, 154841, 111501, 214795, 203235, 401435,
    412052, 126739, 323993, 264186, 418443, 89382, 203279, 259669, 89416, 234394, 328293, 285113,
    75940, 283712, 220683, 410277, 328309, 397720, 328335, 51592, 328348, 103948, 354515, 173347,
    51602, 285120, 257234, 8559, 328611, 425172, 285183, 168051, 394840, 120763, 380791, 23170,
    51668, 99523, 76603, 325420, 328640, 173865, 289300, 429026, 240602, 428283, 238364, 386839,
    328703, 314177, 394904, 203668, 257495, 156091, 232147, 328764, 307377, 161125, 221007, 23746,
    328783, 328794, 276432, 328809, 90877, 234516, 328876, 264757, 395645, 163326, 156207, 429051,
    328906, 328915, 326188, 257580, 60204, 386360, 433653, 232299, 184682, 174353, 291271, 121233,
    225435, 184760, 370270, 370274, 210839, 319864, 329014, 193191, 424138, 207781, 204176,
    121466, 329056, 174526, 249241, 195166, 62793, 156495, 385115, 216176, 340767, 433358, 385825,
    166735, 204300, 33799, 248525, 156600, 216280, 156653, 384285, 189424, 146404, 371788, 300167,
    317206, 228895, 285343, 146473, 329264, 388788, 325512, 318975, 392523, 48428, 375577, 157129,
    217012, 234813, 290721, 48010, 356573, 233128, 382857, 239120, 314695, 333461, 265855, 316988,
    330708, 377153, 265910, 384811, 280731, 260056, 160535, 157418, 271971, 93176, 327038, 370577,
    135672, 176768, 325562, 388897, 277583, 122628, 175455, 329434, 175459, 337068, 329440,
    204937, 210578, 93374, 242763, 329469, 248187, 334457, 242812, 329507, 422507, 226327, 141908,
    61399, 329532, 157503, 329548, 136074, 220071, 100534, 78597, 350858, 122953, 235659, 329587,
    239493, 26510, 359668, 160626, 205324, 308820, 279230]
private theorem eq56c450 : m56c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -2, 1) (1, 0,
  1) c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -2, 1) (1, 0, 1)
  (c56c0 ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [100633, 34346, 315665, 108705, 48162, 66776, 63129, 48213, 166769, 48479, 129688, 53409, 529,
    48817, 100780, 220091, 52589, 10395, 199364, 112235, 78860, 269869, 279562, 107781, 266352,
    10167, 157808, 147111, 458, 252724, 243476, 142063, 285629, 63175, 10159, 94839, 310124,
    301592, 61611, 239547, 78942, 355, 124492, 157842, 94454, 78926, 142043, 44637, 104075, 44557,
    157826, 199420, 42674, 199221, 94768, 69875, 53515, 52629, 52571, 68311, 125602, 10914,
    139869, 205609, 247672, 53770, 39102, 195219, 101005, 52803, 205441, 66357, 150786, 80361,
    11888, 150545, 53929, 385419, 49360, 115912, 11846, 115632, 42606, 161345, 175725, 49886,
    49568, 147229, 49617, 124517, 64395, 293957, 166238, 45984, 319342, 211492, 61678, 44598,
    95357, 54079, 101088, 142806, 48618, 104547, 784, 95202, 385134, 101039, 125216, 35900,
    240976, 95331, 1101, 150844, 128730, 68497, 35117, 169230, 1671, 108368, 158139, 266598,
    80009, 80174, 39017, 115745, 299071, 70879, 163827, 95218, 1520, 150971, 163885, 28544, 12163,
    79540, 44801, 139954, 127510, 151392, 206427, 82113, 82242, 201138, 110144, 236838, 281035,
    195874, 147512, 152710, 14586, 190490, 16167, 268233, 108762, 129971, 279583, 63277, 63280,
    94622, 199774, 150760, 160800, 147434, 188269, 42986, 130086, 188313, 193952, 375453, 286820,
    151427, 175869, 13706, 114996, 45485, 284689, 250287, 180596, 36251, 159115, 164079, 35618,
    163402, 81425, 239586, 223309, 81508, 81541, 13360, 80879, 65368, 65383, 50729, 55762, 248287,
    4275, 130817, 46539, 143506, 4852, 344170, 164340, 170502, 15659, 83785, 241419, 50275, 46634,
    181543, 83865, 124993, 250717, 126342, 327336, 210787, 171119, 16230, 30574, 261033, 28512,
    28543, 268469, 63323, 28437, 127698, 239612, 140115, 80662, 30770, 322520, 130358, 62138,
    12712, 128648, 111371, 272720, 71676, 168897, 35573, 68445, 361565, 62234, 55672, 82175,
    235714, 151461, 360442, 159144, 299241, 175916, 163366, 187762, 227823, 152167, 280786,
    169951, 335581, 151556, 209193, 277884, 161961, 262047, 83420, 374603, 127482, 241282, 74509,
    46515, 36613, 200569, 301971, 167557, 117850, 132435, 325062, 171081, 131292, 123836, 291620,
    190543, 47124, 144424, 293544, 56167, 132680, 273625, 105169, 161629, 29189, 18174, 43297,
    74090, 55574, 159593, 111961, 98580, 191007, 5781, 292578, 335809, 56798, 191071, 5824, 19313,
    87022, 6475, 133537, 57120, 211229, 191230, 396849, 254545, 47294, 87134, 137983, 241529,
    411247, 337495, 224025, 207074, 419739, 171938, 234316, 380509, 194774, 365990, 253384,
    255239, 428225, 126685, 37125, 224953, 360353, 22142, 306630, 402179, 376600, 186183, 257212,
    283745, 336366, 330230, 99472, 23108, 292716, 162759, 381459, 9443, 321112, 90956, 68067,
    330639, 225444, 324417, 234548, 193251, 412930, 204344, 386626, 60744, 258955, 216629, 255491,
    329253, 141561, 386957, 234845, 367216, 383413, 61150, 375825, 377169, 298557, 266008, 64362,
    330935, 354369, 26090, 331577, 234898, 240342, 337075]
private theorem eq57 : m56 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -4, 3) (1, 0, 1) c57
  = m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [66873, 105, 34505, 34322, 48813, 69673, 26636, 45719, 10003, 260157, 208658, 45185, 94400,
    293770, 79008, 95081, 27717, 161795, 38869, 158010, 109464, 169435, 147124, 27804, 249574,
    34707, 64583, 226554, 972, 279247, 64448, 112121, 70214, 48204, 44077, 37908, 115374, 34776,
    279856, 39126, 151023, 95279, 189481, 80113, 294281, 10650, 68535, 44104, 200791, 304168,
    138768, 72839, 13834, 331644, 96577, 151961, 315107, 209384, 107105, 64162, 11126, 158207,
    101543, 290980, 42640, 115864, 35202, 12325, 115760, 268140, 211519, 268083, 209032, 1907,
    247847, 148779, 81831, 348624, 277924, 209110, 82082, 315712, 2264, 36315, 177404, 211559,
    72123, 67457, 80891, 304757, 48548, 176135, 3196, 164305, 98104, 132231, 3487, 152829, 123806,
    98224, 55396, 153531, 325310, 206146, 205810, 40463, 105232, 181217, 400401, 190981, 65800,
    383211, 367500, 19905, 219069, 327768, 407940, 183087, 330048, 393148, 393158, 283631, 207432,
    419633, 214817, 347969, 155565, 176484, 267543, 403560, 321823, 238713, 92416, 308485]
private theorem eq58 : m57 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [69606, 66873, 48813, 105, 37558, 74, 69673, 45719, 94400, 293770, 27717, 140004, 180173,
    106984, 195245, 45185, 249574, 27226, 112049, 169435, 397, 104089, 147124, 279247, 34554,
    79101, 70214, 37908, 115852, 228052, 34780, 80113, 320059, 325243, 125487, 380, 101543,
    189481, 320596, 331644, 292948, 288142, 144399, 226542, 325310, 205810, 103225, 189311,
    290980, 63307, 44104, 268140, 200791, 80672, 247847, 138768, 72839, 81831, 206388, 365074,
    186375, 13834, 209110, 82082, 315712, 2264, 36315, 269674, 331066, 124973, 31019, 158663,
    29868, 67457, 304757, 73420, 176135, 55806, 3196, 261786, 36781, 55396, 209372, 187830, 50304,
    302677, 110336, 105232, 56726, 19905, 405849, 65942, 407940, 164958, 89083, 383922, 207432,
    89218, 176484, 33624, 325433, 92416]
private theorem eq59 : m57 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 24 30 m59 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [9937]
private theorem eq60 : m57 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [9937]
private theorem eq61 : m57 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [69606, 66873, 34346, 74, 38764, 48813, 48213, 63129, 34554, 166769, 199364, 279562, 310124,
    42581, 180173, 125131, 37558, 301584, 69673, 63175, 104089, 34780, 380, 266352, 26715, 303876,
    208466, 109370, 61664, 68311, 69875, 107762, 239547, 45719, 78860, 103063, 103225, 53583,
    210931, 106984, 175732, 125487, 45889, 64448, 10132, 66357, 195219, 129156, 150545, 79101,
    115632, 163713, 28146, 36040, 115852, 95202, 42606, 129771, 28512, 101005, 79949, 11846,
    228052, 45984, 157842, 78926, 39017, 52803, 290980, 28208, 61803, 320059, 199668, 150844,
    147229, 115912, 63307, 1312, 28585, 53913, 35840, 95331, 101558, 101088, 1639, 169230, 37908,
    54035, 115745, 38103, 27937, 142162, 150760, 12163, 200011, 209110, 83394, 55036, 236838,
    261786, 209372, 261837, 30410, 327336, 252970, 55574, 44049, 266477, 95279, 11103, 36077,
    68548, 3802, 61853, 151427, 357780, 104877, 96327, 360442, 40090, 269674, 299462, 83033,
    31019, 158663, 65405, 5364, 262047, 131882, 110144, 237130, 212015, 17959, 127482, 292948,
    329651, 193766, 83865, 240770, 261816, 190544, 201443, 29189, 209714, 85459, 195440, 147582,
    84235, 31950, 284784, 326501, 74211, 340685, 299071, 189311, 68497, 101571, 1520, 80361,
    63280, 268469, 11082, 270778, 271544, 130416, 138768, 325769, 72826, 159007, 365074, 188328,
    284703, 72892, 271557, 282507, 68445, 38025, 13993, 159115, 304008, 62273, 267020, 84399,
    64188, 166285, 82242, 54460, 4063, 83011, 14145, 331066, 175916, 222643, 13302, 151556, 81541,
    80891, 123667, 206601, 239651, 269686, 31092, 223372, 419464, 40267, 44278, 55806, 374603,
    117850, 190490, 46634, 177455, 346068, 250717, 144424, 331339, 187540, 105169, 171119, 294385,
    218164, 74090, 84261, 50412, 116602, 253788, 18575, 223670, 410066, 287048, 133709, 330826,
    224025, 405849, 118678, 240007, 57483, 65942, 20280, 171938, 146252, 150030, 57817, 323557,
    323609, 374856, 344886, 407940, 164956, 58023, 119301, 106259, 312487, 422903, 281723, 383922,
    271856, 306630, 264150, 349408, 336367, 120751, 418471, 326173, 402333, 297253, 192644, 33624,
    234528, 225372, 337287, 225467, 165468, 297625, 324453, 412930, 232514, 77374, 204363, 77438,
    77488, 371238, 258955, 129428, 284292, 134614, 325433, 141561, 308120, 333542, 354369, 61293,
    66264, 205170, 227957, 329942, 325599, 136096, 331305, 93781]
private theorem eq62 : m56 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -4, 1) (1, 0, 1) c62
  = m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [315665, 38931, 142043, 66776, 195245, 108705, 157808, 53409, 220091, 94454, 45185, 293770,
    100780, 112235, 107781, 142063, 269869, 34490, 285629, 94768, 139869, 310, 112049, 124492,
    247672, 169435, 70214, 385419, 288007, 252724, 243476, 44637, 49886, 48618, 39654, 158424,
    49405, 101039, 195874, 325243, 27226, 107105, 279583, 128730, 35117, 28544, 79540, 189481,
    784, 166238, 115691, 211492, 2323, 193926, 247847, 151392, 196535, 315082, 248287, 4275,
    288142, 137589, 268233, 108754, 35900, 28543, 129971, 1101, 70879, 163827, 158082, 101068,
    199753, 163885, 68535, 124517, 199770, 108368, 39148, 63323, 49976, 266598, 64395, 127698,
    314956, 81831, 39939, 186375, 168897, 340929, 243647, 400889, 268163, 82113, 315712, 164079,
    36315, 177404, 151461, 226827, 163366, 209193, 73097, 80879, 161961, 304757, 73420, 55762,
    36781, 185886, 325062, 123836, 62455, 144399, 223451, 331551, 325308, 261882, 16167, 170622,
    335809, 331478, 389493, 234316, 301011, 126685, 285840, 59587, 388647, 370319, 310403, 60744,
    386957, 246691, 266008, 240342, 243111]
private theorem eq63 : m62 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [34329, 157746, 64491, 220091, 66776, 195245, 205426, 293770, 45185, 100780, 111515, 44637,
    381633, 34490, 310, 70047, 94768, 52571, 48513, 43776, 46038, 72783, 96114, 199753, 104486,
    142086, 107105, 49882, 254351, 70980, 49976, 28714, 1058, 303892, 315082, 132433, 331551,
    128730, 95263, 124517, 39148, 280399, 158424, 79540, 221166, 222049, 82354, 175888, 29855,
    211564, 54977, 73397, 175935, 248287, 4275, 15908, 144375, 62455, 325243, 294740, 84301,
    268214, 70879, 111849, 163885, 129888, 44090, 68535, 1671, 35264, 64395, 189481, 115691,
    29364, 314956, 228324, 81072, 130403, 143055, 97469, 81831, 400889, 315712, 164079, 177404,
    340888, 107937, 151461, 164118, 226827, 116001, 80847, 143107, 73097, 80879, 244028, 161961,
    55740, 65427, 294599, 162261, 123798, 144399, 325308, 30423, 285452, 389879, 383710, 395166,
    251409, 389493, 234316, 98992, 323572, 258712, 371672, 301011, 126685, 89164, 369308, 403515,
    369249, 264940, 370305, 428850, 278828, 385474, 333578, 363812]
private theorem eq64 : m62 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 24 30 m64 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [9937]
private theorem eq65 : m62 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 24 30 m65 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [9937]
private theorem eq66 : m62 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [9937]
private theorem eq67 : m56 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [9937]
private theorem eq68 : m56 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-4,-3) (1,0,1) R09.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq54
    sp54
private theorem done55 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-4,-1) (1,0,1) R09.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done43 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-8,7) (1,0,1) R09.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done59 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-8,5) (1,0,1) R09.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq59
    sp59
private theorem done60 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-8,5) (1,0,1) R09.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-8,7) (1,0,1) R09.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done57 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-4,3) (1,0,1) R09.union m56 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-8,3) (1,0,1) R09.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done64 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-8,1) (1,0,1) R09.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq64
    sp64
private theorem done65 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-8,1) (1,0,1) R09.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq65
    sp65
private theorem done66 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-8,3) (1,0,1) R09.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done62 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-4,1) (1,0,1) R09.union m56 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-4,1) (1,0,1) R09.union m56 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-4,3) (1,0,1) R09.union m56 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done56 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 23 29 dirs23 dirs29 (4,1,2) (0,-1,0) (1,0,1) R09.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 23 29 dirs23 dirs29 (4,1,2) (0,-1,0) (1,0,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo8.R09.NegY
