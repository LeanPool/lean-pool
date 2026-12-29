/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R11Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R11.NegX
/-- Packed bitset 0 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask0 : Nat := sunMask% [
  "44f9f8ccf4f17ff7fbf0f2f060f0f8ffffff6ffff8f1f3f1fff2f2g12/62f2f3fff0f040f0fac0f1f055f1",
  "f5g12/53f1f1g12/060f8f1f5f1ff6ff8faa2f1f229f8f0f4f0ff77fdfff4f4g13/464f5f0a1f0ffffffff",
  "f0f0f531f1f020fcfffffff331f3fffffff40f902450f80fffffff2f2a26f2f08cf9f884f4f10f11191ff0",
  "842g12/420011521000c2001a662332d9999f4f00d1fffffff31191g12/871090ff1159fff210a2101c92d",
  "f128fff10f3359fff9052g12/c250f5a23a32f2111ac2f110f33337f232f3ffffff97131ffffffffaf988f",
  "6f4801f1119f2f20132f008029f404f4f4cffffffff8042g12/420011665445f2001b4301005f11194a00c",
  "1ffffff9b99f9ffffff5ffd55ffffff5f575dffffdd7f555d5fdf57df5f5dff55ddff5d57g12/5f77555f7",
  "7575f555f5f55d75f55f55f55d5ffffff5f555dffffff49fb414c01a15f35f9f8ff01780109ffffffff4f0",
  "1ff1193ff0943g12/4a033f4a1f014f455f4cc5457951f14f11c1ffffff5f5575fffffff1ff11f51f91ff3",
  "f19f5ff55f99fb9ff9f11ff5f11f11f91ff3f53g13/31f11f31f11ff3f3ff11f19ff9f9ff11fd9fffffff3",
  "bfb3fffffff3fb73f733b3ff33bbfbf3b3fffffff3bf33ffffbbf373b3ffb373g13/37733f3337bf3333bf",
  "37773f333b3f333f3fffffff3333g10/9119ff99d1ff119fff3113ff1191fff113fff33fff591fff553g12",
  "/5ff1111ff1911ff19b5ff1115ffd5dfff5f5fffffffff9f9ffffff89ff88053f841f1519f1f6002100fc0",
  "1df000f4ff0f11f91ff004g13/43003f031000ab233a6f01005111f14544c5ffffff1b1111ffffff00fd00",
  "0f00821f19f9f8fa8820f80822bf220f4f1ff111dfff88cag12/626233aa98ca00501ac989ac5191152010",
  "f1ffffff1b111fffffff10fb001400af1ff119f0f20f30f52898ff881f6f00f13191ff00f2g12/5200f5f6",
  "100032223a500100d11111dc54c5ffffff13111fffffffc0f9f0c4f0f0dff1fdf0f2f4e0f2f8c0fff0efff",
  "f2f1f3f1fff0f2g12/c2f0f1e2f2f3eafaffcff1f0d1f1f1caf0f9ffffffd7f5ffffffff44fd44048f801f",
  "11fbf0f2f1f0004800bf008fcf88f1919fff88cag12/4646559a98ac04011fcc89cad111f10003c1ffffff",
  "131931fffffff1f991ffffff1f1139f5f311a98888ffffff0f4f10f11f99ff10f2g12/42f011ffffff1931",
  "1ff4032f7111310000c1ffffff131111ffffff0aff0f0e4f8f1f5f1ffeff4f2a0f0f0a9f0f0f4f2ffb1fbf",
  "ff0f4g13/4a0f1ffa1f0fca0f9f4e4f5f7b3fffcecfffffffff1b1f1g13/9c88881ff199f0f201ffffff1f",
  "9f193f5f11f11195ff014g13/420f112f50f400001affffff5111119115f1ffffff171115ffffff22fb2f0",
  "c00f03f333bf9fa88320008f89f880f4f01f13191ff0062g12/cf02f146544400001a400100d99b994000f",
  "1ffffff131911ffffff80f9f0848082ff1159ffffffa4200a809f08ef4f44f15191ff5153g18/c21002808",
  "01fc4454fd191f1cf44e5ffffff931319ffffff8ff9884500801f1519f0f210a0000f44dff49fcf88f555d",
  "5ff0046g13/a401f02100002001f6223225191110000c1ffffff9bd999ffffff8cf9a80541a05f557ff0ff",
  "20a00128009f210f4f24f311f1ff0172g12/464775f2112004013fc88dba51193f0001e1ffffff1351f1ff",
  "ffff08f9802c04c01f1319fef222280848089f0fffffffff1193ff1353g18/2a32f2fa223e4a0140595191",
  "0808f1ffffff1b191ffffffff4f930f504b5ff3139f0f230f0003cf09fffff6fb0f311b9ff4072g19/2103",
  "0f020baf00534f11931f000f1fffffff3113fffffff00f9140c10845f111ff0f22430120ca89f8c0fff04f",
  "333f7ff1047g12/6272378ab8cd00101e4f110451131f2010f5ffffff1391f5ffffff0ff9ff0f00a55f119",
  "dfff60d3f203d2f9f050f4f05ff1595ff0247g18/0f30250f001f4f01055f11f50f04cdffffff1f9115fff",
  "fff48f9004ff080df9999f2f2f060000862bf22ff6f62ff1191ff2842g12/4200f15f575561029a4041045",
  "51113401ff1ffffffdb99d9ffffff46fd44060080ff1119fff646f20f08829f004f4f0ffb9999ff8442g12",
  "/42001f02122002f11ff37333db999b1640c9ffffff331151g246/"]

/-- Packed bitset 1 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask1 : Nat := sunMask% [
  "40f9f044f0f17ff3fbf0f2f060f0f8ffffff4ffff0f1f1f1fff0f2g12/62f2f3fff0f040f0fa40f1f051f1",
  "f1g12/53f1f1g12/060f8f1f1f1ff2ff0f220f1f029f0f0f4f0ff75fdfff0f4g13/464f5f021f0ffffffff",
  "f0f0f531f1f020fcfffffff131f1fffffff40f900450f80fffffff2f2226f0f08cf9f884f4f10f11191ff0",
  "042g12/42001152100040001a622332d9999f4f00d1fffffff31111g12/871090ff1119fff210a21018929",
  "f108fff10f3119fff1052g12/c210f1a23232f2111ac2f110f33333b232f3ffffff93111ffffffffaf988f",
  "6f0801f1119f2f20132f008029f004f4f44ffffffff0042g12/420011465445f2001b4301005f11110200c",
  "1ffffff9b99f9ffffff5ffd55ffffff5f555dffffdd7f555d5fdf555f5f55ff55d5ff5557g12/5f55555f5",
  "5555f555f5f55555f55f55f55d5ffffff5f5555ffffff49f9014c01815f11f9f8ff01780109ffffffff4f0",
  "1ff1191ff0143g12/4a011f4a1f014d455f4c45455911f14f11c1ffffff5f5555fffffff1ff11f51f91ff1",
  "f19f5ff55f99f99ff9f11ff5f11f11f91ff1f53g13/31f11f31f11ff3f3ff11f11ff9f9ff11fd1fffffff3",
  "3f33fffffff3fb33f733b3ff333bf3f333fffffff3bf33ffffbbf333b3ff3373g13/33333f33333f3333bf",
  "33333f33333f333f3fffffff3333g10/9119ff9991ff119fff3113ff1191fff113fff33fff191fff153g12",
  "/5ff1111ff1111ff11b5ff1115ff555fff5f5fffffffff9f9ffffff89ff88051f801f1119f1f2002100f80",
  "19f000f4ff0f11f91ff004g13/43001f03100023233a4f01005111f14544c5ffffff131111ffffff00f900",
  "0f00801f11f9f8fa8820f00822bf220f4f1ff1119fff88cag12/6222338a988800101ac989885111110010",
  "f1ffffff13111fffffff10f90014008f1ff119f0f20f30f10898ff881f4f00f11191ff00f2g12/5200f1f2",
  "100032223a5001005111115454c5ffffff13111fffffffc0f9f0c4f0f0dff1f9f0f2f0e0f0f8c0fff0efff",
  "f2f1f1f1fff0f2g12/c2f0f1e2f2f3eafaffcff1f0d1f1f1c0f0f1ffffffd7f5ffffffff44fd44040f801f",
  "11f9f0f2f1f00008009f008fcf88f1119fff88cag12/4644559a988800011fc889885111f10001c1ffffff",
  "131111fffffff1f911ffffff1f1119f1f311a98888ffffff0f4f10f11f91ff10f2g12/42f011ffffff1111",
  "1ff0010f5111110000c1ffffff131111ffffff0aff0f0e0f8f1f1f1ffeff4f2a0f0f0a9f0f0f4f0ffb1f9f",
  "ff0f4g13/4a0f1ffa1f0f0a0f1f4e4f5f7b3fffcecfffffffff1b1f1g13/9c88881ff119f0f201ffffff1f",
  "9f111f5f11f11191ff014g13/420f110f10f000001affffff5111111111f1ffffff131111ffffff22fb2f0",
  "400f03f333bf9fa88300008f89f880f4f01f11191ff0042g12/4f00f146544400001a400100d999990000f",
  "1ffffff131111ffffff80f9f0840080ff1119ffffffa00008809f00cf4f44f11191ff1153g18/821000800",
  "01fc4454fd111f1cf44c5ffffff931111ffffff8ff9880500801f1119f0f21020000f44dff49fcf88f555d",
  "5ff0042g13/2001f02100000001f6223225111110000c1ffffff9b9999ffffff88f9a80501a05f557df0ff",
  "20200128009f210f4f20f111b1ff0172g12/464575f2112000013fc889b851113f0001e1ffffff1311f1ff",
  "ffff08f9000c00801f1119faf222280008089f0fffffffff1191ff1153g18/2a32f2fa223a480100591111",
  "0800f1ffffff1b111ffffffff0f930f500b1ff1139f0f230f00038f09fffff4f30f111b1ff0072g19/2103",
  "0f0003af00130f11131f000f1fffffff3113fffffff00f9140410841f111df0f20430100c889f8c0fff04f",
  "333b7ff1047g12/6232378a988d00101e4f110451111f0010f5ffffff1311f5ffffff0ff9ff0f00851f111",
  "dfff2053f001d0f9f050f4f05ff1195ff0047g18/0f10050f001f4f01055f11f50f00c5ffffff1f1115fff",
  "fff40f9004ff080df9999f0f2f060000862bf22ff6f22ff1191ff0042g12/4200f15f555541001a4001005",
  "11113401ff1ffffffdb9999ffffff46fd44060080ff1119fff644f20f08029f000f4f0ffb9999ff0042g12",
  "/42001f02100002f11ff33333db999b1200c1ffffff131111g246/"]

/-- Packed bitset 2 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask2 : Nat := sunMask% [
  "g240/7ffbfffffffefffffffff7feffaffbefbffefffffeffb3f3g18/6ffff7g38/33f3g13/7f8baff9579",
  "fff33efffffe97fff69ffff3fff5fffffff6g12/d6fff7g19/7f7f7g13/7b73ffffffffefdeffffcdfff5d",
  "5fffffefffffeff7dfffff7feg26/6ff7g21/555g145/79ff6fffffefff3ffff9ff5f7f8fcdffffffff5fe",
  "5ff3997ffff6g13/6bff7g19/7f7df5g12/7f7f7g367/99ff8ffdffff9f5d9bffffffaf8fff91fff3fffff",
  "fff3f93ffffeg13/d3g42/7ff7fffffffeff6ffff0ff9ffdfbfffbeeafffc8a7fff2bffffffdf5dfffffee",
  "g36/57f55g16/37fffffff19ff5ffcf8fffff559ffffffbfffff99fff8fffffff9b3d9fffffeg12/5bg25/",
  "77g26/8f9fff4fff8fff5fdf9f3g19/2f9f3f1fffff6g13/2fff5g21/7f7g13/7g10/7cff4ffcff8abf3ff",
  "bfdffffff0fffeffff6ffdfeef9bfdfffffeeg38/5ff7g12/733ff3fffffffbfddfffffff9f9ff9f7f75fa",
  "fffe8ffffff3f5ff4ffbfd9fffff6g36/777777g13/bff73g18/9f5f1fffff4f2fff8f8f9fff9f5fffff3f",
  "bfffff6g13/4fff3g19/7g19/7f7g14/cff8efffd9bf5f32fffffffdfbffb7f7ff3f9f99fffff6g37/dfff",
  "57g12/777777ffffff3efb3ffcf8fbbfffbbg11/bfdfffa1ffffffff19bffff6g13/cffffbg18/dfffdg13",
  "/77fb3fffffffbbfffff5fffbfffffbffffffffbfffb7bffbfffffff9f1g44/d7d5g26/bfffcfffffdfff1",
  "fd9f1ffffaf8fdfe5dff5fffffffdffddfffff6g13/affdg19/77dff5g13/bfffbffffffdfffafffffa8g1",
  "0/2eef8ff8cfdff7dfdfecffbff9fffff6g12/dfff75g18/df5f7g15/7ff7ffffff7dfddffffdff9f1ffff",
  "fffff3fffdfddg14/dg61/7b3bg129/afb7ffef88ffffd9ffbfbaeffff8cfbfffcffffe4g10/6g14/bff37",
  "g21/77g14/bf3f7g606/"]

/-- Packed bitset 3 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask3 : Nat := sunMask% [
  "g375/dg14/9ffffeg17/eg12/dg294/9ffeg39/bfffffffeg14/bg412/99ffeg19/efefff99g12/bfbffff",
  "feg13/dbg53/effeffffefffffdffffffffefffefag59/dffdg26/99fffffefefffffdfdg12/99fffeg17/",
  "eg12/dbg53/8fdfffefffffffdg27/bg23/bg53/cfffffefffeg14/efffeffffeffffffffbg64/bbg10/bf",
  "dg20/efffecg23/eg78/dg11/efffff8fbg11/bg21/dg60/effaeg18/dfbg19/eg68/efffffefeg21/dg14",
  "/bfffffeg59/bfffffffbbg28/bfbg10/9g46/dffdg26/bg16/dffffffefefffeg22/eg41/dg35/eg14/ef",
  "fdg14/bffffffffeg17/dg49/dfdffffffff9g17/ddg77/bbg138/ebffffdg12/eg23/eg17/bg649/"]

/-- Packed bitset 4 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask4 : Nat := sunMask% [
  "g270/efbffeffffffffbff7g18/6ffff7g38/37f7g21/5fdg17/6g17/6g17/7g21/7f7g15/7fffffffffef",
  "deg10/d7g50/6ff7g21/757g149/6g39/3fbfffff6g17/7g21/7g17/7f7g379/9ffdbg27/3fbfffffeg13/",
  "dbg42/7g13/7fffffffdffdg14/a7fff6g17/eg36/dffdg17/37g22/5fdg25/9bffdfffffeg12/dbg25/7g",
  "27/8f9g11/7g31/7g19/2fff7g21/7g15/7g10/7cff6g30/7fffffffbbfffffffeg39/5ff7g13/bbg10/bf",
  "dg40/bffdg42/777777g40/7g13/8f9g11/7g21/4fff7g19/7g19/7g24/dbg13/dfbg75/777777ffffff3e",
  "fb3fffffffbg18/dg14/bfffff7g13/cg23/dg18/7fb3fffffffbbg28/b7bg10/bg47/7f7g26/bg16/dg12",
  "/e5dff5fffffffdfffffffff7g13/ag22/7fdff5g13/bg14/ag27/dff7ffffffffbffdfffff6g16/75g20/",
  "5f7g15/7ff7ffffff7dfdffffffffdg17/ddg76/7f7g132/b7g10/dbg18/cg16/6g17/37g21/77g16/3f7g",
  "606/"]

/-- Packed bitset 5 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask5 : Nat := sunMask% [
  "g263/effffffefbffeffffffffbg65/bg24/dfdffffbeffffffdffffeg17/eg13/eg44/bg248/9ffefffff",
  "ffffbfffffffdfff9fdg15/bfdfffffeg14/bg412/99ffafffffff9fdfbfffffffff9g17/bf9fffffeg13/",
  "dg54/eg10/dffdffffffffbfffffag12/dg46/dffdg26/99g13/dddffffffbg19/bfdffffffeg12/dbg53/",
  "8fdg11/dfffbg23/9g23/afffdg49/cg12/bffffdffffff9fffeffffefffffffdbffffffffeg38/dg17/bg",
  "10/bfdg18/dfbffffdg16/dffffffeg55/bg26/dfffffcfbfff9f8f9g13/bfffffeg13/cg68/dbffdffaff",
  "fffffdfbg10/9ff9g73/beffbfffffffbfffbg29/dg19/cg23/dfffdg17/bfffffffbbg24/bfffbfbg10/b",
  "g76/bg13/9fddffffffbf9fdfefdffdg10/dffffffeg16/dg21/dffdg28/bg17/beffdffdffdg11/bfffff",
  "fffeg17/dg20/dg28/dfdffffffff9f9fffffffffbfffffddg77/bbg130/ag13/d9ffbffaeffffbffbfffc",
  "g16/eg14/bffbg38/bg610/"]

/-- Packed bitset 6 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask6 : Nat := sunMask% [
  "g369/9fbfffdfbg12/9ffffefffffbfffdfffffffeg12/dg54/efdeg10/dg24/eg52/dg147/bffeg35/edf",
  "fbfbfffffeg13/eg28/dg391/dfffffffdfbg12/99g12/bfbbffffeg13/dbg53/effeffff9ffbffdg14/af",
  "ffffbffffffffdffffffeg40/dg17/bg17/9fffffdf9g12/99fffcfffffff9fbfdfffffeg13/bg53/8f9ff",
  "fdfff9fffffdg23/afffffbfffffeg13/ag53/cfffffdffffbg17/eg12/bbg64/bbg10/bfdffffffff9fff",
  "f9g18/bffffcffbffdg84/9g17/8fbfffdfffffffbg21/cfffbg56/dffbffffffbg12/dfbffffffffbg10/",
  "eg37/dg30/efbbffdf9fbfffffbg13/dg13/9bbffffeg18/bg39/bbfffffffbbfffffdg22/bfbg10/9f9g4",
  "4/dffdg43/bg12/edfffdfffffffdfffdg19/ag27/dg13/bfffbffffffdfffaffffffdg18/cfffffdfffec",
  "ffbff9fffffeg12/dffffdg18/dg30/dfdfffffdffdg17/ddg211/bfffffbbffffdg19/dffffedg10/eg17",
  "/bg40/bg608/"]

/-- Packed bitset 7 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask7 : Nat := sunMask% [
  "55fdffffffff7ff7g27/5fff5fffbg14/73f3f7fff7fff9f9ffdff1f555f5g15/bfbg20/3fff3g13/33bg1",
  "0/77fffffdg15/575f7ffb1f3fffffffff7fffdfdfff9f9fffffffff333g10/8fdeg25/efbffeg11/5ff3d",
  "77g12/6a17755f156fcafffe6ef7f6ddddffdf8g11/37f7g21/5fdg13/3fff6fffffff7fffffff1f6g13/2",
  "fff7affefffaf9fecaf5f4f7f7f7fbg10/b7f3fffffffffefdeg11/3g13/8fbffeg14/b577g12/c67137e6",
  "7f6ffbf8fff331f6ff757fcaffefffffffbbbbg128/5fff6fffffff7g31/3fbfff1f6g13/4fff7fca3f2fd",
  "ffffffcefff7d5fffcf9fefffffff7f7f7g379/dff57g13/d5g12/3fbfff997g19/9f153fbffbffff31fff",
  "777ffdddg11/7f7fffffff5dfd7fffffff1ffdfdg12/23fff6fffffff1fffffff9feg18/abffff8bf8fec9",
  "f9fcdffdffa9g10/3bf33fffffff3bg13/5fdg25/b3ff7ff99f7g20/15ffbbfbfff931f5fff7f7fddfffff",
  "ffff7f77fffffffff0g10/dff7fdg12/cdfff4g11/5fff3f6g12/d2f3f5e2f6ffeafaffeff3fcf7f7f7cag",
  "11/7f7ffffffff54ff6fffffff1g17/b3bff7fffffff1bfbfff9feg19/9a9faf9cffffdcffffd55ff5d88f",
  "effffffffbbg10/1fdbfffffff9ffdbdg26/bfbdg18/42f13fffffff99f9fff46fff755575889fefffffff",
  "b73337ffffffbaff2g11/3g13/0g12/b7fbfff5f6g13/4b5f3ffe5fafcaffff4e6fff7f7fffcecffffffff",
  "f7f7f7g22/dbdg12/1fbffdfffffff9bfbdg18/421ff52ff6ff88f9feffffff7d5575999fffffffff37333",
  "7ffffff36fb3fffffffbg18/d9ffefffffff57ff7ff1176g12/cf13f74654ffaffafe4431f6ddffffcc8g1",
  "0/7bb3fffffff90f9g26/819ffcfffffff1ffffff51f7g18/c614ff8afaffe667ffd5d5f5cfcg21/bff9ef",
  "ffffff3ff77g13/65dff5fffffffdffffff1167g13/a517f22156faaf8ff6223ff7fddf5fccfefffffffbb",
  "g10/9fffafffffffdfff7g13/899ff5fffffffbbfffff1f76g12/dedffdg12/d9bfffdf5f7ff88feffffff",
  "fbb7ff7ffffff18f9afffffff1g17/099g17/137g19/6e76fffafaff6a21ffffffffc8cfffffffff3b3b3f",
  "fffffff7ff7g10/5fdg13/39g10/3bfbdff5ff7g19/7173ffbfbfff77ff5fffffffbdg21/98f93fffffffd",
  "ffdg15/9fffcfffffffbfff7fff167g12/ebfbbf9bfdff8ff8feffffffddf77g14/bf3f7ffffff5ff9ffff",
  "ffff5ffdbdg12/7ffff7ffffffff3fbffff37g19/7ff73fdffbff7f71f5ffffffdfdg22/8g10/dffdfdg33",
  "/bg14/62f3f7dff7ffebfafed9f9fd55f5f7c8g52/8g12/bbfbfffdg15/465f7f9b9fbf8afffffb7ffffff",
  "fffdecfefffffff333f7g247/"]

/-- Packed bitset 8 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask8 : Nat := sunMask% [
  "g241/affeg25/efbffeg11/5ffff7g13/6eff757f3g35/37f7g21/5fdg17/6g17/6g17/7bg20/7f7g15/7f",
  "ffffffffefdeg11/3g13/cffffeg17/7g12/e6ff37g13/7f5ffff757g149/6g39/3fbfffff6g17/7g14/df",
  "fffff7g17/7f7g379/dffdg30/bg25/dg14/1g36/7fffffff1ffdg14/a7fff6fffffffdfffffffffeg18/b",
  "g12/df9ffdffdg17/37g24/dg25/bbg29/1g10/bg35/8g13/7fdg13/dg15/5fffff7g13/2fff7f3g13/3ff",
  "fff7g15/7g10/7cff6fffffffbg22/7fffffff1bfffffffeg19/bf9g10/dffffff5ff7g13/bbg10/9fdg40",
  "/bffdg37/7ffff777777g24/bg15/3g13/8g13/7fbfffff7g13/4fff7fff5fffffffff5fffff7g19/7g24/",
  "dbg13/9fbg39/7g35/777777ffffff7eff7fffffffbg18/dg34/cfffff57g10/55f1ffdg18/7fb3fffffff",
  "bbg28/b3bg10/1fffffffff7g20/9g16/7f7f7g24/bg29/e7fff7fffffffdg23/affff331fffffffff73ff",
  "ff7fdff5g13/bg10/dfffag25/eb9ff7fffffffbbffffffff6g12/defffdg12/dbffffdf5f7g14/b7ff7ff",
  "ffff5dfdffffffff1g17/ddg20/7g34/9g20/7f7f7g127/def97fffffffdffdg15/bfffcg16/6g13/ebffb",
  "fdbg16/dff77g14/bf3f7g127/9g13/dfdg49/2fff7g13/9f9fff7f5f7g54/9g13/bfbg19/4fff7f9f9g33",
  "/7f3f7g247/"]

/-- Packed bitset 9 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask9 : Nat := sunMask% [
  "fffdg39/7fffffffbg15/7g11/df9fffff9f7fdg40/7g19/bg17/dg15/7fffffff9f7g19/bf9fffffffffb",
  "g12/effeg27/bffeg11/5g20/9ffdff9f6ffefffefffffffddfffff8g11/bff7g21/dfdg17/6g15/dg15/e",
  "fffffffefffefdfefefdf4g18/bg14/deg11/3g13/effffeg33/9bg10/8fffff9f6fffd7fefffefffffffb",
  "ffbg132/6g39/bfbfffbg15/efffffefbf2fffffffffeffffdffffefbfeg394/dg30/bffff9g23/d3g10/b",
  "fffffffffdg14/7g11/7g10/dg19/7fffffff5g37/bfffdf9fdfffdfffdg13/bg25/dg26/bfffff9g23/df",
  "ffbfffffffbff5fffff7g25/eg15/dg12/edg15/5g19/6ffffe6g15/cfffff7g13/7g14/7fffffff3g22/7",
  "ffffffffbg27/bf9fbfbg13/dfffffdg11/bg53/bffdg18/eefdffffffffbdfffffeg10/aebfeg19/beg14",
  "/3g13/eg15/bg19/6fffffffffafffffff6effff7g21/7g22/dbg49/eebfffefffffecfdfeg12/bdg22/7f",
  "ff7fffffffbg19/9g18/bg14/ef9bff6ffcfffffaff6ff9ffffffffefcg11/bb7fffffffbef9g27/5dffcf",
  "ffffff5ffffffd9g21/69ffffefbfffefffffffff7ffdg24/9g27/7fff7fffffffdffffffdg16/ed9fff69",
  "ffffefafff6afffffddf7ffcg21/bfffag11/7g14/dfff7g31/eg17/dg11/cffefffffffbg11/3ffbaffff",
  "fff3g17/ed9g17/9bg20/effffffffbff6ff9ffffffffefdg13/7g24/dg14/bg10/7fffdffdg22/79f3fff",
  "fffff7fff5ffffffffdg21/bfff7g26/dfffcg11/7g18/efffffbfffffaffffefffffffdg31/dffffffff7",
  "fffbg29/bffffbg20/7fff3ffffbff7ff9f5g31/eg13/dfdg33/bg14/66fbffffffffeffafefdf9fd7dfdf",
  "7eg53/eg13/bfbfffdg15/66dfffbf9fbffeg17/ecfefffffffb7bf7g247/"]

/-- Packed bitset 10 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask10 : Nat := sunMask% [
  "fdfdg39/5fff7g21/bg17/bfffdg149/bffeg27/bffeg11/5g23/dffbg16/dffffff8g11/bff7g21/dfdg1",
  "3/bfff6g17/6g13/affffbg11/cafffffffff7fbg10/bg14/deg11/3g13/cffffeg17/7g15/bbfffff7g10",
  "/dfffffd7fcfffeg143/6g39/bfbfffdg22/bff3g14/ddfffff9feg391/dffd7g27/bfbg25/dfdd7g10/9f",
  "fffffffdddg13/7fffffff7fff7fffffff1ffdfdg12/e7fff6fffffff5g28/bg11/edfdffdffdffadg10/b",
  "ffb7fffffff3bg15/dg32/dg23/dg10/bfffffffff7fddg22/8g10/dffffdg12/cdg15/5g18/d2fbfdf3g1",
  "0/eg11/dbg11/7g14/7fffffff3g19/bff7ffffffffbfffffdg21/bf9fbg21/dg11/bg10/dfdbg39/bffdg",
  "37/eg10/88ffefffffffffbfbfffffffbbff3g11/7g13/cg15/bg29/bfffffff4effff7g21/7g23/bg26/b",
  "ffbg19/62ffff3g23/bbg11/7ff77ffffffbffbbfffffffbg34/7g18/cffbff5ffdffffffff4ff9ffdffff",
  "fcg14/b3fffffff98fdg26/e7fffefffffff1ffffffdff7g18/d79dg14/d5ddf5dfdg21/bfffeg25/e7fff",
  "7fffffffdffffffdff7g13/affff33dfffffffff62ffff7ffff7fccfeffffffffbg14/ag26/99ffdffffff",
  "fbbfffffdffeg13/efffdg13/9ffffffdffffb8feg19/1bg10/9g17/ddg18/dg33/7g11/d9dg13/7g127/d",
  "bf9ffffffffdffdg15/bfffcfffffffbfff7g18/effbffdbfdg33/bfbf7g127/8g13/dfdg49/2fbg15/9f9",
  "fff5fdf7f9g52/cg13/bfbfffdg15/4fffff9f9fbg19/decfefffffffb7bf7g247/"]

/-- Packed bitset 11 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask11 : Nat := sunMask% [
  "g132/3fff7g13/bfbg35/dfffffdg33/bg12/affeg27/bffeg11/5ffff7g15/dffdffbffffafffefffff7g",
  "20/bff7g21/dfdg17/6g15/bg29/9fedffff5g18/bffbg11/deg11/3g13/dffffeg34/bg10/8fffffdffff",
  "fd7g13/bg131/dfff6g39/bfbfffff6g13/cfffffcaffffdffffffdfffffdg20/7g397/d5g14/bffffbg20",
  "/dfffffbffbfffffbg24/7g10/d7g10/dg19/7fffffff5fffffffbg29/bfffdf9fdfffdg41/dfdg25/bbff",
  "7g26/9fffbbfbfffbbbf7fffff7g25/ag15/dg12/ddfff5g11/7g24/e2g15/dfffff7g13/7g10/7eff6fff",
  "ffff3g18/7fff7fffffff1bfbg25/bebfffbcfffffdfffffddff7g13/bbg21/dffffdg29/dg18/46g10/dd",
  "fffff5ffff7fff77g24/bag14/3g13/8g12/bffbg19/4bdfbffeffffdbffff5fffff7g44/dbg13/bfbffdg",
  "36/efffff88fffefffffffffdfdg24/7eff7fffffffbg18/dfffeg15/b7g13/cfffff46ffffaffafe55fbf",
  "fdg18/7ff7fffffffbbg28/d1g11/9fffffffbg21/7ffff9bfbg13/7g40/7g14/ddffdfffffffdg23/adff",
  "ff29ffffafffff3bfffffdff5g13/bg10/dfffafffffffdfff7g13/db9g10/bbg22/edg15/dbbfffdfdf7g",
  "25/7effefffffff1g17/89bg18/b7g26/bfbff7bb9g20/3bbb3g127/9ff9bfffffffdffdg19/cg15/beg13",
  "/efffbf9fffffdff8feg27/bg129/ag13/dfdg33/bg15/2g10/ebfafef9f9fd7dfdf7g54/8g13/bfbg19/4",
  "fdfff9f9fff9g29/3fbf7g247/"]

/-- Packed bitset 12 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask12 : Nat := sunMask% [
  "fdfdfcg13/1fffeg19/dfffdg21/2f7g15/3g21/3f3f7g126/eafbaeg13/2fffeffffffdf9ffcfffffff1b",
  "fb5ff5g15/42f3b5g18/dffdffdf1ff7ffffffff37f7g21/57dffff3cfffffff3fff6g16/76g13/6f6f7g1",
  "2/e2f73ff7f777fbf7f7ffffffb7f73ffffffffefdefffffff9f153ff2ff2fffffffcfdffeg14/cg15/e6f",
  "237g15/defff557fdb99g20/dffff7ffffff5fdffdfffffdg20/7fffff5ff7g12/5g23/5ffff5ff5ff7fff",
  "fff7g15/6fffffffff3fffffff3g21/3fbfff4f6g14/bff7g14/dff6fff7fffff3g11/7f7g367/89ffafff",
  "ffff9f553g26/93fbfffcfeg31/eff13fffffffd5dg11/7fffffffffafff66ffffff5ffdg14/a7g11/dfff",
  "fffffeeg30/edf9ef57f57fb5f1f7ffffff3ff37fffffff19ffecg11/dg26/bfffffcffeg12/dg17/7afff",
  "fff7ffffd5g22/8f9f5fffffffff5fff0fffdg19/9fff5g19/2f0f5g15/5fffff7fffbf9fffffffff7g11/",
  "cffefffffffff9ffffcfffdffffffefbffefffffffdbfffffcfeeg15/eg15/cfbeffffffffd9bg10/bg10/",
  "bfdbdg13/7ff3dg19/3bffdg37/6f32f777777d3f1fffffffff37f37ffffffbfff3fffffffff5f7fffff6f",
  "ffffff8f9g11/7fbfff4f6g13/4fff3g13/4fff7f7f7fffdfdfffffffff7f7f7g22/dbff4ff2fffffffdf9",
  "g10/13fb7ff5f7g13/53fff7g24/d1f5f7ffffff777777ffffff2efb3fffffffbff73g26/5fff5g18/cff2",
  "f5g12/40f17fdfffffd5fff7fffffff3fb3fffffffbbfff7ffffffffbg15/b3bg10/37g46/7f7f7ff7ff7f",
  "ffffff7f7ffffffffafffeeffffffff1ffff0fffeffffffe5dff7fffffffdffffffcfe6g13/ag16/62ffef",
  "77fff7b19ff7ffffffbbg14/acg10/7fffff2cffffffff9ff5ffffffffbffdff4ff6g16/75g16/bfff5f7f",
  "ff1ff7ffffffff7ff7ffffff19f9bfffffff1f1fbfffff3fffffffddg12/bfffffdf7g31/5ff97fffffffd",
  "d5dffffffff3b3b3g127/4af974ffffff5f1d3ffaffaefffffffbdffcffffffff3ff7ff5f6g13/6af237g1",
  "8/7f77fffbdbffffffff7bbbf7g127/cfffcfffffffffdfdfffffcg29/eg13/6f4fdg13/dfdfff7f5fff5g",
  "22/6eg12/173fffff6fffffff9fbg10/bbfbfffdg15/4ff67g14/3f73fffffffd757ffffffff373f7g247/"]

/-- Packed bitset 13 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask13 : Nat := sunMask% [
  "g263/eg11/eg11/7ff5g15/7ffff5g38/77f7g22/7dffff7eg11/eg31/6g23/7g17/7ff7ffffffffeg12/5",
  "f7ff7ff7g27/dg16/6fe7g21/57g150/6fffffffff7fffffff7g21/7fffff4f6g17/7g21/7g387/dfffeff",
  "fffffdf5g29/7fffffcfeg57/7g21/5g17/e7g11/dg46/57f7g17/7ffffffff5dg15/dg32/dffeg12/dg54",
  "/cg13/7g27/dfff7g19/6feg23/7g15/7g11/cg17/dg10/effffefffffffdffffffcffeg85/7ff7g67/777",
  "777g16/77g20/7f7fffff6fffffffcfdg11/7fffffdf6g37/7g19/7f7g26/5ff6fffffffdg12/dffffffff",
  "7g55/77fff7g49/dfff7g18/cffeg20/dg18/7ff7g131/efffffffff5g15/efdff7g14/cff6g36/7ffff7g",
  "47/effffffffdff7g14/4ff6g16/75g20/5f7g15/7ff7ffffff7dg10/dfdg15/ddg20/7g55/7f7g129/5eg",
  "12/dffffffffeg11/cg14/5g15/6ffef7g18/7f77g14/7ffff7g127/dg21/eg43/6feg21/7f7g386/"]

/-- Packed bitset 14 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask14 : Nat := sunMask% [
  "fdg17/7g49/7f7g15/7g156/eg25/dfdffcg11/7ff7g15/7ff7f5g24/dfdg11/77f7g22/7ffffffdg11/6g",
  "17/7g13/efff7g13/effffffff77g16/7g11/efffffffff77g14/cffffeg30/effe77g21/77fdg147/6fff",
  "ffffff7g29/7fffff4g19/7g21/7g399/df577g27/7fffffcg33/eff7ffffffffdfdg11/7fffffffffeg11",
  "/5g17/e7g52/edffffdffffffdg10/7ff7ffffffff5dg48/dg15/dg17/7g12/ddg22/cg13/7g31/7g19/6f",
  "6f5g15/7fffff7g15/7g215/eg38/7fffffffff5f7g13/cg13/7fffffdg33/4fffff7f7fffffdfffffffff",
  "7f7f7g26/7g23/77ff7g18/77g40/777777ffffffeg14/77g26/7fff7g18/cff6f7g12/45f7ffdfffffddg",
  "11/7ff7g127/efffefffffffffdffffdg10/e7fff7g14/cff6g30/67ffff7ffff7fddg53/dffdg14/cffeg",
  "17/dg20/dfffffdg21/5g11/dfdg15/ddg18/dg33/5g11/dddfffffffff7fff7g127/ceg10/dg22/cg11/7",
  "g18/eff6f7g21/7g19/7g127/cg65/6f6g15/dfffff7f7fffdg36/d77g13/dg19/dg15/4ff67g16/7g272/"]

/-- Packed bitset 15 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask15 : Nat := sunMask% [
  "fdfffcg63/ef7g15/7g157/eg29/eg11/7ff7g15/7ffff7g26/7ff7ffffffff77f7g22/7ffffffdg11/eg1",
  "6/7g14/eg17/eff7fffff7g17/7g19/df57ffffff7fffffffdg19/dg19/77g20/dfffdfdg21/dg11/7g37/",
  "dg15/5g23/dffff5g12/7g15/6fffffffff7fffffff7g21/7fffff4f6g17/7g17/6fff7g387/dg11/df577",
  "g27/7fffffdg36/77fffffffd7dg11/7fffffffffeg11/5g17/e7g52/efffff57fffff5g10/7ff7fffffff",
  "f5dfffdg44/dg15/dg17/7fffffff7ffffd5g22/cfff5fffffffff7g31/7g19/6feg17/7g21/7g215/effe",
  "g45/5f7fffff7fffffffcfdg11/7fffffdf6g31/4fff7f7fffffffdg11/7f7g26/7ff7g44/7g29/7f7f7ff",
  "ffff7777f7g53/7g18/dffffdg18/dfffffd5fff7fffffff7ff7g127/efffeeffffffffdg15/effff7g14/",
  "cfe6g34/ef7ffff7ffdff7g138/7dg10/dfdfffffff7fffffffddg18/df7g31/5fff7fffffffdd5fffffff",
  "ff7g131/4efff4ffffff5g22/cg11/7g18/6ffef7g18/7g17/7ffff7g606/"]

/-- Packed bitset 16 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask16 : Nat := sunMask% [
  "g272/bffeg11/5g18/6ffff5g38/37f7g21/5fdg13/7fff6g17/6g13/6fff7g19/7f7f7g13/7f7ffffffff",
  "fefdefffffff9f3d3g13/cffffeg30/e6fb37g20/757g149/6fffffffff3g29/3fbfffff6g17/7g21/7g39",
  "9/9f5dbg27/3fbfffffeg57/7g13/7fffffff5ffdg14/a7g11/dfffffffffeg36/dffdg17/37fffffff19g",
  "15/dg48/dg54/8f9g11/5g31/5g19/2f9f5g21/7g15/7g11/cffefffffffff9g28/dbfffffffeg57/bg10/",
  "bfdg40/bffdg42/777777g16/77g20/5f7g13/8fbg11/7fbfffff6g13/4fff7g19/7g19/7f7g22/dbg13/d",
  "fbg10/9ffbg61/777777ffffff3efb3fffffffbg34/7g18/cffbg20/dg18/7fb3fffffffbbg28/b3bg10/b",
  "g47/7f7g26/bfffefffffffff1g15/e5dff7fffffffdfffffffff6g13/ag22/7ffff7g13/bg14/ag27/9ff",
  "7ffffffffbffffffff6g16/75g20/5f7g15/7ff7ffffff19f9bfffffff1f1g15/ddg20/7g55/7g131/daf9",
  "7fffffffdffdg15/bfffcg16/6g13/ebfb37g21/7g15/bfbf7g127/dg13/dfdg49/6g23/7f5g386/"]

/-- Packed bitset 17 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask17 : Nat := sunMask% [
  "g132/bfffbg13/bfbfaf1fffeg27/4f7fff5g15/5f5f7g26/afbeg25/efbffe4ffff4f931f5fffag14/6e4",
  "f75ffbffedb99g28/33f7g21/5fdg17/6fffff5fff5fffff2f6g12/dffff7bffff6fff5g11/7f7g15/7fff",
  "ffffffbf9afffffff1ffd3dg12/cedfec4fffeg10/3g14/425f3dfffffffbf17fffffffff757g14/bbg129",
  "/5fff6g35/a5ff3fb7ffff67g12/6f6f7f4e7ff5df7f7fffffff7d7ff5g12/7f7f77g141/7g15/bff7ffff",
  "fbff3fbbffff37g14/3g13/37ffffffff7g17/3ff3g142/dg14/91ffaeg10/bffffaeg14/bffffc7ffffbf",
  "f3g29/7fffffffffefdefffffffbffdg14/affffeafffbffff9fffffaeeg14/efffafdffebfd9g11/dg38/",
  "9ff5fdg12/98fffcfffffff933f5fffafeg19/e1ff53bfbg11/7g27/8f9g11/7fdg13/dfff5fffff6fff3f",
  "7fff2f6g13/2fff5f2fff7fbfbfffffffff7f7f7g13/7f7ffffffff7cg10/bg18/cff66fffffff3bffffff",
  "feeg18/be9ffe3d1f7ffffffff55ff7g12/733ff7fffffffbf9ffffffff1ff57dg18/2ffff4ffbffdfff3f",
  "7g12/53ff7fffffff1b3f7fffffff777777g36/9fff3g13/8f9f3f0fffbfff3g21/4f0f3fff3fffdf9ffff",
  "fffff7g19/7g21/5ffdbg13/dfbfbd7fffb5g30/6f5ff45b1fffffffff5ff775g12/777777ffffff3efb7f",
  "ffffffbg18/cffee0fffeffff1fffffa6eg12/cfffff46fffe1df97fffffffddg16/77ff7fffffffbbg13/",
  "dg14/919ffdfffff5f1f1fdfffbf7g19/39ff7bbb3ffffffffd5d5f5g36/3fff3g13/e4dff5fffffffd7ff",
  "5g19/a4f3f021ff73bff7fffffff5fdff5g13/bg10/dffbag10/57g13/c29f27cfffecf3b1f5fff3f6g12/",
  "c64f75ffffffdfdbffffffffd7dd7g14/777ffffffff5dfdffffffff5ff7g14/ddff7g10/dg35/77ffffff",
  "f7f7g15/7f7f7g130/93g10/dbg17/acffffa4fffff7fff26g17/37fffffdfff17g10/77g16/3f7g127/9f",
  "dffffffffdffdfdg12/e6fffffffff6ff71f5fffbg15/26ff75f7ff57b73ffffffff75f5f7g54/afffafff",
  "ffafffbfbfffffeg13/6f2fbfbfbfff3g29/7f3g249/"]

/-- Packed bitset 18 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask18 : Nat := sunMask% [
  "g270/efffff7ffff7fff3f7fffbg14/6feff7g38/73g23/7g19/6fffff7fff7fffff2f6g17/7g39/7g12/e",
  "g11/7g23/eg10/3g15/7ff3g21/777g149/eg35/e7ffffb7g18/6g23/7ffff7g12/7g401/b3g14/bffffbe",
  "g14/bg53/effefffffffbg17/afffffbg14/aeg82/7g15/bfffefffffffbf3fffffafeg39/7g27/afbg11/",
  "7g25/6fff7f7fffbf6g39/7f7g13/7g10/7eg10/bg30/3g48/7g15/737g10/bg10/bg23/3ffff6g11/7g36",
  "/77ff7g37/bfff7g13/ag13/7g21/6feg21/7g19/7g45/7ffff7g52/77g12/777777fffffffefb7g30/eff",
  "fffffff3fffffa6g56/7ff7fffffffbbg28/b7g11/bfbfffffff7g37/7f7g38/bfff7g50/aeg21/7ffff7g",
  "13/bg14/ag25/e3ffffffffeffffbfffff3g15/6ef7g20/7ff7g14/777g251/b7g35/eg10/26g17/37g21/",
  "77g16/3f7g276/bfffffffffeg25/6feg39/7f7g249/"]

/-- Packed bitset 19 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask19 : Nat := sunMask% [
  "g150/bfffff7g31/7f7fff7g46/affeg30/effffffff77g21/eef77fffffffbg30/7ff7g21/7g19/6fffff",
  "ffff7fffff2g19/7g39/7fffffffffbfbag11/7g18/eg15/7g15/77f3ffffffffbfbg10/777g149/6g35/b",
  "ffffff7ffff7g13/efff7feg22/7g16/77g396/b3g19/bg15/bfffff7ffffbffbg173/7g27/b73f7fffag2",
  "1/e7ffffbfbg11/7g27/ag13/7g19/7fffffffff3f7fffbg21/2fffffffbfffffffff7f7f7g13/7f7fffff",
  "fff7eg29/eg11/3g28/beffffbg12/77g16/bg22/7ff77g19/7g29/77g22/777777g40/7g13/ag13/7g21/",
  "6f6f3fff7g15/7g19/7g81/eg47/7eff7g26/efffebffffffffbfffffa6g19/76ffffbffbg27/7ff7fffff",
  "ffbbg29/3g11/bfbfffffbg21/3ffffbbfbfffffffff7fff7g36/7fff7g14/eg12/7ff7g19/a6f7f327fff",
  "bbg10/7ffff7g13/bg14/ag11/7g13/eag11/bg23/e6f7g23/7g15/7g252/bbg46/aeg17/bg10/bg29/bg1",
  "29/bg42/7bf7fffbg15/26ff7ff7g75/ag35/6f6fffbfffffbg29/7f7g249/"]

/-- Packed bitset 20 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask20 : Nat := sunMask% [
  "g241/affeg25/efbffefffffff9b5f5g18/6edf75g38/37f7g21/5fdg17/6fffffffff5fffffff6g17/7g3",
  "9/7g11/deg11/3g50/6ff3g21/757g145/7fff6g39/3fbfffff6g13/6fff7g19/7f7g15/7f7f7g397/91g1",
  "4/bg20/bg64/bffdg14/affffefffffffff9fffffffeg39/dg41/5fdg25/9b3fdfffffeg39/7g27/8fdg11",
  "/7fdg27/3f7fffff6g13/2fff7g21/7f7g13/7g10/7cg10/bg22/7fffffff3bfffffffeg39/5ff7g13/bbg",
  "10/bfdffffffff9ffffdg26/bffdg42/777777g40/3g13/8f9g11/3g21/4f9f3g19/7g19/7g24/dbg13/df",
  "bg61/77g12/777777ffffff3efb7fffffffbg18/dfffefffffffff1ffffff6g13/cg23/dg18/7ff7ffffff",
  "fbbg28/919ffdfffffff1f1fffffff7g37/7g44/7g13/e5dff5fffffffdg23/adg21/7fdff5g13/bg10/df",
  "ffag25/cb9ff7fffffffbbffffffff6g12/dedf75g18/dfdf7g15/7fffffffff5dfdffffffffdg17/ddg76",
  "/7f7g132/97g10/dg19/cg16/6g17/37g21/77g16/3f7g276/bg13/bfbg19/6g41/7f3g249/"]

/-- Packed bitset 21 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask21 : Nat := sunMask% [
  "g150/bfffag33/ef7fff7g46/bg39/7fb73fffffbg18/77fffffffbfbg29/bg23/7g19/6fffff7fff7ffff",
  "f2f6g17/7fffff6g33/7g12/eg11/7g17/eg16/7g15/7ff7g10/77fffffffff777g149/eg35/bffffff7ff",
  "fff7g12/efffffeffff7g17/7g17/7g157/bg11/7fffffffbg15/3g23/7g17/bff3g157/b3ffbg16/bg15/",
  "bfffff7ffffbff3g29/7g143/7g15/bg11/b73f7fffbg22/7ff77bfbg11/7g27/afbg11/7g25/7fff3f7ff",
  "fbf6g19/2fff7fffbg11/7f7g13/7g10/7eg29/eg11/3g29/effff3g12/77g15/73g46/7ffff7g24/7g11/",
  "7f7f7fffffff77777g41/7g13/afff3fffffffff7g21/6fefffff7g15/7g101/effffeg43/eff7g26/effe",
  "efffffffffbfffffa6eg23/efffb7g26/7ff7fffffffbbg28/b7fffffffff7fbfbfffffbf7g19/3fff7bbf",
  "3fffffffff7g44/7g50/bffbfffffff3bff7fffffff7ffff7g13/bg14/ag11/7g13/e2ff2ffffffff3g23/",
  "6ef7g20/7ff7g14/7g970/"]

/-- Packed bitset 22 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask22 : Nat := sunMask% [
  "ff9c43ffd913ffc88afffffffff913ff9932ffffffff8a0afff8caff8a12ffa903ffff8effffffff888aff",
  "88f2ff9977ff8806ffffffff9937fff89aff9945ff9f51ffc8c0ffffffff9b51ffa952ffffffff8ac8ff8f",
  "caff9c50ffc841ffffe8ff884fff8860ffffffff9975ff88c8ff8fc9ff9977ffffffffbfa3ffafa3ffcf80",
  "ffffffff8f81ff8f98g14/efa2ffcf90ff8f81fffff8ff8fcfffafa2ffcff0ff9fd1ff8f88ff8f88ff9f93",
  "ffffffff9ef9ffa8f8ffc8g10/88f8ff89f8ffffffff8af8ffffffffcefcffaafbfffff8ffffffff88fcff",
  "bafaff99ffff9dfbfff8fcff99ffff9af8fff889fff818g15/c5cfffd5cfffffffffa08fffe4cfff818fff",
  "a09ffff8ffffa0ffff888fff8fafff959fffc4cfffffffff91bfff888g122/988fff888fffc88fffffffff",
  "8c8fffe99fffffffff8ag10/ccdfffeaafffff8fffcdcfffb9dfffffffff99ffff88afffc98fff99ffff8f",
  "afff9801ff8828ffc808ffffffff8804g20/aa00ff8f10ff8c11ffffceff880fff8888ffc8f0ff9df1ff88",
  "00ff8888ff999bff8888g128/8820g14/8884ff8910ffffffff8a80ffcc00ffa811fff801ffffeaff8a0ff",
  "f8800ff88f0ff99d9ff8888ff8888ffb91fff8888ff9801ff88f8ffc8f2ffffffff8800ff8918ffffffff8",
  "a88ffff00ff8814ff8809ffffa8ffce4fffcff4ff8af0ff9973ff9800ffffffff9913ff9999ff9d91ff9f3",
  "1ffdb11g14/9911ffffffff9bdfffd911ff9f11ff99f1ffffffff9f1fff9911ff9df9ff99d1ff9911ffbbb",
  "bff999fffddddff9881ff8800ffc888ffffffff888fff8910ffffffff8a4fffff00ff8890ff8821ffff8cf",
  "fc80fff8900ffeaf2ff9951fffa2fff9999ff9957ffffffffdf89ffdf44ffff85ffffffff9f00ffffd4g14",
  "/9ff2ff9f10ff9f09ffffccffbf2fff9f00ff9ff0ff9f55ffdf44ff9f88ff9f1fff9f88ff9911ffffffffd",
  "9fbfffffffff915ffb919ffffffffdb11ff9b11ff991ffff911ffffffffb99fff9911fff9f1ff99f9ff991",
  "1ffbbbbff991bffddddffffffffdcccffeeaafffffffffc88ff8d98ffffffff8e88ff8f88ff8c9cff8e89f",
  "fff88ff8f8fff8cafff8dg10/8c98ffffffff9d9bffccccffff2bfff900g15/b22fffb98g10/38fff94fff",
  "f990fff901ffffaafff90ffffb22fffdf4fff9f1fff900fff988fff933fff988ffb889ffaf88ffe888ffff",
  "ffffabaag14/eeccfff888ffe898ffa8a9ffff88ffb8ffffa889fff8f8ffb9d9ffa8fcffaaaag14/bf2fff",
  "880fffcf0fffffffff880fff99g10/8affff880fffc81fff99ffffffcfff880fffaa2fff88ffff995fff88",
  "0fff888fff99ffff889ffffd1bff9df1ffdd11ffffffffbf33ffdd55ffffffff9f51ff9d11ff9d11ff9d13",
  "ffff99ff9f1fffbd11ffddf1ff9dd9fffd31ff9d99ffffffff9d99ff99ffff88f0ffc8g10/88f0fffdf4ff",
  "fffffffaf0ff88f0ff99ffff8af1fffffaff88ffff88f0ff88f0ff99ffffccf4ff88f9ff99f3ff88f8fff8",
  "83fff80ffff953fffffffffa02fffd12fffffffffa4afffc43fff953fff803ffff8afff80ffffc46fff8f2",
  "fff953fff913fff88afff913fff88effbb33fffd55fff913ffffffffb91fffbfd1ffffffffbb11ffb911ff",
  "b951ffb911ffff99ffbb1fffbf15fff9f1ffffffffbd11ffb999ffb99bffb999ffbca9ffcc65g14/cc7cff",
  "89b0ffffffffcee4ff9820ff8830g10/baff883fff8820ffa8f0ffffffffca30g14/88a8ffbf41ffcf40ff",
  "cfc2ffffffff8ff0ff8f58ffffffff9f53ffaf52ff8f50ff9f53ffffc8ff8f4fff9f51ff8ff0ff9f51ffaf",
  "62ff8fe8ff9f53ff8fc8ff980dffaaa7ffea2effffffffaa36ffad9cg14/8904ffffffff8805ffffcdff8c",
  "0fffca05ff88f5ffffffff8804ff888cg14/9f01ffffffffcf80ffffffff8f00g14/cff0ffaf36ffaf32ff",
  "cf01fffff8ffdf1fff8f10ffaff4ff9fd1ff8f00ffffffff9f13ff8f89fffffffff800fffa0g16/910ffff",
  "fffffa08fffc65fffa10fffc45ffff8ffffc2ffff800fffbf1fff951fff801fff898fff91bg14/8f08ffcf",
  "f8ffffffff8f8aff8f1fffffffffcf4cffcf68ffaf98ffaf2bffffccffaf2fff8f08ff9ff9ff9f59ffff0a",
  "ffcf98ff9f3bff8f88fff8f1fff8c8fffaa2fffffffff880g15/a8ffffa86fffcd4fffc89ffffaafff99ff",
  "fffc0fffcf4fff9d5fff880fff888fff993fffa89"]

/-- Packed bitset 23 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask23 : Nat := sunMask% [
  "ff9803ff9913ffc88afffffffff913ff9932ffffffff8a02fff88aff8a12ff8903ffff8affffffff888aff",
  "88f2ff9973ff8802ffffffff9933fff89aff9941ff9f51ffc840ffffffff9b51ff8952ffffffff8ac8ff8f",
  "caff9850ff8841ffffe8ff884fff8860ffffffff9971ff88c8ff8fc9ff9973ffffffffbfa3ffafa3ffcf80",
  "ffffffff8f81ff8f98g14/afa2ff8f90ff8f81fffff8ff8f8fffafa2ff8ff0ff9fd1ff8f80ff8f88ff9f93",
  "ffffffff9af9ff88f8ffc8g10/88f8ff89f8ffffffff8af8ffffffffcefcffaafbfffff8ffffffff88f8ff",
  "bafaff99ffff99fbfff8f8ff99fbff9af8fff889fff818g15/c5cfffd5cfffffffffa08fffe4cfff818fff",
  "a09ffff8ffffa0ffff808fff8fafff959fffc4cfffffffff91bfff888g122/988fff888fffc88fffffffff",
  "888fff899fffffffff8ag10/ccdfffaaafffff8fffcdcfff999fffffffff99ffff88afff898fff99ffff8f",
  "afff9801ff8820ffc800ffffffff8800g20/8a00ff8f10ff8811ffffceff880fff8888ff88f0ff99f1ff88",
  "00ff8888ff999bff8888g128/8820g14/8800ff8910ffffffff8a00ff8800ff8811fff801ffffaaff8a0ff",
  "f8800ff88f0ff99d9ff8888ff8888ffb91fff8888ff9801ff88f8ffc8f2ffffffff8800ff8910ffffffff8",
  "a00ffff00ff8810ff8801ffffa8ffce4fffcff4ff8af0ff9973ff9800ffffffff9913ff9999ff9911ff9f3",
  "1ffdb11g14/9911ffffffff9b9fff9911ff9f11ff99f1ffffffff9f1fff9911ff99f9ff9951ff9911ffbbb",
  "bff999fffddddff9801ff8800ffc800ffffffff888fff8910ffffffff8a0fffff00ff8810ff8821ffff88f",
  "f880fff8900ffaaf2ff9951fffa2fff9999ff9913ffffffff9f89ffdf44ffff01ffffffff9f00ffff54g14",
  "/9ff2ff9f10ff9f01ffffccffbf2fff9f00ff9ff0ff9f51ffdf44ff9f88ff9f1fff9f88ff9911ffffffffd",
  "9fbfffffffff911ff9911ffffffff9b11ff9b11ff991ffff911ffffffff999fff9911fff9f1ff99f9ff991",
  "1ffbbbbff9913ffddddffffffffdcccffeeaafffffffffc88ff8d98ffffffff8e88ff8f88ff8c98ff8e89f",
  "fff88ff8f8fff8cafff8dg10/8c98ffffffff9d9bffccccffff23fff900g15/b22fffb98g10/30fff90fff",
  "f910fff901ffffaafff90ffffb22fffdf4fff9f1fff900fff988fff933fff988ffb889ffaf88ffe888ffff",
  "ffffabaag14/eeccfff888ffa898ffa8a9ffff88ffb8ffffa889fff8f8ffb9d9ffa8f8ffaaaag14/bf2fff",
  "880fffcf0fffffffff880fff99g10/8affff880fff881fff99ffffff8fff880fffaa2fff88ffff995fff88",
  "0fff888fff99ffff889ffffd13ff9df1ffdd11ffffffffbf33ffdd55ffffffff9f11ff9d11ff9d11ff9d13",
  "ffff99ff9f1fff9d11ff9df1ff9dd9fffd31ff9d99ffffffff9d99ff99ffff88f0ffc8g10/88f0fffdf4ff",
  "fffffffaf0ff88f0ff99ffff8af1fffffaff88ffff88f0ff88f0ff99ffffccf4ff88f9ff99f3ff88f8fff8",
  "03fff80ffff913fffffffffa02fff912fffffffffa02fff803fff913fff803ffff8afff80ffffc46fff8f2",
  "fff953fff913fff88afff913fff88affbb33fffd55fff913ffffffffb91fffbf11ffffffffbb11ffb911ff",
  "b911ffb911ffff99ffbb1fffbf11fff9f1ffffffffb911ffb999ffb99bffb999ff98a9ffcc65g14/cc74ff",
  "8930ffffffffce64ff9820ff8830g10/baff883fff8820ff88f0ffffffff8a30g14/88a8ff9f41ff8f40ff",
  "cf42ffffffff8ff0ff8f50ffffffff9f53ff8f52ff8f50ff9f53ffffc8ff8f4fff9f51ff8ff0ff9f51ffaf",
  "62ff8fe8ff9f53ff8fc8ff9805ffaa27ffea26ffffffffaa36ff899cg14/8904ffffffff8805ffff8dff88",
  "0fff8a05ff88f5ffffffff8804ff888cg14/9f01ffffffffcf00ffffffff8f00g14/8ff0ffaf32ffaf32ff",
  "8f01fffff8ff9f1fff8f10ff8ff0ff9f51ff8f00ffffffff9f13ff8f89fffffffff800fffa0g16/910ffff",
  "fffffa00fffc65fffa10fffc45ffff8ffff82ffff800fffbf1fff951fff801fff898fff913g14/8f08ffcf",
  "f8ffffffff8f8aff8f1fffffffffcf4cff8f28ff8f18ffaf2bffffccffaf2fff8f08ff9ff9ff9f59ffff0a",
  "ff8f98ff9f3bff8f88fff8f1fff888fffaa2fffffffff880g15/a8ffffa82fffcd4fff881ffffaafff99ff",
  "fff80fffcf4fff9d1fff880fff888fff993fffa89"]

/-- Packed bitset 24 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask24 : Nat := sunMask% [
  "g242/bfafffbff7ffffbg15/8ffcg14/eg20/cff8feg12/4ff9ff5ffffffffafacffbfb7g14/bffdg20/df",
  "fcg11/dg38/bffeg17/cff9fffff9ffcfff8ag22/d7ffffdfcg11/dfffeg18/afffff2g10/8fefffd7dg15",
  "/93ffffcacg123/bag11/bg10/dbg46/deg16/9g11/9ag11/ag363/993fff99g16/99ffff99g12/bg27/df",
  "7fffffffffbbffff997g15/993fff99bfffddffffdff7ffff77g14/bbf7g14/d9g22/9f3fffffffffbdfdf",
  "f99g11/bffff99ffffddfdff99ffff99fffffffdffffffff99ffff99f5g38/ddg11/bf7ff99f5ffffffff9",
  "9fdff99f7ffffffffdfffffdff5fffff5g17/4g14/bg20/cffbg11/bff4ff9ff5ffffffffbffeff9fffff9",
  "ffdffdd7g22/b7fffbbg12/77ff9bg22/bdbg10/9f5ff99g10/bbbfff99ffffdg11/ddfdffffbeg28/bdg2",
  "2/bcffafbfffffffffbg23/9dbg11/2g22/b3ffffbg12/3ffffdg18/affffd2g10/dfffff9g11/9bffff93",
  "ffffdeg17/bdffffffffbbbg17/edg22/adfffdg11/cfdffb9fdg28/7fffd9g16/993fff99g16/aag22/cc",
  "7fffffffffb8ffff997fffffffffbabfff99ffff88bffffdffffdff7g20/dff5g11/7ff9dg22/9g14/7ffb",
  "g11/ddfdffffffffbfffff99ffff99f5g14/9bfffffff7g14/ccg22/8dg10/aaf7ff99g10/88fdff99f7ff",
  "cdfdffffag11/77g10/bffffff6g10/6g23/aeffff6g12/7g17/eg10/eefffb3g11/7g10/b7fffbg17/b9g",
  "24/7g10/9g17/dfffffdffffbbbffffcfffffdf5g15/d7fffa9fdg10/edffbg20/effae3fffffffffaaf4g",
  "26/a8adffff6ffffffdfffff6g17/cg10/77g22/ecffff7g12/6g16/eeg10/efff9cbfffbff7ffffbeffff",
  "ffffbf3fffag18/dg18/efffcc2fffffffffecf5g14/8cbcg16/2g11/bcg10/3g42/cffff3g12/dfffff5g",
  "16/77ffffadg11/5g23/4g10/adg22/afffffbg12/5ffff77g10/bcffff3g15/9g17/9fbfff8g17/cg23/a",
  "fafffffffffbfffff9g11/cfbfff9fbfff8faffff8fffff9fdg15/9g23/ag23/dg11/cfcfff9fdffffffff",
  "f8fcfff9fffffafd"]

/-- Packed bitset 25 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask25 : Nat := sunMask% [
  "g244/eg27/bffeg14/eg20/dff8feg15/dg13/eeffbff7g41/cg11/dg41/eg29/efffdeg30/eg15/eg18/b",
  "g16/8fefffd7g16/bffffffeeg124/ag11/bg59/eg29/eg419/bg47/7g16/b3ffffbbffffdg13/7g17/7g4",
  "0/bg10/dfdfffdg17/bg25/dg74/dff5ffffffffdffdfffff7g23/5g17/4g14/bg23/bg11/bffcfffff7g1",
  "4/bfffffbfffffff7g27/bg13/7g27/bfbg12/dffdg17/bg56/dg23/dg52/2g41/3ffffdg23/dag10/dfff",
  "ffdg11/dffffff7g23/bg53/bg53/7g27/9g18/ag22/ecg11/8g17/effffbbffffaafffffdg28/dg17/9dg",
  "64/bffffff9g31/7g14/cg23/8g11/aeffffddg10/ccg10/efffffffag11/77g17/7g10/6g29/eg41/efff",
  "fbg28/bg17/b9g53/dg17/dg28/bg14/dg26/bfbfffffffffbffdg26/bbbfffff7g12/6g17/cg10/77g41/",
  "eg17/eg15/dg12/bg15/bg42/dbg10/dfdg14/ddfdg16/ag11/bcg58/bg12/dfffff7g22/bg36/cg10/adg",
  "28/bg12/dg17/dffff7g247/"]

/-- Packed bitset 26 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask26 : Nat := sunMask% [
  "g251/7ffffbg15/9ffdg70/bdg47/dg11/dg71/dfff9bg23/7g18/dg70/bdg124/bg11/bg89/bg375/dd7f",
  "ffddg16/bfffff99g12/bg45/99g16/993ffff9bffffdfffffff7g81/dg17/9fffffdfdff99fffffdfffff",
  "ffdffffffffbbffffbbf7g56/99f5ffffffff9ffdff99g100/bg17/bg37/7fffbg59/9g11/bfbfffbg20/d",
  "fffffeg29/dg23/dg141/dg17/dg24/bg11/bg17/eg23/bg172/dffffdg23/dg17/9dg40/bg11/dg139/bg",
  "11/77g10/bffffff7g10/6g23/bg52/bg23/bffffbg17/b9g59/dfffffbfffffdfffffdfdg21/9g12/edg6",
  "9/9fdffff7ffffffdfffff6g17/dg10/77g23/dg50/9g13/beffffffffbfbfffbg71/9fbg17/bg23/bg84/",
  "7ffffbdg11/dg23/dg58/7g11/bdg38/bfbfffdg17/dg41/9g11/dfbfffffbfffffbffffbfffffdfdg39/b",
  "g43/dg11/dfff9fffffbfd"]

/-- Packed bitset 27 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask27 : Nat := sunMask% [
  "g256/bg15/9ffcg38/bfeg18/dg10/acffbff7g41/cg11/dg41/eg17/cg16/eg65/afffff2g34/bffffffb",
  "g125/eg11/bg59/eg29/ag376/b3g41/bg27/df7fffffffffbfffffbb7g15/9b3ffffbbg18/7g17/7g75/b",
  "g25/dg56/dg17/9ffdffffffff9ffdff9g26/dg17/cg35/dffbg11/bffcg17/eff9g13/7g27/bg17/9g23/",
  "bg17/9bg10/bfbfff9g56/dg23/dg52/2g28/bg12/3g29/2g16/bg12/bffffb3g23/bg53/bg16/eg184/dg",
  "17/9g23/dg17/bg11/dg18/bg31/7g38/ag11/aeffffbbg10/8fffff9ff7g10/ag30/6g10/7g23/efffff6",
  "g30/eg15/b7g27/bg17/bg102/bg13/dg28/3g10/bfdg27/bg19/6g17/cg11/7g75/eg13/eg14/ag37/eff",
  "ffeeg12/dg14/bffdg16/2g11/bdg71/dfffffdg16/77ffffbg36/cg10/bdg22/efffffbg12/dg16/bcfff",
  "f7g39/9g17/dg23/bfafffffffffbfffff9g11/dfffffdfbfffffbg121/"]

/-- Packed bitset 28 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask28 : Nat := sunMask% [
  "g275/eg35/cg17/4ffdg14/dg47/eg11/dg41/eg29/cfff9ag42/dg39/dfefffd7g17/bfffffacg124/ag1",
  "1/bg59/eg41/ag407/bg40/bfffff9g17/9bffff9bffffdg31/7g15/9g35/dfffff9g16/d9fffffdfdg17/",
  "dg14/dff5g39/dg11/bf7ffd9f5ffffffffdffdffddf7ffffffffdg14/5g17/4g53/4ffdff5g14/dffffff",
  "ffdffff7g41/7g45/dg74/dg23/dffeg49/ag41/bg23/bffffdag10/dfffff9g24/eg17/bg53/bg53/7g27",
  "/dg41/ecg11/cfffff97g15/ddfffff8fffffdg28/dff7g15/dg192/ag11/7g29/6g76/bg47/9g35/bg23/",
  "dfffffbfffffcg28/eg13/eg24/effffbfffffffffeffeg27/dbfffff6g12/7g17/cg35/eg17/6g28/efff",
  "dg13/bg57/dfbg12/5g14/dg19/ag11/bdg53/effffbg12/dfffff7g22/adg35/4g10/bdg28/bg17/77g11",
  "/dffffbg130/9g47/bg23/dg11/dfcfffbfdg11/dfff9fffffbff"]

/-- Packed bitset 29 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask29 : Nat := sunMask% [
  "ffdffbfffffbffcg14/bg15/eg46/d9g17/9fffff8fag10/dfffeg13/dffffbdg10/ag46/9g11/8fcfff9b",
  "g18/b7ffdf85g10/8dffdfddg16/eefffffdff9ffffffffeg22/dg11/8cg17/9fffffeffcg17/dff9fffff",
  "ffffbf8g15/bg43/dfffffffffaf9fffbbbffffb8g16/7dg15/b38ffffeefff9ffffffbfffffeg42/bffff",
  "a8g123/b9fffffffffdf8g11/efffff9g10/ag10/dg47/cf9g11/bfff9f9fffff39ffdfdfffffffffbf1dg",
  "21/bbfff9g35/9ff1ffffffffdfddff9f9bg135/db1g16/95fff9f9fffffffffbfbffdffdfffffffff9g29",
  "/9d9g15/91ffffbbbfffffffffdf8ffcffaffffffffaf1cff9999fffffffffbffffffacffddg52/991ffff",
  "999fffd9dffff35g33/bdfffd9bfffdfbffff9fdg27/dddg14/dddffffdddff9999fffca1ffdg11/bf8g16",
  "/acfffffacffffffffbbg28/99f1ffffffff9f99g16/bbffff7fffffag11/aag23/effbfbg11/eeg20/bg1",
  "3/eeffbf3fffffeeg14/dffbg10/35ffbfb9g14/9bfdff9fbffffbfdg26/bbfbffffffffbfbbffbfbbg17/",
  "cffeffeg10/98ffbfbbg14/bfbcffffffffbf9fffffddg45/efeg10/ccg17/7ffffddg11/cffffeg10/dfd",
  "ffffeeg21/df5g10/eefffdffffffeefffdddffff89g16/ag16/eeffffdadfffdf9g10/bbg32/efeg136/d",
  "dffffdffffdf9g16/ddg11/dfffbfbfff9dffffbfbfffff9g21/9fdfffffffffdf9g136/bb3ffff3fffff7",
  "3g10/22ffffb3fffffffffa6ffffeeffffbfffffbffffffaag21/bfbg21/abeffbffbg11/bffffffffbfff",
  "ffbffbfffffffffbf9fffdfdfffdfdffb9fffffff9g39/9fbfffbf9fffdb9fffce5g22/b3fffffffffefcf",
  "ffefffffdfdg11/eg52/5dffff44ffcff6g11/5ffdf5dg10/57ffeffeffdfffffdfffffffccg32/cfedffd",
  "fdg11/5dffffffffefafffffffffaf3effbf9dg14/eg11/bfbfffffeg53/13g22/19g17/3g16/9g29/d9g1",
  "6/93ffff99g10/91ffff5g17/51g23/9g34/59g10/99ffff9bg20/cg11/afbg21/dfffffbg13/eg21/9f7f",
  "ffffffffcfffffff3fffffag10/cfdg33/afffffbg11/dfffffffeg23/5g11/cfff9f7fffaff"]

/-- Packed bitset 30 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask30 : Nat := sunMask% [
  "g250/b7ffdf8g15/dffdg16/eeffffffffdffffffffeg22/dg11/bdg26/cg20/bg11/ag59/dg15/bbg23/7",
  "dg15/bf8ffffeefffbg12/eg42/bffffbdg124/dg11/cg28/ag72/bg372/9ffdg13/3dffdbf9fffffffffb",
  "ffffffbdffdg53/db3ffffb9dffff9ffffff7g33/bdfffffbfffdfbffffbg30/dg15/dfffffffddffdb9ff",
  "fffb5ffdg13/9g16/bffffffbdfffffffffbg28/dbf5ffffffffdfb9g41/bg23/eg17/eg62/dffbg10/7ff",
  "ffff9g17/dffdffffffbfdg27/bg12/bbfffffbg17/dffeffeg10/bdg22/bdg10/9g65/dg41/eg17/eg59/",
  "bdg16/bg16/eefffffbdfffff9g194/df9g29/dfffffbfffdfffffffbg39/dfbg136/bbfffffbg17/3bfff",
  "ff3fffffffffa6ffffeeffffbfffffbffffffaag65/bg27/bf9fffffdfffffdfffbg53/bfdg35/bfffffff",
  "ffefefffeg19/eg52/5fffffd5ffcff6g11/dffdffdg14/effeffdfffffdfffffffccg52/dfffffffffefe",
  "g33/eg19/eg53/1g23/5g18/3g16/dg29/d9g16/d3ffffddg11/3ffff5g18/1g23/bg34/5bg10/bbffff9b",
  "g34/bg63/dg11/dfffffffbfffffbg12/dg83/dg11/dfffbfffffbff"]

/-- Packed bitset 31 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask31 : Nat := sunMask% [
  "fffffbfffffbg17/bg63/bg23/bg12/dg17/dfffffdg69/dfffffdg19/b7ffdfbg11/8g30/dffdffffffff",
  "eg34/bdg17/9fffffeffdg20/bg11/bg59/dg23/8g16/7dg15/bfdfffffffffbffffffbfffffeg47/bdg12",
  "4/dg11/dg11/efffff9g10/bg72/bg11/39ffdfdg11/1dg26/dg38/bffffffffdffdffdfdg137/b1g16/95",
  "g15/bfbg15/bg29/bfbg16/dffffbbg18/bg10/1dffdfddfffffffffbg10/dg53/dfdfffffddffff9dffff",
  "f5g33/bdg11/bffffbfdg44/dfdg10/bbbffffb1ffdg31/dg16/bg29/bfbg10/bbg146/dffbg10/3fffffb",
  "9g20/dfbffffffdg27/bfbg52/dcffffbg29/bg180/dffffabg47/dg184/dfffffffffdg19/dg21/dfffff",
  "ffbfffff9g33/dfbg137/b3ffffbg17/22ffffb3fffffffffb7ffffefffffbg12/aag21/bfbg21/bbfffff",
  "fbg29/bfffffffffbg13/dfffbfffffff9g45/bfdffffbbfffeeg24/bg35/eg52/5dffff44ffdff7g11/df",
  "fff5dg14/eg11/dfffffffccg32/dffdffdfdg11/dg21/effeffffddg34/eg53/13g22/dg18/3g16/dg30/",
  "bg16/d7g17/bffff5g17/51g23/bg34/7bg16/dg21/dg13/bg75/dg13/bg12/dg33/bg61/dfffffffffbff"]

/-- Packed bitset 32 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask32 : Nat := sunMask% [
  "ffdg11/dg30/eg47/bg23/bg132/b7ffdf9g15/dfddg17/efffffdffbffffffffeg22/dg11/acg23/effdg",
  "17/dff9g11/ag59/dg23/8g16/7dg15/b3cfffffefffbffffffbfffffeg47/bdg124/dg11/dg17/9g10/ag",
  "60/9g11/bg12/9ffdg14/dg26/dg38/bffffffffdffdffdg260/9fffffbg10/bdg15/bfffffffdffdg53/d",
  "f5fffffddg10/35g33/bdg11/bffffbg30/ddg22/ddff9b99ffffbfffdg30/acffffffcffffffffbbg29/b",
  "fdffffffff9fd9g146/dffbg10/7fffbff9g14/9ffdff9ffffffffdg27/bg10/bfbbg41/9g20/bffefffff",
  "fffbf9g65/dcg22/ddg11/eg17/dffffeeg34/eg23/adg16/bg17/effffffdg16/bbg32/efeg147/df9g17",
  "/dg11/dfffffffff9fffffbfbg27/dg11/df9g137/b3ffffbg17/3bffffb3fffffffffa6ffffefffffbg12",
  "/aag21/bfbg21/bbfffbffbg26/bffbfffffffffbfffffffdfffffdffbbfffffff9g45/bfdfffff9fffee5",
  "g23/3fffffffffefcg11/dg11/eg52/5dffff64ffdff7g11/dffdfddg10/57ffeffeffdfffffdfffffffcc",
  "g32/cfedffdfdg11/ddg20/bfffffbfddg14/eg11/bfffffffeg53/13g22/dg18/3g16/dg29/d9g16/d7ff",
  "fffdg11/bffff5g17/59g23/9g34/5bg16/dg33/bfbg21/dg19/eg21/dg11/cg13/bg46/bg49/dg11/dfff",
  "ffffffbff"]

/-- Packed bitset 33 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask33 : Nat := sunMask% [
  "g134/eg18/bg11/bg58/dfffffdg19/b7ffdfa5g10/8g23/effffffdffdffffffffeg34/bdg17/9fffffff",
  "fcg20/bg11/bg59/dg11/9fffbbbg22/7dg15/bf9ffffeffffdffffffbfffffeg42/bffffacg123/b9g11/",
  "cg11/eg16/bg72/bg251/bg17/9g16/bg17/bg29/bg18/dffffbbg15/cffag11/dffd999fffffffffbffff",
  "ffafffddg52/dfbffff99bfffd9ffffff7g33/bdffff9bfffffbffff9g46/dffffffdddg10/bdffdg13/9g",
  "17/dfffffbg10/bg29/bf3g10/bbg16/bbg10/eg11/abg28/bg11/eeg47/eg14/dffbg10/35g26/dffffff",
  "ffdg40/bbffffbbg17/dfffffeg10/bcg22/bg17/ddg45/efeg130/9g40/deffffdf9g183/ddfffffffffd",
  "g18/ddg17/bfffddffffffbfffff9g33/dfbg136/bbbffffbfffff73g10/26ffffb3fffffffffb7ffffeef",
  "fffbfffffbffffffaag21/bfbg21/abefffffbg11/bg27/bf9fffffffffdfdfff9g47/bfffffbf9fffdbbf",
  "ffdg24/bbg15/efffffdg13/eg52/5dffffd5ffcff6g11/dffff5dg14/eg11/dfffffffccg32/dffdffdfd",
  "g11/5fffffffffefafffffffffef3effff9g29/bfffffeg53/93g22/dg18/3g16/9g30/bg16/d3g17/bfff",
  "f5g17/51g23/bg34/7bg10/bfffff9bg20/dg89/dfffffffbfffffbg10/dfdg39/bg19/eg35/dfffbfffff",
  "aff"]

/-- Packed bitset 34 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask34 : Nat := sunMask% [
  "ffdf5ffffb1fffcg12/b3g17/0ffffeffffffbfffff9fffffbfffffffffeecg10/b7g16/b3ffffb9g131/a",
  "7ffdf8g15/9ffcg17/effffbdffbg11/bfdfffffeg11/ddg10/8cffff97ffffffff9ff9fffffeffcg11/bf",
  "f9ffcff8g11/8g17/bg14/cffdg23/dg21/bfag16/7g18/afffffefffbg12/afffff3g36/bffffbbg122/d",
  "fdfffffffffdf8fffffffffbg29/dfdfffffag11/dfffffdg21/cf8fff9g11/9ff9ffffffffcg11/bffdg2",
  "3/7ff9ff9g14/bg17/bffbffffffffcffdff9ffbg248/9b19fffbf9ffdg11/bfb9g23/9ffdg13/bbffdf5g",
  "15/bb7g15/9b1bffffddg10/35ffff37g28/dg11/9ffffbg12/1fffff77g10/ddg15/b9fffffddff9b99ff",
  "fb9fffdff9ffffffffbb9g17/dffffff1ffdffdff9bb9ffffffffdfffffdff5ffffffff9bfdffffffff9fd",
  "9g17/bfffffeg17/bfffffeg17/effbffbffbffbffffffffbg17/bg14/affbg23/dffbfffffffffb7fffbf",
  "f9g14/9ff1ff9ffffffbf9ffffffffbfffffdf75ffffffff9bg10/bfbbff9bfbg15/efcffeffeg14/bff8g",
  "10/b8ffbffbffffffffbe9fffffbbffffffffeg43/3bfffb88g15/b3bfffbf8g10/3afffffffffbbfffffe",
  "dg10/1fffff67fffffffffbf9g10/8bfffb3bfffb99g10/bdffefa8fffffffffbbbg16/ecg22/b9fffffff",
  "fefedg20/efag147/df9fffffffffbfbg17/dfffdfffff9fffffbfbfffffffffdg17/9fdfffffffff9f9g1",
  "37/b3fffa2g16/b3bfffff2g10/6efffef7fffbfffffbfbffffabffff3g16/bfbg10/eefffb33ffffffffb",
  "b7bg10/dg10/b1fffbffbg10/59ffbfffffbbdbffbbffffff99ffff7fffff7dg28/dffffb99fffff9fffee",
  "5g16/7ffffbf3g10/e4fffef0fffffdg11/bffff3ffffe6g34/bf9ffff55ffff64ffcff6g11/dffcffcg10",
  "/57ffeffeffdfdfffdfdfffffcdffffffffdf55g20/efeg11/dfff9fddffffefffefeeffffffffbfffffaf",
  "fcg26/bfcfffffefffffdfffcfcdg20/8fdcg16/13ffffffffdf89ffffffffbf1g18/9ffbg11/dfcdfffff",
  "9ffdfffffdf5dffffffffdfd9g14/9f93ffff99g10/8affff4g18/8g10/4cg10/b9g16/3fffff4dg10/5bg",
  "16/dbg20/eg11/bf9fff8g17/dfffffffdg11/cfffbfbfffffcfffffffff9fdfffffffffcfdfffdfbfffff",
  "9g10/bg17/bdg17/9ffffff7g10/9fffffbfffff9fffffd5g10/ddg10/ddfffb9ffffbdd"]

/-- Packed bitset 35 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask35 : Nat := sunMask% [
  "g251/7ffffbg15/9ffcg17/eg20/bg20/dg10/acg26/dg17/dff8g11/dg59/dg65/efffbg12/afffff3g36",
  "/bg142/bg87/cfafff9g372/b3ffffbg43/bg22/7g15/bb7g15/bb3bg17/7fffff7g40/bg17/3g34/bbg24",
  "/9g35/1ffdffdg14/dg17/9ffdffffffff9ff9g47/eg17/eg20/bg32/affbg23/dffbg14/bff9g14/bff1g",
  "50/bfbbff9ffbg38/bff8g10/b9ffbffbg17/bg52/3ffffffbg23/8g10/3bg10/bg17/3g18/9g10/abffff",
  "3fffffbg15/efbeg52/bbg32/efag147/dg35/dg23/dg17/9g11/dg139/bg30/2g10/7ffffef7fffbg12/a",
  "bffff7g16/bfbg10/eefffb33g38/bg17/bg67/bg12/7g23/bg11/dfffff1fffffdg11/bffff3g54/7ffff",
  "f6g17/cg11/7g23/dg62/eg17/affeg34/eg33/affcg16/3g45/bg20/9ffdg35/9ff3ffffbg17/7g18/8g1",
  "0/7dg10/b9g16/bg17/7bg17/bg38/9g17/dg23/bfbg15/9g11/dfffffdfbfffffbg10/bg36/bg23/bffff",
  "fbg30/dfffbbffffbff"]

/-- Packed bitset 36 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask36 : Nat := sunMask% [
  "ffdg11/dg78/bg17/bfffffbg132/b7ffdf8g15/dffdg17/efffffdffbg11/bfdg17/ddg10/8cg23/effdg",
  "17/dff9g71/dg23/ag16/7g18/efffffefffbg12/efffff3g167/dfffffffffdf9fffffffffbg29/dfffff",
  "ffbg11/dg27/cf9g27/dg41/dg38/bg14/dffbg248/bb3bfffff9g16/bdg23/dffdg19/5g15/bbg16/9b1f",
  "ffffddg10/37fffff7g28/dg11/bffffbg30/dg16/b9fffffdfff9b99g11/9g28/dffffffdffffffffbbbg",
  "28/bfdffffffff9ff9g146/dffbg10/7fffbff9g14/9ffdff9ffffffffdg38/bfbbff9ffbg17/cfffffeg1",
  "7/dg14/bg11/bf9g59/bbffffa8g16/bbfffff9g10/bag16/eg11/bg16/bf9g10/abfffbbbfffbbg12/dff",
  "ffecg10/bbg16/eeg22/b9g32/efag147/df9g29/dfffffffff9fffffbfbg27/9fdfffffffffdf9g137/b3",
  "ffffbg17/3bfffff3g10/6ffffefffffbg12/abffff3g16/bfbg15/b33ffffffffbbfbg26/bffbg11/bg14",
  "/bbg53/bfdfffff9fffee5g16/7ffffff3g10/ecg11/dg64/5dffff64ffdff6g11/dffdffdg10/57ffeffe",
  "ffdfffffdfffffffcdg32/efeg17/ddffffefffffefffffffffbfffffbffdg26/bfefffffefffffdg27/cf",
  "dcg16/1g23/1g18/bg14/dfdffffffdg38/9f93ffff9dg10/dfffffdg18/dg23/dg16/7g17/5g17/dg33/b",
  "f9fffdg17/dg19/cfffbfbg15/dfdfffffffffdfdg11/bg65/9fffffbfffff9g17/ddg11/dfffb9ffffbff"]

/-- Packed bitset 37 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask37 : Nat := sunMask% [
  "ffffdffffbbfffdg13/bg17/9ffffeg12/9g15/eecg10/bg24/dg131/b7ffdf8g15/9ffcg17/eg20/bfdg1",
  "7/ddg10/8cfffff7g17/effdg14/bffdff8g29/bg14/dg26/dg21/bfag16/7g24/efffbg12/efffff3g167",
  "/dfffffffffdf9fffffffffbg29/dfffffffbg11/dfffffdg23/9fffbg14/9ffffffffdg41/dff9g53/bg2",
  "49/b3bfffbg16/bfbg24/bg22/7g15/bb7g15/bb3g17/37fffff7g40/bffffbg12/1fffff77g10/dg16/b9",
  "fffffdfffff99g11/9g35/9ffdffdffffb9g14/dff5g20/9ff9g261/efeg23/8g14/bffbg10/9g59/3bfff",
  "faag16/3bfffff8g10/bbg10/bfffffeg11/3fffff6g12/9g10/8bffff3bffff9g17/aag10/bbg40/bbfff",
  "fffffefeg21/efag147/dg11/bg65/9g11/9g140/3g29/2g15/efffffbg13/bg21/bfbg11/efffbf3g11/b",
  "g10/dg11/9fffbffbg11/bffbfffffbffbg22/7g29/dfffffdffffff9fffff7g16/7ffffffbg11/5fffff9",
  "fffffdg22/7g42/5fffff6fffff6g17/dg11/7g23/dg11/5g40/ddffffeg15/bfffffaffcg28/cfffffeff",
  "fffdfffcfcdg20/afdcg16/1g21/bf1g18/9ffbg13/cdfffffdg38/9f93ffff9g17/dg18/cg10/ddg11/dg",
  "22/7g11/5g17/dg33/bfbfff9g17/dg23/bfbfffffcfffffffff9g25/bg10/bg36/9g23/bfffff9ffffff7",
  "g22/ddfffb9ffffbdf"]

/-- Packed bitset 38 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask38 : Nat := sunMask% [
  "g250/b7ffdf8g15/dffdg17/eg40/dg11/8cg26/dg17/dff9g11/8g59/dg40/7g18/afffffefffbg12/eg4",
  "2/bffffbg125/dg11/8g89/bg375/9b1ffffff9ffdg11/bfbdg23/dffdg35/bbg16/9b3fffffdg11/b5g34",
  "/dg11/bg35/dg16/bffffffdfff9b9fffffbfffdff9g35/dg38/9bfdffffffff9ff9g41/bg23/effbg35/b",
  "g14/effbg23/dffbg10/7fffbff9g14/9ffdff9g35/bbg10/bfbbff9ffbg17/dffeffeg14/bff9g14/bg19",
  "/bbg52/bfffff99g16/bbfffff9g10/bag45/bf9g10/8bfffbbfffffdg11/bfffefeg11/bbg16/eg23/bbg",
  "32/efag147/dg35/dfffff9g35/9g11/dg139/bfffffbg17/3ffffff3g10/6efffefffffbg12/abg50/bbg",
  "28/bg17/bg66/bg13/5g16/7ffffffbg11/dg11/dg64/5ffffff5ffcff6g11/dffdffdg10/77ffeffeffdg",
  "13/cdg32/efeg17/dfffffffffefeeffffffffbfffffbg37/eg33/8fdg17/1g23/1g18/bg23/dg22/d9g16",
  "/d3ffff9g12/bffff4g18/9g23/9g34/5bg16/dbg20/eg11/bf9fffdg17/dg41/9fdfffffffffcfdfffffb",
  "fffff9g96/dg11/dfffbfffffbff"]

/-- Packed bitset 39 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask39 : Nat := sunMask% [
  "g128/dff5fffff0ffffffffdff1fffbf3fffffffffaffffeffffffff9fffffdfffffdg20/dff5ffeefaffd",
  "ff9ffdff7g17/7ffffcfffffffffdfcg23/efffffffffdffffffffcg17/5ffffdg11/ddg21/dg23/bfbfff",
  "ffffffbf8g11/cfffbfbg23/bfff9fffffffbg15/af8fff9ag23/7cg15/bf8ffffeffffdffffffbdg21/df",
  "bffff79fffffeg10/bbffffa8g123/a8ffffd9fffff8g11/effff99g10/ag12/dg40/abg17/bg250/dbg22",
  "/99g10/affffff7g10/99g22/dfffff9dg16/ddffffabfffffffffddf9fffffbffffffffdff9ffd999ffff",
  "fffffb9fffff1fffd99dfffbbg22/bg11/b3fffffffffd9bffff99bfffd9fffdff7g33/bdffff91fffdf9f",
  "fff9g23/dffffd9dffffb37ffffffffd9fffffdddfffffffffd9dg14/df9fffd991fffffffffbffffff9g1",
  "0/bffffffddg15/bf3ffd9d1g10/bbffddf7ffffffffdf8fffdfd5ffffc5ffffffffdf88ffffd5g22/beff",
  "dffdg23/1ffdfd5ffff76ffdf99ffdf9fffffd8g17/bg10/35g16/75ffffffffdffffffff9g23/1ffdff9f",
  "fff77ffffbbffffbbg14/dfddffffaeg10/bdg15/e8cg22/9dg27/ebeg15/efcffffefffffdg17/efffffd",
  "g17/effffddffffddg22/dfffffdg17/dffffffcffffd8g11/8dffffffffefag16/eeffffddfffedf9g10/",
  "ddg27/eg143/ddfffdff1ffff93g14/ddd7g11/bfffdffffddffffdddbffff99g17/7fffffbffffb7ffdf9",
  "9g135/aafffffbfffff73g10/26ffff33fffffffffa6ffffeeffffbfbfffbfbffffbag27/b33fffffbffff",
  "fffffefefffffffffdfdfffffbg27/bf9fffbfffffdfdfff9g23/bg23/9fbfff9f9fffcaffffdg19/efff9",
  "bbfffffffffeeefffffffffdfag11/eg17/bfffffffffabag15/8abffff4fffdfd5ffffe6ffffffffcff4f",
  "fff5dg14/ef7fffdfdfffdfffffffdcg17/5ffdf55g14/dfdfffffeeffdf5ffffff7ffff2effffffffef3e",
  "ffff9g15/ef0g11/bfffffdg18/5ffffffffeff6ffdf9g17/8g11/a2g10/c8g17/2g16/9dg23/5ffffdbff",
  "ffb2g10/d3g15/df1ffff9g17/51fffffffffb98fffdfffffbbag10/9g16/bfffff959fffbb3ffff99fffb",
  "9bg14/dffbfffff9ffffffffdg25/7ffffff9g11/dg17/9ffdff9ffff3bffdfbbffffbbffffbbfff8fffff",
  "df9g33/efffffbg13/bfffffag15/dfdfffbfdfffffafffff9fff9fbfffafb"]

/-- Packed bitset 40 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask40 : Nat := sunMask% [
  "g292/efffffffffdffffffffcg17/5ffffdg72/dg45/9g23/afcfff9ag23/7g18/dffffeg34/dg24/bffff",
  "facg123/b8g11/bg28/bg72/bg407/9fffff1g10/bbg22/bg23/9bffff99ffffd9g40/bdffffd1g40/9dg2",
  "2/dddg26/dfffffdff5g16/dg36/7ffddd5g14/ddf7g10/8g11/d5g10/dffffff5g29/dg23/5fffff5g11/",
  "dffff9fffffdcg28/7g17/7g18/dg23/5ffdffdg69/eedg22/ddg45/efcffffeg47/eg34/dfffffdg24/cf",
  "fffd8g11/9dg33/ddg17/dg172/dg47/dg55/dg136/ag11/7g11/7g17/6g23/bg94/bfffffbg35/bg23/9f",
  "ffffbfffffceg40/eg25/eg45/cafffff4g12/7g17/dg14/ef7fffffffffdfffffffdcg17/7ffdf55g14/d",
  "fdfffffeeffffdg11/bg11/7g23/1g11/bfffffdg18/5g34/8g11/b7g29/7g16/9dg23/dffffdg17/d7g41",
  "/5g15/dg18/9g16/bfffff95g12/dg29/dffffffffdg44/dg17/dffdffdffffffffdg13/bffff9g47/bg35",
  "/dfdfffbfdg11/dfff9fffffbff"]

/-- Packed bitset 41 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask41 : Nat := sunMask% [
  "g153/bg11/bg46/dg11/dfffffdg20/7ffffeg11/cg23/efffffffffdffffffffeg17/5g39/dg25/bfffff",
  "ffffbf9g11/dfffbg25/bg27/af9fffbbg23/7dg15/bf8ffffeffffdffffffbg22/dfbg22/bbffffa8g123",
  "/b9g23/eg16/bg72/bg286/bg17/bg29/bdg17/dg24/bg14/d999g10/9fffffbfffddfdg50/dfbffff99ff",
  "ffd9ffffff7g33/bdffff9bfffffbffff9g29/9dg22/dddg10/bdg16/9fffddd5g16/bg10/bg25/3ffd9f1",
  "g10/bbffddg12/9fffffddffffcdg10/8cffffddg23/eg29/dffdfddffffffffdffdffdf9fffffdcg17/bg",
  "10/75g16/7fffffffffdffffffffdg26/dff9g11/bfffffbg16/ddffffeeg10/bg17/aeg22/9dg45/efcg1",
  "24/bg23/ag17/effffdfffffdf9g183/ddg11/dg15/dddg21/ddg46/dfbg136/bbfffffbfffff73g10/26f",
  "fffb3fffffffffb6ffffeeffffbfffffbffffffbag45/efeg17/bg27/bf9fffffffffdfdfff9g47/9fbfff",
  "bf9fffdbffffdg19/effffbbg11/efffffffffdfeg11/eg17/bg27/aabffff5fffffd5fffff6g11/dffff5",
  "dg14/eg11/dfffffffdcg17/5ffdf55g14/dfdg11/5ffffff7ffffaeffffffffef3effff9g29/bg59/bg24",
  "/bg17/bg16/bg24/7fffffbg17/3g17/1ffffdg18/1g21/bfbg10/bg22/959g10/b9g71/9g11/dg17/9ffd",
  "ff9ffffffffdfffffffbbffffbffffbfffffdf9g39/bg19/ag15/dfdg17/dfffbfbfffbfb"]

/-- Packed bitset 42 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask42 : Nat := sunMask% [
  "g251/7ffffcg35/efffffffffdffffffffeg22/dg12/dg47/bg11/8g71/dfffbbg23/7dg15/bf8ffffeg60",
  "/bffffa8g123/b9g11/8g28/bg72/bg390/dffd9f9fffffffffb9fffffbg57/d9bffff99ffffd9ffffff7g",
  "33/bdffff9bg10/9g29/9dg15/ddfffffdddfffffffffdbdg16/9fffd9f1fffffffffbffffffbg10/bg28/",
  "d9f5g11/bffddg12/9fffffddffffcdg10/99fffffdg56/dffdg11/bffdf9fffffd8g17/bg10/3dg35/dg2",
  "6/dg14/bfffffbg16/ddfffffeg11/dg15/efeg22/ddg45/efcg10/dg41/eg10/dg29/dg17/dffffffefff",
  "fd9g23/bg16/eeffffdg18/ddg171/dg28/ddg17/dg52/dg138/bbfffffbfffff77g10/3ffffff3fffffff",
  "ffa6ffffeeg10/bffffffbag45/efeg45/bfffffbg11/9g47/9fffffbfffffdfffffdg25/bfffffffffeee",
  "g23/eg45/8fbffff5ffffff5ffffe6g11/dfffffdg14/eg11/dfffffffdcg52/dffffff7ffffbg11/3g35/",
  "bg59/9g23/dg18/2g16/9g29/dbg16/d3g17/1ffffdg18/1g34/bg23/5bg11/9ffff9bg98/dg11/dffffff",
  "fbfffffbffffbfffffdf9g33/efffffbg43/dg11/9fff9fbfffafb"]

/-- Packed bitset 43 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask43 : Nat := sunMask% [
  "g131/dfffff9ffffffffdffdfffffbfffffffffbffffeffffffff9g38/eefafffffbffdg20/7g14/dfcg23",
  "/efffffffffdffffffffeg17/5g39/dg25/bfffffffffbf9g11/dfffbg25/bfffdfffffffbg17/9fff9ag2",
  "3/7dg15/bf8ffffeg34/dfbffff7g17/bbffffa8g123/b8fffffdg17/eg16/bg12/dg40/bg18/bg275/9g1",
  "0/bg17/b9g29/dg59/99g10/9fffff9fffff9dfffbbg34/b3g16/99g130/dfdg14/dfffffdfd5g16/dg36/",
  "7ffddf5g14/ddf7g10/8fffffd5ffffddg10/ccffffd5g23/efffffdg23/5ffffd5fffff6fffff9ffff9ff",
  "fffd8g28/75g16/7fffffffffdffffffffdg23/1ffdff9ffff77fffffbfffffbg16/ddg34/ccg22/ddg27/",
  "efeg15/efcg124/8g21/efeg22/ddffffff9g183/ddffffff9ffffdg17/dg12/bfffdg11/ddg30/bfffff7",
  "fffffbg136/bg11/7g11/6fffff3g11/6g23/bg29/3g28/dg35/bg65/9fffff9fffffcaffffdg19/effffb",
  "bg23/ag11/eg17/bfffffffffabag15/cabffff4g29/5g15/eg11/dfffffffdg21/df5g15/dfdfffffefff",
  "ffdffffff7ffff3g11/7fffff9g17/9g11/bg36/7g22/ag11/bbg29/bg16/bg30/bfffff7g11/3g15/df1f",
  "fff9g18/1g15/dffffffbag10/bg22/959g11/9g29/9ffffffffdg44/dg17/9ffdff9ffff7fffdffbg10/b",
  "bfff9fffffdfdg39/bg35/dfdg11/afffffdfff9ffffffff"]

/-- Packed bitset 44 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask44 : Nat := sunMask% [
  "f4f664f733f3fffffff513f1fffffffff331fffffff53f31f402ffff2622f4022ff6f22ffffffffcbaaaff",
  "6228f42260f402b0ff22f2ffffffffdfbbg120/45f2222722f22f2f2ff513f1ffffff8f0220ffffff777f3",
  "3f502f0150222f7222355f229050a20ad9aa8ffffff0503601506b0fd03200512f09f9fbb8cff20ae2ff28",
  "d0f21fd1ff1ffffff8f4f20fffffffd7f758c0fffaeff22fcff21fcff2baf0f20fc1f208cff28ef6f628c2",
  "fa0fc0f209f1f319f9fbbcff66eaf26f28f0fa2ff13fbffffffcf4666g12/8f82f28f1222fff263cff22b8",
  "f0622ff1222ff222a8f826f8f12a2ffffff8f12f39f9bbb05fff6bfaffe0c8ff4f51ffdffffff975ff5g12",
  "/240ff4042ffcf44ff566ffff262ff6a61ff4153fff84fff4140ff4fc0ff5169ffcbfffff4ff669affefb0",
  "c0f61ff37f1g18/5f3f3f140ef92f0e21f40f2966f62b852e21a436210f262d0c066f0406e1fd062504167",
  "fdfdg363/15f331bfbbff1d1f31f513f1g18/553f311513fff55331f51331ffffff1f13313513711533393",
  "7337b5557f5ff13b3151b319f9bbb45f6742722f20d0f30fd93ffffffff870f30ffffffd53f31ffffff450",
  "234ff0231ffffff050230ffffff657e7c8502ff0d02b0fd023a251234dfdfff1dffb1bfbfff3d3fb1ff1ff",
  "1g18/7d3fbf1d9ff11d1fb1ff3fb1ffffff7d5ff53f1fb51dffb91d1ff51d1fb1fd1ff11d1fb1ffffff44f",
  "328f632fa5f5fecfdfbf9ffffffc7522cffffff5d3f395412f84c566cf4122b44f22d64122864122844322",
  "8e6736acc9aa8fe3a2a441a38df9bbffff664ffaafa0f0f60ff13f1ffffff8f0220ffffff5f3f730f03f0f",
  "fffffff02214ff2ff0f8aa02f13ff0f22288f026f4f46e4ff22208f9eb89fbbfbfdfaa8afabfafffffffdb",
  "bf9ffffff8fafa8ffffffddbfb99dbbf98daaa9fdaaa9cdfae9ffffffadbaacfffaec8daaec8deaa8ffbbf",
  "d8fbab8ffffff84ff22a6fff29dff31f5fff5ffffff87ff28ffffff55ff3105fff026ff2ff4ff2fffffff4",
  "4ff2064ff2244ff7c0cfff0f6ffa0fdff2004ff30ffffbbffffff3773fbfeff22f773f3ffffffb7622ffff",
  "fff777f333662f23ff333f6622376f22b3672a2f676663f622a3662723ef3a7fe6f22367232bfffbb25f23",
  "16622f30c2f79f517f1ffffff870231fffffff57f754402f10f8231f4023144f2f9444675f77233056239c",
  "c9af90442f1fe223304f2339f9bbf15f3fb3733fb1f9ff9g13/757fdffffff553ffd1513f9151ff9f713fb",
  "55f3ff1f13f9f513fd3533ff1593f95f57fdff13f9d5f7fddfdfff04f2e2a622f2cc8ffaf513f7ffffffa7",
  "2766ffffffddfffb444ff60482fff4026bfcf26b66626234126f2626ea042a620403e2fe0262441f72dfdf",
  "ff8ffba8267ff24c5f20g13/74320ffffff557f7f0443f004c324f4f3215cf32904c32064532f157339464",
  "bf0f643a4fc5764045330dfdfff04f2f0ffffff8c8fa8f733f3ffffff8702f0ffffff753ff10402f0fc022",
  "8f402f1ffffff4446e4f4122004632826f2620402f0fc0aa054f6749f9bbb9ff731b7b7f39f1f31ff9ff9f",
  "fffff9fbffdfffffff73f35b757f1971731ffffffdfffb9979731b737319737399f9ffd9717b1ff9775b71",
  "ff1df9fbb0cf2f02ef2f20cfff2fff3f3fffffffff2f0ffffff5dfff10ef2ff0ff2f0fcf2f14cf2f90cf2f",
  "82cf2f01cf2f8ffffff0cf2f0fef2f32efaf29ffffb8efae8aeaafb4eff60f713f1ffffffa72262ffffff5",
  "7ff7506f2f8062660fe8ae946f66f07f26f2e5260062268fffffff742effe2278ff13709f9bfb44f26026b",
  "2f6fc9fe8g12/a7b26ag12/0492f0f49f60f49f6544f26905927026b26215b37d1593714592e0fc926f049",
  "2709f9bfb0fff28263ffb0d1f28f51ff9ffffff871f28fffffff53f39041ff8041f28f45f6d46ff29041f2",
  "8f49f281d3f3905ff6a445fecfc9fa8041f789f9fffaffaafffbbff8fafafff9bffffffff8f8eefffffffd",
  "fbfff8f8aff8f8aafffceefffffff8f8aafef9baf8faaaf8f8aff8ffaafffceff8f9bbfff9fbf15f331b73",
  "3fb1d1f39g12/971331ffffff5d3f3f3733f3151335ffffff5ff33f1713313733b317333915137f7777f7f",
  "f13719dfbb9bfbbbb"]

/-- Packed bitset 45 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask45 : Nat := sunMask% [
  "f4f664f733f3fffffff513f1fffffffff331fffffff53f31f402ffff2222f4022ff6f22bfffffffc9aa8ff",
  "2228f40260f402b0ff22f2ffffffff9bbbg120/05f2202722f22f2f2ff513f1ffffff8f0220ffffff773f3",
  "3f502f0050220f7222345f229050220ad9aa8ffffff0503600502b0fd03200512f09f9bbb8cff20ae2ff28",
  "c0f21fd1ff1ffffff8f0f20fffffffd7f758c0fffaeff22fcff21fcff298f0f20fc1f208cff28af2f628c0",
  "fa0fc0f209f1f319f9fbbcff666af22f28f0f22ff13f3ffffffcf4666g12/8f02f28f1222fff223cff22b8",
  "f0222ff1222ff222a8f026f8f12a2ffffff8f12f39f9bbb04fff4afaffe0c0ff4f51ff5ffffff971ff5g12",
  "/040ff4040ff4f40ff566ffff262ff6241ff4153ffd04fff4040ff4fc0ff5041ff4bfbfff0ff621affefb0",
  "c0f21ff17f1g18/553f3f0406f10f0621f40f2166f62b0406212416210f262904066f0406a1fd062104163",
  "fdfdg363/15f331bfbbfb1d1f31f513f1g18/553f311513fff51331f51331ffffff1f13313513311533393",
  "733735557f5ff13311513319f9bbb45f6742722f20d0f30f513ffffffff870f30ffffff553f31ffffff050",
  "230ff0231ffffff050230ffffff45767c05027f0502b0fd0230051230dfdfff1dffb1bfbfff1d1fb1fd1ff",
  "1g18/5d3fbf1d1ff11d1fb1ff1fb1ffffff5d5ff53d1fb11dffb91d1ff11d1fb1fd1ff11d1fb1ffffff44f",
  "328f632fa4f5f6cfdfbf9ffffffc71228ffffff553f394412f844566cf4122944f22944122864122844322",
  "866336acc9aa8fe322a441238df9bbffff664ffaafa0f0f20ff13f1ffffff8f0220ffffff5f3f310f03f0f",
  "fffffff02214ff2ff0f02202f13ff0f22280f026f4f46e4ff02208f9ab89f9bfbfdfaa8afabfafffffffdb",
  "bf9ffffff8fafa8ffffffddbfb99dbbf98daaa9fdaaa9cdfaa9ffffffadbaa8fdfaa88daae88daaa8ffbbf",
  "98dbab8ffffff04ff2026fff21dff31f5fff1ffffff87ff20ffffff55ff3104fff026ff2ff4ff2fffffff0",
  "4ff2024ff2044ff7c04fff0f4ffa0fdff2004ff30ffffbbffffff3773f3feff22f773f3ffffffb7622ffff",
  "fff777f333662f23ff333f6622376f22b367222f676663f622a36627236f3a3fe6f22367232bfffbb04f23",
  "12622f30c0f31f513f1ffffff870231fffffff57f750402f10f0231f4023144f2f9444675f732330522398",
  "c9af90402b1fe223304f2319f9bbf15f3f93733fb1f1ff9g12/d757fdffffff553ff91513f9151ff9f513f",
  "955f3ff1f13f9f513f91533f91513f95f57fdff13f955f7fddfdfff04f2622622f28c8ffaf513f3ffffffa",
  "72362ffffffddbffb444ff60402fff40263f4f26b26226224126f26226a0402620403e2fc0262041f72dfd",
  "fff8ffba8267ff20c5f20g13/74320ffffff557f3f0443f0044320f4f32144f32904432024532f15733904",
  "43f0f443a0fc5764045330dfdfff04f2f0ffffff8c8fa8f733f3ffffff8702f0ffffff553ff10402f0f402",
  "20f402f1ffffff444664f4122004232826f2620402f0fc022044f6749f9bbb97f731b737f39f1f31ff9ff9",
  "ffffff9f9fb9ffffffd73f319717f1971731ffffffdfffb9971731b717319737399f9ff99717b1ff173197",
  "1ff19f9fbb0cf2f02ef2f20cfff0fff3f3fffffffff2f0ffffff5dfff10cf2ff0ff2f0fcf2f14cf2f90cf2",
  "f02cf2f00cf2f8ffffff0cf2f0fef2f32ef2f29ffbfb8efae8aeaafb0eff60f713f1ffffffa72262ffffff",
  "57ff7106f2f0060260fe8ae946f26f06f26f261260062268fffffff702effe0270ff13709f9bfb04f26026",
  "b2f2fc9fe8g12/a7b262g12/0492f0f49f60f49f6144f26904927026b26215b3791593710592e0fc926f04",
  "92709f9bfb0fff28263ffb0c1f28f51ff9ffffff871f28fffffff53f39041ff8041f28f45f6d44ff29041f",
  "28f41f28153f3905ff68445fecfc9fa8041f389f9fffaffaafffbbff8f8fafff9bffffffff8f8aafffffff",
  "dfbfbf8f8aff8f8aafffceefffffff8f8aafaf9baf8faaaf8f8aff8ffaafffceff8f9bbfff9bbf15f33137",
  "33f31d1f31g12/971331ffffff553f3f3733f3151331ffffff5ff33f15133137333315333915137f7777f7",
  "ff13319dfbb9bfbbbb"]

/-- Packed bitset 46 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask46 : Nat := sunMask% [
  "fffefcg17/7g11/dg21/efefffffffff6g19/efff7g11/6f6g132/dffffeffe7f67f6ffffffff7ffffffdf",
  "dffcffffff7ffff7ff5ffdffcffeffffef5ff7fdffefeg17/efdf4ff4ffffee7f77f6ffffffefff7efffff",
  "ecfff7ffffffdffffffcffffcg29/dffffffeg15/6eefff6g11/7effff7g11/7fff77f7ff5g15/dfdg17/d",
  "fffdfdg13/7fffdg11/7f7fffd77fdf57f7g18/5ffff7ffffff5fdg15/dfdg17/dffddffffdfffffd7g29/",
  "df5ff5fffff57g15/7fffffffff6f7g27/7fffff4fffffefffffffefffff6fffefefffffffffef6fff4f7f",
  "ff4fefffff6g373/5g11/df5f7g25/5f7fffffdfffffdg15/dfdg11/7f7f7f77ffdfd7fffff7ff7f7fffff",
  "ffff6ffef66ffefe4g17/eg11/dg11/dffefcg12/eg16/ccff7ffeff6f4fffffe6ff6f6ffffff5ffff5g44",
  "/dff5ffdffdfffffdffffffffdg14/dff5ff5df5ff5fffff57f7ff7g11/dfff6ffff5g29/7g11/defdffff",
  "fffff6fffffeg13/dff77ffffdffdfffffffffeg158/eg25/eeg11/eeg17/eeefefefeffeefffffffeffff",
  "effffffefff7eg10/7ffffffdffffffcffffcffffff5g21/efffffffcg15/7f6g10/cffff6c6fff7eg29/7",
  "g20/7ff7g16/ef7ffffffffeeg22/7f7fffff67f7777g12/7ff7f7g11/dg23/7g11/dffffffdff7fddg16/",
  "ddfffffdffff5fff777fff77g127/effefeef66f6ffeffffffff7ffffffeffff7g14/4ff6g15/6efefeeg1",
  "0/6fee6feff7efc7e6fffefeeffffeg126/5g11/dfdg15/dfdg11/7fffffdfffffdg29/7f6fffffffdf5ff",
  "fffffef7fff7g11/77fffff7ff7g29/7fffff5ff7g32/7fffffdg14/7ff7ff7ffffff4ffef4effefe4g22/",
  "4ffffff5ffff7ffffffdffefdffffff6ff6ffcffeg13/cg18/6ffff6g126/4fff7d6ff6g56/4ff66ddg15/",
  "7f5ff77dcfffedfff77f6ff77fffffff4fffff6f7fff6f5f7g13/cg19/dg15/4fff6fcfdfefffffffff7f7",
  "g17/eg253/"]

/-- Packed bitset 47 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask47 : Nat := sunMask% [
  "fffffcg63/6g175/effffff7f6ffffffff7g11/eg11/7ff7g15/7ff7g28/6ff6fffffeff77f7ffffffefff",
  "7effffffdfff7ffffffdg11/cg52/7fffff7g17/7g21/5g15/dg19/dg19/7g21/dfffffdg21/dffff7ffff",
  "ff7g17/dfdg17/dffdg12/7g29/df7ff7fffffd7g15/7fffffffff6g29/7fffff4g19/7g17/7fff5g387/d",
  "g13/5f7g27/7fffffdg59/7fffffffff6ffff6ffffff4g17/eg59/dfffffeffffefffffe7ff7f7ffffff5f",
  "fffdg44/dffdg38/5ffdff5ffffffffdff7g14/dffffffff5g54/6g22/7fffffdg261/efff7g11/7g13/cg",
  "57/7f7g17/7fff7g51/7ff7g51/7f7fffff67f7777g53/7g18/dffffdg18/dfffffdffff7fff7f7fff77g1",
  "27/effffeffffffffeffffffff7ffffffeffff7g14/cff6g42/efcff6fffffeg132/7g11/dfdg15/dfdg11",
  "/7fffffdg37/7g19/7fff7g11/77ffffffff7g29/7fffffdff7g38/dg14/7ff7fffffffff4ffff4ffffff4",
  "g22/cg11/7g18/6ff6g38/7ffff7g606/"]

/-- Packed bitset 48 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask48 : Nat := sunMask% [
  "fffeg65/6g175/efffff6ffeg17/dffcg17/dg17/dffefeg29/eeg23/effff7g18/cg52/7fffff7g11/7g1",
  "7/7ffff7f7g82/7g30/7ffffffffdg17/dg20/dg53/dg16/7fffffffffef7g53/efffefeg11/6fffdf7g11",
  "/6g389/7g71/7g156/5g47/5g38/dg14/5g17/dfff6ffffdg54/6g294/7eg29/eg52/7g17/6g60/7g28/eg",
  "30/6g23/7g35/7g23/dg173/effe6f6ffeg20/7g17/6g15/6efffeg13/eg16/efeg146/dg17/dg55/6g17/",
  "eg18/7fffff7g41/7g71/4fffffeg23/4g11/7g326/df7g53/efffdfeg29/eg253/"]

/-- Packed bitset 49 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask49 : Nat := sunMask% [
  "fffefeg51/efefffffffff7g175/efffff6ffeg15/dfdffcffffff7ffff7fffffdffcffeffffff5g31/4ff",
  "4fffffeg23/ecg17/cffffcg29/dg24/eg43/5g15/dfdg21/dg43/77f7g18/7ffff7ffffff5fdg15/dfdg2",
  "0/ddffffdfffffdg32/7ff5fffffdg26/6g29/7g47/4fffffeg381/7g13/7g27/7f7g47/7g39/5g29/dg11",
  "/dg35/dg29/7g91/7fffff7g30/6ffff5g41/defdfffffffff7g22/7fffffdffdg228/eg29/effffeg24/c",
  "ffffcffffff7g47/7g16/cg56/7ff7g51/7f7fffff6g18/7ff7f7g35/7g11/dffffffdffffdg18/dg10/5g",
  "138/effffeef6ff6ffeg15/effff7g17/6g44/cff6fffffeg132/7g11/dfdg15/dfdg11/7g11/dg68/7fff",
  "ff7ff7g29/7ffffffff7g38/dg14/7g12/6ffef6effefe4g22/4ffffffdffff7ffffffdffefdffffff6g29",
  "3/6fffffff7fff6fdg51/6g293/"]

/-- Packed bitset 50 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask50 : Nat := sunMask% [
  "fffffcg29/dg33/6g23/7g11/6f6g137/effffff7f7g15/dfdffcg11/7ff5g15/7ffffdg24/dfcffeffffe",
  "eff7ff7g18/cfff7ffffffdg11/cg52/6fffff7g11/7effff7g21/7g15/dg57/7ffff77g149/7fffffffff",
  "7g29/7fffff4g19/7g17/6fff5fffffffefffff6g373/dg11/df5f7g27/7fffffdg21/dg15/7f7f77g11/7",
  "ffff7fffffffff7ffff7ffffff5g77/dff7g26/5ffff5g44/dff7g20/dg17/5ff5dfdffffffff5ff7ff7g1",
  "1/dffffffff5g54/6g22/77ffffdg210/eg18/efffffffeffeeg19/efff7g25/cg57/7f7g15/6fffff7g51",
  "/7ff7g18/7g43/7777g29/dg23/7g18/dff7fddg17/dfffffdffffffff777ffff7g127/effffeg24/effff",
  "7g14/cff6g34/ef7ffff7efcfeefffffeg132/5g11/dfdg15/dfdg11/7fffffdg37/7fffffffdfdg13/7g1",
  "2/7ffffffff7g35/5ff7g56/7ff7ffffff4ffff4ffffff4g22/cg11/7g18/effeffdg40/7g126/4ffffdg6",
  "0/6ff6ffdg17/5ff7fdcg14/7g38/dg35/4fff7fdfdg31/eg253/"]

/-- Packed bitset 51 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask51 : Nat := sunMask% [
  "ffff7ffffbg36/bffffeffffff3ffffaafffffbg10/bbg10/b7g150/3fffff3ffefag15/8ff0g14/8ff8ff",
  "9fb3ffffa3fffffbff8fe9ffbfbbg11/9ffffffff8fa0ff9ff3ffbffbg14/cfa9g14/eff8g11/dg16/bbff",
  "ffafff8ff9ff9ff9g23/cff9fbfffbfbg10/efeg21/efeg15/efafffbfbg10/afffff2ffffbfbg27/afbff",
  "fffbg11/efffff6g14/dg17/9ffeg50/dfffffbffeg10/7dffffffffcf61g28/bfff8ef9ffff31ffffabff",
  "ffabffef29ffbf79ffffffff9f7fffffffff8e25fffe7g370/b33fffbfffffff7g40/77g16/7fffbb77fff",
  "fffffbb7bg14/bb33g17/7ffffb7g17/7g22/b7fffbf7g10/3g28/b3ffffbbg11/b1g10/b9g32/9ff1ff9f",
  "b1ffffb9ffffffffdffdffdff5ffffffff9ffdffffffff9ff1g15/bf9fffafaffdffdg14/defcg11/9ffbe",
  "faffdffdfffbfbfffffdffbffbffbbf9fffffffffbg10/bafaff9affffbbg133/ag20/affag11/9fffffff",
  "fbfbfffffbffffffbg20/bffdg11/dffbebbg10/33fffffag23/cg10/bbg10/bfffffeg11/29ffff3g12/b",
  "g10/23ffff32ffffbbg16/aag14/eag36/bbg23/bffffffffefeag10/bbfffff9fffbfbfffff9g15/bf9g1",
  "4/bffbffdffdg11/9ffdffdfffbbbffffffff9bf9g15/bfbffbbg11/bffffdg48/bg10/9fffff9bg10/9bg",
  "10/9bg19/3fffef2ffeffag17/6g14/cff6fffffffffafffffffbffeffbff9bg10/bbfbfffffffffef6ff9",
  "ff2g131/3ffffffffefeeg14/8ff2g11/3ff8fffff9ffbg14/efefff9f33g20/8fa2fffffeg11/1fffff7f",
  "fff31g29/5fffff1ffff75g11/bffff39ffff7g30/3fffffbfffff1fffff2fffff2g17/0g11/1g17/3ffff",
  "f9g11/1g23/bg15/bf9fffafbffffe9g14/aafag27/aeg11/efffdbf9g20/aef8g15/b7fffffffffdfe9g1",
  "5/afbg14/bg13/e5fffff9ffdff9ffbbfbg20/9affff9a73fffbfbg16/6cg14/bff8g10/b9fffffbffff39",
  "g14/bfa9ffff3bg10/7bg17/ag246/"]

/-- Packed bitset 52 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask52 : Nat := sunMask% [
  "ffff7g46/eg42/7g156/7ffeg17/cffcg17/effdff7ffffefffffffffcfeg18/dg10/e6g29/dg17/cg328/",
  "7fffffffffef7g34/effffff7fffffefffffefffefeg15/df7fffffffffde6g528/7g23/7g65/5g11/dg35",
  "/5ffdff5fffffdffffffffdg17/dg11/dff5g347/dg28/77fffffeg23/eg28/eg11/eg29/67g29/eg14/eg",
  "74/eg29/dg53/dg20/dg41/dg59/dg17/dg11/dg24/ef6ffeffeg17/6g17/7g20/eg30/efeg137/7g11/eg",
  "14/dff6g20/dg47/dff6g17/5fffff7ffff75g29/7fffff5fffff5g65/5fffff6fffff6g17/4g11/7g23/d",
  "g57/efffffffdg58/eg28/eg18/7fffffffffdffdg46/edfffffdffdg29/deg374/"]

/-- Packed bitset 53 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask53 : Nat := sunMask% [
  "fffffffffbg36/bg11/bfffffbfffffbg10/bbg10/bg151/7fffff7ffffeg15/dff4g17/eg11/7ffffffff",
  "dg20/dg10/e4fffff7g20/dg20/8g29/bg14/9ff9g26/dg66/bg12/bfffff3ffffbfbg35/bg125/dffffff",
  "ffdff9g41/dffffbbffffbbffffbfffbff9g22/bg377/7ffffbg66/7g15/bb7g17/7g18/7fffff7g40/bg1",
  "7/3g48/1g10/b9g35/9ffdffdffffb9ffffffffdfffffdff5ffffffff9g11/9ff1g263/ag20/effag28/bg",
  "59/3bfffffag23/cg10/bbg10/bfffffeg11/3fffff3g12/bg10/23ffff7fffffbbg16/aag52/bbg34/eag",
  "141/bffffdg48/bg10/9fffffbbg10/9g11/dg260/3g11/eg14/bff3g11/3ffafffffbffbg20/bf3bg20/b",
  "ff2g17/9fffff7ffff31g29/5fffff9fffffdg22/7g42/1fffff2fffff2g17/8g11/1g17/3fffff9g11/1g",
  "39/bfdfffbfbfffff9g14/affag27/aeg15/dbf9g20/bff8g16/7g11/ebg32/bg13/e7fffffbffffffffbf",
  "fbg20/bg50/cg11/dg11/dg22/7g11/7g265/"]

/-- Packed bitset 54 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask54 : Nat := sunMask% [
  "ffff7g59/eg29/7g150/7fffff7g20/cff4g17/cg10/e7ffffffffdg20/dffffffffdfe4g26/dfedg17/cg",
  "38/dg176/efffff6g35/eg80/dg36/eg40/dg542/7g29/7g59/5g11/dg35/dffdffdfffffdg26/dg11/dff",
  "5g263/eg20/eg62/dg11/dg16/77fffffeg23/cg28/eg41/67g28/eeg14/eg74/eg146/dg77/dg11/dg24/",
  "efeg23/eg71/eg137/7g10/eeg14/dff7g11/7ffffffffdg47/dff6g17/dfffff7ffff75g29/7fffffdfff",
  "ffdg65/5fffff6g23/4g11/7g17/7g71/dg14/effeg88/7g60/7g89/dg23/dg300/"]

/-- Packed bitset 55 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask55 : Nat := sunMask% [
  "ffff7ffffbg36/bffffeffffffbfffffbfffffbg10/bg11/b7g156/7ffefbg15/8ffcg14/effeffdffffff",
  "ff7ffffffff9g20/dg10/acffbff7g20/dg20/cg11/dg35/dg23/cffbfffffbg14/eg23/eg17/efffbg12/",
  "afffff3ffffbg29/bg192/afffffafffffbg27/cfag376/b3ffffbg66/7g15/bb7g15/bb3g24/7g17/7g22",
  "/bg17/3g34/bbg12/5g11/dg35/5ff9ffdfffffdffffffffdffffffffdffffffff9ffdffffffff9ffdg17/",
  "dfffffefffffdg14/dffcg11/dfffffeffdffdg11/dffbffffffffdg23/effbfffffbg134/eg35/dffffff",
  "ffbfffffffbg45/bfbg11/3ffffffeg23/cg10/bg11/bfffffeg11/3g29/afffff3fffffbg17/beg52/bg3",
  "3/effeg146/dg59/9ffffffbg10/9bg10/9g24/ef6ffeg20/6g14/cff7g27/bg10/bbg13/effbff7g140/e",
  "g17/ag17/ag53/eg20/5fffff7g35/5fffff5fffffdg65/5fffff6fffff6g17/cg11/5g17/7fffffdg11/d",
  "g39/bfdfffag22/affeg45/bfdg20/affcg16/7fffffffffdffdg32/bg13/e5fffffdffdg35/bf77g22/7g",
  "18/cg10/bdg10/bdg16/bg283/"]

/-- Packed bitset 56 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask56 : Nat := sunMask% [
  "ffff7ffff7g41/effff666fffff6ffff67g21/6f6g145/dfffffeffff7efeg15/df5fe4g17/c5f4fe6ffff",
  "e75ffffdcfcfeg21/4ff7ffffeeg24/cfffeg13/cffffcg12/dfffffffffeeg10/efeg21/eg25/dfff7fff",
  "ffffdf5g15/df5f77g18/dfd7ffffff7fffff7fdfdg24/7g20/5g10/e4fdg15/df5g15/effffc5ffffcfff",
  "ffdffffffeg25/7ff7ffdffdg16/7fffffffff4f6g27/7ffffffeffff4f6fffffeffff66fffefeg15/4f6f",
  "ff46efffde6g373/7g13/7f7g25/7f7fff7fffffff7fffffff7g27/7g39/5g29/dg11/5ffff7g65/5g42/5",
  "ffff57f5ff5fffffdg26/5fffff5fffffdff5g257/dg24/eg23/dfeefdg32/effffffeg24/77fffff6g18/",
  "cfff7cffffff7fffff4fffffffff7fffff6fffffffeg22/7fffff7fffff5g28/6g15/7f6fffffffff7ff7f",
  "ffeg12/77ffff7fffffeg15/6ff7fff7f7fffff6g17/d7ffff75fff7g27/7ff7fff7f75fd775ffffffdfff",
  "fddfdg17/dffdff5g147/eff6f6ffeg15/ef7ff6g12/effff7g15/6efefeg23/c7f6fff6f6g132/5ffff7f",
  "fffffdfdfeg13/df5ff6g20/5f6efffff7g28/e7ff5ffeffdfe6g17/7fffff7ff7f7g27/7ffffff7f7ff7f",
  "77g14/dg17/dfffff77f7ffdf77g12/5ffff56ffff64g22/4ffffff5ffff74ff7ff5ff7f5fffff74ff7fdg",
  "27/7f6g24/efffffdg35/cffffcg12/cfffffcfffeg28/eg14/7fff7fffffffffdg33/7ffff7g12/dffffd",
  "g29/7ffd7g14/7fffff7fffffeg19/7f7fffffffff7g21/efffffeg176/7ffdfdg27/5f7fffffffff5f57f",
  "5ffffff5ff77fffdg23/77f7fff77dg12/"]

/-- Packed bitset 57 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask57 : Nat := sunMask% [
  "g57/eg11/7g22/7g153/effff7efeg15/dfdffcg17/cffcffeg41/7fffffeg24/cg17/cffffcg36/eg61/5",
  "g15/dfdg21/dfdg17/dg24/7g20/7g11/4fdg15/dfdg15/effffddffffdg12/eg28/7fffffdg26/4g29/7g",
  "29/eg17/4fffffeg381/7g13/7g27/7f7g47/7g39/5g29/dg11/dg157/7fffff7g291/eg25/eg93/cffffc",
  "ffffff7fffffcg23/eg34/dg56/7ff7g51/7f7fffff6g18/7g40/7g198/eff7f6ffeg15/effff7g12/efff",
  "f7g15/7ffefeg23/c7f6g138/7ffff7ffffffdfdg15/dfdff6g20/dffeg47/6g17/7fffff7ff7g29/7ffff",
  "ffff7g38/dg27/7ffff7effffe4g22/4ffffff5ffff7cfffffdffffdffffff6g293/7g11/eg31/7g21/eff",
  "fffeg176/7ffdfdg27/5g11/dffffdfffffffff7ffffdg23/77f7fffffdg12/"]

/-- Packed bitset 58 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask58 : Nat := sunMask% [
  "ffff7g59/efffff7g23/6g177/dfe4g17/cffdfffffffe7ffffffffdg31/eeg24/cfffeg13/cffffcg58/e",
  "g39/dg15/dfdg21/dfdg13/7fdfdg56/e4g35/effffeg70/7fffffffffdf7g34/effffff7g11/7g21/cf7g",
  "11/7g373/7g47/7g83/5g29/dg11/5ffff7g65/7g42/5ffffdffdff5fffffdg26/dg11/dg285/eg61/eg31",
  "/77g24/cffffcg12/cg15/eg42/7g28/6g17/eg12/7g22/7g21/eg14/6g261/efeg23/eg71/eg137/7ffff",
  "ffdfffeg13/dfdff6g20/dg37/efffffffffdfe6g17/7fffff7g108/7ffff76ffff65g22/4ffffff5ffff7",
  "ffffff5g10/7g60/efffffdg35/cffffcg12/efffffdg167/7fffff7fffffeg53/eg215/5g11/5ffff5g10",
  "/7g35/7dg12/"]

/-- Packed bitset 59 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask59 : Nat := sunMask% [
  "g69/77g21/ef7g157/eg17/dffff4g17/cffdg44/7fffffeg24/cg17/cffffcg12/dg23/eg59/dfdg15/df",
  "dff7g18/dfd7g12/7fdfdg57/4g17/dg17/effffe5g17/eg61/df7g53/7g21/df7g11/7g505/5g29/dg11/",
  "dg113/7g341/eg119/cffffcg12/cg23/eg34/5g59/7g53/7fffff6g59/7fffffffff777g186/eg23/eg17",
  "/eg23/efeg23/cffeg150/dfdg17/dff6g20/dg47/dff6g23/7g89/7g24/6ffffe4g22/4ffffff5ffff7ff",
  "ffff5ff7ffffffff7g34/6g270/eg53/efffffeg176/7ffdfdg27/5g11/5fd7f5ffffff7ff77fffdg26/7f",
  "fff7dg12/"]

/-- Packed bitset 60 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask60 : Nat := sunMask% [
  "ffff7ffff7g59/6g24/7g156/7ffeg17/dff4g17/cffdfffffffefffffffffefeg29/eeg47/cg88/7g129/",
  "dg17/dg91/7fffffffffef7g47/efffffffffefeg15/df7g10/e6g618/7g47/5ffdffdfffffdg26/dg14/5",
  "g376/77fffff6g23/eg28/eg42/7g59/7g28/eg30/6g23/7ffff7g30/7g11/dg11/dg177/6f6ffeg20/7g1",
  "7/7g15/6ffffeg30/efeg137/7ffffffffdg17/dff6g20/dg49/e6g17/7fffff7ffff7g36/7g20/dg50/7f",
  "ffffeg23/4g11/7g23/dg648/"]

/-- Packed bitset 61 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask61 : Nat := sunMask% [
  "fffe76g37/5ffb7fefag15/6fabffffffffcfafffffa3ef5fb7ffffafefffaf6g136/aeffffffffef3g15/",
  "8ffcfffffff7ff37f78ff4g17/dff8f6ffffffefffffffd9ffdfd8ffeffaf26f7bff7g23/5g17/4g11/5fe",
  "g17/eg11/efffcfefffcfffff7g11/4g16/eeg10/bg16/efeg15/ef6g15/eafffff6ffffafefffa2efffb7",
  "ffffeeefffffffffbf7g130/6ffffffffcef7g27/bf3ff68g16/7ffaff7af2ffdffffffef6ffd9ffffc8fe",
  "ffd8f2ff7ff7g368/7fb3ffffffffddf7g26/5bfbff7g24/9f3ffffbfff5bb3ff7bb7ffddfffffbbbff7bb",
  "3ffffffff7ff75fffffffdfff5g13/7fff7fffffffdffbg26/7ff3ffffffffdfffdfffbfffdfbfffffb3ff",
  "ffbbg12/5fffffffdfffdg32/9ff5g20/dffffffffdfffffdfd9ff5fddffffd9ff5ffbff7fffffffefbfcg",
  "11/cg13/7defcffffffffbffdf6bafeg13/4fafdf6befffefafeffbafcf7fbfffd9bffffbafef7bg13/75f",
  "fffffffdff7g14/bff7ffffffffbf7fff9bf5g20/9fbffffbffffbb3dff9bffffdfffffbff5ffbg52/dbfb",
  "dg19/dfeedg16/effdbffdfdeeeeffffffffbfbffffffff6ff2eg29/efffffff7ff3ff7fffeg22/2ffefff",
  "ff6ff7eg16/2ef7ff7g23/beg14/eeg12/bg20/effaffefefffefefefffeeefffbfffefbfffeeffeg15/b3",
  "fffffffffeffdg28/75ff8af5g15/afdffcf7ffffafffffa3dff9bffffcaffffba37fffb37fffffff7fbg1",
  "0/dg16/7dffdfffffff5fffff79bfdg13/dfbffff9ffffffbfdfdbbfff5dbfdffdfffff9bfdf7g11/6faef",
  "fffffffceffeg13/7eff6fffffffdffffffcff6g13/cfaeff6ef7ffcfafff6aeeeffbbf7fc8beefe8afef7",
  "fff7g10/acfffffffdff77g17/4g17/5g13/cffedg13/dff3ffffffffeffeefcff64fffff7fffffff7g11/",
  "ddg16/79g10/5bffff79g22/7fffffdfffff5ff2ffffffffd9ffffd9faff7ff7g12/5g10/35g14/bffdfff",
  "ffff7ff75f7dff5g17/df79f3ffffffdf7bf3dffffffffdfffff9ffff7bff7fffffffffaf4fffffffcfff6",
  "g15/ef4g11/7fefag17/afffffffffcfafcfefafeg13/efaf7fffbf7fffffffefaecg11/7g13/7aef6g10/",
  "77f6fag15/6feeff7fe6ffefafcfffa6cffffffffdbffffbb7dg13/efa65ffffffffdffdg31/6bag15/4fa",
  "edf79e7ffffafffdbbfdf5db75fd9feg32/ddf7cg14/bffcfffffff5bf3df6fffcg13/6ffeffe9faffefff",
  "cg13/cdfeefc9fadf7bf7g247/"]

/-- Packed bitset 62 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask62 : Nat := sunMask% [
  "fffeg39/7g23/6fbg21/5g13/eg138/bg27/9ffcg10/b7g23/dffafeg14/dfffdff8fffffffe6ffbff7g41",
  "/4g31/eg17/efffffffff7g11/eg28/bg18/eg17/7g22/6g11/efffff7fffffeg10/bg132/7g39/bfffffc",
  "g19/bff7af2g11/6ffddfffff9feffdff6g387/df7g26/7ffbg27/9f3g11/3ff7ffffffdg13/7g38/7fff7",
  "g37/7g11/dg11/dg13/bg58/dff7g20/dg16/ddff5fddffffdfff5ffbff7fffffffeg30/dg11/bffdg19/4",
  "fbfdf6beg22/9g10/7bg173/bffdg19/dfffdg16/effffffffdffefffffffffbfbffffffffeff3g41/bg29",
  "/2ffffffffeff7g17/6fffff7g23/bg29/bg20/efffffefeg47/bbg42/5ffdg18/bfdffdg13/bfffdfffff",
  "dffffffe77fffb3ffffffff7g12/dg16/7g11/7ffffffdg23/9g16/5dffdffdg24/ag27/7fff7g14/cff6g",
  "13/dfbfff7eg10/7ffeffffff7fdcfeffffefeg16/bg30/dg31/cfffdg13/dffbg11/efffffecg26/dg17/",
  "9g11/bfffffdg37/6ffffffffddfffffffefffff7g39/bg10/7fffdffdff7g17/dff9fbffffffff7g37/ag",
  "31/cg11/7g21/bg41/bf7g127/eff7g62/6fbffffff7ffffffffdfffff5fff7fdffeg51/bg11/bfbg20/6f",
  "ffffe9fag21/dfeffeffefffbg249/"]

/-- Packed bitset 63 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask63 : Nat := sunMask% [
  "fffe7g41/bffffeg18/bg10/ag11/b7g149/bfffffffffefbg15/8ffcg14/effeg20/8feffffffeg11/dg1",
  "0/aeffbff7g41/cg11/dg35/cfffffeg17/cg47/eg15/efeg16/afffff6ffffafeg27/bg178/8g23/efeg1",
  "5/9g11/cfag376/b3fffffffffdg31/bg27/df7ffffbffffbfffffbb7g15/bb3g24/7g17/7g40/3g12/dg1",
  "5/bfffffbbg24/dg35/5g20/dffffffffdffffffff9ffdffffffff9ffdffbg26/dg14/dg14/dffbffeg17/",
  "dffbffffffffefffffcg17/effbg176/dg23/dg38/bfbg11/3g41/bg29/2g29/afffff7g23/beg52/ag99/",
  "bg23/dffffffbg10/9bg17/bg22/dg17/dg17/9g23/9ffffffbg10/dbg10/dbg17/bg10/eg20/7g14/cff7",
  "g20/effffffaffffafffffbbg11/afffffff7g10/bg30/eg34/eg35/eeg44/bg17/bg55/eg45/bg14/dffd",
  "ff5g22/3g12/dg47/6g17/cg11/7g35/dfffffeg33/ag28/affeg40/effffbfdfffffcg14/bffdg16/7fff",
  "ffffffdffdg32/bg20/dffdg11/bffdffdffdg56/bffcg10/bdfffffcg16/efffbfbffffffcg20/bfbfffb",
  "g249/"]

/-- Packed bitset 64 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask64 : Nat := sunMask% [
  "fffeg65/eg175/effffffffeg17/dffcg17/cg20/efeg18/dg10/e6fffff7g41/cg53/eg17/eg17/eg29/e",
  "g17/7g15/eefffff6g12/eg154/7fffffffffef7g53/efffef6g15/dg11/df6g389/7g59/7g35/7g42/7g4",
  "0/7g12/dg16/7g18/5g47/5g20/dg14/dffdffdffffffffdff5g17/dg26/dg14/dg21/efdg17/dg219/efd",
  "g52/7eg29/eg40/6g29/6fffff7g114/eg83/dffdg14/dffdg41/dg59/dg17/dg11/dg29/eg20/7g17/7g1",
  "5/effffeg11/effeg15/efeg164/dg71/dfefffff7g12/5g10/7g30/dfffff5g20/dg14/dg14/dffffffff",
  "7g11/4g29/4g11/7g41/eg154/7g64/eedg64/7g53/efffffeg283/"]

/-- Packed bitset 65 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask65 : Nat := sunMask% [
  "g51/bg29/bfffffbg156/bg27/8ffcg14/eg20/dff8feffffffeffffffffdffdffffffffefeeffbff7g23/",
  "7g17/4g47/cfffffcg65/eg15/eg18/bfffff6ffffafffffb6fffff7g16/bg132/7g41/7fffag23/af2g27",
  "/efeg419/bg29/3g11/7fffff7g16/b3g24/7g17/7g40/3g12/dg21/bbg24/dg56/dffffffffdfffffdffd",
  "ff5ffffffffdffdffbff7g23/cg14/dg14/dg23/dffbffffffffeffbffcg20/bg13/7g27/bg13/7fff9bg2",
  "2/bfbffffbfffffb7dffdg14/dffbg55/bdg23/dg38/bfbg11/3g41/3g29/2g11/7g17/efffff7g23/bg58",
  "/efffffeffffffeg81/aag22/ef7ffffafffffbffffdg12/efffffb3g10/bg28/dg17/dbg22/9ffffffbff",
  "fffbg35/bg31/7g14/cg23/effffffaffffaffffffff7ffffffffceg18/bg11/77g17/5g35/dg35/dfffff",
  "7g38/bg17/bg37/6g17/efffff7g39/bg13/7dffdg20/dff9f3ffffffdffff7dg14/dg32/6g17/cg11/7g3",
  "5/dfffffeg33/bg13/7g33/bg24/7ffffbfdfffb7dg17/dg29/dg32/bg23/dg11/bffdffdff7g70/bg27/9",
  "fbg27/dfffffbf7g247/"]

/-- Packed bitset 66 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask66 : Nat := sunMask% [
  "g122/5f15ffffff3ff515ffffff7f555f2f6f263f511fffffff2f40ff2f40f4ff64446f4ff4ff46842f400",
  "dg12/afcdccfffbdd2f4406ff444ffa6266g19/c644ffa6fe6ff51dff8f04cf8484fff4f56f84144fa4fd4",
  "ff44c4f8414cf86044f8415fff4144f9d9ddf848f6g19/3f5f5fffffffcefdff26f96ff751fa0f01621e09",
  "f2ff094f4e014666fd4f064b420601e38e4142061f72c6514fbfbffa060f6bf6034f84004ffffff77f755f",
  "fffff74444f324f443f511ff4f4f43f400f7f4454314044334f94ffffff31600d30c00430410fbcc98cf9f",
  "9dd305006bf5004g121/8f204ffffffbff737ffffffecf44fa8ff04bff11fb8f014a8f0ffafff14ecff44a",
  "fffd4a8ff84a8f40cfcf004f9f115aff104f9f9ddfef646aff004g120/79f33g20/dfcef30ff6f3ff1bfa0",
  "f82f24f02f2ff23f20f4af66ffff31f5ff21f02f64f46f61f9af6cf12ffdffff28ff2faff03g133/b7f5fd",
  "fffffffdfdffb1ff1dfff11fb5f51db1f91ffff51db1f11dffffffb1ff9db1f11db7f33fb1f11df5f13dff",
  "ffffb1f13fbff11ff84004fffffff3f557ffffffffcccfff6f26ff511ff0f006f0500fff4014fffffff24f",
  "fff04484f2622ef0c80cf8e98df451fff9dddff840f6ff4404g12/33f515fffffffdddff315f153f511fb1",
  "f1153151ff3f51153f5315ffffff31559533733ff1511531d115355117f9d9dd7555d7ff515d78ff84ffff",
  "ff33ff15ffffff6cff4f28ff443fff3fb9ff1530ff0f2ffff464fff4ffffff22ffa76fff0c22ff0420ff05",
  "26ff44ffffdda0ff0fbfff0478f005ffffff3bf515ffffff74444f326f27bf59ffb0f005ffffffff401532",
  "4025ffffff36e7a7b0400d304005344125fffffffbfbff3840ffbf40c57d46f4ffffff77f755ffffff7557",
  "dfffffff7f575fefff4465464f6f4654f55f55674fd4f546c4e55f7c65474c6547456f6766fdffdd654647",
  "eff6447a43a4ffffffb3f595ffffff6f45cf225f84bfdf9ff3f3ae23418f2f41d4a263a6224fb4224584aa",
  "c98c26418422c185264184fbd9fd6e57c6efc5c4f8fc8cffffffbbfd9dfffffffcdccfbfcf8cbfdd9fffff",
  "ffb9dd9fbfcc9cb8cc9cbacf9effcfaeb8ce8cfffffff8cd8dbccdacffffffb8ccaeffddbf7c7466ffffff",
  "bbffdfffffff6c444f204f4e3f517faaf8cf22f26f2f40d62048ffaf4fd66464ce20504e66464622f14725",
  "41f6fbfbff20c446ef404678400fffffff37f51g13/204f0f7f555fa8f88c20400f2f401faf4084ffffff2",
  "0568420400f22622e236f272f4104f9d9dd644f46afc00c784015ffffff3ff737ffffff66445f344f153f7",
  "11fa0f49722401f2f4015f04815224f9f30469520421f226237204f557f4755f9d9fdaac99fef4455ff4f0",
  "fffffffb3ff1fffffffe44f4fa04f0fff5f5fa0ff4fe04fffaf4f1ff04f0fa24f9fa14f8fa04f0fa04f8fe",
  "4cf4fa44f0ff9ffdfffffffef4f5f7f73bfffffff33f5bfffffff7555df315fdffffffff1f99f31519f7f5",
  "1df31f19f335fff3555fff373bff1519f3b7fbf3f51bffbfbff31599fff519f7c4446ffffff73ff37fffff",
  "fecccdfe8cf8e7f511fe2ff06604f8fefc89e606406626ff66044867f42fe704ff6ff5107e44306f9d9dff",
  "fffffef44877f5204ffffff33f7f7ffffff64f74ff8df8cffffffa2f30420520f2f5f14205a24a35f94315",
  "7956f522c205a042053052653f4fbfbff62d20faf7326f9fdbfffffff7ff535ffffff7d7d5ff97f15fff99",
  "ff9f1157d731fffffff797115fbff9d79759579711d7979157df11f7d7515fbf9ddf9f9bfff793778f184f",
  "fffff3ff595ffffff64f5dff0ff843ff19fb0f18420f18f2ff3b620f18462ff94b1f59522f3ae20f18420f",
  "1872ff984f9f9ff30ffc6aff98c7c4dc6g18/644d6f224f06ffffffaff98e20490f2ff9362ff906224f963",
  "15db732490e304907204907644d46f9d9df315917af49f6795115ffffffb3f5f5ffffff7d55df315f15fff",
  "fffb1f19575555fffffff315135f35ff571559577777f715115b9df9d75555dfddddd3151f7ff5117f8e8f",
  "efffffffbfdg10/ddfffccffcffd9fff8fcfcf8c8ffffeafef8c8fcfffffff8ccfcf8cffcf8c8fcf8d9fdf",
  "ed9fcfff9fdf8c8ffffeaff"]

/-- Packed bitset 67 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask67 : Nat := sunMask% [
  "g122/5f15ffffff3ff515ffffff7f555f2f6f263f511fffffff2f40ff2f40f4ff44446f4fd4ff44842f400",
  "dg12/afc98cffd9dd2f4006ff444ffa6266g19/c444ffa6f66ff515ff8f044f8404fff4f54f84144fa4fd4",
  "ff44c4f8414cf84044f8415fff4144f9d9ddf840f6g18/33f5f5fffffffcefdff06f14ff711fa0f0142060",
  "1f2ff014f06014666fd4f0649420601c2060142061f5246114fbfbff2060f6af6014f84004ffffff77f555",
  "ffffff74444f304f043f511ff4f4f43f400f7f4454304004334f94ffffff31400d30400430410fbcc98cf9",
  "d9dd305006bf5004g121/8f004ffffffbff737ffffffecf44fa8ff04bff11fa8f014a8f0ffafff14ecff44",
  "afff94a8ff84a8f00cf8f004f9f115aff104f9f9ddecf446aff004g120/79f13g20/cfcef20ff2f3ff13fa",
  "0f02f20f02f2ff03f20f02f66ffff31f5bf21f02f64f46f21f12f24f12ffdfdff20ff2faff03g133/b3f5f",
  "dfffffffdfdffb1ff1dbff11fb1f11db1f11ffff11db1f11dffffffb1ff9db1f11db3f33fb1f11db5f11df",
  "fffffb1f11fbff11ff84004fffffff3f515ffffffffcccfff6f26ff511ff0f004f0500fff4014fffffff24",
  "ffff04484f2622ef04004f8c98df451fff9d9dff040f6ff4004g12/33f515fffffffddddf315f153f511fb",
  "1f1153151ff3f51153f5115ffffff31559533733ff15115315115355115f9d9dd755557ff511578ff04fff",
  "fff33ff15ffffff64ff4f20ff043fff1fb1ff1520ff0f2ffff464fff4ffffff22ffa72fff0c20ff0420ff0",
  "524ff04ffffdd20ff0fafff0478f005ffffff33f515ffffff74444f326f273f51ffb0f005ffffffff40153",
  "04005ffffff3267a730400d304005304105fffffffbfbff3040f7bf40057d46f4ffffff77f755ffffff755",
  "75fffffff7f575fefff4465464f6f4654f55f55674fd4f546c4655f5c6547446547456f6766fdffdd65464",
  "7eff6447a4184ffffff33f595ffffff6f45cf225f84bfdf9ff2f3a622418f2f41942263a6224f94224584a",
  "ac98c224184224185264184fbd9fd6655c6ef45c4f8fc8cffffffbbfd9dfffffffcdccfbfcf8cbfdd9ffff",
  "fffb9dd9fbfcc9cb8cc9cbacf9cbfcf8cb8cc8cffffffb8cd8dbccd8cffffffb8cc8effdd9f7c5446fffff",
  "fbbfddfffffff64444f204f463f515fa8f8cf22f26f2f40562040ff2f4fd66444c620504e64444620f1472",
  "541f6fbfbff204046af404678400fffffff33f51g13/204f0f7f555fa8f88c20400f2f401f2f4004ffffff",
  "20548420400f226226236f272f4104f9d9dd644f46af4004784015ffffff3ff737ffffff64445f204f153f",
  "511fa0f01520401f2f4015f04015224f9f20449520401d226237204f156f4555f9d9fda8c99fef4455ff4f",
  "0fffffffb3ff1fffffffe44f4fa04f0fff5f5fa0ff0fa04fffaf4f1ff04f0fa24f9fa14f8fa04f0fa04f0f",
  "e44f4fa44f0ff9dfdfffffffef4f5f7b73bfffffff33f59fffffff7555df315f9ffffffff1f19f31519f3f",
  "519f31f19f335fff31559ff373bff1519f337fbf3f519ffbfbff31519fff519f7c4446ffffff73ff17ffff",
  "ffecccdfe8cf8e7f511fe0ff06604f0fefc89e604006624ff66044866f40fe604ff6ff5107644106f9d9df",
  "ffffffef40077f5204ffffff33f7f5ffffff64f74ff8df8cffffffa0f30420520f2f5f14205204235f9431",
  "57952f520c2052042053052453f4fbfbff20520faf7326f9f99dffffff7bf515ffffff7d755f797f15fff9",
  "9ff9f11579711fffffff797115fbff9d79759579711d79711579f11f7d7115f9f9ddf9f99fff711578f184",
  "ffffff3ff595ffffff64f5dff0ff843ff19fa0f18420f18f2ff3b620f18422ff9431f59522f3ae20f18420",
  "f1852ff184f9f9ff20ff86aff98c7c4d46g18/644d4f204f06ffffffaff98e20490f2ff9162ff906224f96",
  "315d9720490e204907204907644d46f9d9df315917af49f6795115ffffff33f5f5ffffff75555f315f15ff",
  "ffffb1f11575555fffffff315115f35ff531559577777f315115b9df9d755555fddddd3151f7ff5115f8c8",
  "fcfffffffbfdfdffffffffddfffccffcffd9fff8f8fcf8c8ffffeafef8c8fcfffffff8ccfcf8cffcf8c8fc",
  "f8d9fdfcd9fcffd9fdf8c8ffffeaff"]

/-- Packed bitset 68 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask68 : Nat := sunMask% [
  "g124/bg27/efafffff7g21/efefff6fffffffeg33/7fffff6f6ffbfbg22/777ffffff7fffffffff3fffffb",
  "fffffffffbfbfffffff7fff7f7fb737ffffbg22/7bf7g21/7g19/7fffffffff6f7fff2fffffffefffeffff",
  "fff6fffef6fff2fefffefeg21/2f7fffff6fbfbaffffffff7ff7fffffffff7e6ffbffefffff7ff7f6fffff",
  "3bffffffefffaeff37fbffffffffbf22ffffefef7776g18/effffeeg121/affag23/effeffe7ffffbffaff",
  "f7g10/bg17/e6fffffffefffffffff7g13/efff6ffffe7g121/bfbg27/3ff7ffffffff3fbfffffbbfffffb",
  "ffbffbff7g11/bf33ffffffff7g26/3g152/3ff3g16/b3fffffbffffbbg11/bffbf33ffffbfff7f77g16/3",
  "3fffff3g134/3f7g15/3g11/bf3f7fffbg11/bg11/7f7fb7bfffbfbfff7f7g15/777ffff7ffffaffafffff",
  "fff3g17/effe7ffffbffffff7g11/eg17/7ffffaffafffff6ffe7g13/6ffffffffa6feg11/bg11/6efeff6",
  "ef6ffffffff2g17/befag11/affe6f2ffefffff66f6g14/a7fffffffeg16/77g23/7g18/efffffff7g12/7",
  "f7fffeffef77777g22/6g16/7g10/6fffffffbg10/3g16/ebbfff6fffffffbffffbbfffefffffeg17/77ff",
  "fffffffeg60/eeffffeffeffffeefeeffefffffffeffeg14/efefefffffffeff7g20/e666ffeefefffff7f",
  "fffefffff26g15/6ffefff6eefe7a6efeeefffeffeg14/6fe7fffefeffbfbg11/7g15/3g11/bfbfffffbg1",
  "1/bg11/7f6fbf3fffffffff7fff7g23/eg16/7ffffffff77f7g11/bg23/bffb7fbfffffbffbff3ffbfffff",
  "f7ff7g13/bffffff7f77ffff2ffffffff3ff7ffffffffeefeff2ef2ffffffff2g17/befbff66fffffffaff",
  "ffffffaeffff6ff6g400/7g12/7fffff77fffffffff7fffff37g22/7g17/77g16/bffffff7ffag23/6f7ff",
  "f2g11/6f3f7fffbg15/2fff6fff7f7fffffffafbfeg29/eg25/66ffff2ffb7g31/26fb6fffff7faffbefbf",
  "ffff67ff7g13/37fb7ff7ff7g240/"]

/-- Packed bitset 69 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask69 : Nat := sunMask% [
  "g154/ag33/6g52/bg43/3fffffbg19/7fffffffffbg29/bg23/7g19/7fffffffff6fffff2g19/7fffff7g3",
  "3/3g12/eg11/7g17/efffff7ff7f6fffff7g15/77g12/66fffffffff777g23/eg125/ag26/effe7ffffbff",
  "bfff7g29/7g17/7g17/7g127/bfbg27/bff7ffffffff7fffffffbbg14/7g11/bf77ffffffff7g26/bg152/",
  "3ffbg16/bbg28/3g11/7g17/3bfffffbg136/7g15/bg13/3f7fffbg41/7g27/ag29/efff7g11/7g29/7g13",
  "/7fff7g13/7g11/eg29/6ff6ffffffff2g35/effeffffffff77f7g14/bffffffffeg16/77g63/7f7ffffff",
  "ff77777g22/6g35/bg10/3g22/6g12/bg29/7g129/eff7g26/effefffff7ffffefffffa6g26/efa6g35/ef",
  "fbfbg11/7g15/7g11/bfbfffffbg25/7g13/7fff7g40/7g50/bffbffffffffbff7fffffffff7ff7g13/bff",
  "ffff7f7fffffag11/7g14/2ff2ffffffff2g23/66g22/7ff7g400/7g18/77fffffffff7fffffb7g40/7g17",
  "/bffffff7g481/"]

/-- Packed bitset 70 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask70 : Nat := sunMask% [
  "g152/eg35/6g77/7f7ffffff7g77/7g41/7fffffffffef7g23/efffff6fffffffffefeg21/bf7fffff6fff",
  "bag23/6fffffeg10/effffffbg17/bg16/efeg28/eeg124/ag23/eg18/7g29/7g35/7fffff7g123/bg30/7",
  "g10/bffffffbg65/bg155/3g17/3g58/bffffff3g168/7g29/7g46/eg29/e7g41/7g41/6g136/7g72/eg28",
  "/6g27/6fffffffbg10/bg22/6g175/7g21/6e6fffffeg10/effffff6g15/6ffefffffefffffffffeg28/ef",
  "effffbg41/bg31/6g41/eg16/7g11/7g41/bg53/2g11/7g11/efffff2g473/7fffff7g17/7g112/bf7g23/",
  "eg15/bfeg29/eg360/"]

/-- Packed bitset 71 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask71 : Nat := sunMask% [
  "g124/bg29/ag33/6g41/7fffff6f6ffbg43/7g31/7g32/7ff7g21/7g19/7fffffffff7fffff2g19/7fffff",
  "6fffffeg27/3fffffff6fbfbag11/7g17/effffffff7f7fffff3g15/7ffbffffffffbfaeg10/77g23/eeg1",
  "24/ag35/bffafff7g29/6g17/7g17/7ffffe7g391/3ff3g16/b7g26/bfbfffffbfffff77g16/33fffff3g1",
  "36/7g15/bg11/bf3f7fffbg25/7fffffffbfffffff7g15/777ffff7ffffag29/efff7g41/7g17/7g13/7ff",
  "fffffff6g31/7ff7ffffffff3g65/b7g24/77g50/7g24/7777g58/bg10/3g22/6g12/bg28/77g76/efffff",
  "fffefeeffeg37/eff7g26/effeg16/a6g24/efefaeeg25/7ff7fffffeffbfbg11/7g15/3g11/bfbfffffbg",
  "25/7fbfbg13/7g40/7g23/bg26/b7fbffffffffbfffffbfffffffff7g13/bffffff7f77ffffag11/7g14/2",
  "ff2ffffffff2g23/eeg16/bffffffff7g419/7g10/7fffff37g40/77g26/bg65/2fff7g13/bfbg31/eg31/",
  "2ffbg32/66g10/afffffbffffff7g16/37fbg247/"]

/-- Packed bitset 72 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask72 : Nat := sunMask% [
  "g152/efeg27/efefff7g52/bfbg41/3g15/bg18/777g52/7g29/6g35/eg29/2fffffffffbfbaffffffff7f",
  "f7g11/6fffffeg10/effffffbg10/aeff3g13/22g35/eg122/affag23/eg14/ag14/bg50/eg131/bfbg27/",
  "7ff7ffffffff3fbffffffbfffffbffbffbg16/73g35/bg152/7g49/7g29/7g141/7f7g15/7g13/7g65/7ff",
  "fffffffaffaffffffff7g17/effeg74/7ffffffffag14/bg29/3g17/bg47/bg25/77g63/7f7g35/6g27/6g",
  "18/3g16/ebbfff7g12/bbg28/7g117/eg11/eff7g20/ef66ffeffeg10/effffff6g28/a6g35/effbfbg11/",
  "7g15/7g11/bfbg17/bg72/7ffffffff77f7g35/bffbffbg11/3g26/bg14/2ffffffffbff7ffffffffeefef",
  "f6ef6ffffffff2g17/befbff6g427/7g12/7fffff7g10/7ffffff7g58/bffffff7g28/7fff6g11/6fbg21/",
  "6g412/"]

/-- Packed bitset 73 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask73 : Nat := sunMask% [
  "g137/dffffffffdffffffff7g14/efffffcffcfffff5fffffdg26/dffdffffffffdff7ffffffffefeg21/e",
  "feg21/efcfffffffffdfdffffffcg17/4ffcfdfffdfdfffffdg30/dg16/b7fffffffffa16ffe89fffffdcf",
  "fff15ffffdcg15/e94ffeff7fffd97fffffffff9f7ffe834fff80g23/5fffff5g10/efcfff88fffff5cfff",
  "95dffffdg16/89efff95ffffdddfffddfffff9ffff80cg123/e8g11/bg28/a9cg10/ddg11/cg15/89ffff9",
  "fdfff99ffffdfdg10/ag124/bg24/eg17/6ffff9eg40/deg22/bg156/1dg10/9dfff91fffff9dfff91dg21",
  "/bbg10/b3g10/9bffff91g147/dfffffdf55g10/7g17/77g23/7ffdd55ffdd77ffffffffddd7g10/ag11/d",
  "dg10/cfffff55g23/efffffdg22/94ffff45fffff5ffffddffffdfffff54ffff7g23/7g17/7dffffffffdf",
  "7fffff7dg23/5ffdffdg20/dff5ffceg42/ccg22/ddg34/ddffffdffffeceffebag11/9fffffffffcfcfff",
  "df9g10/bbfffedcfffdfdffffbbfffffbg16/ddfffc9ffffdd9fffddffffdfffffcdcffffccg11/9g11/cg",
  "30/dfffdfdffffdg21/edddg15/dbfffffbfffff6g21/ef4fffff5g10/ecffffa6fffcg13/dg16/edffff9",
  "4fffd9g10/dddfffef6ffff84g11/5g17/5g10/eeefff8g11/9dg22/efeffffeffff955g15/84cffdf9g21",
  "/dfdfffff9g11/9ffffddg10/bbfffff9g16/bbfffdfdfffdfddffddffffd99g11/0g11/1g11/4fffff1g1",
  "1/4g11/5g11/9g29/1g17/dg27/dg18/bg10/dg30/9g10/d9g10/d9ffffd9ffffcccg21/cfdfffdf9g11/9",
  "effffffffcffeg29/effffffffdb9g15/ec8g137/3g11/7fffff1g11/15ffff1g11/37ffffdg17/95ffff5",
  "ffffff7ffffdg16/d8g11/9dg28/a6ffffdg11/95g21/d9cffffcfffffd5g10/d7ffffffffcfdg27/dff7f",
  "ffffffffb9efffdffffff3eg10/9g16/b9fffc957ffdddfffdfdfffffffffc9g242/"]

/-- Packed bitset 74 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask74 : Nat := sunMask% [
  "g155/7g14/eg62/7g161/7fffffffffef7ffeffffffffefffff7fffffeg15/efeg21/bf7ffebf6fffaag23",
  "/7g16/effffffeffffffefffb7g22/afeg22/bfffff6eg124/ag41/bg467/3g11/bfffff3fffffbffffb3g",
  "22/bg23/bfffffb3g245/eg23/efffff77g23/eg29/eg28/76ffff7g59/7g58/eg42/eg71/eg233/bg11/6",
  "g21/ef6g16/eefffff7g34/eg28/efeffffb6g29/7g11/eg16/bg53/b6g47/bg23/bg40/bg12/2g11/7g11",
  "/6fffff3g11/6g23/bg94/bg41/bg23/bfffffbg28/eg19/bg42/eg26/eg139/7g11/7fffff3g11/37ffff",
  "3g11/3g210/7fffffffffbbg11/beg10/bg16/bg28/ebg242/"]

/-- Packed bitset 75 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask75 : Nat := sunMask% [
  "g137/dffffffffdg32/dfffffdfffffdg26/dffdffffffffdg71/dffffffffdg17/5ffffffffdfdfffffdg",
  "47/bg10/b9g11/ddffffbfffffddg17/dfffffffffd9g18/dfffb2g23/7fffff7g12/effffefffff7g28/b",
  "ffffff7g17/bfffff2eg124/8g40/bg12/dg34/bfffff99g413/1g11/9dffff9fffff9dfffbbg22/bg11/b",
  "3g10/9fffff91g147/dffffffff7g53/7fffff7g14/ddf7g10/ag11/ddg10/cfffffd5g23/efffffdg23/5",
  "fffff7fffff5ffffddffffdfffff54g28/7g17/7g18/dg23/5g76/ccg22/ddg46/ceg123/ecg23/cg30/dg",
  "183/d5g11/5g17/5g11/effffcg11/ddg34/dd5g15/d4g125/8g11/1g11/4fffff1g11/4g11/5g11/9g29/",
  "1g45/dg18/bg10/dg30/9g10/ddg11/9fffffbfffffccg21/dfdfffdfbg11/9fffffffffcffeg38/db9g16",
  "/d8g137/3g11/7fffff9g11/15ffff9g11/bg36/7g22/ag11/bg47/bg36/7g11/7g41/7g10/defffdfffff",
  "f7eg10/dg28/ddg16/dg242/"]

/-- Packed bitset 76 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask76 : Nat := sunMask% [
  "g137/dffffffffdffffffff7g14/effffffffdfffffdfffffdg26/dg11/dff7g10/eg23/eg23/effffffff",
  "fdffffffffcg17/5ffdfffffdg80/cg11/cg17/dg27/afcfff8ag23/7g16/efdfffeefffff7ffffbg23/9f",
  "ffffd7g17/bfffffacg124/ag11/bg28/bg47/dffffffbffffdg12/ag395/3g11/bfffff3fffffbffff9bg",
  "22/bg12/bg10/9bffff9bg147/dfffffdff5g53/7ffddf5g14/ddf7g10/ag12/dg10/effffff5g23/effff",
  "fdg23/5fffff5g11/dg11/cffff7g41/7g18/dg23/5ffdffdg70/edg23/dg45/eeffffbag11/bg11/effff",
  "fbg11/bfffffeg10/bbfffffbg16/dfffffdffffffbffffdg12/eg17/bg11/eg30/dfffdg29/dfdg28/6g2",
  "1/ef6g16/efffffa7g40/d7fffdg11/ddffffffeffffcg41/efffffcg65/eg126/ag11/3g11/6fffff3g11",
  "/6g11/7g11/bg29/bg64/bg41/9g10/dg11/d9fffff9fffffceg21/cfffffdfbg63/dfbg16/cag137/3g11",
  "/7fffff3g17/3g11/bg59/ag11/bdg29/7g16/bdg23/dg65/7fffffffffbbffffdffffff3eg10/bg16/bff",
  "fffd77g264/"]

/-- Packed bitset 77 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask77 : Nat := sunMask% [
  "g155/7g23/eg53/7g171/bffffeg60/bg11/a2g23/7fffff7g17/afffff7eg27/bg24/bffffb2eg124/ag4",
  "0/bbeg39/bg180/eg17/6fffffeg221/3g11/bfffffbfffffbffffbbg46/bfffffb3g245/ag23/efffff77",
  "g23/eg58/76ffff7g53/7g64/eg42/eeg70/eg124/eg24/eg83/bfffffbfffffeg21/efeg89/effffb7g11",
  "/7g17/7g11/eeg15/bg53/b6g125/2g11/7g11/6fffff3g23/7g106/bg65/bfffffbfffffeeg41/bg209/7",
  "g11/7fffffbg11/37ffffbg11/bg59/bg59/bg90/7g22/7g301/"]

/-- Packed bitset 78 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask78 : Nat := sunMask% [
  "g132/3fff7dg14/ef67g12/efcg15/6fcffdffcfe5ffcfeg13/afcfffffffff3fdff7ffcf6fffefeg29/ee",
  "g11/dffef6g15/effcffcfe4ffefeefffff6ffdf7fffcfefffffffffdff7g21/df5g17/6ffffffaffef76f",
  "f8g14/7ffffcfffef6aff8fe7ffcf47ffff7bg11/bff9ffbff8f4fff8afffffff7fff75g16/ecfffffffff",
  "ef57ff82g17/bfffffffbff8effff8f67ffd7fffffefffffffbff9bffffc64g124/2g11/3g29/3feg17/ef",
  "ffffefffag19/efffag11/7fffff2g395/3fffffffbfffbffff93g23/bfbffbfffffbfffffd7fffffbffff",
  "fffbff93fbff93ffffd7g10/df7g16/37fffffffffb7fffd93g21/ddb5fffbfffff9fdfffdffffdg11/d9f",
  "ffffd3g13/3ffdfdg12/7fdff5ffffffbffbf77g23/3fddf5bffbfffff9f57fddf5ffdfffffffff7fddf7f",
  "fddfdffffefffffff7ffff5g12/6fffe4g12/7fffeg19/6fffe7g11/47ffff7eg21/e47fff7fffffffbfff",
  "fdg12/7fff37ffffffbfff3g25/bfffbfbfdfff7ffff5ffdffdg14/dfffffdff5ffeeg13/dg28/edg18/ef",
  "fffcffefeeefdfffefefffffffffefefefffffffffdfffeffeef7febag10/dbg13/efdfag11/af6fcdeg13",
  "/2fcfbfffcdafbfd9ff6fedff7ffdffefcfefffffff7fdfffffcdeg13/bffdbdg48/bfefbefffffebfeeee",
  "fffffffffdfdg12/bffdbfffffff7ffe6fffffffbg17/6fcffeffffffaffeeffffa6g13/afcffe6feceeaf",
  "d8ee6ffef77fff7fafcg11/dd7fefc8ef7ff9ffffffff3ffdg14/7g11/bffbff7ff9g20/3ffff4bff9ff7f",
  "ffff7ffff7bg17/bff9fcg16/37g14/dff5fffffffffebfffc83g15/cfbfffcfb5ffcafffffaf7ffdf75ff",
  "cg11/d9ffffcd75ffef2g11/7g15/cf2fffffffafff6fefcg17/cfffefcfeg15/df7fafcfag13/efcf7f7f",
  "fbbfffffff3g17/7fdg12/bff7fd9bg13/bfdfffbfddfffffbfffff9ff7fffffffdfbfffffff3fdbbfffd9",
  "bf7fec6g11/77g12/efcfaeg10/7f6fcg15/6feffeffcfa6ffdbff7feff6ffffffefcfag15/ddb7ffff2g2",
  "9/acffffffbfff77ffff3g13/afffbebffff5efffeeg10/7g19/afff26fffdbfffffff7fff37g16/3g11/3",
  "57ffb3g17/bf7ffdb5fffbff7ff9f57ffd7fffffbg16/9fffffdafffffff3ffdb5g24/bffba76fffag13/6",
  "ffffeffffffaffbeeeff9fc7ffdf7efffag13/aff9bcg30/efcf36fffffffffbbf6fcdg14/2fcfbebfddbf",
  "bff9fe7fe9f7ffffffffcfffffffff3fdb37g246/"]

/-- Packed bitset 79 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask79 : Nat := sunMask% [
  "g132/7g19/eg33/6fdg39/3fffffffefffffffeg42/dffff7g24/efffffefffff6ffdg20/7g21/dg19/7g1",
  "5/ag19/dfffff6fff9fe7ffcf4g18/bffbffbffff6fff9ag11/7dg17/dg34/bg10/8fffffcfefffd7g13/b",
  "fffbfffff6eg124/2g61/efffffeg39/7fffffeg412/b7g25/bffbfffffbfffffd7g13/bffb3fbfff3g133",
  "/7ffffdg27/bf7g29/5fffbfffff9f5fffff7g12/7g28/dg12/effff5g36/effff7g11/4fffff7g23/67ff",
  "f7g67/bfffffbfffff7fffffffdg44/dg29/dg18/eg17/efeg36/bg11/dbg13/eg35/2fdfbg10/9ff6fedf",
  "f7ffdg41/dbg49/bfffbffffffebffffefffffffffdfdg24/7fff7g27/cg18/a6g13/bfdfff7ffffebffaf",
  "e7ffeg24/7fffefeffff9g11/dg29/bfffffbg25/6bffbg13/7g23/eg16/3g15/dffdg15/bg16/dfbfffff",
  "fdfffbfffffbffffdff5g15/bffffef77ffffag11/7g15/cg35/dg23/df7g25/7g11/7g17/7g14/bfffffb",
  "g29/bfffff9g20/3ffbbg131/bg30/dg30/afffbfbffffdfffffeg34/aefffdffffffff7fffbg34/b7g17/",
  "bf7g14/9fdg33/dg11/dfdg48/6g14/bfeeff9fcfffdg20/effffeg30/effff7g30/6fdfffbfffffbffffe",
  "fffff7g18/3fff7g247/"]

/-- Packed bitset 80 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask80 : Nat := sunMask% [
  "g137/dg14/eff7g14/eg20/dg26/cg11/dff7g10/eg45/efeg18/cg17/6ffdfffffcfeg70/8g35/efeg21/",
  "9fffffafcfff8ag30/dfffffffffefdfffeeg34/8fefffd7fffffeg11/bfffffecg124/ag11/bg59/eg23/",
  "ag17/ag407/bfffff3g34/bfffffdffffffbg10/9bffff9bg138/dg14/dff5fffffffffbg29/dg11/bf7ff",
  "ddf5ffdg11/ddf7g23/dg17/5g53/4fffff7g23/cffff7g41/7g29/bg12/5ffdffdg20/dg49/edg23/cg51",
  "/bg12/bg29/bffffdeg17/bfffffag10/dfffffdffffffeg17/eg17/bg53/bg22/dfdg28/7g27/dg12/eff",
  "fffa7g22/cg11/effffff7fffcg11/ddffffcffffffdg47/dg67/eg51/dg35/bffffdfffffdg11/d9g12/a",
  "g11/7g29/6g29/eg23/bg22/bg41/bfffff9g35/9g10/dg11/dbffffdbfffffceg27/cg43/ag12/effffff",
  "ffdfbg16/dbfffffeg30/dg35/eg46/eefffdg12/bg34/b3g23/bg12/5g33/dag11/bdg34/ag18/eg15/df",
  "dfffdffffffag16/dfdg35/7fffffffffbbffffdg18/bffffdbg10/bg23/bbg247/"]

/-- Packed bitset 81 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask81 : Nat := sunMask% [
  "g170/dg23/dg23/dg25/eg45/eg20/dffdff6g11/6ffdfffffcg14/7g23/7g17/7g15/cg35/cf4g27/efef",
  "ff8ag30/dg15/eg18/bg16/8fefffd7fffffeg10/bbffffeeeg124/2g41/7g29/ag23/ag425/bg29/bg10/",
  "bfffffd7fffffbg10/b3ffffbbffffdg13/7g17/7g14/d9g22/dfb7fffffffffdfdfffdffffdg12/bfffff",
  "fbg18/dg59/7g11/5ffdff5g17/7g23/5g17/5g41/7g11/4fffff7g23/effff7g41/7g29/bg12/5ffdffdg",
  "71/dg29/effffffffeg11/eg24/bg12/bg29/ag23/bffffdag10/dfffffdffffffeg35/bdg52/bg22/dfdg",
  "28/7g27/dg18/ag23/cg11/eg10/cg13/7fffeafffffdg47/dg25/6g17/7g23/eg50/ccg22/dg12/ef7ffd",
  "ff5ffcg12/bffffefffffffag11/7g29/6g29/eg23/bg22/bg28/dg17/dbg22/dg12/9g10/dg53/dg13/7f",
  "ffdg23/dfb7g11/7ffffffffdfbg17/bfffff3g30/dg10/77g22/bg23/7g23/bffffdg12/b7g33/bg18/bf",
  "ffffb7fffffffff9f5g10/bg16/bg19/dg69/9fdfffdf7g21/bg48/bffffdg23/dbg10/bg23/b7g247/"]

/-- Packed bitset 82 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask82 : Nat := sunMask% [
  "g152/eg35/eg55/eg29/eg17/7g15/effeffffeg12/6g65/7fffffffffef7g23/eg15/ef6g21/bfffffbf6",
  "fffbag29/eg10/effffffag34/efeffff7g17/bfffff6eg124/ag71/eg41/eg395/3g17/3g23/bg10/bg23",
  "/bbffffb3g168/7g41/7fffff7g28/eg29/e7g53/6fffff7g23/6ffff7g71/bg12/7g29/7g118/effffbg1",
  "2/bg17/bg33/efbfffffbg111/efbg53/7g40/effffff7g15/effffffeeg10/eg28/efeffffbg91/7g21/b",
  "feg70/bfffffbg10/bg23/bg12/2g11/7g17/2g41/eg88/bg41/bg23/bfffffbg258/bg17/3g12/7ffff3g",
  "23/bg10/bffffff7g22/bg49/7g23/eg17/eg65/7g32/efbeg288/"]

/-- Packed bitset 83 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask83 : Nat := sunMask% [
  "g146/7ffffffff7g14/effffffff6ff66f6ff6ff7g39/6f6fffffffbf377g25/bfff7fffffffbf3g13/7fb",
  "7bfffffff7ffffffff7ffffbfbg47/7g19/7fffffffff2f6ffeffffffffefff2f6ff6ff6ffffffff62feff",
  "fefeg21/2f6ffebf6fbf32eg19/eff7ffbg11/efeffffffafffff7ef3f26ef3ffbg10/27ffafafeg28/eeg",
  "121/affag38/afffefbg14/eefffffeg13/eg27/eg127/bf3g24/eff3g11/2fbfffeffafffffbff3ffag16",
  "/77ffeg31/bbg155/3g14/3ff3fffffbff7f33g16/3g29/3fffffb3g134/7f7g15/7g13/7f7f7fffffffff",
  "7fff7g47/7fffffffffaffa7fffffff7g14/6fffff77g13/2fffffffff6fffff7g16/7ffeg26/7fffff3g1",
  "4/bg29/3g17/3ff7g58/7f6fffffffff77g30/6ffefffffff77g11/7ffffffff7f7ffffffeg21/67fffff6",
  "g122/eg32/bg26/beebg15/eg30/efffffffffef76g20/e6f6g16/efffeff7g15/6ffeffffffff7a6ffefe",
  "g28/6f6ffbf36g26/3ff7ffffffffbfbfeg10/7ffff3e6g15/3eg29/7efffb6eg15/77ffffffff7ff7ffff",
  "fbffffffff3fff7ff7f7ffffffff37b37fbffbg10/3fffbfbg23/bbg11/2ffffffff3ff7ffffffff6ff6ff",
  "3ff3ffffffff2fffff27fffffff7ff37f3ff27fbfffffffff7f6g182/eg17/bfffffaffag14/ag17/afffe",
  "g26/eg138/7g12/7fffff7g10/7f7ff7f7g10/777g14/777ffffbg23/bfffffb77fff7f7fffffffff7ffff",
  "fffff7fffff7g11/eg23/eg17/eg65/7fff7fffffffffbfff7ff7g14/bffbg11/7g33/7bg15/3f7g10/7g1",
  "6/bfbg15/3733ff37ff7ffffffff777ffffbg28/7fb7g120/"]

/-- Packed bitset 84 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask84 : Nat := sunMask% [
  "g182/efffff7g42/7fffffffffbfbg41/3g15/bfbg16/7ffffffbg47/7g29/2g35/efffffeg23/2fffffff",
  "ffbfbag20/eff7g14/efeffffffag10/aeg17/7g35/eg122/affag38/ag41/eg155/bfbg27/7g11/2fbfff",
  "effbffffffffbffbg17/7ffeg32/bg202/7g29/7g141/7f7g15/7g13/7g65/7fffffffffaffaffffffff7g",
  "35/ag35/eg32/bg14/bg29/3g17/bg73/77g63/7f7g35/6g122/eg61/eg57/eff7g20/e7f6g16/efffeff7",
  "g15/7g11/7a6ffefeg33/bfb6g26/7ff7ffffffffbfbg17/beg53/6g17/7ffffffff7g98/2ffffffff3ff7",
  "ffffffffeffeff7ff7ffffffff2fffffag11/bffbff6g427/7g12/7fffff7g10/7ffffff7g58/bg23/7g15",
  "/7g11/eg23/eg17/eg167/3g12/7g16/bfbg15/bffbfff7g11/777ffffbg30/bg121/"]

/-- Packed bitset 85 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask85 : Nat := sunMask% [
  "g155/7g23/eg11/7g41/6fffffffbfbg41/bg15/bfbfffffff7g13/bfbg67/7fffffffffbf7ffeg14/7fff",
  "ff7g39/af7fffff7fffb2eg46/afffff7efffbg23/bg30/eeg121/affag38/afffeg65/eg154/eg14/2fff",
  "ffeffeg221/7g14/3ffbfffffbffffb3g46/bfffffbg153/7g17/7g71/affag29/77g13/afffffffffeg58",
  "/7g14/bg29/3g17/3ff7g60/eg10/7g30/6g23/7g39/effffff6g122/eg109/eg12/eg21/efeg89/effbfb",
  "6g29/7ffffffffbfffeg15/bg49/efffb6eg124/2ffffffff3ff7ffffffff6ff6ff7ff7ffffffff3g14/7f",
  "f3g203/eg17/bfffffaffag14/eg17/bg182/7fffff7g110/7fffff7g11/eg23/eg185/3g47/3ff3ffffff",
  "7g46/b7g120/"]

/-- Packed bitset 86 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask86 : Nat := sunMask% [
  "g146/7ffffffff7g32/6g44/7g41/7g119/7fffffffffef7g11/eg27/efeg21/bf7ffeff6fffb2g23/7g16",
  "/effffffaffffffefffbg23/efeg28/eeg124/ag238/bg41/bg228/7g17/3fffffbffffbbg46/bffffff3g",
  "245/eg23/6fffff77g23/eg58/7g137/7g72/eg28/6g245/7g21/6f6g16/effffff7g15/6g18/eg28/efef",
  "fffb6g29/7g10/bg17/bg54/6eg16/7g11/7g18/7g16/bfffffbg53/2g11/7g11/efffff7g35/bg437/7ff",
  "fff7g12/7ffff7g34/bg512/"]

/-- Packed bitset 87 in the quad geo6r11neg x certificate. -/
noncomputable def certificateQuadGeo6R11NegXMask87 : Nat := sunMask% [
  "g188/7ff7g39/ef7fffffffbfb7g38/bfbg15/b7bfffffff7g13/bfbg77/bf7g23/7g39/bf7fffff7fbff2",
  "g38/effffffffag10/bg18/7g35/eg122/affag38/afffffbg35/eg155/bg41/2fffffeffeffffffff3g23",
  "/eg203/7g311/affag44/ag35/eg32/3g14/bg29/3g17/bg74/7g65/7g35/6g122/eg119/eg23/eg23/eg3",
  "1/aeffefeg35/b6g38/bfbg17/bg53/b6g17/7g45/7f77g58/2ffffffff3ff7ffffffff6ffeg14/2g17/37",
  "ffff7g14/6g425/7g53/7g80/eg23/eg17/eg167/3g12/7g16/bfbg15/37b3ff77ff7g10/7ffffbg30/b7g",
  "120/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R11NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R11NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R11NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R11NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R11NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R11NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R11NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R11NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R11NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R11NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R11NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R11NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R11NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R11NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R11NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R11NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R11NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R11NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R11NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R11NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R11NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R11NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R11NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R11NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R11NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R11NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R11NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R11NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R11NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R11NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R11NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R11NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R11NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R11NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R11NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R11NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R11NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R11NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R11NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R11NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R11NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R11NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R11NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R11NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R11NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R11NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R11NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R11NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R11NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R11NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R11NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R11NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R11NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R11NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R11NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R11NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R11NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R11NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R11NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R11NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R11NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R11NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R11NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R11NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R11NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R11NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R11NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R11NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R11NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R11NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R11NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R11NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R11NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R11NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R11NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R11NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R11NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R11NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R11NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R11NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R11NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R11NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo6R11NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo6R11NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R11NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R11NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo6R11NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo6R11NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [9082, 35272, 63096, 9098, 75451, 9129, 75495, 101, 9157, 102343, 136882, 9212, 9296, 219454,
    9226, 40921, 114049, 232487, 9363, 242801, 9238, 100680, 9317, 219467, 164327, 9333, 9395,
    9420, 75777, 37662, 33586, 9468, 9440, 127198, 9481, 103399, 22738, 9504, 38340, 9434, 9532,
    111538, 9625, 146679, 9638, 91611, 185117, 9557, 242897, 9978, 9919, 9743, 76004, 214968,
    271067, 9653, 9845, 10137, 131597, 10096, 164347, 9922, 9937, 49538, 55943, 10245, 9770, 9804,
    75860, 158983, 9683, 260689, 102539, 10048, 111277, 9711, 10165, 23351, 170318, 104532, 10073,
    10095, 10259, 243057, 249215, 153553, 10188, 30158, 89554, 11109, 163409, 10339, 10851, 23928,
    10522, 76536, 10217, 54002, 10652, 29997, 41150, 10415, 99959, 10889, 23950, 10572, 11018,
    89371, 305896, 10505, 10236, 117995, 11084, 91682, 155173, 11033, 275115, 164519, 11003,
    109693, 10681, 10911, 23422, 10796, 53092, 53306, 12360, 282984, 11231, 41701, 11792, 51476,
    183618, 24039, 11250, 247166, 11270, 11856, 11316, 11340, 65069, 3266, 12054, 11465, 98546,
    12170, 13001, 11589, 188910, 23774, 93600, 258107, 28196, 329754, 12284, 12297, 12314, 12329,
    1996, 164929, 229998, 11641, 11657, 51223, 11664, 11200, 92779, 144179, 50433, 130475, 151982,
    131115, 24027, 54440, 11385, 57179, 11516, 76894, 287256, 12067, 203658, 226308, 235989,
    152903, 200192, 121495, 11936, 38674, 12405, 121192, 81343, 13091, 200859, 12447, 143303,
    12003, 121240, 236891, 112209, 309705, 281777, 12041, 90142, 93053, 163460, 12585, 12598,
    13305, 159442, 2780, 138187, 14620, 14639, 15402, 145979, 148004, 177358, 93885, 154340,
    13574, 165691, 12687, 119249, 13653, 13670, 266125, 12729, 12739, 12774, 216084, 13813, 90325,
    68276, 13942, 130574, 161339, 14042, 163672, 242270, 12153, 12217, 12234, 2400, 84136, 288943,
    25188, 162671, 28494, 190126, 303282, 103853, 12348, 4379, 13055, 13068, 42214, 170705, 56957,
    165524, 11977, 13119, 14219, 203738, 12515, 12546, 152782, 12560, 15187, 250482, 13167,
    109991, 58043, 13178, 76747, 89687, 14313, 143324, 13251, 263371, 13349, 81409, 147917,
    138116, 15353, 155109, 308859, 14464, 78333, 14489, 14505, 203416, 14556, 14572, 148263, 3726,
    105435, 114545, 15433, 13561, 14687, 106280, 112862, 256365, 12762, 25799, 12796, 13852,
    12809, 177435, 170855, 24804, 13910, 225170, 176698, 110295, 114894, 12854, 12874, 263460,
    160672, 15132, 15552, 25927, 102994, 133831, 52995, 127952, 12938, 165112, 210148, 323272,
    12960, 188836, 14185, 256278, 147188, 12396, 190238, 12528, 14239, 58013, 164034, 267547,
    14246, 15244, 122092, 144516, 209275, 153483, 290894, 14383, 210688, 15321, 186029, 82651,
    14419, 211035, 15328, 4408, 4427, 58200, 14588, 335496, 14703, 14757, 114730, 136317, 303815,
    13827, 165024, 14927, 14969, 243828, 15491, 202724, 201003, 166641, 81629, 77111, 14154,
    306178, 15263, 3609, 196228, 203442, 15097, 69049, 94305, 161885, 15642, 156846, 238470,
    335511, 115837, 244014, 341821, 15692, 15699, 139255, 15775, 15779, 244100, 15865, 307654,
    116025, 363750, 43970, 227293, 233176, 15977, 257257, 16064, 253678, 16106, 260999, 178107,
    212136, 320290, 302248, 16348, 16357, 257451, 16448, 16547, 227606, 360343, 90673, 320792,
    99182, 167639, 16857, 16870, 315398, 227821, 16925, 16933, 139839, 16954, 16980, 17001,
    317584, 335623, 309858, 154737, 100177, 227942, 17118, 227973, 146066, 186804]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [252445, 326008, 17251, 335633, 217064, 135401, 17280, 32904, 300300, 17306, 17343, 17382,
    17427, 152354, 251326, 313970, 17466, 313994, 268144, 358108, 6141, 6207, 348707, 357232,
    312276, 6256, 132707, 307842, 44948, 131259, 361618, 143591, 254304, 309052, 146189, 311170,
    149682, 88615, 294265, 322314, 322327, 17525, 328621, 217170, 17548, 45248, 311041, 6601,
    45369, 287870, 335709, 17580, 17584, 306567, 17611, 301751, 17628, 316452, 17644, 17710, 6858,
    59924, 154808, 17738, 17754, 217342, 209681, 330654, 273617, 210502, 298265, 315581, 71803,
    228411, 7178, 7204, 314073, 167958, 356692, 261092, 324328, 174488, 167993, 17926, 45689,
    17941, 124113, 17978, 17989, 298365, 82941, 134725, 335716, 290518, 288040, 172174, 217649,
    327335, 18133, 18204, 18227, 306155, 315673, 18255, 7486, 190839, 7500, 179136, 245208,
    131267, 323165, 152803, 292043, 228663, 18361, 228676, 18416, 327425, 18469, 194059, 18490,
    158190, 198833, 18512, 252008, 179282, 319526, 18582, 18601, 82976, 18688, 336709, 163915,
    334536, 18709, 254690, 18741, 334951, 18758, 18773, 141082, 79580, 18845, 217910, 310631,
    206262, 347491, 60804, 249980, 46381, 7996, 61005, 130689, 18956, 72964, 331374, 18966,
    245688, 282514, 130708, 19164, 19171, 346612, 158427, 332511, 19209, 205833, 335816, 19242,
    284529, 96754, 19311, 8399, 19331, 315814, 308235, 335844, 19350, 150718, 46669, 223150,
    335858, 343455, 213058, 283886, 290027, 335351, 19391, 125376, 46743, 19435, 19445, 19487,
    46850, 229054, 125465, 19493, 19517, 162274, 152650, 347026, 141345, 350817, 19561, 19610,
    19636, 229124, 144218, 19686, 335885, 19756, 182654, 335902, 326177, 353202, 19802, 360801,
    162464, 310318, 19820, 269346, 19999, 150989, 20025, 229200, 335948, 20111, 20118, 20138,
    151028, 20175, 160414, 297106, 54764, 218611, 214357, 62052, 286446, 20304, 337391, 223979,
    107864, 110743, 133216, 81991, 20348, 130200, 354194, 188045, 335969, 246206, 62255, 36932,
    335991, 20453, 20518, 20549, 231090, 20614, 20636, 62427, 218843, 97624, 20668, 20675, 20732,
    62487, 20829, 20915, 20940, 199549, 20970, 20976, 21039, 21043, 21068, 169432, 62552, 202052,
    102087, 21129, 225542, 151319, 21196, 21251, 235419, 262519, 272200, 343621, 62721, 97918,
    357863, 27176, 21385, 341782, 21430, 21450, 136850, 21461, 250264, 21564, 21583, 21584, 21609,
    194894, 21702, 21734, 21750, 21781, 336039, 142597, 316971, 99476, 21821, 188360, 229867,
    296391, 341465, 195118, 21884, 21897, 21964, 304899, 336100, 113684, 21983, 336130, 21996,
    188514, 22022, 274489, 297266, 169899, 355980, 343966, 22236]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [30943, 50685, 27471, 40269, 63115, 22345, 27498, 63128, 27590, 214792, 22398, 29852, 22467,
    40289, 88, 22378, 201, 119899, 143017, 29911, 143033, 127083, 22682, 127240, 185, 249186,
    9377, 30963, 38304, 33854, 31133, 34833, 31325, 31075, 129420, 27614, 244, 27686, 31103,
    34785, 22924, 22787, 117778, 63281, 275261, 82127, 173187, 63796, 31228, 109623, 271095,
    37884, 27881, 155275, 127335, 203561, 262251, 137212, 56164, 30063, 28031, 353, 134132,
    232379, 103782, 23113, 55293, 111903, 23013, 226023, 31802, 51304, 120590, 1420, 41064,
    281747, 197616, 83195, 206998, 31169, 38561, 3219, 81046, 31334, 76369, 170385, 120283,
    127573, 222260, 41226, 196594, 146828, 185156, 120470, 64257, 305252, 31644, 31370, 10742,
    38547, 31388, 196734, 31685, 64727, 31545, 38624, 41354, 64572, 23550, 252616, 31663, 40466,
    64685, 31520, 98500, 23078, 137478, 230036, 3960, 137898, 85891, 80808, 11056, 315102, 41288,
    31465, 172827, 31482, 31401, 55387, 38793, 54086, 173400, 144240, 76718, 121042, 145843,
    232164, 25365, 112412, 66039, 85623, 181723, 186190, 78348, 2841, 58987, 41845, 58547, 191739,
    148305, 81465, 84079, 153576, 243052, 100798, 183852, 112002, 23983, 25215, 144351, 82420,
    200829, 232797, 28563, 25354, 53142, 176423, 171303, 12480, 136952, 77441, 232692, 32261,
    25459, 143328, 29122, 32319, 14385, 4544, 226445, 58370, 114568, 250529, 176988, 78394, 28607,
    127902, 106609, 294889, 4839, 25999, 23955, 119105, 247278, 170555, 147225, 185484, 241659,
    146896, 256253, 31703, 131829, 41626, 308632, 65402, 29020, 76967, 31914, 2120, 121203,
    137553, 104726, 111183, 11398, 258629, 166276, 25395, 57949, 130052, 28583, 29108, 25439,
    90120, 39017, 32292, 40503, 67672, 305280, 90163, 159480, 31971, 161691, 39501, 134268, 32031,
    289266, 147969, 3893, 122387, 323613, 13697, 25775, 161815, 222056, 28633, 93313, 24876,
    42926, 138793, 156526, 106742, 39635, 106754, 210903, 4816, 210248, 40561, 121918, 24208,
    243991, 139129, 192577, 203989, 32640, 212046, 356622, 204041, 203270, 216421, 44449, 174270,
    26186, 26217, 344366, 134399, 299705, 344376, 71108, 271537, 44936, 251390, 363791, 312297,
    344407, 334040, 140265, 130638, 217273, 34653, 354405, 359624, 259608, 135595, 150000, 341311,
    324870, 46219, 124519, 338298, 362819, 311576, 319614, 141020, 150462, 202309, 204853, 324704,
    143738, 141155, 201364, 73043, 282103, 39951, 361156, 346382, 54295, 141281, 264527, 158560,
    128967, 134512, 206132, 36889, 361539, 74321, 237582, 151467, 263000, 201227, 151533, 151542,
    47632, 180908, 40163, 27244, 110998, 362577, 299269, 277854, 29743, 52484, 29756, 281447,
    142982, 336653]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [13, 9106, 22304, 63, 27448, 75431, 34149, 33535, 40840, 34181, 75479, 100727, 22485, 9539,
    55341, 203549, 34739, 231172, 34442, 34888, 34282, 181310, 63616, 131127, 104556, 38604,
    109979, 154016, 219515, 34464, 309379, 64382, 164205, 146053, 84043, 31107, 34230, 219473,
    22724, 80393, 159339, 87102, 23285, 34326, 34499, 34522, 38523, 131149, 237880, 120372, 33705,
    13013, 250292, 152050, 137743, 202606, 128261, 67704, 176917, 144794, 271191, 111714, 204089,
    39775, 217671, 46266, 179553, 97048, 158837]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22287, 230804, 63, 27448, 9106, 22304, 100727, 22485, 23466, 37938, 41397, 170525, 9539, 27952,
    55341, 55102, 63224, 33626, 24479, 127780, 23007, 99645, 80393, 159339, 131127, 38604, 23206,
    40948, 23381, 76619, 23500, 866, 23164, 164574, 250292, 137743, 24147, 30301, 34226, 22720,
    100247, 28064, 309379, 76414, 33677, 164205, 64222, 23516, 38523, 33705, 13013, 152050,
    205677, 39007, 36213, 112295, 156628, 24821, 35016, 25919, 159298, 24230, 291571, 39775,
    29545, 217671, 179553, 269229, 73198, 158837, 363050, 321224, 208961, 344979]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 230804, 22304, 63, 112, 34149, 34181, 203549, 100727, 35349, 131069, 23466, 55341, 231172,
    38604, 63224, 34888, 37938, 34274, 22720, 23007, 75919, 159339, 1486, 64382, 35324, 173753,
    137743, 146053, 106702, 31107, 34230, 55102, 155294, 89580, 309379, 33677, 131149, 120372,
    33705, 42022, 103827, 152050, 3482, 56413, 271191, 159298, 164091, 24230, 39775, 270632,
    209896, 206862, 73198, 73238, 260200, 158837]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [13, 22287, 9106, 27448, 80338, 75431, 75479, 34739, 22485, 63319, 34810, 170525, 9539, 34442,
    131127, 33626, 34282, 41397, 34880, 34226, 111873, 99645, 80393, 52965, 34464, 38782, 250292,
    51835, 105852, 84043, 219473, 22724, 27952, 89548, 120555, 100247, 164205, 34499, 34516,
    38523, 114356, 13013, 220029, 41647, 65953, 128261, 24821, 35016, 35029, 29545, 317672,
    217671, 264298, 204819, 283635, 179553, 35189]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [22287, 230804, 63, 27448, 9106, 22304, 54849, 22403, 22467, 40289, 22394, 29848, 88, 22378,
    100727, 22485, 22854, 173, 22537, 104126, 22682, 127240, 22710, 82084, 127293, 85375, 22812,
    119991, 22787, 63281, 22924, 117778, 23013, 226023, 137137, 22627, 22821, 27927, 170018,
    232379, 22949, 23113, 34226, 22720, 23679, 76321, 120590, 1420, 23206, 40948, 114079, 214916,
    23089, 31133, 85425, 31327, 170006, 50244, 234833, 24291, 23007, 99645, 86321, 10013, 1567,
    1571, 23381, 76619, 38561, 3219, 64572, 23548, 1254, 219661, 64392, 23164, 164574, 86022,
    31401, 22986, 55387, 23192, 25078, 130276, 23466, 170525, 120283, 120292, 23168, 127573,
    35702, 190018, 98500, 23317, 117847, 23078, 31547, 38624, 24479, 127780, 64222, 23516, 23756,
    114283, 225745, 224870, 121447, 135004, 54461, 24527, 100243, 23500, 33677, 866, 265769,
    49678, 23983, 23984, 23638, 210076, 41626, 42105, 82420, 215485, 28514, 164971, 2120, 131179,
    24060, 65550, 53142, 25365, 232692, 85623, 25663, 203350, 162430, 106404, 128529, 226492,
    39077, 43651, 32067, 42926, 35016, 106609, 165917, 226968, 94091, 24208, 24230, 25999, 48361,
    240891, 54060, 91787, 91068, 161566, 23955, 119105, 225083, 143151, 24406, 41647, 24015,
    162672, 56413, 147181, 200836, 11764, 53382, 57156, 25354, 36213, 136952, 112295, 25488,
    112561, 250948, 25570, 25593, 14402, 39475, 250835, 106144, 67771, 93841, 258806, 128418,
    176988, 48594, 4041, 156326, 206477, 127902, 24704, 156628, 24783, 30516, 24821, 25834, 25840,
    25896, 24147, 25919, 112980, 15107, 159298, 25956, 30301, 147748, 49006, 1717, 1742, 41450,
    166072, 25183, 25215, 2559, 25245, 3507, 200829, 191677, 87437, 25439, 25459, 197997, 176525,
    317386, 14385, 159480, 2810, 68520, 92403, 93821, 323613, 43594, 25775, 305918, 25871, 15504,
    77921, 16092, 302095, 182014, 49101, 331341, 167424, 44449, 167442, 313631, 332034, 26186,
    26197, 344366, 291571, 26377, 193454, 287835, 45347, 204572, 268397, 258149, 221993, 45466,
    348151, 128832, 209756, 259608, 26438, 26524, 26538, 168135, 26565, 251565, 26595, 357503,
    273837, 212781, 46090, 349570, 46278, 217860, 324704, 269229, 362514, 179726, 264527, 308269,
    332720, 298823, 306857, 316589, 46754, 46787, 258475, 222103, 144065, 19536, 19743, 141485,
    174888, 336324, 288394, 333434, 133104, 336356, 141631, 61566, 8808, 26965, 97191, 304645,
    296157, 286574, 205414, 50084, 62571, 205911, 27141, 211608, 151467, 263000, 201227, 27193,
    52682, 361874, 27228, 232355, 180908, 40163, 27244, 322772, 182911, 27306, 319918, 27337,
    318858, 49828, 338621, 277986, 22252]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [27471, 40269, 27590, 214792, 27909, 158850, 201, 119899, 27498, 63128, 222126, 185, 27525,
    249186, 27561, 98395, 27952, 55102, 275261, 82127, 80393, 159339, 27881, 155275, 225997,
    27647, 27939, 82061, 129420, 27614, 206998, 31169, 131127, 38604, 64257, 38547, 28031, 353,
    28000, 54086, 153159, 232164, 244, 27686, 37938, 41397, 31388, 40466, 196734, 31520, 38793,
    54410, 127642, 144240, 137478, 76718, 65825, 121042, 230036, 121080, 147564, 118274, 31802,
    51304, 28140, 28051, 100862, 127425, 28064, 76414, 222260, 41354, 134088, 41226, 120314,
    252616, 28917, 170612, 43132, 28979, 2071, 260766, 24876, 121918, 309379, 164205, 146824,
    28773, 10742, 54599, 10821, 86059, 303831, 65712, 28906, 13015, 31703, 2056, 152060, 29020,
    28563, 77441, 32292, 39491, 163618, 28617, 28633, 192046, 29280, 93313, 106754, 15543, 29392,
    40561, 299705, 71108, 359624, 191322, 355997, 153509, 143738, 282103, 141281, 47034, 287166,
    261181, 363050, 255263, 361539, 321224, 33405, 74321, 237582, 316689, 47632, 151738, 277854,
    265164, 29743, 29756, 49447, 336653]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [52909, 52527, 219399, 29817, 222134, 54893, 225683, 22621, 63347, 53949, 29890, 52944, 83325,
    319, 144846, 588, 225997, 27647, 9496, 374, 242894, 104201, 85874, 320, 30021, 83271, 76287,
    111997, 222260, 41226, 264, 30042, 48269, 351, 242685, 27631, 206998, 31169, 1343, 104525,
    100359, 29941, 28000, 153159, 80393, 159339, 28051, 127425, 131127, 38604, 28064, 76414,
    28775, 54597, 127642, 121080, 147564, 118274, 55054, 22656, 41196, 120622, 111907, 48476,
    144462, 236065, 265269, 34831, 689, 987, 226129, 963, 159046, 99720, 35891, 77249, 220009,
    313364, 147460, 1919, 145883, 23782, 120851, 56909, 147794, 43296, 278010, 253108, 230724,
    320264, 145741, 39711, 201018, 105902, 85870, 1596, 1610, 82237, 267342, 10928, 30234, 13015,
    146948, 42112, 137478, 76957, 152060, 134626, 230036, 54099, 224445, 173776, 41722, 112151,
    101218, 121560, 83840, 42426, 247179, 138859, 207277, 105205, 176588, 3737, 58351, 131415,
    166321, 33766, 87566, 38895, 106397, 43628, 175624, 166970, 341885, 42950, 278745, 67409,
    29379, 3146, 162447, 99096, 204301, 44655, 71108, 45285, 193438, 45337, 281844, 337105,
    306028, 318682, 299901, 161502, 191322, 309138, 143738, 163944, 282207, 46677, 264555, 324599,
    161215, 26794, 179808, 290738, 261181, 30789, 73857, 250666, 344737, 356150]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [40269, 219399, 29817, 27590, 158850, 27498, 63128, 201, 27561, 225683, 127113, 54893, 27525,
    63347, 52944, 27614, 55102, 55341, 9496, 82061, 374, 27973, 244, 588, 242894, 249186, 129420,
    27631, 155275, 104201, 83271, 64257, 38547, 54957, 127327, 31169, 120323, 38604, 100359,
    33830, 225997, 320, 164586, 170200, 38793, 54086, 153159, 264, 48269, 206998, 159339, 28140,
    10451, 37938, 64232, 41354, 127642, 137478, 76718, 65825, 2056, 147564, 85870, 28064, 120314,
    196734, 159046, 99720, 155714, 2359, 31703, 121042, 134626, 56657, 12701, 230724, 138742,
    13877, 121918, 351, 51304, 100862, 120622, 309379, 267342, 34831, 10742, 963, 54599, 35585,
    28906, 82584, 170612, 43132, 76957, 39221, 222036, 28979, 137743, 173776, 326525, 39007,
    270301, 181524, 147794, 32292, 40503, 338072, 163618, 29205, 28617, 3008, 192046, 341885,
    94046, 39635, 177462, 3146, 99096, 227419, 113204, 94548, 328602, 79085, 45285, 324946,
    359626, 322442, 191322, 268554, 39851, 355997, 363452, 143738, 141281, 363188, 179808, 213143,
    255058, 276192, 79848, 363050, 361539, 277854]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [27471, 219399, 29817, 214792, 27909, 27498, 63128, 119899, 98395, 22621, 38283, 222134, 222126,
    53949, 29888, 129420, 27952, 9539, 27939, 9496, 374, 22763, 27686, 144846, 104201, 185, 27614,
    242685, 27881, 242894, 30021, 64257, 38547, 30015, 48285, 206998, 37601, 131127, 29941, 75636,
    85874, 27647, 83396, 80570, 28000, 76718, 232164, 30042, 351, 31169, 80393, 100862, 76136,
    41397, 30074, 252616, 38793, 54410, 28906, 230036, 121080, 118274, 1596, 76414, 134088, 31388,
    35891, 77249, 28841, 42112, 144240, 56844, 29020, 109811, 101779, 24876, 201018, 174029,
    49954, 48269, 31802, 28140, 41196, 164205, 146824, 689, 28773, 10928, 226129, 35651, 30234,
    56302, 41615, 170612, 250292, 28979, 2056, 30394, 260766, 30454, 112151, 205677, 29075, 30262,
    105226, 43296, 39501, 134268, 258798, 163618, 166338, 28617, 222056, 190312, 341885, 42950,
    29392, 3146, 28688, 227321, 119663, 36662, 361830, 312200, 32914, 71108, 45322, 193438,
    359624, 45770, 39845, 18272, 95959, 179664, 141281, 264555, 213145, 47034, 61672, 261181,
    292600, 321224, 74321, 29756]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [22287, 230804, 50685, 40269, 63, 22304, 9106, 63128, 27498, 22467, 40289, 201, 22521, 29848,
    27590, 22398, 88, 27525, 249186, 100727, 91463, 27561, 127240, 109534, 63224, 38308, 85327,
    55341, 183137, 225997, 27973, 129420, 82061, 23206, 27614, 63281, 55102, 275261, 23013, 55293,
    155275, 34230, 232379, 23089, 22924, 22720, 23113, 244, 353, 27631, 91639, 1420, 76321, 38604,
    23007, 38300, 206998, 159339, 28031, 234833, 27686, 31133, 85375, 31169, 31802, 28051, 85427,
    51304, 37938, 30063, 64257, 38547, 197397, 31327, 3219, 31334, 23466, 76369, 63796, 267342,
    120292, 127573, 40466, 196734, 98500, 85828, 222260, 100894, 41288, 64572, 35324, 38624,
    76619, 1486, 203609, 258512, 41354, 31370, 10742, 38534, 54599, 120314, 31482, 33705, 181405,
    31401, 23192, 137478, 65806, 65825, 38947, 152027, 309379, 33677, 243052, 35585, 55387,
    119105, 77294, 38793, 31547, 43132, 76718, 82420, 28979, 121042, 260766, 131179, 39290, 25330,
    326525, 81309, 53142, 128400, 135257, 38895, 12701, 39077, 138742, 24230, 25999, 240891,
    28140, 1254, 10821, 81110, 42022, 155714, 256253, 2359, 23983, 28906, 28917, 31703, 41626,
    56413, 200829, 54461, 38857, 29075, 25354, 38873, 36213, 112295, 25469, 39370, 40503, 131400,
    39386, 115118, 39475, 250835, 247220, 287327, 122963, 114568, 165588, 4735, 161815, 39062,
    13877, 146053, 25840, 173983, 106702, 24147, 25919, 39635, 15107, 159298, 30301, 121918,
    24208, 54060, 81063, 91068, 33856, 64208, 265769, 303831, 257576, 82584, 240328, 2559, 25245,
    39212, 39221, 164971, 173436, 29039, 137743, 25322, 39300, 39007, 270301, 12480, 25439, 66616,
    138416, 25488, 36232, 39017, 32292, 25593, 39392, 293889, 294982, 14385, 43806, 147930, 39491,
    68520, 138581, 176988, 48594, 171438, 29205, 192046, 93313, 138793, 15504, 185806, 39664,
    39743, 25956, 139129, 305060, 250382, 115906, 204041, 227689, 174270, 278174, 178627, 70811,
    344366, 351387, 204419, 39775, 71108, 178796, 348030, 315537, 45285, 208513, 221993, 324946,
    34653, 128880, 359626, 26595, 355997, 313501, 158150, 269073, 324704, 363452, 143738, 282103,
    39926, 8204, 141281, 264527, 296011, 265601, 364190, 73198, 298865, 128967, 134477, 133104,
    281714, 206132, 141711, 194430, 158837, 363050, 361539, 108090, 74161, 33405, 246370, 296827,
    239895, 237582, 50084, 286620, 263000, 40121, 151586, 332258, 355240, 47708, 108907, 40163,
    151738, 27244, 363820, 133468, 97995, 277854, 29701, 265164, 40728, 33429, 344979, 49419,
    22252, 336653, 191571]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [88365, 27471, 30943, 63115, 40281, 22682, 22378, 214792, 37563, 203549, 31089, 146738, 33830,
    226023, 127335, 35349, 197616, 231172, 119953, 34785, 27881, 120333, 33884, 271095, 40419,
    42105, 34833, 31584, 35365, 910, 28169, 173776, 28563, 136952, 181524, 56657, 191890, 312675,
    34888, 31085, 22787, 31107, 153576, 170385, 315102, 112316, 32192, 161566, 120283, 31520,
    23553, 89959, 197724, 155662, 185484, 65712, 54404, 210076, 103831, 25365, 77441, 40522,
    31971, 134268, 32031, 143235, 78394, 53204, 122761, 106754, 77903, 44449, 167678, 299705,
    84684, 231520, 84813, 259608, 204641, 206862, 341311, 349570, 124527, 40636, 269610, 40655,
    201227, 47632, 52682, 40668, 299269, 52484, 29756]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [88365, 40281, 54849, 127016, 22682, 9170, 22378, 52946, 173, 54893, 54957, 37563, 127113,
    117778, 120057, 63601, 119953, 231172, 23164, 100359, 117847, 22710, 35349, 9496, 120323,
    170525, 165443, 119843, 33830, 85870, 219661, 22986, 127780, 52933, 131672, 188667, 64232,
    89285, 127642, 103831, 173776, 181524, 56657, 27927, 23381, 120622, 1511, 112316, 161567,
    100798, 120283, 28169, 10626, 155648, 54404, 210076, 267370, 36187, 25386, 83840, 250948,
    143235, 68686, 156636, 230724, 177462, 147748, 52270, 44449, 167678, 209756, 26438, 268554,
    349570, 223205, 325195, 21203, 52682, 126570, 40668, 352252, 195073]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [88365, 40281, 63115, 27483, 127016, 22345, 52946, 9170, 37563, 9391, 203549, 31061, 127113,
    117778, 130300, 119953, 35349, 146738, 22710, 82084, 33830, 31089, 120057, 33884, 100359,
    119926, 158886, 52933, 34888, 120333, 119843, 231172, 85870, 136676, 25365, 9496, 27803,
    23381, 236619, 31584, 89285, 28169, 103831, 144274, 173776, 127839, 181524, 56657, 191890,
    84389, 31085, 271095, 109638, 112316, 100798, 155648, 127642, 121466, 25386, 83840, 24545,
    121653, 105282, 40522, 4598, 68686, 177462, 44449, 204641, 124527, 40636, 223205, 269610,
    40655, 325195, 131307, 47632, 126570, 40668, 29756, 318200, 22037]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [27471, 30943, 27448, 119899, 63115, 22682, 22378, 214792, 117778, 31103, 170006, 146738,
    170525, 99645, 226023, 27881, 117847, 153159, 31085, 271095, 127780, 82127, 170385, 23164,
    42105, 22710, 38561, 23500, 866, 120283, 41226, 164574, 54410, 210076, 173776, 25365, 232692,
    92403, 35016, 106609, 23381, 10451, 23516, 23550, 172827, 31520, 183852, 197724, 65712,
    152060, 230036, 2120, 28563, 77441, 176525, 134268, 67771, 68686, 78394, 127902, 13697, 81465,
    156628, 24821, 24876, 42926, 106754, 44449, 299705, 259608, 26438, 349570, 269229, 144065,
    19743, 189752, 40636, 269610, 201227, 47632, 52682, 180908, 299269, 29756]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [22287, 230804, 30943, 27471, 27448, 9106, 22304, 27498, 63128, 22467, 40289, 119899, 22562,
    22394, 214792, 29852, 22378, 222126, 185, 22485, 232517, 22682, 98395, 34764, 33626, 33854,
    129869, 9539, 31439, 27647, 22763, 27614, 27939, 40948, 129420, 22787, 27952, 82127, 226023,
    111903, 27881, 22724, 23113, 85425, 34226, 117778, 232379, 27686, 28031, 242685, 35536,
    120590, 23679, 131127, 99645, 35518, 31169, 80393, 353, 24291, 244, 31327, 127293, 206998,
    51304, 127425, 23089, 31802, 56164, 41397, 64257, 38547, 104263, 31133, 38561, 81046, 173187,
    170385, 170525, 120283, 10928, 35702, 31388, 31520, 23078, 75734, 38782, 41226, 222240, 23550,
    31482, 31545, 23381, 52965, 117835, 146824, 185156, 64116, 28773, 134088, 41288, 38523,
    196750, 252616, 35695, 22986, 55387, 11577, 54410, 231432, 230036, 88684, 100247, 164205,
    100798, 35651, 31401, 23955, 88988, 38793, 23983, 170612, 42105, 144240, 43132, 76718, 38624,
    260766, 30454, 82632, 35776, 28271, 232692, 101779, 166321, 211911, 200398, 35016, 106609,
    94091, 174029, 48361, 100862, 219661, 86059, 282536, 114356, 28841, 41647, 25215, 65402,
    82420, 56844, 2056, 2071, 29020, 2120, 24527, 136603, 270301, 36213, 136952, 56635, 112295,
    112561, 250948, 205711, 128253, 105185, 14399, 186056, 134268, 122255, 189137, 87516, 253028,
    3893, 28607, 25747, 156628, 222056, 30516, 24821, 24876, 42926, 24147, 198104, 49954, 283041,
    105852, 30301, 84043, 49006, 30160, 91787, 786, 161566, 23506, 49678, 65712, 41450, 56283,
    56302, 210076, 65335, 250292, 171197, 29002, 30394, 42202, 191677, 206392, 206376, 205677,
    29075, 176423, 25409, 25459, 25484, 32292, 317386, 243538, 14402, 159480, 36307, 43386,
    161691, 39491, 43459, 138548, 67771, 185778, 258798, 43509, 78498, 127902, 24704, 305918,
    36464, 220315, 256952, 25898, 29392, 210901, 40575, 362716, 250336, 243991, 32682, 216423,
    36633, 113249, 212306, 26217, 26236, 291567, 344366, 299705, 32914, 71108, 29519, 153024,
    217273, 29545, 6982, 358084, 129806, 359624, 259608, 7244, 36748, 217671, 140767, 7584,
    349570, 324870, 150308, 324704, 179553, 143738, 254824, 269175, 344325, 361589, 179664, 39951,
    284375, 141281, 264555, 144202, 34687, 222103, 141485, 47034, 36874, 275729, 195955, 255263,
    20368, 321224, 74321, 348957, 364375, 37065, 37077, 88179, 199647, 113474, 345392, 213440,
    263000, 316689, 201221, 49333, 47625, 47632, 52682, 304855, 40163, 208961, 286780, 29743,
    319918, 336061, 29756, 37136, 49426, 49447, 256191, 229906]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [37183, 40269, 50685, 22345, 37193, 127240, 88, 27590, 37273, 34739, 34785, 37865, 75636, 23013,
    137212, 63319, 83195, 34442, 37251, 31103, 155275, 37615, 202254, 37884, 314637, 131179,
    31075, 100971, 23723, 34896, 31499, 112151, 25354, 30262, 109821, 77441, 159121, 37696, 34833,
    34282, 219473, 63281, 84079, 31334, 11056, 49886, 114098, 91068, 127573, 40466, 196383, 37349,
    226242, 118924, 247278, 303831, 65827, 164971, 65957, 28563, 85623, 90120, 237297, 40503,
    67672, 302593, 250529, 265318, 28633, 115425, 113063, 26186, 44748, 131282, 282103, 231570,
    204975, 35189, 361156, 264527, 283862, 133104, 134520, 189752, 296605, 288551, 237582, 50084,
    88199, 27244, 277854, 281447, 142982]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [37183, 37193, 22403, 37306, 127240, 40784, 88, 29888, 22854, 222134, 30015, 37273, 38283,
    22924, 257835, 234819, 37251, 34442, 164574, 23317, 29941, 82084, 63319, 374, 37601, 23466,
    53124, 151905, 75636, 1596, 1254, 23192, 24479, 119831, 48394, 154055, 37289, 30074, 65957,
    121080, 112151, 30262, 109821, 22821, 76619, 41196, 41324, 49886, 91069, 243052, 127573,
    31499, 80444, 118914, 65827, 164971, 120872, 78169, 101218, 234993, 302593, 250835, 30469,
    190312, 25834, 25919, 201018, 44684, 26186, 44748, 179726, 308269, 133104, 292600, 343561,
    223294, 50084, 237588, 88199, 50530, 130920, 339747]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [40269, 50685, 63, 201, 22345, 127240, 88, 27590, 22924, 34785, 50244, 37865, 23466, 23007,
    23013, 155275, 23317, 28000, 34833, 37884, 24479, 275261, 31334, 164574, 131179, 82084, 3219,
    23500, 866, 222260, 23164, 127573, 65825, 164971, 112151, 53142, 85623, 176525, 24230, 25999,
    76619, 76136, 64222, 64572, 31465, 40466, 112002, 226242, 303831, 13015, 41626, 137478, 28563,
    77441, 40503, 25593, 92403, 30469, 250529, 58987, 176988, 122387, 28633, 25919, 159298,
    121918, 24208, 26186, 291571, 45466, 251565, 282103, 264527, 308269, 133104, 189752, 269610,
    288551, 237582, 50084, 151467, 27244, 277854, 281447]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [37183, 37193, 22345, 37833, 37306, 63115, 29888, 40784, 37273, 30973, 34739, 235639, 38283,
    22924, 91678, 37251, 63319, 37865, 22710, 82084, 75636, 34799, 257835, 202254, 29941, 235649,
    99556, 119831, 34282, 37601, 151905, 34442, 1596, 37894, 85623, 374, 37580, 76619, 100971,
    86832, 154055, 31499, 153760, 65957, 112151, 215373, 30262, 109821, 37696, 29310, 34847,
    37884, 104573, 49886, 243052, 118924, 121080, 87240, 101218, 234993, 38019, 237297, 115092,
    235799, 148288, 30469, 190312, 26186, 283862, 134520, 189752, 296605, 343561, 288551, 223294,
    237582, 237588, 88199, 339605, 47802, 277854, 339959]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [32, 221774, 219399, 29817, 63, 27448, 80, 22370, 75495, 101, 22855, 172, 185, 249186, 75698,
    23007, 396, 99645, 245, 27687, 266, 30040, 134808, 22419, 403, 261611, 83325, 85874, 48269,
    258497, 297, 319, 320, 351, 29890, 52944, 134056, 463, 242894, 104201, 152866, 620, 9819,
    274755, 501, 196957, 117793, 627, 163409, 161223, 689, 10339, 949, 963, 265277, 34831, 987,
    226129, 50803, 246941, 809, 203579, 85552, 35651, 55394, 35585, 1171, 38936, 64011, 1401,
    1043, 75825, 1068, 1264, 10283, 56187, 160580, 131714, 1014, 1382, 1536, 75876, 170498, 1189,
    1142, 226164, 1450, 1468, 1254, 235666, 219633, 76267, 1289, 219661, 200884, 134914, 1638,
    1648, 247058, 1152, 1610, 82237, 86321, 10013, 38561, 1567, 1571, 3219, 30184, 1299, 1343,
    104525, 1120, 23586, 120590, 1420, 160596, 11446, 336811, 89659, 1801, 1817, 89985, 28865,
    313370, 1859, 1884, 1919, 1920, 1958, 2006, 2026, 23784, 56909, 147138, 222529, 92209, 247422,
    293629, 122119, 203763, 138859, 181723, 36268, 101675, 4522, 3660, 43438, 3673, 210193, 3737,
    2841, 2185, 1717, 173698, 1742, 119751, 3317, 3359, 1849, 28897, 28926, 23634, 2378, 171127,
    155741, 232973, 173730, 137438, 166072, 90036, 3408, 92113, 1893, 2531, 42112, 1996, 2559,
    43132, 175656, 215481, 56861, 302544, 51451, 2051, 2076, 2640, 2671, 2080, 2111, 3507, 3535,
    137511, 151982, 134626, 191677, 260766, 225108, 191858, 2735, 275842, 105970, 90142, 306178,
    13167, 247204, 130508, 143324, 105171, 152133, 112608, 276489, 226893, 3584, 3609, 2757, 2780,
    78333, 4502, 112679, 232866, 226915, 300651, 3712, 222587, 231777, 171323, 3804, 2908, 3875,
    166338, 90285, 159543, 3923, 58547, 54183, 4697, 153374, 238132, 118367, 3008, 3029, 130113,
    148305, 3253, 3270, 92546, 11469, 53042, 1770, 3289, 137997, 2384, 2400, 290471, 3407, 211796,
    28967, 4377, 3452, 222516, 3491, 173465, 87211, 29055, 184224, 173478, 263326, 49680, 215540,
    101586, 35956, 53382, 57156, 314811, 220152, 296891, 56649, 165562, 54521, 12542, 242321,
    15221, 257607, 4425, 4442, 67853, 84241, 3850, 128418, 41810, 67969, 166375, 2949, 3973, 4665,
    4031, 166387, 253297, 4041, 293973, 4115, 220283, 4165, 198039, 4197, 11270, 11316, 172759,
    143303, 101245, 11398, 53397, 12511, 29108, 12041, 152782, 15353, 3833, 4618, 211886, 106382,
    3068, 156356, 307556, 318909, 299559, 330352, 106918, 68993, 78827, 349881, 192479, 238413,
    119603, 118972, 192577, 69282, 274524, 15692, 344224, 4869, 159886, 4899, 4922, 4953, 85735,
    115944, 222703, 216344, 15811, 296484, 238535, 5061, 43970, 177954, 341710, 203270, 5149,
    5177, 204116, 5206, 329976, 16190, 69908, 5279, 207911, 5288, 5354, 159972, 297947, 5498,
    5509, 216685, 5557, 5679, 329779, 291491, 17243, 236362, 295497, 132646, 140082, 40582,
    313652, 313938, 337738, 358627, 264158, 293322, 339397, 217112, 17427, 153906, 251326, 17446,
    353460, 6073, 6092, 59490, 6141, 6153, 6170, 6207, 6220, 71191, 308811, 340840, 6224, 267074,
    267096, 6256, 44948, 209592, 6300, 178863, 146173, 6336, 143591, 6380, 6405, 341540, 6426,
    6435, 6474, 6522, 302721, 193438, 26379, 123759, 349015, 343150, 6656, 6681, 6703, 162964,
    6709, 271666, 6826, 342482, 244924, 361767, 306028, 6882, 222988, 6908, 6921, 347768, 6995,
    314039]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [54257, 7055, 7059, 7078, 7100, 160232, 146206, 7120, 7167, 7178, 280530, 174488, 7221, 7244,
    7264, 7292, 26479, 317704, 277093, 353129, 338258, 358570, 162238, 153712, 179242, 72619,
    363977, 354126, 18488, 158176, 252008, 309479, 18582, 35146, 72654, 286061, 96111, 72658,
    312407, 245448, 189658, 18741, 337262, 248277, 320461, 269117, 241437, 273991, 72856, 130684,
    7935, 319633, 7948, 356708, 323853, 7952, 46381, 7980, 331672, 7996, 158387, 270836, 8067,
    325035, 152545, 277244, 8236, 288254, 8266, 46504, 8277, 194155, 8330, 133037, 335816, 194205,
    332190, 221026, 8441, 343455, 141298, 296011, 319048, 73073, 298821, 135761, 351977, 168832,
    324398, 46829, 8559, 179808, 313666, 8633, 174785, 290734, 152628, 350531, 8668, 245742, 8681,
    290738, 19534, 8703, 19572, 53778, 91330, 8741, 180181, 229301, 334163, 235381, 318006,
    117142, 141971, 126178, 316268, 97566, 352642, 318420, 33310, 363875, 107968, 113969, 62283,
    255311, 262980, 20485, 189808, 317243, 62407, 229495, 62436, 240711, 308420, 345364, 180534,
    20768, 108228, 294642, 264823, 352768, 266723, 20945, 230992, 210830, 205872, 338480, 246386,
    323283, 363656, 191541]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [9106, 22304, 27460, 40262, 63096, 9098, 22398, 29852, 27590, 214792, 112, 80338, 222134, 54893,
    52724, 40854, 22924, 117778, 91412, 33558, 100727, 22485, 22682, 127240, 119967, 37261, 9395,
    75777, 127292, 85374, 22710, 82084, 54991, 235933, 31133, 31327, 23206, 40948, 170018, 22949,
    137158, 525, 99943, 10149, 170318, 10073, 213684, 201542, 91492, 206198, 100243, 33677,
    234878, 120624, 23381, 76619, 89580, 120555, 160526, 832, 219992, 28000, 12312, 153159, 25226,
    54442, 36275, 112465, 162430, 226492, 54060, 104532, 64199, 87102, 91787, 23132, 23285, 10095,
    12985, 210110, 53094, 23984, 147460, 127642, 41626, 42138, 314745, 28514, 12360, 120851,
    121080, 2120, 131985, 25469, 267655, 105205, 317386, 159442, 14385, 119162, 291013, 68520,
    14620, 131415, 48730, 118305, 23235, 89329, 23679, 76321, 164712, 257063, 53027, 127708,
    109693, 10911, 265769, 23756, 49678, 114283, 263306, 101009, 287309, 170607, 100389, 143282,
    86064, 43162, 28952, 78148, 267535, 336462, 152098, 34544, 54461, 24527, 12407, 53142, 121560,
    137553, 236889, 232692, 25395, 42426, 132322, 247179, 15187, 147794, 93668, 15286, 81409,
    43296, 188821, 176588, 36342, 243556, 258806, 25663, 138655, 41845, 106404, 206477, 191739,
    4749, 138977, 242148, 183365, 267702, 35071, 189291, 318256, 302095, 338208, 313879, 49101,
    359026, 146076, 291571, 182311, 296783, 313970, 17466, 217160, 224591, 353767, 204572, 280368,
    95527, 290622, 336683, 279175, 209683, 300460, 79570, 18956, 72964, 245673, 269229, 274961,
    174686, 182591, 225508, 46754, 353177, 19604, 302425, 73289, 141440, 46949, 298923, 130200,
    20970]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [22287, 230804, 75451, 9129, 54373, 135, 22467, 40289, 9212, 219454, 137137, 22627, 48157,
    164271, 127113, 38283, 22787, 225997, 63281, 27647, 9804, 158983, 111882, 75908, 34226, 22720,
    23466, 170525, 137262, 31600, 120292, 35702, 48361, 240891, 28051, 127425, 41196, 120622,
    24367, 23983, 42105, 43144, 82420, 131179, 105963, 267547, 122204, 15321, 110170, 87566,
    121761, 43628, 48437, 80743, 55943, 10245, 120323, 37601, 131127, 38604, 267342, 10928,
    250929, 98483, 127718, 225745, 210076, 28196, 120817, 224870, 164971, 144179, 41701, 183618,
    14313, 12585, 105435, 145979, 154199, 93821, 93841, 279774, 195493, 43594, 156326, 115333,
    15615, 282833, 259232, 263826, 186804, 45248, 281844, 17628, 318682, 141082, 163944, 283886,
    26794, 162274]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [30942, 50684, 9142, 34164, 164239, 49501, 54911, 75848, 50711, 48192, 130256, 22498, 22787,
    63281, 9804, 158983, 9831, 242857, 127113, 38283, 111882, 75908, 240203, 234857, 144434,
    313289, 51285, 1671, 1234, 170377, 250929, 98483, 271129, 11787, 127101, 49519, 104149,
    214887, 80386, 88872, 159328, 127402, 41196, 120622, 34289, 215101, 266914, 28438, 1318, 1525,
    267547, 15321, 258798, 29205, 164310, 50740, 103518, 41261, 146788, 10694, 83396, 213709,
    41340, 151967, 265294, 164586, 166031, 210076, 166111, 11617, 262301, 164971, 265368, 219811,
    12553, 13138, 105963, 177301, 122204, 155106, 154199, 195493, 186804, 59316, 320910, 271546,
    355611, 362240, 178930, 206950, 141082, 346122, 141160, 314192, 237705, 280836, 314734,
    355152, 319110, 312568]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [40281, 34164, 230804, 22287, 75451, 75848, 164239, 219454, 48157, 22627, 63281, 54911, 229956,
    33830, 9804, 127113, 225997, 9611, 41226, 111882, 214887, 22720, 23466, 224204, 10694, 51051,
    9157, 183152, 215167, 37938, 146788, 34226, 1671, 28051, 10245, 120323, 34289, 266914, 127461,
    1525, 240203, 25097, 2197, 23983, 43144, 131179, 15321, 43361, 94187, 29205, 156326, 127101,
    240891, 10851, 38604, 164003, 267342, 213709, 164586, 250929, 81111, 225745, 127616, 210076,
    28196, 146604, 171212, 42169, 202567, 164971, 144179, 265368, 25299, 181524, 12553, 132345,
    66653, 136266, 177301, 43806, 257875, 105435, 93821, 250538, 110170, 279774, 206639, 195493,
    106397, 160748, 15625, 59316, 320910, 135517, 324946, 304332, 141082, 358039, 39926, 237705,
    163944, 286206, 96794, 314735, 355152, 8492, 265639, 328495]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [37191, 9142, 22287, 230804, 9129, 54911, 49501, 9212, 164271, 137137, 22787, 75848, 31274,
    75636, 158983, 38283, 27647, 109609, 222260, 75908, 104149, 34226, 170525, 48334, 146788,
    234885, 102343, 35282, 64029, 41397, 10694, 22720, 51285, 55943, 127425, 37601, 230894,
    266914, 28438, 1525, 234857, 146875, 35714, 24367, 42105, 82420, 267547, 289235, 132345,
    258798, 93841, 49519, 48361, 131127, 23928, 155485, 83396, 10928, 151967, 98483, 282537,
    42085, 161099, 65319, 327376, 210076, 28196, 166111, 147249, 224870, 249335, 164971, 144179,
    30262, 13138, 25484, 66653, 14313, 155106, 257875, 94187, 191368, 154199, 33766, 78397, 43594,
    121761, 115333, 173901, 267666, 272503, 186804, 206793, 355611, 337090, 362241, 261049,
    178930, 358084, 318682, 304332, 341960, 346122, 314192, 298607, 179664, 286206, 330084]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [27460, 40262, 30942, 50684, 9142, 34164, 163201, 164246, 143032, 52720, 40850, 127082, 164287,
    131336, 100621, 54911, 75848, 9415, 37653, 130256, 22498, 50719, 48200, 54991, 111882, 235933,
    75908, 85346, 9248, 9317, 164329, 120116, 200163, 127292, 85374, 203566, 262252, 144434,
    313289, 23466, 215101, 1318, 170525, 64111, 303389, 214702, 40940, 104149, 214887, 41098,
    160920, 89358, 10332, 31805, 51311, 249224, 164682, 127452, 34289, 88939, 28438, 75823, 31021,
    134585, 80386, 80491, 159328, 160526, 832, 258512, 134886, 252647, 196750, 161048, 86313,
    234878, 51285, 120624, 1671, 111564, 104430, 1234, 170377, 181387, 181321, 111928, 240203,
    183832, 234857, 164764, 160494, 23875, 99697, 111129, 10217, 87102, 23285, 56066, 54002,
    146788, 10694, 92101, 135074, 147303, 166192, 159319, 88872, 104773, 127402, 266914, 103518,
    41261, 1525, 10709, 219559, 35691, 181401, 162385, 284167, 80663, 144270, 236210, 92149,
    32227, 170693, 230716, 133984, 58043, 267655, 203693, 102743, 181572, 14505, 291013, 238101,
    192356, 105423, 101107, 99617, 164716, 257063, 53031, 127708, 114098, 32192, 213709, 151967,
    262661, 104283, 82395, 189932, 165273, 102846, 2359, 12164, 164208, 56733, 121927, 226324,
    162404, 266342, 98573, 24396, 185509, 120752, 2573, 56844, 164931, 261895, 30406, 262164,
    30111, 195311, 164997, 51782, 57815, 287103, 249090, 133735, 267547, 251064, 39017, 110014,
    222308, 197997, 115081, 176521, 207277, 164076, 15321, 251690, 161691, 92373, 105331, 135230,
    2810, 92407, 58351, 58366, 154199, 271316, 258798, 166313, 147627, 261519, 105498, 165702,
    114666, 68082, 195493, 110243, 29205, 114697, 106520, 200408, 90308, 122557, 76792, 49658,
    38503, 76229, 265339, 165161, 81111, 282537, 165257, 196267, 42085, 57665, 128061, 166111,
    303405, 57742, 53324, 165353, 252717, 42167, 39254, 25295, 265368, 284854, 203673, 165414,
    276379, 92231, 165443, 24479, 53124, 127780, 243179, 104876, 51883, 171308, 243193, 65593,
    32270, 297694, 132322, 247179, 318881, 93668, 222367, 58056, 135159, 226836, 122881, 337511,
    226996, 122911, 118185, 138481, 14355, 188821, 176588, 33988, 36342, 106099, 155956, 222445,
    118218, 181589, 106118, 160645, 222451, 115246, 201670, 52593, 119172, 30469, 106214, 306221,
    58959, 159559, 114627, 105509, 309521, 2966, 68686, 226625, 159267, 115359, 219901, 128563,
    48840, 291031, 231829, 122561, 273032, 160748, 353408, 15664, 184724, 303963, 267666, 4943,
    148567, 177943, 192614, 285493, 16160, 178107, 116196, 347239, 16448, 233379, 123370, 59316,
    345669, 144426, 320910, 340344, 327730, 271546, 268134, 285817, 351029, 337047, 6304, 283240,
    239029, 322317, 217160, 279422, 135491, 279175, 228313, 178930, 167887, 149908, 280574,
    341960, 60299, 321031, 185013, 361778, 234023, 334543, 302954, 223044, 346122, 321041, 128958,
    357068, 204909, 141160, 314192, 310198, 237705, 286180, 168662, 298725, 96794, 174732, 182591,
    223965, 302425, 229111, 231315, 117077, 133204, 130200, 296617, 107952, 188059, 347150,
    108101, 341607, 325446, 231121, 360005, 118738, 20970, 208830, 182857, 274734]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [40281, 37191, 22394, 29848, 22682, 127240, 164239, 49501, 112, 80338, 27590, 214792, 9395,
    75777, 185062, 91540, 22710, 82084, 119967, 37261, 35282, 183152, 146679, 9557, 230894, 89580,
    127461, 120555, 234885, 51051, 164310, 50740, 127101, 49519, 120451, 76289, 111084, 91838,
    12112, 101009, 28000, 12267, 147249, 43162, 153159, 90066, 48640, 25299, 203887, 215765,
    36275, 4477, 112465, 93159, 10204, 109710, 42022, 114356, 25125, 128033, 143151, 128066,
    99984, 322030, 50451, 200836, 31561, 173442, 135118, 147794, 25469, 226857, 105205, 12598,
    14399, 43296, 243785, 143371, 131415, 148004, 146076, 274590, 17466, 6121, 251390, 268274,
    212646, 179278, 204853, 205781, 79570, 72944, 72964, 96733]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [40281, 37191, 54825, 22446, 49457, 126979, 9166, 102348, 222134, 54893, 164239, 49501, 185062,
    91540, 35282, 183152, 234885, 51051, 119967, 37261, 9611, 109609, 230894, 160508, 23477,
    163075, 127461, 37960, 104407, 76654, 24015, 147181, 164310, 50740, 127101, 49519, 9470,
    127196, 102528, 10055, 55352, 120451, 76289, 309622, 51759, 33917, 238209, 242006, 12267,
    147249, 120677, 197923, 48640, 25299, 198180, 122925, 143335, 36274, 189119, 112464, 103631,
    58373, 34458, 120728, 64632, 109743, 210608, 184658, 128033, 307386, 185259, 128066, 50451,
    130440, 230025, 31561, 166262, 81348, 135118, 215765, 137848, 243785, 93159, 161754, 220201,
    265313, 53203, 66283, 274590, 163855, 182327, 267131, 123671, 179317, 196336, 315036, 72944,
    245633, 182810, 97741]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [40281, 22394, 22446, 126979, 27590, 54893, 164239, 102348, 112, 214910, 37938, 91540, 170155,
    164310, 37261, 183152, 9611, 146679, 28722, 51051, 129930, 119967, 63281, 163075, 89580,
    127461, 114157, 76654, 120393, 147158, 159440, 82084, 127101, 222238, 10055, 10073, 10094,
    250929, 91838, 33909, 303620, 12267, 120677, 25299, 122925, 215765, 36274, 189119, 4477,
    93159, 34458, 104407, 120451, 184658, 12152, 281768, 128066, 99984, 1948, 50451, 130440,
    230017, 31561, 42389, 81348, 135118, 147794, 226857, 43296, 143371, 161754, 131415, 148004,
    265313, 13640, 274891, 219880, 191739, 257654, 66283, 156699, 44022, 183954, 146076, 186869,
    274590, 249785, 244847, 251390, 268274, 274816, 318703, 212646, 179270, 196336, 79556, 204853,
    362569, 315036, 363434, 72944, 245633, 72964, 146323, 239886, 97741]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [37191, 29848, 54825, 49457, 214792, 222134, 49501, 9166, 80338, 38332, 41397, 185062, 83413,
    50740, 119967, 35282, 109609, 9557, 184576, 234885, 63336, 22787, 37261, 230894, 48378, 23477,
    37960, 120555, 86971, 87396, 14622, 22710, 49519, 170300, 170318, 104533, 102528, 111084,
    98483, 51751, 242006, 147249, 170451, 48640, 198180, 203887, 215765, 112464, 103631, 93159,
    120728, 160508, 76289, 210608, 128033, 307386, 185251, 128066, 190127, 197959, 3567, 31561,
    173442, 166262, 104007, 147794, 226857, 105205, 12598, 137848, 43296, 243785, 143371, 38035,
    66908, 209146, 220201, 41845, 156260, 53203, 69233, 52165, 350377, 70839, 274590, 163855,
    17466, 182327, 17517, 6113, 339862, 251390, 123671, 324244, 249899, 245341, 296706, 204853,
    205781, 79570, 198923, 72944, 309293, 96733, 182810, 20505]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [40281, 27460, 30942, 22398, 27590, 34164, 9142, 75545, 54893, 112, 127240, 164246, 164239,
    75777, 214910, 127082, 40850, 111882, 158853, 164287, 131336, 54991, 48200, 52724, 9248,
    100727, 75848, 129930, 130256, 54911, 22710, 63281, 164310, 82084, 85346, 214887, 9611, 64111,
    303389, 22738, 9804, 146679, 120292, 119967, 9782, 197259, 127292, 144434, 22951, 183152,
    1318, 10332, 181321, 127101, 120451, 181387, 104149, 111564, 249224, 213709, 51051, 111930,
    31805, 23466, 832, 265294, 86315, 91838, 183834, 28722, 104773, 10204, 34289, 37938, 10073,
    10694, 240203, 35691, 181401, 80386, 120624, 159328, 130276, 222238, 104430, 23381, 64199,
    89580, 23285, 114157, 104355, 250929, 153159, 226368, 1671, 39137, 135058, 10245, 120323,
    23679, 101105, 22899, 63777, 215101, 127461, 41261, 127708, 56066, 76654, 1525, 164003,
    146788, 119582, 164586, 120677, 164984, 164997, 133984, 36275, 159440, 43361, 251690, 291013,
    105331, 112465, 36077, 226492, 159319, 99943, 134585, 88872, 127402, 99617, 120622, 164712,
    10221, 53031, 114356, 34954, 12112, 101009, 303620, 30234, 12267, 144270, 92101, 162404,
    98573, 128057, 86064, 1948, 43162, 65851, 170693, 28514, 50451, 262164, 265368, 34964, 249090,
    25299, 65593, 135118, 231457, 147794, 203756, 267655, 135159, 226836, 197997, 161311, 203693,
    215765, 137856, 14399, 15321, 58253, 4477, 106094, 106099, 181589, 238101, 92403, 105423,
    161754, 148004, 171442, 195493, 118305, 29205, 144722, 156326, 219901, 48879, 27865, 104532,
    266914, 165161, 81111, 54065, 225745, 93600, 65335, 84136, 57697, 303401, 281768, 99984,
    165353, 42167, 262301, 290648, 181435, 80676, 276379, 200836, 133735, 92231, 40399, 35776,
    41758, 258570, 42389, 236889, 181524, 131985, 132322, 156571, 247179, 89673, 267468, 93668,
    222367, 25546, 226857, 337511, 226996, 215752, 185956, 250948, 252889, 164076, 177301, 122204,
    81409, 188821, 176588, 33994, 257875, 36342, 155956, 143371, 81435, 160645, 131415, 154199,
    258798, 166320, 28310, 147627, 265313, 105566, 115359, 128563, 191739, 160748, 156699, 183365,
    267702, 309614, 241807, 16091, 171785, 347239, 352921, 233379, 123370, 146076, 59316, 178742,
    345061, 144426, 186869, 320910, 340344, 327730, 274590, 271546, 268134, 273489, 140162,
    291773, 193321, 351029, 6304, 337065, 309546, 283221, 71345, 268274, 291840, 274816, 239029,
    193678, 354931, 351614, 223016, 128832, 304332, 319475, 318703, 212646, 179278, 198869,
    254680, 252042, 79556, 204853, 286106, 141082, 124950, 362569, 274013, 249986, 269192, 72964,
    141160, 245673, 358039, 237705, 168662, 199150, 96794, 280836, 314735, 355152, 292258, 265639,
    146323, 19604, 302425, 231315, 352153, 361539, 108101, 299133, 312568, 341607, 208830, 270885]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [9106, 40262, 22287, 63096, 29848, 214792, 22682, 80338, 9157, 33558, 219454, 31133, 33521,
    117778, 119823, 33586, 525, 229956, 33830, 91540, 170377, 127113, 127327, 225997, 53990,
    164660, 224204, 22627, 31327, 51285, 76321, 91041, 54060, 38604, 120555, 10911, 219559,
    130451, 105435, 78520, 40948, 170980, 89329, 10165, 34484, 270276, 267535, 230716, 2701,
    200829, 24519, 121560, 144499, 118185, 32294, 138064, 263284, 68520, 338072, 14741, 123040,
    177747, 289355, 348352, 135517, 140427, 334880, 315617, 17989, 292211, 18758, 46314, 79570,
    350245, 39926, 182591, 8492, 130200, 328495]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [40262, 37653, 126979, 75908, 50711, 143033, 200158, 83240, 313293, 100621, 170377, 120393,
    214702, 91540, 262252, 234857, 120116, 40967, 200163, 53988, 127452, 10094, 51285, 127356,
    164660, 1234, 63969, 163075, 87102, 104407, 176357, 34484, 166742, 230716, 94187, 41098,
    51661, 160494, 1037, 10165, 155264, 164682, 257063, 184658, 165273, 42085, 162385, 236210,
    128123, 147158, 31748, 110014, 58147, 105429, 13640, 231829, 40940, 164764, 251613, 41371,
    76229, 23863, 99697, 103518, 224204, 219559, 41501, 196267, 152748, 56303, 121927, 128010,
    24396, 28222, 53324, 185509, 164931, 201608, 51767, 230017, 219811, 287103, 133683, 81348,
    318881, 58043, 58056, 115081, 176521, 14355, 290602, 232830, 155106, 161691, 222451, 119172,
    114620, 105498, 211927, 257654, 66283, 122557, 17291, 190731, 285817, 337047, 347276, 322317,
    167887, 315617, 187387, 18551, 321031, 196336, 334543, 46314, 346122, 359837, 35173, 345633,
    182591, 130200, 347150]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [127016, 119978, 126979, 119823, 33830, 9157, 219454, 33521, 30997, 200158, 31327, 117778,
    143033, 83240, 22627, 33586, 229956, 170377, 185194, 100621, 91540, 120393, 127113, 127327,
    225997, 120116, 53988, 10165, 143060, 40967, 185117, 127356, 127452, 163075, 155478, 176357,
    41450, 51661, 85870, 170980, 1037, 89329, 155264, 76321, 10021, 41371, 63969, 10094, 224204,
    10909, 120263, 219559, 160636, 284391, 275800, 58147, 43806, 105429, 14741, 29185, 13640,
    78520, 23648, 83738, 64690, 49658, 241192, 41246, 10451, 103518, 38604, 89423, 34484, 161048,
    41501, 196267, 152748, 242270, 56303, 128010, 86393, 152012, 24519, 121560, 133683, 318883,
    34990, 115054, 14261, 32294, 138064, 14353, 263284, 232830, 176566, 222451, 68520, 176619,
    88516, 338072, 328688, 289355, 167887, 135517, 315617, 187387, 18551, 321031, 334543, 18758,
    230940, 46314, 232127, 346122, 35173, 61179, 288299, 218841, 328495, 194644]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [40262, 63096, 50684, 214792, 29848, 22682, 80338, 50711, 75908, 235933, 31133, 37261, 143032,
    31327, 85374, 229956, 313289, 100621, 262252, 234878, 1234, 170377, 22627, 127113, 120116,
    91540, 127452, 234857, 9557, 51285, 163075, 87102, 28438, 160494, 89329, 76321, 164682,
    109710, 160526, 219559, 314745, 90066, 230716, 128123, 31748, 13138, 43296, 93159, 231829,
    122561, 164764, 257063, 120555, 10911, 166031, 2359, 53324, 12284, 143151, 32227, 219811,
    287103, 121560, 144499, 318881, 25469, 267547, 115081, 105205, 163516, 232830, 155106, 118218,
    119172, 114620, 4943, 6121, 337527, 322317, 18551, 321031, 361778, 334543, 79570, 346122,
    182591, 130200]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [37191, 40262, 50684, 29852, 214792, 9142, 34164, 90939, 222134, 80338, 22682, 163201, 49501,
    9395, 38332, 143032, 52720, 75908, 27918, 164287, 131336, 235933, 50719, 40854, 85346, 22485,
    54911, 63336, 22498, 75848, 82084, 22787, 50740, 22710, 9248, 104149, 109609, 64111, 303389,
    9504, 158983, 9557, 35702, 37261, 226008, 176297, 85374, 170028, 35282, 313289, 215101, 89358,
    181387, 49519, 76289, 181321, 214887, 104430, 164682, 234885, 151967, 183832, 51311, 170525,
    160526, 252645, 41340, 111084, 111928, 184576, 159319, 109710, 170318, 28438, 41397, 146788,
    35691, 234857, 181401, 234878, 80386, 25078, 159328, 111564, 170300, 76619, 48378, 87102,
    23132, 120555, 261453, 98483, 28000, 170626, 51285, 120531, 104928, 55943, 37601, 76321,
    22899, 99617, 63777, 230894, 111129, 266914, 23477, 103518, 257063, 1318, 155485, 41276,
    10694, 83396, 242002, 121927, 236210, 256266, 289235, 251064, 267655, 222308, 210175, 36275,
    112465, 14620, 162430, 88872, 104773, 10149, 80491, 127402, 101107, 41196, 164716, 53027,
    54006, 42022, 238040, 41545, 80663, 101009, 23984, 128033, 266342, 166111, 185509, 147249,
    166134, 43162, 170449, 76957, 90066, 48640, 30406, 30111, 25291, 230716, 147303, 152098,
    197959, 51883, 25469, 267547, 185631, 203887, 135159, 226996, 222393, 176525, 203693, 12598,
    137848, 102743, 231498, 43296, 243785, 196827, 291013, 181589, 106118, 2810, 195444, 87490,
    105423, 93159, 154199, 48730, 258798, 234949, 112729, 93841, 58959, 119245, 38587, 10095,
    1525, 265339, 282537, 42085, 166031, 41594, 166080, 153299, 53324, 143151, 120752, 165353,
    224870, 35747, 51223, 173436, 13055, 284570, 284850, 3567, 173442, 92231, 25330, 42260,
    201644, 12405, 30262, 133688, 104007, 132322, 247179, 318881, 13138, 105963, 15187, 66653,
    93668, 112441, 226857, 337511, 122911, 105205, 186007, 119162, 37692, 188821, 66811, 176588,
    36342, 101279, 106099, 13423, 222445, 138520, 143371, 160645, 250835, 2827, 58366, 306221,
    42533, 41845, 309521, 195493, 38894, 29205, 222596, 114697, 53203, 138977, 319189, 183921,
    267666, 52165, 189291, 16160, 116196, 148779, 182009, 107371, 123336, 70839, 157332, 186804,
    295514, 182311, 206793, 103180, 291686, 17466, 271546, 6121, 334007, 213914, 339862, 251390,
    123633, 355611, 145420, 362241, 261049, 324244, 279175, 209683, 178930, 149908, 315596,
    206950, 341960, 190896, 295779, 124687, 343323, 321031, 317742, 96081, 302914, 361778, 296706,
    234023, 292211, 205781, 269003, 223044, 79570, 346122, 60865, 361406, 321041, 198923, 357068,
    204909, 72944, 141160, 314192, 310198, 242524, 356097, 345276, 223114, 286206, 362514, 311297,
    309293, 96733, 117077, 319110, 107952, 293511, 191531, 231121, 74321, 118738, 108314]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [22304, 27460, 230804, 9098, 22394, 27590, 127240, 112, 102343, 91412, 9212, 31327, 40842,
    22924, 35309, 9440, 137158, 31274, 75636, 185062, 1234, 38283, 48285, 27647, 24260, 28714,
    48334, 137137, 31133, 1671, 23679, 23055, 131127, 89580, 91787, 109693, 10709, 128013, 14313,
    53162, 23206, 51654, 23235, 23351, 10730, 287309, 144270, 303247, 25215, 42182, 54453, 42426,
    105226, 317386, 250820, 115246, 39501, 99686, 226594, 88747, 78567, 330392, 123384, 146076,
    359803, 71345, 146189, 217160, 337090, 358084, 46364, 351134, 298607, 53708, 96706, 19254,
    96754, 330084, 20970]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [27460, 9415, 49457, 111882, 48192, 127083, 209100, 104227, 144438, 100623, 1234, 86971, 40940,
    185062, 203566, 240203, 120116, 200163, 164405, 24262, 104533, 88939, 1006, 28714, 1671,
    160508, 170377, 111142, 37960, 23285, 237739, 10730, 144270, 188964, 132345, 164764, 160920,
    170991, 136963, 23351, 27874, 249224, 127708, 210608, 82395, 308649, 195327, 87396, 42167,
    32227, 133984, 14311, 92373, 215809, 38035, 159559, 214702, 160494, 103919, 100953, 38503,
    41237, 23875, 41261, 48334, 10709, 51738, 165257, 1834, 12101, 12164, 185251, 11617, 2573,
    261726, 39220, 164997, 130452, 57815, 51813, 276379, 249090, 258561, 166262, 138385, 198165,
    12553, 39017, 122881, 33988, 14505, 118218, 135230, 52593, 92407, 220201, 261519, 202693,
    156260, 159267, 200408, 88782, 123384, 59316, 289366, 354858, 178755, 251369, 350181, 351029,
    123671, 322317, 217160, 60299, 185013, 356926, 334543, 331365, 201916, 286180, 19254, 360005,
    20970]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [27460, 9098, 30942, 27590, 22394, 127240, 112, 48192, 111882, 54991, 31327, 119967, 127082,
    31133, 127292, 144434, 31274, 100623, 203566, 120624, 1234, 170377, 137137, 38283, 185062,
    200163, 88939, 240203, 146679, 1671, 34289, 37960, 23285, 164764, 23235, 23679, 249224, 10204,
    832, 10709, 12112, 210110, 144270, 308649, 195327, 147794, 215765, 177301, 159559, 114627,
    160494, 89580, 127708, 109693, 162385, 11617, 2573, 56844, 262301, 276379, 131115, 200836,
    42426, 198165, 12553, 58056, 14399, 15321, 250820, 33988, 135230, 191934, 131415, 159267,
    88782, 273032, 146076, 59316, 350181, 351029, 6304, 322317, 217160, 326789, 179278, 334543,
    20970]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [37306, 98456, 49457, 35309, 75636, 102343, 9212, 40842, 83106, 209100, 31133, 22924, 127083,
    104227, 137137, 9440, 31274, 1234, 86920, 100623, 185062, 86971, 38283, 48285, 27647, 200163,
    24260, 23351, 50847, 164405, 9638, 1006, 88939, 37960, 164008, 237739, 25245, 51654, 170991,
    1596, 136963, 23235, 27874, 23679, 75895, 100953, 104533, 111142, 48334, 109693, 10709,
    203629, 249079, 146448, 290403, 25484, 14311, 215809, 276499, 38035, 53162, 78567, 11042,
    101080, 76592, 76792, 100826, 23868, 131127, 143112, 76136, 41253, 134886, 10730, 51738,
    165257, 215679, 261726, 12348, 39220, 130452, 165435, 54453, 258561, 42426, 198165, 186145,
    122881, 248950, 105226, 317386, 34921, 51904, 115177, 185682, 33988, 39501, 52593, 99686,
    226594, 189310, 94978, 123384, 232433, 59316, 289366, 251369, 350181, 351029, 146189, 322317,
    306620, 45561, 46364, 298607, 286180, 19254, 20318, 330084, 108067]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [63, 22287, 9106, 40281, 52527, 22398, 88, 29848, 27590, 164239, 9157, 9170, 134808, 33521,
    249186, 219454, 27658, 153147, 206198, 52946, 164310, 22627, 27687, 22710, 82084, 232487,
    54893, 33558, 52724, 127113, 117778, 320, 27631, 100727, 54991, 225683, 9496, 127292, 33586,
    38296, 119967, 33830, 85828, 52555, 31327, 225997, 49538, 63663, 229956, 29921, 127180,
    242894, 170028, 232379, 459, 485, 31169, 48189, 275272, 111828, 173135, 91611, 63601, 9804,
    9813, 1567, 55966, 31188, 63489, 28051, 104532, 83220, 91041, 120622, 10291, 23013, 226164,
    267342, 120292, 219559, 134105, 164586, 85870, 10245, 23168, 265294, 250929, 31663, 240203,
    225014, 98500, 31401, 100359, 10165, 1420, 127708, 10073, 10995, 76504, 272801, 51051, 127573,
    1648, 120624, 37938, 38604, 81063, 28064, 64232, 10505, 181405, 37335, 23192, 10415, 10021,
    11084, 33677, 83383, 741, 120323, 33856, 119582, 203579, 64208, 213709, 76321, 1043, 237111,
    876, 54060, 23466, 1500, 1511, 11109, 109638, 10851, 99943, 64011, 89329, 23679, 40385,
    183618, 35776, 332922, 265769, 23756, 51729, 2026, 153159, 215458, 76957, 11657, 222036,
    28514, 12362, 260766, 24479, 38650, 35956, 50397, 53142, 121560, 121252, 29108, 197462, 42426,
    112209, 271270, 3266, 170422, 114356, 155686, 4363, 34954, 1817, 12131, 11577, 23983, 225745,
    12164, 127734, 98573, 57684, 270276, 43162, 42130, 131922, 146604, 65806, 25245, 229998,
    145883, 290648, 130451, 120851, 134626, 54440, 2120, 131179, 25322, 50640, 181524, 83840,
    28581, 243362, 284196, 93662, 147794, 25469, 15246, 209275, 100043, 185956, 32294, 31927,
    39386, 4735, 156326, 118344, 105566, 226492, 121836, 90359, 15026, 165917, 177462, 57566,
    77822, 121898, 163659, 170408, 159088, 159174, 12112, 12985, 210110, 293943, 284391, 41450,
    23638, 127616, 258424, 103972, 128029, 128057, 196623, 12297, 24406, 25188, 42169, 65851,
    4377, 120995, 2640, 56413, 200829, 3567, 87437, 224461, 25386, 104007, 90120, 15180, 163144,
    25485, 122082, 135030, 13247, 293629, 89687, 203763, 176525, 138859, 176541, 290807, 293889,
    36275, 303131, 14463, 213796, 106094, 13431, 338072, 93821, 295107, 50465, 258830, 206639,
    173531, 153374, 24643, 263403, 112862, 340234, 222596, 41915, 230724, 39077, 170923, 166505,
    118422, 24157, 160672, 15107, 145741, 15566, 39711, 53005, 42012, 25956, 162447, 12960, 99096,
    42091, 56270, 101009, 53092, 84136, 162404, 127642, 240328, 57883, 236889, 105993, 93668,
    15286, 36232, 230075, 15321, 43806, 14419, 176588, 4425, 14493, 250474, 68520, 28310, 51529,
    87566, 216049, 14741, 118097, 68686, 171438, 38895, 106397, 303805, 166426, 294871, 256365,
    68807, 87639, 25797, 28648, 29280, 24783, 32067, 200949, 171621, 77665, 85980, 106688, 154411,
    25898, 43706, 137010, 29379, 130574, 25927, 159298, 25001, 14105, 24208, 32158, 14172, 143187,
    251774, 122016, 156571, 159442, 2747, 99767, 267379, 232830, 232744, 144535, 67000, 32464,
    13764, 39621, 118939, 13782, 89831, 13893, 81528, 110295, 156487, 105768, 285242, 106725,
    36487, 54197, 324886, 249540, 160748, 160752, 159714, 262365, 265452, 227181, 274524, 4899,
    267702, 139251, 286936, 329951, 139270, 15779, 285471, 139452, 166981, 15999, 345797, 267055,
    178046, 154583, 69726, 16038, 348214, 253678, 363495, 5257, 214482, 148795, 346256, 350982,
    319005, 259262, 297947, 223901, 220465, 360093, 216766, 267961, 113204, 291333, 278483,
    294080, 52270, 331341]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [300862, 278130, 204301, 335573, 52661, 273368, 167678, 338237, 157127, 87908, 107671, 332034,
    227871, 347429, 26184, 17028, 139929, 17061, 270463, 326657, 254070, 94919, 26261, 32848,
    146076, 95047, 17251, 317637, 140054, 344366, 313652, 95090, 289355, 296783, 17437, 353460,
    217129, 348030, 313994, 7031, 135517, 299840, 324500, 324946, 193678, 330654, 7078, 351614,
    128832, 17888, 157770, 130668, 161502, 128905, 212646, 240919, 315617, 187090, 298374, 187117,
    322442, 26502, 26524, 124165, 191322, 72109, 228517, 298430, 313767, 337604, 162209, 150157,
    278813, 268569, 72421, 237678, 355997, 46115, 254565, 124399, 289794, 237230, 39875, 128937,
    187309, 332690, 236421, 60220, 46294, 271869, 124629, 273877, 32977, 152957, 153712, 338279,
    179257, 179278, 158176, 136367, 362256, 245386, 140895, 293672, 296583, 338299, 35146, 317740,
    190917, 185013, 184452, 152520, 353503, 362819, 96180, 235338, 346309, 79541, 338318, 228804,
    18758, 141082, 270990, 124950, 310161, 338343, 259931, 212941, 46336, 350245, 46364, 254801,
    46371, 143738, 282049, 315036, 269229, 358221, 297073, 130708, 61158, 125144, 228867, 61179,
    39926, 351695, 163944, 286222, 311624, 179689, 199150, 199172, 241876, 199201, 223150, 8453,
    194246, 332720, 324599, 298840, 8492, 323175, 161215, 26794, 8512, 46829, 26818, 363188,
    172306, 130762, 162274, 73172, 144065, 298887, 19599, 19610, 61533, 79848, 218449, 174961,
    292550, 298975, 73578, 8877, 20175, 338392, 182698, 277571, 20198, 54764, 73736, 81971,
    357131, 225003, 20279, 73802, 286446, 99399, 340657, 141872, 141930, 107889, 251447, 269527,
    129059, 308343, 345535, 269551, 320154, 199420, 260309, 119453, 324066, 194517, 85080, 338446,
    315958, 338452, 188140, 229495, 246311, 239833, 328495, 362435, 274351, 210830, 325195,
    231955, 239895, 237582, 50086, 74413, 21100, 225540, 62571, 47461, 102111, 194754, 184524,
    62679, 235419, 40121, 230555, 21430, 126570, 52431, 199714, 180798, 266898, 136003, 184839,
    219110, 361875, 21583, 307211, 363820, 133458, 21688, 27270, 169589, 277838, 331188, 182911,
    173011, 313576, 188360, 181091, 213622, 34138, 29701, 327513, 30875, 21911, 335480, 336100,
    311432, 338603, 318200, 37136, 131001, 338621, 338625, 49424, 296405, 63021, 229937, 22252]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [88365, 32, 40269, 127016, 27483, 27498, 164264, 131337, 75451, 37563, 9129, 164286, 31061,
    22467, 114049, 31054, 80280, 119843, 158886, 31133, 9082, 9296, 22854, 63281, 55102, 127240,
    119869, 9333, 352, 201, 23091, 22720, 52933, 30997, 75785, 9212, 34230, 23206, 127313, 27606,
    127198, 91639, 23007, 37662, 271067, 234884, 185117, 309379, 91463, 83751, 33884, 219410,
    103399, 507, 211015, 9653, 159339, 525, 302062, 231172, 25078, 164003, 91068, 144462, 89285,
    85375, 296679, 76050, 64572, 197397, 35349, 131672, 10180, 240891, 55943, 35585, 41043,
    260689, 23381, 196734, 24041, 55054, 31281, 3219, 38480, 55643, 1486, 31584, 23132, 10048,
    1717, 54404, 165443, 41701, 11792, 25395, 56657, 115118, 49575, 51317, 10451, 11418, 176437,
    11465, 119105, 226308, 98546, 12153, 93600, 170612, 28196, 100389, 137478, 145918, 173776,
    336784, 134951, 135090, 127839, 35802, 309705, 112295, 25488, 122121, 14349, 13305, 267486,
    39475, 203418, 93835, 177358, 93885, 58578, 80743, 1036, 23055, 1254, 11128, 65069, 99720,
    89959, 161099, 127718, 82584, 2400, 327383, 31703, 211352, 166072, 147461, 103831, 36187,
    2559, 39300, 38993, 29075, 38873, 36213, 143303, 176498, 12480, 12007, 25439, 66616, 138416,
    191890, 135176, 131400, 143324, 185976, 147564, 121653, 13349, 43323, 159481, 155109, 39424,
    14464, 181749, 147600, 270955, 122963, 114568, 128400, 135257, 128422, 48594, 12701, 29205,
    198019, 3063, 25919, 302609, 43025, 121918, 24230, 25999, 147748, 25071, 14185, 156771,
    348083, 300363, 139129, 333007, 186312, 195561, 115889, 204026, 339141, 110456, 15831, 263629,
    44037, 162054, 174371, 320895, 251980, 264049, 40582, 356666, 123440, 299864, 128880, 124113,
    325649, 17989, 315673, 26595, 131267, 100214, 322540, 305227, 217837, 180280, 361539, 130200,
    196004, 20518, 74161, 103335, 265686, 349753, 20976, 314379, 21203, 133332, 126473, 151586,
    332258, 341782, 85189, 136850, 250264, 355240, 151709, 27244, 133450, 223533, 360973, 22022,
    22083, 256199, 22211]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [230804, 246893, 22345, 9098, 50685, 63115, 75495, 27561, 9391, 101, 100680, 9395, 27525, 40476,
    119926, 129420, 183137, 129402, 75876, 63096, 119882, 320523, 127561, 55387, 25330, 41119,
    165185, 144274, 252344, 30301, 51304, 63917, 155275, 10221, 76369, 257576, 38991, 121466,
    81309, 13091, 12041, 203738, 105952, 122147, 308859, 40522, 114545, 135049, 121813, 132592,
    201003, 15504, 115572, 84032, 107221, 16357, 139962, 52297, 86553, 204641, 124527, 126234,
    269678, 21548, 47708, 22037, 191571]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [221774, 27460, 29817, 90902, 9098, 22345, 119900, 27561, 63096, 27448, 101, 119926, 30040,
    129930, 351, 49535, 104201, 127536, 27525, 119823, 48269, 75876, 10094, 832, 183196, 34990,
    181778, 1401, 1571, 41119, 1468, 219633, 114157, 160949, 165306, 38991, 215740, 105952,
    256319, 131415, 135049, 67914, 54172, 156276, 59009, 224184, 156699, 234453, 175173]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [90902, 40777, 246893, 50685, 22345, 119900, 30040, 89215, 127055, 27561, 27525, 127033, 27448,
    129420, 119926, 119823, 40476, 170001, 75876, 41119, 32261, 48269, 127536, 320523, 114157,
    10094, 34492, 120165, 252344, 111612, 128211, 123312, 1401, 127561, 64493, 10221, 170324,
    165185, 281768, 38991, 121466, 105952, 128230, 181778, 135049, 278043, 118125, 121813, 224184,
    128643, 77135, 5232, 174333, 139962, 123977, 86553, 236929, 129806, 307964, 352251, 53890,
    281688, 260680]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [230804, 9098, 22370, 158850, 54849, 75495, 101, 27561, 30040, 83271, 27525, 100680, 9395,
    85427, 63096, 183136, 23164, 91787, 129420, 158983, 55293, 83247, 219661, 10095, 244, 48269,
    9683, 9978, 10149, 127561, 210076, 87211, 24060, 30301, 1638, 1571, 170318, 219633, 303831,
    257576, 13091, 281777, 12041, 215740, 308859, 256319, 114545, 131415, 32458, 28321, 121813,
    115572, 14042, 16357, 349570, 217860, 310833, 62552, 47704, 232355]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [221774, 32, 29817, 219399, 27460, 30942, 127016, 27483, 27448, 75451, 9129, 164246, 22562, 101,
    48200, 30997, 127240, 127082, 75785, 185, 246941, 351, 146651, 129930, 63281, 29890, 111882,
    214887, 83325, 48269, 119823, 127327, 127101, 257027, 134056, 158886, 146663, 620, 136638,
    396, 30040, 183152, 120263, 40850, 181292, 22949, 185117, 184601, 279015, 963, 35651, 49535,
    9611, 34484, 181321, 35585, 28722, 53990, 63777, 104201, 86321, 1343, 31805, 1401, 111556,
    219633, 164003, 86315, 127536, 22841, 249224, 10204, 23381, 76267, 219661, 237902, 120677,
    132255, 122121, 160580, 75876, 83738, 75825, 55643, 222238, 76619, 1152, 52979, 1468, 1189,
    82237, 10094, 43144, 134975, 235512, 2051, 133984, 247179, 203756, 226996, 250948, 197997,
    161311, 58147, 1671, 135058, 22899, 41246, 23132, 23285, 109979, 114157, 832, 171127, 2414,
    147461, 100389, 173413, 164997, 2111, 147138, 276379, 3546, 200836, 173465, 87211, 12542,
    215740, 115054, 13167, 25546, 135159, 226836, 101629, 210185, 281803, 2780, 181749, 251690,
    4502, 130534, 160645, 131415, 210001, 4687, 4697, 29205, 39568, 78520, 3029, 220283, 105592,
    200884, 1571, 183534, 1068, 10451, 10221, 165145, 81111, 41501, 64930, 275800, 93600, 12267,
    232973, 173734, 57697, 166072, 121280, 281768, 197950, 121384, 188936, 164984, 56909, 131527,
    191677, 92209, 170723, 25299, 165443, 127498, 38991, 24519, 127839, 172759, 65593, 12041,
    131985, 135118, 284329, 247204, 267655, 207259, 263284, 177301, 235015, 192301, 3584, 176885,
    226566, 43361, 78333, 3641, 36342, 112679, 176619, 3737, 211080, 250538, 225124, 2951, 59009,
    166886, 4665, 159263, 132094, 42666, 13653, 41873, 28321, 3008, 42780, 128563, 263419, 333385,
    156699, 119603, 177747, 69282, 344224, 186312, 309614, 15827, 238576, 16190, 123370, 140003,
    295497, 59316, 40582, 320910, 347757, 275454, 140427, 135589, 223035, 325649, 353129, 363977,
    194058, 152821, 179282, 352430, 179328, 46314, 232127, 179466, 269117, 241437, 363452, 323856,
    174686, 163922, 237705, 61437, 96837, 8559, 130728, 130182, 352153, 191109, 73908, 180240,
    246164, 361539, 316268, 316280, 62283, 180374, 20612, 218841, 308420, 213352, 180610]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [88365, 90902, 40269, 126979, 119900, 22855, 31061, 23007, 525, 22370, 164264, 23091, 22720,
    163403, 164286, 231172, 219410, 9212, 23206, 144462, 161293, 127718, 137356, 13141, 105952,
    99645, 1536, 240891, 127695, 222215, 1486, 10048, 23396, 155478, 197649, 183196, 90036,
    336784, 143303, 133683, 309705, 112295, 138416, 34990, 185976, 163328, 13349, 279818, 267486,
    188821, 155109, 14464, 138520, 41903, 273051, 17989, 151194, 196004, 213339, 274357, 356726,
    314379]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [126979, 9142, 34164, 127148, 22444, 22855, 200158, 158853, 131336, 22370, 50803, 31061, 261611,
    209099, 23206, 99645, 247058, 75495, 163403, 161223, 54911, 83240, 176357, 1610, 226368,
    100235, 131714, 104525, 127402, 23586, 104430, 127452, 31623, 164609, 10694, 185194, 176463,
    90036, 2080, 11788, 11220, 105952, 36268, 112608, 188821, 42486, 29185, 118367, 75848, 117793,
    10013, 31281, 1536, 159328, 155264, 63969, 155478, 10911, 10604, 159156, 90031, 162517,
    285156, 3535, 188955, 12459, 133683, 165562, 247473, 161661, 34990, 226857, 222308, 279818,
    2757, 105331, 232866, 105435, 93174, 30469, 84241, 147627, 171442, 195493, 123018, 241807,
    52645, 7059, 321031, 315722, 194205, 288299, 231315, 187974, 318420, 317243]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [88365, 90902, 40269, 126979, 158853, 131336, 34164, 119900, 22855, 31061, 50803, 209099,
    164264, 75689, 23007, 163403, 83240, 231172, 54911, 176357, 219410, 9212, 40940, 23206, 75996,
    100235, 176463, 13141, 105952, 36268, 35405, 127059, 158976, 222215, 155478, 164609, 159164,
    165306, 90031, 215688, 33744, 51476, 133683, 165562, 34990, 88996, 185976, 101675, 163328,
    279818, 267486, 155109, 121770, 200796, 181913, 15942, 52645, 123943, 196004, 314379]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [22304, 34164, 104126, 85874, 158853, 131336, 119991, 22370, 22419, 261611, 22855, 219410,
    31133, 525, 23007, 75495, 99645, 22467, 54911, 50803, 23206, 40948, 247058, 10283, 161223,
    117793, 195493, 22403, 297, 162339, 1638, 104525, 127402, 23586, 146788, 10911, 90036, 25226,
    2701, 36268, 42486, 105331, 118367, 41903, 131714, 134914, 10013, 1536, 240891, 222215, 1610,
    197649, 1919, 230716, 2080, 265368, 143303, 112295, 226857, 185976, 101675, 112608, 226893,
    279818, 267482, 188821, 232866, 105435, 84241, 41845, 156356, 273051, 233379, 17989, 308131,
    355152, 73073, 290742, 231315, 318420, 196004, 317243]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [88365, 32, 90902, 30942, 40269, 127016, 27483, 126979, 164264, 27448, 37563, 48200, 9129,
    127033, 31061, 119900, 136146, 119843, 30997, 9082, 30040, 40940, 246941, 158886, 127091,
    22854, 219410, 129930, 119926, 55102, 9212, 127082, 119823, 23091, 63281, 48269, 183136,
    271067, 185117, 111088, 22720, 231172, 155478, 23007, 127313, 296675, 163403, 302062, 35585,
    164607, 234884, 120165, 23206, 35349, 260689, 75825, 55643, 30186, 1486, 832, 120259, 279015,
    129477, 10180, 41119, 56066, 170324, 49535, 64285, 53990, 63777, 114157, 144462, 237902,
    76050, 64572, 196734, 127536, 170980, 49575, 22841, 222238, 1222, 80795, 1468, 1189, 34492,
    161293, 81312, 119591, 133683, 56657, 122121, 29205, 31281, 75876, 127561, 38480, 1671,
    135068, 222215, 38503, 76619, 10451, 219633, 10048, 120544, 109979, 23396, 10094, 248689,
    159046, 1717, 159164, 127718, 93600, 12267, 166076, 147461, 135081, 234983, 252344, 128172,
    127839, 111612, 112295, 13141, 105952, 34990, 161311, 267486, 37693, 93885, 130010, 247656,
    105902, 1536, 1401, 131672, 22899, 23055, 1068, 1254, 10221, 23132, 23285, 65069, 137625,
    89959, 155625, 155648, 38793, 54404, 165306, 327383, 31703, 173730, 281768, 2559, 33746,
    38991, 134951, 51476, 24041, 114258, 57156, 172759, 38873, 309705, 92892, 275842, 135123,
    226836, 122886, 222308, 76747, 185976, 115118, 58147, 210185, 43321, 185706, 155109, 14464,
    181749, 251690, 3641, 148263, 122963, 131415, 177354, 128400, 138869, 135049, 67914, 138253,
    128466, 42530, 225124, 90285, 54172, 25723, 2951, 128505, 4687, 12701, 192002, 41873, 171496,
    127893, 84415, 173649, 132193, 24976, 43025, 191818, 128643, 121904, 25999, 84032, 77135,
    156699, 102286, 197052, 348093, 273051, 344224, 186312, 69376, 249627, 204026, 339141, 78956,
    309614, 282860, 15831, 139302, 260980, 349826, 15942, 16190, 52645, 84631, 178627, 256559,
    174371, 140003, 40582, 300300, 17785, 299864, 86552, 146211, 124127, 325649, 124364, 329793,
    46097, 322540, 305227, 20298, 338966, 180240, 361539, 130200, 151194, 316268, 316280, 196004,
    180374, 20612, 37019, 344667, 213339, 274357, 234516, 314379, 129078, 361121, 21203, 359407,
    175173, 151586, 324160, 279628, 133450, 206176, 22022, 281688, 22211]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [40777, 246893, 131337, 163380, 27498, 89215, 22345, 127055, 9653, 201, 127059, 34230, 83751,
    164286, 31054, 246974, 25078, 320523, 159339, 250786, 114095, 40476, 135090, 121750, 52933,
    27606, 64493, 137329, 215246, 170612, 336784, 25395, 170001, 38711, 3219, 1036, 31584, 80808,
    160557, 121470, 36213, 35802, 215740, 181778, 131541, 278043, 4098, 243697, 66413, 89891,
    302609, 54674, 147748, 123312, 300363, 139129, 5232, 128700, 123977, 131267, 180280, 20394,
    62318, 240754]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [27460, 29817, 219399, 164246, 158853, 163380, 146651, 374, 22345, 127055, 127059, 181292,
    176357, 75689, 272457, 184601, 54911, 214887, 75996, 53945, 170001, 83240, 9611, 173139,
    127938, 52933, 158976, 100235, 183534, 154007, 42305, 115032, 226996, 154422, 111556, 23381,
    1152, 52979, 53027, 89703, 164609, 35651, 10399, 3336, 121152, 65593, 317118, 12041, 215740,
    135159, 176885, 130534, 138146, 3737, 66413, 66425, 160964, 147748, 347216, 70743, 123370,
    123943, 140427, 223035, 308420, 349753]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [29817, 246893, 27429, 27498, 163380, 164246, 164286, 22530, 89215, 22345, 75689, 22782, 127059,
    201, 272457, 184601, 214887, 75996, 9611, 100235, 114095, 23578, 127938, 52933, 83240, 320523,
    64493, 80808, 89703, 40476, 154007, 215246, 170612, 42305, 121129, 121152, 226996, 121750,
    54903, 170001, 104443, 136687, 159339, 27881, 52979, 31584, 160557, 247305, 29075, 215740,
    186190, 176885, 138146, 3737, 181778, 121674, 253042, 87330, 278043, 220302, 89891, 66425,
    302609, 284830, 123312, 139129, 254025, 123943, 123977, 250110, 62318, 180476, 308420, 349753,
    20976]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [221774, 27460, 29817, 131337, 164246, 75451, 164286, 101, 22345, 127240, 201, 31054, 27498,
    127055, 351, 525, 104201, 184601, 27606, 158976, 9611, 183196, 336784, 121674, 52933, 83325,
    1571, 64493, 197649, 184156, 247305, 170612, 36213, 25395, 215740, 138416, 226996, 176885,
    3737, 139129, 59316, 17989, 180280, 20976]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [221774, 22304, 29817, 219399, 9098, 63096, 230804, 27448, 75451, 22370, 9129, 101, 9082, 22854,
    22467, 119991, 127240, 75495, 54849, 104126, 264, 22403, 31133, 99645, 75777, 63347, 29890,
    63281, 351, 183136, 22720, 48269, 127327, 164367, 144846, 620, 30040, 319, 127198, 131597,
    22949, 23206, 9743, 22924, 525, 104201, 963, 23007, 34226, 162339, 1638, 76287, 144462,
    183196, 11033, 83751, 23317, 1486, 164003, 89371, 40948, 48361, 25078, 23381, 219661, 82237,
    34831, 86321, 83738, 24291, 10095, 25097, 240891, 1571, 1254, 197649, 165174, 159046, 99720,
    127718, 87211, 24041, 172759, 112295, 68276, 1343, 1536, 3219, 76619, 10451, 219633, 1717,
    114283, 159164, 3317, 13001, 287309, 12217, 171127, 28196, 166072, 100389, 12284, 41626,
    78148, 11664, 56909, 336784, 54461, 11270, 24527, 215740, 15187, 90142, 197997, 185976,
    241327, 226893, 13349, 14383, 267486, 251079, 256319, 2780, 4502, 105435, 131415, 177358,
    93885, 28321, 3008, 41903, 316363, 156636, 211684, 170821, 166970, 341885, 67291, 112487,
    138825, 10217, 1742, 25146, 23774, 93600, 2414, 196211, 1919, 82420, 164929, 11641, 282984,
    164971, 144179, 50433, 3535, 151982, 276379, 131115, 200836, 127780, 317096, 57156, 25354,
    36213, 143303, 232692, 54521, 12041, 12560, 138416, 25488, 115054, 253007, 13167, 250948,
    25593, 14313, 143324, 317386, 243538, 14385, 176885, 43321, 3609, 159481, 15353, 308859,
    14464, 36342, 3712, 258806, 25663, 90285, 253297, 156356, 25788, 32507, 35020, 25840, 25871,
    278737, 15615, 118972, 204026, 302095, 322097, 107290, 259232, 313879, 238653, 49101, 90673,
    44463, 263923, 178404, 291409, 252445, 335669, 152354, 251326, 128880, 124113, 325649, 17989,
    72075, 26538, 309138, 45819, 168135, 217649, 241437, 245673, 19040, 301209, 306120, 221012,
    283886, 298821, 292258, 163041, 125376, 46754, 141345, 62283, 20768, 230990, 20970, 344737,
    142651, 271054, 21897]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [40269, 27498, 127016, 135, 22682, 119843, 40289, 9226, 27561, 119869, 201, 9238, 31054, 22537,
    27525, 158983, 170006, 120057, 27973, 54957, 23091, 211015, 35349, 37662, 85375, 9770, 9978,
    185117, 188667, 10652, 9212, 83247, 82203, 170525, 10522, 9395, 129930, 260689, 10013, 31281,
    309379, 237265, 35585, 38624, 10149, 23351, 91787, 10283, 11018, 28169, 119105, 38793, 210076,
    54086, 165443, 41701, 173776, 28255, 13251, 39424, 48594, 177077, 38561, 80743, 28140, 55943,
    23928, 196734, 11465, 23953, 11523, 24353, 161099, 170612, 38946, 215481, 11792, 12405, 13091,
    309705, 56657, 25439, 12585, 147564, 155109, 39475, 114545, 12701, 29205, 48892, 39062,
    123066, 13813, 90325, 192046, 203442, 24821, 25834, 139129, 16357, 186804, 299864, 209756,
    82941, 179027, 18845, 304489, 346125, 363452, 125096, 141281, 308269, 329602, 362177, 180280,
    361539, 130200, 62407, 265686, 234453, 286574, 277854, 328995, 319918, 27337]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [32, 27460, 127016, 172, 22682, 119869, 185, 22419, 83325, 85874, 75698, 261611, 211015, 185117,
    40850, 158886, 54957, 111882, 100243, 85346, 127101, 50803, 246941, 9395, 183152, 91787,
    10283, 161223, 146651, 129930, 117793, 9611, 127536, 1401, 4687, 396, 49535, 10013, 1382,
    10149, 75876, 104525, 1671, 1468, 279015, 35651, 35585, 185853, 35885, 90036, 25226, 2051,
    2076, 147564, 291013, 195493, 29205, 301687, 118367, 1120, 1610, 76267, 114157, 832, 161274,
    173698, 49678, 25125, 28897, 28926, 147461, 162672, 39221, 147138, 165443, 173465, 247179,
    12553, 136266, 203756, 112608, 3584, 188821, 43361, 78333, 3641, 176619, 232866, 3737, 250538,
    4665, 53457, 220283, 69282, 4922, 16190, 5279, 233379, 295497, 59316, 320910, 71108, 363452,
    323856, 163922, 237705, 141295, 182591, 355152, 73073, 8559, 290738, 361539, 130200, 318420,
    62407]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [88365, 32, 27460, 27498, 40269, 27483, 119843, 127016, 172, 119900, 146651, 119869, 201, 23091,
    129930, 211015, 185117, 309379, 9212, 158886, 246941, 111882, 163403, 53990, 83325, 49535,
    260689, 114157, 279015, 35585, 119823, 396, 37662, 85375, 9611, 58147, 31281, 80743, 75876,
    1671, 55943, 1120, 1468, 832, 23953, 161099, 38793, 28926, 170612, 147461, 121280, 54086,
    165443, 41701, 173776, 247179, 122121, 241294, 13251, 12585, 147564, 155109, 43361, 42486,
    48594, 4687, 29205, 156699, 156771, 273051, 139129, 4922, 78956, 5279, 320895, 295497, 59316,
    223035, 343510, 126122, 361539, 130200, 314379]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [32, 27460, 135, 22682, 222134, 40289, 185, 22419, 137141, 83325, 22485, 85874, 23091, 261611,
    158983, 38358, 40850, 27927, 211015, 75698, 37662, 111882, 27647, 111277, 10283, 100243,
    160526, 9395, 1120, 1468, 170525, 161223, 28775, 98483, 9212, 396, 10013, 1068, 23928, 121080,
    105963, 13251, 147564, 118367, 10149, 80743, 104525, 1610, 91787, 76267, 832, 35651, 35585,
    173698, 49678, 24353, 28000, 210076, 147460, 90036, 162672, 23782, 147138, 41701, 173776,
    112153, 12405, 101218, 220152, 53397, 56657, 247179, 136266, 12585, 119162, 39475, 3737,
    114545, 279774, 4041, 24704, 220283, 319282, 69049, 335511, 4922, 5279, 186804, 71108, 285766,
    318682, 7100, 324704, 7996, 125096, 135761, 8559, 152650, 205050, 290738, 19536, 130200,
    352642, 318428, 33310, 364065, 265686, 191541]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [27448, 230804, 52909, 22304, 37191, 22394, 29852, 22378, 214792, 49501, 40784, 102343, 22419,
    40842, 185, 9212, 48189, 40864, 91492, 29888, 50740, 137137, 245, 22710, 82084, 40921, 222134,
    91412, 40854, 38283, 22924, 85874, 242685, 22485, 235933, 22621, 374, 85374, 9440, 35514,
    37261, 75636, 75734, 29861, 31133, 27647, 10096, 242840, 31274, 275235, 100759, 104201,
    134060, 321822, 22951, 23113, 206998, 27658, 41011, 40982, 52776, 9625, 234819, 158983, 507,
    10013, 10428, 296675, 41043, 127425, 10095, 9670, 23055, 41196, 103953, 226023, 1142, 211767,
    83396, 10709, 10928, 35702, 1596, 55943, 41340, 190018, 98483, 64685, 234857, 23432, 23078,
    55387, 29941, 23351, 120590, 170318, 257063, 10673, 35679, 234885, 120283, 10970, 134914,
    234878, 131127, 30160, 41397, 76414, 30074, 89371, 35695, 41173, 29997, 22986, 75895, 100243,
    91682, 83383, 741, 37601, 41276, 786, 809, 23506, 151967, 23679, 75825, 41388, 23490, 119739,
    41324, 89554, 91787, 170525, 104573, 23928, 10149, 1401, 23235, 76321, 41701, 25330, 42260,
    11128, 49678, 114283, 41498, 89985, 28000, 53092, 23984, 41433, 188910, 30234, 41615, 43132,
    185293, 173478, 127780, 42310, 13091, 121560, 41766, 11398, 173812, 232692, 42426, 81076,
    11465, 202477, 42022, 41529, 238040, 336811, 87169, 101009, 35929, 12985, 161099, 220009,
    11577, 41594, 41450, 11589, 128013, 147460, 41626, 12314, 42105, 42112, 65806, 82420, 224870,
    164931, 128093, 221809, 30111, 41487, 42182, 206392, 30262, 101218, 210039, 258631, 43264,
    2739, 14385, 43296, 82645, 4400, 39424, 43353, 13423, 39501, 32012, 189137, 253028, 93841,
    42533, 41839, 162430, 48782, 226668, 43651, 42892, 190312, 105669, 24837, 134685, 41941,
    251050, 232596, 210059, 42085, 41545, 2414, 100369, 137438, 281768, 25183, 41647, 25215,
    42138, 314745, 42144, 146448, 25245, 215485, 90066, 249335, 37907, 31903, 25291, 41679, 42214,
    201620, 24027, 11764, 43215, 234993, 42389, 284188, 181668, 232806, 222393, 105226, 144917,
    77566, 33978, 43807, 211033, 31971, 4522, 110068, 176909, 14572, 112465, 43459, 210193, 92403,
    3737, 36063, 112709, 138212, 36380, 138592, 2908, 13561, 28310, 177537, 41865, 272868, 43594,
    105545, 41875, 173901, 278010, 253108, 25797, 177435, 30516, 24806, 13895, 225170, 42950,
    278745, 25898, 201018, 94091, 43020, 49746, 43052, 30301, 43162, 42169, 81276, 12362, 13055,
    30406, 42202, 121080, 42224, 12407, 247179, 12528, 112553, 25484, 267547, 144516, 109991,
    135176, 317386, 191387, 36342, 243556, 43386, 43494, 43509, 30469, 166321, 33766, 38054,
    14687, 43541, 42581, 122376, 243682, 222596, 43628, 78567, 42819, 13764, 25788, 175624, 12796,
    13813, 24821, 42926, 93346, 43680, 112487, 192375, 284617, 15543, 112980, 226968, 15566,
    41990, 143426, 24970, 50039, 314894, 4277, 105842, 25956, 261633, 84168, 198165, 284204,
    305020, 210185, 43321, 37692, 14620, 43530, 42666, 42700, 265436, 67352, 115483, 43704,
    136331, 4213, 92488, 43737, 165934, 12899, 42012, 43030, 103643, 303876, 14185, 43081, 307556,
    138977, 26001, 333384, 303901, 69053, 100438, 161885, 263511, 267666, 69342, 249626, 204012,
    36563, 107147, 227267, 177954, 339195, 44054, 5177, 210292, 44092, 5231, 44154, 44186, 309790,
    16261, 16300, 349960, 16348, 52226, 334404, 262397, 359420, 257736, 5532, 26089, 44348, 70299,
    348999, 44384, 44431, 107541, 167424, 227645, 44449, 251939]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [336875, 335575, 101965, 44502, 84561, 44581, 291438, 301976, 162871, 313631, 44620, 44624,
    44655, 36662, 214167, 44684, 17063, 336903, 186714, 44748, 36689, 123336, 315475, 264046,
    186804, 293648, 354825, 264069, 244723, 359803, 289355, 291571, 336557, 190687, 17306, 254223,
    17437, 71108, 299754, 182327, 132690, 285790, 44826, 6096, 266194, 6121, 244820, 143519,
    274620, 44863, 44895, 267074, 6270, 238877, 140178, 95272, 44937, 209592, 146135, 337047,
    349990, 337063, 178903, 45036, 45075, 146189, 334820, 45183, 334040, 208479, 59773, 337086,
    337090, 45225, 272331, 45244, 6520, 336297, 45322, 193454, 45337, 280326, 281844, 337105,
    276798, 311565, 45413, 17628, 45455, 45466, 45516, 208596, 209681, 123912, 45546, 228353,
    45561, 358084, 45573, 324989, 318682, 30628, 167931, 315596, 45654, 45689, 45706, 45718,
    244934, 189517, 280596, 283439, 337144, 281951, 82941, 45770, 45807, 283441, 45811, 174536,
    100196, 280650, 172174, 221697, 45856, 337169, 45884, 45897, 96267, 283710, 79570, 96363,
    329560, 60732, 179472, 60804, 324704, 46364, 7935, 125029, 46371, 158387, 8014, 344325,
    130689, 274961, 298607, 277170, 179664, 242524, 46437, 19164, 277240, 345276, 362514, 46495,
    277293, 168647, 52322, 96733, 46588, 19254, 46619, 46677, 272027, 30743, 19777, 255031,
    332193, 47013, 47034, 19904, 47052, 145297, 34718, 337345, 47113, 47135, 47152, 241486,
    297103, 61566, 224927, 229239, 8837, 281057, 47212, 61672, 274196, 303198, 261181, 47237,
    47267, 47283, 47322, 47407, 348118, 269438, 229301, 99410, 330084, 180216, 187956, 205312,
    316268, 343561, 39972, 297493, 108147, 20530, 20636, 364065, 20757, 235601, 314963, 252229,
    321269, 191197, 208778, 360953, 325810, 108263, 34105, 359773, 314350, 297507, 292804, 108461,
    47417, 169432, 237588, 21105, 364375, 47433, 47445, 47461, 126349, 218984, 47513, 27140,
    272200, 113474, 345392, 47573, 47599, 47607, 133922, 27178, 27193, 47625, 47632, 52680,
    126601, 275618, 47676, 266898, 21529, 21584, 143962, 47785, 21734, 47802, 300098, 97995,
    47818, 27306, 29707, 319918, 274434, 47898, 47910, 47942, 27356, 203190, 219304, 281677,
    337458, 49828, 48010, 22022, 33473, 22052, 48073, 48080, 230593, 49426, 196590]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [37183, 221774, 27471, 37306, 37833, 63128, 48154, 164286, 9129, 37273, 75451, 131337, 235639,
    40289, 9226, 48172, 48211, 151905, 99556, 31327, 35272, 136882, 173, 22787, 27952, 22682,
    48250, 219467, 28030, 119899, 85425, 34226, 119831, 83106, 9403, 219454, 22724, 40948, 129412,
    9468, 48285, 35536, 9420, 99645, 9653, 51050, 9638, 164205, 232517, 31509, 202254, 50752,
    9481, 9813, 37225, 271067, 80393, 137158, 37244, 34442, 130276, 155485, 48476, 161566, 154055,
    127293, 31188, 48336, 23550, 104263, 63319, 48361, 48394, 30150, 10245, 35651, 9683, 63489,
    76619, 31388, 11794, 22656, 50995, 38561, 82306, 22841, 100971, 102539, 64199, 52965, 1742,
    65827, 53124, 183618, 24039, 109811, 137553, 87516, 49575, 51317, 76136, 154087, 261464, 3266,
    23955, 12067, 190126, 51223, 28979, 11200, 144179, 336462, 230036, 28528, 336663, 48672,
    112151, 48544, 215373, 200859, 36213, 51272, 105909, 112561, 13176, 14402, 3662, 138187,
    177343, 48620, 13653, 13670, 48892, 48437, 136962, 91041, 219661, 332922, 35891, 12054, 37349,
    146604, 120817, 4379, 202572, 30394, 29020, 25274, 3507, 120850, 65957, 78169, 191677, 206374,
    205677, 270301, 176423, 121196, 56635, 12041, 112295, 48704, 122016, 25438, 12546, 250482,
    207415, 100043, 101259, 134012, 105185, 243538, 159480, 36307, 37696, 250474, 122255, 235799,
    148263, 3726, 216182, 118274, 258798, 101779, 93889, 211877, 28607, 4045, 211911, 200398,
    24704, 156628, 172838, 24876, 35016, 106609, 25834, 110295, 285217, 105775, 207555, 241695,
    361236, 357531, 69015, 207606, 294045, 241789, 198385, 111221, 338161, 216423, 49078, 315326,
    294097, 91252, 361480, 251415, 201306, 335037, 319633, 348807, 52307, 19240, 351702, 96754,
    284375, 141485, 360801, 310318, 125700, 125726, 49215, 20076, 199221, 195955, 261185, 151179,
    354194, 361068, 213370, 74321, 20829, 251471, 20970, 62552, 169495, 37065, 37077, 301467,
    21196, 21251, 88177, 301492, 21274, 357450, 74634, 201227, 130920, 200719, 188360, 49344,
    181208, 336072]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [22287, 82019, 63115, 63096, 30943, 22345, 101, 98395, 30973, 75495, 9238, 75777, 222126, 31520,
    235649, 27614, 31439, 98417, 1014, 9098, 145400, 51113, 27851, 31401, 35776, 40413, 35882,
    153760, 86410, 24147, 31802, 49903, 27881, 81046, 54006, 29002, 56532, 87240, 28271, 143303,
    112209, 12560, 237297, 13251, 122203, 147917, 43473, 3943, 106418, 177415, 165024, 305918,
    50010, 146062, 260999, 263719, 111410, 94728, 200606, 283862, 134520, 274712, 242599, 199647,
    292832, 339959, 336061]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [32, 40262, 219399, 80196, 63096, 63115, 206, 98395, 9098, 63, 75495, 235649, 264, 63336, 48269,
    83181, 242894, 55598, 222126, 35309, 351, 1014, 104533, 160526, 232546, 51904, 128517, 64011,
    86321, 40413, 1450, 48378, 76267, 238274, 57777, 56532, 192248, 105205, 135191, 122203, 51562,
    106418, 38909, 170470, 105587, 143262, 52165, 141950, 250750]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [22287, 63096, 80, 27909, 22403, 101, 75495, 98395, 266, 30021, 222126, 9238, 23089, 75777,
    9098, 31438, 164574, 54060, 27614, 9804, 111903, 104232, 1254, 104532, 27686, 351, 260689,
    76004, 99943, 27851, 164971, 49680, 65550, 24147, 200884, 86321, 1450, 10073, 65712, 29002,
    12447, 143303, 112209, 12560, 192248, 13251, 105205, 135191, 278701, 225123, 3943, 68276,
    50010, 260999, 133104, 141631, 315942, 199647, 211608, 341782]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [80196, 22299, 82019, 30943, 63115, 206, 266, 129885, 29885, 98395, 222126, 100695, 63, 27614,
    235649, 35309, 31520, 50243, 1014, 40413, 171303, 351, 55598, 51113, 48378, 104533, 10730,
    279051, 86410, 231214, 110052, 195406, 64011, 27851, 50287, 54006, 164534, 35882, 3567, 56532,
    87240, 122203, 128308, 57436, 29167, 51562, 3943, 128517, 106418, 86449, 171709, 329378,
    225958, 94728, 8204, 200607, 168578, 242538, 33061, 50533, 50576, 52474, 265215]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32, 221774, 219399, 29817, 40262, 50684, 37306, 37833, 63, 9129, 75451, 163201, 22521, 75495,
    50719, 83106, 22682, 143032, 9403, 249186, 50803, 48269, 75689, 63336, 22787, 52944, 75908,
    104149, 319, 351, 35309, 48285, 49505, 257053, 463, 99556, 152866, 23333, 100837, 75698, 264,
    35282, 203629, 52720, 184814, 170018, 9638, 689, 10951, 933, 35585, 83181, 109609, 181387,
    10730, 35651, 184576, 24260, 22899, 242894, 64011, 1571, 104525, 51311, 104422, 1450, 155485,
    252645, 55598, 55643, 164682, 109710, 76619, 1468, 1254, 50412, 242002, 184189, 3660, 1014,
    1382, 101080, 1043, 22841, 170300, 23381, 247058, 1610, 104533, 170498, 63848, 76267, 173725,
    171082, 24367, 28897, 236210, 196827, 176588, 106099, 250835, 2810, 195444, 215809, 51285,
    104928, 63777, 23868, 48378, 64199, 104556, 87102, 160526, 231191, 121927, 232973, 53324,
    337693, 143151, 1920, 302544, 4377, 120850, 336462, 263326, 49680, 251774, 105120, 90142,
    207415, 251064, 247204, 279300, 337511, 105205, 135191, 115177, 4425, 78333, 163610, 138520,
    181589, 106118, 262589, 171323, 258798, 83915, 197894, 53162, 159543, 59018, 4665, 86321,
    1638, 35612, 10283, 76136, 54006, 226235, 282537, 51738, 207084, 295082, 261274, 256266,
    147249, 1859, 155537, 1919, 2559, 54421, 290403, 48400, 51223, 48640, 2084, 2111, 3507,
    284570, 53367, 3567, 65473, 56532, 53124, 54453, 215373, 143303, 51883, 53397, 241618, 13138,
    105932, 37386, 58721, 105970, 289235, 13167, 93668, 258747, 130508, 138859, 105242, 34921,
    3579, 119162, 243785, 291013, 4502, 43401, 99686, 232744, 161700, 177358, 52005, 50467,
    225123, 166338, 112761, 115326, 309521, 78397, 28326, 220260, 220283, 105587, 4165, 207553,
    319189, 294045, 52165, 139271, 296484, 330392, 5061, 341710, 233346, 5509, 184004, 123384,
    232433, 291491, 236362, 341230, 32914, 59490, 358109, 257746, 308811, 357232, 337024, 270615,
    302721, 6582, 143629, 329488, 178930, 300460, 338783, 146238, 223044, 314189, 273991, 346122,
    319633, 314192, 362723, 19196, 53708, 201952, 351702, 158562, 62052, 20318, 353610, 318006,
    241920, 191531, 20602, 304775, 274354, 189878, 74321, 20768, 241565, 210830, 351679]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [37183, 80196, 27471, 49457, 206, 173, 235639, 99645, 137158, 80, 48154, 85425, 34226, 50876,
    131337, 34442, 50752, 219454, 40948, 48476, 237286, 120817, 226542, 177310, 122203, 23007,
    131714, 48361, 55933, 51061, 28739, 102539, 52965, 164008, 184879, 232546, 3535, 336663,
    258561, 200859, 36213, 12041, 132305, 105909, 132322, 12546, 250482, 25546, 243538, 51904,
    201330, 148263, 216182, 101821, 295244, 96754, 199289, 180247, 62212, 361068, 251471, 350728]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [49457, 34164, 9142, 80530, 54823, 172, 209100, 27918, 164287, 80, 246941, 235639, 297, 200153,
    23007, 40948, 1152, 101, 50876, 949, 75848, 104227, 237739, 82237, 170626, 188617, 1343,
    88872, 1536, 1120, 111564, 88939, 181369, 146788, 35619, 86920, 65736, 173730, 271134, 3535,
    51475, 132322, 185604, 122203, 43438, 232866, 276499, 90285, 54911, 627, 50995, 131714, 80386,
    1567, 27874, 111142, 164008, 109693, 207022, 104822, 279798, 222338, 90036, 101577, 154301,
    258561, 220152, 166297, 132305, 275843, 222308, 14313, 198196, 112608, 105302, 51904, 247562,
    105331, 143371, 154199, 90253, 112729, 68686, 166387, 114697, 183921, 319399, 351029, 343128,
    306620, 26477, 152545, 282308, 231121, 352768, 323283]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [9106, 9142, 22537, 320, 27918, 164287, 22812, 80, 134808, 297, 172, 50752, 31327, 137158,
    99645, 101, 23007, 40289, 75848, 246941, 23206, 40948, 1152, 1068, 949, 627, 154199, 54849,
    261611, 54353, 200884, 1343, 88872, 1120, 109693, 10694, 219992, 303247, 3535, 185604, 222308,
    43438, 90285, 101821, 131714, 48361, 1536, 1648, 1567, 51061, 82237, 184879, 144270, 173730,
    166111, 56909, 36213, 12041, 132305, 105905, 132322, 14313, 112608, 143371, 3673, 232866,
    226915, 216182, 4618, 166387, 191739, 295244, 116196, 162616, 355611, 6474, 306028, 96754,
    231121, 352768, 251471, 323283]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [37183, 80196, 27471, 49457, 27918, 164287, 9142, 206, 173, 235639, 246941, 200153, 48154,
    146651, 99645, 50876, 104227, 34442, 75848, 237739, 50752, 219454, 214702, 40948, 49598,
    188617, 65736, 177310, 122203, 43438, 119135, 91368, 9799, 51061, 164008, 35619, 104830,
    57777, 154301, 215706, 51463, 11231, 258561, 220152, 132305, 105909, 12546, 51904, 138163,
    3673, 201330, 216182, 110173, 48814, 261953, 359719, 319399, 351445, 361068, 251471]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32, 9106, 219399, 29817, 63096, 9098, 22287, 63, 9129, 80, 75451, 75495, 35272, 173, 40289,
    22812, 22682, 101, 22403, 22537, 30042, 54849, 23007, 31327, 9395, 53949, 52944, 22787, 48269,
    31438, 34226, 351, 48285, 34253, 588, 152866, 264, 83325, 9468, 170018, 9951, 40948, 242897,
    117778, 137158, 242894, 689, 99645, 22720, 54353, 200884, 111997, 48476, 232546, 275115,
    31509, 117847, 52965, 155485, 10505, 23206, 240891, 130276, 76619, 1254, 1610, 226129, 101080,
    1571, 234833, 104532, 146875, 48361, 86321, 219661, 184879, 92049, 35891, 77249, 120817,
    11794, 49680, 36213, 53397, 14042, 131714, 38561, 104525, 23381, 1450, 76136, 23756, 1742,
    119751, 104830, 170607, 258107, 1919, 303282, 302544, 92779, 267535, 144179, 3507, 336462,
    131115, 2120, 336663, 54461, 24527, 11316, 105909, 251676, 58013, 90142, 192248, 247204,
    14313, 105205, 135191, 81409, 2780, 2810, 144029, 148263, 226915, 216182, 225123, 166338,
    101821, 13653, 13670, 25919, 115563, 67409, 12892, 38214, 3146, 24976, 25001, 48951, 54002,
    1717, 23983, 12170, 53306, 23772, 210076, 28196, 329754, 90036, 53324, 12284, 143151, 1996,
    164925, 11641, 51223, 4377, 56909, 197972, 24479, 320538, 53382, 53142, 296891, 143303,
    136952, 12041, 112295, 241618, 122016, 25438, 152782, 12560, 138416, 25469, 250482, 306178,
    93668, 143314, 243538, 14402, 115177, 115188, 308859, 78333, 250835, 68520, 67771, 3712,
    105435, 3850, 4618, 106404, 206477, 118367, 137010, 272933, 162447, 24230, 49006, 77921,
    361236, 282833, 238535, 318256, 233279, 302095, 53587, 49101, 359736, 263826, 139839, 26184,
    162068, 17050, 53619, 236362, 182311, 145420, 140303, 45248, 26377, 287870, 204572, 17738,
    167867, 167890, 53668, 220826, 206262, 249980, 7996, 353369, 19242, 351702, 96754, 284375,
    97097, 8808, 218457, 26965, 30789, 218611, 130200, 62283, 230953, 20768, 129305, 356150,
    297266, 109493]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [27471, 63128, 37306, 54373, 127240, 151905, 22467, 114049, 98395, 48250, 119899, 100680, 48172,
    104126, 222126, 9804, 50244, 22763, 257835, 30015, 85425, 37225, 63319, 9420, 127293, 75860,
    76004, 9638, 37289, 41150, 219454, 104232, 31241, 23466, 76536, 75777, 63336, 9683, 50995,
    1567, 164205, 114095, 35651, 31547, 99943, 10165, 54060, 1068, 305896, 31499, 23955, 76718,
    164971, 232164, 53124, 183618, 112151, 121517, 100043, 114545, 24704, 81547, 48437, 3219,
    100862, 10245, 10851, 31388, 3266, 119105, 276280, 231433, 23634, 43146, 146604, 28979, 24039,
    109811, 200859, 236891, 112209, 12546, 112561, 13251, 159480, 145979, 118274, 258798, 101779,
    43724, 58578, 198104, 15097, 130574, 161339, 29392, 159298, 147748, 216423, 260999, 335633,
    186839, 59315, 32914, 285766, 330617, 359624, 26438, 141082, 52307, 179726, 20175, 255153,
    180181, 304645, 261185, 141950, 312547, 213370, 74321, 20970, 29756, 325496, 277986, 22252]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [221774, 40262, 37306, 22855, 127240, 48250, 249186, 134808, 319, 320, 396, 297, 37225, 9638,
    52720, 99556, 30015, 75908, 33677, 9248, 49519, 50803, 246941, 75777, 35282, 54060, 1068, 949,
    75689, 63336, 627, 109609, 55598, 64011, 262589, 75698, 83181, 160580, 99943, 1014, 1343,
    51285, 1567, 76267, 933, 35651, 35585, 164794, 165194, 219992, 28897, 28926, 3535, 267655,
    118274, 154199, 258798, 54128, 90285, 23586, 1468, 48378, 82237, 160526, 2185, 265769, 98769,
    225083, 56302, 1920, 322030, 2051, 2076, 120851, 53124, 263326, 132322, 105970, 289235, 13167,
    258747, 138859, 34921, 112608, 196827, 176588, 155106, 191368, 232866, 284602, 4665, 78397,
    220283, 318909, 5061, 116196, 5509, 216685, 341230, 32914, 217160, 355611, 6474, 302721,
    306028, 329488, 178930, 359624, 273991, 346122, 143738, 314192, 180181, 74321, 20970, 323283]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [221774, 40262, 54373, 127240, 54893, 22467, 249186, 134808, 22631, 319, 100727, 320, 85425,
    297, 9804, 91592, 52720, 22821, 37225, 396, 9420, 75908, 225997, 9711, 1068, 33677, 832,
    75777, 23586, 23466, 76267, 949, 54597, 250929, 219454, 75698, 1567, 10851, 10283, 127642,
    122204, 114545, 118274, 90285, 48437, 99943, 1343, 54060, 1468, 82237, 160526, 35651, 35585,
    2185, 265769, 313364, 225083, 1920, 43144, 153159, 164971, 120851, 3535, 173778, 183618,
    112151, 172759, 109811, 236889, 83840, 165562, 131985, 112561, 138859, 13251, 176588, 191368,
    145979, 128418, 48594, 4665, 115333, 318909, 311980, 139255, 15977, 216685, 344366, 251326,
    285766, 302721, 123759, 316452, 204612, 306028, 348151, 141082, 143738, 125096, 163944,
    288254, 141930, 261185, 33310, 20970, 338480, 323291, 191541]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [37183, 221774, 40262, 63128, 27471, 37833, 151905, 37306, 22855, 206, 75689, 48250, 119899,
    85425, 63336, 37225, 9638, 164205, 219454, 99556, 50803, 75908, 50876, 24260, 319, 9683,
    83181, 48378, 933, 35651, 35309, 75698, 9420, 127293, 109609, 215809, 50995, 48437, 1014,
    51285, 10245, 23586, 76267, 160526, 119107, 146604, 76718, 28979, 2076, 120850, 53367, 232164,
    53124, 183618, 112151, 12546, 289235, 185604, 176588, 3660, 66140, 114545, 145979, 118274,
    262589, 258798, 24704, 318909, 342107, 52165, 241789, 295244, 216423, 216685, 361480, 273991,
    346122, 201952, 361068, 194548, 20648, 74321, 20970]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [37183, 221774, 80196, 50684, 27471, 37306, 37833, 49457, 48154, 63, 37273, 50719, 75451,
    100695, 235639, 206, 50796, 151905, 83106, 35272, 266, 214702, 50803, 99556, 49505, 173,
    50752, 63336, 235649, 27952, 143032, 219454, 35309, 85425, 22787, 351, 31438, 9653, 9638,
    215054, 34226, 34442, 164008, 99645, 48285, 31188, 50876, 37244, 35651, 112125, 51050, 279051,
    63319, 40948, 9683, 1043, 22841, 1309, 52965, 160526, 203629, 933, 82503, 40413, 30150,
    111129, 164534, 83181, 24260, 28159, 22899, 48378, 48476, 50412, 48336, 23550, 31388, 55598,
    51654, 170300, 51317, 55643, 134148, 23257, 170498, 76267, 10730, 237286, 52802, 42341,
    258561, 109811, 3660, 258798, 50995, 1014, 82306, 51285, 104942, 27851, 51061, 76229, 23381,
    1450, 28739, 104533, 102539, 104556, 89579, 76136, 50323, 77249, 1742, 104830, 120817, 51223,
    48640, 3511, 120850, 40437, 166203, 86410, 11934, 215373, 231214, 36213, 105909, 156570,
    177310, 122203, 51904, 195444, 203432, 13670, 247635, 320256, 131714, 64011, 48394, 63777,
    91041, 64199, 87102, 10283, 219661, 54006, 12054, 261810, 37349, 64878, 118924, 76718, 65827,
    202572, 57777, 29020, 2080, 191677, 3567, 51465, 56532, 48672, 11231, 11794, 118069, 53382,
    200859, 53397, 56635, 251774, 122030, 78241, 12546, 250482, 207415, 251064, 258747, 105185,
    105205, 13349, 153799, 2757, 232724, 105331, 106118, 222452, 14556, 215809, 216182, 87516,
    88715, 262589, 48745, 101779, 50467, 201382, 176983, 13649, 211911, 38078, 106418, 38909,
    51574, 52053, 105557, 28326, 118367, 52073, 143262, 4165, 39096, 173942, 38132, 67285, 24876,
    146062, 106609, 86449, 105775, 195528, 171709, 207553, 249541, 361236, 357531, 352990, 342107,
    319189, 203944, 275874, 294041, 261953, 115864, 211132, 52165, 100112, 107100, 198385, 295244,
    341710, 5509, 319399, 36604, 85768, 91252, 113249, 314189, 319633, 282514, 61266, 52307,
    200607, 277268, 19240, 351702, 252414, 350687, 309507, 125726, 20076, 62052, 196521, 199289,
    180247, 239654, 199353, 361068, 201124, 97645, 274354, 74321, 241565, 251471, 20970, 350728,
    210830, 351679, 37065, 334206, 194786, 301492, 126408, 52399, 130920, 21489, 250750, 265106,
    188360, 52474, 181208]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [22299, 82019, 164286, 103766, 63128, 129885, 63115, 29885, 271067, 119899, 91368, 22724, 31509,
    131337, 48172, 143045, 80393, 130276, 51113, 10656, 237265, 31534, 48544, 262692, 119831,
    129412, 50287, 52563, 48505, 28979, 336663, 137553, 50243, 38561, 136962, 27733, 100971,
    85891, 197795, 87244, 51272, 112295, 135191, 57436, 85687, 112736, 42611, 128517, 42902,
    165048, 172838, 143413, 25834, 195406, 111221, 216423, 329378, 154875, 168578, 360801, 213370,
    208793, 288641, 235452]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [40262, 219399, 29817, 163201, 27918, 103766, 75689, 9496, 63115, 29885, 91368, 184814, 237739,
    146651, 206978, 10951, 75848, 104149, 49598, 63351, 104227, 50243, 109609, 146753, 166517,
    119831, 9799, 188617, 35612, 104309, 50390, 85475, 106099, 309393, 104422, 76619, 247058,
    164712, 55760, 63848, 35619, 35585, 170209, 226186, 121543, 104892, 143303, 51883, 241618,
    279300, 105152, 138859, 135191, 181589, 42902, 29326, 25834, 105802, 201051, 333036, 223044,
    351445, 53708, 201952, 318006, 151179]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [32, 40262, 219399, 164286, 163201, 9129, 131337, 75495, 63115, 22682, 119899, 48172, 63128,
    29885, 48269, 137158, 242894, 10951, 129412, 9799, 109609, 232546, 336663, 43613, 119831, 319,
    86321, 50287, 184879, 65166, 247291, 28979, 137553, 112295, 241618, 138859, 135191, 243538,
    106099, 216423, 346122, 96754, 354194, 213370]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [219399, 82019, 54786, 63128, 103766, 163201, 131337, 104121, 129885, 63115, 146651, 27708,
    91368, 119899, 206978, 10951, 104149, 49598, 109609, 188617, 237265, 302232, 166517, 119831,
    104227, 51113, 50287, 85891, 55760, 31534, 104309, 48505, 28979, 50390, 250814, 121543,
    106099, 262692, 75840, 50243, 80393, 215177, 37901, 155275, 100971, 63848, 197795, 247291,
    270301, 241618, 105152, 138859, 135191, 78348, 57436, 220220, 128517, 43613, 106437, 202704,
    165048, 29326, 172838, 195406, 114928, 216423, 202190, 351445, 168578, 117134, 318006, 151179,
    354194, 250121, 208793]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,7,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,5,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,7,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,5,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,3,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,3,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,1,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,3,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,1,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,1,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,7,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,5,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,7,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,5,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,3,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,3,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,1,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,3,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,1,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,1,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (5,3,3) (-2,1,1) (0,1,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-1,-1) (0,1,1) R11.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-3,-3) (0,1,1) R11.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-1,-3) (0,1,1) R11.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-3,-1) (0,1,1) R11.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,-1,-1) (0,1,1) R11.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-5,-5) (0,1,1) R11.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-7,-7) (0,1,1) R11.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-5,-7) (0,1,1) R11.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-7,-5) (0,1,1) R11.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,-3,-3) (0,1,1) R11.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-1,-5) (0,1,1) R11.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-3,-7) (0,1,1) R11.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-1,-7) (0,1,1) R11.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-3,-5) (0,1,1) R11.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,-1,-3) (0,1,1) R11.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-5,-1) (0,1,1) R11.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-7,-3) (0,1,1) R11.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-5,-3) (0,1,1) R11.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-7,-1) (0,1,1) R11.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,-3,-1) (0,1,1) R11.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (5,3,3) (-2,-1,-1) (0,1,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,7,-1) (0,1,1) R11.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,5,-3) (0,1,1) R11.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,7,-3) (0,1,1) R11.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,5,-1) (0,1,1) R11.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,3,-1) (0,1,1) R11.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,3,-5) (0,1,1) R11.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,1,-7) (0,1,1) R11.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,3,-7) (0,1,1) R11.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,1,-5) (0,1,1) R11.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,1,-3) (0,1,1) R11.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,7,-5) (0,1,1) R11.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,5,-7) (0,1,1) R11.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,7,-7) (0,1,1) R11.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,5,-5) (0,1,1) R11.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,3,-3) (0,1,1) R11.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,3,-1) (0,1,1) R11.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,1,-3) (0,1,1) R11.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,3,-3) (0,1,1) R11.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,1,-1) (0,1,1) R11.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,1,-1) (0,1,1) R11.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (5,3,3) (-2,1,-1) (0,1,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-1,7) (0,1,1) R11.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-3,5) (0,1,1) R11.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-1,5) (0,1,1) R11.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-3,7) (0,1,1) R11.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,-1,3) (0,1,1) R11.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-5,3) (0,1,1) R11.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-7,1) (0,1,1) R11.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-5,1) (0,1,1) R11.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-7,3) (0,1,1) R11.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,-3,1) (0,1,1) R11.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-1,3) (0,1,1) R11.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-3,1) (0,1,1) R11.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-1,1) (0,1,1) R11.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-3,3) (0,1,1) R11.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,-1,1) (0,1,1) R11.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-5,7) (0,1,1) R11.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-7,5) (0,1,1) R11.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-5,5) (0,1,1) R11.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (5,3,3) (-8,-7,7) (0,1,1) R11.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (5,3,3) (-4,-3,3) (0,1,1) R11.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (5,3,3) (-2,-1,1) (0,1,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,0,0) (0,1,1) R11.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,0,0) (0,1,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo6.R11.NegX
