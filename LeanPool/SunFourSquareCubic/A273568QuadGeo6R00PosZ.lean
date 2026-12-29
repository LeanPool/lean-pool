/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R00Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R00.PosZ
/-- Packed bitset 0 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask0 : Nat := sunMask% [
  "2e3ff0ff3ff98ebff02c3ff19dfff04c3ff42c3ff0fd3ff46c7ff11d3ff88cbff80c3ffd9fbff00c3fff8c",
  "fff40c3ffc8cbff00c7ff00c3ff93d7ff1393ff00f6ff34efff0286ff4cc7ff0486ff52c2ff008ffff6eff",
  "f5193ffa88aff9082ff999bff00f2ff0486ffffffff6082ff30ffff0082ff1393ffff9fff40f6ff70feff4",
  "f96ff4997ff4696ffcadeff7f96ff46d7ffffffffc89effc096ffd99fff6096ff4096ff43f6ff4096fffff",
  "fff5197ff5397fff283fff3fffff6eaffff82fffb87g10/c6fff2a2ffffcffff3d3fffa8afff282fffb9ff",
  "ffa8efff2d6fffa8afff282fff3f7fff282fff393ff2283ff00f2ff10eafffa82ff1997ff0482ff42c2ff0",
  "092ff57f7ff55d7ff889aff8f92fff99bff0182fff086ff0f8fffffffff00ffff00f2fff393ff3fb7ffaff",
  "2ff7feeffffffffafa7ff2fa2ff6fe2ff2fa2ff6fe6ff3fbfffbfbfffefa2ffbfbbff2fa2ff6fe6ff2g11/",
  "2fb6ff6fa2ff3ff3ffffffff00f2ff1aeaff02f2ff2ab7ff0483ff4ac2ff0082ff46e6ff5fd7fff99bff80",
  "82ff9f9bff888aff888ffff4c6ff7193ff0f86ffc4e6ff1793ffffffff11f7ffffffff1393ff199fff37b3",
  "ffd3d3ff1f93ff57dfff5393ff999bff9f93ff999fff15b3ff19d7ff11f3ff5593ff5197ff5193ffffffff",
  "02a3ff02f2ffffffff32e2ff0aa7ffaeaaffcaeaff33b3ff4fe6ff57f7ff8aeeff92a2ff9bbbff8fbaff02",
  "g10/42a2ff03a6ff02f2ff13b3ff2fa3ff2af2g14/2ba7ff6ef6ff6ae2ff2aa2ff6eefff3bb3ffeeeeffaa",
  "a2ffbbbbff2aa2ff2aa6ff6aa2fffaa2ff2ae6ff3aaafffbf3ff32f3ff14f2ff11efff32a2ff5cc7ff148f",
  "ff52c2fff082ffd6c6ff1193ff9c8aff9082ff9f9bff32a2ff1197ff1082ff50afff1086ff1082ff1393ff",
  "139fff11ffff11fffffbffff1b9fff959fffffffff119fff57dfffffffff99ffffd5dfff999fff119fff11",
  "9fff119fff599fff3f9fff119fff93bfff0283ff00f2ff10eaff6a82g15/2f2ff4082ff56cfffffffff898",
  "aff80c6ffbbbbff0482ff1597ff0082ff51f3ff0086ffffffff77f7g123/a8bfff1fffff0eafffa8afff99",
  "7fffc8afff2c2fff082ffffd7fff597fff88afff082fff99bfff08ffff296fffffffff2a6fff086fff182f",
  "ff3b3ffff87fff8f6fffaeefffff6fff887fffcc6fffacefffffffffee6fff99ffff88efff886fff9dffff",
  "88fffff86fff887fff997fff886fffaa6fffb97ff2283ff00f2ff10eaff028affffffff0482ff42cfff208",
  "fff66e6ff1f93ffccceff8186ffbfbbff44c6ff0f86ff02aaffffffff109fff13f3fff393ff6fe7ff6ff2f",
  "fbffbff6ff6ffffffff2fe2ffefefff2fe2ff6fe6fffff3ffffffffafeaffffffff2fe2ff2fe7ffffffff7",
  "ff3ff2fe6ffafeaff3ff3fffb83ff80f2ffd2eaff8382ff8887ffa6a2ffffffff8082ffcfc6ff91b3fffff",
  "fff88a2ffdddfff919bffcaceff8082ffc083fff0f6ff888aff93d3fff28ffff3f7fff0eefff2a6fff8aff",
  "ff4f6fff3d7fff086fff6e6fff19ffff88efffffffffb9ffff286fff197fff086fff086ffff86fff086g12",
  "8/02f3ff11f3ff1feaffffffffc987ff8d82ffffffff22a2ff4fc6ff31d3ff88eaff888aff999bff1393ff",
  "ffffff0483fff083ffa0f6fff19fff9f93ff8aabff02ffffd6eeff42a2ff4aa7ff46efff53f3ff8aaaff57",
  "f7ff1fb3ff8aabffa2a2ff9bbbff02f2ff02a6ff02a3ff62a2ffffffff03aaff13b7ff8a8bff48f2ff12fa",
  "ffaeaaff588fff0682ffffffff0082ff47cfff55d7ff88aaff8082ff999bff0882ff26a7ff0082ff55d7ff",
  "ffffff54ceffffffff47c7ff45f7ff55efffd7c7ffedcfffddcfff47e7ff45c7ff67f7ff55d7fffdcfffc5",
  "c7ffdfdfff45c7ff45f7ff45cfff45c7ff45cfff45c7ffffffff46cfff44ffff54efff4ecffffdefffe7ef",
  "ff46cfff44ffff47cfff55dfffcccfffcfcfffffffff45cfffffffff44cfff55dfff64cfff45cfff57ffff",
  "f3f3ff11f3ff33fbff1393fffffffff593ffffffff1193ff77f7ffffffff999bff9193ff999bff55ffff11",
  "b7ff1393ffffffff139fff159bff1b93ff9f9bff02f3ff9afaff128afffa87ff06afff53d3ffffffff46d6",
  "ff1393ff8b8affceceff9b9bff0282ff46c6ff02f3ff4f8fff22a6ff8a8aff1f93fff2cg11/eefff2fafff",
  "ac7fff4c2fffac2fffffffff6c6fff1d3fff8cafff4c6fffddffff0c2fff0c6fff0c2fff0c2fff0c6fff2e",
  "3fff3dfff13f3ff5ff7ff11fbff9393g14/5bd3ff1193ff77d7ff55f7ff9d9fff9393ff99dbff1193ff119",
  "7fff1ffff5fd3ff3fb7ff1593ff1393ff"]

/-- Packed bitset 1 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask1 : Nat := sunMask% [
  "2c3ff0ff3ff98ebff02c3ff19d7ff04c3ff42c3ff0fd3ff46c7ff11d3ff88cbff80c3ff99fbff00c3fff8c",
  "fff00c3ffc8cbff00c7ff00c3ff13d3ff1393ff00f2ff10ebff0282ff4cc7ff0482ff42c2ff008ffff6eff",
  "f1193ff888aff8082ff999bff00f2ff0086ffffffff4082ff00ffff0082ff1393ffff9fff40f6ff50feff4",
  "f96ff4997ff4496ffcadeff4f96ff46d7ffffffffc89effc096ffd99fff4096ff4096ff41f6ff4096fffff",
  "fff5197ff5397fff283fff3fffff2eaffff82fffb87g10/c6fff282ffffcffff393fffa8afff282fffb9ff",
  "ffa8afff296fffa8afff282fff3f7fff282fff393ff0283ff00f2ff10eafff282ff1997ff0482ff42c2ff0",
  "092ff57f7ff55d7ff889aff8f92fff99bff0182fff086ff0f8fffffffff00ffff00f2fff393ff2fb3ff2ff",
  "2ff7feeffffffff2fa7ff2fa2ff6fe2ff2fa2ff6fe6ff3fbfffbfbfffafa2ffbfbbff2fa2ff6fe6ff2g11/",
  "2fb6ff2fa2ff3fb3ffffffff00f2ff10eaff02f2ff2ab7ff0483ff42c2ff0082ff46c6ff5fd7fff99bff80",
  "82ff9f9bff888aff888ffff4c6ff5193ff0f86ff44c6ff1393ffffffff11f3ffffffff1393ff199fff37b3",
  "ff53d3ff1f93ff57dfff1193ff999bff9f93ff999bff1193ff1197ff11f3ff5193ff1197ff1193ffffffff",
  "02a3ff02f2ffffffff02a2ff0aa7ffaeaaffcaeaff13b3ff4fe6ff57f7ff8aaaff82a2ff9bbbff8fbaff02",
  "f7ffffffff42a2ff03a6ff02f2ff13b3ff2fa3ff2af2g14/2ba7ff6ef6ff6ae2ff2aa2ff6eefff3bb3ffee",
  "eeffaaa2ffbbbbff2aa2ff2aa6ff2aa2fffaa2ff2aa6ff2aa2fffbb3ff32f3ff10f2ff11efff32a2ff5cc7",
  "ff148fff52c2fff082ff56c6ff1193ff988aff9082ff9f9bff32a2ff1197ff1082ff508fff1086ff1082ff",
  "1393ff139fff11ffff11fffffbffff199fff159fffffffff119fff57dfffffffff99ffffd5dfff999fff11",
  "9fff119fff119fff519fff1f9fff119fff139fff0283ff00f2ff10eaff0282g15/2f2ff0082ff46cffffff",
  "fff898aff8082ffbbbbff0082ff1197ff0082ff51f3ff0086ffffffff77f7g123/a8bfff1fffff0eafffa8",
  "afff997fffc8afff2c2fff082fff7d7fff193fff88afff082fff99bfff08ffff096fffffffff2a2fff086f",
  "ff182fff3b3ffff87fff8f6fffaeefffff6fff887fffcc6fffac6fffffffffee6fff99ffff88efff886fff",
  "99ffff88fffff86fff887fff997fff886fffaa6fffb97ff0283ff00f2ff10eaff0282ffffffff0482ff42c",
  "fff008fff66e6ff1f93ffccceff8182ffbfbbff44c6ff0f86ff0082ffffffff009fff11f3fff393ff6fe7f",
  "f2ff2ffbffbff6ff6ffffffff2fe2ffefebff2fe2ff6fe6fffff3ffffffffafe2ffffffff2fe2ff2fe7fff",
  "fffff7ff3ff2fe6ffafeaff3ff3fff383ff80f2ff90eaff8382ff8887ffa6a2ffffffff8082ffcfc6ff919",
  "3ffffffff8082ffdddfff9193ff888eff8082ffc083fff0f6ff888aff9393fff28ffff3f7fff0eefff2a6f",
  "ff88ffff4f6fff3d7fff086fff6e6fff197fff88efffffffff99ffff086fff197fff086fff086ffff86fff",
  "086g128/02f3ff11f3ff1feaffffffff0987ff0582ffffffff22a2ff4fc6ff1193ff888aff888aff999bff",
  "1193ffffffff0083fff083ff00f6fff19fff1f93ff8aabff02ffff56eeff02a2ff0aa7ff46efff53f3ff8a",
  "aaff57f7ff1fb3ff8aabff82a2ff9bbbff02f2ff02a6ff02a3ff42a2ffffffff03a2ff13b3ff8a8bff00f2",
  "ff10faffaaaaff088fff0482ffffffff0082ff47cfff55d7ff888aff8082ff999bff0082ff22a7ff0082ff",
  "55d7ffffffff44c6ffffffff47c7ff45f7ff55efff47c7ffcdcfffcdcfff47c7ff45c7ff67f7ff55d7fffd",
  "cfffc5c7ffdfdfff45c7ff45f7ff45cfff45c7ff45c7ff45c7ffffffff46cfff44ffff54efff46cffffdcf",
  "ff67efff46cfff44ffff47cfff55dfffcccfffcfcfffffffff45cfffffffff44cfff55dfff44cfff45cfff",
  "57dffff3f3ff11f3ff33fbff1393fffffffff593ffffffff1193ff77f7ffffffff999bff9193ff999bff55",
  "f7ff1197ff1193ffffffff1197ff1193ff1393ff9f9bff02f3ff9afaff0282fffa87ff068fff53d3ffffff",
  "ff46d6ff1393ff8b8affceceff9b9bff0282ff46c6ff02f3ff4f8fff22a6ff8a8aff1f93fff2cg11/eefff",
  "2f2fff8c7fff4c2fff2c2fffffffff6c6fff1d3fff8cafff0c2fffddffff0c2fff0c6fff0c2fff0c2fff0c",
  "6fff2e3fff3dfff13f3ff5ff7ff11fbff1393g14/53d3ff1193ff57d7ff55f7ff999fff9193ff999bff119",
  "3ff1197fff1ffff5f93ff3fb7ff1193ff1393ff"]

/-- Packed bitset 2 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask2 : Nat := sunMask% [
  "f7g17/6efff7fffffeccfff73ffffefdg10/7dffffccg16/3fffff8efffffefffffeffff8dffff8efffffd",
  "g10/9g23/d9ffffbdbffffbg10/bfbg10/bffffbbffffdfbfffdbg16/bfffffb9bffffdg27/eg19/dg16/d",
  "dfffe7g11/7fffff7g11/7dg10/5ffffffdffff7f7fffffffff7ffffffa2g22/b3fffffffffbf3fffebbff",
  "ffb3fffbbffffag11/bfafffffffffbfffff3b3fffbb3ffffdffffcfffff9g16/ec8affffdfffefbbg10/d",
  "ffffc9affffbbg15/8feg21/afafffbdbff7g23/efffffefaeff7fffff6g23/efafffffbfffffffff7g25/",
  "aeff7g14/eff7fffff6ff6ff6ff7ffefcfff7fdg17/d7g11/7g29/7ffefeeffffe6ff7g12/9g10/77f3ff7",
  "bffffffbbfff3fbg15/39fffffbbffffbbfff99ffff5fbff79f7g15/ddffff193g11/7fffefefffffffff6",
  "f6fffeffffffeeg11/7g39/6g11/7e7ffffeffff7f7g33/bf7g16/a3fffffffffbbbffffffffeee3fffbbb",
  "fffbf3fffffffffbe2ffffe6ffeeeefffeeefffff7fffffffffdffff7dfffffee6ff7ff7fffddg11/eg11/",
  "dg10/eefffffdfffffffff7ff7g15/dcefffec6ff7fd7fff7dffff9g16/7bffffff9fffffffff759g22/7f",
  "ffff99g29/9ffff1g377/cg13/eg57/cffffffaeg10/dffffeaefffeeeffff9g15/75fffffefeg14/77fff",
  "f75g23/7f7fffffffff4f7ff7ffffffffeg15/7f7fffff7fffff7fffffeg32/efeg23/eg15/efe7g14/efe",
  "g17/d7fffcfefff3fffff7aeffeaf7ffeeaeg10/a7g38/eaeeffffe6fff7f7fff8fefff8ceg15/bfffffbf",
  "ffffee6g11/efffff7g39/af7fffffffffbefffffe6ffffeffffaf6g128/77g10/7g12/bf7ffeffag21/7d",
  "7ffffebfffeabfff99bfffff3g11/3fff7d7fffffffff19fffff93fffffffffbg11/7bffffbf7g11/3ffff",
  "bbg10/b3ffffbbfff7b3ffffbbfffbg11/bfbfff7g12/bbfffbf7fffffffffdfffffbffffffbffffbfffff",
  "fbg11/9g11/dffffdbfffffbffff99ffffdffffffbg11/dg10/ddg10/7dffffdfffffdfffff7g12/eg10/d",
  "g12/dfffffefffffeg10/5g12/eg11/cffff7eg16/cffff77fffffeeg11/efff77ffff6g12/7ffffffefff",
  "efeg10/5g22/ecffffffeg16/9g10/77b7g39/ddffff7b7g14/77f7fffbf7fffffffffb9ffff59fff7ff7f",
  "fffdffffffbffffffff76afffffffffeeag22/7g18/9bfffeffff76e7g10/cfffeeeffffe8bff7ff7g23/a",
  "fffeg12/d7g15/7d7fffffffff7f7fffffffff7f3fff6e6ffffe2fff7f6fffefefff7f3g21/9ffffffbbg1",
  "5/bffffffbbg22/bbfffffffffbfffffdbg11/dfffffbg15/"]

/-- Packed bitset 3 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask3 : Nat := sunMask% [
  "f7g17/effff7ffffffdffff73ffffeg12/7fffffeg23/9g17/8g23/bg23/dfffffbg47/dg17/bg77/dg23/",
  "7g35/7g11/7g47/eg100/eg215/efffffeg77/eg24/9g16/7g12/3g17/3g47/dg23/eg11/eg65/7g89/bg4",
  "6/eeg40/7g59/7g36/7fffff9g17/bg17/dg569/dfffffeg23/dg118/eg59/eg24/cfffff3g10/eg60/bg4",
  "1/bfffffbfffffeg581/7fffffdg119/cfffff7g22/77ffff7g84/9g76/7g138/eg71/7g29/7g17/eg29/9",
  "g23/bg82/"]

/-- Packed bitset 4 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask4 : Nat := sunMask% [
  "f7g17/6ffff7fffffecffff73ffffeg12/7fffffeg17/3fffff8g17/9fffffcg17/bg23/dfffffbg41/dff",
  "fffdg17/bfffffbg71/dg23/7g35/7g59/eg17/eg53/9g17/cg10/eg42/ag23/afffffbg34/eg11/eg89/7",
  "fffffefffff7fffffefffff7g65/eg11/7g12/9g10/7fffff7bg11/3g17/3g17/dfffff5g23/dfffffdg17",
  "/eg11/6g65/eg23/7g65/bg23/bg22/eefffffeg22/7g11/7g59/7g29/7ffffff7fffff9g17/bg17/dg29/",
  "dg35/3g503/dfffffeg23/dg35/eg82/eg41/eg17/eg30/3fffff7g65/bg17/bfffffbg17/bfffffbfffff",
  "eg59/ag29/bg203/dg35/dg29/7g59/bg35/bg125/7fffffdfffffdfffff7g59/dg29/7g17/cffff77g22/",
  "77ffff7g36/dg23/dg23/dg95/bfffffdg29/6g35/7g23/efffff6g17/efffffeg89/7fffff6g17/eg29/9",
  "g23/bg41/bfffffdg34/"]

/-- Packed bitset 5 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask5 : Nat := sunMask% [
  "7fffff7g11/67efff7fdfffeccfff77dfffeg11/77dfffeccg15/65cffffccfff64cffffecffff5dfff64c",
  "g16/9f7fffdg12/d7fffc8ffffbd3ffff8ffff7fffff397fffccbfffffffff99ffff4fffff487g10/dbfff",
  "0fffff3bffffb9bfffffffff5f6fffdffff7ff7ffdff7fffffeffffffff7ff6ffdg11/ddfeffeffefffdff",
  "ff65fffffff7ffc7f6ff67g10/55g17/3fffffffbffffb3ffff9g11/d7fff7aeg10/d3fffeaaffffbafffb",
  "9ffffa9ffffadefffe9afffffffff3ffffff9ffffb93ffffdfffffffff99fbffffffff9f9fff8d8affdfdf",
  "ff8dfeffdfffffdfdfffff9affffbbffffffffabbffff8feff8f8fffffffff88ffffcafffffb9fff7fffff",
  "efffff7g17/afaeff7fffff2faeg20/efafffbfbfff3fffffefeeffeg17/6fbfff3g11/67f6ff5fffff66f",
  "eff7ff7ffeccfff5fdfff45f6fff7f7ff5fd7g14/dfdfffeccfffcdfffffeceff77d7ff4fdfffccefff5fd",
  "7ffffffff91f7ffffffff37fbff1fdfffbffbffd3f3ff9fdfffffffff53d3ffdddfffffffff99dfff35fff",
  "f19f7ffffffff57dbff51dfff55g10/dfffff47feg14/1ff7ffafaeffdfffff37b7ff5ff7ff57ffffcfeef",
  "fbeafff9fffffafbfff8eg10/46e7ffffffff57ffff1fb7fffff7g20/3fb7g14/3fa6ff7fffff3bb3fffff",
  "fffaaeafffbbfff2befff2aa6ff6ef2fffee2ff3affff7aeffffbf3ffffffff7ff7ff7fffff7ff6ff7ff7f",
  "fffeg11/effffff7g17/eg14/7ff7ff7fe7g14/7fefff7ff7ff77dfff77ffff3bg10/7f9fffffdffffffff",
  "fbfffff77g22/bb9fffffffff3fdfff37dffffbdfff7f9fff73g23/bfbff6ea2g20/47c6fff7g12/9bffef",
  "eeffbbbfff66cfff5797ff0e82ff53f3ff229fffffffff7g156/eefffffdffffdcg11/dffffecg10/ddfff",
  "feeffffedg10/eeffffcdfffffdg11/d7fff9g18/b7fffffffffbdg12/7fffb9g16/dg12/87fffc87fffbd",
  "7fff89ffffeeffffb97ffffffff99faff1bfbff26fag15/3dfff25ffff77f7ff7fdfffffffffabaeffbfbf",
  "ff66efff2f86ff9ffaffffffff1fdg10/b93fffff7ffeff2ffbg17/ag11/aff6g11/bg10/eaffffffffefe",
  "fffbg14/3ffeg19/dffff5fffffbffffb7bfffbfb7g14/bfb7fffff7ffbff7ffffffffbbbfffffffffbfbf",
  "fffbdfffbf97fff3f7fff1fffff9ffffbbf7fffffffffbf7fffbfffffea6ffffbffffefeg10/a6fffff7ff",
  "ffbg22/aaffffbb7ffffafffffefffffbffffbag129/7fffff3bffff1ffbffffffffdf97ff8f8affffffff",
  "2fa6ff5ff7ff3bdfffccefffbafaff9d9fff3f9fffffffff4ca3fffae3fffffffff99fff9f93ffdfffff03",
  "ffffdfffff66afff5g11/5fffff9fafff57ffff1fbfffceafffaaafff9fbfff32g10/46afffe2effffffff",
  "fcfaffffbg125/7dffff5fffffdfffff7g12/cffff7fffff5cffff7g12/cfffffeg10/ddffff7ffffffcff",
  "fffdffff5dffff7efffffffffdfdfffddg11/eeg21/dg11/dfdfffdfcfffffeg10/dcg10/ccfffdfdffffc",
  "dfffddcg10/7f7ff15f7ff3fffff3fb7fffffffffddg15/77f7ffffffffdffffffbbfffffffff77fffff1f",
  "7fffff7ffffffff139fff559fff9b9fffffffffbff3ffbffbff36aaffffffffbfafff73f3ffffffff77f7f",
  "ff3f3ffffaafffffffffbbfff32bfff76e6ffb6ffffffefff3afffffaafff3fb3fff7g19/bffffdffffcca",
  "fffbdg16/bdbfffcdafffeeeffffdffff5fffff0ceffffcafff2fafff0g11/bffffdfffffdfffff99fbfff",
  "fbbg15/bfbff9dg10/dg17/b9ffffbbbfff99bffffdffffdffbg20/"]

/-- Packed bitset 6 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask6 : Nat := sunMask% [
  "77ffff7g11/67efff7fdfffeccfff77dfffeg11/77dfffeccg15/65cffffccfff64cffffecffff5dfff64c",
  "g16/9f7fffdg12/d7fffc8ffffbd3ffff8ffff7fffff397fffccbfffffffff99ffff4fffff487g10/dbfff",
  "0fffff3bffffb9bfffffffff5f6fffdffff7ff7ff5ff7fffffeffffffff7ff6ffdg11/ddfeffeffefffdff",
  "ff65fffffff7ff47f6ff67g10/55g17/3fffffffbffffb3ffff9g11/d7fff7aeg10/d3fffeaaffffbafffb",
  "9ffffa9ffffadefffe9afffffffff3ffffff9ffffb93ffffdfffffffff99fbffffffff9f9fff8d8affdfdf",
  "ff8dfeffdfffffdfdfffff9affffbbffffffffabbffff8feff8f8fffffffff88ffffcafffffb9fff7fffff",
  "efffff7g17/afaeff7fffff2faeg20/efafffbfbfff3fffff6feeffeg17/6fbfff3g11/67f6ff5fffff66f",
  "eff7ff7ffeccfff5fdfff45f6fff7f7ff5fd7g14/dfdfffeccfffcdfffffeceff77d7ff4fdfffccefff5fd",
  "7ffffffff11f7ffffffff37fbff1fdfffbffbffd3f3ff9fdfffffffff53d3ffdddfffffffff99dfff35fff",
  "f19f7ffffffff57dbff51dfff55g10/dfffff47feg14/1ff7ffafaeffdfffff37b7ff5ff7ff57ffffcfeef",
  "fbeafff9fffffafbfff8eg10/46e7ffffffff57ffff1fb7ff7ff7g20/3fb7g14/3fa6ff7fffff3bb3fffff",
  "fffaaeafffbbfff2befff2aa6ff6ef2fffee2ff3affff7aeffffbf3ffffffff7ff7ff7fffff7ff6ff7ff7f",
  "fffeg11/effffff7g17/eg14/7ff7ff7fe7g14/7fefff7ff7ff77dfff77ffff3bg10/7f9fffffdffffffff",
  "fbfffff77g22/bb9fffffffff3fdfff37dfff7bdfff7f9fff73g23/bfbff6ea2g20/47c6fff7g12/9bffef",
  "eeffbbbfff66cfff5797ff0e82ff53f3ff229fffffffff7g156/eefffffdffffdcg11/dffffecg10/ddfff",
  "feeffffedg10/eeffffcdfffffdg11/d7fff9g18/b7fffffffffbdg12/7fffb9g16/dg12/87fffc87fffbd",
  "7fff89ffffeeffffb97ffffffff99faff1bfbff26fag15/3dfff25ffff77f7ff7fdfffffffffabaeffbfbf",
  "ff66efff2f86ff9ffaffffffff1fdg10/b93fffff7ffeff2ffbg17/ag11/aff6g11/bg10/eaffffffffefe",
  "fffbg14/3ffeg19/dffff5fffffbffffb7bfffbfb7g14/bfb7fffff7ffbff7ffffffffbbbfffffffffbfbf",
  "fffbdfffbf97fff3f7fff1fffff9ffffbbf7fffffffffbf7fffbfffffea6ffffbffffefeg10/a6fffff7ff",
  "ffbg22/aaffffbb7ffffafffffefffffbffffbag129/7fffff3bffff1ffbffffffffdf97ff8f8affffffff",
  "2fa6ff5ff7ff3bdfffccefffbafaff9d9fff3f9fffffffff4ca3fffae3fffffffff99fff9f93ffdfffff03",
  "ffffdfffff66afff5g11/5fffff9fafff57ffff1fbfffceafffaaafff9fbfff32g10/46afff62effffffff",
  "fcfaffffbg125/7dffff5fffffdfffff7g12/cffff7fffff5cffff7g12/cfffffeg10/ddffff7ffffffcff",
  "fffdffff5dffff7efffffffffdfdfffddg11/eeg21/dg11/dfdfffdfcfffffeg10/dcg10/ccfffdfdffffc",
  "dfffddcg10/7f7ff15f7ff3fffff3fb7fffffffffddg15/77f7ffffffffdffffffbbfffffffff77fffff1f",
  "7fffff7ffffffff139fff559fff9b9fffffffff3ff3ffbffbff36aaffffffffbfafff73f3ffffffff77f7f",
  "ff3f3ffffaafffffffffbbfff32bfff76e6ff36ffff7fefff3afffffaafff3fb3fff7g19/bffffdffffcca",
  "fffbdg16/bdbfffcdafffeeeffffdffff5fffff0ceffffcafff2fafff0g11/bffffdfffffdfffff99fbfff",
  "fbbg15/bfbff9dg10/dg17/b9ffffbbbfff99bffffdffffdffbg20/"]

/-- Packed bitset 7 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask7 : Nat := sunMask% [
  "g19/7ffff7fffffecffff77ffffeg12/7fffffeg17/7fffffcffff77g11/5fffffcg17/bg23/dfffffbg17",
  "/bfffffdg11/bfffffdfffffdg17/bfffffbg71/dg11/dfffff7g11/7fffff7g11/5g71/eg17/eg11/eg11",
  "/7g29/bg17/dg11/dg41/9g17/9fffffbfffffbffff7fffffeg23/efffff7fffffeg41/efffffeg23/7g11",
  "/eg11/eg11/eg71/eg24/9g10/77ffff7g12/3g35/9fffff5ffff79g16/75fffffdg65/7g29/eg11/7g11/",
  "7g65/bg10/eefffffbfffffbg10/eeg17/efffffbg16/7g11/7g96/7g11/bg59/bg35/3g23/bffffeg23/e",
  "g23/effffffbfffff7fffff7ffffeffffff7ffffeg264/dg83/eg11/efffffeg17/dg11/eg23/dg35/eg46",
  "/eg35/eg59/eg30/bfffff7g65/bg11/7fffffbfffffbg17/bfffffbfffffeg11/eg47/ag29/bg142/7g17",
  "/eg11/eg24/efffffdg16/7eg17/dg28/77ffff7g11/7g42/bg17/7g17/bg125/7fffffdg11/7g17/7ffff",
  "fdg35/dg29/7g17/dg71/dg23/dg23/dg95/bfffffdg29/6g35/7g23/efffff6fffff6g11/efffffeg11/7",
  "g59/efffffeg11/7fffff6g11/7fffff6g29/bg23/bg41/bfffffdg34/"]

/-- Packed bitset 8 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask8 : Nat := sunMask% [
  "7g17/efffff7fffffefffff77ffffeg12/7fffffeg17/7fffffeffff77g11/7ffffeeg36/dffffd8ffffbd",
  "fffffcg10/397fffccg10/99ffffcfffff48g16/6fffff3bffffb9g27/dff7fffffeg11/eg17/effeffeff",
  "fdfffff5g10/e7f6ff67g10/55g30/bfffff9g11/dfffffeg11/dbffffaaffffbafffb9ffffag11/efafff",
  "ffffff7ffffff9ffffb9bg26/9fdfffffdbffffdfff9g13/dfffff9bg21/9ffffbfdfffffffff9dffffdbf",
  "ffffb9fff7fffffefffff7g17/effeff7g35/bg11/efffffeg17/6fffffbg17/7ffffffffeff7ff7ffefcf",
  "ff7g14/7ffffdg15/dfdg21/7fdfff6fffffcfeg33/9g12/bffff9g14/bg15/9fffffdffff99g10/dfffff",
  "fdffffddg42/ag22/7ffffffeg22/eg11/6g11/7ffffffbg29/b7g14/bfeeff7fffffbbb3g15/bbffffbg1",
  "0/7ef2fffeeaffffffff7eeffffbg124/77dg21/7fdfffffdg15/7g24/b9fffffffffbfdg11/dfff7f9fff",
  "77g28/efaag20/cfceg16/9bffefeeffbbbffff6ffffd79ffffec2fff3fbffa69g257/d7g22/bg28/b9g29",
  "/8ffffccffffbdffffe9ffffeeg28/eg23/dg24/eg10/effffffeffffffeffffffffdg20/7g38/affeg11/",
  "bg10/eag14/bg14/bffeg35/bfffffbfb7g14/bffffffff7ffbg35/bff7g20/bg36/efeg17/7g27/afffff",
  "bffffffeg16/bg154/dfffffef8affffffffafefff5ff7ffbfdfffdfefffbefafffd9g15/7ff3fffeeg10/",
  "d9fff9f9bffffffffeg11/eeafffdg17/bfffffd7ffffbfbfffffffffaeafffbfbffff3g11/6efffefeg16",
  "/bg126/dg29/effff7fffffdcg17/cfffffeg10/dg12/cfffffdffffddffff7efffffffffdfdg53/dfffdf",
  "cg33/dfdfffffffffdfcg27/bfbg10/dg70/9fffffddbfff9bbg22/eaeg10/affff3g11/7fffff3f7ffffa",
  "efffffffffbfffff6fffff6effff6ffffffeffffefffffaafffffbffff7g29/cceffffdg22/cdg11/dffff",
  "5fffff4cfffffcffff6feg20/dg19/bbg50/b9fffffbffff9dbffffdg28/"]

/-- Packed bitset 9 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask9 : Nat := sunMask% [
  "8f22163f22310f2a10ff22104f223cffaf911f3b100f221e8fae900fb3540f261fafabf19ff3bffffff00f",
  "ff102f221c8fafd04ff21fff2219afbf90002206bf222f6f666ff0200040222c88af8399391044f11fffff",
  "f000ff0400240feaabf111f19ffffff000ff0f00202404af8240f007f3b3f9a9b8844466f67f667dcefcd4",
  "f46454546677666f7d55ff5544645g12/766667eeeeff5557fdg12/444645444ffd444f475f575ddedfcdf",
  "fffff63f62a56a6087f971dcf8eaac2a6ff5f97b972e6aaffffff42cf1862a62aeabeff739719ffffff539",
  "ff942860fffffff468f0f5f8609ffffff333333ffffff1333135f37131d13335f53fb1113b311531b51375",
  "35b1b33g24/111ff7111313519bff155f135f1393df9b9b040f286ff2a21c22000f4200f6f22acc8afc151",
  "3f1ffffff44e2f284fb10cf0200aeabbf151f19ffffff840ff4cc8a88ffffff040f004f820f9efb9845467",
  "4ffffff182f300f0a901513334003f4111f9500721ff4f2d0000b10ffffffaaaabf11171bffffff000ff0f",
  "fffff420af8140f10cf8a9f9b9bb800432063f222f26f22ffffff044222ff62f09fdb9b004202ffffff00c",
  "b50414f40ffffff115f19ffffff00dff0ffffff404bf8046f084ff221feffcc898ff967ff6754ff451f0f0",
  "f442ff3400ff1111f95004f114f7f4d410f11444f01g18/010ff98fff89502ff9ffffff4f0f019b9f992f2",
  "22263f2333ff2222f2222262222ffffff7333b326e222f66262666f76f2222feeeeff333fbbffffff222ff",
  "272222f622afa362f226f2a33baffaa66ff6f67f66f77f77f6fe66fffffff6ee6ff7ff7ffffffff66e76fe",
  "efffff6e66fffffff77ff7fffffffe6efff6fe76fffffffeeefef7ff77fffffff220a2067f66f3333912ff",
  "f0026422fe202f53333ff22f2f86222ffa28f1062f220aaaabff397b9ffffff2f4ff022f200f31bf92e0f0",
  "06ff211bb9bc8g13/222320f0203f40222ffffff1113d340c2f2f133f3000b12f1133beeeeff33f7bbffff",
  "ff100ff2200206511bfb2f0f024f420f9a9b8eg121/00f22ffffeff02f00ff8f88f4ff23f10ff0f33fb3f0",
  "5f00f0ff40f00f10f20f0ffffffff11f19fffffff10ff0f0ff0ff88ff8f40f00ff2f1ffabf8840032063f3",
  "22f02300ffffff1413226223f2999b99ffffff402360000f10511311ffffff11f719ffffff4f0ff8000304",
  "f10bf8040f004f0301fa9f88800f2063ff22102f810fff10040f32c0fff0f93f9f004f42403ff0644f54c0",
  "0f00afafbf333f3bffffff200ff10f0f80f11ff9044f0f4f9ff19a9f8944672f67f622f436202f3624f436",
  "224c37f01537b10476204c2768f42fb455373ffeaebf3f373dffffff8caff88caeaf4f2ff80c2f604f2621",
  "ffffffff8abbeff2739f22138f42f38f223fcf46f7ff9bbb8f63f3efa27bcf4f57cf4657afaabg13/8f4ff",
  "f8f0213cf0bfbffffffcf0693bfdb9bfffffff3f333f02f00ff1311f40f22f222f2f11fd1f0c240f62362f",
  "00b10fffffffaaafff19719fffffff11ff1ff02f0f02af8ff0f00ff0f0fffffff002f2267ff2210af084f4",
  "f44260f22622ff2111ff500ff04482f440f0f50400f00aabfbf331f19ffffff020ff0ffffff480fff55ff5",
  "54f0f419a9f9830226073ff33557755fff200dceeef5f23f09dbbf930630f51224f10ab10506f20bafabf1",
  "1b719ffffff106ff85f22f0f02ff83f2f085f3f0f9fbb88880320ffffffd567448f0300c447f6d113f1911",
  "39182fb02c02750880b92c00300aabbbf911759g12/c00380cf0bf8940f22ffffff9a9b88edceec6ff6667",
  "6e6666f46f474cff66f46f47557d5f446c4f56f44644fd464c66fefeeff75575fffffffefeffc764644744",
  "ffc64fff46f6e67fedffc080b2063ff221027410f03002ef3225f83f03333b32043f0f233410f0ff0e0034",
  "2faabbg13/000fff8f8bf85f0bff1c0f024f0311fa9f888c8ffceffbaebfaaafff8a8c8c8aafffffffbfbb",
  "bfffffffeeeefe8d8f9cfc8aacaeaabf9d9f9g13/8cca8cdd9bfd8d8f8ccf8a8dffffff21022867f666f13",
  "2000f0201ffffff4102f01113950142004122c0010b18490240ffffff111719fffffff10ff0ffffffc30ff",
  "8171f534f0a019bfb88222e3363f632faafba2ff63666263a6226f23337b3226e33eafeff222f7262263ae",
  "eeeff73773bffffff666ff632f632622eff26ff326fa63bbebfbb501220ffffff542642cffa8f44aff2440",
  "2f151939144464442224f582b34404200eaaaff5f575dffffffe00ff04003f0400af86f2f236f2223fffff",
  "f1d2220fbf2223b33231f2f005d6666ffffff1d339f1962f05d2f415d6f74592200fbeabf19371fffffff1",
  "96fff1da300ffffff9dff005f22019bfbff"]

/-- Packed bitset 10 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask10 : Nat := sunMask% [
  "f22163f22310f2210ff22104f223cffaf911f3b100f221c8fae900fb3140f221aafabf11f739ffffff00ff",
  "f100f221c8faf904ff21fff2219afbf900022063f222766666ff0200040222c88af8111391004f00ffffff",
  "000bf0400200aaaabf111719ffffff000ff0f00200400af8040f007f333f9a9b8844466f67f667dceecd4f",
  "46454446676666f75557d5444645g12/666667eeeeff55575dg12/444645444efd444f455f5755dedfcdff",
  "ffff63f62a52a6085f9719ce8eaa4286ff53979962e62affffff428f1862a62aeaaebf539719ffffff539f",
  "f942860fffffff468f0f4f8609ffffff333333ffffff1133131f13131513335f13f3111393115313513353",
  "111b13g24/111ff3111313511bfb151f135f13139b9b9b040f2067f2221422000f0200f4f222cc8af81513",
  "f1ffffff4422f004fb104f0200aeaabf151719ffffff040ff08c8a88ffffff040f004f020f9efb88444674",
  "ffffff102f100f02101513334002f0111f9100421ff0f250000b10ffffffaaaabf111719ffffff000ff0ff",
  "ffff400af8040f10cf8a9f9a9b9800422063f222326f22ffffff044222ff42f099db99004200ffffff004b",
  "10404f00ffffff115719ffffff004ff0ffffff404af8044f004ff201dedfcc888ff967ff67546f450f0f0f",
  "040ff3400ff1111f91004f014f6f45000f11400f01g18/000ff18fff89400ff9ffffff4f0f019b9f992f22",
  "2263f2223ff2222f2222262222ffffff3333b3226222622262666f7662222feeeeff33373bffffff222ff2",
  "22222f622afa262f226f2223babbaa66ef6f67f66f77f77f6fe66fffffff66e6ff77f7ffffffff66e66fee",
  "efff66e66fffffff77f77fffffff66efff66e66fffffffeeefef7ff77fffffff22022067f66f3333112fff",
  "0026022f6202f03333bf22f2f06222ff220b1062f200aaaabf331719ffffff2f0ff022f200731bf9260f00",
  "6ff201ba9b88g12/3222220f0202f40222ffffff1113930042f25133f3000b12511313eeeeff33373bffff",
  "ff000ff2000202511bfb0f0f024f020f9a9b8ag121/00f20fbffaff02f00ff8f88f4ff22f00ff0f33fb3f0",
  "4f00f0ff40f00f10f00f0ffffffff11f19fffffff00ff0f0ff0ff88ff8f40f00ff0f0ffa9f8800032063f3",
  "22f02300ffffff0403226223f2999b99ffffff402340000b10511311ffffff11f719ffffff0f0ff0000300",
  "f00bf8040f004f03019a9b88000f2063ff22102f000fff00040f2240fff0f11f9f004f00402ff0444f5440",
  "0f00aaafbf333f3bffffff000ff00f0f00511ff9040f0f4f0ff19a9f8804262f67f622f426200f2620f426",
  "224426f01537b1046620442660f42f3055373faeaebf153739ffffff8caff88caeaf4f2ef8042f204f2621",
  "ffffffff8abbeff2339f22138f02f38f023fcf46f79f9b9b8f42f3ef2273cf4f57cf4657afaabg13/8f0ff",
  "f8f0213cf0afbffffffcf02139f9b9bfffffff3f333f02f00ff1311f40f22f222f2f11f91f04200f22262f",
  "00b10fffffffaaabff11719fffffff11ff1ff02f0f00af8ff0f00ff0f0fffffff000f2063ff22102f004f4",
  "f44040f22622ff2111ff100ff00402f400f0f10400f00aaafbf111f19ffffff000ff0ffffff400fff55ff5",
  "54f0f019a9f8810222073ff33557755fff200dceeee5f22f099bbf910620f50224f102b10502f00bafabf1",
  "13719ffffff102ff01f22f0502ff81f2f005f2f0f9abb88800320ffffffd467448f0300c447f6d113f1911",
  "39180f300c02340800b10c00300aaabbf911719g12/800300cf0bf8840f00ffffff9a9b88ecceec67f6667",
  "666666f46f4644f666f46f47557d5644644646f44644f5464464feeeeff75575dffffffeccffc644644644",
  "efc64fff46f6667fedffc00032063ff221023000f030026f3224f03f03333b30043f0f023400f0bf040030",
  "0aaabbg13/000fff8f8bf84f0bff040f004f03019a9b888c8ffceffaaebeaaaeff8a8c8c8aaeffffffbfbb",
  "bfffffffeeeeee8c8b9ccc8a8caeaabf9d9f9dg12/8c8a8cdd9bfd8c8f8ccf8a8dffffff01022067f666f1",
  "22000f0200ffffff4102f0111391014200412240010b10410200ffffff111719fffffff10ff0ffffff410f",
  "f8151f114f02019bfb8822263263f632baaeba2ff6322626326226f23337b3226632eaaeff222f32622632",
  "eeeeff33373bffffff666ff622f632622eff26ff326f2633babfba400220ffffff502200cffa8f440ff240",
  "02f051139144464440224f400b10400200eaaabf55575dffffff400ff04002f0400af8662f226f2223ffff",
  "ff1922207bf2223b22221f2f005d6666ffffff19339f1962f0592f405d6f54592200bbaabf19371fffffff",
  "192fff192200ffffff1dff005f22019bbbff"]

/-- Packed bitset 11 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask11 : Nat := sunMask% [
  "f22163f22310f2a10ff22104f223cffaf911f3b100f221e8fae900fb3540f261fafabf11ff3bffffff00ff",
  "f102f221c8fafd04ff21fff2219afbf900022063f22276f666ff0200040222c88af8311391044f11ffffff",
  "000ff0400240feaabf111f19ffffff000ff0f00202404af8240f007f3b3f9a9b8844466f67f667dcefcd4f",
  "46454546677666f7555ff5544645g12/766667eeeeff5557fdg12/444645444ffd444f475f575ddedfcdff",
  "ffff63f62a56a6087f971dcf8eaa42a6ff5f97b972e6aaffffff42cf1862a62aeabeff739719ffffff539f",
  "f942860fffffff468f0f5f8609ffffff333333ffffff1333135f37131513335f53fb1113b311531b513753",
  "531b33g24/111ff7111313519bff155f135f1393df9b9b040f286ff2a21422000f4200f6f22acc8afc1513",
  "f1ffffff4462f204fb104f0200aeabbf151f19ffffff040ff4cc8a88ffffff040f004f820f9efb98454674",
  "ffffff102f300f0a901513334003f4111f9500721ff4f2d0000b10ffffffaaaabf11171bffffff000ff0ff",
  "ffff420af8140f10cf8a9f9b9bb800432063f222f26f22ffffff044222ff62f09fdb9b004202ffffff00cb",
  "50414f40ffffff115f19ffffff00dff0ffffff404bf8046f084ff221feffcc898ff967ff6754ff451f0f0f",
  "442ff3400ff1111f95004f114f7f4d410f11444f01g18/010ff98fff89502ff9ffffff4f0f019b9f992f22",
  "2263f2333ff2222f2222262222ffffff7333b3266222f66262666f7672222feeeeff333fbbffffff222ff2",
  "72222f622afa362f226f2a33baffaa66ff6f67f66f77f77f6fe66fffffff66e6ff77f7ffffffff66e76fee",
  "fffff6e66fffffff77ff7fffffff66efff6fe76fffffffeeefef7ff77fffffff220a2067f66f3333912fff",
  "0026422f6202f53333ff22f2f86222ff228f1062f220aaaabff397b9ffffff2f4ff022f200731bf9260f00",
  "6ff211bb9bc8g13/222320f0203f40222ffffff1113d34042f2f133f3000b12f1133beeeeff33f7bbfffff",
  "f100ff2200206511bfb2f0f024f420f9a9b8eg121/00f22ffffeff02f00ff8f88f4ff23f10ff0f33fb3f05",
  "f00f0ff40f00f10f20f0ffffffff11f19fffffff10ff0f0ff0ff88ff8f40f00ff2f1ffabf8840032063f32",
  "2f02300ffffff1413226223f2999b99ffffff402360000f10511311ffffff11f719ffffff4f0ff8000304f",
  "10bf8040f004f0301fa9f88000f2063ff22102f810fff10040f3240fff0f13f9f004f42403ff0644f54400",
  "f00afafbf333f3bffffff200ff10f0f80f11ff9044f0f4f9ff19a9f8944672f67f622f436202f3624f4362",
  "24437f01537b1047620442768f42fb455373ffeaebf3f373dffffff8caff88caeaf4f2ff8042f604f2621f",
  "fffffff8abbeff2739f22138f42f38f223fcf46f7ff9bbb8f63f3ef227bcf4f57cf4657afaabg13/8f4fff",
  "8f0213cf0bfbffffffcf0693bfdb9bfffffff3f333f02f00ff1311f40f22f222f2f11fd1f04240f62362f0",
  "0b10fffffffaaafff19719fffffff11ff1ff02f0f02af8ff0f00ff0f0fffffff002f2267ff22102f084f4f",
  "44260f22622ff2111ff500ff04402f440f0f50400f00aabfbf331f19ffffff020ff0ffffff400fff55ff55",
  "4f0f419a9f9830226073ff33557755fff200dceeef5f23f09dbbf930630f51224f10ab10506f20bafabf11",
  "b719ffffff106ff85f22f0f02ff83f2f085f3f0f9fbb88800320ffffffd567448f0300c447f6d113f19113",
  "9182fb02c02750800b92c00300aabbbf911759g12/c00380cf0bf8940f22ffffff9a9b88edceec6ff66676",
  "66666f46f4744ff66f46f47557d5f446c4f56f44644fd464c66fefeeff75575fffffffefeffc764644744f",
  "fc64fff46f6e67fedffc000b2063ff221027410f030026f3225f03f03333b32043f0f233410f0ff0600342",
  "faabbg13/000fff8f8bf85f0bff140f024f0311fa9f888c8ffceffbaebfaaafff8a8c8c8aafffffffbfbbb",
  "fffffffeeeefe8d8f9cfc8aacaeaabf9d9f9g13/8cca8cdd9bfd8d8f8ccf8a8dffffff21022867f666f132",
  "000f0201ffffff4102f01113950142004122c0010b18410240ffffff111719fffffff10ff0ffffff430ff8",
  "171f534f0a019bfb88222e3363f632faafba2ff63666263a6226f23337b3226e33eafeff222f7262263aee",
  "eeff73773bffffff666ff632f632622eff26ff326fa63bbebfbb501220ffffff542642cffa8f442ff24402",
  "f151139144464442224f502b34404200eaaaff5f575dffffff600ff04003f0400af86f2f236f2223ffffff",
  "1d2220fbf2223b33231f2f005d6666ffffff1d339f1962f05d2f415d6f74592200fbeabf19371fffffff19",
  "6fff1da300ffffff1dff005f22019bfbff"]

/-- Packed bitset 12 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask12 : Nat := sunMask% [
  "bfffff7fff7ffeffefffffff3fff7fefffff7fffffaeffefffffff36ff7fe6g22/aeffff26ff6fefffff37",
  "g11/eg13/66ffff666ffffffff9f73fc8efbfbd7f1ffcffdfffffff08ff2f2cff0fffffffd9ff9fffffff0",
  "8ff8fc8eeaf2cef8f4fff0fffffffa9ff8dfdffff7f66fffefefffffff5fdff7ffeeffffffffddcecdg12/",
  "77eef7efeefffddffdg12/47c64fc7fffd45dff7ffffffdfdfedffffff67f7ee7fe67effffffff9ffbfeae",
  "ff5fd7f9faefeeffffff6fcf7a6faefafabefffb9ff9ffffffdb9ff956864fffffff579g39/9fdffbdfdbf",
  "bdbdbff9bffffddfffffbdbfbg24/d99fff9f9bfbffffff9ddfffffffffdf9ffbbffffbeffff67efe66g12",
  "/eefafe77fff3fffffffffbffb6fb72effaf2eefbffbffffbffffffeffffeeefaeaffffff26fffaffffffb",
  "ffbfbdg11/7eeff6ffffff3fbf73cc8fff5bdfd7fffffff5f7d3388b56ffffffbffbffdddfdfffffff00ff",
  "faffffff73dbfb1fbff2ffffff9f9bfaf9dbg20/9fdffbfffffbdfdbdb99dg11/dbd9fbdfdbffffff99dff",
  "9ffffff9fdff9ffffffdbdbf99dg16/d9bff96fffe77eff67g12/cfaffb53dfd59ddfddffff5d65df554fe",
  "fd1g18/8bfff99fffcb52fff9g12/9b9ff9bfbbff7ff7f7fff666ffffff3fbf77fffffffff7f7aeeeeefff",
  "3776eef76ffffffeeeefffbbfffffffff2abfff7ef26f6ffafe3ffff7fffffffafffeffffff7ff77f7ff7g",
  "14/eeeg15/77f77feefffff6eeg21/7ffff6fe76g25/bb9bff77f7ff7ff7f7ffffff7fdfffffdbffffffff",
  "bbfffd73b3fffb9ffd7bfbf5bbbbfffb9ffdffffff3ffffd37fbffffdbff7f9ff5ffffffffdffdg13/ee6g",
  "10/dg15/cfcefef1b3f3fffffff39bfbeeeeffbbfffbffffff119ffb2c82d653fbfb2f9ff2fffffffeffee",
  "g121/ddg10/eef6eg10/77fdeffef7fff7fcdfefffff75ffcf74f6cg10/ddffdfffffff7fffffcffeffeef",
  "fef6fff6g10/ecff9ff9f7f766g14/bf73fffffffbdfd9fffffff3b773f88fd8g13/dffddffffffff8ff8f",
  "c8ffff3dff8fcdff8fffffffedfecffffffefffee7effe7g19/bffdf8cffce51bff36fcf54f7bff7afbfff",
  "ffbffbffffff2f8ff99f8fcaf3dff90fdg10/e9ff9dg14/777g12/dfbffb57f7f58efeec7fb77bfeaffc57",
  "bfffffaeffbfbffdffffffbfbff9ffffff5ffff98efff8g14/bbfbfffffffff7f7ffffff9fbf7fdfdfffff",
  "ffffbfffffffb37bffdf57dfdff7bfbbg14/9fdfff9f93f3dfdbg14/bfdbfbfffffff7f77ffeeff7ffffff",
  "ff9f73feaefbffffd1f8cecff7b777ff8ff1g25/1dff9ffc7f3f3eff9ffdff9g132/b9fbf97ffff7g12/df",
  "ffffdfabfaffffffbaefff57f7ff30abf052eff0bafaff9dbff9ffffff30eff95fa2f2f2eff87ffffcffff",
  "ff9fbbf9d99g11/effeffffffdfdff7ffffffdfdfd19affcfd1bf5fa88ff2ffffffaabfff9f9fd9g12/quadGeo6R00PosZ_c48",
  "fc6efcffff49ff2fffffffa9fe8fddffd6ff6f77ef6f6ffffff7fdfffefcefefffffffecefcfdfffd6ceff",
  "4feceffefeefffddfffffffffefeffe7ee6f6ffffff6dfff4g13/99bf9f7fff6fee7g13/3ff8bfef3f3f3f",
  "9cffcf3b3f1ffffffff8bf2fbag16/29fffff8bfaffcbfffd9ffbfffffffa9fff9d9fffffffeeg12/9fbg2",
  "7/bd8ffcfe8fffbfbfffdd9g15/9ccfefdfdffdbd9g17/bbfdf7f7f7ffff77g13/dfbffd3f3ffbbfffff3f",
  "3f7ffffffffbff7g19/1bfffffffffd3ffff97bff7ffffff9bfbfdbffffbe7ff7effeffeffffffffbf7bef",
  "affb73fff3eeeffffbffff22aff2e3affag18/6eeffe36ff7fe7efff3efff2ffffffbfbffbg120/9dfbfdf",
  "ffeeeffffeg19/dffbdfdfeffcfdbfddfdeffcffaafeffeeff99ffdfffffff99efff9dfbceg18/9bfbff"]

/-- Packed bitset 13 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask13 : Nat := sunMask% [
  "bfffff7fff7ffeffefffffff3fff7fefffff7fffffaeffefffffff36ff7f66g22/aeffff26ff6fefffff37",
  "g11/eg13/66ffff666ffffffff9f73fc8efbfbd7f1ffcffdfffffff08ff2f2cff0fffffffd9ff9fffffff0",
  "8ff8fc8eeaf2cef8f4fff0fffffffa9ff8dfdffff7f66fffefefffffff5fdff7ffeeffffffffddcecdg12/",
  "77eef7efeefffddffdg12/47c64f47fffd45dff7ffffffdfdfedffffff67f76e7fe67effffffff9ffbfeae",
  "ff5fd7f9faefeeffffff6fcf7a6faefafabefffb9ff9ffffffdb9ff956864fffffff579g39/9fdffbdfdbf",
  "bdbdbff9bffffddfffffbdbfbg24/d99fff9f9bfbffffff9ddfffffffffdf9ffbbffffb6ffff67efe66g12",
  "/eefafe77fff3fffffffffbffb6fb72effaf2eefbffbffffbffffffeffffeeefaeaffffff26fffaffffffb",
  "ffbfbdg11/7eeff6ffffff3fbf73cc8fff53dfd7fffffff5f7d3308b56ffffffbffbffdddfdfffffff00ff",
  "faffffff73dbfb1fbff2ffffff9f9bfaf9dbg20/9fdffbfffffbdfdbdb99dg11/dbd9fbdfdbffffff99dff",
  "9ffffff9fdff9ffffffdbdbf99dg16/d9bff96fff677eff67g12/cfaffb53dfd59ddfddffff5d65df554fe",
  "fd1g18/8bfff99fffcb52fff9g12/9b9ff9bfbbff7ff777fff666ffffff3fbf77ffffff7ff7f7aeeeeefff",
  "3776eef76ffffffeeeefffbbfffffffff2abfff7ef26f6ffafe3ffff7fffffffafffeffffff7ff77f7ff7g",
  "14/eeeg15/77f77feefffff6eeg21/7ffff6fe76g25/bb9bff77f7ff7ff7f7ffffff7fdfffffdbffffffff",
  "bbfffd73b3fffb9ffd73fbf5bbbbfffb9ffdffffff3ffffd37f3ffffdbff7f9ff5ffffffffdffdg13/ee6g",
  "10/dg15/cfcefef1b3f3fffffff39bfbeeeeffbbfffbffffff119ffb2482d653fbfb2f9ff2fffffffeffee",
  "g121/ddg10/eef6eg10/77fdeffef7fff7fcdfeff7ff75ffcf74f6cg10/ddffdfffffff7fffffcffeffeef",
  "fef6fff6g10/ecff9ff9f7f766g14/bf73fffffffbdfd9fffffff3b773f88fd8g13/dffddffffffff8ff8f",
  "c8ffff3dff8fcdff8fffffffedfecffffffefffee7effe7g19/bffdf8cffce51bff36fcf54f7bff7afbfff",
  "ffbffbffffff2f8ff99f8fcaf3dff90fdg10/e9ff9dg14/777g12/dfbffb57f7f58efeec7fb77bfeaffc57",
  "bfffffaeffbfbffdffffffbfbff9ffffff5ffff98efff8g14/bbfbfffffffff777ffffff9fbf7fdfdfffff",
  "ffffbfffffffb37bffdf57dfdff7bfbbg14/9fdfff9f93f3dfdbg14/bfdbfbfffffff7f77ffeeff7ffffff",
  "ff9f73feaefbffffd1f8cecff7b777ff8ff1g25/1dff9ffc7f3f3eff9ffdff9g132/b9fbf977fff7g12/df",
  "ffffdfabfaffffffbaefff57f7ff30abf052eff0bafaff9dbff9ffffff30eff95fa2f2f2eff87ffffcffff",
  "ff9fbbf9d99g11/effeffffffdfdff7ffffffdfdfd19affcfd1bf5fa88ff2ffffffaabfff9f9fd9g12/quadGeo6R00PosZ_c48",
  "fc6efcffff49ff2fffffffa9fe8fddffd6ff6f77ef6f6ffffff7fdfffefcefefffffffecefcfdfffd6ceff",
  "4feceffefeefffddfffffffffefeffe7ee6f6ffffff6dfff4g13/99bf9f7fff6fee7g13/3ff8bfef3f3f3f",
  "9cffcf3b3f1ffffffff8bf2fbag16/29fffff8bfaffcbfffd9ffbfffffffa9fff9d9fffffffeeg12/9fbg2",
  "7/bd8ffcfe8fffbfbfffdd9g15/9ccfefdfdffdbd9g17/bbfdf7f777fff777g13/dfbffd3f3ffbbfffff3f",
  "3f7ffffffffbff7g19/1bfffffffffd3ffff97bff7ffffff9bfbfdbffffb67ff7effeffeffffffffbf7bef",
  "affb73fff3eeeffffbffff22aff263affag18/66effe36ff7f67efff36fff2ffffffbfbffbg120/9dfbfdf",
  "ffeeeffffeg19/dffbdfdfeffcfdbfddfdeffcffaafeffeeff99ffdfffffff99efff9dfbceg18/9bfbff"]

/-- Packed bitset 14 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask14 : Nat := sunMask% [
  "g42/eg17/eg29/eg55/dfffff8effffdfffffcg29/9g11/ag11/ceg16/9fffffdffffffeg14/dfdffffffe",
  "g29/effeffeffffdg15/cffeg20/dfdfffffffffeg19/9fffffefffffdfffffeg15/efffffffbg23/9g51/",
  "9fdfffffdbffdfdbff9fffffdg37/bfff9f9fffffffffdg13/9fffffffffeffffffffeg14/effbg35/bffb",
  "g41/bg19/efffffffffbfbfffef8g33/bffbg14/8g13/dbffdg11/9f9bg26/9fdfffffffffdfdbff9fdg27",
  "/9fdfffffffff9g13/dbffdg17/dfffffeg23/efbfffffffffbg17/cg23/cg29/9fbg45/afeeg38/afbfff",
  "fffafffffag182/bg31/bfffffffffbfffffbg43/eeg26/cfceg17/bffefeeffbg11/9fbfffaf8afffffbf",
  "feg259/dg23/bg59/afffff8g23/dg45/eg23/eg17/efefffdg11/cg13/dg39/dfffff9g41/bg17/dg41/9",
  "fbg15/bg41/dfffffbf9fffffdg15/bfdg17/eg11/bffffffeg10/ceg46/cg171/dffffffffbffffffffbf",
  "ffffdg11/dfffffbffbff9g11/bffffffffbg20/9ffbg16/eg27/bg23/afffffbfbg15/efafffffeg143/d",
  "g11/eg17/cbfffffbffffcg18/bg34/cbg20/dg97/dg57/dg49/bg15/dg11/9g11/eg25/ag27/eg23/efef",
  "ffbfffffffeg15/bfbg123/dg35/dffbffdg20/bffffffffbg11/9fffffdg29/"]

/-- Packed bitset 15 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask15 : Nat := sunMask% [
  "g42/bg11/bfffffeg23/bfffffag55/9ffbff9ffbffdff9ffdg11/bffbfffffdffffffff9ffbffffffffbf",
  "fbff9ffbffdffffffffdffffffff9ff9g10/efffefffffffffdfdfffffeg35/eeffffdffdg12/cg23/dfdf",
  "fdffffffefffeeg14/9ffbffafffdfdff9g17/beffffaffbg21/df9fffffffffdg41/9fdfffffdffbdfdbf",
  "f9g14/bfbg26/bfff9f9ffbffffffdfdg11/dfffffffffeffffefffeg14/effffefffffbg12/bfffffeffe",
  "fbeg10/bg24/eg11/bffffbg14/efffffffffbfbfffcf8fffdg15/dg13/bg17/8g13/dbffdg11/bf9bg26/",
  "9fdffbffffffdfdbdf9g14/bfbfffffbffffff9fdff9ffffff9ffff9ffffffffdfffdg47/cg11/9g17/cg2",
  "3/cg29/dg47/bg41/afbffffffafffffafeg180/bg13/bg17/bfffffffffbfffffbg43/eeg47/bg20/9fff",
  "ffafdafffffbffefdg266/eg17/bg23/bfffffbg16/ddffffffffefffffdffffffffag14/dffdg10/eeg30",
  "/dfffffdg35/efefffdfdffeffdfffcfdg11/dg35/bffbffffffbg10/bffbg15/bfbfffffffffbfbffbg17",
  "/eg78/bfbg15/9fffffbf9ffbffdg15/bffbg16/eg11/bffbg10/ddffdfdfffffffffbffbg29/dfffffbg1",
  "68/dfffffdffffbffffffbfffffdfffffbffbfbdffff8bffaff9ffff9ffffffbffffbfffbfafffffafffff",
  "cffffffbffbg16/eg26/bbg11/bfbffbffffffafffffbfbffbg14/bfffffeffffffffeg11/bffffffeg19/",
  "dfffefcg11/dffdfffffdg12/efefffffdfffffffffefeffefffffeg11/dg23/effeg14/bff8ffefffffff",
  "fdffdfffff9fffffffffbfaffbg29/cbffffdg11/9g27/dg47/dg83/dffbg46/bg15/dg11/9ffbfdg14/eg",
  "11/bffbffeffffffffbg18/effffeg18/efeffebfffffffeffffffffeffffffffbffbg156/dffbdfdffffd",
  "g24/bfffdfffffff9fffffdffbg26/"]

/-- Packed bitset 16 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask16 : Nat := sunMask% [
  "g24/7fffffefffff7fffffeg11/77ffffeeg23/effff77g11/7g31/7g10/9ffffd8ffffbdfffffcg10/39f",
  "fffecg10/d9g10/28g11/dffff4g11/b9g12/6g14/5fffffffeg29/eeffffeefffdg16/67ffffe7g28/e7f",
  "fff7ff7g10/9ffffeafff7fdffffbefffffffff7fdfffefaeffffbeffff9g16/69effffffff7g41/9fdfff",
  "ffdbfffbdfff9bg11/bdbg27/bffffbf9fffffffff9dg12/9fffffffffeg23/effbff7g23/effafffffbff",
  "bg11/efffffeg23/bffbg14/7g17/eecfff7g12/7f7ff7fdg15/dfdfffffffff47g10/77dfff7g11/dfdg2",
  "7/9g13/dfff9fdg11/dbffffdg11/dfffffffff9g11/dfdffffdg22/efffff7g17/efbg11/dfffffffff77",
  "dfffcg23/cg11/d6g16/df9g12/7g14/bfbg15/afeeg28/bg15/7ef2ff6ffag15/bg131/7ffff7g11/7fdf",
  "ffffdg15/7g25/9fffffffff3g13/dfff7f9g11/dg18/7g26/cfceg16/9bffeeeeg14/179ffffc92ff53ff",
  "ff2f9g264/7g41/7fffbdg16/dg12/cffffcdffffbg18/dg45/eg13/dfffffffffefbfffffbfffffffffef",
  "8g11/dfffcfdg11/9g72/eg14/bg17/ag32/7g26/bffffffff7g38/bfbg21/bg14/7g16/bffffeg12/eeff",
  "fff7ffffbg28/bfffffff7ffffeg165/dffffffffbffffffffbbffff5ff7ff33fbffdfffffbafafffdg11/",
  "2ffff7ff3fff2g16/9ffbg26/dfdg11/dfffbbffffd5ffffbf9fffffffffaabfffbfbg16/49fffefcffff4",
  "9g10/bg131/7fffffff7g16/cffff7ffffffcg17/cfffffeg23/dfffffcffffddg39/dg31/dfffffcfffff",
  "ffffdg23/dfdg28/7f7g21/dfffff7g58/dbffff97g10/9bfbg34/affff3g17/3ffffffag23/effff6ffff",
  "ffeffffeg12/bg195/9dg10/9bffffbdfbg26/"]

/-- Packed bitset 17 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask17 : Nat := sunMask% [
  "g16/efffffff7fff7fefffff7fffffefffefffffff7fff7feg23/efffff7fff7fffffff7g27/6ffff66fff",
  "ffffff9f73ff9ffbffdff1ffcffdffffffff8ff3fffff0ffffffff9ffbffffffff8ffbff9efaffdffdffff",
  "f0ffffffffdff9fffffffff6efffefefffffff5ffff7ffeg27/7ffef7ffeefffffffdg12/6g23/dffffdff",
  "ffffeffffe7g13/9ffbffafff7fdffdg12/6feffa6ffffaffbfffff9ff9g14/9fffffffff5fdg39/9fdfff",
  "dfdbfbffdfff9g13/dffbg24/df9fffbf9ffbffffff9fdfffffffffdf9ffbffffffeffff6g18/effbfe7ff",
  "ff3g18/effaf2g11/bffffffeffffeg12/ag11/bffbfbg12/7feg15/cf8fff7fffdg11/df3f8f5fffffffb",
  "fffffdfdfdfffffff0g13/dbff1g11/bf9bg26/9fdffbfffffbffdfdb9g22/bffffffbfdff9ffffff9fdff",
  "bffffffffdfffbg28/77g17/cfbffbffffff9fdffffffffd6fdff54ffff7g18/8ffffbg11/9g12/df9ff9f",
  "ffffffff7f7fff66fffffffbfbf77g11/7affeeeffff77g30/2fbfff7ff6fffffafeg28/7g21/eg19/7g76",
  "/7ff7ff7ffffffff7fdfffffdg26/d7ffff5bfbfffff9ffdffffff3fffffbfffffffdfff7ffff7g26/e6g4",
  "7/bfbefeefffffffbffffff1fdffbffd6fffffffb2fdffbg262/76g40/77ffdfd8g16/ddffffffffcfffff",
  "dffffffff8g14/dfffffffffefffeeffffeg23/dfefffee5fffff6fef56g14/bffbffffff6f8ffbfffffaf",
  "fdfff4fdg11/9ff9g41/7ag29/bg16/bg12/affffbg27/7g14/dfdfffffffffbfffffffff7fffdf57dffff",
  "7g18/dfdfffbf9ffbg18/bffffbg14/eg11/9ff3g10/d1ffcfcffffff7ff8ff1g26/dffbfffff3g11/9g15",
  "6/dfffffdfbbfbffffffbfefff5g11/5ffff0bffaff9fbff9ffffffbffffbffbff2ffeff8g12/9fbbg16/e",
  "g14/7g12/bfffffffff7fafaff6ffffffafffffbfbg17/bff6ffeffffffff6ffffffffbg134/6ffe7g13/3",
  "ff8bfeffffffffcffcfffffdg11/2ffeg29/cbffffdffbffffffff9g27/9g29/bffffeffffffbfffffdfdg",
  "15/bfffffffdffdbg50/bg19/7g11/7g36/9ffff7ffffff9ffbfdffffffefff7eg20/effb7ffff3efeffff",
  "fffff6ffff6effffeg18/6feffe3fff7fffefff3ffff2ffffffffbffbg129/eefffffeg23/dg15/effcfff",
  "fffffefff9fffdfffffff9fefffbffffeg24/"]

/-- Packed bitset 18 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask18 : Nat := sunMask% [
  "g15/eeg13/cffeff1fffff8ffeefeffeef0fff7f6ffefffffeffffff7fffffff0fffffbff77ffffeff0g26",
  "/66ffff66g13/df9ff9bf9ff9afdffbffffff0f1ff14ffff0ffffffdf1f7bffffffaf9ffaff9efaff5ffd2",
  "f5ff0ffffffbfdfe8ffffffeff6efffefeg15/eeffffffffdfcefdg12/7ffff7ffeeffdf5ffdg12/4fdfff",
  "fffffd4f4ff7ffffffdfdfedg10/eeffff6g13/cfafff5f9ff9ffefeaffffff6fef7a6ffffaffbfffff9f7",
  "9ffffff5f9ffbcf9fffffffff4fcg47/dbfbdf1bf7ffffff5fff5fdf5ff3g24/5f1fff5f97f3ffffff5f5f",
  "fbffffffdfdfffffffffeffef67ffe6g13/cffbff1ffff1ffffffdfffff9fff55cffaf0afffffdfff5bfff",
  "fff8ffff6g12/8ffff9ffffff9ffbf9g12/7f6f7g13/cf8bff1f3fdg10/edf1f0f5fffffffbfffff9f9fdf",
  "ffffff0f1g11/eeff1f6fffffffffbf9bg37/9ffdfdbbfffdbg17/9ffffffbffffbffffffbfdffbfffffff",
  "fdfffbffff9g23/77g17/cfbff93f3ff79fdffbfffffd4f5ff14ffff7g18/8fdffbg11/9g12/df9ff9ffff",
  "ffeff6f7fff66g21/3bf3affeeafffeeeg30/3f3ff3ffb67ffffefag12/bffffafffffffffe6g19/effeg1",
  "4/6fff6feg29/efefffeg38/7ff7f77g14/efag21/affffe6ffef6afeeffffbffbffffff2ffff2affefaff",
  "7ffb2feff2g26/e6g22/7g15/efeffafffbfbg11/bffffff7f7ffaff7efffffffb6ffffafffffffffbeg24",
  "7/efff77g18/effffeg12/effffeefdfdc7ffff5fffffffff7ddffffffff5fffefdffffffffc6ffffcffff",
  "ffffdffeg10/eeffffeg21/bfff8fdfea4fffffef6f74g24/2f0ff38f9ffaff5fff0f4g11/bff9g15/6g20",
  "/7ffffffffefeeffffeffeffe7g14/7ffffffffefeffeffffffffeffe6ffffeg18/effeg20/cffeg13/bff",
  "fe7fffff57cffef7eg17/8g16/bg12/bffbg13/7ff6g20/eff1fd1ffcfcfffffe6ff0fd0ffffffffafffff",
  "ffd9ffffffff5ff3fffff2g11/3g18/efffe6ffff7g13/efaffa1f1ff58ffffc4fff441f0f506ffff6g18/",
  "0f0g11/4fff5ffffdg42/dfbbf9ffffffbfefff5ffeff1faff05ffff0bffaff9fbff9ffffff1f7ffbff3ef",
  "2ffeff87f6ffcffffff9fbbf8g14/eg21/bfbbffaffffeeffffeaf2ff6effbffaffbffbf3f7g15/3ff7ffe",
  "ffeffeff6ffffffbfbffeffffffeff7f77feg15/efcffc7f7ff7ffcffcfffffc6f6ff4efffffefeg15/efe",
  "fff7ffff6ffcffc6ffff4g23/6ff67g16/8bf8ff7fffffcff8fffff5fffffffffbf2ffbbg16/8g11/4ffff",
  "fcffbffffffff9g39/bfbbffffffffeffefeaffffefffafeafbfff9f9fdg13/8ffefeffdffd9g31/7g17/b",
  "bf99f3bdg12/7bfbffbfffff7g20/3ff3ffffffff7fff9ffff3ffffffdffbf9ffffffefff7fffeg17/efff",
  "3fbfffefefffffffff6fef7feg23/6fefff3fffffff6fff2g13/bg132/eeeffffeg19/9fbbdfdfeffcffff",
  "ffdfeffcffffffffefffbfbfdfffffff9fefff9g29/"]

/-- Packed bitset 19 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask19 : Nat := sunMask% [
  "g36/bg15/efafffffeg23/bg67/9fffff9fffffdg11/bg17/9g11/bfffff9fffffdg17/dfffffffffefffe",
  "fffeg17/eg35/eeffffdffdg12/cg10/dcfcfffffffffdfdfedg10/eeg20/afffff9ff9fffffbffffffefe",
  "ffaefffffffbfffff9ffbffffffdf9ffbg12/dfdg47/dffbdf9bffffffffdg10/bg24/df9fffdf9ffbg18/",
  "dfdfffffffffeffffeg18/dfffff9ffffbg18/effafbafffffdfffdbffffff9g17/dg11/9ffffbg14/eg15",
  "/cf8fff9fbg12/edfbfafffffffffbg17/8g17/dfeg11/dg41/dfdbffffdbg17/bg18/bfdffbffffffffdg",
  "51/cfffffbfffffdg11/efffffeg23/cg29/dg11/eg77/bfbfffffbeg20/bffffeg179/eeffefeafeeffff",
  "bfffffffffaffffeaffeffffffffefeffeg26/eg48/bg29/effffffffeg15/eg276/eg17/efffffefffffd",
  "g10/ddffffffffdfffffdg23/dffeg10/eeg30/dffffbcg10/eg24/affffb8ffffaffffffcg16/9g53/eff",
  "fffeg47/eg59/bg36/9g49/eg23/bfd9ffdfdfffffefffaffag17/9ffffffffdffffffffag30/efffeg19/",
  "efaffa9f9fffdffffdcfffccbffffaeffffeg18/9f9g11/cfffdffffdg60/dffeffbfaffefffffcbffaff9",
  "fbffdffffff9fffffffbffeffeffdfffffcg26/eg21/bfbg15/afaffeffffffafffffbfbg17/bfffffefff",
  "ffeffeffffffffbffeffffffeg23/efcffcffffffffdffdfffffdefeffeffffffefeg15/efeffffffffeff",
  "ffffeffffcg23/effeg17/8ff8ffffffffdff9fffffdfffffffffbfaffbg29/cfffffdg11/9g39/bg16/eb",
  "ffffeffffffbfffffdg17/9g10/ddg52/d9fbbg46/bg15/dg71/efffffeg23/efffffbg11/eg13/bg133/e",
  "g25/9fbbdfdffffdg11/eg12/bfffdfffffff9fffffdg29/"]

/-- Packed bitset 20 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask20 : Nat := sunMask% [
  "g36/bg23/7g23/bg17/7g49/9fffff9fffffdg11/3g17/1g17/dfffff5g17/dg12/7g32/dfdffdg24/df5g",
  "26/ddf5ff7g42/dfbfffff9ff9g17/b7fffffffbfffff9fffffffff5f9ffbg12/5fdg47/dffbdf1bffffff",
  "ff5fffdfff5ffbg24/5f9fffffdff7g18/dfdg14/7g18/dfffff9ffffdg17/dfffff7bfffffdfffdffffff",
  "f9ffff7g12/dffffdffffff9ffffdg30/df9fff1g19/5fffffffffbg17/9fdg15/5f7fffffffffbf9bg40/",
  "dfdbffffdbg17/9g18/bfdffbffffffffdg51/dfffff3ffff7dffffbg11/b7ffff7g18/dffffbg11/bg12/",
  "dffffbfffffffff7f7g29/7g42/3ffff3g24/bffffbg129/7g22/bg32/7bfffffffbfffffffff3ffff3fff",
  "fffff7fff7ffff7g75/bfbg18/7ffffbff7ffffffffb7g313/dfff7ffff7fffffffff7dg15/dfffffffff7",
  "g13/dg41/bfffdfdffb5fffffff7ffdg24/3f9ffbffffffff5fff5g13/bff9g36/7g23/7g14/7g26/7g47/",
  "dg16/bg17/7g18/dg73/3ff9ffffdfffffffff1ff9ffffffffbfffffffdfffffffffdg44/7g20/bffb9f9f",
  "fddffffd5fffd5ff9ff9g24/9f9g11/5fff5ffffdg68/bfff7ffff5bffbff9fbfffffffff1fffffff7ff7f",
  "ffffd7f7ffdg11/dg36/bfbg17/3g15/bf7g17/7ff7g11/7ffffffffbg35/dffd7f7ff7ffdffdfffffdg44",
  "/dffd7ffff5g23/7g20/9ff9ffffffffdff9fffff5fffffffffbf3ffbbg16/9g11/5fffffdg11/9g39/bff",
  "bg23/bffffffffbfffdg199/7g61/7fff7g13/bg159/9fbbdfdffffdg28/dfffffff9g35/"]

/-- Packed bitset 21 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask21 : Nat := sunMask% [
  "g30/efffff3fffffaffeefffffff2fffff6ffeg20/ag14/eff3g27/efffffeg15/9ff9ff9ff9efdffbffff",
  "ff6f1ff96ffff9ffffffff1ffbffffffef9ffbff9ffbff5ffd6ffff9ffffffffdff9fffffffff6efffefeg",
  "15/efffffffffdfcefdg20/eeffff5ffdg14/dffffffffd4f4ff7g23/eg20/afff5f9ffdg12/6feffa6fff",
  "faffbfffff9ff9g14/9fffffffff5fdg47/dbfbff9g17/dffbg24/df9fffff9ffbffffffdfdfffffffffdf",
  "dfffffffffeffff6g18/cffbff1ffff1ffffffdg11/cffaf0ffffffdfffdbffffff8ffff6g12/8ffff9fff",
  "fff9ffbf9g12/7f6g15/cf8fff1g15/df3f0fdfffffffbfffff9f9fdfffffff0g17/1f6fffffffffbf9bg3",
  "7/9ffdfdbbfffdbg17/bffffffbffffbffffffbfdffbffffffffdfffbffff9g23/77g17/efbff93f3ff7bf",
  "dffbfffffd6f7ffd6ffff7g18/affffbg11/9g14/9ff9fffffffff7f7fff7eg21/7ff7afffeeg36/3f3ff7",
  "ffbffffffffeg17/eg30/eg23/eg29/efeg42/7ff7f77g16/eg26/e7ffef6afefffffbffbffffff2ffff2f",
  "ffefaff7ffb6feff2g26/eeg47/bfbg11/bffffff7f7ffbff7ffffffffb6ffffafffffffffbeg252/7g44/",
  "dfdeg15/7dfffffffff5fffffdffffffffeg14/dg13/eeffffeg21/bfffcfffea5fffffef6ffeg24/6f4ff",
  "7fffffaff5fff4f4g11/bff9g15/7g20/7g23/7g41/eg47/dg16/bg10/dfdg23/9g29/bffbg13/7ff6g20/",
  "eff3fd1ffcfcffffff7ff0ff8ffffffffaffffffff9ffffffff5ff3fffff2g11/bg18/efffe7g18/efaffa",
  "3f3ff7afffff7ffff7bffffa6ffff6g18/2f2g11/6fff7g47/dfbbf9ffffffbfefff5fffff7ffff85ffff0",
  "bffaff9fbff9ffffffbf7ffbff3ff2ffeff8g12/9fbbf8g14/eg21/bfbfffbg11/af2ffeffffffafffffbf",
  "3g17/3ff7ffeffeffeff6ffffffffbffeg12/7g17/efcffc7f7ff7ffcffcfffffd6f6ffcffffffefeg15/e",
  "feffffffff6ffffff6ffff4g23/6ffe7g16/8bfcff7fffffcff8fffff5fffffffffbf2ffbg17/9g11/4fff",
  "ffcffbffffffff9g39/bfbg15/bffffefffafeffbfffdf9g18/efeffdffd9g31/7g18/bfdbf3g14/7g11/7",
  "g20/3g15/9ffff7ffffffdffbfdg14/eg17/efff7fffffefefffffffff6fefffeg23/6feg11/6fff7g13/b",
  "g133/eeg24/9fbfdg15/eg11/efffbfbfdfffffff9feg33/"]

/-- Packed bitset 22 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask22 : Nat := sunMask% [
  "g30/cfffff9g17/cfffff6g23/0g17/0g47/df9fffbf9g15/6f1fff4g11/df1fffffffffef9fffff9fffff",
  "5fff7f5fffffffffbfdfffffffffeff7efffeg17/eg35/efffdf5ffdg14/dffffffffdcfcg26/eg18/cfef",
  "ffff9ff9g12/6feffa6fffffffbfffff9ffbg14/9fffffffff4fdg47/dffbff1ff7ffffff5fffffdf5ffbg",
  "24/5f1fffffbff3ffffff5f5ffbffffffdfdfffffffffeffff67g17/dfffff1ffff1ffffffdfffffdffffd",
  "cffbf2afffffdfffdbffffff8ffff6g12/9ffff9ffffff9ffbf9g12/7f6g15/cf8fff9g17/5f4fffffffff",
  "bfffff9f9fdfffffff9fdg11/efff1f6fffffffffbf9bg37/9ffdfdbg23/bg18/bfdffbffffffffdfffbff",
  "ff9g23/7g18/efbff93f3ff7g11/d6f7ff96ffff7g18/affffbg11/9g17/9fffffffff7f7fff7g25/7g42/",
  "3ffff3ffbffffffffbg12/bffffag10/eg19/eg23/eg29/eg44/7ffff77g16/ag26/efffff6afefffffbff",
  "bffffff2ffff2fffffaff7fff2feff2g26/eg23/7g15/efeffafffbfbg11/bffffff7ffffaff7ffffffffb",
  "6ffffafffffffffbeg271/effffeg20/dffe7ffff7fffffffff7dfffffffff7fffffdffffffffeeffffeff",
  "ffffffdg13/eeg36/5fffffef6ffeg24/6f4ff7fffffeff5fff4f4g14/dg15/7g20/7g23/7g23/eg17/6g4",
  "7/dg29/dg23/dg16/bg29/7ff6g20/eff1ff1g10/e7ff0ff8ffffffffaffffffff9ffffffffdff3fffff2g",
  "11/3g18/effff7g18/efaffa3f3ff7ffffff7fffe77ffffag24/2f2g11/6fff7g71/7ffffc5ffff0bffbff",
  "9fbff9ffffffbf7ffbff3ff2ffeff8g12/dffffcg14/eg21/bfbg15/ef2ffeg12/bf3g17/3ff7ffeffeffe",
  "ff6ffffffbfbffeg12/7feg15/efcffc7f7ff7g11/dffffffefffffefeg15/eg10/6ffffff6ffff4g23/6f",
  "feg17/8ff8ff7g14/5fffffffffbf2ffbbg16/cg11/4fffffcffbffffffff9g39/bg26/bg10/dfdg25/bg5",
  "2/9bf3fdg24/7g20/3g15/9ffff3g262/eg25/9fbfdg15/eg11/efffffbfdfffffff9feg33/"]

/-- Packed bitset 23 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask23 : Nat := sunMask% [
  "4ffc391ffd70fffcf04ffc70fffcb24ffc302ffc389fffb10ffc311ffd388ffcb26ffe39cffeb00ffc300f",
  "fe331ffd320ffc3f1fff300ffc3b9ffdf04ff61c2fff700ff6f8cffc900fff1a4ff4302ff6123ffe390ff4",
  "151ff51a8ffc9f6fff78cffc900ff41c0ffff60ff41ffffff02ff6100ff4f99ffd9g12/45ff4f4fffc545f",
  "f4565ff4767ff6f4dffe555ff4577ff77cdffcd67fff7fdffcfc5ff5545ff67f5ff4565ff4545ff6545ff4",
  "5ddffddc4ff47ffffff04ff4f04ffc5ccffcd35ff5757ff5505ffe594ff4515ff77aeffef2fff678cffcd0",
  "4ff4f0cff6524ff45ffffff04ffff1fff5d9dffdd8cffc9ffffff88ffefffffff8fffc9bcffcbceffcd89f",
  "ff99fffc999ffd9acffc9aefffbffffffa8ffc9a8ffe9aaffc988ffcf89ffeb8affcd99fff904ff4f85ff5",
  "700ff4fffffff00ff4125ff4302ffc145ffed10ff41f9ffd9afffeb26ff678effc932ff670fff61e8ffc9f",
  "2ff6311fff111ff519fffd9ffffffefff775fff4fcfffed4fff456fff474fff455fffe57fff45dffffdcff",
  "ffd6fff67cfffcf6fff454fff6dffffff4fffff6fff674fff45dfffddf5ff4180ff5700ff4f44ffc100ff4",
  "924ff4302ff4189ffe91fff4911ff59aaffebaeffeffcffc900ff4f00g10/0ffff1f0ff6108ff41f9ffd9f",
  "fff41f6ff57fcfffff4ffc1f4ff45ffff63fffffffdffe1f4ff41f5ff51fcffcbfffff3fcffc9f4ff41fcf",
  "feff4ff41f5ff51f4ff6bf5ff71fdfff92fff69e0ff7f20ff6ffffff9efff6935ff7b26ff6929ffe930ff6",
  "931ff79ffffff26ffebacffe9a8ffe9ffffff20ff692cff6f20ff6960ff69b9fff96fff6fdfffdf6fff4f6",
  "fffe74fff477ffff74fff47ffffff5fff57g10/cf6fff67cfffcf5fff574fff67efffcfffffff4fffe74ff",
  "f47ffffff04ff5180ff5700ff4f44ffc140fff124fff302ff41ffffff18ff6133ff738fffc966ff67fcffc",
  "98cffcf80fff9ffffff04ff550fff6122ff63dfffddffff6ff5ff77f1ff6fffffe1fffffff5ff73f3ff63f",
  "1ffe1f1ff61f1ff71f9fff9f7ff67fdffe9f5ff65f1ff61f9ffe9f1ffe1ffff61f1fff1f9fffbf5ff51f0f",
  "f57f8fffff5ffd1f0ff41f4ff43f3ff51f9ffe9f0ff41f1ff51faffe9ffffebfcffcdf8ff41f0ff61f4ff6",
  "5fffffff4ff69f0fff1f9ffd9g120/65ff4180ff5700ff4f04ffc120ff41f4ff4g13/10ff6319ff51fffff",
  "fa6fff3eeffefffffff00ff61a8ffcf00ff418affe902ff41ddffddfdffff88ffff88ffff8cfff988fff9f",
  "fffff9afff98dfff9bafffb99g10/aefffb9cfffd88fff9cffff9a9fff988fff988fff988fff999fff9c4f",
  "f4588fff782ff4fc4ffcff0ff41a4ff4382fff1a3ffe390ff4193ff5188ffc9b6ff638cffc980ff4180ff6",
  "1a0fff580ff4188ffe9c4ff459fffd927fff3a2fff722ffff26fff322ffff26fff37efff7fbfff73ffff33",
  "3fff3aafffb2efff3aeffff2afff362fff3aafffb22fff3ffffff2afff3ffffffbeffe3aafff72affef2ef",
  "fe32affe32effe7bbfff37bfff33affe3fbfff3aaffeb6effefffffff2affe32afff32affe32afff32affe",
  "f2affe3bffffb57ff5584ff5f21ff4f15ffd100ff41ffffff06ff41a1fff110ff4111ff55aaffeb2efff3f",
  "fffffa2ff73ffffffaaffeb00ff4146ffe501ff4199ffd924ff45b6ff7704ffff15ffd515ff55acffcf26f",
  "ff725ffe554ff4515ffd58fffcdaeffef8cffed0cff55ffffff64ff4504ffc504ff6504ff4f9dffddfffff",
  "f8fff5788ffcf04ffcf44ff45ffffff1bff4139ffe111ff5111ff57c8ffcb2fff639fffc9f8fff950ff6ff",
  "0ffc102ffc1ffffff8cffc999ffd9g121/4ff65f0ff77fcffeff4fff1f0ff61fcffebf2ff6ff1fff5fffff",
  "ff1ff71f8fff9f6ff67fffffff0ff61ffff61f0ff61f0ff61f8ffe9f4ff61fdfff91cff41b4ff5710ff4ff",
  "dffc110ff41ffffff56ff4511ffe111ff45ffffff98ffcd3fff639cffcb11ff51f0ff6f30ffc110ff4135f",
  "f7398ffd9bbfffb9cffc988ffdfafffef8cffcf88ffc9adffcbg12/9cffc99bfff9aaffefeeffeb8cffc98",
  "affc9cfffedafffcbf8ffff88ffe988ffc999ffdbf4ff5fffff77fffffff4fff3fffffff5ff43f2ff43f5f",
  "fe3f2ff63f1ff53f8ffcbf6ff63fcfffbf4ffc7f0ff63f0ff43f0ff43f0ff63f0ff43fbfffb84ff5195ff5",
  "f04ffcf9fffd9ffffffacffcb06fff5f5ffe137ff731dff518cffc926ff6b8fffc915ff5144ff652ffff10",
  "4ffcf26ff6304ff419dffd98cffc9ccffdf88ffcffcffcf88ffc9fffffffaffc9ffffff98ffc999ffd9fff",
  "fffeeffef8dffc98affd98cfff9ffffff8cffc988ffedaaffff99ffd9"]

/-- Packed bitset 24 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask24 : Nat := sunMask% [
  "4ffc391ffd70fffcf04ffc30fffc324ffc302ffc389fffb10ffc311ffd388ffcb26ffe39cffcb00ffc300f",
  "fe331ffd300ffc3f1fff300ffc399ffdf04ff4180ff5700ff4f8cffc900fff124ff4302ff4123ffe310ff4",
  "111ff5188ffc9f6fff78cffc900ff4100ffff20ff41ffffff00ff6100ff4f99ffd9g12/45ff4f4fffc545f",
  "f4565ff4767ff6f45ffe555ff4577ff77cdffcd67fff7fdffcd45ff5545ff65f5ff4545ff4545ff6545ff4",
  "5ddffdd04ff45ffffff04ff4f04ffc58cffcd35ff5757ff5505ffe514ff4515ff55aeffef2fff678cffcd0",
  "4ff4f04ff6524ff45ffffff04ff7f1fff559dffdd8cffc9ffffff88ffcfffffff8fffc9bcffcbceffcd89f",
  "ff99fffc999ffd988ffc9aefffbffffff88ffc988ffe9a8ffc988ffcf89ffeb88ffc999ffd904ff4f81ff5",
  "700ff4fffffff00ff4125ff4302ff4145ffe510ff41f9ffd9afffeb26ff638cffc932ff630fff61a8ffc9f",
  "2ff6311fff111ff519fffd9ffffffefff775fff4f4fffc54fff456fff474fff455fffe55fff45dffffdcff",
  "ffd6fff67cfffcd4fff454fff65ffffff4fffff6fff674fff45dfffddf5ff4180ff5700ff4f04ffc100ff4",
  "124ff4302ff4189ffe91fff4111ff51aaffebaeffeffcffc900ff4f00g10/0ffff1f0ff6100ff41f9ffd9f",
  "fff41f4ff57fcfffff4ffc1f4ff41ffff63fffffff5ffe1f4ff41f5ff51fcffc9fffff3fcffc9f4ff41fcf",
  "feff4ff41f5ff51f4ff63f5ff51fdfff92fff69a0ff7f20ff6ffffff92fff6935ff7b22ff6921ffe930ff6",
  "931ff79ffffff26ff6bacffe9a8ffe9ffffff20ff6920ff6f20ff6920ff69b9fff96fff67dfffdf4fff4f6",
  "fffe74fff477fff574fff47ffffff5fff57g10/cf6fff67cfffcf5fff574fff67efffcfffffff4fff674ff",
  "f47ffffff04ff5180ff5700ff4f04ffc100fff124fff302ff41ffffff10ff4133ff738fffc966ff67fcffc",
  "988ffcf00fff1ffffff00ff510fff6122ff63dfffddffff6ff5ff77f1ff6fffffe1fffffff5ff73f3ff63f",
  "1ffe1f1ff61f1ff71f9fff9f7ff67fdffe9f5ff65f1ff61f9ffe9f1ff61ffff61f1fff1f9fffbf5ff51f0f",
  "f57f8fffff5ffd1f0ff41f4ff43f3ff51f9ffe9f0ff41f1ff51f8ffc9ffffebfcffcdf0ff41f0ff61f4ff4",
  "5fffffff0ff61f0fff1f9ffd9g120/05ff4180ff5700ff4f04ffc100ff41f4ff4g13/10ff4111ff51fffff",
  "f26fff3eeffefffffff00ff61a8ffcf00ff4188ffe900ff41ddffddfdffff88ffff88ffff8cfff988fff9f",
  "fffff9afff989fff9bafffb99g10/aefffb9cfff988fff98ffff9a9fff988fff988fff988fff999fff9c4f",
  "f4580fff780ff4fc4ffcff0ff41a4ff4382fff1a3ffe390ff4191ff5188ffc9b6ff638cffc980ff4180ff6",
  "1a0fff180ff4188ffe9c4ff459fffd927fff3a2fff722ffff26fff322ffff26fff376fff7f3fff33ffff33",
  "3fff3aafffb26fff3aefffb22fff322fff3aafffb22fff3ffffff22fff3ffffff3effe3aafff72affef2ef",
  "fe32affe32effe33bfff33bfff33affe3fbfff3aaffeb6effe7ffffff2affe32afff32affe32afff32affe",
  "f2affe3bffffb55ff5580ff5f01ff4f15ffd100ff41ffffff02ff4101fff110ff4111ff51aaffeb26fff3f",
  "fffff22ff73ffffffaaffeb00ff4144ff6501ff4199ffd904ff45b6ff7704ffff15ffd515ff55acffcf26f",
  "ff705ffe514ff4515ff558fffcdaeffef8cffcd04ff55ffffff24ff4504ff4504ff6504ff4f9dffddfffff",
  "f8fff5788ffcf04ffcf44ff45ffffff13ff4111ffe111ff5111ff5188ffc92fff639fffc9f0fff110ff6ff",
  "0ff4100ff41ffffff88ffc999ffd9g121/4ff65f0ff77fcffeff4fff1f0ff61fcffebf2ff6ff1fff1fffff",
  "ff1ff71f8fff9f6ff67fffffff0ff61ffff61f0ff61f0ff61f8ffe9f0ff61f9fff914ff4190ff5710ff4ff",
  "5ffc110ff41ffffff56ff4511ffe111ff41ffffff98ffc93fff639cffc911ff51f0ff6f30ff4110ff4111f",
  "f7398ffd9bbfffb9cffc988ffdfafffef8cffcf88ffc9adffcbg12/98ffc999fff9aaffefaeffeb8cffc98",
  "8ffc9cfffedafffcbf8ffff88ffe988ffc999ffdbf4ff5fffff77fffffff4fff3fffffff5ff43f2ff43f1f",
  "fe3f0ff43f1ff53f8ffcbf6ff63fcfffbf4ff47f0ff63f0ff43f0ff43f0ff63f0ff43fbfffb04ff5195ff5",
  "704ff4f9fffd9ffffffacffcb06fff1f5ffe137ff7315ff518cffc926ff638fffc915ff5144ff652ffff10",
  "4ff4f26ff6304ff419dffd98cffc9ccffdf88ffcffcffcf88ffc9fffffffaffc9ffffff98ffc999ffd9fff",
  "fffeeffef8dffc988ffd988fff9ffffff88ffc988ffe9aaffff99ffd9"]

/-- Packed bitset 25 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask25 : Nat := sunMask% [
  "f6fff7g13/effff7ffffbecffff73fff3eg12/3fff3fefffbg11/bf1fff7f1fffbfffff7fffff7f1fff7fc",
  "g23/9g15/dfdffdbfbfff9g11/dfffffffdffdg12/bfdffd9fdg17/bfffdfbffdffdfffdg28/c5g13/dffe",
  "f77ffc7fffffffdffddg10/eff7ff7777ff77ffff67fdff47fffffffdffcffdffddf6ff6ffffffff7ff7ff",
  "fffefffffeg11/77f7g35/effeffffff7feffe7fffffff6g16/eeffcffffffff9g17/cffdfffffddedffff",
  "ffffddffffddfcfff9g13/8ffc9fbfffbg12/e9ffeffaffdff9fff96fff6fefffffffff7g13/effffb7fff",
  "f36fffefffffeg11/ebffffffefffffffff677fff77ffffeg43/efffff6fffffefffff7fff757fffff7fff",
  "f5g18/efffffffff75g18/eg16/dfffffff9fffff3fffffffffb7fffddfffffb73ff51g10/ddf3ff59ffff",
  "fbfffffffdffdbf5ff5g20/1ff7g17/45feg11/effefffffcdg22/cdf7ffddfdffcffffffffdffcdfcffcd",
  "fdg11/dff5ffffffff5fffffdfffdg29/bg12/7fffff7efffffbfffbg17/bfag11/efffbfffffffefffffe",
  "g26/7fffffef7ffff7g23/7g30/7ffff7g12/7fffe7g13/7ff7feag16/eaffffeeg17/effeg23/effeffeg",
  "17/7feffffff2ffeg11/7ffffffff3g63/9f7ff77f7ff75fffffbg10/75f3g383/9fffffefffbeafff9g11",
  "/9edfffffeg29/8fffffffff9g25/9fff9f7ff67ebfffffbg15/7fffffffbfffbefffeff7fff7g11/bffff",
  "ffefffebf7ff63fbff73g12/efffeg12/bf7fff7eefffff3g10/6fffffeefffffffff7ffffff7ffff7ffff",
  "f7feg21/773g23/ag11/efffffbfffffbfffffefffbfbg15/7g11/7fffff7fffffbg13/efff7fffff3g11/",
  "7fffffffag15/dfdfffffbg15/9g11/dfdfffffffffdfbfffdfffffbg13/bfffbg11/bg11/dfbfffff9fff",
  "9fefffdfffffffdg14/ddffffcffffffffdffeffeffcdffffddffffcdfffffffdffefffffddfffffffefff",
  "ffdffdffffffffdffffffffddffffffeg11/eeg16/7fff5ffdffeff7ffd5ffffd7feffebg10/c9f8fff9ff",
  "fffffeffebffffcg11/cff9ffd9g121/7ff67fdfffffdg20/efffff7g38/5ff6ffffff7ffff67fdfff7fff",
  "ffff5ffeffffffffeff75fcfffff3ff7fffffebffffe5ffffff77ff7575ffeg32/1ff73f1ff7ffeffeffff",
  "f6775ff77g16/ddf9g20/ddfdg20/ddg35/dfffffbfffffffbfffdfdg14/5g29/ebfffffff7fffffeffeff",
  "ffffffeffebg13/effcff7ff7ffeff6fffff47f6ff67feffcfffffffe6fff5g10/dffffffbg12/77fff5g1",
  "9/eg10/efffeff7ffd177fff7fffff3ffffffe6ffe7f7ffffffffd9eeffedfffffff9g35/effedfbfffbg1",
  "2/efffeffafff9fdfff9fffffffdffefeeffeg13/"]

/-- Packed bitset 26 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask26 : Nat := sunMask% [
  "f7g17/effff7fffffecfffffbffffeg12/7fffffeg23/1g17/9g29/dg17/dfffffbg47/dg17/bg77/dg22/",
  "77g35/7g11/7g89/eg29/9g17/cg10/eg18/cg23/bg34/7g41/7g41/7g179/7g102/eg11/eg35/7g119/bg",
  "47/eg40/7g59/7g36/7fffffbg17/bg587/9fffffefffffbg17/dg118/eg59/eg24/efffff3g10/efffffe",
  "eg101/bfffffeg581/7fffffdfffffdg113/cfffff3g28/7g60/dg23/9g23/dg149/eg23/7g17/eg101/7g",
  "47/9g88/eg17/"]

/-- Packed bitset 27 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask27 : Nat := sunMask% [
  "f6g17/effff7fffffecffff73ffffeg12/7fffffeg17/3fffff9g17/1fffffcg23/dg17/dfffffbg41/dff",
  "fffdg17/bfffffbg71/dg17/7ffff77g23/dg11/6g11/7g65/eg23/7g16/eg12/9g17/cg10/edg17/cg17/",
  "bfffffbg23/afffffbffff7fffffeg23/efffff7fffffeg29/eg11/7g59/7g11/7g90/9g16/7g12/3g35/d",
  "fffff5g23/5g35/eg35/7g53/7g65/bg47/eg40/7g59/7g17/7g18/7fffffbg17/bg83/7g503/9fffffeff",
  "fffbg17/dg35/cg35/bg10/eg35/eg29/eg29/eg23/eefffff3g10/efffffeeg53/bg23/bg11/efffffbff",
  "fffbfffffeg59/eg29/bg131/eg71/dg35/dg89/bg35/bg125/7fffffdfffffdg65/dg29/5g11/efffffcg",
  "71/dfffffdg17/dg23/9g23/dg71/bfffffdg95/7g17/6fffffeg11/6g59/eg17/7fffff7g17/6fffff7g2",
  "3/bg65/bfffffdg34/"]

/-- Packed bitset 28 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask28 : Nat := sunMask% [
  "6efff7ffffffefffffefffff7fffffeefffb73fff3effffbffffff73fff3eefffbg12/62fff3fafffbf7ff",
  "f362fff3f3fff36afff3g13/bfffff9ffeg12/1fdffcbf3fff1ffffebfffffff3ffd3fcffe9fefffffdffd",
  "9fcfffdf0ffffffffdbfffffff2ffe1f2fffff9fff9g22/efcfff65g12/cfffed55ff57ffffffcdffcdeff",
  "ffffdffcfe5fff7c5fffff7ff4767ff4f45ff654dfff7fdfffdg12/2eff7fbfffffceffedbfffff5fff758",
  "fffefd7fff53fff77aeffffafffef8fffedaeg10/26ffe7ffffff17ffff5ffffd9fffffceffdfffffff98f",
  "fefffffff9ffffbbcffcfdfffdf8ffffbffffffbbfffbacffcbg12/aaffffa8fffbaeffdbffffff89ffefc",
  "affff99fffb66ff7fafffff6eff6fffffff2aff6faffffb73fff3efffeg13/afffebfeffefafffeb33fff7",
  "2ffffbeeffebf7ff733bffff73fff3bffffbffffffefffff7fffffefffff4fff75efffff5fff75ffffff7f",
  "fff5g18/cfffff6ffffdg12/7fffff7fff77cfffffdffffdffffff99ffdg12/b1bff7fbffffb1bff519fff",
  "f9ffffddffff59bffffbbffffffdfff935ffff11g10/1ffff1f1ff7f5dfffdg10/cdffffdffcg11/eff75f",
  "fffebg11/9ffff5df7ff55ffffcbfffffffdffc9fffff9fcg11/7ff59f5ff7bf5fff9fdfff9efffeffbfff",
  "ffaff6fffffffefff6g11/7fbfffef7fff7fbbff7fffffffbg11/aag10/6effff3eff6fffffef6afffffbg",
  "10/dfffff7fff4fffffef5fff6fffffff5g15/57g10/dg19/7fffffffffcfffffffdfffff7ffff7ffffff4",
  "6ff5f8dffdf99ff5fffffff4afffffcfffbg12/5dff75ffffffeffffbeeffeffdffc9ffffff8ffffbfffff",
  "f9fff5f4fff6166fff7dffffdg13/9ffffffffebfffffffdfffbg10/edg13/dfff9ffffeffdffe9f7fff7f",
  "1fff9fdffebf3ffe1ffffe1fffffffbg29/bfff3fffffbf7fff7g13/7fff3fffffbg17/bf3fffbf7fff7ff",
  "fffff7fffbf7fff7fbfffbg120/67ff45fdffdg13/2eff63g18/7fff77ffffd9fffffffeffffeg11/44fff",
  "9acffcf07ff41aeffe966fff3ddfffdffffffcdffffeeffffeefffbdg16/beffff9g18/eeg10/ecffffeff",
  "ff9fdfffbcefffbcffffbffffffddfff9efff6fefffffefffeg12/7g11/7efffefffff7g17/efefffefeff",
  "ff7g12/efffe7efffeg14/7fff7ffffffbbffffbffffbbg28/7bffff3bffffbg12/bbfff3f3fffbbffffbf",
  "3fff3fffffffbfff3fffffffefffffbfffffafffffefffbfafff3fefffffffff3g11/7fffff3fffffffeg1",
  "1/efff7fafffbfffffbfffff3fefffffbfffbg126/66fff5bfffff0cffffbfffff9ffff5ag11/afffff55f",
  "ff537fff58ffffdaefffffdffff3ffff5ffffff74fff726fff5ffffffc4ffff9ffffdffffff8fffdfcdfff",
  "fefffff4fff65ffffff1fff51bfffe9d5ff5f33fff7cdfffbafffef9fffc9f9fff9fffffff5ffc723ffc5f",
  "fffffcffff99bfff9g121/7ff65fdfffffdffeg11/65fffffff7ff7ffffffdg17/dffffeffffffffdfff5f",
  "ffffdfffff7fffff5fdffedf5fff5ffffffdefffdfdfffffafffffffffbdfffedg12/dfffedddfffdfffff",
  "fdfffefffffefddffeff9fffff8fffffcffefdfffe9fdfffbdffffdg10/dd99ffdfbfffffbfffff9bfffff",
  "dffdg25/bg29/bfffdffbffff99fffdddfffdd9ffffffffdg14/eg11/dfffbf3ff53fffffbf7ff77f3ff5b",
  "fdffdbfffffffdg11/0fffff4ff5fffff53f0ff73fafffffffffbc6ff55dfffdfdfffcg13/ecffcfdffff5",
  "g16/55fcffcfeeffefcfffcdf5fff5c5fffffffff7d6ffffe6ff67c4fffdfdfffdcfffedcfffff8affeffe",
  "ffeg14/bfffbfffffffdfffdbg11/eeffef9dfff9aafff98cfff9g10/eff8ffefeeg10/"]

/-- Packed bitset 29 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask29 : Nat := sunMask% [
  "66fff7ffffffefffffefffff7fffffeefffb73fff3effffbffffff73fff3eefffbg12/62fff3fafffb77ff",
  "f362fff3f3fff36afff3g13/bfffff9ffeg12/1fdffcbf3fff1ffffebfffffff3ffd3fcffe9fefffffdffd",
  "9fcfffdf0ffffffffdbfffffff2ffe1f2fffff9fff9g22/ef4fff65g12/cfffed55ff57ffffffcdffcdeff",
  "ffffdffcfe5fff745fffff7ff4767ff4f45ff654dfff7fdfffdg12/2eff7fbfffffceffedbfffff5fff758",
  "fffefd7fff53fff77aeffffafffef8fffedaeg10/26ffe7ffffff17ffff5ffffd9fffffceffdfffffff98f",
  "fefffffff9ffffbbcffcfdfffdf8ffffbffffffbbfffbacffcbg12/aaffffa8fffbaeffdbffffff89ffefc",
  "affff99fffb66ff7fafffff6eff6fffffff2aff6faffffb73fff3efffeg13/afffebfeffefafffeb33fff7",
  "2ffffbeeffebf7ff733bffff73fff3bffffbffffffefffff7fffffefffff4fff75efffff5fff75ffffff7f",
  "fff5g18/cfffff6ffffdg12/7fffff7fff77cfffffdffffdffffff99ffdg12/b1bff7fbffffb13ff519fff",
  "f9ffffddffff59bffffbbffffffdfff935ffff11g10/1ffff1f1ff7f5dfffdg10/cdffffdffcg11/eff75f",
  "fffebg11/9ffff5df7ff55ffffcbfffffffdffc9fffff9fcg11/7ff59f5ff7bf5fff9fdfff9efffeffbfff",
  "ffaff6fffffffefff6g11/7fbfffef7fff7f3bff7fffffffbg11/aag10/6effff3eff6fffffef6afffffbg",
  "10/dfffff7fff4fffffef5fff6fffffff5g15/57g10/dg19/7fffffffffcfffffffdfffff7ffff7ffffff4",
  "6ff5f8dffdf19ff5fffffff4afffffcfffbg12/5dff75ffffffeffffbeeffeffdffc9ffffff8ffffbfffff",
  "f1fff5f4fff6166fff7dffffdg13/9ffffffffebfffffffdfffbg10/edg13/dfff9ffffeffdffe9f7fff7f",
  "1fff9fdffebf3ffe1ffffe1fffffffbg29/bfff3fffffbf7fff7g13/7fff3fffffbg17/bf3fffbf7fff7ff",
  "fffff7fffbf7fff7fbfffbg120/67ff45fdffdg13/2eff63g18/7fff77ffffd9fffffffeffffeg11/44fff",
  "9acffcf07ff41aeffe966fff3ddfffdffffffcdffffeeffffeefffbdg16/beffff9g18/eeg10/ecffffeff",
  "ff9fdfffbcefffbcffffbffffffddfff9efff6fefffffefffeg12/7g11/7efffefffff7g17/efefffefeff",
  "ff7g12/efffe7efffeg14/7fff7ffffffbbffffbffffbbg28/7bffff3bffffbg12/bbfff3f3fffbbffffbf",
  "3fff3fffffffbfff3fffffffefffffbfffffafffffefffbfafff3fefffffffff3g11/7fffff3fffffffeg1",
  "1/efff7fafffbfffffbfffff3fefffffbfffbg126/66fff5bfffff0cffffbfffff1ffff5ag11/afffff55f",
  "ff537fff58ffffdaefffffdffff3ffff5ffffff74fff726fff5ffffff44ffff9ffffdffffff8fffdfcdfff",
  "fefffff4fff65ffffff1fff51bfffe955ff5f33fff7cdfffbafffef9fffc9f9fff9fffffff5ffc723ffc5f",
  "fffffcffff99bfff9g121/7ff65fdfffffdffeg11/65fffffff7ff7ffffffdg17/dffffeffffffffdfff5f",
  "ffffdfffff7fffff5fdffedf5fff5ffffffdefffdfdfffffafffffffffbdfffedg12/dfffedddfffdfffff",
  "fdfffefffffefddffeff9fffff8fffffcffefdfffe9fdfffbdffffdg10/dd99ffdfbfffffbfffff9bfffff",
  "dffdg25/bg29/bfffdffbffff99fffdddfffdd9ffffffffdg14/eg11/dfffbf3ff53fffffbf7ff77f3ff5b",
  "fdffdbfffffffdg11/0fffff4ff5fffff53f0ff73fafffffffffbc6ff55dfffdfdfffcg13/ecffcfdffff5",
  "g16/55fcffcfeeffefcfffcdf5fff5c5fffffffff7d6ffffe6ff67c4fffdfdfffdcfffedcfffff8affeffe",
  "ffeg14/bfffbfffffffdfffdbg11/eeffef9dfff9aafff98cfff9g10/eff8ffefeeg10/"]

/-- Packed bitset 30 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask30 : Nat := sunMask% [
  "feg22/7fffffeeffff73ffffeg12/7fffffeg17/3fffffag10/eefffff3fffffeg23/dg17/dfffffbg17/b",
  "fffffdg17/dfffffdg17/bfffffbfffffdg52/77g11/dg11/dfffff7g16/77g11/dfffffdg65/eg17/eg11",
  "/eg11/7g16/eeg11/9g17/cg10/eg36/bffffeag16/e9fffffafffff9ffff7g11/7g23/7g47/7g47/7ffff",
  "fefffff7fffffefffff7g35/eg23/7fffff7g24/dg17/bg11/bg35/dfffffdfffff9g17/9g71/7g29/eg11",
  "/7g11/7g65/bg23/ag11/efffffeg11/efffffbg16/7g11/7g59/7g36/7g11/bg11/bg83/7g23/bg65/7ff",
  "fff7g11/7g262/7ffffffdg16/7g23/7g35/7ffffffeffff7ffffffefffffefffffdg11/dg11/eg59/cg35",
  "/dg10/eg35/eg90/bg71/bg23/bg11/eg11/bfffffefffffbfffffeg47/eg29/bg130/eeg28/eg11/eg30/",
  "dg17/eg17/dg16/eg17/7g11/7g12/7g29/bg16/e7g17/bg125/7fffffdfffffdg23/7g41/dg29/5g11/ef",
  "ffffdg71/dfffffdfffffeg11/dg23/dg23/dg71/bfffffdg29/eg29/7fffff7g29/6fffffeg11/6fffffe",
  "g11/6g59/eg17/7fffff7g11/6fffff6fffff7g23/bg65/bfffffdg34/"]

/-- Packed bitset 31 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask31 : Nat := sunMask% [
  "7g17/efffff7fffffeeffff7fffffeg12/7fffffeg16/77fffffeg10/eefffff7fffffeg39/3fdfffbfbff",
  "f1fffffbfffffff3fff3fcffe9fffffffdfff9fcfffdf6g17/2fff1f3fffff9fff9g24/dfff77g16/edg12",
  "/ddffcdeffffffdffffe7fff7fffffff7ff57e7ff4ffffffffdfffffdfffdg41/5g17/7feg15/dfeg11/6g",
  "11/7g40/9ffffffdg10/9g21/dg13/bbfffffbffffbg11/99fffffbfffff9ffffffff7feg23/efffff7fff",
  "f3efffeg18/bffffefffffff3ffff76fffffeffffbg18/bffffbffffffefffff7fffffeg11/efffff7fff7",
  "g31/dfffff6g17/7fffff7g11/dg29/9g10/bffffdb9ffffbg10/d9fffffbfffffffdfff9bdffff9bg10/d",
  "ffffbf9g21/dg23/7fffffbg11/9ffff5dffff55ffffdbfffffffdffd9fffff9feg11/7ff5ffffffff5fff",
  "ffdfff9g28/7g11/7fbfffef7fff7fffff7g19/aag10/6effff7eff6ffffffffafffffbg26/ef5fff7g23/",
  "57g10/dg19/7fffffffffdfffffffdg18/7g23/bg27/7g30/bg15/7ffffff7f7g32/ebg23/dg13/dfff9g1",
  "3/7fff7f7fff9fdfffbf3fff3fffff1g252/7fff55g18/3fff73g18/7fff77ffffd9g24/56fff9fcffdff7",
  "ff43befff9f6ffffddfffdg18/eefffbg17/beffffbg18/eg11/eeffffeffff9fffffbffffffdffffbffff",
  "fffdfff9g138/bffffbg30/bffff3fffffbg12/bffff3ffffffbffffbg47/bfbfff3fefffffffff7g11/7f",
  "ffff3g19/efff7fbfffbfffffbfffff3fffffffbg130/77fff5ffffff7g11/dg17/bfffff57fff5ffffffd",
  "ffffdbefffffdg16/7ffff7f6fff7fffffffcffffdffffdg24/5ffff7ffffff7fff51bfffffd7ff5fbffff",
  "7dffffbafffef9fffd9fbfff9fffffff7fff7efffcg14/bfff9g157/7ff7g29/effffffffdg21/7fdfffff",
  "5g10/dg23/dg17/dfffedg12/dfffffffffefdg23/dfffeg23/ddg12/bg78/bffff9bfffdfdffffd9g23/e",
  "g15/bf3ff73g13/3fffbg31/6ff7ffffff3f2fff3fafffffffffbf7ff75g25/cfffffffff5g16/75fcffef",
  "fefffffffffdf5fff5f7fffffffff7f6fffff6fff7f6fffffdffffdffffdg31/bg34/9dfffdbbfffd9g35/"]

/-- Packed bitset 32 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask32 : Nat := sunMask% [
  "f844f80854f6cc44f01844f00844f888dcf3f9f5f02c44ff5fd5f20864f00acdf71975f959fdfff844f028",
  "4ff31bf5f04844f008fffffffff89dcffff0040f6666f6d444f0004400288f2c989c9311f51024440f7fd5",
  "5200240000ff0ffffff9511d9effcdc4200f0201f52f04040000ff0ffffff8898f84f4444cf444f6ccc4f4",
  "f4444464447eccdccffffff46444477ff77f4f444666ef6f64646d555ff6fcc54c644f4645f54e4f444444",
  "ff4ffffffccddfc8ff0f0a2a2ff6ee6ff199ff10088f288a9f8208ff022cff4ffffff2280f22888f02fb2f",
  "e9d99f92f80f0ffffffa09ff41f91ff089ff0g19/444f66c444f0004c20040429fd9dbff0f46024442ffff",
  "ff2802f2000ad3fffffff733ff2f844f0210f6201fd2ffffff000ffbffffff8898fa0f0950810cf4ffffff",
  "2a2e6200f84e88a9f8202fc08accc855fd55ffffff0008d0f20b4f9d1dd93ff9518208f0241f50ffffff00",
  "0ff0ffffff88d8e80f00428300446f454f0214f0ffffff8a8fc8333f51f6544f57fdd53f00401208df224f",
  "479719df2ff0410200f0ffffff331151122ff0ffffff8a98f8afc8ec8cc8ccffffffcccccc88d8ca88cdc8",
  "afdfca8bccc8g12/adccd8a8caecbfd9d9afc9c88ac8faa8ffd988c8c888eff8g12/efb8e9a610656c546f",
  "ffffffe45567af9de934ff653f557175ff7d6454652418f3g12/af906126f0f1ffffff24f061ac9ff9ffff",
  "ffec98e92fa262b3b3f76ee66f22f662a2a262baaffae6ef662ae66277ff77e6e666g12/b7b3fbafbaea22",
  "e2f222bff222a262g12/aabfea4f246cf2046c6e446f22f4e602046e8a8dec230fecf2446cf7fd75aafcec",
  "f22df42316e4ffffff2f84640306f42f1ff413f575131ff5ffffffcfbcec0f08ff8081f46c44ff1004f000",
  "42f2f9f9fc300fff024cf05ffdf53000f0622af2200ffc9591f92f8ff902f0f2f89ff80f01f0408ff0ffff",
  "ffccdcfcfffffff000c46c44cf2004c0ffffff9999d9644fc48244c8ffffffa888c80008f02006c4f511f9",
  "2f80c00200f0f81fd00020c02f1ff0ffffff8898efff11f1f000f4fff7fff044f0f000fafccdfcf80ff0f2",
  "c4fffffffff4f0f0f008f0f002fff511fdfff8f4f200f0f11ff1f0f0fff80ff0fffffff898f8g120/0fc04",
  "0f44c44g12/204f4388cbc8fffffff2444077ff77f8dcc80048d0f8cfcc9571d92ff0424f40f0a8dfd8406",
  "040804ff0ffffffccddef4f00ffcc89cc6ef66f440450441f4fccffcc74af4046f44255fd5564044f5408f",
  "164ff44dd13d96f884f4700f0fc9fd844004f4f0ff2fffffffc9de96ff667eefeef6ef66f66f6ffffffffe",
  "fffef67ff67g13/6f66777ffff66f6e7ffffffeffeef77f7f7ffffff6ff6e776fff7ffffffeefeffff3151",
  "dff5557f75df133ff1ffffffdffdddffffff13f55157fd55f335511b39f1777f77ffffff3fb1511b31f1bb",
  "bfd9133153g12/9bf9f90f00c08082e46c44ff0104d0400fc2cccdccaf0fc14744cff5fdd57042c00f0ff0",
  "f482ccf511f92f88c08340f0afffd01f1fd100fff0g12/6f2f62e666676f666f7b3773f22362eaabea6f2f",
  "62e26ff37fff7762f663622bf2fa22f6f73ffb6fe676622fffe23ff2e622627f3ff7ffffffeafaea1f00c0",
  "ba22e6ffffff1104c01440df9889c8b88fc8326fe255fddd3000c01149d0300ae49511d9ffffff9244f03f",
  "1fd03001c0g12/989ae8ff004faaaaeeecccffc00644c0f0c69b9fddaf0fc4b3f777d5fd5fa004f68008d5",
  "a8f2449f11ddaff0fccf10f4f01ff4af0f44801ff6ffffff8898ed2f22f28010f56e44ff0044f40020ff88",
  "aff8644ff44644f055fdfd2000f00f0af02122f49519f92f82f0aaaaff21fff0ffffff040ff0ffffffcc98",
  "f8ff88c8f000f4fccccffffffff00243f88bf8f44f44f244f0f5ff55fffffff008d0f646c4fffffffff0f0",
  "ff00f0f01f54ff0f40f88ff8fffffff898e91fcf429fc8447fce4fffdd511fcfc6ffddd93fef621ffc445f",
  "fd553fea623feaf27fde45dfd9db3fc960ffffff3fdfd01fc8401ffff2g12/8f00f4cdc4ccfd444f8b0444",
  "890f468bf9ccffffffab6666fdfd57a90044ab2ef6ab82f49dffdfaf80449b00ffffffff8b00c589fff6ff",
  "ffff89f8ec3ff15fa24264ffffffa00448222262a889c9228f40224ff575ff55200042a12cd424f244ffff",
  "ff6fc4446fc4f4201f50200fc0700ff0ffffffafbaea4f6c6ff55df56c4c6f44cc7444cc76cccdec644f64",
  "665c6477ff77645c64444ef475ff7fd7ddfd6fdc65464cff64ff74c44c6f666ff6ffffffecdcee0f8040f8",
  "004c6e666f48144008004288a9c8280f40g12/2902400818d02803449d11df2f80508ecaf83c1ff0ffffff",
  "f80ff0ffffff8898e8"]

/-- Packed bitset 33 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask33 : Nat := sunMask% [
  "f844f80844f6cc44f00844f00844f888dcf3f9f5f02c44f55fd5f20844f008cdf31975f959fdfff844f028",
  "4ff319f5f00844f008fffffffff889cefff0040e6666f6c444f0004400000f28889c8311f5102444055fd5",
  "5200040000fd0ffffff9511d9effccc0200f0201f50f00040000ff0ffffff8898e84f4444cf444f6c444f4",
  "f4444444446cccdccffffff46444477ff7764f444666ef6644644d555dd6fc4444644f4645f5444f444444",
  "ff4ffffffccdcec0ff0f0a2a2ff6ee6ff119ff10080f28889f8208ff002cff0ffffff2080f00088f02fa2f",
  "69d99f92f80f0ffffff209ff01f91ff008ff0g18/c444f66c444f0004420000429999dbff0f42024442fff",
  "fff2000f20008d2ffffffb733fb2f804f0200f2201f52ffffff000ff2ffffff8898ea0f08408008f4fffff",
  "f222e6200f8428889f8200f408accc855fd55ffffff0008d0f00a4f9519d93ff9510208f0201f50ffffff0",
  "00ff0ffffff8898e80f00408200446e444f0204f0ffffff8a8fc8331f51f2444f57fd552f00400208df220",
  "f449711df2ff0400200f0ffffff131151020ff0ffffff8a98e88fc8c888c8ccffffffcccccc88c8ca88c9c",
  "8afcfc88accc8g12/88c8d8a8cacc9dd9d9afc8c88ac8f8a8dfd888c8c888cff8g12/af98e9a410656c546",
  "fffffff645467ac99e924ff6137557175fd756454652418f1g12/2f906126f0f1ffffff24f061ac9ff9fff",
  "fffac98e92fa262b3b3776ee66f22a66222a262aaabea66ef6622e66277ff7766e666g12/b7b3fbafaaea2",
  "2a2f222bf7222a262g12/aabaea0f0464f204646e446f02f4640204668a8dec220f64f2446457fd75aafce",
  "cf20cf4220664ffffff2f84640204f42f1f7413f575131ff5ffffff8a9cec0f00ff8000f46c44ff0004f00",
  "000f2f8f9f8200fff0244f055fdf52000f0222af2200ff49511f92f8ff002f0f0a89ff80f00f0000ff0fff",
  "fffccdcfcfffffff000c46c44cf0004c0ffffff9999d9644fc40244c0ffffffa888c80008d02002c49511d",
  "92f80c00200f0f01fd00000c00f0ff0ffffff8898efff11f1f000f4fd55fff004f0f000f2fccdfcf00ff0f",
  "244fffffffff0f0f0f008f0f002fff511f9fff0f0f200f0f11ff1f0f0fff00ff0fffffff898f8g120/0f40",
  "40c44444g12/004f4288c9c8fffffff2444077ff77a8c8c80048d0a8cfcc9551d92ff0400f40f0a8dfd800",
  "4040004ff0ffffffccdcec4f00ffcc88cc6e666f440440440f4fccfdcc640f4046f44055fd5564004f4408",
  "d064ff44d511d96f804f4600f0ec9fd844004f4f0ff0ffffffcc98e86ff667eefeef6ef66f66f6f7ffffff",
  "eeffef66ff67g12/66f66777fff766f667ffffffeffeef77f7f7ffffff66f66766fff7ffffffeefeefff31",
  "51d775557f755f133ff1ffffffdffdddffffff13755157fd553331511339d1777777ffffff3fb1511331f1",
  "bbbfd9133151g12/9bb9f90f00c08000c46c44ff0004c0000fc2cccdcc2f0fc04644cf55fdd52000c00f0f",
  "d0f002c49511d92f80c00200f02fffd01f1fd100fff0g12/6f2f62e666666e666f733773622262eaabea6f",
  "2f626266f277ff7762f262622af26222f6f73ffb6fe666622fff623f72622262733ff3ffffffeabaea1f00",
  "c0b222e6ffffff1004c01000cf9889c8b88fc8326fe255fdd53000c01008d03002c49511d9ffffff1200f0",
  "3f1fd01000c0g12/9898e8ff004faaaaeeecccff80044480f046999fddaf0f44b37777d5fd5fa000f48008",
  "d4a0f2449511ddaff0f48f00f4a01ff48f0f44800ff4ffffff8898ec2f22f28000f46c44ff0004f00000ff",
  "888ff8644ff40244f055fdf52000f00f08f02002f49511f92f80f0aaaaff20fff0ffffff000ff0ffffff88",
  "98f8ff88c8f000f4fccccffffffff00042f889f8f44f44f244f0f5fd55fffffff008d0f44644fffffffff0",
  "f0ff00f0f01f50ff0f40f88ff8fffffff898e81fcf409fc8447fcc4fffdd511fcf429fd9d93fef621ffc40",
  "5ffd553fea623feaf27fce449fd9d93fc840ffffff3fdf501fc8401ffff0g12/8f00f4cd4444ed444f8904",
  "44890f4689f9ccffffffab6666ddfd55a90044ab2af6a902f49dffddaf80448b00ffffffff89004489fff4",
  "ffffff89f8ec3ff15fa00044ffffff200440222262a889c8200f40224ff075fd552000402008d020f244ff",
  "ffff6fc4446644f4201f50200f40200ff0ffffffaabaea4f4c6fd55d756c4c6f444c64444c66cccdec644f",
  "64464c6477ff77644c64444cf475ff7fd55dfd6fcc64464cff64ff74444c6f666ff6ffffffccdcec0f0040",
  "f800446e666f0804400800428889c8280f40g12/2800400808d02802449d11df2f80408a88f8281ff0ffff",
  "fff80ff0ffffff8898e8"]

/-- Packed bitset 34 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask34 : Nat := sunMask% [
  "f844f80854f6cc44f01844f00844f888dcf3f9f5f02c44ff5fd5f20864f00acdf71975f959fdfff844f028",
  "4ff31bf5f04844f008fffffffff89dcffff0040f6666f6d444f0004400208f2c989c9311f51024440f7fd5",
  "5200240000ff0ffffff9511d9effcdc4200f0201f52f04040000ff0ffffff8898f84f4444cf444f6c4c4f4",
  "f4444464447eccdccffffff46444477ff7774f444666ef6f64646d555ff6fcc544644f4645f5464f444444",
  "ff4ffffffccddfc0ff0f0a2a2ff6ee6ff119ff10088f288a9f8208ff022cff4ffffff2280f22088f02fb2f",
  "e9d99f92f80f0ffffff209ff41f91ff009ff0g19/444f66c444f0004c20040429fd9dbff0f46024442ffff",
  "ff2002f2000ad3fffffff733ff2f844f0210f6201fd2ffffff000ffbffffff8898fa0f0950810cf4ffffff",
  "222e6200f84e88a9f8202fc08accc855fd55ffffff0008d0f20b4f951dd93ff9510208f0241f50ffffff00",
  "0ff0ffffff88d8e80f00428300446f454f0214f0ffffff8a8fc8333f51f6544f57fdd53f00401208df224f",
  "479719df2ff0410200f0ffffff331151122ff0ffffff8a98f8afc8ec8cc8ccffffffcccccc88d8ca88cdc8",
  "afdfca8bccc8g12/adccd8a8caecbfd9d9afc9c88ac8faa8ffd988c8c888eff8g12/efb8e9a610656c546f",
  "ffffff645567af9de934ff653f557175ff7d6454652418f3g12/2f906126f0f1ffffff24f061ac9ff9ffff",
  "ffec98e92fa262b3b3f76ee66f22f66222a262baaffa66ef6622e66277ff7766e666g12/b7b3fbafbaea22",
  "e2f222bff222a262g12/aabfea4f246cf2046c6e446f22f4e602046e8a8dec230fecf2446cf7fd75aafcec",
  "f22df42316e4ffffff2f84640306f42f1ff413f575131ff5ffffffcfbcec0f08ff8001f46c44ff1004f000",
  "42f2f9f9fc300fff024cf05ffdf53000f0622af2200ffc9591f92f8ff902f0f2f89ff80f01f0408ff0ffff",
  "ffccdcfcfffffff000c46c44cf2004c0ffffff9999d9644fc40244c8ffffffa888c80008f02006c4f511f9",
  "2f80c00200f0f01fd00020c02f1ff0ffffff8898efff11f1f000f4fff7fff044f0f000fafccdfcf00ff0f2",
  "44fffffffff4f0f0f008f0f002fff511fdfff8f4f200f0f11ff1f0f0fff00ff0fffffff898f8g120/0f404",
  "0f44c44g12/204f4388cbc8fffffff2444077ff77f8dcc80048d0f8cfcc9571d92ff0424f40f0a8dfd8406",
  "040004ff0ffffffccddef4f00ffcc89cc6ef66f440450441f4fccffcc742f4046f44255fd5564044f5408f",
  "164ff44d513d96f884f4700f0fc9fd844004f4f0ff2fffffffc9de96ff667eefeef6ef66f66f6ffffffffe",
  "fffef67ff67g13/6f66777ffff66f6e7ffffffeffeef77f7f7ffffff6ff6e776fff7ffffffeefeffff3151",
  "d775557f75df133ff1ffffffdffdddffffff13f55157fd55f335511339f1777f77ffffff3fb1511331f1bb",
  "bfd9133153g12/9bf9f90f00c08002e46c44ff0104d0400fc2cccdcc2f0fc14744cff5fdd57042c00f0ff0",
  "f482ccf511f92f88c00340f02fffd01f1fd100fff0g12/6f2f62e666676f666f733773f22362eaabea6f2f",
  "62626ff37fff7762f663622bf2f222f6f73ffb6fe676622fff623ff26622627f3ff7ffffffeafaea1f00c0",
  "b222e6ffffff1104c01440df9889c8b88fc8326fe255fddd3000c01149d0300ae49511d9ffffff1244f03f",
  "1fd03001c0g12/989ae8ff004faaaaeeecccffc00644c0f0c69b9fddaf0fc4b3f777d5fd5fa004f68008d5",
  "a0f2449f11ddaff0fccf10f4f01ff4af0f44801ff6ffffff8898ed2f22f28010f56e44ff0044f40020ff88",
  "aff8644ff44644f055fdfd2000f00f0af02122f49519f92f82f0aaaaff21fff0ffffff040ff0ffffffcc98",
  "f8ff88c8f000f4fccccffffffff00243f88bf8f44f44f244f0f5ff55fffffff008d0f646c4fffffffff0f0",
  "ff00f0f01f54ff0f40f88ff8fffffff898e91fcf429fc8447fce4fffdd511fcfc6ffddd93fef621ffc445f",
  "fd553fea623feaf27fde45dfd9db3fc960ffffff3fdfd01fc8401ffff2g12/8f00f4cd44ccfd444f8b0444",
  "890f468bf9ccffffffab6666fdfd57a90044ab2ef6ab82f49dffdfaf80449b00ffffffff8b00c589fff6ff",
  "ffff89f8ec3ff15fa24264ffffff200448222262a889c9220f40224ff575ff55200042212cd424f244ffff",
  "ff6fc4446fc4f4201f50200fc0700ff0ffffffafbaea4f6c6ff55df56c4c6f444c74444c76cccdec644f64",
  "665c6477ff77645c64444ef475ff7fd7ddfd6fdc65464cff64ff74444c6f666ff6ffffffecdcee0f0040f8",
  "004c6e666f48144008004288a9c8280f40g12/2902400818d02803449d11df2f80508ecaf83c1ff0ffffff",
  "f80ff0ffffff8898e8"]

/-- Packed bitset 35 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask35 : Nat := sunMask% [
  "fffffff7f7ffeffeffdfffff57f7ffefffff7fffffcffeffffffff76ffffc6fefffffffff7g10/ceffff7f",
  "ffff46f6ff57g24/666ffff66fffffffffbff3fd8febf3df71ffcef9fffffff40ff3f04ff1fffffff51ff9",
  "fffffff20ffff41f73f35771f01ff1fffffffb9ff9ffffffff666fefefefdfffdd577777ffefefffffffcf",
  "eefd77ff77ffffff676ef7ffeecff57fffffffffcfefff6f7f5fe7f64f45fffdfffffffdfffdffffffe7e6",
  "ff6fe7ffb99ffd9bbbfbacabfb3fdff5g12/2f8bf76aaafbffbaff9d9ff9g12/a49fff9fd3ff1d9g34/9ff",
  "db99fffbbfdbdbffdfff9fdffbfffffffddbfbff9bdbg18/9bffffbd9fdbffffff9f9ffbffffff999ffbff",
  "ffffe76ff7ffffffbg11/adebfb33fff1cfcefddfffdfffffffc16ad1facbef9f5fd9ffffff8f4ffdecdfd",
  "bffffff005fffffffffbbfbfbffffffe7667f7f6fffdfdfffffffffeecfff777f5fffffff77ffdf7f4f5fd",
  "64edfffffdfdfdfdfffffff465fffffffff77575f7f7fffffffffdfdg27/9dffffbdffdbbfdfdb9fdffbg1",
  "3/ddfdbbbffffbfdff9ffffff9bfffbffffff9fdfd9b9fff9g18/ef7e676e77effffffff577f7af9febf7f",
  "f75ffdff9f5ff7d6f5f756f5ef3g18/aefff9ffffffa6f261bd9ff9fffffffd9ff9fffffffff7f7fef66fb",
  "ffffbbbb373g10/77afeffb7fff77eeef77g12/bfb7fbffffff2aeffb3ebfff2ef263g13/bbffbffffffff",
  "eeefffffffbfffff17377faeafefbfdffdg10/75aefffdf73ff5efdeedg12/171fffaf9fffffffffdf9ffd",
  "ffffffdfbffdffffffe7e7ff7f77ffffffff1373fffdfbg14/5ffffdfeeffd6f2af3a8cffdf79ff9ffffff",
  "0ffffbfc9ffb9f53f14f9ff1ffffffffdffdg13/e66efff9ff9fffffffd9bfbffffffffcefdg13/11bf1fc",
  "ceedf737fbfffffff31ffbfc1ffbf3fff1ff1ff1fffffffbbbfffffffff776f7fffffffbfffbf3f7fbfeef",
  "fffb7ff7ffeefffffffff6fff3ff2ef3ffaeffff37fffffffff66ffff77ff7f3f7fffeg11/bbffbg127/7f",
  "f67g12/3f7f73g17/b77ff77fcdfd9fffffff8cfcdf777ffffffff4f4ff9acdfdf436b4188dff9ffffffdd",
  "dfffffffffefefefeeffefddffd9ddbg13/dbeffffbddffddedafdffdbff9ecffcdffbffbffffffefaff9f",
  "fffdbceffdfcfbg10/dbff9ffffffefffefeffeeg19/77fff7g13/6ff7777ffffeefeeg25/6ff6e7feg30/",
  "77ff9bfff9g18/9ffffddffffdf7fff1db3ff1g18/dbfff9bfbffb93f7f3g12/bbfff9fffffff7ffe7fe6f",
  "fff99fd9f93ff3fccfcfff7fd1ffcffffdfff5ff4fd1fffffffc8fcdf5fff9fffffffbdff9ffffd3ff5fd1",
  "f4fff9g18/e76f6f6fef6ffbbffbf73f73ffffff7f7f73effffb7fff77f7ff73632ff7fbbg15/6b2ffffff",
  "fffe76f677f7ff7fffffffbfffbffffffff7ff7ffffffb9fff995f3ffbf8bfbffffffbfeffb55fffdfffff",
  "f514ff1b8fafdf517f9fffffff24ff97ffff33263f1g12/9f9bf9g12/efefffd99fdfd5fff7ffffffbf5fd",
  "5bfffffd5ff5fa40ff7c00fd5aeffef9f9fddffffffef3ffff41ff7af4f45c09ff7ffffff9b9ffdg127/7e",
  "ff7fefeeffffffff1f373ff8bfff7df75ffcef9g14/8ff1feeeedg14/9ffbfc9ff7ffcfe3f89ffbg20/efe",
  "fffffffffdfdddg11/bffffb9ffefddfffddbfeffbffeafbffdecddfdfdbg12/bfffdb9fcfc99ffffbg21/",
  "7ffff777f9bbfdfbf3ff7bffbdg17/77ff7f55fb3ff7fbbbfd9dffdg19/9b73df99fff7ffffff99fbg130/",
  "7ff77e7effdfdfff77fff7eccfff7fdff5ffdefdffffff7c5ff5444ff5fdffffdfdffdffffffc74fff7eff",
  "f7c6feff677ff7g20/eefffeefefffbfddddffffbcffcffbffdg15/effdfffffffcefcf9dbfdfffffff9ee",
  "ffdbcg11/8fffdg12/"]

/-- Packed bitset 36 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask36 : Nat := sunMask% [
  "fffffff7f7ffeffeffdfffff57f7ffefffff7fffffcffeffffffff76ffff46fefffffffff7g10/ceffff77",
  "ffff46f6ff57g23/7666ffff66fffffffffbff3fd8febf35f71ffcef9fffffff40ff3f04ff1fffffff51ff",
  "9fffffff20ffff41f73f35771f01ff1fffffffb9ff9ffffffff666fefefefdfffdd577777ffefefffffffc",
  "feefd77ff77ffffff676ef7ffeecff57fffffffffcfefff6f7f5fe7f64f45fffdfffffffdfffdffffffe7e",
  "6ff6fe7ffb99ffd9bbbfbacabfb3fdff5g12/2f8bf76aaafbffbaff9d9ff9g12/a49fff1fd3ff1d9g34/9f",
  "fdb99fffbbfdbdbffdfff9fdffbfffffffddbfbff9bdbg18/9bffffbd9fdbffffff9f9ffbffffff999ffbf",
  "fffffe76ff7ffffffbg11/adebfb33fff1cfcefddfffdfffffff416ad1facbef9f5fd9ffffff8f4ffdecdf",
  "dbffffff005fffffffffbbfbfbffffffe7667f7f6fffdfdfffffffffeecfff777f5fffffff77ffdf7f4f5f",
  "564edfffffdfdfdfdfffffff465fffffffff77575f7f7fffffffffdfdg27/9dffffbdffdbbfdfdb9fdffbg",
  "13/ddfdbbbffffbfdff9ffffff9bfffbffffff9fdfd9b9fff9g18/ef7e676e77effffffff577f7af9febf7",
  "ff75ffdff9f5ff7d6f5f756f5ef3g18/aefff9ffffff26f261bd9ff9fffffffd9ff9fffffffff7f7fef66f",
  "bffffbbbb373g10/77afeffb7fff77eeef77g12/bfb7fbffffff2aeffb3ebfff2ef263g13/bbffbfffffff",
  "feeefffffffbfffff17377faeafefbfdffdg10/75aefffdf73ff5efdeedg12/171fffaf9fffffffffdf9ff",
  "dffffffdfbffdffffffe7e7ff7f77ffffffff1373fffdfbg14/5ffffdfeeffd6f2af3a8cffdf79ff9fffff",
  "f0ffffbfc9ffb1f53f14f9ff1ffffffffdffdg13/e66efff9ff9fffffffd9bfbffffffffcefdg13/11bf1f",
  "cceedf737fbfffffff31ffbfc1ffbf3fff1ff1ff1fffffffbbbfffffffff776f7fffffffbfffbf3f7fbfee",
  "ffffb7ff7ffeefffffffff6fff3ff2ef3ffaefff737fffffffff66ffff77ff7f3f7fffeg11/bbffbg127/7",
  "ff67g12/3f7f73g17/b77ff77fcdfd9fffffff8cfcdf777ffffffff4f4ff9acdfdf436b4188dff9ffffffd",
  "ddfffffffffefefefeeffefddffd9ddbg13/dbeffffbddffddedafdffdbff9ecffcdffbffbffffffefaff9",
  "ffffdbceffdfcfbg10/dbff9ffffffefffefeffeeg19/77fff7g13/6ff7777ffffeefeeg25/6ff6e7feg30",
  "/77ff9bfff9g18/9ffffddffffdf7fff1db3ff1g18/dbfff9bfbffb93f7f3g12/bbfff9fffffff7ffe7fe6",
  "ffff99fd9f13ff3fccfcfff7fd1ffcffff5fff5ff4fd1fffffffc8fcdf5fff9fffffffbdff9ffffd3ff5fd",
  "1f4fff9g18/e76f6f6f6f6ffbbffbf73f73ffffff7f7f73effffb7fff77f7ff73632ff7fbbg15/632fffff",
  "ffffe76f677f7ff7fffffffbfffbffffffff7ff7ffffffb9fff915f3ffbf8bfbffffffbfeffb55fffdffff",
  "ff514ff1b8fafdf517f9fffffff24ff97ffff33263f1g12/9f9bf9g12/efefffd99fdfd5fff7ffffffbf5f",
  "d5bfffffd5ff5fa40ff7c00fd5aeffef9f9fddffffffef3ffff41ff7af4f45c09ff7ffffff9b9ffdg127/7",
  "eff7fefeeffffffff1f373ff8bfff7df75ffcef9g14/8ff1feeeedg14/9ffbf49ff7ffcfe3f89ffbg20/ef",
  "efffffffffdfdddg11/bffffb9ffefddfffddbfeffbffeafbffdecddfdfdbg12/bfffdb9fcfc99ffffbg21",
  "/7ffff777f9bbfdfbf3ff7bffbdg17/77ff7f55fb3ff7fbbbfd9dffdg19/9b73df99fff7ffffff99fbg130",
  "/7ff77e7effdfdfff77fff7eccfff775ff5ffdefdffffff745ff5444ff5fdffffd7dffdffffff474fff76f",
  "ff7c6feff677ff7g20/eefffeefefffbfddddffffbcffcffbffdg15/effdfffffffcefcf9dbfdfffffff9e",
  "effdbcg11/8fffdg12/"]

/-- Packed bitset 37 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask37 : Nat := sunMask% [
  "g24/7fffffefffff7fffffeg11/77ffffeeg23/eg10/eefffff7g26/eg18/3fdfffbfbfff1fffff9ffffff",
  "f7fff3fcfff9fffffffdfff9fffffff2fffffffffbfffffff4fff1fffffffbfff9g16/efffffff5fff77g1",
  "2/dffffdg25/dg16/6fff5fe7ff4g18/dffffffefffff7g16/bffffff7ffffdg12/3fffffeefffbffffffb",
  "ffff9g12/b6g10/3g41/9ffffbfffffbffffff9g16/bffffdbg19/bffffbffffbffffff9g16/bffffffeg2",
  "3/efffff77fff3g18/effffbfeffefbffffbffffffefffffeefffbffffff2eg10/bffffbg12/7g17/effff",
  "f7fffdg11/df7fff5g13/dfffdg19/7fffff7g11/dg29/9dfffffdfffbffffdb9ffffbg13/dffdbg11/9ff",
  "ffff9bg10/dffff9fdg22/efffef7eg11/dfff7effffbf7fff5fffff9ffff7d7fff75effffbg18/eg12/6f",
  "f79g17/9g16/6g24/7afffffffff77ffff77g30/7effff6eg17/bg56/7g31/5g17/dg41/7g23/7ffffdg11",
  "/bg11/9ffffff3ffffbfffffbffffff7ffff1g11/dg16/eg44/dfffbffffeffffffbg13/dfffff3fffbfff",
  "ff3fffffffbg254/eg13/3fff73g18/77ff77ffffd9g24/4ffff9acfffff3ff498efff9g18/effffffeg27",
  "/beffffbg18/eg10/bffffffeffff9fffffbffffffcg16/9g162/bg16/3fffffbg24/bffffbg18/bg15/ef",
  "feg15/3fefffffffff3g11/7fffff3g25/bfffbfffff3fffffbg162/ddfffffffffbffffffbffffb55fffd",
  "ffffffdffff9bafffffdg11/2fff97ffff3f2fff9g12/dffffdg24/ddg14/dfbfffffd5ff5fbfffffccffd",
  "fafffef9fffdg14/4ffffefffcff4g11/bg140/eg11/77fffffff7fffffffffdg17/dffffeg24/7ffffeff",
  "dg26/eg13/dg45/efdg23/dffffdg114/dbffdf9dg10/9bg155/cfffffffff5g17/5fcg15/dfffffff7fff",
  "ffffff7f6fffffffff7g25/effeg14/efffffbg34/9dffdfffffff9effffbdg28/"]

/-- Packed bitset 38 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask38 : Nat := sunMask% [
  "fffffffff7g14/7ff7ffefffff7fffffeffeffffffff7fffffeffeg20/eg11/effeff7g26/66ffff6g10/b",
  "ff3ff8ffbffdff9ffcef9ffffffff0fffffcff1ffffffff9ffbffffffff0fffffbffbff5f79ffdff1fffff",
  "fffdff9fffffffff66fffefefffffff5f777fffefffffffffdfeefdg20/eeg22/7f5fefff6f4ffffdg18/e",
  "fffffffefffffffff9ffffbffffff3fdffdg12/2fefff6faffbffbfffbf9ff9g14/9fffffffff1fdg39/9f",
  "ffffffdbfbffdfff9fdffbffffffffdg27/dg10/bffffff9fdffbffffffdf9ffbffffffeffff7g18/effbf",
  "f3ffff1ffffffdg11/cffaf1fffbffdfffd9ffffff8fffffffffdbffffff0g11/bffbfbg12/7f6g15/efcf",
  "ff7f7fdg13/7f4f5g13/dfdfdfffffff5g17/7f7g11/dg27/9g10/bbfdfdb9ffffbg14/dffbffffffbfdff",
  "9ffffff9ffffbffffffdfdff9bffff9g18/efffff7f7g15/efbffbfffff5ffdff9fffffd6f5fff6f5ff7g1",
  "8/affffbg11/9g14/9ff9fffffffff7f7fff76g24/7afefffffff77efef7g13/bfbg21/6g19/bg27/5ffff",
  "fffeg51/5fdg17/dfffffffffdg14/7ff7f77ffffffff7f77fffffbg26/6f6af7afffffff9ff9ffffff2ff",
  "ffbfffffbff5fff6fdff1ffffffffdffdg14/6eg46/1bfbffeefffffffbg14/1ffffffffbfffff3fffffff",
  "fbbg252/67g36/7fff77ffdfdg25/4fdffbffdfffffff6b8fdffbffffffffdfffffffffefffefffffeg24/",
  "beffffbdffffdefafffffbg21/efeffffffffbdfffffcg13/bff9g15/eg25/7g27/eg92/9fffffdg11/df7",
  "g21/dfffffffbffbdg17/bffffbg10/e7ff6g11/3ff3ffffffff7fd1ffcffffffff7ff4g11/bffffffff9f",
  "fffffffdffbffffd3g155/7g12/dg19/efff5g11/5f6ff5fffefffffffdffffffff6ffffffff7ff6ffdg12",
  "/dffffdg24/dffff7ffffffbfdfddbfffffdfff5faf0fffffffffafffff9fffddg14/1ff7ff4ffddfdffff",
  "fffff9f9ffdg131/7g15/3f3ff8bg10/cff9g14/8ff1ffeg17/9g11/cfffffdffbg22/eg13/dg11/bffffb",
  "g12/bfefffffeafbfffeffdfdg21/dfdff9bffffbg21/7fffff77g16/bg19/7ffffffff3ff7g30/df7fff9",
  "ffff7ffffff9ffbg134/7f7effffffff7ffff7efcfffffdff7g12/7f7fff6f6g11/dffdffffffcf4ffffff",
  "ff7cffeff6f7ff7g52/dg15/eg11/efff9fbfdfffffff9feg33/"]

/-- Packed bitset 39 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask39 : Nat := sunMask% [
  "g24/7g29/7g41/7g52/3fffffbffff71fffffbg29/9g16/73g11/5g11/9g24/5fff77g64/5fffff5f5ffff",
  "dg24/7fffffbfffffdg11/7ffffdg12/3g17/9ffffdg24/3g41/9ffffbbfffdbffffff9ffffbg36/bfffff",
  "ffffdbffffff9g11/9ffffbg11/7g24/7ffff1dffffddfffdg19/9fffd9ffffffbfffffffffdbffffff1g2",
  "7/7f7g23/7fffdg11/dg19/dg41/dg29/9fffffbfffdbffffdb9ffffbg18/bg10/9ffffffbg11/9ffff9ff",
  "fffdg24/7g16/7fffffbfffff7fffff9fffffd7g46/9g34/7ffffffbg16/7fbffffb7fff7fffff7g13/bff",
  "ffbg18/3fff7g18/bg24/9fffffbg53/bg17/dg41/7g23/7g28/bffffff3g11/bfffff7ffff7g35/bg23/d",
  "g29/bg23/1fffff5g262/77g12/3fff73g18/7fff77ffffdg25/7fffffffffdf5fff519ffffdffffffdg29",
  "/dg71/dfffffdg16/dg138/bg76/bg35/7g11/bfffff3ffffdfffffd3g16/dg35/d3g155/7g12/dg23/5g4",
  "6/77ffff5g12/dffffdg24/dg15/dfbfffffdfffdfbg11/bfffff9fffdg23/dfdg11/9g136/7g16/73g10/",
  "7ffffffdg53/3g42/dg17/9ffffdg24/dffffbg17/bdffff9bg35/bfffffbfffffbfffdg23/dg37/bfffff",
  "9g11/dg137/7g28/5g12/7g17/dffffdg17/7dfffff7ffff7g42/bg41/9g11/bg22/dg12/"]

/-- Packed bitset 40 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask40 : Nat := sunMask% [
  "g24/dg29/7fffffdg35/5fffffdg46/bff9ffbffdff9ffdff9ffffffffbfffffdffdffffffff9ff9ffffff",
  "ffbffffffffbffdff9ffdffdffffffffdff9g24/dg67/7f5fffff5f5ffffdg36/9g11/3g17/3g17/bg29/3",
  "g41/9fffffbffbdbffffff9fdffbffffffffdfffffdfdg19/bg10/bffffff9f9fffffffff9f9ffbg11/7g1",
  "8/bfffff3ffff1dffffddg20/bffdfffd9ffffffbfffffffffdbffffff1g27/7f7f7g17/dfff7f7fffffff",
  "ff7fffff7fdf7fdg11/dfdfffffffff7g31/dg27/9fffffbfffdbffdffb9ffffbg14/dfdg12/bffffffbff",
  "ffbffffff9fdff9fffffdg24/7f77g14/bf9ffbfffff5ffdff9fffffd7f5fffffdg21/bg11/bffff9g29/7",
  "fff7g25/7bffffbffff77g18/bfbffbg18/3g19/bffbg24/dg13/dffdg23/dffdg17/7g15/dfdffdffffff",
  "dffffdg14/77ffffffffbg41/bg10/bffffff3ffffbfffffbbf7ffb7ffff7g26/7g29/dg17/dfffffdffff",
  "fbffbg14/5ffffffffbfffff7ffffffffbbg252/77g46/dg25/7ffffbffffdf5fff5b9g41/dg40/dg30/df",
  "ffffdg16/dg162/bg71/bg16/7ff7g11/bffbffffffff7ff1ffdffffffffdff5fdfffffffff9ffffffff9g",
  "11/bffffd3g36/7g13/bffbffffff7ffff3fffffb7ffff7g14/bg17/bg11/7fff7f7ff7g11/bg11/7g12/d",
  "fffffffdg15/5g11/dfdffdffffffffdg11/7ffffffff7fffffdg12/dfdffdg24/dg11/bfdfffbfffffdff",
  "f5fbf1fffdfdfdfbfffffdfffdfffffffff3fffff5fffff5fdfdfdfffffffff9f9g134/7g15/bfbffbbg10",
  "/dffdg14/dffdg32/dfffffbg63/dffffdg18/dfffdg18/bdfdff99g41/bfbfffbffbdg61/bfffdf9g11/d",
  "ffbg133/7g20/dffffffff7ffdffdffffff7f7g17/dffdffffffff7ffffffff7dfffff7f7ff7g42/bfffdg",
  "37/9fbfdfffffffbg22/dg12/"]

/-- Packed bitset 41 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask41 : Nat := sunMask% [
  "fffffffff77g13/1ff77f8fffff3fff7g11/7f6fff7f0ffeff7ff77g13/0fffffffff7fdffeef0g14/eg11",
  "/66ffff66fffffff5fdffbdf9ff9bf9ff9g12/2f0fff0f8ff8ffffffdf17fbffffff4f0ffaffbffaff5f79",
  "5f5ff9ffffffbfdef8fffffffff66f7fef6fffffff5f577fffcfdcg32/777fdf5g17/5f7ffffe6dcfcffcg",
  "18/efffffffefffffffff9fdffbcfeffc3f9ffdg12/2fefff2f8ffaffbfffbf9ff9g14/9fffffffff1fdff",
  "bg36/dfdbffffdbfbff9g17/9g27/df9ffffffffbffffffdfdffbffffffdfdfffffffffeffef6g18/8ffbf",
  "c3fffd1ffffffdg11/8ffaf0fffb7fdfffd9ffffff8ffff6ffff77ffffff0ffff8ffffff9ffbf9ffffffef",
  "f67f7f6f7g13/8f8fff3fffdfffffff5fffff3f0f5f9faaffbfffff9f9fdfffffff1f9g15/1f6fffffffff",
  "bfdag32/bfefd8ffdfdbg18/bfcffaaffaffbffffbffffffafdffaffffffafcfe9affff8g21/6ffff77g10",
  "/57f7af9ff93ffff5g11/d6f5fff6f5ef7g18/2ffff3ffffff3ffff9afdff9ffffffff9ef9fffffffff7f7",
  "7ff76fffffffbfbf73g10/77g10/77efeg15/bfb7fbffffff2feff2ffbfff2ffffbg12/bfbffag10/6g15/",
  "7f7feg23/efffffff7ff77f7g15/6f7fffff7ff7ffffff7f7ff7g10/eg10/7ffff77ffffffff1f57fbffff",
  "fdg24/7f2ef62fffffff9ffdffffff0ffff2fffffa1f5ff94fcff0g24/7feeg20/7f7g15/efafff7f3bfb7",
  "f7fffff7ffbffffff6f3fffff3fff7ffffbfffffaffffffffbbeg251/67g23/eg20/dfdf7f5ff7ffffffff",
  "f7dfffffff6f5fffffdfffffff7eef5ffeffffffffdfffffffffefffeeffffeg19/7ffff5ffffff5fff776",
  "f6f7f5f7g21/4f4ff7ffdffe5f5f7f4f4g11/dffdg15/67g19/7fff7g19/7fffff6ff6g26/7fffff7ffff7",
  "g42/dfffddg12/5ffffdff7f5f5f7fff7f7f7g13/9fffffffbffb1f7f7g13/9ffbf9g10/e6ff6g11/1ff3f",
  "ffffeff1fd1g10/ddff4fdfffffffffaffffffff9ffffffffdff3fffff2g11/1g18/effff77fefefffffff",
  "ff3ff3efeffe7f3ff3ffffff7ffff77fffff6f2ff6ff3g15/6f2fffff3ff3ef6fff7ffff7g23/7g12/5f7f",
  "ffdfffddg12/5fffdf7fffdf5f6ff47f7fffdf7ffdffffffff6ff7ff7ff7ffeffcg12/dffefcg24/dffff7",
  "ffffffbf9fddffffffdfff5faf0fff8f0ff5afff7f9f1fddffffffef3ff6ff1ff7ff4f7c8fdffeffffff9f",
  "9ffdfffffffffeff7f67ffffffff1f3fff8faff87f5ff5g12/6f6fff8f0af02f22g14/afbffffffff2ffff",
  "ff0ffff0g23/6ffeg12/3f3ff8bf8ff7g14/5ffffffff0bf0ff67g16/cg11/4fffffcffaffffffff9bg14/",
  "7fff7fffffffffdfffffffff3fff7fffffff7fffff3fef7fffeafffffe7fdfffdg15/dfffffffff1g26/7f",
  "fff777fffffffbf3ff79ffbddg17/7ffffffbf3ff7g30/9fffff9ffff7ffffffdffbfdg131/77ffeffffff",
  "ff7ffff7cffffdfffff7g12/7fffff6ffef7g11/dffffff4g10/6cfffff6ffff7g23/eg18/9ffbdcff9fdd",
  "g14/efffdfdffdffefffbf9fdfffffff9fcffffffffeffffffffcffcg12/"]

/-- Packed bitset 42 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask42 : Nat := sunMask% [
  "g24/5ff77fcfffff7g17/6fff7f4g23/cfffffffff7fffffff5g26/7fffff7ffffffff7fdffbff9ff9ff9f",
  "f9g12/6f9fff6f9ff8ffffffff9ffbffffff6f9fffffbffaffdff97fdff9ffffffffdff8fffffffff7efff",
  "efefffffff5f77ffffeffeg38/7g17/7ffffffffdcfeffcg18/efffffffefffffffffdfdffbcfeffc7f9ff",
  "dg12/6fefff6fbffeffbfffff9ff9g14/9fffffffff5fdg39/dfdbffffdbfbff9g17/dg27/df9ffffffffb",
  "ffffffdfdffbffffffdfdfffffffffeffff6g18/8fffff3ffff1ffffffdg11/cffbf0fffbffdfffd9fffff",
  "f8ffff6g12/0g11/9ffbf9g12/7f6g15/8f8fff3fffdg13/3f0f5fffffffbfffff9f9fdfffffff1f9g15/1",
  "f6fffffffffbfdbg37/9ffdfdbg20/dffbffffffbffffbffffffbffffbffffffffdff9bffff9g26/7g15/a",
  "fbff9fffff5g11/d6f5fff6f5ff7g18/affffbg11/9g14/9ff9fffffffff7f7fff76fffffffbfbf73g11/7",
  "g10/77g30/2feff2ffbffffffffbg14/bffag10/eg19/eg23/eg29/7g44/7ffff77ffffffff3f57fffffff",
  "dg24/7f7ff6afffffff9ffdffffff2ffff2fffffaff5fff6feff2g26/eg47/7bfbg11/bg14/7ffffffffbf",
  "ffffafffffffffbeg251/77g44/dfdg16/7dfffffff6f5fffffdffffffffeefdffeffffffffdfffffffffe",
  "fffeeffffeg24/7ffffff5ffff7ef6f7fff7g21/6f4ff7ffdffeff5f7f4f4g11/dffdg36/7g23/7g41/7ff",
  "ff7g42/dffffdg17/dff7f5fdf7g21/9fffffffbffbff7f7g13/bffff9g10/e7ff6g11/1ff3fffffeff3fd",
  "1g11/dff4fdfffffffffaffffffff9ffffffffdff3fffff2g11/9g18/eg19/3ff3efeffe7f3ff3ffffff7f",
  "fff7ffffff6f3ff6ffbg15/6f2g11/6fff7ffff7g23/7g12/dfffffdffffdg12/5g11/5f7ff4ffffffff7f",
  "fdffffffff6ff7ff7ff7ffeffcg12/dffffcg24/dffff7ffffffbf9fddffffffdfff5faf0fffef1fffafff",
  "ff9f1fddg14/1ff7ff4ffcdfdffeffffff9f9ffdg12/7fe7ffffffff5fffffcfeffc7f5ff5g12/6f6fffdf",
  "5fffefeg15/eg10/6ffffff4ffff4g23/6ffeg12/3f3ff8bfcff7g14/5ffffffff1ff0ffeg17/dg11/4fff",
  "ffcffaffffffff9g29/dfffffffffbg17/bffffffffbffffffffdfffdg25/9g31/77g14/9ffbfdg17/7g11",
  "/7g36/9ffff7ffffffdffbfdg131/7g12/7ffff7eg10/7g12/7fffff6ffff7g11/dffffffeg10/6ffffff6",
  "ffff7g23/eg18/dffffcffbfdg15/eg11/efffbfbfdfffffff9feg20/cg12/"]

/-- Packed bitset 43 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask43 : Nat := sunMask% [
  "g30/9fffff3g17/6fffff3g23/0g17/0g47/dffff9bffff9g12/2fffff6ffff8ffffffdffffbffffffefff",
  "fafffffafffff97ffff9ffffffbffff8g10/efffefeg15/eg39/df5g17/dffffffffdcfcg29/eg15/cfeff",
  "c7f9ffdg12/6fefff6f9ffeffbfffff9g17/9fffffffff5fdg47/dbfbff9g17/dg27/df9ffffffffbfffff",
  "fdfdffbg18/effff6g18/9fffff3ffff1ffffffdg11/affff2ffffffdfffd9ffffff8ffff6fffff7ffffff",
  "9ffffbffffff9ffbf9ffffffefffff7f6g15/8f8fffbg11/5fffff3f4fdfbfbfffbfffff9f9fdfffffff9f",
  "9g15/1f6fffffffffbfdbg34/eff8ffdffbg18/bfdffaafffffbffffbffffffafdffaffffffffcffdaffff",
  "8g26/7g17/9ff93ffff7g11/d6fffff6f5ff7g18/2ffffbg11/9g14/dff9g11/77ff7eg24/7g11/7g30/3f",
  "fff3ffbffffffffbg12/bfbffag10/eg19/eg23/eg29/6g17/7g31/77g44/7f7ff6afffffffbfffffffff2",
  "ffff2fffffaff7fff6feff2g48/7f7g15/efefffff7ffbg11/bffffff7f7fffff7ffffffffbfffffefffff",
  "ffffbeg252/7g23/eg20/dfdf7f5ff7fffffffff7dfffffff6f5fffffdffffffffeef5g11/dg13/eeffffe",
  "g24/5ffffff5ffff7ff6fffff7g21/4f4ff7fffffeff5fff4f4g11/dffdg15/7g20/7g23/7g41/7g47/dg2",
  "7/dg25/dg32/bfbg11/7ff6g20/eff1ff1g10/ddff4fdfffffffffaffffffff9ffffffffdff3fffff2g11/",
  "3g18/effff7g18/efeffe7f3ff3ffffff7ffff77g13/bg15/6f2g11/6fff7g28/7g18/dffffdg24/7f7ff4",
  "ffffffdf7ffdffffffff6ff7ff7ff7ffeffcg12/dffffcg48/dfffdfaf0fffef3fffffffffbf3g17/1ff7f",
  "f4ffcdfdffeffffff9f9ffdg12/7feg15/cfeffc7f5ff5g18/ef5fffefe7g14/eg10/6ffffff4ffff4g23/",
  "6ffeg17/8ff8ff7g14/5ffffffff1ff0ffe7g16/cg11/4fffffcffbffffffff9g39/bg17/bg37/dfffffff",
  "ffbg32/7g14/9ffbfdg17/7g11/7g36/9ffff7fffffffffbfdg270/dffbfcff9g17/eg27/9fcg20/cg12/"]

/-- Packed bitset 44 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask44 : Nat := sunMask% [
  "g30/dg23/7fffff5ffffffff7g32/dg46/bfffff9fffff9g23/dg11/bg17/bfffff9fffffdg11/9g12/7g5",
  "9/df7g25/7ddffffdg36/bfffffdfffff3g17/7fffff7g11/bg29/3g43/dbffffdbfbg20/dg38/bffffffd",
  "fdffbg23/7g18/9ffffd3ffff1ffffffdg11/dffff5fffb7ffffffbffffffbffff7g12/1g29/7f7g15/9fd",
  "fffbg11/5fffff7fdf5g13/9fdfffffffffbg17/9g11/bfdbg32/bfffd9ffdffbg20/dfffbfffffbffffbg",
  "18/bfdff9bffff9g26/77g10/dfffff9ff9fffff5g11/d7fffff7f5ff7g18/bffffbg12/bfdff9ffffffff",
  "dff9g11/77ff7g25/7g10/77g18/bfb7fbffffff3ffff3ffbfff3g19/bffbg62/7fffff7g17/7g47/77fff",
  "fffffbfdg35/7fff3fffffff9fffffffff3g11/1f5fff5fdg53/7g17/bfffff7fffff7fffff7ffbg23/bff",
  "fffbffffffffbbg253/7g46/dg16/7ffffffff7g15/7g67/5fff777f7f7fff7g21/7f7ff7ffffff5fff7f5",
  "f7g14/dg150/dg17/dg11/df7fffff7g15/bfffffffbfff9g17/bg16/7ff7g11/9ffbffffffff1ff1g11/d",
  "ff5fdfffffffffbffffffff9g11/bfffff3g36/7g13/bffbffffff7f3ff3ffffff7ffff7ffffff7f7ff7ff",
  "bg15/7f3g11/7fff7ffff7g23/7g18/dffffdg12/5g11/5f7ff5ffffffff7ffdffffffff7ff7fffff7ffff",
  "fdg12/dffffdg48/dfff5fff3fffdf7ff5bfff7g15/3fffffbff7ff7ffd9g11/9fbffdg12/7ff7ffffffff",
  "bfbfff9ffff97f5ff5g12/7f7fffdf5fff3f33g14/bfbffffffff3ffffff9ffff9g23/7g15/bfbff9bfdg2",
  "6/5ff5fff7g28/5ffffffffbffffffff9g29/dg75/9g32/7ffffffffbfbfff9ffbddg26/7g33/bfffff9g1",
  "1/dffbg176/7fffff7g16/dffffff7g11/dfffff7g47/9fffddffbg45/bg22/dg12/"]

/-- Packed bitset 45 in the quad geo6r00pos z certificate. -/
noncomputable def certificateQuadGeo6R00PosZMask45 : Nat := sunMask% [
  "g30/dg23/eg29/eg17/dg46/bfffff9fffff9g23/cg11/bg17/afffffbg17/8g14/efeg15/eg39/dfdg27/",
  "cfcg39/bfdfffcfefffbg17/efefffffdfffffffffbfdg17/dfffffffffbfdg41/dbffffdbfbg20/9g38/b",
  "ffffffdfdffbg42/8fffffbffff9ffffffdg16/affffffdfffd9ffffffaffffeg12/9ffffbg26/eg15/9fb",
  "fffbg11/dfffffffefffffbfffffffff9fbfffffffffbfbg15/9fefffffffffbffbg32/bfffd8ffdffbg20",
  "/dffaaffbffbffffbg20/effbaffff9g44/9ff9bffffdg11/defffffffdg21/affffbg12/afdff9g11/9g1",
  "6/efffffffbfbffbg54/bfeffaffbg21/bffffag30/eg23/eg29/eg33/eg25/bfdffbfffffdg26/bffeaff",
  "fffff9ffdffffffag10/affffffcfdff9g66/efeffffffffbg11/bffffffeg16/bg15/beg297/dfdg25/ef",
  "ffffffdffffffffeefdg31/eg24/dffffffdfffffffeg27/efeffffffffeffffffcfcg14/dg150/dfffdg2",
  "3/dg55/dffbg16/eg11/9ffbffffffff9ff9g10/ddffcfdfffffffffaffffffff9g11/bfffffag11/9g38/",
  "bffbefeffeffbffbg26/bg15/efafffffbffbg54/dffffdg29/cg11/dffffffffeg11/effeg12/dffffeg4",
  "8/dfffdfefaffffffffdffffffffbfffffffffefbffeffbfffffeffe8g11/9ffffdg14/efffffffffbfbff",
  "f9fbff9ffdffdg20/9ff9afabg14/afbffffffffaffffff9ffff9g39/bffff9ffcg17/dffffffff9ff8g41",
  "/bfffffffffbg28/dfffffffffbg19/eg45/bg41/bfbfff9ffbddg66/9g14/bg152/eg46/dffffffeg10/e",
  "g144/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R00PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R00PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R00PosZMask2
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := certificateQuadGeo6R00PosZMask3
private noncomputable def m8 : Nat := certificateQuadGeo6R00PosZMask4
private noncomputable def m9 : Nat := certificateQuadGeo6R00PosZMask5
private noncomputable def m9c0 : Nat := certificateQuadGeo6R00PosZMask6
private noncomputable def m10 : Nat := (sunMask% ["g3600/"])
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R00PosZMask7
private noncomputable def m13 : Nat := certificateQuadGeo6R00PosZMask8
private noncomputable def m14 : Nat := certificateQuadGeo6R00PosZMask9
private noncomputable def m14c0 : Nat := certificateQuadGeo6R00PosZMask10
private noncomputable def m14c450 : Nat := certificateQuadGeo6R00PosZMask11
private noncomputable def m15 : Nat := (sunMask% ["g3600/"])
private noncomputable def m16 : Nat := (sunMask% ["g3600/"])
private noncomputable def m17 : Nat := certificateQuadGeo6R00PosZMask12
private noncomputable def m17c0 : Nat := certificateQuadGeo6R00PosZMask13
private noncomputable def m18 : Nat := certificateQuadGeo6R00PosZMask14
private noncomputable def m19 : Nat := certificateQuadGeo6R00PosZMask15
private noncomputable def m20 : Nat := certificateQuadGeo6R00PosZMask16
private noncomputable def m21 : Nat := certificateQuadGeo6R00PosZMask17
private noncomputable def m22 : Nat := certificateQuadGeo6R00PosZMask18
private noncomputable def m23 : Nat := certificateQuadGeo6R00PosZMask19
private noncomputable def m24 : Nat := certificateQuadGeo6R00PosZMask20
private noncomputable def m25 : Nat := certificateQuadGeo6R00PosZMask21
private noncomputable def m26 : Nat := certificateQuadGeo6R00PosZMask22
private noncomputable def m27 : Nat := certificateQuadGeo6R00PosZMask23
private noncomputable def m27c0 : Nat := certificateQuadGeo6R00PosZMask24
private noncomputable def m28 : Nat := certificateQuadGeo6R00PosZMask25
private noncomputable def m29 : Nat := certificateQuadGeo6R00PosZMask26
private noncomputable def m30 : Nat := certificateQuadGeo6R00PosZMask27
private noncomputable def m31 : Nat := (sunMask% ["g3600/"])
private noncomputable def m32 : Nat := (sunMask% ["g3600/"])
private noncomputable def m33 : Nat := certificateQuadGeo6R00PosZMask28
private noncomputable def m33c0 : Nat := certificateQuadGeo6R00PosZMask29
private noncomputable def m34 : Nat := certificateQuadGeo6R00PosZMask30
private noncomputable def m35 : Nat := certificateQuadGeo6R00PosZMask31
private noncomputable def m36 : Nat := (sunMask% ["g3600/"])
private noncomputable def m37 : Nat := (sunMask% ["g3600/"])
private noncomputable def m38 : Nat := (sunMask% ["g3600/"])
private noncomputable def m39 : Nat := (sunMask% ["g3600/"])
private noncomputable def m40 : Nat := certificateQuadGeo6R00PosZMask32
private noncomputable def m40c0 : Nat := certificateQuadGeo6R00PosZMask33
private noncomputable def m40c450 : Nat := certificateQuadGeo6R00PosZMask34
private noncomputable def m41 : Nat := certificateQuadGeo6R00PosZMask35
private noncomputable def m41c0 : Nat := certificateQuadGeo6R00PosZMask36
private noncomputable def m42 : Nat := certificateQuadGeo6R00PosZMask37
private noncomputable def m43 : Nat := certificateQuadGeo6R00PosZMask38
private noncomputable def m44 : Nat := certificateQuadGeo6R00PosZMask39
private noncomputable def m45 : Nat := certificateQuadGeo6R00PosZMask40
private noncomputable def m46 : Nat := certificateQuadGeo6R00PosZMask41
private noncomputable def m47 : Nat := certificateQuadGeo6R00PosZMask42
private noncomputable def m48 : Nat := certificateQuadGeo6R00PosZMask43
private noncomputable def m49 : Nat := certificateQuadGeo6R00PosZMask44
private noncomputable def m50 : Nat := certificateQuadGeo6R00PosZMask45
private noncomputable def m51 : Nat := (sunMask% ["g3600/"])
private noncomputable def m52 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [28, 22256, 40276, 29812, 9147, 126990, 164226, 158856, 164251, 129951, 164259, 164274, 127079,
    127164, 9261, 111941, 9520, 164288, 51073, 86281, 55020, 113815, 164315, 40929, 30039, 164324,
    158864, 127104, 233, 52921, 9595, 164337, 609, 111860, 127257, 153110, 164354, 164380, 164387,
    144837, 23336, 164410, 164429, 164438, 9695, 164453, 127226, 131051, 164474, 158950, 161228,
    164492, 164507, 164521, 85405, 164539, 10538, 23575, 10699, 164548, 952, 974, 164569, 86946,
    164583, 86308, 52794, 164598, 164614, 11023, 23728, 164636, 11034, 31798, 1587, 1387, 104444,
    76605, 104937, 1237, 23463, 1504, 120605, 164655, 104776, 51683, 22836, 117867, 56677, 64179,
    163086, 164671, 63784, 164679, 136918, 56057, 41095, 134588, 164691, 23344, 164705, 30183,
    104562, 104412, 136974, 104488, 109700, 127441, 1100, 103515, 164720, 164750, 136678, 159333,
    82342, 38943, 134620, 41256, 164753, 159312, 111553, 134942, 102543, 164768, 164791, 159061,
    164802, 155607, 164817, 164842, 164853, 11514, 23961, 164867, 164892, 164897, 164916, 2040,
    164938, 164948, 2601, 147119, 12361, 164972, 164991, 39267, 2668, 165000, 165018, 2093, 41673,
    39624, 34024, 165039, 123134, 165050, 25831, 165060, 165082, 122779, 24904, 68843, 15110,
    165099, 165117, 165122, 103990, 165140, 165156, 165177, 65062, 165191, 159030, 165211, 165222,
    165242, 66478, 165252, 89650, 165268, 165290, 87182, 53290, 159187, 23761, 56290, 165303,
    127750, 24410, 165326, 165334, 165348, 165370, 136976, 165379, 121046, 155566, 165401, 165419,
    3543, 165434, 165440, 121482, 165470, 165479, 165500, 165519, 165535, 112401, 13103, 104883,
    50653, 165547, 165559, 53414, 112299, 2890, 165578, 165590, 165602, 112724, 165620, 4615,
    165643, 43539, 119246, 165649, 165675, 165687, 165707, 68712, 165715, 165735, 165755, 52853,
    24650, 165772, 128574, 165777, 114765, 122525, 24131, 123087, 122633, 165803, 165817, 165828,
    132146, 165842, 165864, 87359, 114882, 165879, 137022, 165899, 159627, 165916, 4241, 165921,
    100005, 165944, 165955, 43043, 67518, 113045, 49002, 165978, 165990, 81145, 160571, 166012,
    166018, 166041, 25128, 166061, 166065, 166093, 166098, 36169, 166124, 166139, 166156, 2634,
    38963, 166162, 166187, 166205, 166217, 166237, 112148, 78212, 56582, 87232, 52811, 65547,
    166248, 104867, 166271, 166274, 133694, 56644, 166292, 88709, 106177, 25632, 3793, 166308,
    166333, 57473, 162428, 166343, 58946, 166357, 159540, 166370, 111694, 112809, 159573, 68105,
    4694, 166398, 122416, 159599, 4722, 29200, 24664, 111308, 78508, 166403, 166423, 166435,
    66266, 166452, 53234, 48866, 122603, 166468, 13763, 36476, 24770, 24789, 166485, 166500,
    166520, 166533, 166544, 166567, 114877, 112954, 166584, 166598, 166615, 166638, 166649,
    162566, 24958, 166658, 135353, 166679, 119095, 161728, 166688, 24385, 166706, 66536, 166727,
    2477, 1923, 121321, 166747, 166758, 147163, 51816, 136930, 121245, 166782, 166794, 166814,
    166824, 166847, 3859, 159527, 166848, 166864, 118092, 166891, 166901, 131870, 4096, 166924,
    106519, 166935, 166958, 166967, 118427, 166984, 69659, 167000, 148625, 167021, 167030, 167042,
    167060, 167076, 167096, 167118, 167130, 113154, 167143, 167161, 167172, 167194, 167213, 5336,
    167217, 159975, 167240, 167262, 157056, 167267, 167295, 167309, 167325, 167330, 118601,
    167344, 167363, 70330, 26124, 167388, 26134, 79021, 167406, 167422, 167433, 167453, 167457,
    167477, 167503, 167519, 167531, 167536, 167561, 167577, 167594, 167606, 167622, 167644,
    167658, 167675]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [167683, 167709, 167726, 167728, 36678, 70603, 167744, 167770, 167781, 163804, 167804, 5895,
    118714, 167813, 167830, 167854, 167861, 167874, 39793, 167902, 54258, 167917, 30649, 167922,
    167943, 7107, 7197, 167955, 167974, 128895, 167994, 17923, 168006, 168026, 168047, 168059,
    168079, 168092, 45792, 168108, 168123, 168143, 168145, 168164, 168191, 168206, 168217, 168226,
    18125, 168245, 168270, 168272, 168295, 168312, 168335, 168349, 168360, 168369, 168393, 158103,
    95854, 168405, 132947, 95912, 168419, 168436, 168452, 168476, 18380, 168494, 168506, 46277,
    168518, 168533, 168556, 61178, 168574, 168588, 168593, 61399, 168613, 168629, 168649, 168667,
    168678, 168698, 168716, 168733, 168741, 52349, 168765, 168779, 168798, 8456, 168808, 168827,
    26791, 168845, 168853, 19468, 168878, 168889, 168906, 168919, 168931, 135795, 168947, 168960,
    168976, 73371, 169001, 73423, 169017, 169039, 169041, 169058, 169077, 169095, 125684, 125716,
    73455, 169113, 169122, 47181, 35486, 169140, 169166, 169182, 169195, 169208, 169222, 61726,
    169234, 169250, 169270, 169290, 169309, 169315, 169338, 169351, 169368, 169383, 61912, 61927,
    169405, 169420, 169430, 169442, 169467, 169480, 169499, 169514, 21154, 37068, 62671, 169521,
    133326, 169547, 169556, 118782, 27153, 169579, 169596, 169607, 169617, 169646, 169662, 169665,
    169694, 169697, 169716, 169738, 21858, 169745, 169761, 169791, 169795, 169816, 109291, 169831,
    169845, 169865, 169885, 126954, 48089, 109430, 130240, 169895, 169917, 169928, 109467, 63002,
    169939]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9062]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9062]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [52902, 50199, 73, 127023, 52704, 100610, 30945, 104116, 40799, 22430, 91406, 113748, 169967,
    248, 149, 22629, 22819, 63393, 102337, 129873, 75810, 48205, 127070, 91488, 50897, 22499,
    54820, 169969, 169989, 136149, 100768, 88729, 127137, 48268, 63228, 54920, 127028, 55040, 333,
    30024, 170005, 170025, 170041, 102386, 119889, 29906, 170058, 170078, 111637, 51097, 170088,
    170106, 170123, 153252, 170137, 119531, 111542, 170156, 936, 10360, 33840, 104238, 82201,
    170163, 170180, 170194, 55473, 170216, 52957, 111845, 151954, 170232, 64654, 170249, 170256,
    52755, 101394, 41303, 51023, 10712, 170287, 101118, 170294, 54058, 111124, 64235, 52733, 710,
    160485, 103906, 127437, 48451, 22896, 1182, 1075, 119733, 170308, 112093, 54023, 170325,
    103397, 120244, 34455, 1661, 127980, 136212, 155461, 55756, 49655, 100823, 76441, 28443,
    76821, 41269, 170339, 54631, 55708, 56205, 51298, 23660, 127399, 55954, 27860, 120435, 155277,
    10025, 111961, 109717, 35601, 56166, 1259, 1607, 129471, 160497, 170365, 170372, 23924,
    104499, 80810, 170395, 38430, 170404, 170427, 11502, 170445, 42159, 170462, 170475, 170495,
    36461, 1330, 54531, 28134, 1133, 48390, 55971, 127686, 104427, 23480, 170496, 1310, 170524,
    170528, 35857, 154096, 155217, 170553, 170575, 12117, 170580, 170597, 170622, 92718, 170631,
    92104, 28221, 121293, 170655, 170666, 56828, 2019, 170687, 170696, 121013, 65433, 170711,
    170734, 170737, 118072, 170767, 37419, 30472, 170777, 67844, 3886, 159257, 106345, 153367,
    112843, 170792, 114692, 39604, 4143, 87644, 170809, 90329, 170824, 170835, 170854, 170865,
    170883, 170900, 170914, 170938, 122719, 42968, 112922, 122826, 170955, 170964, 4314, 160583,
    101075, 127556, 56130, 170978, 1554, 104516, 112253, 1676, 135057, 170992, 171014, 136896,
    103457, 109730, 109971, 89702, 1528, 54000, 2180, 171025, 171054, 171070, 51746, 117965,
    171079, 171101, 1844, 39191, 171105, 41593, 53302, 171135, 171136, 2397, 171155, 171178, 1910,
    171199, 1974, 120813, 171201, 102887, 171222, 171232, 50462, 51787, 171249, 56503, 56533,
    171270, 121446, 57093, 130365, 24049, 65567, 171292, 112382, 25363, 38867, 43273, 171305,
    136954, 171326, 32035, 171332, 2897, 24597, 171347, 171372, 52042, 128470, 106278, 171379,
    138903, 2925, 105495, 105532, 171405, 171420, 171426, 171449, 171469, 171485, 118317, 78466,
    41881, 78534, 171501, 106484, 171512, 171525, 171538, 171559, 115400, 171572, 106585, 171589,
    171606, 171619, 171639, 111626, 114849, 132531, 147730, 156478, 42955, 36110, 171657, 171669,
    171691, 171700, 105795, 171722, 3143, 25019, 4781, 118148, 3191, 112501, 4342, 49019, 171733,
    171744, 171770, 49766, 171780, 171802, 111395, 171820, 171828, 171851, 171857, 171887, 116546,
    171900, 171918, 171922, 116737, 116831, 99179, 44609, 26185, 171948, 5882, 171958, 171981,
    171991, 172014, 123973, 128824, 128845, 172021, 172038, 172059, 161492, 172068, 172086,
    172107, 172119, 172128, 172147, 18090, 172164, 172191, 172198, 172213, 172225, 8402, 172247,
    172267, 172272, 172294, 172304, 172321, 172350, 172353, 172374, 172394, 172408, 172418,
    172446, 126265, 172457, 108588, 113441, 172478, 113471, 74508, 172489, 172503, 151393, 172524,
    172538, 172545, 172572, 117423, 172582, 172605, 172622, 172624, 172648, 172663, 109166,
    172685, 172694]
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 3, 4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [9062]
private theorem eq5 : m4 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9062]
private theorem eq6 : m4 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [54781, 75377, 90906, 40267, 98412, 9491, 50673, 50706, 82214, 9072, 27919, 50691, 100936,
    83072, 111524, 172715, 63130, 82099, 10310, 22360, 54953, 127551, 56236, 63271, 172721, 76470,
    82137, 103478, 29944, 43640, 172747, 9264, 50933, 51327, 50950, 100878, 55871, 23606, 89295,
    30218, 56749, 101514, 82443, 56612, 172752, 67234, 93321, 92457, 78694, 105696, 105723,
    172770, 95788, 172787]
private theorem eq7 : m4 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [54781, 75377, 82214, 158895, 63130, 50691, 172810, 172829, 22360, 54953, 111524, 121, 172721,
    146375, 100936, 10310, 83072, 172715, 163389, 56236, 9264, 51288, 120557, 76470, 103478,
    172835, 55335, 50950, 25093, 1703, 137422, 172857, 2375, 56749, 101514, 172865, 162647,
    172885, 56612, 172752, 132131, 32477, 50007, 93321, 172747, 78694, 172905, 172920, 156522,
    172932, 172959, 172770, 157291, 95788, 172970, 172991, 173000, 173014, 173029, 173040, 173063]
private theorem eq8 : m4 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9c0 : List Nat :=
  [63130, 169967, 111524, 30945, 40799, 127070, 119916, 22544, 134113, 102337, 54920, 91406,
    48205, 161548, 129873, 33840, 158895, 91488, 169989, 83072, 54896, 121, 129865, 119810,
    127102, 127137, 170078, 127318, 63228, 88729, 64423, 22789, 172715, 170041, 153252, 38783,
    163392, 170123, 153125, 170058, 170180, 173073, 173097, 10790, 170218, 111845, 173107, 555,
    136164, 119889, 170088, 170106, 29928, 22950, 82121, 23228, 173122, 120388, 82181, 129471,
    89410, 117819, 76470, 38515, 170325, 136212, 173150, 10360, 64667, 55473, 23320, 173158,
    127980, 54058, 63812, 936, 170249, 23660, 111961, 76821, 120557, 52565, 173176, 120522, 36116,
    83735, 55954, 155461, 170294, 64235, 134651, 120244, 160485, 155277, 76799, 170308, 112093,
    103457, 41407, 170232, 1347, 55708, 127437, 51138, 109717, 173189, 2148, 170399, 155217,
    173200, 173218, 131726, 34455, 120435, 10025, 160497, 170365, 10085, 54000, 173237, 2242,
    154163, 2019, 128122, 173260, 65588, 92852, 170792, 173275, 132131, 32477, 173290, 36461,
    136328, 173305, 4764, 122820, 25986, 173317, 1330, 1369, 127564, 55971, 170992, 171014,
    100947, 170496, 55667, 30197, 170524, 35857, 1703, 159140, 161271, 171025, 173340, 89739,
    37359, 170445, 173354, 42069, 173366, 12117, 134218, 2375, 173379, 161604, 120893, 121293,
    127771, 1910, 57750, 173402, 171201, 173416, 173427, 3502, 92786, 170711, 163498, 56503,
    173440, 42230, 171270, 173456, 173483, 121942, 130341, 172885, 173494, 121143, 88478, 57155,
    172752, 173509, 66020, 138582, 135252, 37419, 30472, 128458, 115306, 106278, 147640, 14744,
    173528, 106344, 153367, 173540, 173553, 110254, 173579, 128515, 131208, 127918, 25795, 78626,
    106585, 173587, 30509, 170865, 170883, 172835, 170914, 173613, 173628, 122719, 171691, 24937,
    173638, 173648, 173667, 32595, 24180, 43778, 118450, 160579, 134146, 136896, 160535, 38595,
    170528, 173693, 170404, 173697, 170575, 1813, 152745, 173720, 120738, 173739, 25164, 173748,
    155752, 99997, 56787, 145876, 121419, 173773, 50462, 121033, 162647, 173789, 136230, 173795,
    171292, 127824, 38867, 173810, 173835, 111601, 56658, 130089, 173848, 132054, 173861, 148063,
    171379, 42602, 105495, 105524, 171420, 173873, 127878, 112843, 78466, 88551, 144729, 121796,
    41881, 78534, 171501, 3044, 106486, 87617, 173889, 170809, 173912, 171580, 156392, 173933,
    170824, 156410, 170854, 173947, 171606, 173964, 171639, 170938, 132531, 147730, 156478, 36110,
    173970, 173994, 112491, 77769, 123273, 171722, 39715, 174015, 174021, 3143, 113006, 57590,
    93426, 113027, 94131, 99083, 171770, 174039, 174055, 174066, 174092, 174105, 52866, 171851,
    174117, 148904, 174142, 174152, 162010, 171857, 44315, 174171, 174190, 174198, 171900, 5570,
    172932, 174215, 174237, 174248, 171922, 116737, 174266, 172959, 174275, 174293, 174306,
    160019, 174332, 174340, 26185, 29443, 174358, 171958, 174382, 157649, 172014, 174389, 174402,
    174419, 174442, 174457, 174474, 172038, 174484, 146236, 172086, 18071, 174511, 18090, 174527,
    174542, 174550, 174575, 174583, 174604, 174618, 72433, 174634, 124353, 174646, 30692, 174660,
    174684, 8327, 174699, 174708, 174721, 174745, 174757, 158598, 8528, 174771, 172294, 172304,
    174793, 174808, 174821, 174847, 134463, 174850, 172970, 174877, 174895, 46983, 47014, 174904,
    172991, 174914, 174939, 174949, 174969, 174976, 174998, 158782, 175010, 175030, 175047,
    175070, 175085, 131326, 175094, 175108, 175131, 172545, 175142, 175155, 175176, 21319, 117423,
    175199, 175212, 173029, 173040, 172648, 175216, 175239]
private theorem eq9c0 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 1, 4) (1, 1, 0) c9c0 =
  m9c0 := by decide +kernel
private noncomputable def c9c450 : List Nat :=
  [175252, 175264, 175295, 175309, 175317, 175342, 129292, 175351, 175368, 175386, 175405]
private theorem eq9c450 : m9c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 1, 4) (1, 1, 0)
  c9c450 = m9 := by decide +kernel
private theorem eq9 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 1, 4) (1, 1, 0) (c9c0 ++
  c9c450) = m9 := (fastChain eq9c0 eq9c450)
private noncomputable def c10 : List Nat := [9062]
private theorem eq10 : m9 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9062]
private theorem eq11 : m9 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [54781, 75377, 50199, 52902, 50897, 52704, 100610, 54872, 100768, 248, 63393, 127023, 111542,
    172810, 82214, 50814, 149, 31064, 170163, 170194, 172829, 175419, 103478, 54820, 75522, 22819,
    75810, 172721, 82201, 102386, 170339, 64654, 170137, 22499, 101394, 175434, 54023, 127028,
    163389, 9264, 38430, 52755, 31287, 89295, 154075, 57093, 82684, 170835, 170900, 175442, 4314,
    54631, 56205, 1554, 112253, 51298, 28134, 1133, 27860, 175457, 1075, 119733, 111124, 1259,
    1607, 89710, 25093, 160952, 1779, 171135, 171136, 170597, 92718, 92104, 101514, 42159, 170462,
    170696, 57065, 104851, 170737, 171538, 87644, 90329, 175478, 156522, 91138, 77063, 170964,
    3208, 49019, 175502, 175518, 172128, 172147, 95788, 175522, 172350, 172353, 173000, 109088,
    172605, 129277, 175549, 172694]
private theorem eq12 : m9 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [111542, 50897, 52704, 98412, 104116, 22499, 54872, 127023, 85299, 119862, 127190, 52745, 33522,
    22451, 83145, 134809, 31064, 172810, 160456, 63393, 75522, 63358, 82214, 75985, 172721, 9993,
    170156, 129914, 129437, 136888, 9487, 101394, 76210, 175554, 29972, 163226, 573, 41303, 49590,
    577, 102386, 23852, 175573, 55200, 155252, 112253, 54023, 64112, 38539, 76657, 10386, 175419,
    163389, 127399, 87365, 89341, 55758, 175457, 1074, 109643, 155526, 175590, 175610, 175616,
    52755, 175643, 103450, 55912, 1133, 55786, 89536, 76420, 23694, 23121, 23290, 154069, 171054,
    171079, 171101, 92104, 128024, 175654, 39245, 121441, 42688, 143259, 175665, 170900, 156533,
    58586, 161337, 56130, 27860, 76337, 127996, 23251, 23886, 1057, 10466, 1267, 55844, 127456,
    89710, 56081, 12069, 1779, 93613, 170597, 56749, 57743, 120928, 2570, 56838, 170462, 175683,
    127495, 129604, 175703, 137552, 175719, 175741, 152151, 91095, 175757, 112742, 52042, 175764,
    59000, 175784, 152185, 175794, 171426, 156308, 171469, 4018, 68761, 171485, 118307, 127896,
    82684, 175817, 90329, 24860, 175442, 175829, 156492, 175853, 175869, 127935, 77063, 3208,
    175886, 175897, 175904, 175934, 175940, 119653, 175953, 175502, 175971, 175998, 176013,
    146193, 124022, 172059, 175518, 172128, 176027, 176036, 176056, 150258, 158623, 125534,
    164173, 164186, 176066, 172350, 176091, 176099, 176121, 176133, 176156, 176160, 176177,
    176198, 176220, 176228, 176255, 176267, 176287]
private theorem eq13 : m9 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [40266, 40278, 126990, 158856, 40799, 134809, 83072, 127070, 33522, 119946, 161, 127241, 50784,
    91446, 22643, 129877, 127137, 31064, 127102, 54898, 119862, 127087, 129865, 119810, 158878,
    51073, 55020, 127190, 63358, 129376, 129408, 33597, 22789, 49590, 23211, 158989, 504, 111890,
    158905, 160900, 173107, 120070, 136629, 160465, 158950, 143067, 55146, 131068, 76012, 35294,
    127257, 153110, 129914, 9993, 153125, 50864, 176292, 82121, 131051, 23228, 34252, 577, 31257,
    129437, 127215, 53995, 23660, 127395, 22950, 171014, 127441, 109643, 41407, 10085, 41106,
    38721, 1167, 23886, 164720, 36116, 51138, 91934, 23694, 30183, 23461, 54576, 10346, 155252,
    129480, 38783, 23575, 103450, 136674, 127980, 136212, 10197, 23251, 120277, 38539, 151961,
    129979, 135057, 127429, 1057, 28077, 176305, 64051, 127383, 698, 80581, 10386, 127422, 109700,
    160497, 11090, 145702, 120295, 38515, 120388, 82502, 1107, 136207, 127549, 41256, 89410,
    23290, 34908, 164594, 27889, 173150, 82255, 33873, 64723, 176326, 127705, 155483, 35853,
    176343, 120462, 76486, 54600, 133977, 160579, 159312, 28062, 160535, 33676, 111916, 173237,
    11028, 35337, 136972, 127686, 131726, 52990, 143116, 120557, 176360, 55786, 155277, 28403,
    55758, 127556, 155620, 154163, 176378, 2658, 147305, 3543, 131118, 54110, 25310, 41719,
    129995, 173799, 143158, 137552, 133694, 111601, 165559, 120577, 89536, 160554, 165177, 159061,
    156039, 41494, 176390, 42069, 3312, 11541, 160625, 56290, 128024, 127771, 133640, 176407,
    173427, 39259, 132242, 128122, 102903, 162645, 152001, 121063, 173789, 56567, 57155, 176419,
    127528, 112172, 104719, 122012, 173835, 92852, 159355, 165140, 109896, 176438, 159049, 160952,
    159392, 176450, 175590, 2304, 166022, 134218, 165303, 173739, 25164, 128069, 176470, 127639,
    135076, 42099, 1897, 1910, 176495, 171199, 134962, 136976, 2634, 164972, 128097, 137508,
    56432, 56488, 173440, 128155, 38661, 176509, 173810, 56658, 77472, 147801, 122037, 25517,
    14300, 138472, 127864, 138484, 176516, 176536, 176559, 114521, 176571, 176581, 138117, 40540,
    176597, 143384, 176616, 106344, 176624, 159279, 166403, 171503, 127673, 78573, 4168, 176649,
    127918, 166452, 171580, 175616, 175665, 173933, 176664, 165817, 77678, 176686, 166544, 147730,
    156478, 176695, 176716, 4764, 135353, 176729, 176740, 67528, 93458, 159030, 165268, 160571,
    176758, 24385, 163121, 54091, 176774, 176793, 2570, 163498, 132272, 136230, 121143, 130032,
    166274, 28588, 176810, 25421, 162766, 147489, 176826, 105965, 128191, 128192, 176847, 147818,
    15224, 13196, 163578, 106003, 93025, 67692, 110026, 176856, 98898, 156135, 176875, 176892,
    147927, 114533, 176903, 39027, 176920, 128326, 3668, 99788, 176937, 4561, 176953, 2890, 36374,
    128458, 130089, 25677, 165643, 176963, 166864, 37731, 112781, 176977, 132486, 13588, 3984,
    173873, 128500, 127878, 176997, 24654, 177022, 53190, 177026, 90290, 127896, 130112, 131208,
    66266, 128581, 177046, 177068, 177080, 39624, 177096, 177106, 78626, 177122, 173587, 177137,
    177165, 175829, 156492, 177168, 166598, 78767, 4235, 127941, 24180, 43778, 135371, 170959,
    153635, 163660, 24217, 135388, 165982, 160597, 177185, 147464, 173748, 177207, 177220, 131194,
    121476, 12548, 90116, 177245, 177248, 177276, 135011, 147523, 163464, 177282, 122185, 32313,
    13372, 177304, 163093, 14566, 177315, 128349, 105390, 4537, 145980, 177331, 177351, 152151,
    162428, 173861, 171379, 166848, 54161, 14744, 177372, 14755, 159250, 177386, 4682, 128515]
private theorem eq14c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [28330, 177407, 121851, 166464, 175610, 177411, 132522, 156414, 177425, 143272, 177444, 87359,
    81543, 53515, 165916, 177467, 127935, 154427, 24937, 49956, 30550, 132609, 113006, 128616,
    102567, 32595, 39131, 177483, 59116, 25986, 128659, 85413, 135134, 13266, 163505, 4474,
    135221, 105361, 3751, 175741, 128389, 135252, 38060, 177498, 177515, 156212, 177528, 128436,
    177541, 177558, 177577, 177594, 177603, 177630, 128555, 24131, 177637, 13864, 68319, 177660,
    123273, 106728, 133799, 128685, 148326, 160710, 160722, 156782, 15663, 156841, 177671, 177682,
    156864, 160784, 139196, 177699, 177727, 177734, 177758, 177769, 177783, 177800, 148473,
    177821, 177836, 177850, 177862, 177873, 177901, 177911, 177925, 177936, 177965, 177975,
    177998, 178002, 178019, 167000, 178041, 178058, 178079, 175886, 174039, 174092, 178086,
    178101, 178123, 178142, 53564, 178152, 107240, 167143, 178168, 16237, 178181, 52648, 148780,
    178204, 167194, 16262, 160826, 162835, 178216, 171857, 167281, 178239, 139641, 174171, 70172,
    174190, 174198, 44346, 113186, 118593, 5613, 178242, 5642, 178266, 178282, 178301, 178307,
    178329, 178350, 178353, 178375, 149153, 178392, 167519, 178413, 178428, 167622, 178439,
    178460, 178476, 178495, 16940, 178496, 178515, 32778, 174306, 160013, 5710, 178536, 178555,
    178568, 178579, 175971, 178596, 149425, 29443, 155397, 178610, 167770, 163794, 178638, 167804,
    178646, 167813, 178671, 160116, 129738, 178684, 123388, 160154, 178702, 178717, 59293, 178721,
    40587, 178747, 86120, 17290, 129772, 129787, 128721, 178762, 178777, 178785, 6074, 178800,
    123483, 178827, 123496, 157397, 178839, 146158, 178850, 157421, 99287, 6326, 178875, 178884,
    178899, 135463, 45054, 178925, 135485, 7030, 178928, 160204, 178958, 178966, 7040, 146193,
    7207, 174474, 128876, 135576, 135592, 178978, 146236, 179000, 124091, 7301, 168047, 179015,
    179029, 132819, 179055, 45788, 179066, 174542, 134737, 179087, 162214, 179094, 45898, 179112,
    137040, 168312, 174604, 168349, 179131, 160247, 174634, 7566, 179146, 124386, 179155, 174646,
    7710, 130172, 179180, 124430, 179199, 145235, 18404, 179206, 174660, 179227, 179239, 179252,
    179275, 136817, 135661, 179285, 179307, 179320, 135683, 82989, 179341, 179346, 136373, 135705,
    179374, 136397, 152843, 158247, 179385, 179404, 124867, 179408, 179437, 179448, 179463,
    179484, 124985, 125004, 179501, 179515, 179524, 7917, 60936, 146635, 179550, 128953, 7969,
    179567, 179568, 179585, 46395, 179607, 179629, 81890, 179647, 179653, 179676, 179684, 61436,
    179710, 179717, 155132, 179735, 179755, 168779, 168798, 179775, 174745, 26752, 135739, 179783,
    135749, 179805, 26789, 158598, 158623, 179821, 135786, 8596, 168906, 168919, 135795, 8676,
    179834, 125534, 164173, 176066, 179847, 179856, 179880, 179894, 179908, 179927, 125730,
    179938, 179964, 179972, 179994, 180003, 176099, 158701, 180026, 180041, 169122, 180052, 73534,
    141715, 174949, 174969, 169195, 174976, 180069, 158778, 180090, 79884, 180100, 169290, 160436,
    180114, 180140, 180155, 20255, 180174, 73773, 180186, 144090, 128997, 180198, 136466, 180217,
    136482, 180225, 180253, 180271, 180287, 133243, 180302, 141990, 180314, 33317, 180334, 180351,
    180359, 113368, 180379, 180388, 180415, 20619, 117273, 143888, 180431, 20720, 180438, 180449,
    180465, 180495, 180505, 180525, 180539, 180558, 180560, 180591, 180605, 180609, 180638,
    180643, 169405, 169420, 169442, 180665, 180686, 113477, 175155, 180701, 180712, 180721,
    180742, 126439, 40116, 129176, 180766, 180770, 180795, 180804, 142432, 130231, 180831, 136014,
    180834, 180849]
private theorem eq14c450 : m14c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  c14c450 = m14c450 := by decide +kernel
private noncomputable def c14c900 : List Nat :=
  [180872, 180881, 180896, 151735, 180914, 180935, 180949, 180965, 180982, 180996, 181009, 74747,
    74828, 181029, 181052, 181056, 181077, 50600, 173040, 181088, 181110, 181128, 181147, 88286,
    181154, 175216, 29716, 181181, 181184, 181209, 169761, 181231, 175239, 176228, 181240, 175252,
    129233, 181249, 175309, 126783, 129277, 129292, 137128, 22049, 151845, 136095, 181267, 136115,
    129367, 40244, 130240, 136590, 136139, 22241]
private theorem eq14c900 : m14c450 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1,
  0) c14c900 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  ((c14c0 ++ c14c450) ++ c14c900) = m14 := (fastChain (fastChain eq14c0 eq14c450) eq14c900)
private noncomputable def c15 : List Nat := [9062]
private theorem eq15 : m14 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9062]
private theorem eq16 : m14 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [27449, 90907, 29812, 90919, 9124, 9147, 48205, 121, 54872, 63167, 30945, 85299, 164259, 129399,
    91406, 75522, 233, 164324, 30039, 22451, 143012, 22544, 161548, 169989, 129927, 40929, 86281,
    143028, 33840, 91488, 83145, 158895, 88729, 164337, 181281, 163392, 152858, 136164, 173122,
    23852, 164679, 164380, 131697, 75927, 164474, 55177, 75985, 163070, 170058, 120037, 127318,
    181296, 63784, 64423, 127301, 555, 82181, 164461, 127169, 119975, 127281, 573, 173189, 33833,
    104144, 172715, 159341, 155461, 170294, 23121, 64235, 181316, 181328, 10538, 1074, 64179,
    170399, 34335, 64112, 181359, 155526, 91651, 170992, 100947, 38595, 181364, 120338, 29972,
    35356, 1369, 23344, 109717, 117871, 129471, 170308, 54000, 181390, 134942, 136896, 2148,
    10225, 76470, 120487, 952, 974, 170273, 80432, 164802, 131170, 41095, 76605, 76799, 56677,
    102543, 10321, 170241, 161271, 155219, 154229, 81145, 128007, 166065, 53318, 164916, 2019,
    2073, 129604, 134993, 65588, 123134, 171639, 120435, 136918, 127456, 64089, 64098, 181396,
    65062, 155607, 165211, 164867, 12069, 170575, 89993, 84127, 181411, 56739, 175654, 65850,
    165018, 181436, 3522, 136930, 127826, 130048, 131990, 181442, 144982, 161298, 111308, 173579,
    173218, 34024, 171606, 24860, 165842, 89069, 173613, 146056, 55730, 55667, 137599, 181461,
    89444, 181484, 165156, 1703, 159153, 118032, 1813, 166012, 166061, 57718, 166706, 165348,
    173773, 173200, 34965, 92786, 181501, 181514, 121094, 121942, 49685, 172885, 173494, 56582,
    171292, 121124, 66020, 181525, 181545, 25543, 14308, 58096, 102749, 155938, 181555, 181571,
    138500, 39414, 181592, 103616, 52853, 121755, 122416, 110254, 173275, 175817, 14881, 123138,
    85697, 171585, 173964, 175442, 181611, 173628, 122719, 132531, 36110, 171699, 166588, 136328,
    137022, 181630, 14065, 130138, 30294, 173317, 181635, 134588, 103515, 25093, 2242, 159187,
    127748, 121293, 155752, 166156, 181660, 127495, 56644, 37383, 156097, 92881, 181664, 112548,
    181695, 163557, 132340, 181705, 153611, 122922, 115126, 164065, 181725, 181737, 163535,
    159466, 84188, 181752, 118215, 130539, 110108, 67769, 3732, 114549, 181762, 66885, 138582,
    181779, 49643, 175784, 84278, 165649, 114639, 105524, 129655, 181796, 166398, 68761, 24673,
    128538, 138276, 42768, 166935, 53234, 48851, 122527, 165037, 166967, 165830, 39100, 173947,
    122733, 173994, 172920, 181816, 181833, 24904, 118427, 24156, 166615, 166638, 133816, 39715,
    174015, 133833, 159307, 181843, 181863, 181876, 165117, 181892, 49002, 106876, 160768, 181908,
    181924, 15690, 181946, 181952, 69542, 181981, 181989, 54692, 182004, 148875, 182020, 167217,
    182032, 175934, 182058, 182076, 182082, 182105, 182120, 182138, 182148, 182165, 175940, 44458,
    167457, 182178, 172959, 182198, 157150, 174332, 182212, 182233, 160080, 91284, 182254, 174358,
    79174, 182270, 182278, 182296, 157364, 182307, 182323, 182349, 182357, 182376, 71407, 123936,
    182395, 182400, 146222, 130155, 174484, 182424, 167994, 45722, 157810, 182445, 168092, 174511,
    124185, 182458, 72181, 172170, 176027, 168295, 168360, 168369, 182476, 84859, 182485, 182499,
    7761, 182516, 182529, 182556, 150414, 135721, 164154, 174684, 49174, 182574, 160374, 182579,
    182603, 163053, 135771, 19470, 174793, 182623, 53769, 134463, 164186, 182638, 168960, 182655,
    174904, 19829, 33144, 125684, 182667, 73468, 153452, 174939, 182677, 160881, 182695, 169234,
    27007, 175010, 128989, 73781, 182709, 182735, 182745, 141898, 182761, 182779, 182794, 182807,
    108076, 182819]
private theorem eq17c0 : m14 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, 4) (1, 1, 0)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [102313, 182841, 182852, 102075, 182865, 182885, 74631, 175199, 175208, 182898, 109133, 182927,
    169662, 169697, 182941, 175264, 182946, 144116, 182975, 182991, 175368, 169939]
private theorem eq17c450 : m17c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, 4) (1, 1, 0)
  c17c450 = m17 := by decide +kernel
private theorem eq17 : m14 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, 4) (1, 1, 0)
  (c17c0 ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [28, 45, 9, 22256, 9103, 31000, 169967, 63130, 134, 129951, 214, 127028, 652, 170017, 22499,
    306, 164315, 54565, 127164, 175643, 52745, 52921, 119954, 10699, 183003, 1587, 183012, 10360,
    164583, 10790, 263, 120244, 120637, 38493, 1457, 164492, 936, 183036, 421, 51683, 120605,
    103990, 54038, 23589, 1423, 1237, 11002, 744, 165222, 131917, 39245, 183044, 42689, 173553,
    128574, 164753, 55708, 104444, 22895, 159017, 27882, 22836, 111553, 54058, 76420, 1487, 10212,
    163086, 38943, 10064, 104412, 85536, 170427, 1796, 166098, 183062, 77321, 24435, 145811,
    165419, 3784, 166308, 112724, 171420, 4018, 12698, 29208, 123053, 133769, 13759, 173889,
    165899, 15050, 39653, 15110, 40547, 77063, 128654, 67518, 166679, 183083, 167161, 174117,
    139630, 167344, 174382, 17923, 183098, 146614, 124353, 168419, 168436, 72566, 183109, 168853,
    183128, 169222, 136422]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [9, 45, 27432, 9160, 164251, 144236, 134, 31000, 214, 22824, 127023, 22499, 127028, 75739,
    54565, 154039, 9201, 164315, 127108, 158972, 170017, 164226, 119889, 127164, 22992, 306,
    183149, 103439, 130019, 183165, 119846, 35511, 33577, 120098, 120637, 38493, 183176, 52745,
    52921, 119954, 87365, 23589, 1457, 76420, 10710, 120375, 120240, 1539, 51683, 54038, 27882,
    23666, 76210, 121012, 2093, 90136, 129452, 120605, 1227, 10462, 1487, 10041, 83548, 183189,
    64320, 34307, 183213, 170427, 24352, 120820, 165379, 103562, 40441, 134633, 183231, 183044,
    138405, 30985, 183244, 159017, 120326, 10024, 22836, 80786, 1267, 10212, 163072, 38935, 845,
    748, 2208, 11534, 78070, 183252, 77321, 183278, 25282, 137383, 122029, 136246, 183281, 164060,
    183309, 3784, 128413, 91094, 183316, 183332, 135044, 121685, 57472, 171420, 49990, 4694,
    12698, 129678, 29208, 24664, 133769, 128574, 13759, 165899, 15050, 175869, 39653, 15110,
    103002, 89898, 58635, 14100, 128654, 24202, 160765, 159750, 183351, 183368, 167038, 139630,
    174382, 183383, 157345, 183404, 183410, 124023, 17923, 45928, 133904, 146614, 124353, 153725,
    183426, 136354, 152464, 135676, 18665, 183450, 183459, 183476, 183501, 183109, 133174, 134771,
    183128, 136422, 125969]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [28, 22256, 27432, 63130, 164251, 129951, 102337, 127023, 52745, 54920, 9261, 172721, 164282,
    163389, 127164, 306, 136888, 154039, 111845, 163226, 55200, 164226, 63228, 52921, 170088,
    164315, 82214, 76202, 9520, 27800, 146375, 170041, 129895, 51683, 101394, 10790, 127108, 9487,
    117795, 120052, 1587, 173073, 782, 175643, 120244, 87365, 76210, 10360, 120375, 64667, 183509,
    170218, 1539, 55708, 55912, 104488, 127996, 131133, 1457, 30094, 164539, 170325, 159140,
    165379, 58586, 111941, 80495, 10025, 183527, 80786, 54058, 10466, 76420, 85536, 89378, 154069,
    93613, 166098, 39245, 183231, 127784, 183551, 41755, 165535, 165602, 183332, 3976, 171420,
    4694, 173553, 170792, 128574, 90329, 170865, 183567, 161337, 164753, 160485, 111961, 1227,
    175457, 1237, 170496, 163072, 104554, 76251, 183012, 171101, 120928, 50462, 183573, 183589,
    183609, 173481, 183626, 128161, 166782, 183645, 90247, 91095, 112724, 58946, 165707, 156308,
    171469, 165755, 42688, 24664, 88551, 156331, 41881, 165803, 25795, 183659, 183668, 170900,
    166485, 166520, 152089, 171691, 165899, 90338, 171722, 175869, 183690, 15110, 165099, 40547,
    103002, 77063, 89898, 167038, 174248, 175953, 160019, 174382, 183706, 140493, 124022, 183724,
    176036, 174618, 150258, 168419, 168436, 163960, 169005, 174895, 169039, 183740, 169174,
    169222, 176121, 183751, 183760, 183778, 183800, 183818, 82002, 176267]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [45, 27432, 63130, 127023, 31000, 129951, 214, 119854, 127028, 22992, 127108, 130019, 154039,
    134876, 136888, 158972, 164226, 120149, 163226, 27720, 76813, 119954, 134820, 76202, 55200,
    129895, 1457, 99639, 120414, 183527, 10462, 10790, 51683, 63956, 120214, 782, 85528, 120098,
    1539, 120637, 38493, 87365, 175457, 76420, 55648, 64207, 104554, 76251, 173073, 10593, 134900,
    83167, 117795, 120244, 160485, 80495, 129452, 76210, 10025, 170496, 160522, 164548, 10360,
    120375, 40465, 183827, 183841, 170325, 159140, 121012, 58586, 83112, 76763, 120605, 1227,
    10466, 63968, 83548, 183864, 34307, 35590, 11534, 28878, 120896, 77321, 39245, 134633, 183624,
    165535, 183875, 138405, 183898, 128222, 136246, 90136, 159135, 183332, 3976, 173553, 24664,
    130106, 30985, 55912, 159017, 27882, 80786, 54058, 163072, 28757, 31627, 845, 85536, 83610,
    154069, 23745, 170445, 156082, 98572, 77376, 152049, 48429, 38978, 127784, 112149, 41755,
    38685, 65583, 166782, 105135, 135035, 122116, 164060, 122166, 155112, 159493, 90247, 91094,
    121671, 49990, 171469, 78412, 12698, 42689, 129678, 133769, 122465, 147419, 128574, 13759,
    175869, 39653, 103002, 77063, 89898, 77848, 128654, 24235, 84045, 183911, 183920, 167038,
    183944, 183965, 183982, 183996, 167344, 149399, 183383, 184012, 157345, 135410, 59357, 184017,
    143597, 184046, 71809, 183410, 124022, 133904, 176036, 150258, 168419, 153725, 183426, 152464,
    184057, 184071, 183501, 184095, 125328, 158655, 133174, 134771, 169222, 184098, 125969, 39996,
    20946, 184115, 53897, 85227, 176267]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [45, 27449, 27432, 90907, 22274, 90919, 9124, 127023, 54872, 119854, 31000, 91406, 129399,
    30985, 119889, 85299, 127028, 214, 40929, 38275, 91488, 129927, 164324, 22992, 75522, 27611,
    75985, 129951, 22451, 33840, 23102, 119827, 54565, 83145, 127108, 89202, 158972, 55177,
    136608, 129895, 154039, 131697, 85528, 136164, 184135, 134876, 119971, 130019, 27720, 555,
    120149, 120083, 134820, 127281, 119954, 127301, 75927, 120098, 155461, 120214, 83112, 33833,
    83167, 10547, 91670, 100947, 83458, 55584, 80495, 120414, 183176, 35621, 64112, 89099, 31491,
    76763, 10024, 56677, 91072, 40465, 40428, 1369, 129452, 38493, 23818, 63956, 10462, 10466,
    1074, 10862, 134942, 136896, 129471, 23121, 28757, 85536, 155524, 23527, 34307, 183827, 80432,
    129604, 35356, 120637, 120605, 159017, 120326, 1227, 76259, 845, 38154, 120896, 98572, 134993,
    136930, 135035, 120240, 41095, 1025, 23666, 76210, 120623, 76420, 127464, 31597, 83548, 31625,
    64320, 120485, 10593, 31674, 181396, 10824, 183841, 25093, 159075, 155219, 184147, 156082,
    159153, 155573, 137425, 166065, 53318, 77321, 120820, 103562, 121942, 127784, 121967, 121535,
    11926, 85625, 183875, 130048, 131990, 184164, 122116, 25596, 78412, 121755, 129678, 130138,
    14100, 159333, 55730, 120435, 27882, 76799, 109717, 136918, 2148, 10321, 35590, 83610, 170249,
    89444, 159136, 23745, 104599, 11534, 12069, 53078, 56739, 184185, 120651, 65850, 85950, 50462,
    121012, 159413, 134633, 127495, 38978, 112149, 172885, 184201, 92247, 39343, 127826, 65583,
    121987, 181525, 56644, 65588, 156097, 128222, 136246, 135158, 58096, 14346, 155946, 184209,
    144022, 183332, 138872, 135044, 42663, 39561, 12698, 136273, 24673, 121767, 122465, 130106,
    32056, 137022, 133816, 39653, 58586, 160685, 133833, 132176, 134580, 76605, 120575, 38508,
    120475, 24308, 154229, 164867, 24352, 34382, 121923, 128007, 166706, 25225, 173200, 48429,
    40352, 34965, 135088, 128137, 184237, 121463, 33930, 121979, 121124, 128161, 66020, 122029,
    102694, 13144, 15169, 181695, 58739, 90136, 136263, 159135, 159466, 84188, 31960, 155112,
    40519, 160648, 103616, 3732, 66885, 68549, 184243, 128427, 121685, 184262, 49643, 84278,
    122370, 156308, 171469, 129655, 166398, 68761, 122416, 42689, 133769, 128538, 147419, 129549,
    128574, 13759, 175869, 122807, 53006, 159307, 89902, 24989, 58635, 129701, 128654, 24202,
    121917, 24235, 84045, 14147, 77122, 77144, 25058, 184280, 160737, 160765, 159750, 184293,
    183920, 15690, 159862, 184307, 183944, 184326, 184350, 183083, 184364, 148875, 184378, 184398,
    175934, 139630, 184415, 16491, 184431, 160077, 160080, 174382, 183383, 160106, 184012, 135396,
    157345, 135410, 184017, 183404, 123849, 123936, 123972, 146222, 71809, 124023, 182424, 133904,
    124344, 160256, 124353, 145211, 184439, 182499, 183426, 152495, 18624, 184460, 135676, 140989,
    135721, 183476, 183501, 184469, 160374, 125328, 135771, 19439, 125460, 133067, 182623, 158655,
    133172, 158752, 134771, 125969, 125993, 20190, 158801, 126138, 184491, 136459, 141902, 182761,
    136497, 129815, 39996, 126252, 143873, 184506, 20946, 108416, 182852, 182865, 34120, 184513,
    74631, 184115, 136529, 126511, 129159, 184528, 126567, 184554, 137091, 135962, 129184, 126671,
    136545, 133447, 53897, 133474, 136076, 136109, 126899, 126934, 182991, 184563, 85294]
private theorem eq22 : m14 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -3, 4) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [9, 9160, 144236, 9409, 134, 333, 22544, 52745, 75739, 9201, 33577, 158895, 103439, 63650,
    136186, 35511, 86281, 22824, 104144, 22665, 54038, 164614, 33869, 64423, 181328, 183244,
    40308, 184586, 91651, 24284, 76470, 184596, 181316, 127318, 76202, 63784, 120416, 1457, 38761,
    184617, 748, 43159, 146593, 24664, 54624, 1539, 1661, 38704, 120542, 23833, 23344, 164679,
    23862, 1277, 181359, 165156, 164802, 184632, 170427, 120868, 92786, 138405, 13219, 173579,
    66989, 181843, 30294, 127345, 23852, 183527, 1487, 10212, 10282, 38935, 10041, 184649, 64089,
    64098, 181461, 1703, 65062, 161271, 2208, 184665, 159101, 81145, 184680, 183252, 164916,
    181442, 92881, 112548, 25470, 25543, 58246, 183309, 3784, 181779, 165723, 52853, 29208, 42769,
    136328, 174015, 14065, 132194, 82711, 105846, 94131, 184700, 183351, 26029, 184714, 184734,
    184736, 167038, 184753, 184768, 90716, 123393, 182270, 184785, 130155, 45928, 39886, 136354,
    19470, 134463, 183128, 169208, 136422, 160881]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [38259, 40772, 22340, 127120, 9409, 40294, 134, 27781, 22859, 136149, 184806, 35511, 22544,
    184819, 63650, 120119, 136186, 31650, 9201, 22665, 54038, 127373, 64423, 40308, 1661, 85906,
    119931, 127314, 134920, 38761, 10302, 43159, 92786, 121187, 38297, 54624, 1147, 129567, 51062,
    1277, 120186, 120868, 127805, 127842, 102663, 13604, 52853, 68155, 39111, 105846, 80250, 9457,
    127345, 120542, 24284, 23833, 10270, 164679, 80427, 38736, 63968, 173189, 10061, 129499,
    83756, 86365, 12148, 100383, 164916, 65861, 38647, 133673, 121229, 92881, 13219, 128244,
    32010, 122281, 29208, 14832, 136328, 15094, 89878, 122835, 128689, 128719, 128800, 124010,
    7145, 130155, 45928, 39886, 136354, 136404, 125405, 134757, 19470, 125445, 130176, 136422,
    34726, 136527, 184834, 33462, 126786, 40221, 21970]
private theorem eq24 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [40772, 30945, 136149, 75666, 169989, 184806, 158895, 573, 136888, 86281, 184863, 9457, 160485,
    87365, 160522, 184866, 86855, 85906, 86680, 64423, 181359, 181328, 134920, 91651, 164679,
    175457, 63968, 76202, 117795, 183527, 76251, 184894, 782, 173579, 66989, 99639, 127318,
    129567, 63784, 80786, 81060, 76470, 86916, 165156, 164806, 147025, 170575, 4383, 120868,
    102663, 130070, 52853, 173553, 136295, 68155, 77063, 181843, 30294, 1539, 23852, 80427,
    173189, 170308, 64089, 55532, 85579, 1703, 161271, 155607, 2242, 184898, 81145, 118032, 78072,
    165018, 92786, 181514, 56582, 136996, 184913, 37383, 92881, 163557, 135168, 184937, 58246,
    181592, 110108, 39046, 13510, 181779, 89794, 114639, 105524, 68720, 111308, 173273, 42768,
    166935, 136328, 166638, 174015, 77804, 14065, 136666, 94131, 123325, 129724, 184949, 184736,
    167038, 183965, 69955, 182020, 157150, 160044, 32847, 182270, 59357, 128800, 135536, 130155,
    79415, 184057, 164154, 134463, 135814, 174939, 160881, 184968, 182709, 151313, 184988, 85227,
    184997]
private theorem eq25 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [75395, 22325, 40772, 9409, 136149, 63109, 75666, 90949, 184806, 22500, 33577, 28338, 158939,
    136888, 9201, 51062, 158891, 120119, 160485, 87365, 85906, 86680, 80250, 184586, 134920,
    91651, 100919, 38761, 160522, 43159, 119931, 76202, 10270, 134946, 66989, 127314, 9457, 23833,
    129567, 63785, 80427, 10061, 120186, 134900, 129499, 86365, 100383, 92786, 129644, 136954,
    102663, 163557, 13219, 121733, 136295, 89878, 122835, 39111, 105846, 99639, 37663, 64274,
    120416, 83579, 76470, 55532, 85579, 156030, 76869, 89715, 159101, 118032, 12148, 78072, 65861,
    77361, 24440, 136996, 121177, 183551, 121229, 135168, 130070, 122173, 184937, 58246, 32010,
    122281, 156195, 14668, 68720, 111308, 68155, 42768, 156348, 121887, 118447, 136664, 94131,
    77907, 129724, 184736, 161379, 157035, 90716, 70608, 123397, 182270, 128689, 59357, 160866,
    128800, 129804, 124010, 135536, 132947, 60153, 79415, 185023, 125165, 125405, 134757, 130176,
    135825, 185036, 34726, 160881, 137104, 126587, 136860, 185045, 85227, 40221, 176287]
private theorem eq26 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [75377, 54781, 82021, 90917, 63130, 127023, 127070, 134809, 164259, 164282, 164226, 164243,
    119846, 63228, 163389, 111524, 63393, 172721, 33840, 365, 34776, 111542, 91488, 172810, 82214,
    169989, 127137, 129873, 54920, 102520, 63466, 111845, 181296, 55216, 185067, 76313, 185084,
    155208, 146375, 170163, 164461, 153252, 185090, 164372, 185111, 63614, 158939, 163226, 175643,
    129895, 136189, 185133, 33676, 175434, 64235, 76470, 185144, 170218, 35667, 185158, 34821,
    55449, 55471, 185176, 64458, 170325, 64654, 76657, 64667, 172829, 183831, 102411, 185191,
    56130, 83735, 104776, 112253, 23660, 55930, 76422, 55844, 56081, 127980, 164750, 104937,
    101394, 75829, 127455, 10466, 2148, 112074, 185214, 10025, 170294, 160535, 1528, 170978,
    91670, 127437, 76337, 82342, 170496, 112093, 109971, 127551, 111961, 109717, 175457, 54058,
    55693, 163072, 164655, 127556, 127399, 30183, 91785, 120557, 89710, 135057, 170992, 111568,
    52990, 129471, 65752, 12104, 137422, 185221, 56281, 185243, 170597, 56749, 184185, 92104,
    56332, 173739, 185262, 90018, 185277, 185291, 173456, 121094, 185302, 129604, 173795, 185313,
    65547, 76984, 185332, 185357, 185360, 173810, 123087, 185390, 90329, 85705, 185403, 78694,
    171669, 77769, 171691, 156522, 68359, 171722, 15562, 185420, 181635, 54631, 185437, 170406,
    185455, 154075, 171025, 66478, 112130, 118016, 185470, 171070, 173354, 102823, 185478, 117978,
    100588, 160625, 185499, 166098, 185512, 170666, 133655, 120671, 166139, 57750, 175654, 2019,
    76704, 134962, 3435, 185525, 185551, 77403, 170711, 162647, 127495, 181514, 183624, 185558,
    11847, 172885, 185573, 185595, 175703, 173509, 38867, 13103, 173835, 35983, 181525, 177245,
    77499, 185606, 185618, 185642, 102452, 15257, 159135, 153196, 77026, 185648, 105292, 185669,
    118197, 185683, 176571, 185703, 4459, 110095, 185712, 93762, 58790, 185738, 185754, 185766,
    185786, 177096, 173290, 156392, 123134, 171619, 166533, 134675, 36110, 171657, 166598, 105795,
    58560, 185792, 175869, 135338, 127935, 185818, 49956, 14111, 93426, 185826, 176729, 99083,
    170955, 118484, 35857, 25093, 1703, 117893, 185848, 185868, 102426, 11514, 171054, 114290,
    170553, 185877, 159183, 1813, 185891, 53275, 89746, 171101, 166124, 173402, 166739, 185916,
    78137, 175683, 173416, 173773, 173200, 185932, 165379, 165434, 87416, 166205, 185943, 136954,
    29112, 25421, 32281, 105965, 156097, 81361, 58723, 135134, 181695, 58759, 135140, 14264,
    185954, 185970, 177286, 98883, 102723, 12651, 185989, 186012, 186021, 115200, 78305, 58208,
    37636, 134253, 186038, 186052, 4499, 135205, 2784, 177315, 118264, 113887, 77635, 77652,
    32477, 67234, 156410, 171589, 165828, 186073, 175478, 170865, 170900, 177141, 175849, 186086,
    165879, 112491, 105788, 133799, 186104, 174015, 128616, 77839, 173667, 186118, 154163, 170575,
    155724, 137450, 166727, 101561, 186129, 77376, 173427, 13049, 166758, 166170, 134984, 56514,
    57004, 109862, 132289, 121615, 186148, 186173, 58049, 111670, 186182, 186201, 186223, 186235,
    128310, 186254, 58290, 176593, 184209, 112477, 186266, 186287, 186294, 112922, 69347, 87725,
    186315, 186330, 186346, 186361, 186380, 186391, 186413, 186419, 186432, 5054, 186458, 160991,
    113119, 186469, 78976, 186480, 186502, 174237, 186522, 186543, 167503, 186549, 172959, 186560,
    186576, 172770, 186606, 186608, 167675, 70483, 186624, 186648, 186660, 186681, 116922, 186694,
    171948, 174358, 186716, 110711, 94856, 161425, 157291, 186722, 5979, 186745, 117050, 70829,
    186767, 79174, 186772, 186796, 186810]
private theorem eq27c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [186825, 178698, 59289, 186847, 186850, 135410, 178747, 182278, 186872, 186882, 186896, 186925,
    186943, 186957, 6283, 186970, 182376, 6342, 178884, 186980, 187003, 187015, 187036, 187044,
    102028, 187068, 187085, 187091, 172084, 187112, 175518, 172128, 18046, 187128, 18090, 174513,
    187137, 18110, 157941, 157957, 187158, 86751, 187171, 95788, 187192, 7343, 168295, 174618,
    187209, 187231, 187247, 187253, 187267, 168407, 187283, 187307, 179170, 187324, 187339, 7817,
    7830, 187350, 174662, 187369, 187388, 103699, 187407, 35104, 187411, 187439, 187444, 60396,
    60418, 187462, 187475, 82968, 72706, 187499, 163902, 187511, 187522, 187543, 187552, 187582,
    187594, 96945, 187613, 187626, 187646, 174877, 172350, 187659, 187678, 187685, 187699, 73468,
    187727, 187736, 187759, 180052, 187761, 125910, 174969, 174976, 187784, 187801, 169222,
    187822, 185036, 47241, 160418, 169268, 47295, 187837, 175010, 176133, 187845, 187863, 187876,
    187899, 97444, 73773, 187919, 187929, 187936, 129014, 187964, 62105, 187979, 187986, 188014,
    126161, 188031, 188035, 188060, 188076, 188082, 188097, 113384, 188117, 188133, 188153,
    142064, 188167, 188188, 188195, 188217, 20618, 188233, 188251, 188271, 188278, 118739, 188293,
    188312, 188335, 173000, 188351, 27308, 172605, 80061, 21803, 80071, 188366, 169646, 173040,
    188372, 176220, 188392, 172648, 188407, 172663, 188427, 188433, 188458, 169738, 188475,
    172685, 176255, 188481, 188498, 188524, 188529, 88327, 22074, 188557, 129357, 188564, 176267,
    173063, 63030, 113739, 188580]
private theorem eq27c450 : m27c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0)
  c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0) (c27c0
  ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [50199, 52902, 22360, 126990, 102337, 50691, 83072, 109541, 91406, 27919, 40799, 113765, 170078,
    54953, 54820, 75684, 75810, 9520, 52704, 127104, 22819, 129951, 98412, 40929, 100768, 54562,
    149, 164324, 170256, 127028, 50897, 37656, 158864, 98445, 233, 9261, 136149, 34892, 385,
    82201, 52755, 170088, 188600, 188612, 129376, 82099, 172715, 169967, 170106, 144837, 170041,
    170123, 109604, 100936, 111514, 173176, 113815, 183149, 55433, 64089, 51073, 188629, 164354,
    109631, 30024, 816, 164505, 170339, 22716, 111860, 176360, 143091, 188649, 11023, 169969,
    102386, 51683, 91798, 100878, 188670, 64441, 51327, 164679, 119733, 103515, 10538, 33564,
    55335, 134588, 54531, 136212, 75889, 98594, 173189, 111124, 55666, 55775, 104412, 164548,
    103478, 53940, 120244, 160485, 120605, 56236, 48390, 155461, 50950, 1165, 99702, 23480, 23924,
    80810, 170194, 91828, 1347, 80405, 101075, 136678, 76605, 1676, 1133, 103990, 63784, 104488,
    86864, 109700, 134146, 127996, 55818, 134942, 56166, 136896, 1607, 188682, 109730, 28443,
    188693, 76821, 170524, 89295, 171135, 92718, 188714, 165477, 65567, 171292, 188730, 87644,
    188750, 160583, 34455, 1330, 31287, 55708, 103906, 55971, 113802, 164705, 76441, 55871,
    170365, 170528, 112329, 188766, 172857, 2397, 56290, 170622, 155732, 11608, 165334, 176495,
    164916, 170687, 42159, 188773, 65908, 188790, 41673, 80700, 153180, 188814, 165419, 170737,
    87232, 143153, 127824, 166248, 166782, 181545, 144982, 112554, 115048, 135016, 105157, 90165,
    58126, 14373, 188824, 88506, 82649, 58287, 171538, 171559, 170809, 39624, 170824, 36461,
    170883, 166485, 170914, 166544, 93321, 156478, 172747, 118427, 156539, 165978, 188837, 49019,
    164753, 159312, 164691, 56115, 104444, 112229, 56205, 159333, 51298, 1587, 127686, 183527,
    160497, 56057, 103457, 38935, 104562, 104499, 54000, 159356, 2180, 155319, 188855, 1748,
    11502, 104815, 170445, 76880, 188872, 93576, 51746, 89650, 160571, 188887, 171105, 53302,
    188896, 101514, 100383, 188912, 1910, 56828, 170462, 172865, 92152, 102887, 56357, 90086,
    171232, 166156, 188934, 188946, 188971, 56439, 147004, 56503, 188990, 165440, 57093, 165519,
    25363, 112284, 166271, 25443, 181452, 112540, 177276, 188995, 189016, 189036, 189053, 92280,
    25543, 189068, 105237, 189081, 189092, 189106, 77556, 57312, 176581, 83858, 189135, 101739,
    163607, 189149, 148294, 189154, 110135, 105414, 114557, 57404, 166468, 115400, 173925, 106585,
    170835, 170854, 171606, 171639, 165842, 165864, 165060, 122719, 132531, 93338, 87359, 147730,
    105696, 105723, 189173, 114882, 165082, 165099, 57590, 59116, 77882, 118148, 58663, 4314,
    112501, 57622, 115885, 189192, 156952, 107118, 15853, 118512, 189215, 139328, 177933, 189222,
    189240, 189261, 107182, 189271, 189280, 189307, 167388, 189327, 116831, 167561, 189329,
    167606, 167644, 189351, 189361, 189386, 189398, 189409, 189431, 189440, 189463, 189476,
    189488, 59747, 189511, 172107, 189520, 168047, 189545, 189567, 189571, 163865, 163884, 154852,
    189599, 189606, 189628, 189636, 136373, 183450, 189655, 73371, 189666, 189686, 169041, 189701,
    169079, 172394, 189717, 189742, 189754, 189773, 189781, 189806, 180288, 107987, 189821, 99879,
    189835, 189844, 189857, 180469, 189883, 108402, 189891, 109088, 189919, 49354, 109166, 98176,
    80120, 169885, 62955, 175351]
private theorem eq28 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [28, 22256, 40267, 90906, 48205, 63362, 9072, 100627, 30039, 50673, 22430, 100610, 51097, 30945,
    111941, 170058, 9147, 29906, 10583, 73, 248, 1661, 136974, 9366, 164288, 54023, 82137, 23575,
    29944, 94009, 170938, 209, 100804, 101118, 100823, 51023, 31447, 1310, 38430, 1765, 189921,
    30218, 82443, 2668, 51787, 13763, 41944, 111626, 114849, 25831, 42968, 189938, 47181, 169795]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 7, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [28, 22256, 30039, 127102, 9147, 100610, 164315, 164636, 73, 248, 111941, 54872, 164288, 51097,
    153110, 10583, 30945, 170058, 127164, 1661, 209, 101097, 134620, 54023, 23575, 175442, 710,
    100823, 165156, 1765, 189921, 171136, 127750, 56838, 170696, 147119, 2668, 51787, 78212,
    56582, 100054, 161714, 36476, 170938, 25831, 42968, 122779, 181833, 189960, 172932, 189975,
    167433, 167457, 167830, 189995, 190014, 47181, 173029, 169694, 169795, 126954]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 5, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat := [9063]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 7, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [9063]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 5, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33c0 : List Nat :=
  [9147, 170078, 111941, 83072, 91406, 129951, 131581, 22545, 119984, 52704, 233, 40799, 98412,
    127104, 130269, 51073, 40929, 127102, 164324, 30945, 161, 54872, 160456, 119827, 158895,
    158864, 169967, 119975, 9261, 37656, 10790, 75780, 170058, 170088, 144837, 782, 120052,
    170106, 127169, 188629, 172715, 164507, 64423, 181328, 190024, 127301, 55146, 111860, 173122,
    129376, 173107, 75927, 29928, 573, 170041, 170123, 82121, 120293, 29972, 134942, 38595,
    164548, 89378, 111978, 23575, 160485, 816, 76281, 190039, 64089, 11034, 181359, 120605,
    103515, 10085, 176360, 55433, 76605, 104488, 134620, 23924, 155483, 170137, 102212, 120244,
    1347, 31798, 87365, 164679, 120474, 10538, 136212, 155461, 127996, 23886, 173189, 91934,
    104412, 54000, 188649, 134588, 1133, 55954, 100947, 109700, 56677, 170308, 188686, 166065,
    127824, 173587, 48390, 120575, 63784, 134146, 136896, 63812, 103457, 170524, 181396, 183037,
    42069, 11541, 56290, 159211, 136930, 57155, 181545, 176858, 87644, 165803, 161714, 36476,
    59069, 156533, 190056, 161337, 181892, 78803, 164753, 1330, 159341, 55912, 55971, 51138,
    183527, 164705, 1074, 170365, 82372, 190071, 165156, 156039, 137620, 190090, 164817, 92551,
    188855, 37359, 2242, 155622, 12069, 189921, 165252, 166041, 188896, 166706, 57743, 127771,
    165334, 42099, 1910, 190097, 132236, 190114, 56838, 131941, 65908, 121419, 163498, 153180,
    3543, 166187, 56503, 165440, 173789, 136230, 134997, 56582, 87232, 171292, 39002, 88478,
    165547, 175719, 92852, 183898, 190133, 181664, 105135, 144982, 190153, 115049, 161298, 153785,
    163535, 88506, 82649, 147927, 159493, 106091, 130539, 138185, 110135, 67769, 173218, 82684,
    115400, 25795, 78626, 170883, 173964, 170914, 175442, 166544, 156478, 190173, 165082, 84402,
    77061, 190177, 166658, 181863, 77848, 113027, 94131, 127682, 120435, 136918, 160497, 89410,
    164802, 161271, 173340, 155217, 170445, 164867, 89650, 1779, 118032, 165290, 166012, 152037,
    134218, 100383, 127750, 155752, 131923, 120984, 190201, 39245, 165018, 183573, 49932, 121033,
    2722, 190208, 170737, 190236, 165477, 166782, 56644, 135109, 153000, 25443, 37382, 112554,
    159223, 190240, 189053, 92280, 25543, 189068, 105239, 57285, 36240, 190256, 161687, 190281,
    160648, 190292, 189154, 138558, 105414, 114549, 93179, 122603, 171559, 170809, 122633, 171580,
    173933, 170824, 190313, 171606, 190330, 171639, 173613, 122719, 132531, 87359, 147730, 172747,
    154408, 112954, 190347, 24904, 190355, 166638, 90338, 165099, 3143, 118447, 181876, 57590,
    43778, 43043, 118450, 49002, 190375, 163183, 190399, 190412, 190421, 190442, 107182, 190457,
    69542, 189280, 190466, 190487, 172932, 178333, 190510, 167457, 175953, 167561, 174293, 182198,
    160013, 190516, 190543, 190545, 175502, 174332, 171958, 190572, 190585, 190603, 190610, 59201,
    123367, 190628, 190648, 190656, 189409, 182296, 189431, 190675, 190702, 132670, 190713,
    190724, 182349, 59654, 190746, 190757, 190777, 95575, 95622, 168092, 190798, 189995, 190014,
    124335, 190807, 168360, 190820, 168369, 174634, 190835, 168419, 190854, 190871, 179227,
    190882, 190899, 182516, 189599, 124752, 190920, 152525, 190933, 189655, 190955, 168990, 73371,
    190974, 73398, 169079, 190991, 190999, 191022, 158752, 174939, 20112, 169195, 180077, 191030,
    191047, 83061, 169349, 141849, 191065, 191087, 191092, 189754, 191112, 102483, 97546, 133243,
    180288, 191127, 191146, 180351, 189821, 62323, 191158, 191174, 189835, 180525, 191187, 189891,
    109088, 191209, 169596, 173029, 176198, 191227, 169694]
private theorem eq33c0 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 1, 4) (1, 1, 0)
  c33c0 = m33c0 := by decide +kernel
private noncomputable def c33c450 : List Nat :=
  [191234, 175252, 191253, 175309, 133474, 191267, 82002, 80120, 169895, 175351, 176287]
private theorem eq33c450 : m33c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 1, 4) (1, 1, 0)
  c33c450 = m33 := by decide +kernel
private theorem eq33 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 1, 4) (1, 1, 0)
  (c33c0 ++ c33c450) = m33 := (fastChain eq33c0 eq33c450)
private noncomputable def c34 : List Nat :=
  [28, 22256, 52902, 50199, 100768, 102337, 50691, 121, 50897, 54953, 9520, 126990, 113815,
    164315, 30039, 9343, 54820, 83145, 164354, 54023, 191290, 170339, 164636, 149, 22451, 22819,
    75810, 164288, 52755, 30024, 11023, 173176, 170194, 54562, 51683, 164539, 103478, 136149, 209,
    127164, 89295, 102386, 28134, 38430, 2180, 121482, 171538, 30509, 172835, 166485, 49019,
    80405, 31287, 55708, 56115, 101075, 104444, 1676, 103990, 55818, 119733, 56166, 111124,
    164720, 55667, 38943, 170528, 2200, 113842, 172857, 171135, 92718, 164916, 42159, 170462,
    172865, 41673, 51787, 136697, 78212, 56658, 39624, 36461, 170835, 166567, 122779, 40547,
    24182, 57609, 4314, 188837, 167388, 167433, 116737, 161164, 189351, 191308, 189520, 168047,
    191315, 189666, 169039, 169041, 47181, 175295]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 3, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [113815, 100768, 102337, 48205, 109541, 54562, 121, 126990, 33522, 129399, 129927, 102360,
    85299, 75522, 31064, 158856, 164315, 83145, 129865, 9520, 22451, 9487, 30039, 22992, 164288,
    27800, 158972, 183149, 143067, 127241, 63358, 51683, 23251, 191331, 82181, 131051, 23228,
    91798, 99639, 52755, 55200, 76813, 181316, 577, 104444, 130277, 64051, 191290, 89354, 23728,
    10321, 103478, 127164, 36116, 136678, 38508, 1167, 164720, 104554, 55667, 120487, 191351,
    175665, 183659, 164474, 102386, 1369, 55708, 53995, 1227, 38721, 23461, 76128, 76251, 76655,
    155312, 165303, 25164, 166156, 188934, 147305, 41673, 121476, 166271, 92881, 122922, 175616,
    166485, 136328, 4235, 122820, 80405, 1587, 23344, 155277, 76210, 76799, 1237, 55826, 55648,
    64179, 1504, 38943, 127697, 159061, 159030, 165222, 147025, 173366, 166018, 2375, 171135,
    43164, 164916, 3502, 2668, 152001, 56955, 66020, 56658, 181452, 112530, 58003, 15224, 122037,
    177276, 188995, 163513, 145942, 40518, 191372, 191381, 101739, 118215, 176924, 143384, 4537,
    176937, 177331, 39624, 176664, 30509, 172835, 77693, 177444, 122733, 166588, 137022, 165916,
    24182, 57609, 191393, 191421, 177936, 174215, 167453, 191429, 167726, 167770, 174382, 123342,
    129772, 129787, 128735, 182323, 168047, 182458, 191442, 191464, 168452, 191484, 152464,
    183450, 158247, 169039, 169041, 191498, 141715, 191513, 182677, 180287, 191535, 180609,
    191544, 111476, 191557, 175216, 175295, 182946, 191583]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 1, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat := [9063]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 3, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [9063]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 1, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [9063]
private theorem eq38 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [9063]
private theorem eq39 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 1, 4) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [90907, 90919, 127023, 158856, 30945, 134809, 91406, 129951, 85299, 54896, 119931, 136888,
    100689, 40887, 75666, 127108, 158864, 158895, 83145, 119854, 129399, 163, 160456, 119827,
    127151, 33840, 365, 129927, 9487, 119889, 131697, 75780, 35356, 99639, 76202, 117795, 55177,
    134876, 160900, 154039, 136629, 133624, 173122, 23037, 555, 163293, 129914, 136608, 129895,
    143067, 27800, 120052, 86655, 155208, 146375, 158972, 163070, 163226, 29928, 85853, 573,
    55200, 83256, 100753, 181285, 103450, 136674, 76605, 75927, 183527, 163072, 104554, 91934,
    63812, 91651, 55758, 89536, 76799, 175457, 87365, 100947, 41407, 76655, 82342, 76420, 103937,
    64139, 130277, 76470, 161257, 782, 160485, 53995, 120605, 127395, 76210, 63956, 160522, 89354,
    143096, 134900, 159312, 134580, 55648, 64051, 28164, 120214, 55307, 80524, 191584, 10386,
    136207, 109717, 136896, 120293, 30327, 120375, 120390, 89378, 64723, 136972, 55730, 127422,
    91785, 38595, 76251, 11090, 85536, 176343, 30094, 181359, 183827, 86365, 80432, 127464,
    103961, 120168, 155519, 23527, 120522, 176326, 87116, 80495, 135057, 127682, 136918, 86680,
    64661, 113837, 181396, 85405, 160583, 127549, 120575, 131133, 102543, 134620, 170249, 1227,
    127996, 80786, 1167, 159333, 92038, 164026, 164806, 154103, 147025, 185478, 159183, 118032,
    56739, 128024, 78127, 163327, 57750, 103535, 191611, 136930, 121141, 131760, 38721, 1718,
    173340, 2242, 109918, 156077, 176450, 161241, 117933, 42069, 165290, 191622, 121923, 159211,
    166706, 90042, 53318, 120928, 127748, 152758, 2019, 136976, 147305, 134633, 163498, 183624,
    121942, 129604, 128155, 92247, 191639, 57937, 65588, 92852, 160554, 89444, 164867, 191660,
    1779, 53275, 160625, 159187, 120896, 185277, 145381, 1897, 190097, 1969, 175654, 175687,
    121419, 39245, 165018, 159110, 159413, 92786, 191671, 163540, 56488, 56503, 170734, 188990,
    136697, 127784, 191687, 130362, 185573, 105049, 128161, 176419, 57169, 191351, 128222, 191697,
    115049, 189070, 185954, 25596, 58089, 176536, 163464, 185989, 163535, 165578, 132036, 171332,
    105464, 91117, 166868, 191721, 152185, 156308, 78412, 130376, 24673, 144761, 133769, 146021,
    68141, 191733, 176649, 191758, 177096, 171580, 175616, 175817, 175665, 173933, 170865, 191775,
    24847, 122719, 132531, 191782, 59069, 191805, 128616, 191813, 165944, 14121, 43075, 161271,
    155622, 161281, 80861, 185891, 127771, 145537, 191831, 77376, 103562, 131520, 56955, 191847,
    191864, 127495, 136954, 181525, 102695, 77503, 191887, 159223, 163557, 184164, 190240, 191891,
    39363, 164065, 163513, 153785, 181741, 163588, 12651, 181559, 87479, 4459, 78332, 130539,
    160648, 191906, 176593, 185738, 58321, 191920, 66885, 161751, 2850, 118284, 138582, 191949,
    191962, 175753, 89794, 121671, 105476, 184262, 49725, 175784, 58517, 177368, 59008, 191982,
    68761, 121755, 136273, 129678, 111308, 130559, 78508, 122432, 191995, 192011, 66989, 128555,
    115346, 173273, 106475, 42768, 14861, 48851, 122566, 173218, 25795, 192019, 177411, 90329,
    192041, 165817, 166496, 192060, 177444, 122733, 165879, 192065, 58586, 25950, 159284, 77061,
    136666, 94131, 170959, 128685, 159661, 77144, 145602, 165982, 137947, 154069, 192086, 192101,
    138025, 183573, 136996, 192112, 58747, 135011, 192139, 80715, 161298, 192158, 155946, 192166,
    145942, 134253, 184209, 190292, 189154, 176957, 37714, 67769, 103616, 192185, 128436, 67911,
    59000, 159564, 166370, 114639, 152221, 175794, 159250, 171469, 192193, 66165, 39573, 165772,
    138258, 166419, 127673]
private theorem eq40c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1, 0)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [67133, 32056, 156360, 122607, 192208, 161835, 177106, 183659, 171585, 152089, 36110, 175829,
    137022, 175869, 183690, 29398, 103002, 52998, 84402, 89898, 132176, 135353, 118447, 123306,
    77848, 100005, 82711, 4781, 192234, 78803, 163666, 33716, 192242, 192271, 163578, 77026,
    89021, 122197, 192282, 192299, 184937, 163093, 159476, 159493, 58246, 191372, 192308, 192327,
    192344, 192363, 135044, 58939, 114608, 159599, 127888, 67075, 183668, 67289, 14990, 192381,
    154408, 115481, 162566, 163660, 192389, 192410, 160710, 148337, 192419, 192447, 161113,
    192455, 139030, 90485, 192473, 192480, 159807, 192499, 192512, 192542, 177671, 184949, 192548,
    181910, 181924, 192561, 139174, 192579, 15690, 184736, 186380, 186413, 186419, 192600, 192623,
    110468, 192636, 192649, 177984, 190466, 192670, 154529, 192679, 69585, 69658, 107224, 192693,
    192718, 183944, 174092, 171776, 192720, 184334, 192737, 192762, 192783, 192786, 175904,
    184364, 192815, 192830, 160803, 192840, 161379, 159956, 192855, 192875, 155371, 175934,
    162010, 171871, 192894, 192896, 183996, 192927, 174190, 84548, 149015, 192939, 118585, 192954,
    192966, 192980, 192993, 16781, 193021, 193028, 193049, 193066, 167457, 193073, 178375, 100489,
    193089, 193112, 193132, 81685, 193139, 36639, 175953, 193161, 191429, 174293, 182198, 193182,
    186608, 157150, 161164, 160013, 193184, 174332, 163776, 193202, 160050, 160857, 70608, 160094,
    139924, 161425, 90725, 161455, 163814, 70720, 160106, 123342, 184012, 160116, 79172, 178684,
    123367, 193222, 160154, 190648, 79249, 193246, 178698, 186847, 193259, 59317, 135410, 59333,
    178747, 182278, 160187, 129772, 128735, 193265, 182323, 193286, 193309, 193316, 193343,
    193348, 182357, 6317, 193366, 193386, 130621, 193405, 193417, 193430, 193452, 193457, 123770,
    193487, 162968, 193500, 193514, 193525, 59884, 6825, 157560, 157581, 193537, 193552, 59920,
    193582, 193598, 193612, 29539, 95562, 193622, 193636, 160204, 123936, 183706, 193653, 193670,
    174442, 30636, 193690, 193705, 160226, 128876, 124022, 124042, 193715, 161492, 193743, 135592,
    193756, 193768, 193789, 157810, 179015, 193801, 157907, 193811, 193829, 193853, 193862,
    193877, 193899, 191442, 124284, 193915, 193922, 18143, 168245, 193944, 187171, 124331, 174596,
    168360, 190820, 168369, 174618, 150258, 182485, 26669, 193963, 193971, 193997, 135605, 187339,
    18380, 194015, 72526, 194026, 60337, 194047, 194055, 135661, 194065, 18535, 152464, 194083,
    152525, 194105, 135705, 135721, 136397, 60502, 190955, 60516, 158298, 194122, 158409, 158426,
    194129, 61387, 168629, 61415, 49174, 194154, 125183, 194166, 125188, 125212, 194179, 194194,
    194220, 96815, 160374, 160396, 194236, 168783, 8460, 194240, 135739, 135749, 179805, 135771,
    125405, 34681, 168906, 91322, 125520, 73243, 164173, 164186, 194264, 194272, 194299, 194315,
    96973, 125650, 194334, 179894, 194340, 172350, 194366, 133095, 133120, 190991, 97035, 194375,
    194393, 61535, 194411, 134771, 135814, 174939, 194426, 187801, 180077, 185036, 160881, 61807,
    191047, 194434, 194462, 134799, 169325, 163373, 194471, 169349, 143810, 73781, 136459, 187979,
    73879, 188000, 194494, 151160, 182761, 130882, 180288, 107923, 97563, 191127, 20429, 191146,
    180351, 194507, 194515, 62300, 20475, 113376, 191535, 194542, 191174, 188217, 194552, 194571,
    194583, 194602, 194612, 180525, 194633, 117305, 188278, 103357, 194655, 142237, 194669,
    102313, 74364, 182841, 182852, 194683, 194688, 194711, 194732, 194748, 194765, 194774, 194796,
    194806, 172516, 176177, 194818, 184115, 180735, 126511, 137091, 142423, 130231, 74734, 126632]
private theorem eq40c450 : m40c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1,
  0) c40c450 = m40c450 := by decide +kernel
private noncomputable def c40c900 : List Nat :=
  [151725, 126657, 136545, 180982, 194835, 142552, 194857, 194871, 194888, 194911, 194918, 194930,
    194958, 194975, 183760, 175208, 194978, 195003, 195020, 195036, 188366, 142656, 195049,
    181110, 188407, 195069, 195085, 75053, 195102, 182941, 195110, 185045, 195129, 195138, 182946,
    195161, 62879, 183818, 85227, 195170, 129292, 191267, 195185, 144116, 82002, 142912, 188557,
    195207, 129347, 182991, 176267, 195219, 195246, 188580]
private theorem eq40c900 : m40c450 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1,
  0) c40c900 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1, 0)
  ((c40c0 ++ c40c450) ++ c40c900) = m40 := (fastChain (fastChain eq40c0 eq40c450) eq40c900)
private noncomputable def c41c0 : List Nat :=
  [27432, 40266, 82021, 40278, 63109, 63130, 98412, 54872, 121, 9182, 83072, 33522, 164226,
    119862, 40799, 22451, 54920, 169989, 82214, 75522, 152981, 22545, 164324, 130269, 127190,
    91488, 34776, 151909, 51073, 40929, 31064, 127102, 37656, 176288, 181296, 173107, 127301,
    144443, 127169, 170294, 76813, 164461, 129408, 504, 175643, 22950, 22992, 172715, 134068,
    127215, 119975, 164337, 10025, 10790, 55146, 136164, 29972, 163392, 164380, 158912, 127318,
    23228, 170308, 104129, 85528, 170058, 120244, 127564, 164679, 76128, 64235, 175573, 173073,
    10538, 10466, 55667, 188686, 120487, 173150, 10321, 38446, 164753, 41106, 51138, 89410,
    131683, 82181, 195253, 33597, 55912, 109700, 76337, 173189, 134942, 112078, 103457, 195279,
    63968, 56677, 129471, 160497, 188656, 27889, 55449, 55471, 155526, 23575, 146963, 173795,
    23660, 91670, 23886, 52990, 2148, 176352, 64112, 159061, 159136, 11541, 56264, 56290, 170597,
    173200, 133718, 102903, 136230, 121124, 127826, 29112, 123087, 171606, 134146, 160535, 127697,
    173237, 10360, 10371, 155219, 154163, 159153, 12187, 165303, 195293, 57667, 173739, 32238,
    39224, 2658, 195298, 181514, 121094, 11847, 66020, 173810, 166782, 183898, 105965, 153367,
    171475, 121767, 128515, 173587, 85705, 38140, 171619, 173964, 171639, 77693, 152281, 1107,
    1074, 190071, 165156, 1703, 99716, 156039, 155607, 165211, 154229, 170445, 12069, 165268,
    166012, 166065, 195324, 42099, 86388, 185916, 173773, 173427, 3479, 185525, 195332, 38661,
    172885, 195357, 56582, 121534, 111601, 56644, 130048, 156097, 105135, 147818, 102452, 176858,
    148021, 90247, 195369, 54161, 170792, 78534, 4145, 68165, 177042, 195378, 121843, 53228,
    166464, 34016, 156611, 176664, 29264, 172835, 173613, 87359, 147730, 156478, 195402, 190173,
    189170, 175853, 183567, 161337, 127935, 159307, 67456, 82471, 165122, 181892, 127437, 54058,
    159030, 1813, 171101, 195421, 134962, 121033, 153180, 162645, 78212, 57155, 77472, 181695,
    15224, 122054, 195429, 153611, 93025, 147573, 98898, 102723, 153198, 186182, 147927, 195442,
    185712, 105390, 32375, 99690, 176937, 114549, 195465, 128427, 32445, 112742, 128458, 119229,
    195475, 13588, 14744, 58549, 105524, 128500, 161781, 195496, 112837, 166398, 122416, 42688,
    173553, 88550, 128538, 130112, 195516, 106503, 143259, 127918, 177064, 186294, 185388, 190330,
    166535, 89869, 156492, 112922, 186086, 77053, 195529, 172920, 77769, 190347, 181833, 166638,
    90338, 133816, 174015, 133833, 174021, 195538, 173638, 130138, 185420, 99083, 173317, 195556,
    15958, 195570, 178168, 195584, 52218, 178181, 52648, 195608, 148875, 182020, 184398, 178216,
    195622, 116637, 195642, 195659, 195667, 178329, 190510, 186543, 195694, 116780, 186576,
    178460, 190545, 175971, 155397, 182254, 178638, 190585, 186722, 70831, 129738, 130588, 195698,
    195722, 103144, 182270, 182296, 129787, 132670, 182349, 195743, 99287, 135463, 174389, 130655,
    195757, 195760, 130155, 135576, 190777, 72036, 195790, 195807, 187137, 157941, 195818, 84825,
    18125, 145197, 137040, 195830, 176036, 174634, 187283, 168419, 79454, 124492, 18404, 195850,
    136817, 152495, 195857, 187499, 190933, 184057, 164154, 96219, 195884, 124867, 174684, 168649,
    179684, 19326, 26791, 125461, 168919, 174793, 182623, 195890, 176066, 190974, 158680, 174877,
    176091, 19844, 189723, 191498, 195917, 33162, 174969, 174976, 169222, 180100, 61856, 195922,
    182709, 187936, 195937, 195957, 141898, 195981, 180287, 195995, 196003, 196028, 196036, 21029,
    196049, 196075, 21319, 136529, 117469]
private theorem eq41c0 : m40 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, 4) (1, 1, 0)
  c41c0 = m41c0 := by decide +kernel
private noncomputable def c41c450 : List Nat :=
  [180933, 180949, 74747, 196085, 196100, 191557, 196123, 196136, 196153, 173040, 98059, 169694,
    196163, 175239, 175309, 183800, 196181, 126783, 40757, 136081, 182975, 169895]
private theorem eq41c450 : m41c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, 4) (1, 1,
  0) c41c450 = m41 := by decide +kernel
private theorem eq41 : m40 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, 4) (1, 1, 0)
  (c41c0 ++ c41c450) = m41 := (fastChain eq41c0 eq41c450)
private noncomputable def c42 : List Nat :=
  [54781, 75377, 27449, 9147, 164282, 127070, 52704, 126990, 102360, 233, 63228, 164288, 164251,
    127164, 163389, 31123, 127241, 120070, 131051, 577, 111860, 164259, 9261, 102520, 170041,
    30039, 172810, 23211, 63393, 9993, 158950, 153110, 170088, 51683, 101394, 64423, 129877,
    63358, 153125, 111890, 56130, 38783, 181328, 164474, 36116, 155461, 23251, 164507, 145702,
    64089, 11034, 183012, 1369, 56146, 1133, 155277, 111961, 143116, 56032, 175434, 164548, 82255,
    166098, 134997, 4235, 111524, 28062, 28403, 171014, 63784, 23461, 103515, 64179, 38515, 33873,
    159049, 196206, 92074, 185470, 25164, 196222, 43164, 165379, 121476, 181545, 181664, 58759,
    189053, 159135, 196229, 185683, 58345, 39624, 166544, 136328, 181630, 136212, 170992, 55786,
    104488, 164705, 127441, 109643, 55844, 164720, 23290, 183509, 165179, 196248, 190088, 159392,
    170575, 196268, 100383, 196276, 173748, 166156, 152001, 122026, 32281, 37383, 92881, 122037,
    177276, 185642, 92280, 118197, 39414, 40518, 4499, 185786, 177637, 175610, 173290, 78626,
    186073, 143272, 170900, 166485, 165082, 53515, 91138, 68359, 171722, 165916, 177467, 165099,
    39715, 185818, 39131, 24182, 196294, 178353, 196307, 178555, 182233, 29443, 167770, 128793,
    175518, 187132, 190798, 196333, 191464, 168295, 187223, 179275, 196349, 158247, 150460,
    141715, 169195, 182677, 175010, 187845, 188175, 191209, 175216, 133474, 176287]
private theorem eq42 : m41 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [44, 27449, 9147, 126990, 83129, 127070, 9271, 127087, 136149, 75985, 129877, 119954, 158989,
    120070, 127241, 129437, 164259, 80297, 134820, 131051, 23852, 130019, 120149, 23211, 158950,
    577, 56032, 49590, 171014, 129567, 64207, 64423, 101394, 10197, 127383, 38783, 33833, 120083,
    36116, 129452, 89324, 56146, 1057, 10462, 109643, 23461, 164720, 23290, 120277, 64320, 181328,
    31118, 111890, 120637, 136212, 28062, 155461, 63785, 23251, 164705, 196352, 164594, 91072,
    164548, 145702, 64089, 129979, 170325, 155733, 134997, 4235, 30985, 127980, 23818, 55786,
    64179, 10225, 31597, 86855, 85906, 196377, 165177, 185470, 184898, 25164, 133640, 4383,
    128097, 24440, 65583, 32281, 181664, 135035, 196229, 58345, 39561, 159279, 161319, 173579,
    148148, 128574, 83112, 134920, 1369, 28403, 80427, 127441, 103515, 81060, 31627, 33873, 83610,
    55532, 159049, 117892, 89715, 92074, 89484, 11534, 170575, 98572, 24385, 145856, 48429, 76720,
    121476, 171292, 121987, 128191, 92881, 34987, 25517, 177276, 100039, 135168, 127864, 159135,
    137850, 66750, 39414, 40519, 128326, 131433, 135252, 110254, 145573, 130106, 129549, 156343,
    53515, 90388, 165916, 24937, 39131, 24182, 159647, 32140, 77130, 178002, 69955, 90653, 32778,
    103080, 167770, 157345, 123438, 196398, 196412, 144812, 196419, 146193, 196438, 182424,
    133904, 168295, 196451, 124375, 124386, 196479, 18624, 158247, 196483, 153228, 125328, 179821,
    8620, 135795, 196496, 141715, 182677, 125969, 175010, 196527, 180253, 188097, 188175, 180505,
    196540, 196550, 196561, 142934, 196582]
private theorem eq43 : m41 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -3, 8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [54781, 44, 38264, 75377, 63102, 83129, 170078, 9147, 54839, 127070, 9271, 136149, 188592,
    55277, 54562, 31123, 163389, 22500, 172810, 164474, 102360, 102520, 130019, 196602, 64458,
    56130, 185158, 64089, 64423, 183509, 54966, 129452, 89324, 155461, 56032, 55433, 185133,
    173261, 55076, 54631, 76548, 103495, 127980, 101394, 55998, 55844, 64683, 55385, 25164,
    196613, 161644, 175703, 92880, 181664, 159135, 134920, 75886, 112253, 1133, 170992, 75829,
    111568, 80427, 127455, 56014, 63989, 23461, 103515, 63793, 112093, 89710, 33873, 143122,
    170666, 77314, 165379, 24440, 196631, 188714, 56629, 156572, 81369, 58003, 34987, 189053,
    127864, 190256, 66750, 186021, 118197, 58265, 91138, 68359, 90388, 68395, 185818, 24182,
    14111, 159647, 186118, 186772, 196644, 168295, 161511, 196665, 72706, 196683, 158752, 134535,
    175010, 187845, 20231, 191092, 137087, 188097, 196698, 188312, 176287]
private theorem eq44 : m41 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -1, 8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [38264, 44, 27449, 63145, 164282, 155149, 54839, 83129, 9271, 75817, 126990, 54562, 136149,
    22730, 22500, 120070, 63168, 129877, 172810, 188592, 129437, 164259, 129376, 163389, 31123,
    75985, 170156, 119954, 53982, 196716, 127079, 86774, 27576, 120083, 129452, 89324, 196729,
    102360, 102520, 130019, 76548, 36116, 23461, 56032, 145702, 64439, 103495, 56146, 101394,
    155457, 76611, 80427, 23251, 155733, 56332, 39561, 127980, 120637, 55786, 56014, 64207, 63832,
    31597, 85906, 10593, 196740, 155573, 166098, 196222, 196613, 91032, 133640, 54091, 77361,
    188714, 196764, 148148, 83112, 196781, 134920, 28403, 63785, 75829, 120615, 127441, 55826,
    63989, 89702, 55532, 55389, 78099, 146950, 25223, 196789, 196815, 24440, 57073, 65583, 32281,
    128191, 81369, 34987, 58759, 100039, 189053, 127864, 159135, 66750, 196821, 196229, 147916,
    40519, 58265, 2785, 155332, 135221, 196844, 161319, 156332, 129549, 196848, 53515, 68359,
    90388, 165916, 68395, 185818, 39131, 159647, 77099, 4298, 67509, 196866, 196644, 196412,
    196885, 161459, 144812, 196419, 71768, 160221, 146193, 172059, 133904, 161511, 196665, 124375,
    124386, 72706, 158246, 196483, 125328, 196909, 158752, 134535, 97273, 125969, 137087, 188175,
    129159, 136860, 196918, 196937, 176287, 196582]
private theorem eq45 : m41 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -3, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [44, 27432, 27449, 40266, 75395, 40278, 63109, 126990, 121, 127087, 83129, 40799, 119862, 83112,
    129376, 33522, 136149, 9271, 40929, 89202, 91488, 127190, 169989, 75985, 22451, 80250, 22992,
    127070, 75522, 51073, 76095, 119810, 22500, 31064, 38275, 129877, 504, 160465, 158950, 129437,
    120070, 33833, 129408, 196950, 127301, 158989, 127314, 119954, 80297, 55146, 120149, 120098,
    134820, 158912, 130019, 22950, 136164, 120083, 120244, 127383, 30985, 85528, 31118, 41095,
    64274, 51138, 31491, 28062, 1025, 129567, 83458, 10321, 38154, 86916, 196729, 23818, 63785,
    2148, 11069, 91072, 40465, 76763, 89324, 120637, 55912, 10197, 134942, 129471, 160497, 64179,
    64207, 64511, 55667, 76128, 81060, 164594, 27889, 85906, 120485, 76486, 33873, 159061, 33597,
    134920, 129452, 127980, 55786, 120615, 23266, 89099, 55532, 159136, 154163, 128097, 48429,
    130106, 55584, 155457, 91670, 120334, 76611, 23251, 23461, 31597, 83548, 127705, 64377,
    196352, 173237, 83579, 64320, 10593, 155524, 83608, 137598, 156030, 159049, 156039, 65127,
    184898, 159153, 33912, 155573, 54091, 120820, 173200, 147120, 24440, 102903, 134946, 78212,
    196962, 127826, 121987, 130048, 128191, 147818, 25517, 176997, 121767, 145573, 78573, 159307,
    67509, 1107, 127556, 109700, 134146, 80427, 23886, 56677, 160535, 31627, 176360, 86855, 64112,
    165156, 117892, 159030, 89715, 155219, 89966, 196984, 41494, 11534, 156082, 11541, 165268,
    1813, 12187, 155733, 100383, 34399, 133640, 135076, 2658, 165000, 151978, 76720, 134993,
    38661, 114246, 65583, 66020, 102663, 131990, 77472, 128192, 34987, 90136, 92902, 135168,
    135035, 32313, 196229, 135221, 138169, 166848, 155351, 122416, 159279, 161319, 136295, 68155,
    4145, 121851, 133816, 136764, 90388, 4235, 127935, 133833, 132609, 131726, 23660, 127429,
    89341, 134650, 85579, 159368, 159377, 137638, 197004, 159392, 154229, 156058, 12069, 78072,
    98572, 166065, 86388, 90977, 85935, 77361, 173427, 132242, 133718, 77413, 121124, 173810,
    156097, 92880, 181695, 15224, 122037, 177276, 122054, 127864, 153611, 159135, 164060, 137850,
    66750, 159466, 197010, 15364, 155332, 176903, 32375, 99690, 156195, 83897, 131433, 91094,
    128427, 32445, 130089, 13588, 54161, 58549, 4674, 39561, 135302, 68720, 166398, 30489, 156332,
    53191, 128574, 165916, 138326, 77804, 102575, 39135, 130138, 159647, 77099, 4298, 164084,
    24217, 24227, 77907, 129724, 32140, 77130, 67586, 160722, 159707, 197035, 156742, 197041,
    159750, 160768, 156782, 159777, 156878, 160784, 159862, 197056, 85737, 178002, 15958, 154544,
    197083, 110545, 195584, 178181, 69955, 148879, 157035, 184378, 160826, 160832, 178216, 164118,
    90653, 154653, 103080, 160019, 160044, 157250, 160077, 139959, 197090, 178638, 32847, 129738,
    70894, 157345, 182270, 160170, 157365, 123438, 196412, 196885, 135463, 197108, 196419, 197133,
    160221, 146222, 71809, 135576, 149996, 133904, 124344, 124353, 124373, 124386, 72495, 124464,
    154853, 136817, 136840, 152495, 18624, 184057, 158246, 134037, 125328, 179821, 135795, 196496,
    196909, 158752, 135825, 125969, 125993, 145338, 195922, 197142, 184491, 182735, 141898,
    137087, 180287, 74042, 197166, 197170, 180487, 180505, 197199, 196698, 180605, 129159, 197204,
    137104, 136860, 197225, 196561, 74747, 133447, 197246, 136076, 136081, 176287, 196582, 136139]
private theorem eq46 : m40 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -3, 4) (1, 1, 0) c46
  = m46 := by decide +kernel
private noncomputable def c47 : List Nat :=
  [22325, 83072, 127028, 22643, 164324, 197255, 127102, 23228, 127241, 34776, 184894, 63328,
    36116, 136212, 173150, 173073, 34307, 35337, 10790, 35590, 129979, 197267, 41106, 159017,
    170294, 164720, 10225, 23211, 111890, 171014, 23290, 38783, 184863, 183898, 13196, 119975,
    49590, 28403, 10025, 120414, 28757, 35621, 23575, 53078, 28878, 153317, 173799, 172885,
    137552, 166782, 181664, 102452, 135158, 14346, 159607, 195538, 24182, 82471, 56146, 27882,
    76813, 173189, 170308, 845, 10360, 160597, 1703, 165211, 197280, 173739, 42099, 25225, 121094,
    136230, 56582, 33930, 57155, 111601, 183875, 29112, 105965, 15169, 93025, 176856, 186182,
    89783, 66823, 195442, 39027, 105390, 114549, 3751, 177528, 195369, 119229, 128500, 42688,
    88550, 122465, 166638, 161337, 174015, 67456, 24989, 43778, 135371, 131884, 121917, 197309,
    139248, 182020, 32778, 197316, 132670, 130155, 182424, 137040, 160247, 174634, 197337, 160273,
    164154, 161521, 8620, 182623, 27030, 182709, 188175, 196540, 20946, 180996, 181009, 126783,
    136109, 85294]
private theorem eq47 : m46 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -5, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R00.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo6R00PosZ_c48` for the quad geo6r00pos z case. -/
noncomputable def quadGeo6R00PosZ_c48 : List Nat :=
  [22274, 40772, 22325, 63296, 127028, 9124, 22643, 197255, 40308, 54565, 27576, 37859, 127226,
    63168, 127241, 100919, 127098, 134598, 36116, 136212, 34307, 35337, 27611, 41106, 197355,
    159017, 51062, 89560, 129979, 93606, 119946, 23211, 64031, 159075, 13196, 119971, 63328,
    76776, 27882, 10024, 120414, 63852, 34908, 120277, 120186, 129499, 159101, 53078, 160571,
    42099, 50462, 136724, 135158, 128500, 67010, 89878, 132194, 39111, 114983, 49590, 88734,
    10547, 155281, 845, 31674, 23575, 160597, 196206, 155640, 155692, 24352, 12148, 77321, 25225,
    65861, 38978, 24036, 121967, 33930, 129644, 111601, 105965, 15169, 93025, 14346, 122173, 3751,
    177528, 83947, 156248, 122370, 42637, 159607, 122465, 156348, 113006, 156014, 43778, 135369,
    121917, 25058, 160737, 156714, 160765, 32778, 90716, 178596, 174382, 160132, 123388, 128689,
    132716, 197374, 86167, 137040, 168349, 160256, 135627, 135645, 160273, 137059, 161521, 158580,
    8620, 130176, 182623, 160418, 8904, 27030, 126138, 136482, 181009, 40221, 22049]
private theorem eq48 : m46 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -7, 8) (1, 1, 0) quadGeo6R00PosZ_c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [38264, 63145, 155149, 63296, 54839, 34892, 22545, 102360, 22730, 63168, 27576, 127102, 53982,
    9907, 161227, 86774, 34776, 75817, 75704, 104129, 103495, 173073, 10790, 85564, 185191, 90949,
    196781, 77181, 41106, 197355, 175573, 197381, 23575, 23211, 119975, 155281, 10025, 89560,
    56032, 197400, 55389, 93606, 127728, 32281, 76776, 89521, 154159, 56146, 56236, 103985, 51127,
    170294, 76337, 55836, 173150, 153317, 42099, 197417, 188714, 173795, 172885, 183898, 13196,
    148148, 67010, 195538, 82471, 160928, 171014, 76813, 56014, 63989, 63832, 64043, 89702,
    197432, 10360, 10371, 170597, 196789, 136230, 57073, 11847, 195332, 56582, 197448, 129644,
    29112, 197465, 81369, 185626, 102452, 93024, 58265, 195442, 3751, 196844, 112837, 78431,
    42688, 171475, 78534, 166638, 161337, 30550, 122835, 67456, 43778, 114983, 70831, 132670,
    161459, 137040, 161511, 196665, 187209, 164154, 158576, 182623, 197472, 97273, 90895, 197489,
    188175, 197504, 197533, 80028, 196918, 197547, 197567, 181009, 40221]
private theorem eq49 : m46 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -5, 8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 20 30 m49 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [2, 22325, 75445, 153137, 63296, 90935, 54839, 80340, 75850, 127028, 197255, 86774, 22545,
    197570, 9907, 134598, 10675, 161227, 63168, 75704, 103495, 161052, 10790, 90949, 56236, 34307,
    119946, 119971, 159017, 89560, 28783, 146882, 93606, 42099, 89224, 55722, 103985, 100919,
    120414, 55836, 129499, 137980, 161059, 53078, 153317, 66645, 102452, 14346, 89878, 114983,
    63328, 27611, 76776, 77181, 154159, 160928, 27882, 170294, 64031, 170308, 10225, 89569, 63852,
    34908, 31821, 120186, 89462, 147048, 155692, 12148, 170597, 65861, 50462, 81369, 67697, 83947,
    156248, 42688, 67010, 148181, 68327, 161337, 132194, 39111, 197587, 161406, 157155, 90716,
    70531, 84599, 70831, 134340, 160132, 123388, 128689, 161459, 161477, 86167, 161511, 135627,
    60456, 164154, 161521, 152606, 130176, 97273, 90895]
private theorem eq50 : m46 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -7, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [9063]
private theorem eq51 : m40 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -1, 4) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [9063]
private theorem eq52 : m40 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -3, 4) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,3,4) (1,1,0) R00.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,1,4) (1,1,0) R00.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,7,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,5,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,7,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,5,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,3,4) (1,1,0) R00.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,3,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,1,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,3,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,1,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,1,4) (1,1,0) R00.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-1,4) (1,1,0) R00.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-3,4) (1,1,0) R00.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done18 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-1,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-3,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-1,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-3,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-1,4) (1,1,0) R00.union m14 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-5,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-7,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-5,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-7,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-3,4) (1,1,0) R00.union m14 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,7,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,5,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,7,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,5,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,3,4) (1,1,0) R00.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,3,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,1,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,3,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,1,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,1,4) (1,1,0) R00.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done38 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,3,4) (1,1,0) R00.union m27 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,1,4) (1,1,0) R00.union m27 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done27 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done39
private theorem done42 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-1,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-3,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-1,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-3,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done41 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-1,4) (1,1,0) R00.union m40 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq41 done42 done43
    done44 done45
private theorem done47 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-5,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-7,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-5,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-7,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done46 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-3,4) (1,1,0) R00.union m40 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq46 done47 done48
    done49 done50
private theorem done51 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-1,4) (1,1,0) R00.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-3,4) (1,1,0) R00.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done40 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done46
    done51 done52
private theorem done0 : Certified 19 29 dirs19 dirs29 (0,1,3) (0,0,1) (1,1,0) R00.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done40

theorem complete : Certified 19 29 dirs19 dirs29 (0,1,3) (0,0,1) (1,1,0) R00.union 0 :=
  done0

end Sun273568.Quad.Geo6.R00.PosZ
