/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R00Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R00.PosZ
/-- Packed bitset 0 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask0 : Nat := sunMask% [
  "37f7ff46c7ff44cffff0ffff00c3ff13d3ff19d3ffffffff21d3ff3be3ff10c3fff1dbff08c7ff80c3ffff",
  "ffff13f3ffffffff44c7ff19f7ffdfdfff0f8fff54dfff008ffff393ffffffff5082ff0092ff1ca2ff1082",
  "ffffffff2087ffffffff08a6ff13b3ff76f6ff45c6ff73ffffefdefffffffff99g15/4adeff4096ff40b7f",
  "f5997ff5096ff7997ff4097g14/77b7ff5cf6ff44d6fff3f7ffffc6fffa8ffffb9ffff393fffb9bfffec2f",
  "ffa82fff292fffa8afff292ffff93fff283fff292fffb9ffff3b3fff6f6fff7f6fffffffffec6ff008fff0",
  "09fff1f9fff33b3ff08c2ffc093ff0096ff9882ff9082fff193ff45c7ffffffff44c6ff13b3ff76f6g14/6",
  "fe6ffafafff6fffff2fa2ff3fb3ff2fe6ff6fa2ffbff3ff7fb2ffbfb2ff3ff3ff3fafffffffff2fa6ff3fb",
  "3ff7ff7ffefeeff11f7ff46c6ff008fff889fff4082ff13b3ff19d3ff5082ff0092ff1f82fffffffff193f",
  "f20f3ff8082fff197ff13b3ff54f6ff44c6fffffffff7d7ffffffff57dfff11f3ff9b9bff99fbff51f3ff7",
  "5f7ff1993fff1b3ff1993ff1193fff19fff1597ff13b3ff77f7fff5d7ff13f7ff4ef6ff46efff03bfff02a",
  "2ff1fb7ff1ffbffffffff13b3ff1aa2ff1fa2ff13b7ff12a3ff82baff12e6ff97b3ff56f6ff46e6ff3bfff",
  "f7ff7ff2aafff2fffff2aa2ffbfbbff2ae3ff6aa2ff2fb2ff3ea6ff3aa2ff7fffffffa3ffaaa2ff2aafff3",
  "bb3ffffffff6fe6ffffffff56e6ff108fff50ffff119ffff393ffffffff54e6ff91b3ff1a8aff3082ff119",
  "3ff54f7ffd082ff1096ff33b3ff54f6ff5fcfffffffff5fdfff119fff119ffff19ffff79fff1fdfff519ff",
  "f119fff199fff13ffff1d9fff119fff919fff11ffff13bfff57ffffd5dfff11f7ff46c6ff008fff0f9fff0",
  "082ff9393ff08c2ffffffff009aff1c83ff54c6ff1fd3fffffffff482ff0886ff1fb3ff54feff44c6g111/",
  "1f7ffffc6fff0fffff89ffff082fff393fff8c2fff0a2fff0b2fffffffff2a3fff3bffff083fff88afff08",
  "7fff3b3fffff6fff5f7fff9f7fffec7fff88fffffbffff997fffb97fffff6fff886fffc96fff896fffffff",
  "ff997fffffffffaa6fff886fffbb7fffcfefffcc6ff91ffffd7d7ff008fff1f9fffa8caff1393ff0ac2fff",
  "88affffffff1982ff10f2ff119bff00f3ff8096ff0486ff17b3ff5cf6ff44c6ff3ff7ff6fe6ff3fefff2ff",
  "fffafe2ff3ff3ff2fe2ffffffff2ff2ff3fe2ff7feaff3ff3ff2fe3ffeff2ff2ff7ffbffbff7ff7ff6fe6f",
  "f91f7ffc6e6ffd4cfffefffff8886ffffffff88c2ffc082ffffffff9882ffd08aff91dfffffffff8083ff8",
  "486fff3b3ffdcffffcccefff7fffff6c7fff08ffff09ffff0a6fffb9ffff8e6ffff8ffff0fefff88effff9",
  "7fff197fff6fffff0a6ffff9fffffb7fff4fffff6e6g110/33f7ffceceff88ffff209fff00c2ff13b3ff4c",
  "c6ff4082ff0292ff1882ff1082ff3fb3ff02c3ff8482ff0886ff13bfff54f6ff66e6ff33f7ff5feeff82af",
  "ff02bfff82e2ff33b3ff1bf3ff42a2ff8afaff1aa2ff56f6ff13b7ff02ffff82b2ff12a6ff9bbbffffffff",
  "46eeffffffff46c6ff028fff009fff8ff2ff13bbff08c2ffc082ff62b2ff1882ff10afff5193ff0483ff82",
  "82ff01afff13b3ff76f6ffffffffdfffff47c7ffcdcffff5ffff45c7ff57d7ff4fc7ff55d7ff4dd7ffffff",
  "ff55c7g14/c5c7ff45cfffffffff55f7ffcdcfff77ffff46cfff44dfffffffff4fefff57dffffcdfff45cf",
  "fff6ffff5ccfff54cg16/5cfff64cg15/55dfffffffff57d7ff57dfff11ffff1193ff139bff19d3ff51fbf",
  "fffffffbbb3fff393ff11b3ff55f7ffddd7fff5d7ff13bfffddffffd5d7ff13g10/028fff829fff8282ff1",
  "393ff0bc2ff4282ff46d6ff9a82ffb2a2ff1b93ff1b93ff8282ff0f8fff17b3ff76f6ff46c6fff1f7ffffc",
  "6fff0cffffafffff0cafff3d3fffacfffffd2fff0d6fffcc2fffffffff1f3fff0c3fff0cffff8f6fff3f3f",
  "ff4f6fff4c6ff55f7ff77f7ff319fff119fffffffff9b9bff19d3ffdd9fff1193ff3993ff1193ff33b3ff3",
  "3f3ffffd7ff1997g15/5d7ff"]

/-- Packed bitset 1 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask1 : Nat := sunMask% [
  "33f7ff46c7ff44cffff0ffff00c3ff13d3ff19d3ffffffff01d3ff3be3ff10c3fff1d3ff00c3ff80c3ffff",
  "ffff13f3ffffffff44c7ff11f7ffdfdfff0f8fff54dfff008ffff393ffffffff5082ff0092ff18a2ff1082",
  "ffffffff2083ffffffff00a6ff13b3ff76f6ff45c6ff73f7ffcfdefffffffff99g15/4ad6ff4096ff40b7f",
  "f5997ff5096ff5197ff4097g14/73b7ff54f6ff44d6fff3f7ffffc6fff28ffff39ffff393fffb9bfffac2f",
  "ff282fff292fffa82fff292ffff93fff283fff292fff39ffff3b3fff6f6fff7f6fffffffff6c6ff008fff0",
  "09fff1f9fff33b3ff08c2ff4093ff0092ff1882ff1082fff193ff45c7ffffffff44c6ff13b3ff76f6g14/6",
  "fe6ffafafff6fffff2fa2ff3fb3ff2fe2ff6fa2ff3fb3ff3fb2ff3fb2ff3fb3ff3fafffffffff2fa6ff3fb",
  "3ff7ff7ffefeeff11f7ff46c6ff008fff889fff0082ff13b3ff19d3ff5082ff0092ff1f82fffffffff193f",
  "f20f3ff8082fff197ff13b3ff54f6ff44c6fffffffff7d7ffffffff57dfff11f3ff9b9bff99fbff51f3ff5",
  "5f7ff1993fff1b3ff1193ff1193fff19fff1197ff13b3ff77f7fff5d7ff13f7ff46f6ff46efff03bfff02a",
  "2ff1fb3ff1ff3ffffffff13b3ff1aa2ff1fa2ff13b3ff12a3ff82b2ff12a6ff13b3ff56f6ff46e6ff3bfff",
  "f7ff7ff2aafff2fbfff2aa2ffbbbbff2ae3ff6aa2ff2fb2ff3aa2ff3aa2ff7ff7ffffa3ffaaa2ff2aafff3",
  "bb3ffffffff6fe6ffffffff56e6ff108fff10bfff119ffff393ffffffff54e6ff11b3ff1a82ff1082ff119",
  "3ff54f7ff9082ff1096ff33b3ff54f6ff5fcfffffffff5fdfff119fff119ffff19ffff39fff1fdfff519ff",
  "f119fff199fff13ffff119fff119fff919fff11ffff13bfff57ffff55dfff11f7ff46c6ff008fff0f9fff0",
  "082ff1393ff08c2ffffffff0092ff1883ff54c6ff1f93fffffffff082ff0086ff1fb3ff54f6ff44c6g111/",
  "1f7ffffc6fff0fffff09ffff082fff393fff8c2fff0a2fff0b2fffffffff2a3fff3bffff083fff88afff08",
  "7fff3b3fffff6fff5f7fff9f7fffec7fff88fffffbffff997fffb97fffff6fff886fff896fff896fffffff",
  "ff997fffffffffaa6fff886fffbb7fffcf6fffcc6ff11ffff57d7ff008fff1f9fff888aff1393ff0ac2fff",
  "88affffffff1982ff10f2ff1193ff00f3ff8092ff0086ff13b3ff54f6ff44c6ff3ff7ff6fe6ff3fefff2ff",
  "fff2fe2ff3ff3ff2fe2ffffffff2ff2ff3fe2ff3fe2ff3ff3ff2fe3ffaff2ff2ff7ffbffbff7ff7ff6fe6f",
  "f91f7ffc6e6ffd4cfffefffff8082ffffffff88c2ffc082ffffffff9882ff9082ff919fffffffff8083ff8",
  "086fff3b3ffdcffffcccefff3fffff6c7fff08ffff09ffff0a6fffb9ffff8e6ffff8ffff0f6fff886ffff9",
  "7fff197fff2fffff0a6ffff9fffffb7fff4fffff6e6g110/33f7ffceceff88ffff009fff0082ff13b3ff4c",
  "c6ff4082ff0292ff1882ff1082ff3fb3ff0283ff8082ff0086ff13bfff54f6ff66e6ff33f7ff5fe6ff02af",
  "ff02bfff02a2ff33b3ff1bf3ff42a2ff8abaff1aa2ff56f6ff13b3ff02ffff82b2ff12a6ff9bbbffffffff",
  "46e6ffffffff46c6ff028fff009fff0ff2ff13b3ff08c2ff4082ff22b2ff1882ff10afff1193ff0083ff82",
  "82ff01afff13b3ff76f6ffffffffdfffff47c7ffcdcffff5ffff45c7ff57d7ff4fc7ff55d7ff45d7ffffff",
  "ff55c7g14/c5c7ff45cfffffffff55f7ffcdcfff77ffff46cfff44dfffffffff4fefff57dffffcdfff45cf",
  "fff6ffff5ccfff54cg16/5cfff64cg15/55dfffffffff57d7ff57dfff11ffff1193ff1393ff19d3ff51f3f",
  "fffffff3bb3fff393ff11b3ff55f7ffd5d7fff5d7ff13bfffddffff55d7ff13g10/028fff029fff0282ff1",
  "393ff0bc2ff4282ff46d6ff1a82ff32a2ff1393ff1393ff8282ff0f8fff13b3ff76f6ff46c6fff1f7ffffc",
  "6fff0cffff2fffff0c2fff3d3fffacfffffd2fff0d2fff8c2fffffffff1f3fff0c3fff0cffff0f6fff3f3f",
  "ff4f6fff4c6ff55f7ff77f7ff119fff119fffffffff9b9bff19d3ffd99fff1193ff1993ff1193ff33b3ff3",
  "3b3ffffd7ff1197g15/5d7ff"]

/-- Packed bitset 2 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask2 : Nat := sunMask% [
  "ffffff6eeffffdcg22/bdfffffffff6fdffffbffff7fcffff1dffffefffff4g29/9g12/dffffddfffff9g1",
  "6/d9bfff99bfffdfbg27/dfffffbfbg20/eg29/efdfff65dfff6fffff7dffff7fdfffffdg28/dffff67dg1",
  "2/7ffffeffffbg19/afffee6fff3b2g10/b7g17/7fffbbffff3b3fffefefff7f6g11/eg10/bg10/bbffff9",
  "dbfff99fffeebefffcfeffffaefffbg17/cdeg26/6feeffefag17/bfff6feeff6fag18/eff7fffffffafff",
  "ffffffeffeffffbg12/effffffff6fe7ffffeg11/cfff7fffffffdfffffffff6fd6ff7ff7g10/d7ffeffff",
  "ffff6fffff7g16/eg10/7f7ffffffff77fffff9fffffb9g15/75f7g16/dbffffdg28/5d7fffffffffef6ff",
  "ffeg10/7eeg21/7f7fffef7ffffeefff7f7fffffffffefefffef6fff7f7fffffeffffeeg14/ebafffeffff",
  "ffafeffffbffffff7ffefe6ffffb3fffef6fffff7g10/bbffeef6ffffbffffbb3g20/7eeffffdcffffcfff",
  "ffdffffffdfffffffff7cf6fffdf7fffefeff7fc6fffdf7fffefffffcf6ff7fd7g14/7fcfffffffff7ffff",
  "ffd9g10/99ffff79fffffdfffffffff73bfff7fffff7fffff7dfffffbdffff5fffff9fffff3bg11/dg328/",
  "dfffffeefffff8fffffbg11/9ffffffeffffbffffffefffcg11/ddg10/efefffefefffffffffcfefffdcef",
  "ffffffff7f7ffffffff7ffffffcfeff77ffff7ef6fffdg13/6ff7ff6ff75g11/6f6ff76f6fffff7fffcfef",
  "f75f7ffffffffefe6g16/eg11/e6g11/6fffff6g11/7ffefefffeff6ffeff7g14/efeefff9g11/ddg10/8g",
  "10/eae6ffe886fffffffff8ffffff8g15/e6f7ffe4b6fffff7ffffffffeccefffffffffeefffffeffffbff",
  "fffeeg11/e6g11/efffbg23/eg13/7g123/bfffffeeeffebffff77bffff8cfffffffff6cceff7c8aff63fa",
  "fffafaff7ff6fffff3ffeeffffe6ffff6896ffffbffffeffff66e6g21/bfffff7fffff7bffffff3fff3b7g",
  "11/3fffff7fff3fffffbfffff7f3ffffb7fffbfbfffffffff7g18/9ffff9dg11/bffff9fffff99ffffbbg1",
  "6/dffffff9g10/bbg28/7effffddg11/cfffffdfffffcffff5dffffddg53/dg10/7fffffdg16/77g10/65e",
  "ffffeg10/7feg16/5ffff76g17/7g22/75fffff39fff739fff79d7g15/bf7ffffffff73f7fffffffffdf7f",
  "ff5f7g15/7d7g20/e6bffff68g11/c3ff66abff66d7fffff7ffffb7fffff3ffff9bffffffff6f9ffff7fff",
  "ffeffff67f7g10/e6ffffcffffefffff6feffffdfffffcfffffd3fffff6g17/bffffdbfff6fffffef6fff7",
  "f3fffefefffeceg15/dfffff99g10/b9ffff9dbffffbffffbbffffbfbffffbffffbfbg15/99g16/ddfff"]

/-- Packed bitset 3 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask3 : Nat := sunMask% [
  "g13/dg23/bg10/eg18/bfffffefffff4g29/9g17/dg29/bg100/75ffff7fffff7dffff7g96/7g53/7g52/e",
  "g239/eg53/77fffff9fffffbg16/75g53/7g29/7g23/7g29/efffffeg34/ebffffeffffffag52/eeg34/7g",
  "35/7g17/7g23/7g17/7g30/9fffff7g17/3g29/5g497/efffffdg23/dg11/efffffeg17/dg10/eg77/eg17",
  "/eg30/8g10/eaffffeg35/e6ffffe6g16/eeg11/eg11/bfffffeg29/bg185/cg17/dg35/efffffeg41/bff",
  "fff7g17/7g23/7g11/7g23/7g119/7fffffdg29/7fffffdg88/77g10/75g16/7g18/5ffff76g17/7g22/75",
  "fffff3g11/9g41/dfffff7g17/7g23/7g23/7fffff7g53/7g23/efffff6g53/6fffffeg53/bfffff9g11/b",
  "fffffbg52/"]

/-- Packed bitset 4 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask4 : Nat := sunMask% [
  "g13/dg34/eg11/7ffffff1fffffefffff4g29/9g17/dg23/dg47/bg58/75ffff7fffff7dffff7g36/dffff",
  "77g47/eg53/efffff7g35/bfffffdfffff9ffffeg18/bg17/eg34/eg23/efffffeg95/7g23/7g17/eg42/7",
  "g10/77fffff9fffffbg16/7g84/7g59/efffff7g28/efffffeffffffag52/eeg34/7g35/7g17/7g23/7g17",
  "/7g18/dg11/9fffff7g41/bfffff5fffffbfffff3g485/efffffdg23/dg11/efffffeg11/cfffffdg10/eg",
  "77/eg17/eg30/bg29/bg29/7g41/bfffffeg29/bg23/eg161/cg11/cfffffcg35/efffffeg17/eg29/7fff",
  "ff7g11/3g23/7g11/7g11/bg137/dg107/dg16/77g10/75g16/7g18/5ffff76g17/7g23/dfffffbfffffbf",
  "ffffdg17/bg23/dg47/7g23/6g47/7fffffefffff7g29/6g53/6fffffefffff7fffffeg23/dg17/bfffffd",
  "g29/bg17/bg22/"]

/-- Packed bitset 5 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask5 : Nat := sunMask% [
  "ffffff66cfff6ceg16/7fffffddfffffffff6g11/74g11/ccfffe4g10/7g11/ecfffff9g12/8ffff4dg22/",
  "0f3fff2f3fffff3g27/ef7fff7f3fff6f7fff7f7ffffffffeg12/dg16/cffeffddffff6fffff5df7ff55f6",
  "ffffffff77f7g26/47f6g10/e7fffa8ffffbg12/bg10/ec6fff3f2fffafafff3b3fffffffffaabfff3f2ff",
  "fffffff3b3fff6f6fff7f6fffffffffecfffcccffffabfffffffffbbbfff9dfbfff99bffaefeff98faff98",
  "8ag56/afafff6g11/3fbfff7fffff6faeffbfffff7ffeffffbeg10/ag15/bfbfff7g23/67efffdcdffffff",
  "fffdfffffdddfffffffff4ef6ff5g17/64f7fff4g16/54ffff66g11/7d7ffffffff57g10/9bdfffddffff5",
  "ff3ff77f7ff3bf3fff1f3ffffffff11d3fff1ffff7ff7ffffffff77f7fffddfffffffff6ff7ff46efff0fb",
  "fffffffff9fbfff1g11/17f7ff1ef7ff9fa6ffffffff16a7ff8ffeff7ef6fff7b7ff56ffff46feg14/2fag",
  "15/bfbfff3ffbg11/2ffffffff3bbbg10/a7ffeef6ff6eg30/efffffefff7g23/7fe7fffff7ff7ffeff7fe",
  "6ffffffff7ff7fffff6ff7g11/7ffeff7g11/7fdffff39fff339g10/79fff3fdfff73ffff33ffff7bffff3",
  "bg10/33dfffb3g10/33bfff77ffffffdg10/6c7ff8a8fff0fbfffffffff939fff0fcaffffffff2afaff9ef",
  "3ff76c6g15/6f6ffeefefffffffff7feff66dg112/dg17/cdg17/dffffcfffffeg11/eeg10/ccffffcffff",
  "feg17/dfffffbffffffc7fff88fffffbg11/9g10/aa7fffff7fffag23/af7fffef7fffbb7fffffffffcd7f",
  "ffdfffff7d7ff44cfff1f9fffffffff9b9fff4efafff99bffffffff59f2ff54f6ffffffff89fbffccfeff6",
  "6f6ff3fb3ff5cf6ff55d7ffffffffefefffbfefffbg11/bfffffaffaffffffffaff2fffff2fffffaffffff",
  "ffefe7ffeff2ffeff7ffbffbffffffffeff6fff9fffff7f7fff5dg21/bddffff99fffffffffb9fffff1dg1",
  "5/bff7fff7f7fff3b7fffffffffddg11/e7ffffbffffbg12/bffffeeeffffbffffefefffbg23/af6g11/7f",
  "ffffffffef6g111/bffffefcfff89g16/dfffff4cceff599bff0affff1af2ff1c82g14/8effff6ef7ff3bb",
  "fff5df7ff6ef6ffffffff7fffff86afff02bfffffffff33bfff3fffff42ffffceffff1bffff56g16/82fff",
  "ffeffffbbbg131/effffdcg16/7dfffffdffffddg16/5dg40/ddg10/ecffffddg15/dfdfffffffffddcfff",
  "feffffdcffffffcg39/ddg10/77d7ff57ffff51g10/33bfff1ddfff51g10/bbf7g14/d7f7ffddf7fff7f7g",
  "14/d5d7fffbg10/baffffb2g10/b3bfff3ffbff76f6ff76f6ffbaf2ffb6a2ffffffff7bb3ffffffff7ffff",
  "f37b3fffefeff77f6fffdffffffdffff8cg23/cfffffdafff3fefffffbg21/2fffffffefff3fbfff6fefff",
  "cdefffdg11/9bfff99bfffffffff9bbfffffffffddbfff9bfbffbffbffbbbg40/dffff"]

/-- Packed bitset 6 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask6 : Nat := sunMask% [
  "ffffff66fffffdg23/dg22/7g12/cfffff4g29/9g17/dg23/9g107/dg10/7fffff7g12/7g28/77g47/eg11",
  "/eg17/eg17/7fffffefffff7g35/bfffffdfffff9g76/eg29/6g11/7g65/eg59/eg42/7g10/77g11/bffff",
  "fdg10/7g24/5fffff9g23/dg89/efffff7g28/eg65/eeg70/7g17/7g23/7g17/7g36/7g41/bfffff3g11/3",
  "g28/ebffffeg17/eg11/eg53/e7g275/eg23/efffffeg17/dg41/efffffdg35/eg17/cfffffdg10/eg65/e",
  "fffffefffffeg17/eg60/bg29/7g41/bg35/bg23/eg142/efffffeg23/ecffff7dffff6ffffffeffff7g17",
  "/eeg17/dg16/7g11/77g10/73g10/73g10/7fffff7g18/bg11/bg137/dg29/dg77/dg29/dg59/dg23/dg11",
  "/bfffffdg17/bg23/dg23/dg23/6g23/6g47/7fffffeg89/6g11/7fffffeg23/dg17/bg76/"]

/-- Packed bitset 7 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask7 : Nat := sunMask% [
  "ffffff66ffffeg18/7g41/effffeeg29/dg12/cffffcdg22/8fffff2f7fffff7g27/ef7g56/cffeffddg10",
  "/dff7ffddg11/7g28/47f6g15/b8g17/bg10/edefffbf2fffbfbfff3f3fffffffffaaffffff3fffffffff7",
  "fbfffefffff7f6g10/dfffdddfffffbfffffffffbbbfff9dfffff99g16/9dbg56/afffffeg11/bg11/efff",
  "ffbfffff7ffefffffeg56/efefffdfdg15/dfdfffffffff7ff6ff5g17/eg23/dg41/9bffffddfffffffbff",
  "ffffffbbfbg14/bbfffff9g41/7efffffbg28/7g12/eg22/efffff7fffffeg22/bfag15/bfbg18/2ffffff",
  "ff3ffbg17/7ff6eg136/7fdffffbbfff3fbg10/79fffbfdffffbfffffbffff7bffff3bg11/7dfffb3g11/b",
  "bg11/dg10/ec7ffabcfff8g17/dfdbffffffffeffaff9ef3fff6d6g39/6dg227/c7fff98fffffbg11/9g10",
  "/abffffff7fffbg23/af7fffef7fffbf7g26/ddefffdg11/dfffffdffefffdg11/dffffdcfeffffffffddf",
  "fffdcg16/dcffffddg12/efffbfefffbg11/bffffffffbffffffffaff2fffff2fffffaffffffffefefffef",
  "fbffeff7fffffbffffffffeff6g11/7g26/bfffffffbg33/bff7fffff7ffffb7g23/7g27/eeeg15/bg23/a",
  "f7g11/7fffffffffeg118/efcfff8dg22/ccdeffdd9bff0effff1ef2ff1cc2g14/8eg16/ddg22/87afff86",
  "bfffffffffb3bfffbfffffcag10/dfffffd6g16/8ffffffefffffbg132/efffffcg28/ddg16/5dg41/dg11",
  "/cfffffdg15/dg11/dfdg57/dg23/dg17/9dg17/bg16/dfffffddg22/dffffffbg17/eg12/bg10/efeg11/",
  "6fff6e6fffffffffbbg16/7bffffefffffff6g15/dcg23/cfffffdefff7feg27/6fffffffefff7fffffeff",
  "fffffeg15/dg16/9bbg11/bfffbffbfffffbffbbg46/"]

/-- Packed bitset 8 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask8 : Nat := sunMask% [
  "22fa2366f7656cf66595ff3111f33322f22f54f665ffffff0ff26911f231ffffff00f2f1fcfeef08f32140",
  "f2210ff2f980f22300fa2744cfc46d5774280200ddd75731ff1300020004ff2020f20006120032a2aa1202",
  "00ffffff0002020817016082008afafa13f31101520244de45ffffff6e6667ffffffdff75764464f445e65",
  "eccecdffffff54c645cccfcde6f6f77766675f47f544f65d6646f5ffffff44f6f746ce4effffff6a8f0cd3",
  "9759dfff9b62a63fffffff66c64c43d608539719429708e2f6faca8e8a5e878d62868c42f6f842f60fc2f6",
  "0a119b13fddfff7d5f57b3333311f313179313151333f113135777779d9b9b11131fffffff999b9b1b1f13",
  "ffffff9313f3f1f31311dff304fa186467642c42009513159dfb9b1402080403302406f106120055f64404",
  "0f0f04f2ff1d1f13g12/8e8af855f313ffffff08aa10f647f428023091135111ff33f88a9b0f1230754754",
  "121210188af00002f001f2f0300212080f11ffffff8afaf800f2900ff25600ca08f44764385200d55755f1",
  "f313804a0006462031531102524010c22084f20020faf4014202084361cfca88ffffff10ff02ffffff00cf",
  "01644f67ec4f55911f1f51ff13002f01040f21af0f01021f01108f118b8f8900fff5000f030c0f015f0f0f",
  "820ff100ff91405f0f23aa22ffffff3a2222b333b333fb33aaabeaf722ff2222a222b222f6e6662622a226",
  "f2f22222223b333372236222f6f2f2ff22a2f222eeefefffffff6ee7eff7ff7fffffff66e66f66e66fe6e7",
  "6f6ffe6f76e66f6ee67f66f6ff66e6ff6ee76f66ff6ff6e6ff66f66f66f66fffffff664764ffffffb31391",
  "73f7132602002f0320220200f232f232a22333f31126f3f06646463a0341720208aa8af8bbff99e6564602",
  "8b0277577fa88aaad5f7d733fb3f80020215137321f2060f120210820200020600f2f20002022883034002",
  "0af313fb01f2020fd202g109/08f0fff4f64fffffff9ff99fbff33f0ff00f71f31f0ff40f21f00f08ff0f0",
  "0f00f0fff4f00f02f80f0ff80f00fa0ff0f0ff00f1ff12028b807557f5a98b88ff335111fb132003028f8b",
  "a9a2236302130f519f9100030000f3f0ffffff880301ffffff0213f0g12/008f0f644f64280f00911f1111",
  "ff13048f08058f20200f20821f00119f11040f0162fff28aff8aeccfcd400f12222ff210ff02055f0214ae",
  "20646ff42c26309dbfb915f73324266f8f366224a62506f62114a6a2f426f8f4f6f44f66660c2fa1c42720",
  "1737f124f6250576228f8a13ef6777bf82ffbf733f9fff1f8f02138f0a3faf023baf12139f821b8f4a138f",
  "f2f7ffffff8f031fcf03138f02f78ff2f3ff5a13f08a00f44764f80204f11311f3f333f00200f40220f002",
  "02f3f311f19311fffffff0f2f4fffffff80345ff0200f202f0f5f7f5f27f2200cf00644f656c4f54b11f11",
  "99ff9b988fc8040f3030ff0002ff00108f0400ff0022fff22f2f2a4cfff5511f1f162ff200ff82005ff232",
  "aa107fef65382a0f99bb9931f3133222a215333131331112320054f644b022ff1ff2f098af8a1c2301ffab",
  "aa12f2f011f200ffffff80cb0fe4c7f4a88300d1931199fb9b8003008603f0a8f320ffffffd0f300e4f746",
  "90f3f4ffffff8f1bf1d0f3088203f0a0f301c4574664cec46447646c4644f557dff5f7576466f46456f4ec",
  "ceecffffff74c646ffffff6cf6f4646646efcfcf644ff46646fc66f666ecdecf208b007647642a0b00b33f",
  "3319f313999b9d040331f8036012170010830000f30488fbff000302ffffffc003f002a3f022f323005303",
  "cc8a8feccfedfd9f9dbffb9d9dff9f8c8aac8c8aacac8eac8e9acc9cff8c8faa8c8cfafc8cfa8effffffdd",
  "9b9dffffffaefbae9cda9e418a0865476429f288df171113f3933322221502f021f2f0831240118201ffff",
  "ff01fff0010212190301690200ffffff01faf083f20222aef2ffffff2bf6b2fbffbb33f7733f2632262632",
  "g12/32a6322227f22af6f22226322ff733ffffff2226f222f6322f7633g13/c4644ff131751f3134002044",
  "70f20ea8a8847564450c310ffffff40f2f04002f24843416f02014203f040f6024072227bba227d6766392",
  "240ffbb99ffffff9baac8fffffff922003b722f59a3f01922001bf2f2dd6646fffffff9f202fb22f03ffaf",
  "299fa8a"]

/-- Packed bitset 9 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask9 : Nat := sunMask% [
  "22fa2364f7656cf66591ff3111f33322f22f44f665ffffff0ff22110f221ffffff00f2f1fcfeef08f32140",
  "f2210ff2f100f22100f22344ce44644764280200d5575511ff1300020004ff2020f20002120032a2220002",
  "00ffffff0002020803014002008afaf811f31100520244ce45ffffff6e6667ffffff5ff75744464f444665",
  "eccecdffffff54c645cccecd66f6f76666674f47f544f6454646f5ffffff44f6f746ce4cffffff6a8f08d3",
  "9719dbff9b62a62fffffff66c64c42960853971942860862f6faca8e8a4a870942860842f6f842f60f42d6",
  "0a119b13fddfff7d5757b3333311f313111313151333f11313575757999b9b11131fffffff999b9b191f13",
  "ffffff1313f3f1f313115ff304fa006447642c02009513119dfb9b0402000402202402f006120054f64404",
  "0f0f04f2ff151f13g12/8e8af815f311ffffff008a10f4477428021091131111ff13f88a980f0230644654",
  "0212101082f00002f000f2f0000212080f11ffffff8afaf800f2100ff21200ca00f44764284200d55755f1",
  "f31300420004422031531102520010c20000f20000f2f0004202084301cfca88ffffff00ff00ffffff008f",
  "01644f656c4f45911f1f11ff13000f01040f212f0f01021f01108f01888f8900fff1000f03080f014f0f0f",
  "020ff100ff01005f0f22aa22ffffff2a2222b3333333f333aaaaaaf622ff22222222322276e66622222222",
  "f2f22222223b333362222222f2f2f2ff22227222eeeeefffffff6ee66ff7f77fffffff66e66f66e66f66e6",
  "6f6ff66f76e66f66e66f66f6ff66e6ff6ee76f66ef6ff6e6ff66f66f66f66fffffff664764ffffffb31311",
  "33f3132202002f0220220200f232f232a22233f31122f2f06646462a0301620200aa8af8bbfb9966564600",
  "8a02755777a88a8ad5f75733f33f00020215133320f2020f120210820200020200f2f20002020803034002",
  "02f313f300f2020f5202g109/08f0fff4f64fffffff9ff99f3ff33f0ff00f51f31f0ff00f21f00f08ff0f0",
  "0f00f0fff0f00f02f80f0ff00f00f20ff0f0ff00f0ff02008b00755775a88b889f131111f3130003008f8b",
  "a822232202130f119f1100030000f3f0ffffff080301ffffff0203f0g12/008f0f644f64280f00911f1111",
  "ff13000f00040f20200f00021f00119f11000f0022fff288ff8acccfcd400f00222ff200ff00005f0204ae",
  "206467f42c26209dbfb915f73304262f0f262024262006f62014a620f426f0f4f6f04f66660c2721442620",
  "1737f104f6200476228f8a13ef4777af02ffbf333f9fff1f8f02138f023faf02138f12139f82138f02138f",
  "f2f3ffffff8f0313cf02138f02f38ff2f3ff5213f08a00f44764f80200f11311f3f333f00200f40220f002",
  "00f3f311f19311fffffff0f2f0fffffff80301ff0200f202f0f5f7f5f27f22008f00644f646c4f44911f11",
  "99ff9b888f88040f2020ff0002ff00108f0000ff0022fff22f2f224cfff5511f1f020ff000ff00005ff210",
  "aa007f676438220f99bb9911f31332222215333131331112320054e6441022ff1ff2f098af8a182301ffaa",
  "aa12f2f010f200ffffff808b0fe447f4a8030091131199fb9b8003008403f0a0f300ffffff90f300c4f744",
  "80f3f0ffffff8f03f1c0f3008203f080f300c4574664ce446447646c4644f5575f75f7576446f46446f4ec",
  "ceccffffff74c644ffffff64f6f4644646efcfcf644ff46646f466f666ecdece008b00644764280300b33f",
  "3311f313999b99040320f0030002130010830000f30088fbff000302ffffff4003f00203f022f322005302",
  "8c8a8feccfecbd9b9d9dfb9d9dfb9f8c8a8c8c8aacac8a8c8e9a8c9cff8c8f8a8c8cfafc8cfa8effffffdd",
  "9b9dffffffaefaae8cda8e018a0065476429f2009f131111f3132322220502f021f2f0031200118200ffff",
  "ff01fff0010202090301410200ffffff01f2f001f20222aef2ffffff2af632bbbfbb33f7332f2632262632",
  "g12/32a6322226f222f6f22226322ff733ffffff2226f222f6322f7632g13/c4644df131151f3134002004",
  "40f20e88a88465644508200ffffff40f2f04002f24803014f02004202f040f2004052023baa227d6764392",
  "200ffbb99ffffff99aa88fffffff922003b322f19a2f019220019f2f05d6646fffffff9f200fb22f03bf2f",
  "299fa8a"]

/-- Packed bitset 10 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask10 : Nat := sunMask% [
  "22fa2366f7656cf66595ff3111f33322f22f54f665ffffff0ff26911f231ffffff00f2f1fcfeef08f32140",
  "f2210ff2f980f22300fa2744cfc46d5774280200ddd75731ff1300020004ff2020f20006120032a2aa1202",
  "00ffffff0002020817016082008afafa13f31101520244de45ffffff6e6667ffffff5ff75764464f445e65",
  "eccecdffffff54c645cccfcde6f6f77766675f47f544f65d6646f5ffffff44f6f746ce4effffff6a8f0cd3",
  "9759dfff9b62a63fffffff66c64c43d608539719429708e2f6faca8e8a5e878d62868c42f6f842f60fc2f6",
  "0a119b13fddfff7d5f57b3333311f313179313151333f113135777779d9b9b11131fffffff999b9b1b1f13",
  "ffffff9313f3f1f31311dff304fa186467642c42009513159dfb9b1402080403302406f106120055f64404",
  "0f0f04f2ff1d1f13g12/8e8af855f313ffffff08aa10f647f428023091135111ff33f88a9b0f1230754754",
  "121210188af00002f001f2f0300212080f11ffffff8afaf800f2900ff25600ca08f44764385200d55755f1",
  "f313004a0006462031531102524010c22084f20020faf4014202084361cfca88ffffff10ff02ffffff00cf",
  "01644f676c4f55911f1f51ff13002f01040f212f0f01021f01108f118b8f8900fff5000f030c0f015f0f0f",
  "820ff100ff91405f0f23aa22ffffff3a2222b333b333fb33aaabeaf722ff2222a222b22276e6662622a226",
  "f2f22222223b333372236222f6f2f2ff22a2f222eeefefffffff6ee7eff7ff7fffffff66e66f66e66f66e7",
  "6f6ffe6f76e66f6ee67f66f6ff66e6ff6ee76f66ff6ff6e6ff66f66f66f66fffffff664764ffffffb31391",
  "73f7132602002f0320220200f232f232a22333f31126f3f06646463a0341720208aa8af8bbff99e6564602",
  "8b0277577fa88aaad5f7d733fb3f00020215137321f2060f120210820200020600f2f20002022883034002",
  "0af313fb01f2020fd202g109/08f0fff4f64fffffff9ff99fbff33f0ff00f71f31f0ff40f21f00f08ff0f0",
  "0f00f0fff4f00f02f80f0ff80f00fa0ff0f0ff00f1ff12028b807557f5a98b88ff335111fb132003028f8b",
  "a922236302130f519f9100030000f3f0ffffff880301ffffff0213f0g12/008f0f644f64280f00911f1111",
  "ff13048f08058f20200f20021f00119f11040f0162fff28aff8aeccfcd400f12222ff210ff02055f0214ae",
  "20646ff42c26309dbfb915f73324266f0f366224a62506f62114a6a2f426f8f4f6f44f66660c2fa1c42720",
  "1737f124f6250576228f8a13ef6777bf82ffbf733f9fff1f8f02138f0a3faf023baf12139f821b8f4a138f",
  "f2f7ffffff8f031fcf03138f02f78ff2f3ff5a13f08a00f44764f80204f11311f3f333f00200f40220f002",
  "02f3f311f19311fffffff0f2f4fffffff80345ff0200f202f0f5f7f5f27f2200cf00644f656c4f54b11f11",
  "99ff9b988fc8040f3030ff0002ff00108f0400ff0022fff22f2f2a4cfff5511f1f162ff200ff82005ff232",
  "aa107fef65382a0f99bb9931f3133222a215333131331112320054f644b022ff1ff2f098af8a1c2301ffab",
  "aa12f2f011f200ffffff80cb0fe4c7f4a88300d1931199fb9b8003008603f0a8f320ffffffd0f300e4f746",
  "90f3f4ffffff8f1bf1d0f3088203f0a0f301c4574664cec46447646c4644f557df75f7576466f46456f4ec",
  "ceecffffff74c646ffffff6cf6f4646646efcfcf644ff46646fc66f666ecdecf208b007647642a0b00b33f",
  "3319f313999b9d040331f8036012170010830000f30488fbff000302ffffffc003f002a3f022f323005303",
  "cc8a8feccfedfd9f9dbffb9d9dff9f8c8aac8c8aacac8eac8e9acc9cff8c8faa8c8cfafc8cfa8effffffdd",
  "9b9dffffffaefbae9cda9e418a0865476429f288df171113f3933322221502f021f2f0031240118201ffff",
  "ff01fff0010212190301690200ffffff01faf083f20222aef2ffffff2bf6b2fbffbb33f7733f2632262632",
  "g12/32a6322227f22af6f22226322ff733ffffff2226f222f6322f7633g13/c4644ff131751f3134002044",
  "70f20ea8a8847564450c310ffffff40f2f04002f24843416f02014203f040f6024072227bba227d6766392",
  "240ffbb99ffffff9baac8fffffff922003b722f59a3f01922001bf2f2dd6646fffffff9f202fb22f03ffaf",
  "299fa8a"]

/-- Packed bitset 11 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask11 : Nat := sunMask% [
  "ffff7f66ffef6fff6ff7ff7fffffffb7ff7g17/6f3fff7ffffffff6fffffeffefaeffff66ffff2fffffeff",
  "fef76ff6fffcff7fff7fcffc667fddf7ff1ff73f39f7ffffffff8fefcf6f662ffa6eaf28664g15/763fef6",
  "6efefefaf7ff7ffddeeefdfedfffffff7fe667g24/edceddffffffdfc64ffdcfcdf7f6ff77e76ffff7f777",
  "f77f67e6f7ffffff55f6f7ffce5fffffff6a8f4fffffdfffffff7bbf7fffffffeecedc57f6f97bfffb4297",
  "4cf2f6faca8ffafeffef6ef6fe6afefa46f64ffff64efbbffbffdffffddfffbfbbff9ffbfbbf9ffbffffff",
  "f99fffffffff9d9bfbf99bffffffffdddfffbbg22/dg17/aefffbb7fb7fbffbfb37ff7bffffffaefefbf6f",
  "a627ffe6637ff6f36faff3fff77g12/aefafag24/2aaa73f59b5ff1ff73fbbfdbfffffffddfdf1af2d2189",
  "af2ffffff11f2fa309753aaff73g12/54f6deffffffffdfdbffdffdb9dbdbfffffff9fbdb9bdffdffffffb",
  "ffbffdfffddbbfbfb9dfbddb9fbff99dbfbfbfffbg12/ddg11/bcf536fffe7eccf5f9d9f5fd9ffdb9bbfd9",
  "g12/13ff5f188ff18fffcd11fffd54cfc7afffef7fff6fa6aff344ffdd55dfcffbae7fffffff3fa267ffff",
  "ff3bfbf7bbbg15/3ff2f6fee6662fa7eefef6feffffffbbf3f77eff6g14/ef6efffeg10/ee7eff7ff7ffff",
  "fff77ff7fffffffeeeffffffeff7ee66f6ee67f7ef6fff6f7ffffffff66ff6ff6e7ff66f66f76ffeffffff",
  "f77d7f5ffffffb79bff7bfffff79fffffffffbbbbfff3f3f73bb3f773f3f73ff3fd77f7f7bbf3f7ffffffb",
  "bbbfffffffdffdfffffcfd7f7d7fff88afbd5ffdf77g16/a9fafe3ff2f29c92c21082c61ffffafffffffaf",
  "3efeefeeeffffff65fecf5fd7c7g109/dcfffffcfeffffffffdg11/7fff5fffffffcfffcf6ff74fffffff4",
  "cf6cf6fffef5df77fefffffeff7efeeff6ffff6ef5ff7fff8fd3fffffff98fcbffbf5ff9ff53ff9f53ffff",
  "fffafffff3f74ff99fd1fffffff2f7fefffffffaf76bfffffff2f7f2g13/d8f5f77fff76ccf4fffffff91f",
  "f5f9f9fd9ffffffa9fff893ff40199f71f48f4572fffb8affcaeeffef77ff7f32affaffffffd5df4fffaef",
  "366efff2ea6739fffff17fff737bf7g13/17f6619ea6e2f6f6fcf6f6ff4fe766aeffe3e6f7ee37b7f366ff",
  "fd57f6f7ff9ff3fff7f7ffdfffffff7f9fff5f9f9f53ffffffff9bfbffff5f9f93dbffffff9g11/bff3fff",
  "ff77fbfb3f7fff7ffffdfdff9de53f7d7f7ff8ecffffffff3ff73ff9fddffffffff8edbfffffff99751fff",
  "ffff1f7fdfffffffaf76ffffeeff6e6fff5fffdf6ff67g109/baef37feff539faffffffff31ffff7ffff7f",
  "fffffb9bff9f2f2f05cf6f4b4a2ffffffff98affabef3ffffffff32f2f655f7fdg14/cff5a88f4fdf9f5f9",
  "9ffdb939fffffffffa8fff8ffffffd8ff4fe4ff4f91fffcffffffaffff3ffffffaabffae4ff4ffffffffdc",
  "ef76ec7f46ce6f7fdg10/7ffff5fffffffccefdffffff7cc6f6ffffff7cfefcecfffeeg11/6ee7ffeef6fe",
  "fffffffbaff3fecffcfa8bfbfffffff9fbf3fb9ffdfffffffddffffag11/0f3fffffffff88bfefffffff6f",
  "7fef6a3faf6f7fff4d7f7fd8ffffecfedfd9fffffffffbfffff9ffffdfffffffc8ffffeffefbeffff9fafe",
  "c9cg32/eedcfffef9ff5ffffff5fff7dfdfff5ff3fbf7b3ff77ffffffbffbfdffffffbbb3f7ffffff91fff",
  "dd7f757fff777g18/dff757fbaff3ffffffabfffbffffff3fff733fbf73g18/3aef72a6aff67afffaeaaff",
  "abfff73ffffff37bff3fefffeffff77g109/bbeffffffffb9aacg13/9bbffdfffffffdaadcbbfaefffbbff",
  "99aacc9bfbffddeffefffffffffeeefffffffffefeddfece"]

/-- Packed bitset 12 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask12 : Nat := sunMask% [
  "ffff7f66ffef6fff6ff7ff7fffffff37ff7g17/6f3fff7ffffffff6fffffeffefaeffff66ffff2fffffeff",
  "fef76ff6fffcff7fff7f4ffc667fddf7ff1ff73f39f7ffffffff8fefcf6f662ffa6eaf28664g15/763f6f6",
  "6efefefaf7f77ffddeeefdfedfffffff7fe667g24/edceddffffff5fc64ffdcfcdf7f6ff77e767fff7f777",
  "f77f67e6f7ffffff55f6f7ffce5fffffff6a8f4fffffdfffffff73bf7fffffffeecedc57f6f97bf7fb4297",
  "4cf2f6faca8ffafef7ef66f6fe62f6fa46f64ff7f64efbbffbffdffffddfffbfbbff9ffbfbbf9ffbffffff",
  "f99fffffffff9d9bfbf99bffffffffdddfffbbg22/dg17/aefffbb7fb7fbffbfb37ff7bffffffaefefbf6f",
  "a627ffe6637ff6f36faff3fff77g12/aefafag24/2aa273f59b5ff1ff73fbbfdbfffffffddfdf12f252189",
  "af2ffffff11f2fa309753aaff73g12/54f6deffffffffdfdbffdffdb9dbdbfffffff9fbdb9bdffdffffffb",
  "ffbffdfffddbbfbfb9dfbddb9fbff99dbfbfbfffbg12/ddg11/bcf536fffe7eccf5f959f5fd9ffdb9bbfd9",
  "g12/13ff5f188ff18fffcd11fffd54cf47afffef7fff6fa6aff344ffdd55df4ffbae7fffffff3fa267ffff",
  "ff3bfb77bbbg15/3ff2f6fee6662fa7e67ef6feffffffbbf3777eff6g14/ef66fffeg10/ee7eff7ff7ffff",
  "fff77ff7fffffffeeefff7ffeff7ee66f6ee67f76f6fff6f7ffffffff66ff6ff6e7ff66f66f76ff6ffffff",
  "f77d7f5ffffffb79bff73fff7f79fffffffffbbbbfff3f3f73bb3f733f3f737f3fd77f7f7bbf3f7ffffffb",
  "bbbfffffffdffdfffffcfd7f7d7fff88afbd5ffdf77g16/a9fafe3ff2f21c92c21082c61ffffafffffffaf",
  "3efeefeeeffffff65f6cf5fd7c7g109/dcfffffcfeffffffffdg11/7fff5fffffffcfffcf6ff74fffffff4",
  "cf64f6fffef5df77fefffffeff7efeeff6ffff6ef5ff7ffb8fd3fffffff98fcbffbf5ff1ff53ff9f53ffff",
  "fffafffff3f74ff99fd1fffffff2f7fefffffffaf763fffffff2f7f2g13/98f5f77fff76ccf47ffffff11f",
  "f5f9f9fd9ffffffa9fff893ff40199f71f48f4572fffb8affcaeeffef77ff7f32aff2ffffff55df4fffaef",
  "366efff2ea6739fffff17ff7737bf7g13/17f6611ea6e2f6f6fcf6f6ff4fe766aeffe3e6f76e37b7f366ff",
  "fd57f6f7ff9ff3fff7f7ffd7ffffff7f9fff5f9f9f53ffffffbf9bfbbfff5f9f935bffffff9g11/bff37ff",
  "ff77fbfb3f7fff7ffffdfdff9de53f7d7f7ff8ecffffffff3ff73fb9fddffffffff8edbfffffff99751fff",
  "ffff1f7fdfffffffaf767fffeeff6e6f7f5fffdf6ff67g109/baef37feff539faffffffff31ffff7ffff7f",
  "fffffb9bff9f2f2f05cf6f4b4a2ffffffff98affabef3ffffffff32f2f655f7fdg14/cff5a88f4fdf9f5f9",
  "9ffdb939fffffffffa8fff8ffffffd8ff4fe4ff4f91fffcffffffaffff3ffffffaabffae4ff4ffffffffdc",
  "ef76ec7f46ce6f7fdg10/7ffff5fffffffccefdffffff7cc6f6ffffff7cf6fcecfffeeg11/6ee7ff6ef6fe",
  "fffffffbaff3fecffcfa8bf3fffffff9fbf3fb9ffdfffffffddffffag11/0f3fffffffff88bfefffffff6f",
  "7fef6a3f2f6f7fff4d7f7fd8ffffecfedfd9fffffffffbfffff9ffffdffffffbc8ffffeffefbeffff9fafe",
  "c9cg32/eedcfffef9ff5ff7f7f5fff7dfdfff5ff3fbf7b3ff77ffffffbffbfdffffffbbb377ffffff91fff",
  "dd7f757fff777g18/dff757fbaff3ffffffabfffbffffff3fff733fbf73g18/3aef7226aff63afffaaaaff",
  "abfff73ffffff37bff3fefffeffff77g109/bbeffffffffb9aacg13/9bbffdfffffff9aadcbbfaefffbbff",
  "99aacc9bfbffddeffefffffffffeeefffffffffefeddfece"]

/-- Packed bitset 13 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask13 : Nat := sunMask% [
  "ffffffefffffeg83/eg25/dfffffdg11/dg12/efffffeffffaeffffcg42/eg64/dg39/dffeg14/ef8g57/e",
  "f8g21/eg19/dfffffdfffbfbg23/bg11/bfffffdbffffffffdfdg27/dg17/ag17/bg11/effefffffbfffff",
  "eg32/bffbg26/afag33/bffag20/bg23/dg19/dg21/9fdg27/bffbffffffff9fdg21/dg17/efffffefffff",
  "9fbfffffffff9g17/dfffffffbfffag11/dg19/bfffdfffffdg17/bfag15/bg17/bffaffffeeffafeg42/e",
  "g128/bfbg35/bg33/bfbg23/dfffff8g27/effbffbffafffffbffffcg41/dg185/dg47/afffffbg35/bg63",
  "/efcg17/dg71/dg15/bfefff9g11/bg17/bg41/bg11/dg19/dg29/bg47/bg11/dg11/dfffff8g17/dg261/",
  "bffbffffffffbfffffdg19/efffafag15/bg11/eg17/eg29/bfbfffeg127/efffffcg17/dg71/dg11/cfff",
  "ffdg15/dg31/eg39/dg23/dg11/bg25/bg45/dg17/eg17/bg25/efffafeg15/bg11/bfbg135/bfbg15/9g1",
  "7/bfffffffbbffbffbg44/"]

/-- Packed bitset 14 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask14 : Nat := sunMask% [
  "ffffffefffefefffeg35/eg23/efffffffefffffefffffefffffffffeg15/dfffffdg38/bffdg20/bg20/d",
  "g59/eeefffcfedffffffffefeg13/efeeffffffffdffeg16/9g33/dg10/bffffefffffffcf8fffffffffef",
  "fffefffffecfffffffffefffffffffdfffffdg29/bg11/bffbffdfffffffffdfdg27/dg17/bffffbg24/ef",
  "fefbffffeafffeeeffffefffffffbg17/effffeg24/ag35/9ffafffffag14/bf9g21/dfffdg12/bffdffdg",
  "36/dffffdfffffbfffbffffffffdfdffffffffbg12/dg17/efffffefffffdg29/dg41/efffffcfffffdfff",
  "ffffafffffffffbfafeg31/bffafeffeeeeffefeeg22/eg16/eeg127/bfbg23/bg11/bg53/eg11/cfffdff",
  "fdg19/effbfffffag10/cbeg31/efffcfdfdfdg221/dbffffffffefdfffffdg29/dffffffbg23/bg11/eg2",
  "4/efefeg25/effffeg14/cfeg27/effeg10/effffffbffffffffbffbbg29/bfffffffaffag14/eg14/eg32",
  "/dg29/bbfbffffdg28/bg24/dfffffdbffdfffffffcg71/eg17/eg114/bfffffdg39/bf9fffefeg12/9g23",
  "/dffffdg14/efffafafefffbg21/effffag10/efffffeg30/eefffefffffffffefffffffffefeg57/eg17/",
  "efeg20/bffcffcff8ffbg71/eg14/dfffffefffffeffdg40/efffffffffefecg34/eedg16/dffffffdg26/",
  "bg10/bbg62/effffbg38/effaffeffeg17/bg144/bfbg30/bffbfffffffbbg50/"]

/-- Packed bitset 15 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask15 : Nat := sunMask% [
  "ffffff66ffff6g41/7g12/7fffffeg16/7fffffeffffffeg18/dffffddffff1g17/8fffff7f7ffffa7ffff",
  "c7g17/7fffef7fffefffff7g11/dfeg50/dfe6fffdeffff7f6fff7eg27/77f6fffffeffffffff7b9g27/ee",
  "deff7ff6ff7bffff73b7fff2f7ffeaafffffffff6effff7afffff6f6fffff6g10/dffffddfffbfbfff9g18",
  "/9dfffffffff9d9bfff99bffffffffddg46/ag11/bffbg14/effefffffbff7ffeg11/ag20/affbg26/6fef",
  "ffffdffff7g18/dfff5ef6ff5fdg12/efff6fffffeg16/57f7g16/dg16/9fbg14/bffbffdfffffbbfbff9d",
  "fbffb9fbffbbfffffbg16/ddg16/6fffffeddfffdd9g27/dfffff5dbfffcfffff5fffffd4dfffeg12/6fff",
  "f46ffff77fffffbg10/3fafffffffff3bfbg20/3ff2ffffffff2faffffefeffffffffbbf3ff7eg136/77df",
  "ffffffffb79ffffbg16/bbfffff3ffff3bbfff7bffff3ffffff7ffffbbg41/9cfffdfffff77g16/a9faff7",
  "ff2ff9d93ff54d6g33/5feff7ff7g231/9cg10/9g17/afffffff7fffbdg22/ag11/af7g26/edcg10/dg17/",
  "dffffdg12/c8ffffeffffcfffffeeg11/ebg18/effffffffbfffffbfffffbg23/bff6fffff6g14/efffffe",
  "fffffeff7ffbff7g11/6g11/7g14/bg29/bfbfffffffffbg11/bff7g11/7g23/7g15/bg30/bg22/af7ffff",
  "feg15/eg125/9g10/31g17/dfffff2f2ff5ef6ffbg17/bef3ffffffff72ffff55g18/cfffad8fffffbfffb",
  "bg16/a8g10/ddffffe6ffff91g10/ag11/aaffffe4g126/efffffcg28/ddg16/5f7g21/7f7fffffffff7f7",
  "fffff7g10/cfffffdg29/dg15/dg48/9g16/dffffff3fbg26/bbb3ffffffffb3ffffd7fffffff7g23/7fff",
  "bg53/beffff6affffafffffbbg16/7g137/dg29/dffffbffbffffbbffbbbbffbbfbffddg34/"]

/-- Packed bitset 16 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask16 : Nat := sunMask% [
  "ffffff6fffffefffefffff7g53/efffffffefffff7fffffefffef7fff6fffeff7fffffeffd767ffdf7ffff",
  "f7g16/efffff677fff6eaffc6eg16/763fffe6efffeffffff7ffffeg14/7ff6e7g24/eg13/e6cfffefcfff",
  "f7ffffefeffff7f7fff7ff6fe6g11/6g14/7f9g33/5g10/bg12/cfafffffffffeffffe6fffff5g10/effbf",
  "fbffffffffdfffbfbbfffffbfbg26/9ffbffdfffffffffdfdg45/bffffbbffb7ffffbfbg12/effefffffa7",
  "2fffe66ffffeffffeffffff7g13/affbg26/2faa7fffdf5g25/5ff6ffffdg12/effbf9f5fffff7g13/5fff",
  "dg19/bfdbdbfffffffffbdbg18/dfffddfffffbg12/dfdffffffffbg12/dg23/efdfff9f9ffffffffbg18/",
  "1fffffffbffbffffff5ffffddg17/afffff4fffff7fffffffafffffffff3fa267ffffff7ffbf7g26/e66ef",
  "fefeg23/6g16/6efffeg11/efffffff7g33/ee6ffffeff7g21/7fffefffffffef7g11/7ff7f7ffffffbf9f",
  "ff7g32/7fffff7g17/7g28/eg11/cbfbdfffff7g17/affaff7ff2g10/c6eg31/6fffeg225/eff3ffffffff",
  "cfdbffff5fffff5g22/75fffdfd1g11/eg10/7bfffffffff7g20/7ffff76fef4g11/5g13/efffffdfff51f",
  "fffffffcfcf7fffffffffcfffffefffffffffag13/7ffffff7ffffffbff7f3bg10/7g18/bff6f7fffff3g1",
  "2/eg10/beffffffff7g11/6g11/7f7ffdfffffff7fdfff7g23/5fff9ffbffffffdg14/7ffffff7ffff7g25",
  "/7g59/dg10/efffffeg12/dffffeg115/7ffff7fffbffffffff7g26/af1fffef5ffefffffffff9fag15/7f",
  "fbff5ffffdg14/efffafaf7fffbf7g19/eg28/eg11/7ffffffafbfffefff7g123/effeff8bfbg11/3g44/8",
  "g12/7feffag12/7g10/efefffdg49/eg35/eefffffeg11/7ffffdfdfff5ffffbf7g26/b3f7g16/5ffff777",
  "g22/7g13/effffbffffff7fff73g26/eff2g11/eefag15/3g15/7g111/bfffffffffbfabcg31/bffaffffb",
  "bffffeeefffffffdfeg12/eg20/"]

/-- Packed bitset 17 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask17 : Nat := sunMask% [
  "bfffff6ff7efeffeefffff7g28/66ffff77g17/efffffff6ff66f1ff6ffaff6ff5fff6ffffff7fffffe2f1",
  "66fdfd7777fff7g13/effeff7ff667fff6eaff56eeffffffaf9fffff37636fff628ffefa1fff75dfdeg14/",
  "7f76e7g10/dg13/efeg11/c6cfffcfcdffffff7f6fefff67f77ff6ff6f66f7ffffffdff6g14/7f9f7dff9f",
  "79g24/5fdf7fff9ff9ffff6fffffffcfafffffbfff6ffffe4ffff84fff6fffff6edfbffbffdfff7f5ff7ff",
  "bbfb7ffb73g14/bbff7f7777ff9bdbffd75fffffffdfffffff3f73ffffffff33fffffbdfffffff9fffffff",
  "ffe43fff739ffb5ffffbfbg12/effefffffe40fffec4ffffdg11/7g13/affbfag12/9fffffff77ff2ff37f",
  "ff575g25/5f56ffffceffff4fffffffff3f0f7g19/dffedfffffffbffffbffdffdbfdbd9fffffffffbdbg1",
  "8/bffbd9fffffbfffffdffffffffdfdffffbfbg12/bfffdg19/ef7ffddf5fffdffffbg12/bfbffb1f1ff1f",
  "f9ffbfffffdffffff5g13/7fff8f3ff30ffff55f5fffbfbfffffffff3f2a63ffffff7ffbf3g14/aafaffb2",
  "f2ffe666ff6fe6ffffffafafffffffff7f6366g10/66fff66g13/efefffffff7g21/efff7fffffffee6fff",
  "fe7fffffffffefffffffff6fff7fffeeffffffef7ffeffffffff6f67f6ffffffbfb7fb7g19/aefafffffff",
  "fa6fffff7f7ffffff6ffffffff7ffffeefag15/efefffffbffffffffebfbfff7ff7ffbg14/effafe7ff2ea",
  "ffffffff66efffffffefefefffe7eg10/3fb6ff6eg235/efdfddff77557fff5g13/efffff7f777fffdfd5f",
  "f7777g14/7f77ffffff6ff7f4g12/dg11/2f7f6g11/77g12/affffa9fffefffbf71ff4f6g11/efffefefff",
  "ffffbfaffag10/66g12/7ff7g26/effeff7ff6ffffeffeg12/6fefffffefffeffffefff7ff6ffeff7ffeff",
  "ffffffeff7fffffefffff3ffdfff7g13/effbfbfff35bfffag23/3ffeff373cff6f7fff6f7ffffd7fffff3",
  "ff5ff5ffffcdg11/bg14/affag32/2fefffefe2g14/7fe6ffffff6f6fe56f4fd5ff1f55dfffdbg12/bffff",
  "e5fff40ffdf55g14/3f7g13/5f6ff60fffc65f5ff6fffff77ffff53f2bfffffffd7g25/baf1fffef4ff6ff",
  "fffffff9fag15/5ffff51ffafcg12/efefffafab7fffbb77g18/effbfefffffffffbfeg32/3ff6affb7g19",
  "/6f47f5ff57g22/eg11/d7f7g12/eg11/6f6fff6f67fceff7f6g11/3ffcffcff8bf1g11/3g17/effffffff",
  "93g16/8g11/63f2ffabf9ffffffff57f7dfffffefcffdff9fddbffbddffffdg13/afaefeffbaceffffffff",
  "eeccffffff8fffcg10/bffffffffbffbefdfdfdeffffffff7ff5fff7dddff755fffbd3g12/bffbfbffffff",
  "ffb3d1g12/bf7f5fff33f3g15/bfdffffffbg23/7g31/efffff7fffffffffefffffffff7fffffff3fffff6",
  "fffffffff7g111/bfffffefffbfabcdg27/affbffeefffbbffffefccffffffdfeg12/affffbffdg12/"]

/-- Packed bitset 18 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask18 : Nat := sunMask% [
  "bfffff6ff7efeffeefffff7g28/66ffff77g17/efffffff6ff66f1ff6ffaff6ff5fff6ffffff77ff7f62f1",
  "66fdfd7777fff7g13/effeff7f7667fff6eaff5666ffffffaf9fffff37636fff628ffefa1ff775dfdeg14/",
  "7f76e7g10/dg13/efeg11/c6cfffcfcdffffff7f6fefff67f77ff6ff6f66f7ffffff5ff6f7g12/7f9f7dff",
  "9f79g24/5fdf7fff9ff9ffff6fffffffcfafffffbfff6ffffe4ffff84fff6fffff6edfbff3ffdfff7f5ff7",
  "ffbbfb7ffb73g14/bbff7f7777ff9bdbff575fffffffdfffffff3f73ffffffff33fffffbdfffffff9fffff",
  "ffffe43fff739ffb5ffffbfbg12/effefffffe40fffe44ffffdg11/7g13/affbfag12/9fffffff77ff2ff3",
  "7fff575g25/5f56ffffceffff4fffffffff3f0f7g19/dffedfffffffbffffbffdffdbfdbd9fffffffffbdb",
  "g18/bffbd9fffffbfffffdffffffffdfdffffbfbg12/bfffdg19/ef7ff5df5fffdffffbg12/bfbffb1f1ff",
  "1ff9ffbfffffdffffff5g13/7fff8f3ff30ffff55f5fffbfbfffffffff3f2263ffffff7ffb73g14/aafaff",
  "b2f2ffe666ff6fe6ffffffafafffffffff7f6366g10/66fff66g13/efefffffff7g21/efff7fffffffee6f",
  "fffe7fffffffffefffffffff6fff7fffeeffffff6f7ffeffffffff6f67f6ffffffbf37f37g19/aefafffff",
  "fffa6fffff7f7ffffff6ffffffff7ffffeefag15/efefffffbffffffffebfbfff7ff7ffbg14/effafe7f72",
  "eaffffffff66efffffffefefefffe7eg10/3fb6ff6eg235/efdfddff77557fff5g13/efffff7f777fffdfd",
  "5ff7777g14/7f77ffffff6ff7f4g12/9g11/2f3f67g10/77g12/affffa9fff6fffbf71ff4f6g11/efffefe",
  "fffffffbfaffag10/66g12/7ff7g26/effeff7ff6ffffeffeg12/6fefffffefffeffffefff7ff6ff6ff7ff",
  "6ffffffffeff7fffff6fffff37fdfff7g13/affbfbbff353fffag23/37feff373cff6f7fff6f7ffff57ffb",
  "ff3ff5ff5ffffcdg11/3g14/affag32/2fefff6fe2g14/7fe6ffffff6f6fe56f4f55ff1f55dfffdbg12/bf",
  "fffe1fff40ffdf55g14/3f7g13/5f6ff60fffc65f5ff6fffff77ffff53f2bfffffffd7g25/3af1fffef4ff",
  "6fffffffff9fag15/1ffff51ffaf4ffffffbfffffefefffafab7fffbb77g18/affbfefffffffffbfeg32/3",
  "ff6affb7g19/6f47f5ff57g22/eg11/d7f7g12/eg11/6f6ff76f67fc6ff7f6ffffffffbff3ffcffcff0bf1",
  "g11/3g17/effffffff93g16/8g11/63f2ffa3f1ffffffff57f7dfffffefcffdff9fddbffbddffffdg13/af",
  "aefeffbaceffffffffeeccffffff8fffcg10/bffffffffbffbefdfdfdeffffffff7ff5fff7dddf7755fffb",
  "d3g12/bffbfbffffffffb351g12/bf7f5fff33f3g15/bfdffffffbg11/bg11/7fff7g27/efffff7fffffff",
  "ffafffffffff7fffffff3fffff6fff7fff7f7g111/bfffffefffbfabcdg27/affbffeefffbbffffefccfff",
  "fffdfeg12/affffbffdg12/"]

/-- Packed bitset 19 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask19 : Nat := sunMask% [
  "ffffffefffefffffeg35/eg23/efffffffeg11/afffffffffeg15/dg47/dg17/bg23/dg18/eeg11/dg33/d",
  "fedffffffffefeg10/effeffeffffffffdffeg22/9g27/dg15/efffffffdfafffffbfffeffffeeffffecff",
  "fffffffefffffffffdfffffdg29/bg17/dfffffffffdfffffffbffbg15/bg30/dffffbfbg22/cag36/efff",
  "feg60/dffeg10/dg11/9g21/dffedg15/dffdffdfddfffffffffbdbg18/bffbf9g20/dfdffffffbg12/bff",
  "fdg25/dfffffdg23/dg41/efffff8g13/bg11/eeeg10/bg16/bafefffafeffffffffefeeg22/eg11/eefff",
  "eeg120/effffffbfbg23/beg26/eg14/efeg15/efeg14/eg27/effafffffag10/efeg31/effeeg245/dfff",
  "ffdg66/eg28/eg25/effffeg47/eg10/eg52/eg37/eg15/eg26/dg20/bfbffffdg28/bg24/dffffffbffdf",
  "ffffffcdg70/eg17/efffffffefefefffcfddff9fdfdg23/dfffc8g20/bg17/effe8fffcedfdg14/dg39/b",
  "g20/dfag21/9ffbfdg14/efffffefffffbg21/effffeg47/eag25/effdg54/eg17/efeg20/bffcffcffcff",
  "dg11/bg44/8g29/dg14/dfffffdg29/eg17/cg30/bfffffdg16/dfffffddffffffffbg17/bg134/eg23/eg",
  "121/bg13/cdg27/affbfffeg11/ecffffffdg14/eg20/"]

/-- Packed bitset 20 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask20 : Nat := sunMask% [
  "ffffff7ff7g86/bfffff7g67/dg11/dfffff3g23/dg31/dg51/77ff7ff7ff7ff7f7ffffffdff7g22/bg27/",
  "5fdg21/dfbfffffbfff7fffff7fffff5g19/dg39/7f77f7fffffffff7ffffffffdfffffff3ff3g15/bg19/",
  "5ffffffbg33/d5g116/dfffffffff7f1g41/dffdg15/bfbg18/bffbf9g20/dfdffffbg14/bfffdg31/dfff",
  "fbg17/b5ffff3g41/79ffff7ffffffffbg24/bf3g15/bfbffb3f3g11/7g18/7ff7f7g11/7fff7g86/7g32/",
  "7f7ffffffbg46/7ffffff7g62/bg17/bfffffffbfffffffff7g17/7g14/7ff7g244/7fffffffdg19/7f77g",
  "11/7f7g14/7fffffffff7ff7f7g74/dg117/7g20/7ff7fffff7g14/7g14/dg20/bfbffffdg28/3fffff7ff",
  "fff7f7fff7f7ffffd7ffffffff5g20/bg50/3g23/7fffffffff7f7g11/3fffdffffbg18/5fffd1g20/3g15",
  "/7f7ff71fffd75f5ff7ffffff7ffff5g39/bf7g18/dg17/7ffff71ffbfdg26/bg71/7ff7bg31/7g63/7fff",
  "ff7f77fffff7f7g14/dffdg17/7g56/77g16/57f7g18/bfffffffffdg22/bg44/bffbffffffdg205/7g121",
  "/bg42/bffbg16/dffffffdg35/"]

/-- Packed bitset 21 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask21 : Nat := sunMask% [
  "ffffff6fffefffffeg34/6fffff7g18/efffffffeff7ff3ff6ffefffff7fffeg15/5fefffffff7g17/efff",
  "ff7fffefffffebffdfeg15/3febffffffefffff7fffffffdg17/76e7g24/eg13/e6eg21/77f7fff6ff6f66",
  "g11/6g16/dffdff9g27/5fffffffbffbg12/cfafffffbfffeffffe6fffff4g10/edfbg11/dfffffbbg23/b",
  "g10/bbfbffdfffffffffdfffffffbg12/bg14/9g16/79fffdffffbfbg21/ec0fffee6ffffdg25/affbg14/",
  "9g14/7ffff5fdg25/5ff6fffffeffffdfffffffffbf1g33/bg13/dfddfffffffffbdbg22/ddfffffbfffff",
  "dffffffffdfdffffffbg16/dg24/dg30/3ffff1ffbffbfffffdg20/7fffafffff6fffff7f7fffbfbg13/e7",
  "ffffff7ffbf7g26/e7eeffefeeffffffffeg11/7feg11/e6ffffeg15/eg41/efeg15/efffffffffeffffff",
  "fefffffffef7g11/6f67f6ffffffbfbfff7g20/eg11/6fffff7f7ffffffeffffffff7fffffeg34/effffff",
  "fff7g17/effaff7ffaeaffffffffeeeg31/6fffeg243/7fdfffffdg22/7fffffff7g20/7ff7fffffffff7g",
  "30/eg12/7g12/efffffdfffefffffffffcfeg15/efefffffffffag30/7g35/eg20/eg11/effffffff7ffff",
  "ffff7ffeg11/7g14/dg20/bffffffdffffbg23/3g11/7fffffff7ffffdffffff7ff7ff7ffffcdg11/bg52/",
  "efffffe7g14/7fe6g14/6ff7ff3g27/7fffe2fffff7g14/3g15/7f6fff6fffe67f7ff6fffff77ffff7g12/",
  "7g26/af1fffef7ffefffffffff9feg15/7fffff5ffffdg14/efffffefffffbg21/eg16/eg32/bfffeg25/4",
  "7f5ff7g36/7f7g12/eg17/6f67ffeffff7g11/7ffeffeg17/3g44/8g11/77f6g14/57f7ffffffffefffffd",
  "ffdfffbg20/bffefffffbeeg10/ecg34/effffffeg11/7ffffdddfffdffffbd7g26/b3f7g14/7fdfff77f7",
  "g48/7g31/eg15/eg17/3fffff6g121/bfffffefffffefcdg27/bffbffeefffbbffffefeeffffffdfeg12/e",
  "g20/"]

/-- Packed bitset 22 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask22 : Nat := sunMask% [
  "ffffff7ff7g41/7g32/efffffdfffffafffff5g53/7fffefffffffffdg19/efefffef8fffff1fffffdfdg3",
  "1/dg13/eg37/67fffff7ffef67f7ffffffdff7g22/bffbg24/7g31/bfffeffffecfffff4g10/eg20/bbg26",
  "/7f77f7ffffffffd7g16/3g11/73g14/9g10/7g15/bfbg22/c0g54/9fffffff77g10/77g40/dg72/bfbg18",
  "/bffbf9g27/bfbg16/dg55/3f1ff1g11/dg20/7fffaffff33fffff7f5fffbg26/bf3g15/bffffb3f2g10/e",
  "6g22/eg11/e6ffffeg85/eg15/eg25/bfb7fbg41/7g20/eg63/effbffffffeaffffffffeg17/efeg10/bfb",
  "6fffeg243/77f7ffffdg13/efffff7f77g11/7f7g17/7ffffff6ff7f6g41/7g12/efffffdfffefffffffff",
  "cg17/eg11/effeg11/7g93/7ffffffff7g29/dg20/bfffff3dbg27/3fffffbfbdff7f7g10/d7ffffffff7f",
  "f7g17/bg52/efffeffag14/7fe7g42/bfffff7fffe2g36/7f6ff66fffe67f7ff6ffffff7ffff7g39/bf3g3",
  "6/5ffff71ffffcg26/bff7g68/3ff6ag31/77g62/ef6fff6f67feeffff7g35/7g56/63fag14/57f7g28/dg",
  "13/bffffffffbg35/bffffffffbfffffffdfdg12/7fffffffff7f7fffbdg16/bg34/33f3g17/dg224/bg42",
  "/bffbfffefffffffffefecg21/bffffbg15/"]

/-- Packed bitset 23 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask23 : Nat := sunMask% [
  "ceffef26ffe3cdffc748ffcbffffff89ffcb8cffcb00ffc3f0ffff22fff310ffc301ffe3f8ffdb80ffc322",
  "ffe3ffffff8cffcfffffff89ffefbffffb83ff4500ff49a0ff41fffffffcffc900fff1a2fffb0ffff1ffff",
  "ff40ffe1ffffff80ff412aff63e6ff6f8cffcd01ff65cdffffefffefc7ff654fff4d65ff4545ffc7dfffdd",
  "45ff454fffff45fff555ff45ffffc5efffffc5ff456fff67ffffffcdffcd45fff58cffef27ff6f85ff458c",
  "ffcdffffff8fffdf8fffed04ff450cfffd26fff714ff5d84ffc58cffed8fff4526ff67a6ff6f9effcd84ff",
  "67fffffffeffeb89ffc9eaffefa8ffcf99ffdf9dffd988ffcfaefffbfffffff8fff988ffc989ffc9f8ffcd",
  "faffebeeffef8cffcd8affe988ffef26ff638fff4100ff49a0ff4189ffcb8cffcd20ff4111fff900fff110",
  "ff4140ffcff8ffc9ffffff22ff63a2ff6f8cffcdf8ffe9ffffff6fff67efff4ddfffcf6fff454fff67cfff",
  "cd4fff456fffff5ffff5ffffffcffff5cfffcfdfff4d7fff77efffefcfffcd4fff65fffffff7ff6391ff41",
  "00ff6930ffc901ff43ccffcd8ffff900fff900fff1ffffff2affe3f8ffc990ff41ffffffe6ff6f8cffcd22",
  "ff63fcffefffff63f5ff51f4ff49f5ff41f7ff43fdffd9fcffc9fdfff9f5fff1f4ff49f4ffc1ffffc9f4ff",
  "49feff6ff6ff6ffcffcdfdfff9ecffff7fff7ba9ffe920ffed20ff6925ff7bg13/9fff9g12/20ffe9e9ffe",
  "9a0ff6922ff6ba3ff6feeffedffffffcfffef6fff67cfff474fff4fffffff4fff47cfffcf5fff474fffffc",
  "ffff77fff4f4fffc7cfffcfefff576fff67efffefdfffdf4fffef98ffffbeffeb89ff41fffffff1ff5105f",
  "f438cffc951ff538ffff900fff110ff6900ffcf88ffd980ff4f22ff63a3ff6f8effcd02ff61f9ffeff7ffe",
  "3f1ff69f3ff69f1ff61ffff6ffdffe9f9ffe9fffffdf1fff1f5ff65fffffff9ffe9fffffff3ff63f3ff7ff",
  "dffedf1ff61f8ffefffff63fffffff0ff4df0ff45f1ff43fcffc9f0ff41f1fff9f0fffff1ff51f0ffc1fcf",
  "ffdf4ffc5faffefffff6ffcffcdf0ffe1g108/88ffef26ff6383ffc100ff59ffffff01ff439cffc900ff41",
  "0ffff900fff1f2ff41ffffff8fffcba2ff6322ff63a2ff7f8fffcd01ff61ffffffaffffb89fff988fff9a8",
  "fff98ffffbfefff9f8fff988fff988fff998fff988fff98bfff98cffffbafffbaeffff8cfffd88g10/a6ff",
  "6785ff5198ffcda2ff67fffffffcffc988fff9a0ffff80fff1b0ff41a2ffef88ffc9c0ff41affff3a2ff6f",
  "ccffcd80ff69eeffff26fff3a3fff3f6ffff2afff3f3fffbaefffb2ffff7ffffff22fffbfafff3g12/a2ff",
  "f3aafffbg12/62fff3bfffff2effe3ffffff2bffebaaffeb2fffe3aeffeb2affe3faffff3bfff33affe3g1",
  "2/aaffe33bfff3aaffefffffff2afff3ffffff26ff6381ff4164ff4d30ff4101ff438cffdd1fff4f00fff9",
  "04fff114ff4102ffc1a8ffc980fff5ffffffe6ff6f8cffcd08fff5ccffefafff7785ff4515ff5f24ff458d",
  "ffcfccffcd14ff4704fffd14fff514ff4d04ffff8cffeda6ff6f26ff77ffffff9dffdd84ff65ccffef37ff",
  "7381ff4104ff4920ff4123ff638cffcd00ff4340fff911ffff12ff4104ffc3cfffcd80ff4166ff67a2ff6f",
  "8cfffd01ff61g109/efffff6ffe3f1ff71f0ff7ffffff1f1ff67fdfff9f0ff65f0fff9f0fff1f0ff65f6ff",
  "fff8ffe9ffffe9f6ff67f2ffffffffedfffff998ffef36ff6791ff41ffffff30ff4111ff43ffffff11ff61",
  "7fffffb2fff310ffc1ffffff98fffbb0ff5133ff73b3fffffcffcd12ff61aaffefeeffefc9ffc988ffc9bb",
  "fff989ffcb9dffd9ffffff88fff9c8fff9ffffebccffcfccffcd88ffc9faffebg12/89ffe9f8ffefffff63",
  "f3ff43f0ff6bffff4bf5fff3fcffcbf0ff53f5fffff0fff3f0fff3f0ffc3f8ffcffffffff2ff63f2ff6ffc",
  "ffcff1ff6f8cg10/95ff4126ff6b24ff410dff438cffc914ff4114fff904fff114ff418dffc98dffc9d4ff",
  "4526ff63e6ff6f8effcd0ffff1ffffffaeffebddffcdffffffa8ffdf89ffcb8cffd988ffc988ffffaefffb",
  "bbffebaaffef88ffcdfcffc9baffebbbffff8cfffdfaffeb"]

/-- Packed bitset 24 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask24 : Nat := sunMask% [
  "ccffef26ffe3c5ffc700ffcbffffff01ffc38cffcb00ffc3f0fffb22fff310ffc301ffe3f8ffdb80ffc322",
  "ffe3ffffff8cffcfffffff89ffefbffffb81ff4100ff4920ff41fffffffcffc900fff122fffb0ffff1ffff",
  "ff00ffe1ffffff80ff4122ff63e6ff6f8cffcd01ff61cdffffefffefc5ff654fff4d65ff4545ff47ddffdd",
  "45ff454fffff45fff555ff45ffffc5efffffc5ff456fff67ffffffcdffcd45fff58cffef27ff6785ff458c",
  "ffcdffffff8fffdf8fffed04ff4504fffd26fff714ff5504ffc58cffed8fff4526ff67a6ff6f9cffcd04ff",
  "67fffffffeffeb89ffc9aaffefa8ffcf99ffdf9dffd988ffcfaafffbfffffff8fff988ffc989ffc9f8ffc9",
  "faffebeeffef8cffcd8affe988ffef26ff638fff4100ff4920ff4189ffcb8cffc900ff4111fff900fff110",
  "ff4100ffcff8ffc9ffffff22ff63a2ff6f8cffcdf8ffe9ffffff6fff67cfff45dfffcf6fff454fff67cfff",
  "cd4fff456fffff5ffff5ffffff4ffff5cfffcfdfff457fff77efffefcfffcd4fff65fffffff7ff6391ff41",
  "00ff6930ff4101ff43ccffcd8ffff900fff900fff1ffffff22ffe3f8ffc990ff41ffffffe6ff6f8cffcd22",
  "ff63fcffefffff63f5ff51f4ff49f5ff41f5ff43fdffd9fcffc9fdfff9f5fff1f4ff41f4ffc1ffffc9f4ff",
  "41f6ff6ff6ff6ffcffcdfdfff9ecffff37ff7ba9ffe920ff6920ff6921ff7bg13/1fff9g12/20ffe9a9ffe",
  "9a0ff6922ff6ba3ff6fecffedffffffcfffef6fff67cfff474fff4fffffff4fff47cfffcf5fff474fffff4",
  "ffff75fff4f4fffc7cfffcfcfff576fff67efff6fdfffdf4fff6798ffffbeffeb81ff41fffffff1ff5101f",
  "f438cffc911ff538ffff900fff110ff6100ffcf88ffd980ff4f22ff63a3ff6f8cffcd02ff61f9ffeff7ff6",
  "3f1ff61f1ff69f1ff61ffff6ffdffe9f9ffe9fffff9f1fff1f5ff65fffffff9ffe9fffffff3ff63f3ff7ff",
  "dffedf1ff61f8ffefffff63fffffff0ff49f0ff41f1ff43fcffc9f0ff41f1fff9f0fffff1ff51f0ffc1fcf",
  "ffdf4ff45faffefffff6ffcffcdf0ff61g108/88ffef26ff6381ff4100ff59ffffff01ff439cffc900ff41",
  "0ffff900fff1f0ff41ffffff8fffcba2ff6322ff63a2ff7f8fffcd01ff61ffffffaffffb89fff988fff9a8",
  "fff98ffffbfcfff9f8fff988fff988fff998fff988fff989fff988ffffbafffbaaffff8cfffd88g10/a6ff",
  "6381ff5198ffc9a2ff63fffffffcffc988fff980fffb80fff190ff41a2ffef88ffc980ff41affff3a2ff6f",
  "ccffcd80ff61eeffff26fff3a3fff3f6ffff22fff3f3fff3aefffb2ffff3ffffff22fff3f2fff3g12/a2ff",
  "f3aafffbg12/22fff3bbffff2effe3ffffff2bffebaaffeb2fffe3aeffeb2affe3fafffb3bfff33affe3g1",
  "2/aaffe33bfff3aaffefffffff2afff3ffffff26ff6381ff4144ff4d30ff4101ff438cffd91fff4f00fff9",
  "00fff110ff4100ffc188ffc980fff1ffffffe6ff6f8cffcd00fff1ccffef2fff7785ff4515ff5f24ff458d",
  "ffcfccffcd14ff4704fffd14fff514ff4504ffff8cffeda6ff6726ff77ffffff9dffdd04ff65ccffef37ff",
  "7381ff4100ff4920ff4123ff638cffc900ff4300fff911ffff10ff4100ffc3cfffcd80ff4166ff67a2ff6f",
  "8cfffd01ff61g109/cfffff6ff63f1ff71f0ff7ffffff1f1ff63fdfff9f0ff61f0fff9f0fff1f0ff61f4ff",
  "fff8ffe9ffffe9f6ff67f2ffffffffedfffff998ffef36ff6391ff41ffffff30ff4111ff43ffffff11ff61",
  "7fffff32fff310ff41ffffff98fffb90ff5133ff73b3ff7ffcffcd12ff61aaffefeeffef89ffc988ffc9b9",
  "fff989ffcb9dffd9ffffff88fff988fff9ffffebccffcfccffcd88ffc9faffebg12/89ffe9f8ffefffff63",
  "f1ff43f0ff6bffff43f1fff3fcffcbf0ff53f5fffff0fff3f0fff3f0ffc3f8ffcbfffffff2ff63f2ff6ffc",
  "ffcff1ff6f8cg10/95ff4126ff6b24ff4105ff438cffc914ff4114fff904fff114ff418dffc98dffc9d4ff",
  "4526ff63a6ff6f8effcd0ffff1ffffffaeffebddffcdffffffa8ffdf89ffcb8cffd988ffc988ffffaafffb",
  "bbffebaaffef88ffc9f8ffc9baffebbbffff8cfffdfaffeb"]

/-- Packed bitset 25 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask25 : Nat := sunMask% [
  "ffffff67fff7fdffff6ffffbfffffffdfffbg19/bfff3f2fffff7fffff8fffbeffff3g25/9g11/bffdff9f",
  "fd9fbffd9g17/9fbfffbfffffbg37/dffdffbg17/7ff6fffffcd7fff67ffffeffffffdf5ff7f7fffff7dff",
  "f577ff6fffffddg10/eg14/dffcdfffffdfffffff7ff6ff7ffeffeffeg20/eff77g11/7f7ff7ffffffffef",
  "fefffff77ffff77ffff7ffeffeff7ff6ffffffffeffefffffffeaffeg14/dfff9f9ffffeeg21/bffffdbff",
  "fffffaffebg24/6fffe7efffef6fff6bg11/beg10/3g11/7ffff6f7fffffffffebg11/7g16/efffffff6ff",
  "f77g12/6ffff56fff77fffffdg12/7ffff5g11/5efffffffff7fffff7g12/d7fff7g11/7ff3ff7f77ff7df",
  "9fff9f9ffdbfdfffdg11/dg19/dffffffff75g19/3ff7bg10/effffffffcff4df7ff67ffff5g14/dffffff",
  "fff7ffffeg17/edfeff6ff7ff7ffcffcdfdfffdffffff7fffffebffff6fffff6afffb7ffffbg41/beffffb",
  "6efffbfbg22/7fff67ffff6fffff6g11/67g11/7g12/7fff6f7ffff7ffffefffffff7fff77g12/7fffefff",
  "fffffeffefffff6ffffffffbffffe7ff6feefffff3ff7feg12/6ff6fffffffeaffffefff6feaffeff3ff7f",
  "ffffefe6ff6ffbfffff7fff7f3ffffffff7ffffffdffff7ffffff9g11/dfffff1f7ff7ffffffffbfffbfff",
  "ffffbff73f3ff7ffffffff7ff7g331/efffffefffffecfffdg11/bfefff9f9fff9fffffffbfff9fafffffd",
  "fffbebffffeg10/bfffffffcfffdf9g10/e7fff7f7ff7ffbffefe3ff6g12/bfbfffff3fffffbfff3f3ff6f",
  "f7fffffbffefefff63effff3g12/efffebfffffffeg11/7ffff6afff7ffffffeeg17/bfffffag16/effff7",
  "feg16/e6g11/efff7fffffffbfffbfafffbfffff3fffffbfffff3fffffffbfffbg29/bg37/dfffdf9fff9f",
  "9fffffffffdfffffff9fffbfffff9g11/9fbg29/dfffdg16/cffffffffcffedffffcffefffdfefffffdg11",
  "/effcffdfffffcffffffffeffeg11/dffdfffffedfdfffff7ff77f5ff5f6cff5fe3ff5163ff73fffffff1f",
  "ff3eefffd7dffff76ffff77ffffffffcfefff6f66ff67f7fffffffffd61ff69g115/7fff7fdffffffff7g1",
  "1/67fffffff7fff7fdfffffffff7f7g38/effffffff9g11/1g10/71ff6175ff67fffffff1g11/bfffb76ff",
  "eg18/173ff73g10/ef72ff6dg13/dffdffdfffdfffffdf9ffdbfdfff9fffffff9fff9fbg17/dffdffffffd",
  "fbfffbg13/9fff9g10/67g10/6fffffcbfffff3fffffbf6ff7ff7fffffffff3f6ffffffffdbffffdffffff",
  "ff7ff73f7ff7ffeffcff7ff6g17/ef66ffeb66ffd5ffffc3fffffff6fff176fffdg16/d9ffffcfffffed6e",
  "ffeff7fffffeffff6ffff9g13/dffeg13/e9ffebecfff9fcfff9eag11/bffefffffffecffeffffffffeffe",
  "bg13/affef"]

/-- Packed bitset 26 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask26 : Nat := sunMask% [
  "g18/7g12/dg23/bfffff2fffff7fffffdg35/9g17/dg29/bg101/5ffff7fffff7dffff77g65/eg23/eg17/",
  "7g41/7g22/eag17/dfffff9ffffeeg35/eg88/7g167/7g108/eg65/eg34/ebffffefffffeag52/eg35/7g7",
  "7/7g17/7g30/bfffff7g29/7g11/bg11/bg17/7g455/cg17/efffff9g17/ag52/eg17/eg53/efffffeg17/",
  "eg29/eag10/eeg23/ag16/effffffeg16/e6g11/eg11/bfffffeg29/bg185/eg17/efffffdg11/eg11/eg1",
  "1/eg47/bg17/3g17/7g41/7g119/7fffffdg29/7fffffdg82/7fffff75g11/1g16/76g22/77g16/76g17/d",
  "fffffdg11/9fffffdg113/6fffff7g11/6g41/7g23/efffffeg23/eg35/eg53/9g11/cffffeag11/bg23/e",
  "g17/effff"]

/-- Packed bitset 27 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask27 : Nat := sunMask% [
  "g18/7g36/bfffff2fffff7fffff8ffffeg30/9g23/bg23/bg47/dg53/5ffff7fffff7fffff77g89/eg53/e",
  "fffff7g11/eg10/eg18/dfffff9ffffeeg70/eg23/eg29/7g65/7fffff7g23/7g71/7ffffff9fffffbffff",
  "fdg35/dg29/7g29/7g59/efffff7g28/ebffffefffffeag52/efffffeefffffbg22/7g77/7g17/7g30/bff",
  "fff7g29/7g11/bg11/bfffff3g11/7g473/efffff9g11/bfffffafffffdg29/cfffffdg10/eg17/eg53/ef",
  "ffffeg17/eg29/eag10/eeg17/bfffffag16/effffffeg16/e6g59/bg185/cg11/efffffeg17/eg11/eg23",
  "/dg35/3fffff3g11/3g17/7g23/7g17/7g125/dg29/7fffffdg11/7g59/dg29/dg59/eg35/bfffffdg17/b",
  "g17/dg29/dg47/6g17/6g29/7fffffefffff7g29/6g23/eg35/efffff7fffffeg23/dg17/bfffffdfffffd",
  "fffffbg11/bg46/"]

/-- Packed bitset 28 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask28 : Nat := sunMask% [
  "ffffff66fff3ffffff6g12/bfffbfeg16/63fff772fffff3fff3ffffffe2ffff73g10/eg12/9g14/cff4ff",
  "cff0ffcg20/2fffbfffff1g25/effeff6ffeffeffcff7ffeg23/4fffffffcfffdfdffffdg12/4ffff577ff",
  "6fffffe5ffffffcdffddg18/67g10/6fffef87ffef8effefffffff8fffff9ffffdffffff0ffffd26fff71f",
  "ff7f86ffe5ffffff9fff6526ff7fa6fffffeffede7ff6ffffffffeffebcdffcfeeffefafffcfbbffff9dff",
  "fbffffffaeg11/8ffff88ffcbfffffff8ffcffbfffbeeffefffffffefffeg13/afffff27ff6fffffffbbff",
  "fbbg11/b3fffb6efff7f2ffff62ffeg13/66ffffa2g28/efff7fdfffff6fff75efffffcffffdffffff6fff",
  "ff5ffff5g11/5g10/7dffffffefffffdffffdg13/7fff391ff5f57ff7ff9ffd99bffdfddfffdfffffff5ff",
  "fd33fff3g18/91ff51g34/e7f5ff5ffcff4ff7ff63g11/dfffffffdfffff5fff1fcff4ff5ffd5fffffffcf",
  "fcdfeff6ff6ff6ffcffcdg12/7fffffabffef6fffffbbffff3fff7g14/bg16/eeffefffffffaaff6f2eff6",
  "g25/7ffff7ffff4f5fff4fffffff5fff5fdg11/dfffffdffff77fff4f7fffe7g10/5f7fff6fffffffdfffd",
  "f7fffeffbfffffeffeba9ff4ffffffff9ffd927ff5f9dfff9ffffff8ffff922fff333ff7f19ffdfffffffa",
  "2ff6faaffeba3ff6fcfffcd66ff6ffdffffffffe3f5ffffffffeff5ffe5g11/9g11/df1fff1f5ffeg20/3f",
  "febfffffffdffedf7ffeffbg17/7fffff3fffffffffbg13/3fffbfffffff3fffff3fff3fffffff7fff7fbg",
  "17/7g119/6ffe397ffcf45ff5fffffff0fff539cfff9ffffff0ffffd15fff1f6ff6g13/e6ff6366fffbfef",
  "f7fffffff77ff7fffffffeffffbedffffccffffecffffcffffbfefff9ffffffccfff9fcfff9dcffffccfff",
  "bffffffcdfffffffffbeeffffccfffdg17/7efff7fffffefefffe7g18/eg10/7ffff6fefffefffffffefff",
  "67efffffefff7fffffffeg12/7fff3b3fffff7ffffbbfff3ffffffbffffbg13/bfffbg23/3bbg33/7g13/b",
  "fffbfffffbfefffbg13/bfff3g19/afffbfbfffbg132/efffff8dffff37ffff24ffffcfffffccfffdfffff",
  "f04fffd16fff514g16/a6g16/ddfffdf7fffffdffff7ffff385ff4f05ffffa9ffd923ff73bg17/19ffff17",
  "g16/83ff4167ff6fabffefcdfffd67ffeg119/e7fdfffff7ff7ffffffdf7ff77fffffdfffffffdffffffff",
  "fdf5ff6g20/7ff6g11/effffffff9fffffeffefd9g11/9fff9dbfffbg19/afffbdfffeg14/8fffbfbfffbf",
  "ffffffcffedfeffeffbg10/dfffdf9dffdfbbfffdffffff9dfffdffffff99fffdf9fffdg18/ddfffdfbg23",
  "/bfffffffffbffffdffcff7fffff5bfffff3g19/1fff3f4g23/3ff7bf6ff7ffcffdfffff7ffdg10/d5ff4f",
  "e6ff6fe6ff6fcfffdfdcfffdffffffd4ffffd5g10/edffcdffffffd6ff45eeff6ff7ff7fceffcdeg11/eef",
  "febddffefffffffa8ffff8bfffbccfffdffffffa8ffffaeffffbbffefbeffeg13/baffebg13/effef"]

/-- Packed bitset 29 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask29 : Nat := sunMask% [
  "ffffff66g23/bg23/bfffff2fffff3g10/eg30/9g23/9g23/bg112/7fffff77g143/efffff7g11/eg10/eg",
  "12/bfffffdg10/eeg11/9fffffag17/bg76/7g11/7g53/eg11/6g29/7g78/9fffffbfffffdg83/7g11/7g4",
  "1/7g17/efffff7fffffeg22/eg12/bg41/eg10/efffffeeg28/7g53/7fffff7g17/7g17/7g30/bfffff7g2",
  "9/7g23/bfffff3g29/7g47/7g23/bg17/7g238/7g11/7g17/7fffff7dg28/7eg59/eg23/cfffffdg29/cg3",
  "4/eg53/efffffeg17/eg30/bg29/bg29/bg47/bg29/bg166/efffffeg11/ecg10/ecg10/eeg11/dg16/eg1",
  "8/dg16/7ffffff7ffff6fffffebffff73g22/7fffff77g16/eg12/bg137/dg35/dg11/7g59/dg89/eg41/d",
  "g17/bg113/6g29/7fffffeg35/6g23/6g41/7fffffeg23/dg17/bfffffdg11/bg11/bg23/bg22/"]

/-- Packed bitset 30 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask30 : Nat := sunMask% [
  "ffffff66g29/eg16/7fffff77fffff7g41/bg14/eff4ffeff1g23/3fffbfffff3g43/7ffeg23/4g13/dfff",
  "fdg12/dffff5ffffeg13/cfffdg19/67g23/eg33/dfefff7g23/7fffffff7fffffefffff7g16/ddffdg11/",
  "dfbbffff9dg23/9ffffddg52/afffffefff6fffffffbffffbg12/bffffb7ffff7ffffff7g23/bg29/efff7",
  "fdfffff7g11/dg11/7fffff5g27/7g36/bg13/9fff99bffffddfffdg11/dbbfffbg19/9ffdbg37/dffdffd",
  "ff4ff7ff7bg11/dg13/dfff1ffffcff5fff5fffffffcffcffeff6ff7fffffeffdg19/bfffefffffffbbfff",
  "f3fff7g32/eg10/bbffff2eff6g30/7ffff4f5fff4g11/dfdg11/dfffffdffff77fffdf7ffff7g10/5f7ff",
  "f6g11/df7fffeg14/bg11/bffffbfff7fbg11/bfffffbbfff7b3ffffbbg10/b3ff7fbbffffb3g26/e3fdff",
  "ffffffeff5fffdg11/9g11/df9fff1f5ffeg32/dffeff7ffeg224/7ffe397ffcf7fff5fffffffbfffdbg12",
  "/1fffff5dfff3g19/6ff6bf6fffbg24/effffbedfffffdfffffdffffdffffbfefff9ffffffcffffdfdfffd",
  "dcfffffefffbffffffcdfffffffffbfffffffdfffdg125/3g12/bffffbffffffbg22/bg24/bg34/7g13/bf",
  "ffbg29/3g19/afffbfffffbg138/bg11/35ffffdfffffdcfffdffffff16fffd1efff51g17/b6g17/dfffff",
  "7g10/7ffff387ff4f07ffffbbffd933ff7bg18/1bffff17g16/83ff43ffffffbbg134/effdg17/7ff77g25",
  "/5ffeg20/7g14/eg17/eg18/ddg29/dfffeg35/edffffeg17/dfdfffdffffffdffffff9dfffdg13/bg22/d",
  "dg47/eff7fffff7bfffff3g19/bfff3f6g26/7ff7fffffeffffffff7ffdg14/6ffffffff7ff7g12/dfffff",
  "ff7g17/dfffdfffffff6ff67ffff6ff7fffffefffdg19/dg16/9bg16/bg11/bbffffbg17/bg23/"]

/-- Packed bitset 31 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask31 : Nat := sunMask% [
  "44c45f66a6ef888c4f0f964fffffffa2a66f44f44f88cccf9a8cff63a66f0184cff3f77f008f4fffffff00",
  "e45f10c44f0f9f4f20844f2223f36b2eeac4554506004840004f0204ff000040c8c8ffbbeaeb4100400180",
  "e8004040ffffff84004008404a8c88cf155f5f6000414c4455fffffff6666744444d444544feff445557d5",
  "ccccdfdccdccc54444cdcccc444444464f4f46454454444ff444ff444f6fe446c40080f362e6f28088f104",
  "80f85f80f00284f00080f4a8c8ff98f8f873aaf20380f000c0f000afff1d91f120f0fa0089ff148ff0aff0",
  "f0001053f226e280044304024ac888ca060462100052f8c8cfbaaaeac1004a0186c2084042402f5f12004f",
  "ffffff8040ffffffff3f1153010855f62fe2810f51840848ea2ae20f0c48f1d95188ccff988ac8410c4001",
  "88f0c04840080f4f000f400f6a4f00094f151f5fffffff02185f6226e6aa226f060048428f60020cc08210",
  "409bd9df9aa8c8430042ffffff8bc8f802ff4f02f0f0ffffffaac8cf171f51ffffff88c8d9fbfffb9bd9d9",
  "aeeeeef8c8c88accc88ec8c988c8cfdcccccebeafa8dc8f899d9d9ffffff88f8c888cffbf8c8cf9ccfc8ff",
  "ffff267273ffffffac98e92c106b663263ffffff64fc65bfd9ffbc9ae96530f1a7b1e1355171745f6f2410",
  "e934506f24f06f241f6f64316122a27bffffffa2a263ffffff73b37322a67a62f262bfeaefffffff67e666",
  "afafe2eee66676ef6f33b3f322ef6fffffff66af6222ba6f820475622ff682456506846f42a4651f466c42",
  "f6648accef9b9dfd430c640385f42f6666f22f6ff21f640a446e42a46f8e8fec3204e400f0f16226f28888",
  "f91400f84004f00a04f10210f188c8ff9888f84100f073b3f31551ff644fff0280f00a40fa8040ff444ff4",
  "2048f00401d1eaafeaa889f904f0c854c6c41f95d14040c088c8dfff8acc5911d11180c0ffffff000fcf00",
  "00c0g12/040fc8fffffff0f0f1ff26f2f00ff1f400f8f002fffe8cf8f000fffdccfff999fffffffff1f0f0",
  "f040f0f02ffff000f0f848fff000fff50ff0f100f0g108/0440d1eefeea8040410f404848604f8acec8104",
  "040ccfcdfbaebef51555141c0c1004040004f4f0060400f404b08404ffcdfc8205040ffffff6626e2c4c44",
  "5f44f4c4400404f04c0460040ecc8efdc89c8ffffffc582c0666262460fcfcc88cf76626add99ff551f51e",
  "4104077f7f7ffffffe6f6676ff67f76f6e766f66766f667fffffffefeff67f7e767f6e766ff6766ff6f67f",
  "e6766f66f66f66ff6ff6766f6ff33f15173b7f39331ff1733595335711335511335519bf9ffdfb9dffbb9f",
  "9ffffff13715f133f5f1f315593795b5775dfffffffbbb9d94000d1e626e28000c18400e8f106c0028cc09",
  "9b9d989c8cfdcccfc4500d0ffffff0040c011ffdf0020cf00c0ca44c4cf040fc5300fc06223736226e2e26",
  "263ffffff733773622f6a622f66faeaeffafbea6322627ff3f3626266632f6fffffff73f37b66666f663f6",
  "2622ff210f0d3722fe3b000cfffffff5104cf160fc01000c099d9dfb888c95100c11f8fd8ffffff902fcf7",
  "262ef3262ea5080cf140fc0b010cfc40855efa6f7a2226f84004cc888cc8a8cccc44544c8c8cf9999ddc1f",
  "0548380c49151f58f0f4fd0ff44ffffff88004f840f4fff55d50000f362a6f28020f10400ffc000ff020cf",
  "09113f199d9ffd888f8632af223afff4f54f4444fff0000ff004ffa0041ff864ff4a8f8f8f00051f226e2f",
  "888c9fc88cff04040f20440f00040fccccff888c8f12040f1a2c0fffffff02f4ffffffff444fefaafeff40",
  "f40ff00401fc8517feee69fd8415fc8485fdc401ffc501fc8409ff8ffdffccedfff411ff8c0ffffff1fef4",
  "f1fc852ffc85a1fcf4f1fef403fc8c0ed445deb66e6a90fc5cdf44ef90044ffffff9d1355ffffffff99ddc",
  "90244ffffffbb62668d4f4f89004499515fcf4f5ffd0f44f9404g13/a008c32e226a7511512e04f0202040",
  "a8c8cfffe8c8f322622182c2204f40200f4fffffff20444e20406f240fc06f8040444f75ffffffc44c65g1",
  "2/464c64cf4c64ccceeffdddff4d4d6f4fccef444c64454f6f444fe44fcc6e444c6f444f64ffffff281051",
  "6a26e28880411c0248480f4f8a0f40cc44448cc9cfbf88e849114f8980c0084840080fffffffff1c404f08",
  "0f5fffffff690040"]

/-- Packed bitset 32 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask32 : Nat := sunMask% [
  "44c45f62a6ef80844f0f844fffffff22a66f44f44f88cccf988cff63a66f0184cff3f77f008f4fffffff00",
  "c44f00844f0f8f4f20844f2222736226e2c4444504004840004f0204ff00004088c8ffbaaaea4100400180",
  "c0004040ffffff00004000404a8888cf151f5f200040444455ffffffe6666744444c444444f6ff44555555",
  "cccccfdccccc454444cdcccc444444444f4f44444444444ef444ff444f4f6444440080f162a6f28080f104",
  "80f84f80f00284f00080f088c8ff98f8f863a2f20180f000c0f0008fff1191f100f0fa0080ff048ff02ff0",
  "f0000053f226e280004304004ac888ca020442000042f8c8cfbaaaea4100420180c2004042000f4f00004f",
  "ffffff0000ffffffff3f1153000851f22ee2800f41040848622a620f0c40f1195188c8ff9888c841084001",
  "88f0004840000f4f000f400f484f00084f151f5fffffff02005f6226e2a2226f060048420f400204400200",
  "409bd9df9a88c8430040ffffff8ac8f802ff4f02f0f0ffffff8a88cf171f51ffffff88c8d9fbfffb99d9d9",
  "aeeaeaf8c8c88accc888c8c888c8cfdcccccebeaea89c8f899d9d9ffffff88f8c888cffaf8c8cf8ccfc8ff",
  "ffff263273ffffffac98e9241069663263ffffff64f465bdd9ffbc98e96510f12590e1355171645f6f2410",
  "6124506b24f06f241f6f24106122a273ffffffa2a263ffffff73b37322a66222f262afeaefffffff67e666",
  "2fafe266e66666ef6f33b37322ef6fffffff26af6222a26f020475622fe682046506046f4204640f046402",
  "f4648accef9b9dfd4304640384e42f6666f20f6ff20f6402446e02046f8e8fec22046400f0f16226f28888",
  "f90400f84000f00204f00000f088c8ff9888f84100f033b3f31151ff444fff0000f00040fa0000ff444ff4",
  "2000f00000d1eaaeea8888f904f0c84444c41f15d10000c088c8cf9f88c85111d10180c0ffffff000fcf00",
  "00c0g12/040fc0fffffff0f0f1ff26f2f00ff1f400f8f000fffa8cf8f000fffcccfff999fffffffff1f0f0",
  "f040f0f00ffff000f0f040fff000fff40ff0f000f0g108/004051eaeeea8040410f404840404f8accc8004",
  "040ccfccfbaeaef51515101c0c0004040004f4f0040400f404a00404ffccfc8204040ffffff6626e2c4444",
  "5f44f4c4400404f0440440040ccc8cfdc88c8ffffff4580c0666262440f4fcc88cf66626add99df551f516",
  "4004077f777ffffffe6f6676ff66f66f66766f66766f667fffffffefeef67f66767f6e766ff6766ff6f66f",
  "66766f66f66f66ff6ff6766f6ff13f1517337f39331ff1731595331511335511331519bf9df9bb9dfdbb9d",
  "9ffffff13715f133f5f1f315113715b57755fffffffbbb9d90000d16226e28000c10400c8f000c00204c09",
  "999d988c8cfdcccfc4100c0ffffff0040c011ffdf0000cf0040ca4444cf040fc0200fc06222736226e2e22",
  "263ffffff733373622f62622f62eaeaeffafaea6322627fb3f3626262622f6fffffff73737b66666f662f6",
  "2622ff210f0d1722fe29000cfffffff5000cf120fc01000c099d9df9888c85100c01f8fc0ffffff100fcf3",
  "222ef3262ea1000cf140fc03000cf800055ef26e6a2226784004cc888cc8a8cccc4444488c8cf9999ddc1f",
  "0448180c49151f58f0f4f80ff44ffffff80004f840f4fff55550000f16226f28000f10400ff4000ff0204f",
  "01111f199d9ff9888f86322f223afff4f44f4444fff0000ff004ffa0000ff040ff0a8f8f8f00051f226e2f",
  "888c9fc88cff00040f20440f00040fccccff888c8f10040f180c0fffffff00f4ffffffff444fefaafeff40",
  "f40ff00401fc8517feee29fc8411fc8485fc8401ffc401fc8409ff8ffdffccc5fff401fc8c0ffffff1fcf4",
  "f1fc840ffc84a1fcf4f1fcf403fc840cd4455eb26e6890f45cdf44cf90044ffffff991155ffffffff99ddc",
  "90044ffffffab6266890f4f89004499515fcd4f4ffd0f44f9004g13/a0004126226a7111512204f0200040",
  "a8c8cfbf88c8f322622180c0204f40200f4fffffff20404a20004f240f402f0040444f75ffffffc44c65g1",
  "2/464c644f4c64ccccefddddfd454c6f4fccef444c64444f6f444f644f4c6e444c6f444f64ffffff080051",
  "6a26e28800410c0048480f4f0a0f404c444488c8cf9f88c849004f0980c0084040080fffffffff08404f08",
  "0f4fffffff280040"]

/-- Packed bitset 33 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask33 : Nat := sunMask% [
  "44c45f66a6ef888c4f0f964fffffff22a66f44f44f88cccf9a8cff63a66f0184cff3f77f008f4fffffff00",
  "e45f10c44f0f9f4f20844f2223f36b2eeac4554506004840004f0204ff000040c8c8ffbbeaeb4100400180",
  "e8004040ffffff84004008404a8c88cf155f5f6000414c4455fffffff6666744444d444544feff445557d5",
  "ccccdfdccdccc54444cdcccc444444464f4f46454454444ff444ff444f6fe446c40080f362e6f28088f104",
  "80f85f80f00284f00080f4a8c8ff98f8f873aaf20380f000c0f000afff1d91f120f0fa0089ff148ff0aff0",
  "f0001053f226e280044304024ac888ca060462100052f8c8cfbaaaeac1004a0186c2084042402f5f12004f",
  "ffffff8040ffffffff3f1153010855f62fe2810f510408486a2ae20f0c48f1d95188ccff988ac8410c4001",
  "88f0c04840080f4f000f400f6a4f00094f151f5fffffff02185f6226e6aa226f060048428f60020cc00210",
  "409bd9df9aa8c8430042ffffff8bc8f802ff4f02f0f0ffffffaac8cf171f51ffffff88c8d9fbfffb9bd9d9",
  "aeeeeef8c8c88accc88ec8c988c8cfdcccccebeafa8dc8f899d9d9ffffff88f8c888cffbf8c8cf9ccfc8ff",
  "ffff267273ffffffac98e92c106b663263ffffff64fc65bfd9ffbc9ae96530f1a7b1e1355171745f6f2410",
  "e934506f24f06f241f6f64316122a27bffffffa2a263ffffff73b37322a67a62f262bfeaefffffff67e666",
  "afafe2eee66676ef6f33b3f322ef6fffffff66af6222ba6f020475622ff682456506846f42a4651f466c42",
  "f6648accef9b9dfd430c640385f42f6666f22f6ff21f640a446e42a46f8e8fec3204e400f0f16226f28888",
  "f91400f84004f00a04f10210f188c8ff9888f84100f073b3f31551ff644fff0280f00a40fa8040ff444ff4",
  "2048f00401d1eaafeaa889f904f0c854c6c41f95d14040c088c8dfff8acc5911d11180c0ffffff000fcf00",
  "00c0g12/040fc8fffffff0f0f1ff26f2f00ff1f400f8f002fffe8cf8f000fffdccfff999fffffffff1f0f0",
  "f040f0f02ffff000f0f848fff000fff50ff0f100f0g108/0440d1eefeea8040410f404848604f8acec8104",
  "040ccfcdfbaebef51555141c0c1004040004f4f0060400f404b08404ffcdfc8205040ffffff6626e2c4c44",
  "5f44f4c4400404f04c0460040ecc8efdc89c8ffffffc582c0666262460fcfcc88cf76626add99ff551f51e",
  "4104077f7f7ffffffe6f6676ff67f76f6e766f66766f667fffffffefeff67f7e767f6e766ff6766ff6f67f",
  "e6766f66f66f66ff6ff6766f6ff33f15173b7f39331ff1733595335711335511335519bf9ffdfb9dffbb9f",
  "9ffffff13715f133f5f1f315593795b5775dfffffffbbb9d94000d16626e28000c10400e8f106c0028cc09",
  "9b9d989c8cfdcccfc4500d0ffffff0040c011ffdf0020cf00c0ca44c4cf040fc5300fc06223736226e2e26",
  "263ffffff733773622f6a622f66faeaeffafbea6322627ff3f3626266632f6fffffff73f37b66666f663f6",
  "2622ff210f0d3722fe3b000cfffffff5104cf160fc01000c099d9dfb888c95100c11f8fd8ffffff902fcf7",
  "262ef3262ea5080cf140fc0b010cfc40855efa6f7a2226f84004cc888cc8a8cccc44544c8c8cf9999ddc1f",
  "0548380c49151f58f0f4fd0ff44ffffff88004f840f4fff55d50000f362a6f28020f10400ff4000ff020cf",
  "01113f199d9ffd888f8632af223afff4f54f4444fff0000ff004ffa0041ff864ff4a8f8f8f00051f226e2f",
  "888c9fc88cff04040f20440f00040fccccff888c8f12040f1a2c0fffffff02f4ffffffff444fefaafeff40",
  "f40ff00401fc8517feee69fd8415fc8485fdc401ffc501fc8409ff8ffdffccedfff411ff8c0ffffff1fef4",
  "f1fc852ffc85a1fcf4f1fef403fc8c0ed445deb66e6a90fc5cdf44ef90044ffffff9d1355ffffffff99ddc",
  "90244ffffffbb62668d4f4f89004499515fcf4f5ffd0f44f9404g13/a008c32e226a7511512e04f0202040",
  "a8c8cfffe8c8f322622182c2204f40200f4fffffff20444e20406f240fc06f8040444f75ffffffc44c65g1",
  "2/464c644f4c64ccceeffdddff4d4d6f4fccef444c64454f6f444fe44fcc6e444c6f444f64ffffff281051",
  "6a26e28880411c0248480f4f0a0f404c44448cc9cfbf88e849114f8980c0084840080fffffffff1c404f08",
  "0f5fffffff690040"]

/-- Packed bitset 34 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask34 : Nat := sunMask% [
  "fffeff66f7ffcffefffff6g14/defefffffffffefeff6ff6ff57fffff7f7fff6g10/e6f6ff7ff7ff4fffff",
  "66ffffffeff3ff3fefff5765f6466ff13f7ffffffffcfef9f8cefffbfefbffe663ffc6eg14/42661fb777b",
  "fefefff75f7ff7766ffdfe75fffffff76667cf6f4g13/ddfffdcdefdfffffffcfe645ddefcffffffff77f6",
  "f4f77e5f7f76g13/e7f6fffdcaf36fe7ff818ff18cfag14/9d9bfdb9dbff9bfaf973faf35ff7ffa2e3f388",
  "bfff1fb3ffaaf3fb22bbff56cff5eff6ffffdbfbffbffbdddfdfbfbbffdfffdfffffff9dbffbf9dbdfffff",
  "ffd9dbdbfddfff99dfdbd9ffdf9bbbdfffffffbbg28/814f59854b4ffbfbfbfffffffddbfdf8cefffafad9",
  "45ce5555ceffc0cae9885f4g13/a27b6g25/ef667ff6465f57df7fffffffcedeffdfdfdfdefedf57dfffff",
  "ffffcfeeffc6ff5fcef6g14/575f5ffffffffddffdfffffb9bdfd9fffffff9fff9ffffffdfdff99fdfdfdf",
  "ffddfbfffbddffffbbfffbfffffff9ffd9bg26/a73ffffffeddfffae9f6f773b73ffffffedfefdffffffff",
  "fbff65f2f1f7f7ff355ff1f45f6f2432e9ff726f26f26f655f7f677f6ffbfb7fffffffbff263ffffff7bbb",
  "73g24/efe667ffefefeef6e7feff6ffbb3f3aaef6fffffff6eef67eefeefffcf7566fff79747658e866g13",
  "/cefefd8eefff9fffff47ce6557c7ff2f66e7f6ff6ff63f6faeef6f66bfffcecfed7677effbfaf1eeefff8",
  "98ef99c02ff591fffffffff9f9bf998faffffffff63f2f377f7ff1553ffe4dffff2a2f1baf2fbffffffc45",
  "ff5eefeffffcbf1fffffff98bf9fcf2eff5g12/caf9f9cafffffafdf9d3f1f5d6effffffff47feg20/44fe",
  "ffffffffbfff3fff7f3fffffff62efff33g10/eag10/bg11/7fffffaeefbf67ffff236f3fafeffff76fff7",
  "6ff7f77eg112/ebf3feffeb934349cf4f4f597f5g13/eeffffbafbfff1df51f5f7cfffffff8f5fff806341",
  "afe3eb6af37fffffff77777fffffffeeafebcdefcdfcefcfddffddfffffffefff9edffffdeffd9ffffffdd",
  "efcfeeefefcfbfcfecefcffffffbffbfffddffddg11/7ffffffe7f667ffff7f77fff7ffffffeefefffffff",
  "ffefefff7f7e7fffffff6ffefe7ff6f67fe67e6f7ff66f66ff6ffe766f6fffbfff1f7b7f3d7fffff7f7fff",
  "3fff1ffffff9fbfffdg12/bfff9g12/93ffff9f37f5b37fffff77g15/dcff5f73ff3fffffff5fffffbfffb",
  "fffffffdbff9f9cfdffffffff5dfd1fffffff17fd1fffffff0ffcff2efebf6ffeff65fc5f67feffbef7367",
  "2fe3e36f63fffffff3bf73ffffffefag10/bffff63ef677fffff737fffe33f7g13/777f6f67ffe7g14/aff",
  "3b1f2ffffffff511fffffffff9cfff999dbffbffaf951f2f15fcfffffffff983fff72f2ffffffff72f2ff5",
  "55ffdfffffffdcf75efaff7a32f6ff40f4fd99ffdffffffefefffc8g10/c9ff5fd7ffcf915ff5ffffffd2f",
  "f45ffffffaabfefc46f4g116/9ca7bfeefebf98ae9ffffffffdb71ffffffffbbf9fcceg11/371f5f6effff",
  "ffff8bfeffffffff6e6fffabffff6ff67fff77fffcff9ffefef9fdbc9fffaffffdfd9ffffff9fcaf99ffaf",
  "ffffefffffffbdfffcfffffff9g14/bfbffffefdfefcdfffeeffdff7dg10/ddddf75ffb3b55ffffff9dbff",
  "dg12/d9f355ffffffbb7ff79dffdf993355bb737fff7f7fffffffff777g110/dcff5ffffffc54ef7g18/cf",
  "cefdcfceffffffff5ddfffdfceff755ff5e55fff566ff5ffeefff77fffcecffdfffffff9faffffafffddef",
  "cdffffffdfbfdfffffffdceefffcefdfbffafffffbefffeeefbeeaef98bfffffffffbfeaeg19/"]

/-- Packed bitset 35 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask35 : Nat := sunMask% [
  "fffeff66f7ffcffefffff6g14/defefffffffffefeff67f6ff57fffff7f7fff6g10/e6f6ff7ff7ff4fffff",
  "66fffffbeff3ff3fefff5765f6466ff13f7ffffffffcfef9f8cefffbfefbffe663ffc6eg14/42661fb777b",
  "fefefff75f7ff7766ffdfe75fffffff76667cf6f4g13/ddfffdcdefdfffffffcfe645ddefcffffffff77f6",
  "f4f7765f7f76g13/e7f6fff9caf36fe7ff818ff18cfag14/9d9bfdb9dbff9bfaf973faf357f7ff22e3f380",
  "bfff1fb3ffa2f3fb22bbff56cff5eff6ffffdbfbffbffbdddfdfbfbbffdfffdfffffff9dbbfbf9dbdfffff",
  "ffd9dbdbfddfff99dbdbd9bfdf9bbbdfffffffbbg28/814f51854b4ffbfbfbfffffffddbfdf8cefffafad9",
  "45ce5555ceffc04ae1885f4g13/227b6g25/ef667ff6465f57df7fffffffcedeffdfdfdfdefedf57dfffff",
  "ffffcfeeffc6ff5f46f6g14/575f5ffffffffddffdfffffb9bdfd9fffffff9fff9ffffff9fdff99fdfdfdf",
  "ffddfbfffbddffffbbfffbfffffff9ffd9bg26/a73ffffffeddfffae1f6f773b73ffffffedfefdffffffff",
  "fbff65f2f1f7f7ff355ff1f45f6f2432e9f7726f26f26f655f7f67776ffbfb7fffffffbff263ffffff7bbb",
  "73g24/6fe667ffefefeef6e7feff6ffbb3f3aaef6fffffff6eef676efe6fffcf7566fff797476586866g13",
  "/cefefd8eefff9fffff47ce6557c7ff2f66e7f6ff6ff63f6fae6f6f66bfffcecfed7677effbfaf1eeefff8",
  "98af99402ff511fffffffff9f9bf998faffffffff63f2f377f7ff1553ffe45ffff2a2f1baf2fbffffff445",
  "ff5eefeffffcbf1fffffff98bf9f4f2eff5g12/caf9f9cafffffafdf9d3f1f5d6effffffff47feg20/44fe",
  "ffffffffbfff3fff7f3fffffff626fff33g10/eag10/bg11/7fffffaeefbf23ffff236f3fafeffff36fff7",
  "6ff7f776g112/ebf3feffeb9343418f4f4f597b5g13/eeffffbafbfff1df51f5f7cfffffff8f5fff006341",
  "af636b2af37fffffff77777fffffffeeafebcdefcdfcefcfddffddfffffffefff9edffffdeffd9ffffffdd",
  "efcfeeefefcfbfcfecefcffffffbffbfffddffddg11/7ffffffe7f667ffff7f77fff7ffffffeefefffffff",
  "ffefefff7f7e7fffffff6ffefe7ff6f67fe67e6f7ff66f66ff6ff6766f6fffbfff1f7b7f3d777fff777fff",
  "3fff1ffffff9fbfff9g12/bfff9g12/93ffff9f37f5b37fffff77g15/dcff5f73ff3fffffff5fffffbfffb",
  "fffffffdbff9f9cfdffffffff5dfd1fffffff17fd1fffffff0ffcff2efebf6ffeff65fc5f67feffbef7367",
  "2fe3e36f63ffffff733f73ffffffefaffffbfffffbffff63ef677fffff737fffe33f7g13/777f6f67ff67g",
  "12/7f2ff3b1f2ffffffff511fffffffff9cfff999dbffbffaf951f2f15fcfffffffff903fff72f2fffffff",
  "f72f2ff555ff5fffffffdcf75efaff7a32f6ff40f4fd99ffdffffffefefffc8g10/c1ff5fd7ffcf915ff5f",
  "fffffd2ff45ffffffaabfefc46f4g116/9ca73feafebf98ae9ffffffffdb71ffffffffbbf9fcceg11/371f",
  "5f6effffffff8bfeffffffff6e6fffabffff6ff67fff77fffcff9ffefef9fdbc9fffaffffdfd9ffffff9fc",
  "af99ffafffffefffffffbdfffcfffffff9g14/bfbffffefdfefcdfffeeffdff7dg10/d5ddf75ffb3b55fff",
  "fff9dbbfdg12/d9f355ffffffbb7ff79dffdf993355bb737fff7f7fffffffff777g110/dcff5ffffffc54e",
  "f7g18/cfcefdcfceffffffff5ddfffdfceff755ff5e55fff566ff5ffeeff777fffcecffdfffffff9faffff",
  "afffddefcdffffffdfbfdfffffffdceefffcefdfbffafffbfbefffeeefbaeaef98bfffffffffbfeaeg19/"]

/-- Packed bitset 36 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask36 : Nat := sunMask% [
  "ffffff66ffffeg41/6g12/7fffffeg11/7ffff7fffffeg27/e5feffeff1g17/8fffffbfffbfffffbffffeg",
  "17/e3fffffffefffff7fffff7ffeffdg16/cfff4g19/cdffdfffffffcffff5ddffcffffffff7ff7f4ffff5",
  "g18/e7g10/6fffffabfffdbg29/bbfff97bfffb7fffffb2fffbafffff3fffffeeffff26fffff6g21/bddff",
  "dfbfffffdfffdg14/9ffdg14/dffffddffffd9ffdf9bffdfffffffbbg28/affffba7ff6ffffffbg13/efff",
  "ffffffb6ffff7f7fffff6ffffffff7g13/aeffeg25/efff7fffffdf7fff7g13/dfffdfffffff5g21/5g19/",
  "5fffdg18/b9bffd9fffffff9fffbg12/9fffffdffffdfbfffbffffffbbg11/9ffd9g28/7fffffffedffffe",
  "fff6f77ff7bg24/edfff9ffffff75fff5f4ffefecffedffff6ff6ff6fe5ffff67fffffbff7fffffffbfff6",
  "7g49/efff7feff6ffbfff7eeff6g23/7g11/6fdfff6g19/dfffffdfffffdfffff7fffff7g21/6fffffffdf",
  "ffef7fffeg19/bffffffbg17/bg10/7bfff377ffff3ffffff7fffff3fff1g13/7fffdg19/dfffbffffeff5",
  "g17/9g11/9fff3f5g35/5ffeg235/9bffc9efff4f59ff5g13/eeffffbffffff9fff3g18/a2ff6befffeffa",
  "ff7g19/eefffbcdfffdfcffffddg17/dffffdefff9ffffffddfffffeffffcfffffedg147/3g17/bg29/bg1",
  "8/bg40/7g13/bfffbg29/3g19/affefffffeffeffeffffffffeffeg120/3bbg10/51g16/ddfffffffffd5b",
  "fff15g11/98ffff76g10/72ffff55g22/a7ff6ff4ff4ffbg16/c8g11/9ffffd7ffcg13/dg11/aaffffe4g1",
  "28/effffffdg25/dg17/5ffeg20/7g20/7g11/efdffffdg24/dg17/dfffefffffffdg27/eg23/dddfffdff",
  "bg29/bg10/bbffffddffdfddffddg133/dg11/dfff7g49/dfffdf5fffff6fff5g13/eg11/9g10/ddffcdg2",
  "5/cffdfbg15/efbeffffdcg14/eg19/"]

/-- Packed bitset 37 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask37 : Nat := sunMask% [
  "ffffff6g44/eff7ff7g11/7g14/eff6ff7ff7ffefffff7fffffffeff7ff7fffff576fffee6fffff7g16/ef",
  "ffffefbffe6ebffc6eg16/763ffff7ffffeffffff7fff767ffffff5ffffffff7667g24/efefdfffffffcfe",
  "645g21/7f7fff76g16/6g16/dffd8g25/dfff9ffff97ffffbffffffbfffffafbfffffffffefffff2fffff5",
  "g25/dfffbfbbg22/dbdfffffffdfdbdbffdfffbffffbg18/bg34/bafff6g28/afb4ffe55fffeffdffaf9ff",
  "ff7g13/affbg28/667fff4e5f7fff7g15/dfdfdffedfdfdg12/effffff7ffff7g14/5fffdfffffffffdffd",
  "ffffffffdff9g26/dfdfdfffddfffffbffffffbffffbg11/bg38/dfffag35/effff9ffffff3ffff5g14/7f",
  "ffafffff6fffff7f7g18/367ffffff7g29/efe76fffefeffff7f7ffffeffff3f7ffff6fffffff6fff67fff",
  "fefffeg11/cfffdfef6g21/efffdfffffdfcfefffdfff7g21/6g11/ef7g11/efefffffffffbf8aff7g20/a",
  "ffffffff6ff2f7fff7fffff3ffeffffffff3f3fffeg13/5ffffffffcff7ffffffff8bfbfffaeg22/afffff",
  "affffdbf3ffdeg10/7g25/eg228/7g12/efff4f5fff5g13/efffffbfffffffdfd3g21/763ffffff6ff7g20",
  "/efefefffffeg25/efffffdffff9g10/eg17/eg30/7fffffffff677g33/efffffff7g12/efffffffff7fef",
  "fffffff7fffffff7fffeg11/7f7g47/bg21/7ffff7fffff77g22/7ff7g32/cg11/dfd1g11/1g16/eg12/5f",
  "f7feg120/7g12/7g26/efd5ffef5ffeg11/7g15/7ffeff5ffffdg12/efefffffaf7fff8f5g19/eg15/dfff",
  "ffff9ffff5g11/7ffffffafbfffefffdg123/eg54/7g10/bg12/7ffffbg12/7g10/efefffdff9fffag20/b",
  "ffefffffefffffffbffffefffffffbg27/effffefffffffdg10/dddfff5g31/dff3d5ffffffbffff7fffff",
  "ffff777g22/7g123/4ff7g24/efceffffffff7fdfffffffff7ffff5ff7g12/effffffffcg19/efffffefcd",
  "g26/efdfbffafffffbffffeeeffffag17/eg20/"]

/-- Packed bitset 38 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask38 : Nat := sunMask% [
  "ffffff7g47/7g35/7g33/75ffff7fffff7g12/bg11/bfffffbg23/3ffff7g35/77dfff5g13/dg17/dffff5",
  "g18/5ffff7ffff7g25/7g10/dbg17/9g11/9ffffd7g11/bg11/5fffffbfffffbg10/dg17/bg24/9ffffbg2",
  "4/9ffffbffffffdfffdfffffffbg35/dfff5g31/5ffff5ffffffdg23/bg33/7fffffdf7fff7fffffffdg17",
  "/5g41/dfffdg18/bfffffdg11/dg18/dffffdfffffbffffffbffffbg10/dbbg77/7ffff1ffffff7ffff1g1",
  "8/7g100/bbfff7g37/dg17/dg11/9fffffdffff7g24/bg11/dg52/bg12/7ffff3g29/bg35/dg35/dfffff5",
  "g119/bg155/bffffdfdfff5f7fffdg30/1g23/3fffffbg35/dg30/dffffdg42/dffffdg125/3g24/bg22/b",
  "g23/7bg34/7g29/bg17/3g29/bg137/7g12/7g11/dg17/5ffff5g18/7g11/7fffffdffffdg66/dfffdg25/",
  "bfffffdg130/bg29/bg17/1g77/dg29/bg29/bg11/dg22/dddg17/9g17/dffffdg18/dfffdg150/7g18/dg",
  "17/7fffffdg17/5ffff7g12/dffffdg23/dg18/dg11/bg35/bg23/"]

/-- Packed bitset 39 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask39 : Nat := sunMask% [
  "ffffff7ff7g11/7g32/7ff7g11/7g17/7ff7fffff7fffff7g19/dg38/bfffffbffdg20/bfffffbg23/5fff",
  "fffff7777df7f5g31/dff7f5g20/77f7fff77g16/7ffffffff7g11/bg29/bfffff7g29/bfffff3fffff7g1",
  "3/dfffffbffbffdfffbfbg41/dfffbffffbg10/dfffffffbg33/5f9fff5g31/5g11/dffff9g18/bffbg28/",
  "777fff57ff7fdf7g25/dfdfffffffffdg14/7g14/7f7g20/bffdffdg11/dg29/bffffffbffffbg11/bbg37",
  "/dfffbg40/9ffffff3ffff1fffffffff7fffff7ff3fffffff7fff7f7g18/777g51/7f7ffffffffb7f3bfff",
  "7fffffff7fff77ffffffffdg11/5ff5dg29/dfffffffdffdg11/7g32/7g27/7f7g27/7ff7f7g21/7f3fff7",
  "g10/7ff7ffffffffdbg10/dffffffbg29/bfffffbf7ffdg35/7g230/7g16/5f7fffdg19/bffbfffffff3g2",
  "1/7d3bffbfb7ff3g31/dg11/dg18/dffffdg167/7ffbff7fffffffff7g58/37f7bfffffff77g16/dfffff3",
  "ff3g44/dff1g29/bg14/7ffffffff7g48/7ffff7ffffff7g29/7ffff7g17/7fff7ffffffff7f5g26/d5ff7",
  "f5g21/7ffffffff7ff7ffff7g11/dfffffbfffff7f7fff9fdg43/9g23/bfbg125/dbfffffffbg45/3g29/7",
  "g17/7g23/bffffdfddg29/bffffdg22/bg36/dddfffffffffdg25/dffffdg170/5ff7g36/7fdfffffdg17/",
  "7ff7g32/bfffffffddg10/dg19/bg59/"]

/-- Packed bitset 40 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask40 : Nat := sunMask% [
  "dfffff6ff7effffeeffff66g28/eff7ff77g10/7g14/aff6ff5fff6f8fff6f6ff66fffefffff7fffff576f",
  "efe66f7fff7g13/effeffbfeeeb4ff668ffc6ec5ffff9ffffffff776abfff7b8faeff1f5f7f6f46ffdffff",
  "dffffffff6667ff4f4dff5f55g12/efcfdfffffffcfc654ffffff5ffff5ffffffff67f6fff66fff66fffff",
  "fffef66c6g14/dff98f8ff8dfdffdg12/bfdfffbffffa7fbffeffffffag13/bfffaffffa0fafff1fcffcff",
  "fffedfdfffffbffbffdfffdf9bdg21/dbdfffffffdf9bdbffdfdffffbfbffffffffbfffffffffdffbg14/9",
  "fffffffffeeffff73afff6ag27/aea4ffecfffffffcffef0g11/2ffffffbffb7g13/9fffffff27ffff237f",
  "ff027f7fff7g15/dfdf9ffadfcfceg11/eg11/bg14/5f5fdfffffffbfdffdfffffbffdbd9efeeeeffffddg",
  "12/efcedfffdfddefeffaffcefcbg14/aebfffffffffbdfffffccg20/9ff9affefbg26/9ef9efbef9fffff",
  "d3ffff5fffffffff6ffff76ff2ff6ff2f1fff6f7g18/363ffffff7ffff7g15/bffffffffefe76effefe6ef",
  "f7f6ffffffffb3f3bfff6fffffff6fef66efff6g15/7ff7efff6f7fff7g25/efffeffffff76ffff7g12/ef",
  "ff7f6fff7fffffef7f7fffbg13/8efd9ff7ff5f5g17/eeffffffff4ff6fefff7f7fff7g11/6f2ff66fffff",
  "fffdf5ff5g20/abfbeffeee7g17/effaffffaaee7fbbfbffeefeg14/eeeeg12/6f2feg225/dg15/ef574f7",
  "f7f5g13/efffdfffffefffdfd7fff7e77ff7f7fffffffff766ffffff6ff76fffdfcg13/6f6fe6ffff65fff",
  "fffff5f75g12/efffffdfdfedg10/ef6g13/efefff7f7g15/5f77g15/677eg10/7g21/eff7ffff7g11/7ff",
  "fffffffe7fefff7ffff7ffffff776ffeffbfffff7fbff3ffffffff735d5f7f75g15/bffdfbbdfffbbf9fff",
  "fff1ff3g10/3377bf7bfbdff7dg11/dfffcfffff3ff3ffffc9ffffffff7g17/cg11/8fd1g11/1g14/efeaf",
  "fffffff9fd5ff4fc6g14/efebg11/7g22/ea6fafe2ffffff7g23/7f6fef6f3fe66ffff6ffffff7ffff7ff7",
  "fdfffffff7f7fdg21/eedd5ffed5g30/5ffedfff6ffcffffffffefffefafffff2f7fff8f5dg18/efffffff",
  "bfffcfffd4ffffff9ffff5g11/6ffffff8f3f5fafag15/6fa7f6ffaafbaf02ffdf7g15/bfdbffffaaf86fa",
  "bf2fffffffffefcg12/af6ffa0f63ffaf6ff6ffffffffcfffffaffag14/5ff5g14/dg11/b3fffff7f4g20/",
  "67feg14/47f7ffffff7fffefffff5fffdacf7fdfdg13/bffeffffffcfffff7fffffcg21/ebffffef6f3fef",
  "6f7fcecffffffdfffff7ffffdddff77fffff5g25/dfb3d5ffffffbffff7ffffffff33f7g14/bffdffff5g1",
  "09/dg16/7g24/eg20/eff7g16/efffeff6fffffcg19/affeff8bcdffffffdfdfdg15/cbdfbfaaefffbbeff",
  "fcfccdffafeg20/bfdg13/"]

/-- Packed bitset 41 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask41 : Nat := sunMask% [
  "dfffff6ff7effffeeffff66g28/eff7ff77g10/7g14/aff6ff5fff6f0fff6f6ff66fbfefff7f3fffff576f",
  "ef666f7f7f7g13/effeffbfeeeb4ff668ffc6ec1ffff9ffffffff376abff77b8faeff1f5f7f6f46ffdffff",
  "dffffffff6667ff4f4dff5f55g12/efcfdfffffffcfc654ffffff5ff7f5ffffffff67f6fff66fff66fffff",
  "fffef66c6g14/9ff98f8ff8dfdffdg12/bfdfffbffffa7fbffeffffff2g13/bfffaffffa0fafff1f8ffcff",
  "fffedfdfffffbffbffdfffdf9bdg21/dbdfffffffdf9bdbffdfdffffbfbffffffffbfffffffffdffbg14/9",
  "fffffffffe6ffff73afff6ag27/aea4ffe4fffffffcffef0g11/2ffffff3ffb7g13/9fffffff27ffff237f",
  "ff027f7fff7g15/dfdf9ffadfcfceg11/eg11/bg14/5f5f5fffffffbfdffdfffffbffdbd9efeeeeffffddg",
  "12/afcadfffdfddefeffaffcefcbg14/aebfffffffffbdfffffccg20/9ff9aff6fbg24/bf9ef9efbef9fff",
  "ffd3ffff5fffffffff6ffff76ff2ff6ff2f1fff6f77g17/363ffffff7fff77g15/bffffffff6fe766ffefe",
  "6eff7f6ffffffffb3f3bfff6fffffff6faf666fff6g15/7ff7efff6f7fff7g25/efffeffffff76ffff7g12",
  "/efff7f6fff7fffffef7f7fffbg13/8efd9ff7ff5f5g17/eeffffffff4fb6f6fff7f7fff7g11/6f2ff66ff",
  "ffffff5f5ff5g20/abfbeffeee7g17/effaffffaaee7fbbfbffeefeg14/eeeeg12/6f2feg225/dg15/ef57",
  "4f7f7f5g13/efffdfffffefffdf57fff7e77ff7f7fffffffff766ffffff6ff76fffdfcg13/6f6fe6ffff65",
  "ffffffff5f75g12/efffffdfdfedg10/ef6g13/efefff7f7g15/5f77g15/677eg10/7g21/eff7ffff7g11/",
  "7fffffffffe7fefff7ffff7ffffff776ff6ffbfffff7fb7f3ff77ffff335d5f7f75g12/bffbffdfbbdfffb",
  "bf9ffffff1ff3g10/3377bf7bfb5ff7dg11/dfffcfffff3ff3ffffc9ffffffff7ff7g14/cg11/8fd1g11/1",
  "g14/efeaffffffff1fd5ff4fc6g14/efebffffffff7ff7g22/ea6fafe2ffffff7g23/7f6fef6f3fe66f7ff",
  "6ffffff7ffff7ff7fdfffffff7f7fdg21/eedd5ffed5g30/5ffedfff6ff4ffffffffefffefafffff2f7fff",
  "0f5dg18/efffffffbfffcfff54ffffff9ffff5g11/6ffffff8f3f5fafag15/6fa7f6ffaafbaf02ffdf7g15",
  "/bfdbffffaaf86fabf2fffffffffefcg12/af6ffa0f63ffaf6ff6ffffffffcfffffaffag14/5ff5g14/dg1",
  "1/b3fffff7f4g20/67feg14/47f7ffffff7fffefffff5fffda4f7fdf5g13/bffeffffffcfffff7fffffcg2",
  "1/ebffffef6f3fef6f7fcecffffffdfffff7ffffd5dff77fff7f5g25/dfb355ffffffbffff7ffffffff337",
  "7g14/bffdfff75g109/dg16/7g24/eg11/7ffffffffeff7g16/efffeff6fffffcg11/bfffffffaffeff8bc",
  "dffffffdfdfdg15/cbdfbfaaefffbbefffcfcc9ffafeg20/bfdg13/"]

/-- Packed bitset 42 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask42 : Nat := sunMask% [
  "ffffff6ff7ffffffefffff6g34/7g11/7g14/eff7ff7fffffcfff6f7fffeg15/d7ffeff7ff7g17/eg14/7f",
  "affd7fcg15/7fbfffffbefffff7g11/dffffdffffffff77e7g24/efefdfffffffffe7g13/7ffffffff77f7",
  "fff7ffff67g11/7feg14/dffdcf8g35/bg23/bfffeffffe6fffff5g10/edg13/dfffffbbg22/dbdfffffff",
  "ffbbfbffdffffffbfbffffffffbg12/bg14/9g15/7fafff6g28/bfaffffefffffffdffff8g11/bg24/9g13",
  "/677fff037g21/dfdf9ffbffffeg24/bg14/5fffdfffffffbffffdffffffffdfddg10/dg23/ddfffffbfff",
  "ffdbg16/bg16/dg21/dffdag34/9ffbffbfffffd3ffff5g14/7fff2fffff6fffff7f7g18/767ffffff7g31",
  "/e76effefeeg22/6fffffff6fff66ffff6g23/7g35/efffffff7g17/efff7g11/ef7g23/bff7ff7g19/eg1",
  "2/7fffff7f7g15/7f3g17/5g20/efffffffeg22/bfffffbfeffffffffeffeg34/eg241/ef575f7fff5g13/",
  "eg16/7g21/777ffffff6ff7g20/6f6fe6ffff6g11/7g13/efffffdffffdg10/ef7g13/efeg23/7g16/7f7g",
  "41/7g11/7g12/effffffff7fffffff77g16/7ffffffff77dfdfff7g23/dfffbffbg20/37ffff7ffffff7g1",
  "6/efffff7ff7g32/cg26/1g14/efeag14/6feeg14/efeg36/effafe2ffffff7g23/7fefff6fffe6g17/7ff",
  "7fffffffff7g28/dfffff7g30/7g10/dffffffffefffefefffffef7fff8f5g19/eg23/9ffff7g11/7fffff",
  "fafbfffeg25/efffef47g31/cffeff6g11/cg12/ef6ffe6f67ffeffff6ffffffffefffffeffeg32/dg11/b",
  "3fffff7g22/67feg14/e7g12/efffffdffffbffffffdg13/bg21/cg22/bffffefffffffeg12/dfffff7fff",
  "fdddff77fffffdg27/b3f7ffffffbffff7ffffffff77f7g22/7g126/7g24/eg23/7g23/6fffffcg19/efff",
  "ffefcdg26/ebdfbffbffffbbffffefeefffbfeg36/"]

/-- Packed bitset 43 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask43 : Nat := sunMask% [
  "ffffffefffeg11/eg61/afffff5fffffbfffff7g23/eff7g41/7g19/bbffffb8fffff1fffff7ff7ffdg19/",
  "4fcdffffdg15/cfdg33/67fffff7ffff67g11/7g20/cf8ff8g56/bfffeffffacfffff5fcffffffffeg18/d",
  "f9fdg21/dfdg15/dfdg28/bg14/9fffffffffeeg40/eeg29/bg24/9fffffffeg11/03g22/dfdg79/efefee",
  "g28/ddg11/cg16/ebg16/ceg24/eg31/dffdg11/dg20/7fff2fffff3fffff7f7g27/7g20/bg18/e6g18/bf",
  "ffefffffff7fefe6ffffeg85/eg15/eg25/bff7ff7g19/eg20/7g17/3ffeg11/7ff7g24/efffee7g20/bff",
  "ffefeeffffffffeg17/efeg13/6f6feg243/57ff7fffdg34/7f7g17/7ffffff6ff7ffffdfdg55/dfdfedg2",
  "6/eg26/7g93/7ffffffff7g27/dfdg20/bg41/bfbdg15/dg45/eg41/efeag14/5fc6g52/eeg36/7fefff6f",
  "7fe67ffff6g50/effdg36/5fffffff6ffcg12/efeg11/cfdg67/8f3fffafeg27/ef47ffdg59/ef6ffe6f67",
  "ffef6ff6g14/effeg32/dg18/7g22/e7feg14/5ff7g20/dbcfffffdg13/bg21/cg21/ebffffffffbfefeff",
  "fdfdffffffdg12/dff7ffffffdg51/37f7g17/dffffdg225/eg19/dg16/bdfffefefffffffffcfccg26/bg",
  "15/"]

/-- Packed bitset 44 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask44 : Nat := sunMask% [
  "ffffff7ff7g11/7g35/7g11/7g17/7ff5g11/7g64/bfffffdg17/bfffffbg23/dg14/7f5fff7f5dg16/dg1",
  "0/777g20/77f7fff77fff77g11/7g20/bg23/bfffffbg41/1fffff7g19/bffbffffffdf9fdg21/dbdfffff",
  "ffffbbfbffdffffffbfbg18/dffbg32/bfff7g48/9g11/bffffffbffb7g33/53g22/dfdffffbg44/7f7g20",
  "/bg17/dg29/bffdffdbg16/bg10/dg31/bg34/9g11/dbffff5fffffffff7fffff7ff3fffff7f7fff7f7g48",
  "/bg11/77g10/7f7ffffffffb7fbbfff7fffffff7fff7fffff7g23/7g65/7g15/7g27/7f7g30/7g29/7g10/",
  "7g54/bfffffbg46/7g247/5f7fff5g30/7g21/7f7ffffff7ff77g21/7g19/7dg18/dffffdg12/7g19/7f7g",
  "15/7f7g117/bg17/7g29/bg23/3fffbfffffdg19/dfffff3ff3g32/dg11/bff3g11/1g17/bg74/bff7ffff",
  "ff7g29/7ffff7g17/7g12/7f7g26/dfffff7g30/5fffffff7g17/bg13/dg43/bffff5g18/9fbfdg19/7ff7",
  "f7ffffffbf13g20/bffffffffbf9ffbbf3g11/dg12/bffffb1f73ffff7ff7ffffffffdffffffffbg44/b3g",
  "29/7g17/7g23/bffffdfdg13/bg21/dg22/bg25/dg12/dff7ffffff5g27/b3ffffffffbg13/37g24/7g175",
  "/7g23/7g25/bg19/dg17/dfbfffffffbg51/"]

/-- Packed bitset 45 in the quad geo3r00pos z certificate. -/
noncomputable def certificateQuadGeo3R00PosZMask45 : Nat := sunMask% [
  "ffffffefffeg73/efffffdg82/cfffffbg11/bfffffbg23/dg14/cfcdffdfdg15/cfdg33/efffffffefffe",
  "fffffffffefefeg19/afcfffffdg15/bfdg45/9fefffffeg17/bffbffffffdf9fdg21/dfdg17/dffffbfbg",
  "18/dffbg80/effff8g11/bg32/ag11/abg26/dg70/bffffffefefeeg38/cffcbg15/eg11/dg31/affffbg2",
  "9/dg11/dbffffdg18/afffffefffffeg50/bg18/eeg18/bfffefffffffefefefefffeg67/eg17/efffffef",
  "ffffffffeg90/bg42/efffeeg21/bfffffffeg11/eg14/efeg13/efefeg243/dfffffffdg17/dg17/eg17/",
  "efffffffefffeg21/efeg37/dg17/eg13/eg129/eg27/dg22/bffdg38/bffdfffdg21/bffbg32/eg41/efe",
  "ag16/eeg53/eg38/efefefffeeeg58/dg36/dfffffffeffeg12/efag11/efdg43/bg23/8fbfdfefeg15/ef",
  "fffeffffffaf8bg20/bfdffffffffcg17/cg12/afeffa8febffefeffeg17/ag32/dg20/cg23/eg28/eg10/",
  "bffffdfdg13/bg21/cg21/ebffffefefffefefffffeffffffdg12/dfffffffffdg37/bg13/bg225/eg125/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R00PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R00PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g3240/"])
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R00PosZMask2
private noncomputable def m5 : Nat := (sunMask% ["g3240/"])
private noncomputable def m6 : Nat := (sunMask% ["g3240/"])
private noncomputable def m7 : Nat := certificateQuadGeo3R00PosZMask3
private noncomputable def m8 : Nat := certificateQuadGeo3R00PosZMask4
private noncomputable def m9 : Nat := certificateQuadGeo3R00PosZMask5
private noncomputable def m10 : Nat := (sunMask% ["g3240/"])
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := certificateQuadGeo3R00PosZMask6
private noncomputable def m13 : Nat := certificateQuadGeo3R00PosZMask7
private noncomputable def m14 : Nat := certificateQuadGeo3R00PosZMask8
private noncomputable def m14c0 : Nat := certificateQuadGeo3R00PosZMask9
private noncomputable def m14c450 : Nat := certificateQuadGeo3R00PosZMask10
private noncomputable def m15 : Nat := (sunMask% ["g3240/"])
private noncomputable def m16 : Nat := (sunMask% ["g3240/"])
private noncomputable def m17 : Nat := certificateQuadGeo3R00PosZMask11
private noncomputable def m17c0 : Nat := certificateQuadGeo3R00PosZMask12
private noncomputable def m18 : Nat := certificateQuadGeo3R00PosZMask13
private noncomputable def m19 : Nat := certificateQuadGeo3R00PosZMask14
private noncomputable def m20 : Nat := certificateQuadGeo3R00PosZMask15
private noncomputable def m21 : Nat := certificateQuadGeo3R00PosZMask16
private noncomputable def m22 : Nat := certificateQuadGeo3R00PosZMask17
private noncomputable def m22c0 : Nat := certificateQuadGeo3R00PosZMask18
private noncomputable def m23 : Nat := certificateQuadGeo3R00PosZMask19
private noncomputable def m24 : Nat := certificateQuadGeo3R00PosZMask20
private noncomputable def m25 : Nat := certificateQuadGeo3R00PosZMask21
private noncomputable def m26 : Nat := certificateQuadGeo3R00PosZMask22
private noncomputable def m27 : Nat := certificateQuadGeo3R00PosZMask23
private noncomputable def m27c0 : Nat := certificateQuadGeo3R00PosZMask24
private noncomputable def m28 : Nat := certificateQuadGeo3R00PosZMask25
private noncomputable def m29 : Nat := certificateQuadGeo3R00PosZMask26
private noncomputable def m30 : Nat := certificateQuadGeo3R00PosZMask27
private noncomputable def m31 : Nat := (sunMask% ["g3240/"])
private noncomputable def m32 : Nat := (sunMask% ["g3240/"])
private noncomputable def m33 : Nat := certificateQuadGeo3R00PosZMask28
private noncomputable def m34 : Nat := certificateQuadGeo3R00PosZMask29
private noncomputable def m35 : Nat := certificateQuadGeo3R00PosZMask30
private noncomputable def m36 : Nat := (sunMask% ["g3240/"])
private noncomputable def m37 : Nat := (sunMask% ["g3240/"])
private noncomputable def m38 : Nat := (sunMask% ["g3240/"])
private noncomputable def m39 : Nat := (sunMask% ["g3240/"])
private noncomputable def m40 : Nat := certificateQuadGeo3R00PosZMask31
private noncomputable def m40c0 : Nat := certificateQuadGeo3R00PosZMask32
private noncomputable def m40c450 : Nat := certificateQuadGeo3R00PosZMask33
private noncomputable def m41 : Nat := certificateQuadGeo3R00PosZMask34
private noncomputable def m41c0 : Nat := certificateQuadGeo3R00PosZMask35
private noncomputable def m42 : Nat := certificateQuadGeo3R00PosZMask36
private noncomputable def m43 : Nat := certificateQuadGeo3R00PosZMask37
private noncomputable def m44 : Nat := certificateQuadGeo3R00PosZMask38
private noncomputable def m45 : Nat := certificateQuadGeo3R00PosZMask39
private noncomputable def m46 : Nat := certificateQuadGeo3R00PosZMask40
private noncomputable def m46c0 : Nat := certificateQuadGeo3R00PosZMask41
private noncomputable def m47 : Nat := certificateQuadGeo3R00PosZMask42
private noncomputable def m48 : Nat := certificateQuadGeo3R00PosZMask43
private noncomputable def m49 : Nat := certificateQuadGeo3R00PosZMask44
private noncomputable def m50 : Nat := certificateQuadGeo3R00PosZMask45
private noncomputable def m51 : Nat := (sunMask% ["g3240/"])
private noncomputable def m52 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [28, 20080, 38692, 27236, 8171, 115806, 47161, 82, 82179, 138015, 8181, 145130, 118147, 47956,
    20449, 102645, 8560, 145136, 48481, 79849, 51836, 104151, 115836, 8365, 8255, 28438, 145163,
    39201, 27431, 145172, 141184, 115904, 265, 49913, 145192, 39362, 145201, 51428, 145224,
    109890, 145240, 145260, 591, 601, 20770, 8716, 8636, 115952, 687, 59325, 145278, 21079, 79373,
    145291, 9482, 145308, 145324, 9791, 21040, 145340, 9802, 1888, 145355, 145375, 145382, 102905,
    22145, 1248, 47332, 142675, 145407, 145419, 116794, 80450, 145431, 21363, 1547, 1195, 145455,
    145467, 96058, 49834, 145478, 1240, 1102, 79940, 110301, 110354, 60118, 52893, 116137, 145492,
    145513, 145534, 145537, 145557, 145574, 145593, 52366, 145608, 77823, 75054, 110392, 145620,
    116306, 145638, 116077, 1578, 1501, 25860, 145652, 102749, 107564, 9755, 145677, 144458,
    49972, 21143, 145694, 45797, 47207, 1008, 83423, 145708, 145714, 145731, 41189, 145745,
    145773, 138541, 11145, 3451, 145785, 116875, 116430, 145802, 10432, 145820, 145829, 145841,
    111841, 145863, 143518, 27622, 145880, 37731, 145895, 145912, 145933, 54234, 123150, 1662,
    145940, 145953, 49588, 3139, 77436, 145973, 29461, 145989, 118990, 21838, 146008, 146027,
    21885, 146045, 146049, 146071, 146091, 50976, 146096, 146118, 146137, 122363, 110806, 39949,
    146147, 146160, 104578, 146181, 23116, 120480, 146192, 146217, 47486, 35319, 146235, 146249,
    146269, 146272, 146300, 111324, 146316, 146323, 146349, 146362, 146374, 146392, 26906, 146414,
    50121, 146420, 128377, 129736, 146438, 23616, 146451, 146464, 146494, 49082, 146508, 146517,
    146533, 146559, 27638, 41520, 146563, 4573, 146588, 146595, 146609, 96907, 146630, 3067,
    146644, 146665, 146675, 146690, 62993, 123501, 96211, 21707, 3174, 35301, 146708, 146726,
    21593, 54270, 146736, 22257, 146762, 116829, 146781, 138291, 54274, 137235, 146794, 146804,
    146827, 146842, 40070, 119868, 40095, 146860, 146870, 53556, 146894, 21909, 146899, 37278,
    47760, 146915, 110850, 146940, 10725, 146957, 146974, 146979, 146997, 23268, 147017, 147031,
    26788, 144530, 103322, 147043, 117187, 141594, 147067, 147085, 105197, 13322, 79986, 48967,
    147100, 147116, 142915, 2820, 147124, 72888, 147145, 117314, 23595, 147158, 22019, 147180,
    100964, 144567, 147194, 97487, 147200, 147219, 147236, 147258, 147265, 147290, 139045, 147300,
    103031, 147321, 147343, 37094, 147349, 142570, 147371, 147380, 4522, 112671, 147406, 147410,
    116754, 141342, 147435, 147449, 110548, 147460, 50038, 25896, 147480, 11758, 147494, 147512,
    147528, 147547, 147567, 143152, 82308, 23522, 147577, 12355, 107692, 4172, 147597, 117303,
    103451, 147610, 147628, 147635, 147660, 147671, 111922, 147690, 147704, 147714, 132384,
    147742, 147756, 147760, 147776, 147807, 147823, 147835, 147847, 147864, 147880, 147898,
    147914, 147924, 147938, 147964, 147975, 147995, 148005, 148026, 148032, 148063, 148069,
    148090, 5675, 148104, 148127, 148142, 148150, 148170, 148177, 148206, 148211, 148229, 148253,
    148267, 148282, 148295, 148305, 148325, 148351, 148365, 27023, 148383, 148394, 148409, 148418,
    5923, 148435, 148457, 91969, 148470, 148492, 148503, 148525, 148540, 148544, 148567, 148586,
    120929, 6788, 148595, 148621, 148631, 148648, 148661, 148679, 148693, 148705, 148730, 148748,
    37991, 148752, 148771, 148793, 148803, 148826, 148840, 148855, 148872, 148892, 148910, 148913,
    148938, 148958, 148962, 148986, 148998, 149012, 126271, 149032, 149046, 149062, 149087,
    117619, 113534]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [149099, 149107, 149135, 7099, 113545, 149142, 149154, 149178, 149199, 149213, 149227, 149237,
    7491, 149263, 149276, 149288, 7568, 149311, 89776, 149317, 149337, 149350, 68053, 149362,
    149391, 149407, 149422, 149430, 149445, 149462, 149481, 149501, 149514, 149530, 149542,
    149564, 149574, 149584, 149614, 149618, 114672, 17463, 149646, 149663, 149666, 44566, 149684,
    149701, 149726, 149735, 149750, 149774, 149787, 149799, 149815, 149831, 149842, 149863,
    149872, 129278, 149890, 149912, 149932, 149941, 84703, 149955, 134887, 99390, 69078, 149972,
    149985, 24894, 119684, 150005, 46856, 150020, 150032, 24898, 150055, 150065, 150080, 150096,
    150115, 150143, 150146, 150166, 34967, 150190, 150204, 150219, 150234, 150248, 150260, 150278,
    150297, 150317, 150320, 99869, 150342, 150367, 150370, 150389, 150401, 150416, 150443, 150453,
    150464, 150494, 150503, 150514, 150535, 150549, 150574, 129073, 123071, 150578, 102529,
    150594, 150608, 51412, 150635, 19896, 150649, 150664, 150687, 69807, 108541, 150688, 150707,
    150727, 58864, 150748, 150758, 150772]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [8086]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 30 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [8086]
private theorem eq3 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [49894, 47943, 57, 115855, 20256, 102551, 51595, 59265, 92360, 216, 109774, 20373, 183, 280,
    20579, 353, 20515, 150785, 118513, 85104, 150805, 70210, 51720, 51856, 123586, 82265, 59116,
    102342, 115873, 461, 150828, 31696, 85187, 45740, 150840, 47278, 150856, 150876, 150888,
    150896, 20799, 150927, 60286, 49949, 742, 47301, 150942, 150947, 150962, 109355, 150981,
    36670, 95141, 39813, 151001, 151017, 151039, 39831, 151047, 9416, 135314, 151064, 109955,
    39561, 1173, 123115, 151086, 1612, 59883, 50823, 52161, 100725, 151103, 47287, 52861, 141240,
    35635, 9976, 151112, 52681, 151134, 151145, 93373, 39843, 107493, 48524, 151160, 3262, 22844,
    47316, 21649, 1384, 102359, 9687, 151174, 151198, 151210, 82242, 151226, 1224, 151243, 151261,
    96340, 116889, 86226, 151274, 151295, 55976, 22010, 102154, 72285, 151307, 142847, 9956,
    30014, 49525, 102664, 52593, 94594, 137817, 151321, 52506, 3106, 1691, 60683, 151334, 50153,
    151348, 151374, 142872, 151379, 108826, 72485, 151404, 60864, 151416, 76214, 40037, 124072,
    92567, 27788, 123450, 22335, 151433, 151446, 53433, 27799, 151461, 77498, 151482, 2344,
    151503, 151515, 151525, 151548, 151554, 1884, 54533, 94213, 10554, 54550, 96144, 151576,
    151597, 53098, 104677, 144123, 2731, 103329, 151613, 112346, 151616, 75542, 4231, 151642,
    123468, 151662, 151671, 151692, 34352, 151702, 21616, 105369, 41496, 62805, 151722, 151737,
    151749, 96726, 151766, 76343, 37118, 54131, 52401, 116235, 1069, 1586, 52780, 151791, 151801,
    141313, 151818, 151836, 151850, 151859, 151876, 151891, 110448, 11680, 10970, 13001, 151914,
    151931, 60961, 2061, 151940, 22314, 151960, 151983, 85660, 151987, 152005, 53403, 152016,
    152038, 122092, 138257, 2280, 116902, 152052, 152076, 48633, 94534, 152091, 47462, 144205,
    152111, 152117, 152131, 122447, 120522, 96114, 152157, 123161, 33749, 152161, 152178, 152207,
    23230, 152221, 10753, 48139, 86984, 54030, 152233, 117218, 93746, 97329, 83735, 152243,
    118771, 152257, 152280, 152299, 120755, 152307, 72160, 152329, 50091, 37605, 152338, 4223,
    152355, 5014, 152381, 152389, 81075, 152410, 119922, 152430, 152443, 97461, 12468, 152457,
    40923, 152465, 152480, 128448, 40951, 63483, 152501, 152527, 97515, 152530, 152551, 41781,
    152560, 104882, 112532, 40358, 104903, 108042, 152582, 152599, 152612, 96823, 76071, 123483,
    34399, 105447, 152626, 4540, 152642, 152658, 56061, 152684, 105459, 152691, 12864, 152709,
    4637, 152727, 14062, 152749, 97746, 152763, 152781, 152786, 152814, 152824, 42136, 152844,
    152859, 152875, 108151, 152884, 152899, 106209, 98562, 14882, 152919, 152939, 152949, 152967,
    152985, 42504, 152995, 153009, 153024, 153048, 24109, 153058, 66025, 153080, 108375, 153098,
    153111, 153130, 153149, 153158, 153175, 153193, 153201, 153231, 153246, 153253, 153278,
    153281, 113465, 153303, 153325, 153336, 153349, 153360, 153391, 153398, 153411, 153437,
    153440, 153456, 7834, 17349, 153479, 153492, 153519, 153529, 153541, 153557, 153581, 153599,
    153611, 141000, 153623, 153645, 153654, 153668, 153690, 153708, 153725, 153732, 153748,
    107205, 153762, 153783, 153805, 153809, 153838, 153848, 153858, 153877, 153900, 153915, 45521,
    47008, 153924, 153947, 25204, 153957]
private theorem eq4 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 3, 4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [8086]
private theorem eq5 : m4 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [8086]
private theorem eq6 : m4 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [51549, 69873, 52135, 75910, 102372, 8483, 20184, 20349, 58970, 153969, 35852, 58996, 8368,
    76153, 82975, 95190, 51753, 153993, 154004, 27752, 9286, 154019, 48506, 154046, 59079, 46204,
    85352, 1644, 104638, 154063, 154066, 41022, 122207, 103521, 35506, 1265, 48460, 36595, 53121,
    27741, 91501, 70566, 4768, 95281, 154081, 144631, 122071, 50061, 71340, 80505, 53616, 154104,
    54655, 96335, 154114, 81137, 12611, 154130, 96702, 154156, 83842, 154164, 154183, 86751,
    87081, 87348, 154200, 96806, 97702, 122061, 154212, 154228, 154250, 87984, 154268, 154285,
    154301, 44583, 154305]
private theorem eq7 : m4 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [51549, 69873, 92693, 52135, 75910, 141183, 102372, 20184, 154330, 153969, 58970, 58996, 144397,
    8368, 136051, 82975, 95190, 153993, 9286, 51753, 154349, 36595, 85352, 1644, 104222, 104638,
    122207, 60110, 118222, 102592, 154357, 53121, 96079, 70566, 154369, 4768, 95281, 154081,
    50061, 2194, 71340, 71375, 85895, 53616, 54655, 154387, 96335, 154114, 13546, 154400, 96698,
    154156, 154164, 138828, 154431, 154200, 83319, 14948, 154228, 154436, 87984, 154301, 134558,
    44583, 154463, 154478, 154495, 154305]
private theorem eq8 : m4 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [27259, 79166, 58970, 102551, 58996, 216, 154019, 102372, 183, 27294, 51720, 141183, 20432,
    150805, 85104, 25524, 31696, 143020, 116006, 118665, 115870, 20709, 142167, 82265, 109810,
    118513, 47301, 143477, 136051, 154499, 154520, 36623, 59116, 115873, 150981, 108739, 102592,
    154539, 154548, 154568, 52593, 53121, 35635, 128316, 110026, 154582, 151103, 9687, 154597,
    154616, 154633, 75877, 10038, 151017, 21576, 151066, 100724, 1420, 3102, 104222, 59883,
    107531, 154654, 154657, 36739, 60455, 122043, 70864, 151174, 49573, 9976, 60299, 52161, 60110,
    21345, 47316, 85341, 102359, 96203, 21376, 151112, 151134, 21649, 1328, 151198, 70566, 39973,
    151160, 9533, 52401, 118222, 29425, 137817, 141223, 96079, 1224, 110100, 60683, 108826,
    151404, 151261, 137213, 110448, 152016, 154682, 2280, 151461, 53533, 154689, 151274, 151525,
    154717, 27809, 154727, 21946, 154748, 55976, 117235, 2874, 154400, 154756, 22844, 12864,
    154769, 1007, 39532, 108885, 154784, 21268, 154814, 154823, 154369, 151836, 154840, 72485,
    60864, 154850, 41169, 154866, 124042, 76214, 154891, 22314, 76224, 151433, 154900, 118698,
    154913, 2344, 154934, 53597, 154957, 154971, 10554, 53602, 111266, 40220, 154979, 110972,
    155001, 36887, 155012, 144123, 47784, 48139, 155034, 111563, 47494, 105294, 117349, 2861,
    103472, 152465, 111153, 105325, 155041, 154156, 40358, 138828, 154431, 63562, 34399, 55564,
    152634, 14062, 155059, 37152, 142847, 1384, 155074, 116235, 22177, 52911, 141313, 155090,
    142542, 155112, 155132, 151876, 155150, 155153, 11680, 21800, 85660, 123450, 155181, 155188,
    110884, 152005, 155201, 110713, 94542, 155216, 155247, 155262, 100752, 152157, 155269, 152161,
    151597, 154387, 22603, 86984, 62317, 152233, 80990, 143840, 143637, 112346, 145020, 22685,
    152328, 152389, 155283, 5031, 97448, 155307, 152480, 155317, 120587, 128471, 97561, 151749,
    72285, 155332, 152582, 155349, 112611, 152612, 154200, 83319, 155368, 81182, 5077, 105459,
    119289, 155378, 56100, 155407, 152786, 155416, 144232, 155432, 152939, 155441, 14948, 155468,
    155486, 155503, 155504, 152995, 155526, 153024, 155536, 155553, 154436, 108333, 24109, 66025,
    153080, 113359, 113384, 155583, 6822, 155593, 155600, 155627, 155640, 113417, 153246, 155651,
    155675, 155687, 155698, 67148, 155727, 155733, 155759, 155764, 155778, 155797, 155810, 155830,
    155845, 155864, 155887, 153440, 134463, 155889, 155912, 155933, 155946, 155958, 134558,
    153541, 17645, 155979, 153668, 155992, 156004, 156024, 156043, 156050, 156077, 156087, 144964,
    156099, 156125, 156136, 153725, 156145, 156164, 153762, 153783, 156181, 156192, 156212,
    156227, 154495, 153858, 156247, 156268, 156286, 156290, 156307, 156326, 156336, 153947,
    156356, 156371, 156386, 156412]
private theorem eq9 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 1, 4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [8086]
private theorem eq10 : m9 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [8086]
private theorem eq11 : m9 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [69873, 51549, 47943, 49894, 20256, 92693, 92360, 154330, 59265, 102342, 75910, 115855, 280,
    85187, 95190, 153969, 144397, 150962, 151001, 154349, 35506, 28408, 8368, 48382, 156426,
    50823, 20579, 20515, 70210, 150840, 82975, 156443, 95153, 151047, 9679, 150947, 60286, 36670,
    47278, 92406, 52861, 154357, 141240, 39561, 1644, 151086, 3106, 156460, 151374, 156475, 41496,
    156493, 2955, 97746, 52681, 116223, 109955, 26335, 36595, 116054, 1173, 1612, 52780, 151791,
    156511, 96340, 95281, 22335, 116889, 47462, 151548, 85895, 94213, 71940, 151576, 152178,
    53098, 104677, 154114, 112410, 128448, 63483, 152527, 97515, 152551, 62805, 156526, 154164,
    156537, 96726, 96739, 104903, 151307, 156544, 12692, 105447, 56061, 152709, 152949, 152967,
    156566, 156577, 73461, 153278, 156599, 153336, 153349, 156615, 153529, 154463, 153654, 156637,
    156650, 104092, 75758, 25204]
private theorem eq12 : m9 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [102342, 76697, 49817, 75910, 154330, 115855, 20515, 59182, 59265, 28408, 153969, 92360, 115791,
    47142, 70529, 85187, 79180, 122012, 142200, 8479, 49967, 35506, 115894, 50798, 52615, 156661,
    27412, 70609, 144397, 156672, 670, 9212, 154357, 50823, 9266, 36573, 9679, 8942, 1644, 156690,
    36683, 138198, 156443, 8692, 47278, 95153, 150927, 82914, 26335, 102664, 116337, 110013,
    141240, 39777, 60080, 39831, 144076, 38828, 156718, 116223, 151047, 1136, 70805, 116054,
    143756, 1616, 156511, 84861, 107582, 156735, 22335, 156739, 156766, 151548, 11228, 104655,
    156778, 156791, 154114, 152527, 156475, 156814, 96739, 139070, 2955, 152709, 77360, 70945,
    156820, 156838, 52780, 84844, 151791, 96270, 156854, 83110, 156866, 95281, 156882, 92566,
    2117, 156902, 116838, 156920, 144106, 156932, 48633, 116443, 156954, 110846, 94213, 121456,
    119818, 116287, 152178, 156967, 156977, 111662, 123232, 138996, 118799, 112414, 157000,
    128448, 156526, 157020, 156544, 105384, 83334, 152658, 37150, 63692, 108143, 152824, 157033,
    157043, 141848, 144375, 157067, 152967, 157078, 156566, 42513, 157102, 5983, 157117, 157123,
    122787, 157146, 157161, 157180, 126453, 157190, 114437, 157205, 153437, 157230, 157237,
    157254, 157269, 157284, 157303, 157320, 134740, 157339, 157351, 157366, 157391, 157402,
    157410, 123382, 157428, 157454, 74411, 157469, 104092, 58814, 157487]
private theorem eq13 : m9 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [38694, 115806, 141166, 100, 118147, 8510, 31677, 8255, 20305, 115870, 20547, 118517, 115873,
    28408, 118665, 109810, 141198, 341, 59182, 48481, 51836, 115894, 118176, 31789, 20709, 47142,
    20875, 20594, 142167, 20770, 59519, 36415, 157497, 150840, 145278, 115971, 157517, 20665,
    157525, 118544, 109852, 145224, 143485, 157542, 136051, 50798, 108739, 20744, 632, 154548,
    25623, 154568, 145534, 151174, 50017, 154784, 118222, 3102, 145638, 110009, 1328, 21376,
    21419, 84844, 145694, 9214, 36573, 77360, 154769, 157555, 1403, 116306, 39532, 52708, 116337,
    47316, 100724, 116235, 21363, 1323, 116792, 21669, 31726, 8942, 9434, 135321, 32913, 29425,
    51464, 75110, 75125, 21079, 60118, 109986, 116054, 154814, 9378, 110133, 130486, 938, 9796,
    33337, 157574, 9266, 21345, 156820, 156838, 25997, 145474, 33661, 157591, 59795, 110151,
    110206, 116119, 36739, 36623, 36683, 121641, 155074, 157601, 31932, 157624, 25873, 154654,
    118264, 75951, 118683, 116137, 1616, 32892, 102684, 71030, 110100, 123150, 145557, 154823,
    59971, 25645, 1691, 138171, 154597, 116805, 155090, 3160, 1987, 10847, 144076, 151876, 151461,
    156739, 10432, 61095, 157647, 116443, 36852, 40206, 110808, 27809, 110846, 157653, 128265,
    26667, 111248, 23164, 38828, 75415, 131458, 154748, 157673, 116287, 146974, 110962, 116205,
    142229, 141338, 96270, 157694, 10818, 157700, 72485, 107582, 39973, 157713, 157741, 4823,
    157749, 157771, 154900, 50079, 2186, 157786, 122409, 118698, 116902, 157803, 2334, 122363,
    157812, 2450, 146174, 146894, 38987, 157828, 121464, 122443, 100752, 104655, 157841, 21946,
    27831, 123161, 157865, 146235, 120289, 116926, 121501, 10778, 82004, 157882, 36887, 70710,
    141313, 84857, 156854, 83110, 22224, 154866, 10959, 120658, 11680, 53211, 157893, 154891,
    151433, 116838, 110884, 152016, 157918, 2157, 120389, 154913, 151278, 157926, 152111, 53602,
    111266, 108843, 85940, 116510, 23233, 116939, 111300, 157951, 22558, 116978, 116534, 118750,
    157965, 157970, 157998, 120732, 29343, 117046, 158009, 158022, 158034, 158049, 13831, 158066,
    54967, 29826, 91646, 158089, 135465, 23570, 138729, 147154, 117349, 138445, 5031, 142309,
    2874, 4341, 97448, 152480, 158107, 130009, 120587, 111849, 158122, 147236, 158132, 30596,
    22914, 21595, 54270, 22275, 158156, 158162, 158179, 158206, 152005, 29531, 146827, 146860,
    158223, 116960, 116522, 123170, 34091, 158231, 124890, 158245, 137343, 122603, 116579, 117081,
    117130, 158268, 3630, 158282, 2620, 158292, 158315, 158329, 158337, 158357, 13266, 156791,
    158370, 37563, 158397, 96518, 146362, 4041, 156977, 107951, 121550, 123232, 152328, 12408,
    26889, 47792, 117285, 158405, 26906, 37628, 117322, 117338, 137961, 158427, 116683, 23595,
    111153, 77341, 112414, 155325, 128471, 156718, 104873, 158441, 156814, 72285, 136137, 112505,
    96738, 138828, 157020, 146559, 154200, 147343, 111970, 158458, 116723, 158468, 122647, 37150,
    37768, 158495, 63692, 112696, 36763, 92566, 27787, 29208, 158505, 122539, 22574, 112165,
    158516, 158537, 116556, 111468, 37391, 142274, 86443, 129000, 158547, 116600, 62194, 158562,
    124681, 117178, 138939, 158590, 2692, 117191, 155034, 111563, 118360, 158605, 105197, 63299,
    80990, 118771, 158616, 146374, 111647, 81051, 158634, 158648, 147597, 30521, 39008, 62579,
    158662, 158680, 4352, 118799, 120601, 158688, 112456, 158714, 155041, 37710, 146508, 147290,
    158723, 158739, 4456, 21640, 152634, 2975, 119289, 117446, 158762, 116764, 122061, 111384]
private theorem eq14c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [36981, 158774, 122461, 143637, 4147, 141600, 142915, 78203, 138976, 158799, 158801, 158829,
    4673, 158844, 158859, 142328, 30682, 73089, 158870, 158888, 142344, 158896, 158924, 158931,
    129642, 34479, 158959, 158963, 158986, 158999, 159020, 159024, 139313, 159040, 5179, 144346,
    159059, 159085, 159094, 159106, 142375, 159127, 159140, 159167, 159183, 159198, 159200,
    159217, 159236, 159253, 159265, 159280, 87822, 159298, 159324, 159329, 155407, 159345, 147742,
    159372, 159385, 132463, 159395, 108143, 5363, 159410, 155416, 159429, 159455, 159465, 159487,
    159503, 159514, 159523, 159549, 147926, 159563, 148026, 139562, 155432, 159579, 159593,
    159603, 159618, 159633, 159655, 159670, 159684, 159701, 148168, 159721, 155441, 159728,
    159744, 159772, 137527, 159778, 148253, 155503, 152995, 159802, 159815, 155526, 42513, 159831,
    159841, 159870, 159883, 159890, 5758, 139662, 159918, 142430, 27023, 5812, 141935, 148383,
    159927, 159950, 159952, 159978, 159991, 24109, 125431, 160012, 160016, 157102, 160033, 148416,
    160050, 148435, 160076, 160080, 160109, 160113, 91969, 5983, 160138, 160153, 160160, 125571,
    112734, 112745, 117457, 37890, 15387, 122680, 160180, 24192, 160200, 160215, 160236, 160244,
    160263, 139815, 160283, 160288, 160305, 160334, 160347, 160357, 160376, 160395, 125702,
    120865, 160415, 122732, 160420, 160444, 6208, 142464, 140061, 42894, 160463, 160477, 88591,
    160489, 157123, 160507, 160515, 117563, 122787, 160532, 148693, 160552, 148771, 148826,
    119387, 6857, 153186, 160572, 160580, 160595, 160615, 135797, 43721, 160625, 148962, 160654,
    155729, 153281, 160657, 160673, 153303, 157161, 160695, 128566, 126313, 160713, 43802, 155759,
    160729, 160743, 160764, 122816, 160779, 160786, 117609, 160812, 160831, 160832, 117619,
    160860, 160865, 16337, 117663, 160881, 160910, 67348, 67384, 113664, 160922, 160934, 160957,
    160967, 160986, 117718, 160996, 161023, 161034, 161045, 123277, 161062, 123282, 161077,
    161102, 130357, 161111, 16522, 161127, 140654, 144937, 161149, 161160, 161174, 161198, 113885,
    76451, 161206, 161231, 161244, 161255, 161268, 161293, 119393, 161301, 118840, 161312, 7216,
    161332, 57280, 161355, 161368, 161389, 161394, 161415, 161437, 16831, 161454, 161462, 161486,
    161491, 16887, 161506, 161527, 161550, 161559, 161582, 161584, 57548, 49724, 161612, 122881,
    161628, 155864, 114476, 89823, 140865, 47883, 44345, 155889, 161642, 161655, 7770, 155912,
    24720, 161677, 117820, 161689, 161706, 161715, 161733, 114672, 127049, 114692, 149666, 161756,
    161769, 157284, 161781, 161794, 161811, 161828, 149787, 161840, 161867, 143722, 142137,
    161886, 134740, 161892, 161909, 17838, 117883, 144964, 117894, 161923, 8075, 161949, 17944,
    17980, 161965, 161973, 161986, 162009, 162017, 118862, 117913, 162040, 162056, 162070, 162083,
    162106, 162122, 162133, 162154, 162163, 162176, 162205, 162218, 162224, 162251, 162268,
    162277, 162302, 162306, 162324, 162350, 99293, 162358, 162377, 162390, 18588, 162405, 38518,
    18652, 162422, 162435, 58530, 18689, 162454, 162475, 162482, 18757, 118875, 162510, 162514,
    162534, 123382, 38574, 119684, 106938, 162551, 18900, 150096, 117982, 118895, 115303, 162562,
    90831, 162583, 162598, 162608, 162639, 19010, 162642, 162659, 19082, 118014, 162681, 162690,
    45321, 162717, 162722, 118920, 123055, 115549, 162748, 115552, 162762, 19438, 162775, 162786,
    162813, 150342, 25057, 127911, 162831, 154495, 162845, 162855, 19686, 157469, 162874, 162887,
    150560, 129073, 128022, 162902, 121402, 123071, 162925, 118068, 162937, 162951, 35056, 162975,
    162988, 163001, 163023]
private theorem eq14c450 : m14c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  c14c450 = m14c450 := by decide +kernel
private noncomputable def c14c900 : List Nat :=
  [163024, 163052, 123703, 115719, 120244, 163056, 163084, 69807, 118126, 150702, 163090, 163115]
private theorem eq14c900 : m14c450 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1,
  0) c14c900 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  ((c14c0 ++ c14c450) ++ c14c900) = m14 := (fastChain (fastChain eq14c0 eq14c450) eq14c900)
private noncomputable def c15 : List Nat := [8086]
private theorem eq15 : m14 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [8086]
private theorem eq16 : m14 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [25239, 84743, 8148, 8171, 27236, 82179, 115791, 25327, 27294, 58996, 145130, 154019, 76697,
    145172, 265, 8181, 74613, 27431, 39201, 150805, 20432, 154539, 31696, 183, 85104, 216, 31881,
    79849, 25524, 141183, 82265, 143020, 109879, 118599, 120417, 39362, 163129, 47332, 116006,
    154520, 115921, 142675, 33276, 163150, 163163, 163177, 1136, 9687, 75054, 8782, 163197, 85276,
    109890, 82814, 591, 32341, 50768, 145240, 8636, 95824, 47301, 20684, 122012, 28555, 49972,
    70529, 135306, 70864, 52893, 163204, 129597, 123606, 60110, 53121, 110231, 110242, 100226,
    9301, 54255, 70805, 52615, 52911, 60409, 163230, 60194, 163247, 74752, 150828, 116223, 9533,
    145467, 118165, 104222, 96079, 59883, 27412, 163252, 1240, 1102, 151025, 9482, 601, 52366,
    145608, 163267, 145537, 21143, 60455, 163280, 85341, 21283, 22177, 163300, 9569, 138198,
    75877, 21649, 38783, 80236, 116077, 128316, 122327, 32383, 60080, 151009, 145745, 116430,
    110301, 1007, 1008, 163312, 144458, 1888, 123113, 70566, 124589, 26438, 146045, 76224, 163329,
    144106, 145785, 83066, 145841, 77241, 151525, 154719, 11228, 22436, 163346, 110978, 136792,
    163370, 146472, 50333, 60028, 151226, 1644, 141223, 36491, 156511, 146726, 156866, 85660,
    156882, 61953, 3451, 163384, 39949, 146147, 156954, 155247, 155262, 154727, 154971, 10554,
    10627, 163407, 146957, 154979, 128281, 147547, 154387, 163414, 163424, 163443, 54788, 11429,
    163465, 12135, 55277, 122167, 37638, 23616, 27622, 152612, 63991, 124853, 138208, 21268,
    154369, 163477, 60770, 77436, 141503, 129936, 146071, 154682, 83526, 33357, 163491, 145802,
    146870, 146899, 23116, 146192, 147512, 152157, 163515, 120110, 29661, 155001, 163533, 163543,
    112092, 75448, 83583, 61607, 163561, 163578, 11970, 138601, 163597, 97011, 163606, 107791,
    111012, 53740, 112193, 163627, 41289, 72741, 53852, 12099, 163644, 163651, 163675, 55946,
    75524, 37012, 124722, 29856, 147031, 22603, 13322, 163681, 163701, 152389, 83790, 138996,
    152465, 128377, 163726, 163729, 154156, 147265, 163754, 154756, 155349, 122207, 146533,
    112646, 154431, 145933, 147321, 83319, 163774, 41520, 78261, 146603, 139066, 163789, 118652,
    2955, 3067, 11630, 112717, 12959, 56100, 108885, 9679, 96274, 163804, 146762, 142891, 123450,
    122073, 163813, 163824, 138559, 111357, 84977, 163841, 23398, 37365, 36148, 111004, 163865,
    72044, 119884, 3604, 163883, 163901, 163908, 72771, 34319, 92615, 55090, 163922, 96481, 26788,
    141594, 147067, 145020, 163940, 111662, 163960, 116667, 147145, 163976, 22019, 108997, 144567,
    117379, 22749, 157000, 137350, 163999, 147660, 164003, 146494, 156526, 72298, 146517, 12767,
    117426, 5065, 112671, 147406, 164030, 54234, 37152, 164041, 143197, 164058, 164067, 164093,
    164106, 164121, 164140, 164155, 164160, 164178, 5205, 164193, 164209, 164225, 5334, 164241,
    164256, 139455, 164285, 164290, 164305, 164320, 164345, 152967, 148150, 14948, 27963, 164364,
    164368, 164398, 24026, 155504, 65686, 155536, 164401, 164424, 98835, 164439, 132935, 148398,
    164454, 133036, 164469, 164481, 148492, 164498, 164512, 164536, 164557, 164574, 164580,
    164607, 164611, 164628, 140280, 148728, 164647, 113417, 155698, 164658, 164679, 126271,
    164697, 164713, 164723, 155810, 164748, 164767, 135930, 140633, 143416, 164782, 164784,
    164808, 123314, 73837, 164827, 164846, 164852, 164866, 164886, 164897, 114437, 123329, 140957,
    164927, 17366, 122922, 149522, 164937, 149564, 155933, 155946, 155958, 134558, 149684, 164955]
private theorem eq17c0 : m14 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, 4) (1, 1, 0)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [149750, 114775, 155979, 157320, 156004, 164966, 164990, 164999, 17731, 165022, 165027, 165051,
    165067, 165074, 117926, 103770, 165099, 92197, 38427, 165106, 106763, 165123, 165151, 165152,
    165170, 165196, 127419, 103934, 165204, 165226, 165239, 165254, 165273, 165287, 99390, 165301,
    157410, 128869, 35393, 150040, 58628, 165316, 127700, 165342, 81838, 150278, 150297, 150367,
    74379, 156227, 69557, 165355, 19703, 153858, 165364, 58661, 123567, 74492, 150578, 165391,
    156326, 58814, 19896, 156386, 165394]
private theorem eq17c450 : m17c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, 4) (1, 1, 0)
  c17c450 = m17 := by decide +kernel
private theorem eq17 : m14 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, 4) (1, 1, 0)
  (c17c0 ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [9, 45, 28, 20080, 28438, 79166, 165410, 27259, 47161, 58970, 20449, 165428, 49817, 145163,
    49967, 165452, 36334, 115952, 49913, 85089, 138015, 246, 20515, 135786, 109826, 434, 9755,
    920, 51445, 115836, 501, 77823, 145324, 9976, 167, 47956, 39460, 8692, 110392, 79920, 165460,
    145431, 10038, 295, 156674, 141263, 102592, 27668, 1281, 1444, 120079, 9152, 145620, 9722,
    1224, 165483, 3143, 145820, 47494, 146414, 50121, 111217, 79180, 82914, 145382, 50897, 102905,
    9244, 31905, 165488, 145407, 1173, 980, 26091, 116356, 49588, 151836, 3172, 146708, 10870,
    76214, 21838, 137235, 53313, 155201, 3390, 37201, 165519, 165523, 123208, 103322, 83723,
    40696, 117235, 23522, 48963, 111112, 165546, 4290, 2861, 2887, 12464, 147349, 63562, 147371,
    111995, 55564, 81182, 147410, 165560, 12928, 147807, 165577, 5623, 141900, 16043, 165598,
    155764, 7099, 16376, 117694, 165614, 165618, 165646, 165650, 165666, 46797, 149842, 135736,
    117863, 17868]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [9, 45, 8118, 79166, 27259, 8207, 165452, 20584, 36334, 145163, 74581, 115855, 49817, 25396,
    20449, 118531, 70020, 165420, 33543, 8916, 49967, 246, 20515, 95183, 28360, 115908, 20944,
    434, 115952, 85089, 49913, 109826, 115939, 51445, 8692, 145407, 28581, 924, 165689, 110219,
    70155, 76735, 501, 77823, 165710, 9152, 145620, 60176, 110039, 115836, 79320, 156674, 82914,
    1668, 165718, 165736, 165745, 39460, 110273, 165488, 1061, 980, 1444, 96058, 1555, 781, 9414,
    31980, 10813, 3139, 116882, 3564, 11205, 104733, 165770, 4007, 111186, 26930, 111217, 47956,
    52798, 120360, 50897, 116780, 141263, 9244, 9967, 31905, 1281, 33245, 1173, 116356, 116246,
    28742, 165784, 165797, 32451, 145940, 143770, 165814, 11656, 165825, 10895, 39984, 1773,
    21838, 110635, 22343, 61327, 30111, 165854, 116462, 110792, 21909, 11873, 26751, 112118,
    23373, 93653, 2573, 12119, 165865, 34295, 2657, 151613, 83723, 40696, 12393, 22703, 111112,
    165546, 63452, 165881, 4290, 26914, 117415, 29929, 122214, 165560, 12928, 5164, 165896,
    141753, 41879, 165917, 165932, 165579, 24082, 128484, 66168, 165940, 165957, 165980, 16043,
    165995, 166008, 166024, 165614, 114376, 165618, 165646, 78777, 157366, 117863, 17868]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [28, 20080, 8118, 58970, 49817, 28438, 115855, 166034, 51720, 20449, 102645, 49913, 75910, 8365,
    153969, 145163, 8479, 8560, 145355, 59116, 150981, 115836, 70458, 102592, 49573, 27486, 83010,
    166053, 144397, 85187, 70312, 52401, 894, 151066, 79180, 115908, 95153, 1444, 60299, 166079,
    145382, 26335, 9061, 70922, 96203, 145620, 165460, 9976, 145820, 434, 8692, 151134, 120360,
    59828, 82914, 145375, 116320, 77823, 166087, 116246, 79920, 110039, 156735, 151548, 54569,
    103322, 166099, 166127, 166128, 47956, 102905, 30014, 141240, 94469, 96058, 71696, 1360,
    154657, 10038, 145291, 108897, 3143, 151836, 166155, 165736, 151940, 22314, 121439, 166175,
    122499, 116462, 53597, 120480, 166186, 143152, 12275, 40341, 63562, 81182, 12942, 142847,
    22145, 70898, 151791, 107564, 165814, 142872, 76166, 60791, 155112, 146708, 151404, 166204,
    146008, 155201, 166215, 156766, 21909, 155269, 152221, 146997, 146272, 111324, 166236, 103346,
    55295, 47494, 23522, 48963, 147116, 146414, 128456, 49080, 37085, 76055, 22844, 105384, 55465,
    118627, 34399, 55564, 4573, 5077, 30626, 14038, 165560, 165917, 166250, 166261, 141848,
    144375, 166274, 155486, 157078, 156566, 166300, 141918, 166306, 24082, 132923, 148470, 157117,
    117576, 113359, 113384, 166325, 166348, 166356, 140433, 67148, 155727, 166374, 134418, 153437,
    157230, 157254, 166392, 157303, 149735, 17645, 166406, 149842, 144946, 157366, 166419, 58570,
    149985, 150005, 46856, 156192, 166433, 166451, 166470]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [45, 8118, 58970, 165420, 115855, 74581, 59038, 166034, 51625, 36334, 129789, 70020, 118531,
    74574, 25396, 123586, 92343, 20944, 109826, 51796, 35529, 246, 79320, 8916, 70345, 165710,
    59215, 70458, 79180, 76735, 150981, 33306, 70312, 92468, 79620, 165488, 52922, 115908, 8692,
    70922, 9841, 28360, 8591, 95153, 94469, 79920, 76794, 166481, 82914, 38813, 52657, 71696,
    28635, 9976, 110039, 894, 33686, 110273, 94496, 151103, 26335, 141263, 166087, 166509, 52873,
    1555, 145492, 52447, 166515, 59828, 33245, 110372, 141240, 1173, 52818, 1360, 151791, 110178,
    142218, 781, 154657, 110406, 38721, 11656, 165736, 151940, 122499, 138365, 1841, 50854,
    166543, 166552, 54569, 166561, 165770, 118756, 53747, 123209, 12275, 166583, 23522, 165881,
    111217, 12928, 45797, 1115, 120360, 9551, 116780, 70898, 31905, 980, 116356, 116246, 120643,
    166600, 122292, 32451, 10038, 60683, 165814, 10813, 166609, 166624, 35301, 165825, 146008,
    22314, 166175, 116882, 165854, 116462, 136097, 166643, 166658, 123620, 166679, 166691, 155269,
    166713, 95240, 142257, 166729, 94585, 29691, 100803, 166741, 112222, 124330, 117145, 166754,
    3764, 54979, 165865, 34234, 3852, 166774, 124411, 103346, 166099, 55295, 83723, 47494, 166787,
    107924, 120753, 123649, 96594, 165546, 120783, 55465, 120831, 55564, 4540, 4573, 37827, 30626,
    139196, 141753, 166801, 141774, 166822, 166835, 141819, 166858, 165917, 166871, 166886,
    166907, 166916, 105996, 166935, 141848, 166948, 166973, 166274, 141918, 132917, 166990,
    113040, 113359, 166325, 16017, 167002, 113646, 166008, 167010, 167031, 165618, 167054, 167061,
    166406, 157366, 17753, 17868, 167077, 167100, 122956, 167106, 58570, 167127, 118062, 166470]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [45, 8118, 25239, 84743, 79158, 8148, 115855, 138013, 115791, 74581, 25396, 165420, 58996,
    70020, 25327, 36334, 74574, 35529, 79180, 8181, 76697, 20944, 39201, 85104, 25819, 36339,
    145172, 31696, 118531, 31881, 109779, 118599, 246, 79320, 82738, 20542, 109875, 70529, 33276,
    120417, 36426, 32341, 95701, 115908, 76735, 109826, 70345, 28360, 8782, 129597, 8916, 115921,
    163197, 118562, 20684, 52893, 82914, 28826, 51445, 165710, 118165, 109976, 150828, 28581,
    79920, 110219, 166515, 9640, 9301, 120360, 59828, 70864, 9551, 70786, 110372, 110229, 110406,
    163204, 59964, 60028, 138208, 116780, 141263, 21283, 141223, 60176, 9569, 138196, 21447,
    38721, 166481, 100226, 116223, 100346, 165488, 122327, 28633, 165784, 32451, 30019, 51428,
    110273, 52798, 94496, 9533, 52873, 33605, 82667, 9841, 33686, 76794, 151017, 74752, 11228,
    60110, 110352, 45797, 9679, 50897, 71059, 31905, 163267, 33245, 70805, 1644, 21268, 116356,
    74750, 1555, 110178, 781, 84784, 60080, 77826, 36202, 116462, 72647, 10792, 167136, 111415,
    165745, 111186, 120281, 38783, 121692, 80236, 116320, 110061, 1173, 980, 8963, 123113, 116246,
    167152, 167178, 131253, 11656, 165825, 165736, 156866, 110505, 122073, 144106, 3421, 1841,
    165854, 77241, 50854, 39949, 62004, 155262, 26655, 123620, 10554, 22436, 167184, 111291,
    166561, 154387, 165770, 167208, 120753, 21972, 96594, 79461, 5065, 111217, 55566, 63991,
    118652, 2955, 109953, 151226, 28742, 10813, 142872, 165718, 35301, 71810, 156882, 76224,
    85759, 83157, 110652, 22371, 122499, 110712, 138365, 136097, 110750, 47463, 110792, 146147,
    53580, 26635, 10610, 163407, 110947, 166691, 155269, 110988, 75448, 26751, 104706, 94585,
    71525, 104733, 163841, 166741, 138601, 111008, 83591, 53747, 167225, 112222, 72044, 124330,
    93653, 163636, 37012, 165865, 37498, 167236, 55295, 123227, 166583, 12393, 111104, 116667,
    4290, 37638, 167255, 29929, 167269, 116718, 122214, 79478, 78261, 147406, 12875, 37827,
    112019, 30626, 54234, 118396, 110301, 1115, 101691, 79215, 8946, 25871, 9199, 120643, 124589,
    83427, 166624, 137134, 60803, 137176, 167280, 72528, 141503, 116829, 93591, 123450, 39926,
    83066, 116882, 116430, 48626, 51486, 146177, 10627, 37298, 166713, 155001, 128281, 23291,
    30258, 95240, 22496, 163824, 138545, 166729, 72695, 11997, 111004, 118756, 117003, 112207,
    29765, 117030, 119884, 12092, 167308, 163651, 41674, 117145, 166754, 3764, 163883, 75524,
    34319, 166774, 30420, 141572, 37529, 23460, 167319, 167336, 103313, 124411, 103346, 166099,
    83723, 163709, 78165, 111648, 143179, 124491, 123674, 163960, 111671, 122167, 165546, 165881,
    167357, 120783, 26914, 117415, 123261, 12767, 117426, 120831, 4475, 118627, 119264, 2983,
    11630, 138866, 79758, 77805, 152735, 112717, 12959, 165896, 167373, 164093, 141753, 141774,
    34460, 164140, 167382, 166822, 166835, 141819, 164178, 167393, 5205, 167409, 167430, 165917,
    167440, 167460, 167477, 166886, 166907, 166916, 105996, 167496, 139455, 164290, 141869,
    167510, 166973, 167531, 51270, 98835, 164439, 132917, 132935, 148398, 125522, 164481, 167545,
    112809, 122693, 66168, 166990, 73537, 167556, 165940, 165957, 113040, 113056, 117576, 113357,
    50473, 167581, 167585, 16017, 126169, 167610, 113402, 167002, 113530, 164767, 113632, 144925,
    56938, 113749, 135930, 133922, 165995, 113869, 123314, 113929, 57028, 167628, 118429, 114233,
    114259, 153398, 167633, 167054, 167660, 123329, 17072, 167670, 167686]
private theorem eq22c0 : m14 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -3, 4) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [167701, 78777, 122922, 166406, 156004, 114916, 164999, 17753, 165022, 17868, 119639, 33141,
    31417, 115054, 165027, 58185, 167722, 115105, 122956, 167732, 106763, 167753, 165123, 167767,
    167790, 167792, 167808, 127419, 167839, 165226, 167849, 18521, 167862, 165287, 18612, 167875,
    122970, 123360, 165301, 167889, 58628, 115325, 167905, 118905, 123545, 167930, 45290, 123021,
    19256, 167948, 167952, 167968, 118062, 123567, 167992]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -3, 4) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m14 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -3, 4) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [9, 8099, 168003, 8207, 20584, 154539, 27294, 49817, 154019, 74613, 85089, 168029, 20425,
    141183, 70155, 60409, 25524, 95824, 115989, 47301, 8692, 115952, 145574, 47956, 95183, 20432,
    115939, 168044, 168057, 924, 165689, 461, 33543, 47332, 1136, 145407, 1061, 168079, 96079,
    70566, 163247, 163280, 8417, 116006, 79849, 1007, 9687, 52506, 9152, 31980, 154369, 168087,
    168103, 3451, 36148, 165560, 70458, 39460, 163312, 145608, 9967, 1281, 71222, 21143, 1444,
    1668, 102742, 168116, 60194, 60455, 168138, 145940, 168150, 142252, 146726, 10371, 168175,
    10465, 163384, 163543, 11873, 111357, 22518, 84977, 11394, 163597, 116565, 117010, 117112,
    72741, 2573, 12119, 22603, 147067, 40696, 163681, 4007, 22703, 111098, 168183, 117379, 128377,
    111782, 83284, 116703, 83971, 14070, 168204, 164106, 168215, 168229, 165932, 164285, 143911,
    30987, 148492, 117504, 164647, 168244, 167031, 168269, 114437, 117863, 142510]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [36307, 58940, 8109, 39156, 20164, 8207, 25339, 154539, 47956, 27294, 154019, 33543, 8417,
    20432, 70243, 28563, 74619, 115939, 59557, 70312, 36594, 115989, 115952, 28642, 8513, 20425,
    52500, 116157, 109772, 74714, 116002, 1028, 21649, 145608, 77816, 9967, 168284, 118238,
    145407, 104222, 9454, 76908, 120522, 23188, 116565, 163681, 33878, 116703, 36393, 33184,
    85341, 52814, 26076, 1061, 1664, 110074, 60455, 168138, 79965, 10371, 168290, 10465, 122428,
    23116, 11808, 22518, 118733, 78026, 122585, 11394, 163597, 117010, 75509, 12119, 3982, 37580,
    111098, 26871, 30537, 111718, 40922, 111782, 83284, 112675, 83971, 118809, 117504, 122740,
    123310, 114437, 68062, 168304, 168324, 117863, 117926, 44997, 74436, 121627]
private theorem eq24 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [39156, 168029, 59038, 165442, 168003, 70194, 51796, 59215, 74613, 150805, 8513, 123586, 154019,
    25524, 145130, 70243, 141183, 8692, 28555, 79620, 60409, 80296, 70312, 52922, 76756, 154539,
    79849, 47301, 59557, 95153, 118238, 80484, 28478, 74630, 145608, 9687, 168337, 168354, 80519,
    52220, 92343, 116006, 70458, 168284, 49972, 70922, 168079, 96079, 163247, 894, 168374, 145841,
    168183, 59994, 1028, 163312, 26335, 75054, 141240, 21143, 59586, 52500, 104222, 142218, 70566,
    168398, 60683, 61181, 22314, 3451, 168290, 23188, 142257, 84977, 163681, 22702, 123649,
    168404, 168427, 128377, 111752, 55465, 1007, 108885, 52366, 85341, 53121, 145467, 52341, 1888,
    38813, 52818, 151791, 163280, 168447, 154369, 168457, 142252, 146762, 168175, 145785, 119093,
    163384, 168477, 146899, 146192, 102815, 163543, 118733, 26760, 141531, 163597, 72741, 168490,
    34234, 123209, 141594, 147067, 26820, 168504, 166787, 4130, 145020, 168516, 77716, 132136,
    168204, 139196, 168542, 132474, 64853, 64909, 46548, 164285, 141848, 164320, 168557, 148492,
    142492, 24492, 168244, 121584, 68062, 142510, 92197, 167100, 168567, 58570, 168587, 19896]
private theorem eq25 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [58940, 8109, 31663, 39156, 20133, 25339, 28318, 51796, 123586, 8417, 70194, 59215, 70243,
    28563, 8692, 79620, 135845, 70312, 58949, 20516, 115939, 59557, 52389, 36594, 80296, 52220,
    74714, 8513, 123606, 118238, 120633, 109772, 141179, 92343, 35663, 52500, 118251, 76756,
    168044, 168183, 116002, 1028, 9217, 3107, 110074, 60683, 118329, 120522, 23188, 142257,
    123133, 26760, 141531, 54803, 141594, 26820, 22702, 123649, 120566, 55465, 70458, 59998,
    33184, 108885, 52814, 1280, 26076, 145467, 59586, 52341, 151791, 102742, 76891, 70566, 122292,
    79965, 142252, 72520, 71801, 10371, 50962, 122092, 122428, 163384, 168477, 119163, 94666,
    84977, 122585, 11394, 120552, 112293, 75509, 123209, 33878, 78133, 54072, 111688, 168427,
    77716, 111817, 83284, 55502, 112675, 12880, 4758, 14070, 132136, 5190, 168215, 168597, 78408,
    141848, 141895, 122248, 122740, 168244, 168608, 114437, 121584, 168324, 168639, 142510,
    168567, 58570, 44997, 58583, 123395, 123078, 123102]
private theorem eq26 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [69873, 51549, 75781, 84741, 58970, 115855, 154539, 58996, 123586, 92360, 51587, 35506, 109774,
    70128, 92981, 102372, 59265, 153969, 31696, 381, 32744, 102342, 59116, 144397, 59038, 25799,
    85104, 154330, 75910, 150805, 115873, 118513, 51720, 94440, 168640, 85187, 168665, 168685,
    51998, 95701, 168697, 136051, 168713, 59389, 70387, 52056, 59325, 142801, 47278, 8636, 150927,
    70566, 31932, 156426, 59883, 168141, 168733, 60286, 70609, 60299, 154349, 53121, 151066,
    151134, 151047, 116306, 9061, 71664, 102664, 52593, 151210, 123115, 151086, 33571, 168742,
    70898, 52490, 151198, 1578, 96203, 151226, 32901, 52553, 52447, 166519, 94379, 121692, 109955,
    9687, 141240, 1644, 168760, 150981, 151103, 168768, 156820, 168792, 168807, 1007, 26335,
    30014, 151145, 154357, 137817, 166087, 142675, 1547, 143756, 52780, 74741, 168821, 102749,
    107564, 60314, 168844, 116235, 70710, 94469, 151791, 47316, 92406, 52401, 60961, 146781,
    154891, 146008, 144618, 144479, 22314, 61272, 146804, 152016, 37278, 86852, 151597, 152178,
    146979, 168848, 146300, 111324, 128448, 151702, 154156, 83842, 151737, 168870, 168889, 122207,
    76055, 2955, 142847, 52911, 154369, 141313, 167156, 72429, 96211, 168908, 168922, 151160,
    92559, 81990, 151416, 155153, 145773, 138541, 168941, 95281, 154081, 85660, 156882, 163329,
    123450, 122071, 147480, 168951, 137839, 145785, 71340, 168970, 71375, 168986, 146870, 151548,
    146880, 94213, 168997, 169008, 54546, 77540, 169028, 169044, 29661, 94584, 158233, 29691,
    157951, 136792, 137001, 169061, 158268, 158562, 169079, 169099, 154114, 72977, 169111, 152527,
    169121, 156814, 154164, 154756, 156493, 93787, 76071, 147696, 97690, 169149, 55564, 152626,
    152642, 87137, 169155, 12864, 147410, 152709, 54170, 169176, 169191, 116764, 151330, 46001,
    155090, 83423, 169213, 124227, 155112, 72485, 146708, 155132, 145714, 169231, 60900, 146063,
    146071, 2117, 71268, 3423, 71856, 169233, 169259, 122092, 71128, 3427, 110690, 110722, 145820,
    145829, 169274, 151515, 169291, 144205, 85895, 85918, 168477, 104578, 71466, 169303, 82004,
    146997, 54631, 53685, 163541, 123170, 112131, 23353, 163576, 116534, 97045, 169325, 169335,
    71538, 72714, 169346, 117042, 122603, 116579, 103211, 75493, 169366, 63163, 32947, 169388,
    97212, 168490, 169405, 163901, 93670, 169419, 105342, 169429, 156475, 152530, 169441, 151749,
    112532, 169467, 156544, 96774, 154200, 169486, 83319, 147349, 169498, 147380, 123483, 55579,
    139070, 146675, 152735, 123491, 151801, 151850, 169513, 120389, 169525, 94519, 74777, 146137,
    169543, 62015, 122447, 156778, 166184, 169564, 107770, 142694, 169581, 169595, 169614, 117057,
    35717, 72771, 169624, 62290, 102989, 55117, 155325, 169634, 152582, 112611, 169659, 146617,
    105743, 125174, 169666, 143877, 169684, 169701, 169712, 73247, 14327, 169731, 169746, 159198,
    169761, 159217, 169776, 73299, 169798, 91849, 159253, 159265, 169815, 81302, 152939, 169834,
    169849, 152949, 152967, 148168, 169871, 169885, 169895, 155486, 169908, 148211, 169921,
    106316, 169948, 156566, 154212, 169953, 169983, 148282, 153009, 153024, 169990, 170003,
    170020, 141918, 170047, 138048, 170051, 170067, 109408, 170093, 5889, 103724, 153058, 160033,
    170102, 15262, 170121, 170142, 66025, 153080, 95685, 170145, 160138, 170167, 170181, 170200,
    170211, 170238, 170254, 170263, 15428, 170284, 170299, 170311, 170324, 170344, 170367, 170375,
    56402, 170398, 170410, 170420, 170444, 160420, 42929, 170462, 170473, 56481, 170493, 153201,
    153231, 170499, 155659]
private theorem eq27c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [148855, 170519, 170541, 160595, 170558, 170575, 140433, 67126, 148986, 148998, 170591, 153303,
    166374, 88839, 153349, 170596, 170623, 149046, 170630, 135583, 170643, 170657, 170678, 149107,
    38110, 170692, 160957, 170713, 170726, 170748, 170763, 143408, 170774, 170785, 161149, 170801,
    166008, 167010, 170818, 84518, 170845, 170848, 170868, 170891, 161206, 164852, 170905, 170924,
    170930, 170950, 57045, 170971, 170985, 149542, 171007, 171008, 154301, 171033, 134558, 171049,
    153541, 171059, 149787, 149799, 154463, 171083, 149815, 171102, 171111, 149842, 171130,
    144946, 141039, 157339, 171139, 171159, 58042, 121256, 171182, 171198, 171211, 171227, 171242,
    171259, 171268, 171285, 171299, 171318, 171341, 162078, 58298, 171353, 171364, 171387, 171393,
    171422, 171439, 171453, 165151, 171459, 127361, 171473, 171489, 171510, 171530, 162430,
    171550, 171561, 171577, 171584, 153783, 150299, 150370, 171615, 171630, 157428, 171638,
    171648, 150443, 171674, 171684, 156268, 171708, 75758, 162910, 171720, 162971, 47008, 171735,
    171752, 156386, 171763, 58850, 171789]
private theorem eq27c450 : m27c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0)
  c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0) (c27c0
  ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [47943, 49894, 20184, 115806, 47585, 107446, 90, 8560, 47161, 51625, 138015, 70068, 51670,
    51753, 70210, 51808, 51442, 150896, 39201, 145172, 115904, 20579, 265, 401, 118147, 35656,
    8365, 104151, 141184, 32716, 163197, 48481, 39362, 91181, 153993, 687, 157517, 171801, 171817,
    150785, 145278, 70382, 9791, 20476, 52135, 171839, 92468, 102394, 145492, 82975, 150947,
    150962, 50756, 157624, 171854, 154616, 85556, 85542, 145382, 145353, 128227, 59929, 110354,
    52861, 145407, 116794, 85352, 52500, 752, 9482, 95190, 108884, 92454, 145534, 116137, 82242,
    1612, 60409, 171865, 1384, 145375, 145608, 93373, 100420, 48524, 85570, 146249, 54655, 72285,
    52681, 45797, 71200, 157559, 102406, 60118, 145419, 145467, 35635, 145455, 52537, 171886,
    124072, 166171, 40467, 171900, 171914, 104677, 71499, 97019, 4873, 171930, 22844, 123150,
    102905, 1248, 77823, 9956, 49525, 52922, 36595, 1179, 171944, 110392, 50131, 60683, 3124,
    49588, 3143, 102033, 145708, 1755, 171961, 96340, 76214, 151940, 29515, 146045, 151987, 52973,
    155188, 146794, 171982, 53433, 171995, 85828, 27799, 116889, 2344, 172007, 71886, 163384,
    47462, 76269, 122363, 152117, 154063, 146919, 94648, 10554, 100539, 172018, 123161, 146217,
    152221, 10753, 23268, 172033, 26775, 22534, 172063, 172070, 172091, 142557, 53786, 116634,
    107792, 172108, 138939, 81137, 163997, 97528, 145863, 71153, 27926, 154183, 104903, 172123,
    145912, 147300, 87081, 12692, 83359, 3026, 1008, 144458, 52835, 52428, 1501, 145694, 104547,
    172130, 141342, 141307, 151348, 142872, 151836, 72527, 172158, 151404, 60864, 145731, 172160,
    80580, 110448, 172183, 116829, 172205, 157893, 144631, 53273, 92567, 172218, 50071, 93448,
    119868, 172238, 172251, 63048, 157786, 61371, 61953, 138257, 3451, 172265, 172286, 151461,
    53516, 10432, 2330, 145841, 157924, 39949, 151554, 120480, 147512, 152157, 172299, 172306,
    155269, 172322, 147547, 94570, 83556, 172339, 112098, 22497, 172354, 172376, 172394, 172404,
    34098, 172418, 172444, 55863, 54702, 163841, 62101, 163424, 86394, 172456, 104980, 172479,
    172490, 144211, 172507, 41289, 93146, 111491, 172520, 48867, 2559, 112306, 172530, 37462,
    102096, 172544, 172569, 172580, 86614, 13546, 111841, 147219, 96698, 146494, 172597, 172614,
    86087, 147671, 102459, 96726, 96739, 139045, 158721, 172630, 87348, 96806, 142570, 27638,
    55533, 146563, 146595, 81182, 97702, 152684, 105459, 147398, 64015, 146644, 55644, 172642,
    62993, 5164, 155059, 152749, 97746, 172661, 172677, 172701, 172716, 172731, 148150, 172739,
    98628, 152985, 152995, 172767, 172768, 172796, 172804, 172829, 172842, 87984, 73461, 172853,
    172874, 91969, 172884, 172908, 172913, 172929, 66212, 56251, 164574, 172945, 172962, 172983,
    153246, 172997, 173014, 156599, 173036, 173046, 173066, 113465, 173086, 173092, 173116,
    149012, 153336, 173125, 173147, 173158, 173175, 173190, 161196, 173211, 173220, 173240,
    149584, 149614, 153519, 173263, 153529, 149684, 149750, 173276, 161840, 141000, 173285,
    165074, 99024, 103811, 173302, 68771, 173322, 90601, 173341, 173354, 173369, 173391, 173404,
    173411, 103974, 173434, 150234, 150260, 150278, 150401, 150416, 91001, 153848, 153858, 173449,
    74492, 19896, 150649, 150707, 101670]
private theorem eq28 : m27 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [28, 20080, 742, 27431, 102645, 59186, 57, 35852, 8171, 145136, 20349, 8181, 241, 50823, 36670,
    27752, 280, 173461, 150840, 9351, 76153, 166034, 93355, 173487, 8326, 52893, 39561, 91501,
    151374, 173491, 96335, 143518, 86751, 108048, 82179, 52576, 48460, 46204, 1888, 3106, 27741,
    21079, 1953, 173513, 3262, 104638, 21885, 33640, 50976, 146096, 116902, 94556, 110806, 55761,
    146451, 34352, 97519, 173523, 62754, 41496, 41781, 41022, 146517, 151766, 37731, 145933,
    147321, 96823, 105447, 118396, 173536, 155708, 148892, 88854, 173565, 173573, 150453, 173595,
    45521]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 7, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [28, 20080, 47604, 742, 27431, 115870, 102645, 57, 145163, 145136, 8171, 8181, 115836, 241,
    109890, 50823, 36670, 150840, 9351, 280, 145340, 52893, 39561, 3106, 96079, 96335, 143518,
    116223, 9679, 102721, 1888, 145620, 104222, 21079, 1953, 156866, 3262, 104638, 53171, 21838,
    21885, 40070, 50976, 146096, 94556, 146192, 55761, 63483, 146451, 97515, 155041, 156526,
    111885, 146517, 145933, 147321, 37094, 173615, 173630, 173536, 148892, 148958, 126271, 88854,
    69509, 173573, 173637, 45521]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 5, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat := [8087]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 7, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [8087]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 5, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [28298, 31663, 8171, 107446, 8181, 51625, 166034, 102645, 51670, 27295, 265, 115870, 20433,
    145172, 39201, 74613, 48481, 118957, 109879, 141183, 142200, 70324, 123606, 35656, 115904,
    109779, 173650, 163129, 109890, 122004, 92468, 894, 141184, 8365, 145492, 100226, 102721,
    145130, 163177, 173669, 1248, 110013, 82242, 1888, 138171, 173687, 60118, 145534, 157624,
    145355, 71113, 27412, 60455, 151001, 173704, 163204, 108885, 52701, 54255, 96079, 110218,
    163247, 163280, 83010, 10038, 9482, 102698, 21345, 157559, 752, 60409, 9802, 94180, 45797,
    39532, 70864, 9679, 102406, 70945, 96058, 171865, 71200, 145375, 145455, 39777, 21079, 146249,
    85940, 77360, 116223, 1008, 60028, 116054, 110392, 104222, 110149, 52537, 173718, 71259,
    173741, 2076, 151940, 53273, 158204, 76224, 155188, 173744, 166171, 138257, 157803, 145841,
    10554, 100539, 110972, 171900, 152221, 53755, 4873, 143138, 155041, 72285, 146533, 62993,
    154769, 52366, 85341, 100724, 154784, 173775, 70805, 156838, 156460, 60683, 173786, 173799,
    1916, 138483, 1987, 154840, 83110, 173810, 137213, 85709, 173824, 142891, 53433, 27799, 3451,
    145802, 173845, 163384, 27809, 146192, 152157, 131435, 86864, 173859, 173875, 10753, 155001,
    23268, 96975, 138416, 163424, 107777, 111012, 53740, 97116, 163627, 93146, 92873, 173893,
    116634, 119066, 92615, 154400, 156526, 111885, 86087, 145933, 13627, 4573, 146603, 81182,
    152658, 64015, 83361, 52681, 123150, 144458, 163267, 71696, 1662, 108897, 156511, 151836,
    145708, 172160, 151876, 156866, 110504, 50079, 173905, 173934, 61953, 71401, 135333, 157924,
    151525, 173948, 122363, 39949, 173952, 146899, 120480, 121487, 155269, 146957, 147017, 173983,
    146272, 172377, 118733, 71996, 172404, 163841, 163370, 105017, 173986, 55910, 41289, 72074,
    12092, 172520, 119217, 34319, 138939, 119892, 112410, 137350, 147652, 172597, 147671, 155332,
    111922, 155349, 147300, 22844, 105384, 147321, 37094, 174009, 34399, 174019, 5077, 112696,
    56100, 97746, 174044, 164178, 174057, 172716, 148150, 172739, 174069, 174080, 174097, 174116,
    157078, 148253, 152995, 173630, 174133, 174146, 174175, 159954, 174179, 174197, 174210,
    148435, 160113, 172874, 174231, 157117, 174254, 174256, 125614, 172929, 174281, 174292,
    174313, 160572, 155675, 174327, 67148, 149012, 126271, 174346, 164697, 173125, 174357, 117637,
    174371, 174390, 164748, 174410, 174425, 140633, 140654, 174442, 174456, 174465, 56999, 164846,
    174489, 140664, 149522, 153519, 154275, 155946, 174502, 174516, 17645, 174542, 174558, 174565,
    174579, 174596, 157351, 161923, 174617, 120185, 174638, 165273, 173411, 174640, 150234,
    150367, 174669, 69509, 174673, 174688, 150401, 174711, 157454, 166433, 153858, 173637, 104092,
    74492, 19896, 150649]
private theorem eq33 : m27 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [20080, 28, 49894, 47943, 47585, 47604, 47161, 145163, 8560, 104151, 27431, 115806, 51753,
    39362, 50823, 145136, 115836, 150947, 154616, 145340, 82179, 8303, 241, 76697, 145291, 95190,
    20579, 51442, 70210, 153993, 174730, 36670, 50768, 60110, 145382, 82975, 9791, 150962, 687,
    47207, 52893, 145407, 36595, 116137, 85352, 145620, 1612, 154063, 154957, 147258, 146508,
    87081, 105459, 54234, 110354, 1384, 118222, 75054, 52861, 52500, 141223, 3106, 1501, 145694,
    49588, 22213, 145731, 1755, 171961, 96340, 124072, 146045, 92567, 40070, 50976, 71886, 155262,
    104677, 13546, 120587, 146451, 111841, 96698, 146494, 62805, 147265, 171930, 104882, 96726,
    104903, 146517, 174744, 172630, 12692, 154431, 97702, 146644, 5164, 174764, 174779, 108333,
    27023, 73461, 174790, 156599, 148958, 153336, 173263, 153529, 149684, 153654, 150260, 150278,
    150503, 174800, 25204]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 3, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [104151, 28408, 94360, 27431, 145163, 115806, 51442, 8479, 8560, 76697, 145136, 47161, 141166,
    92343, 20944, 39362, 31677, 143485, 118665, 59182, 94462, 82179, 118599, 8591, 1350, 21040,
    163252, 75877, 115836, 52031, 174817, 38781, 145620, 59795, 95190, 60110, 82924, 52893, 59615,
    174730, 82986, 110231, 174835, 687, 50768, 145278, 59397, 36563, 102905, 116320, 75054, 1328,
    116137, 128316, 85542, 9569, 84861, 116189, 166127, 118222, 145382, 25681, 116077, 21268,
    141223, 52865, 96270, 61181, 147435, 158162, 146045, 174863, 174878, 71886, 155262, 38828,
    102815, 158022, 146451, 147258, 146494, 104883, 146559, 112671, 146644, 54234, 29425, 21376,
    145557, 154823, 38813, 1501, 145694, 143601, 49588, 144315, 156854, 137198, 145731, 157771,
    144106, 93448, 120687, 50976, 174885, 174905, 116443, 110759, 174919, 47463, 53556, 146147,
    104655, 36887, 156967, 154387, 163824, 138559, 142257, 118750, 112165, 174937, 120591, 111841,
    97561, 174957, 147265, 154431, 37127, 13709, 5135, 155059, 174971, 159059, 142375, 155503,
    24026, 166300, 148325, 108333, 157102, 5983, 172908, 174991, 174996, 175015, 164628, 122740,
    166356, 175029, 175046, 160729, 160910, 160967, 149178, 126453, 155830, 175058, 123282,
    164827, 166392, 134740, 161911, 175085, 117913, 117926, 175090, 175114, 103934, 175128,
    173369, 150278, 90976, 156247, 150503, 58814, 157487, 156412]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 1, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat := [8087]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 3, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [8087]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 1, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [8087]
private theorem eq38 : m27 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [8087]
private theorem eq39 : m27 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 1, 4) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [84743, 115855, 123586, 51605, 115791, 59038, 70016, 59215, 79180, 141183, 70194, 115908,
    141184, 76697, 142200, 109779, 115887, 51796, 8479, 31696, 381, 118599, 120417, 70324, 33276,
    92343, 70458, 8782, 82814, 175144, 153993, 123606, 70387, 70243, 129597, 175156, 142817,
    118562, 150876, 70312, 150927, 175175, 109890, 168697, 122012, 163177, 74630, 52041, 70345,
    173669, 8591, 100226, 157559, 151103, 94496, 116223, 154769, 54255, 166087, 70922, 39777,
    70945, 128312, 38813, 151791, 38783, 82924, 154784, 29425, 151170, 52714, 142675, 85341, 1397,
    116320, 45797, 108885, 70898, 144458, 52634, 123113, 71188, 79215, 59615, 79920, 128232,
    59915, 77360, 70566, 95721, 26391, 26404, 9687, 173775, 118243, 141223, 157591, 59795, 80296,
    52331, 122292, 110039, 60293, 59971, 70864, 145557, 154823, 82986, 110168, 110406, 138191,
    110102, 83010, 894, 166515, 74844, 157574, 80556, 9266, 163267, 142218, 27486, 163247, 142857,
    79373, 151017, 175184, 74752, 141240, 52865, 110149, 21447, 104173, 79965, 142847, 156820,
    156838, 9378, 1436, 52922, 163204, 110026, 116356, 137160, 75146, 157700, 84861, 138465,
    72461, 137198, 137203, 169231, 175208, 26454, 124019, 173741, 131180, 60961, 151940, 158162,
    76224, 85759, 122073, 83157, 144106, 10406, 157918, 120687, 146899, 53602, 54569, 155269,
    116189, 61598, 143609, 108897, 141338, 96270, 175221, 84922, 142872, 71259, 76166, 175232,
    83110, 166155, 141468, 60827, 35301, 141503, 168922, 144080, 175256, 53211, 151931, 144631,
    141368, 142891, 175269, 53299, 163343, 146063, 123450, 53407, 154682, 94542, 173845, 156954,
    157653, 61539, 166543, 123620, 122443, 104655, 175292, 175296, 85940, 23268, 102815, 175316,
    55814, 21143, 100474, 138483, 1987, 144602, 138517, 141487, 39973, 72528, 110548, 173824,
    152007, 166175, 172238, 2186, 61358, 61953, 122499, 152052, 145802, 157647, 145841, 110759,
    135333, 163384, 53580, 120480, 38824, 173859, 71969, 36887, 156967, 111336, 111384, 72691,
    163841, 105017, 54788, 169331, 111004, 111012, 118756, 55910, 53755, 156791, 167336, 117191,
    63830, 175328, 166099, 46367, 158616, 77619, 166787, 4118, 72191, 112387, 146414, 158419,
    175356, 144567, 118799, 175375, 77326, 121789, 112410, 128456, 175387, 175402, 136360, 169429,
    158805, 72323, 78261, 175422, 71842, 3423, 71130, 175437, 156739, 168290, 169274, 77514,
    157924, 154719, 168477, 62041, 75448, 163824, 142257, 141519, 103134, 172377, 83581, 112139,
    141531, 175444, 29691, 92849, 111396, 138416, 72714, 142282, 157978, 129000, 29356, 83626,
    175459, 158022, 100871, 163644, 169099, 55048, 144683, 144530, 122472, 141594, 128446, 175483,
    54013, 146349, 55295, 63299, 175492, 175514, 175528, 175536, 163701, 143595, 142915, 123649,
    146390, 81066, 175556, 124779, 137350, 147660, 120591, 96680, 175576, 166127, 174957, 111885,
    156814, 104883, 112568, 112600, 146559, 22844, 147321, 169486, 167269, 141670, 141682, 175595,
    121827, 119289, 13709, 175614, 83897, 5135, 83066, 77241, 175624, 47463, 76266, 166729,
    169564, 84977, 78008, 163593, 118750, 54737, 175639, 12050, 117046, 163627, 53813, 175660,
    97212, 117145, 119066, 163675, 123198, 34234, 112306, 158089, 169079, 13266, 34319, 123209,
    146323, 12275, 117256, 121531, 112346, 175679, 123674, 72207, 137961, 40874, 116675, 138765,
    83790, 175688, 175701, 144557, 138996, 175714, 143080, 154400, 175729, 137289, 164011, 175746,
    152562, 169467, 156493, 26991, 71177, 55465, 146603, 175771, 144711, 11630, 112696, 118396,
    123501, 30266]
private theorem eq40c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1, 0)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [123170, 122545, 112193, 119892, 55090, 175783, 141420, 138729, 83252, 175806, 175820, 158128,
    175837, 55600, 64059, 175842, 64083, 175859, 141743, 164093, 139196, 141753, 141774, 175884,
    175891, 87480, 175907, 175928, 164155, 139313, 175939, 175967, 64420, 142954, 143877, 84047,
    175975, 142375, 175991, 176006, 176017, 41982, 139398, 142398, 176035, 144143, 64501, 169761,
    176054, 98171, 176078, 176084, 164225, 165917, 166250, 176101, 176127, 176131, 5363, 159410,
    64832, 176148, 64877, 84119, 147815, 64909, 176167, 176184, 105996, 159503, 166935, 176199,
    159514, 159523, 176211, 176224, 176248, 145055, 65117, 176268, 176276, 176297, 176313, 141848,
    164290, 176324, 159579, 176347, 176363, 148119, 166274, 159633, 176379, 176396, 176406,
    176419, 65471, 132742, 169895, 73328, 159772, 166300, 176438, 65703, 176460, 173630, 176478,
    159883, 176486, 142405, 176504, 159916, 141918, 132923, 170033, 138048, 148375, 132935,
    176520, 176542, 168557, 148398, 81409, 164454, 176554, 160047, 176563, 15262, 144799, 176589,
    144245, 139766, 176593, 176621, 142438, 164481, 174256, 88264, 176636, 174281, 73537, 176646,
    56347, 176667, 176680, 112909, 160395, 6045, 176703, 176705, 94333, 92922, 113008, 140061,
    42894, 174313, 113040, 160477, 176733, 122752, 176748, 176756, 145065, 176769, 56641, 176790,
    176803, 176831, 176838, 66662, 176863, 176871, 176895, 176898, 66702, 176924, 176940, 176950,
    176963, 176981, 6641, 177002, 177017, 142492, 177028, 177051, 177061, 177086, 148540, 177097,
    177110, 136676, 177135, 177142, 66843, 117576, 113359, 122787, 177159, 177172, 177190, 166325,
    177214, 177229, 28034, 148679, 140364, 153151, 164647, 177236, 177250, 177272, 160580, 175029,
    160595, 177293, 140433, 135797, 133688, 177306, 148986, 177317, 153281, 177330, 177347,
    122808, 117611, 177375, 117637, 144151, 155810, 67327, 144890, 126453, 177381, 157188, 177404,
    56938, 67497, 177410, 177434, 175058, 123282, 126602, 167010, 170868, 177449, 177461, 170971,
    144026, 57080, 134247, 114368, 44206, 177480, 161628, 177502, 114476, 123329, 57697, 177517,
    149317, 89823, 142061, 177534, 73953, 177545, 142089, 177557, 134418, 121103, 121112, 84579,
    121584, 68010, 177581, 167670, 177599, 177610, 177617, 177632, 177658, 114614, 177669, 177686,
    177700, 177721, 161706, 155933, 173235, 114692, 89992, 177734, 149666, 161781, 166392, 149750,
    177744, 177760, 171059, 177791, 174512, 161840, 177792, 177814, 114855, 130760, 177832, 90123,
    157320, 174558, 177843, 177866, 143720, 177885, 142113, 166406, 177901, 68416, 177904, 177933,
    144946, 177937, 164990, 177963, 149932, 164999, 157366, 17753, 141073, 157391, 177968, 17813,
    142510, 119639, 177995, 178012, 171259, 171287, 167722, 178018, 115147, 174617, 178040,
    162154, 165123, 162176, 178054, 178064, 174638, 165151, 178093, 167792, 178109, 127406,
    103934, 178114, 178136, 162350, 178158, 178174, 178184, 165273, 178196, 162435, 58530, 162475,
    162482, 178220, 168567, 157410, 58570, 119979, 123382, 178227, 178245, 150020, 150032, 150080,
    150143, 178270, 178273, 178294, 178309, 178334, 167905, 45183, 178339, 118905, 178359, 24944,
    178377, 178394, 79019, 123545, 178401, 178429, 178443, 178454, 178478, 81822, 178482, 118027,
    178509, 178514, 178529, 115552, 178545, 178568, 174640, 178580, 178597, 178615, 150297,
    128918, 162813, 178625, 178641, 178656, 178687, 174711, 90976, 178694, 165355, 178710, 157454,
    153858, 178723, 156268, 162874, 178739, 75758, 58661, 162910, 118062, 123567, 115647, 162927,
    58687, 178765, 135222, 74492, 166470, 178774, 178799, 178811, 156305, 47008, 150635, 58814]
private theorem eq40c450 : m40c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1,
  0) c40c450 = m40c450 := by decide +kernel
private noncomputable def c40c900 : List Nat :=
  [178817, 178845, 178860, 156336, 178867, 156386, 150688, 171761, 178881, 157487, 178904, 178913]
private theorem eq40c900 : m40c450 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1,
  0) c40c900 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1, 0)
  ((c40c0 ++ c40c450) ++ c40c900) = m40 := (fastChain (fastChain eq40c0 eq40c450) eq40c900)
private noncomputable def c41c0 : List Nat :=
  [8118, 38694, 58949, 58970, 75781, 35506, 141166, 74574, 27295, 8181, 154539, 166034, 28408,
    51720, 150805, 58996, 25524, 75910, 85104, 145172, 20433, 145130, 48481, 51670, 39201, 51625,
    79320, 32744, 74613, 115870, 35656, 118957, 116006, 118176, 115894, 85187, 154520, 9061,
    109879, 163129, 141200, 116306, 31789, 166079, 178938, 154568, 26335, 25681, 60118, 39453,
    136051, 150828, 59519, 51998, 36415, 59325, 168713, 79620, 95153, 95809, 33306, 143485, 33501,
    92468, 94469, 20944, 109947, 21345, 1644, 154597, 142167, 109852, 9679, 1888, 138198, 120323,
    108739, 59828, 3102, 1350, 21268, 1662, 25873, 154654, 9976, 178959, 9859, 163197, 60028,
    118222, 110372, 151226, 104222, 96079, 171840, 59883, 52553, 52447, 156661, 75877, 9482,
    52056, 1007, 155074, 151145, 70710, 168768, 154657, 10038, 39532, 70786, 71696, 110231, 60080,
    27412, 178965, 9214, 71200, 33245, 110013, 143756, 116246, 157616, 9569, 36702, 144479,
    168848, 178977, 52366, 52401, 121692, 116235, 53121, 116792, 21079, 61181, 71765, 138387,
    178995, 146008, 36763, 158206, 155188, 29208, 152016, 116443, 151548, 146160, 27809, 111244,
    75399, 155307, 128377, 169129, 94716, 9533, 52893, 116054, 145467, 82858, 60683, 173786,
    173718, 156511, 179022, 60770, 137176, 151850, 155132, 173810, 156866, 11680, 22314, 85660,
    156882, 157771, 151433, 173934, 39949, 146147, 155262, 169303, 154387, 122566, 83591, 3660,
    62406, 168183, 179026, 4341, 152465, 179048, 61732, 72977, 172597, 76055, 132036, 14038,
    110273, 70805, 151801, 154369, 72429, 155090, 151836, 154840, 77436, 143135, 179066, 166204,
    154891, 146071, 136305, 157803, 146870, 37255, 80316, 166658, 146192, 179076, 10627, 116926,
    29661, 172404, 136792, 163424, 112165, 37391, 179103, 72074, 169366, 63163, 158292, 179104,
    23460, 86984, 155034, 158397, 179122, 2765, 62322, 131907, 26837, 4955, 83205, 158634, 77633,
    119261, 147126, 26889, 62547, 179144, 147147, 37630, 11478, 138976, 117349, 2861, 103486,
    102146, 179159, 158684, 111752, 166128, 156526, 154156, 120791, 143518, 154756, 155332,
    179179, 146533, 156544, 145933, 154200, 37094, 179199, 179212, 112667, 152634, 30596, 87137,
    5077, 62958, 118652, 2975, 54170, 112717, 54234, 60110, 100724, 179220, 169259, 118698,
    122363, 110808, 104227, 179245, 138559, 118733, 179253, 179273, 163576, 130442, 116534,
    143618, 100820, 71538, 163865, 72044, 122603, 75493, 168490, 55141, 80990, 47494, 23522,
    179285, 147116, 179306, 179315, 4147, 104800, 39008, 121772, 156977, 111662, 163976, 138445,
    72967, 82645, 83796, 152480, 123261, 22749, 151694, 155325, 174937, 128471, 152527, 158706,
    154164, 22827, 154431, 4440, 62894, 118627, 139070, 179343, 2955, 152735, 83361, 159059,
    105743, 179348, 82112, 137396, 5205, 179365, 159273, 132341, 179389, 147742, 179395, 164241,
    166261, 132474, 108143, 155416, 166886, 179415, 166907, 179430, 179450, 179458, 179482,
    179498, 46548, 108203, 152899, 144375, 179507, 98474, 84186, 159618, 152967, 148168, 34559,
    179535, 23962, 155486, 152995, 65686, 159802, 15028, 174146, 179541, 142430, 5812, 170051,
    24109, 179555, 148435, 66025, 174231, 179582, 5983, 179598, 112892, 66407, 122715, 179607,
    179619, 142464, 179632, 122740, 130107, 179657, 179679, 179681, 120937, 113384, 148661,
    157146, 155583, 142995, 24476, 155651, 179704, 170541, 160572, 155675, 174327, 136006, 153303,
    179722, 126271, 153349, 160729, 174346, 160831, 179735, 174357, 164767, 67394, 160934, 161174,
    170889, 113929, 140664]
private theorem eq41c0 : m40 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, 4) (1, 1, 0)
  c41c0 = m41c0 := by decide +kernel
private noncomputable def c41c450 : List Nat :=
  [153391, 179746, 157205, 179774, 179781, 179795, 179809, 179833, 179852, 179859, 154275, 134558,
    179878, 155992, 179896, 179906, 165022, 156077, 161923, 115054, 179932, 162163, 179936,
    179953, 179976, 165152, 162224, 58391, 179984, 180001, 180017, 156099, 180032, 58628, 121340,
    180056, 180066, 180091, 180109, 180123, 180136, 162748, 162762, 153783, 150278, 180145, 76634,
    180173, 69509, 174673, 180176, 19703, 166433, 74411, 180207, 128022, 180214, 180233, 107362,
    162951, 128109, 162975, 163024, 180244, 171789]
private theorem eq41c450 : m41c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, 4) (1, 1,
  0) c41c450 = m41 := by decide +kernel
private theorem eq41 : m40 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, 4) (1, 1, 0)
  (c41c0 ++ c41c450) = m41 := (fastChain eq41c0 eq41c450)
private noncomputable def c42 : List Nat :=
  [51549, 69873, 25239, 8171, 94360, 25799, 115806, 154019, 265, 70128, 102372, 94440, 27431,
    59116, 145136, 154330, 59182, 59265, 151066, 8365, 145492, 144397, 20875, 102721, 36739,
    165460, 75951, 94180, 115836, 20665, 39362, 1008, 145355, 36623, 31677, 118517, 50768, 52757,
    9802, 163150, 151047, 47332, 75054, 154357, 21419, 96058, 60409, 166053, 146781, 28451, 59397,
    36563, 151134, 120281, 9301, 145375, 145638, 30014, 116337, 122327, 130486, 32913, 3160,
    146045, 174878, 103211, 158034, 156718, 163729, 92981, 77823, 102664, 49972, 96203, 116137,
    52657, 22177, 156426, 60455, 163280, 141313, 1916, 147451, 120658, 121439, 3451, 151461,
    116462, 151278, 100752, 152157, 54550, 166713, 157882, 117057, 62194, 86068, 13627, 34399,
    62943, 123150, 21363, 71664, 145694, 102749, 146708, 151404, 151876, 155153, 138541, 180262,
    174863, 71268, 145785, 173952, 180279, 10598, 27831, 123161, 152221, 146997, 147017, 163533,
    157951, 180301, 3630, 97219, 163901, 72771, 93666, 92615, 111849, 97561, 72285, 27622, 83308,
    93785, 117426, 4456, 55564, 4573, 81182, 63991, 180313, 37827, 56100, 5179, 169684, 169712,
    91849, 174097, 155504, 166306, 159991, 125571, 172908, 174991, 175015, 67148, 175046, 166374,
    157161, 160743, 117619, 149107, 180322, 160967, 140633, 140654, 144937, 180349, 161268,
    157269, 114672, 149735, 17645, 174542, 117913, 117926, 162083, 162251, 162268, 165204, 150367,
    157469, 156247, 150503, 74435, 166451, 121402, 123071, 171735, 156412]
private theorem eq42 : m41 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [44, 25239, 8171, 168029, 115806, 25396, 8255, 154019, 216, 136956, 143, 20309, 109826, 25327,
    74581, 118147, 47142, 118531, 70529, 28360, 341, 8375, 31881, 20744, 59557, 168079, 8510,
    20875, 31677, 28478, 145492, 47301, 32341, 20665, 28555, 1691, 168337, 118517, 59397, 21419,
    60176, 35529, 50798, 50768, 49972, 28635, 180352, 32913, 36563, 84844, 22177, 1360, 80519,
    130486, 60409, 36623, 76794, 138208, 50017, 145638, 168284, 145534, 75054, 118238, 1624,
    52818, 145474, 1102, 150981, 9301, 80236, 116137, 52500, 118165, 52657, 1555, 145694, 120643,
    84784, 116119, 163280, 52220, 118683, 157694, 168457, 3160, 167280, 120658, 95223, 52992,
    110652, 151461, 62025, 166713, 167208, 116600, 62194, 72771, 166774, 142309, 2866, 168427,
    129616, 62929, 59998, 120281, 47316, 39674, 79328, 21363, 110061, 52341, 122327, 116805,
    110178, 110133, 79682, 60455, 180377, 142229, 168374, 151876, 180386, 165736, 124067, 121439,
    128400, 168175, 180402, 163491, 3451, 145785, 151278, 61532, 180279, 10554, 180417, 167184,
    180432, 82004, 112096, 116960, 180459, 100803, 112222, 124330, 158034, 3630, 97219, 158066,
    92615, 37498, 103301, 124411, 118360, 166583, 55325, 168504, 81051, 180467, 55397, 4130,
    158648, 123232, 50873, 26906, 96594, 50120, 168516, 120783, 116718, 4456, 55533, 55564, 4573,
    37827, 30626, 5179, 166822, 166835, 166948, 141869, 166973, 141935, 159991, 167556, 180495,
    180499, 180518, 148771, 148793, 160743, 67293, 67384, 160967, 140654, 67600, 161268, 122881,
    180543, 180555, 114943, 117913, 167077, 167100, 162083, 162268, 180566, 165226, 180581, 99293,
    162358, 165287, 167106, 122970, 167127, 168587, 118920, 167952, 123055, 115549, 121396,
    123071]
private theorem eq43 : m41 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -3, 8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [36312, 44, 51549, 69873, 25799, 31663, 168019, 28298, 92360, 8171, 70128, 180597, 94360,
    154330, 94462, 168013, 143, 142801, 94440, 39184, 109774, 51442, 8375, 109867, 28451, 118531,
    60314, 52281, 144397, 20516, 51924, 30014, 60409, 168733, 51654, 92981, 59397, 85285, 137817,
    168742, 60455, 166053, 32913, 51766, 174819, 50896, 102721, 76101, 118238, 154357, 59713,
    144190, 52757, 180618, 52537, 60347, 146781, 54550, 94584, 157951, 92615, 129616, 31677,
    36563, 151047, 79328, 59773, 1280, 102664, 74858, 52341, 52500, 151086, 168337, 116805, 83488,
    180638, 180642, 27799, 110690, 71375, 2432, 173952, 54511, 94213, 152157, 61559, 146997,
    54629, 180459, 138409, 62097, 53718, 54803, 53740, 103211, 116601, 72771, 93666, 41385,
    143138, 37498, 169498, 13627, 147380, 34399, 4573, 130890, 62929, 180313, 146675, 180671,
    180675, 180691, 180719, 180499, 92108, 149107, 128601, 67293, 144918, 67594, 174565, 180735,
    114975, 68569, 58042, 58358, 180744, 171550, 123085]
private theorem eq44 : m41 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -1, 8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [36312, 44, 25239, 31663, 28298, 58990, 168013, 70217, 143, 154330, 25396, 115806, 94360, 74581,
    70128, 109826, 20309, 168029, 80406, 94462, 59557, 8375, 51442, 50814, 35529, 118517, 28451,
    70529, 142801, 39184, 94440, 118531, 142178, 20516, 59397, 151086, 76756, 180760, 122042,
    52285, 51924, 28478, 20490, 30014, 154357, 59713, 168079, 130486, 9841, 144397, 31881, 174819,
    36563, 52933, 166713, 180775, 167136, 85285, 138208, 96203, 52420, 52757, 52341, 168337,
    52818, 59927, 52220, 124067, 54381, 61316, 61532, 79389, 54546, 137939, 75475, 55062, 96588,
    168427, 129616, 92981, 120281, 1519, 50896, 79328, 80236, 59773, 49534, 110061, 1280, 118238,
    52500, 122327, 116805, 76855, 79682, 180788, 180809, 77950, 118329, 121439, 168175, 71268,
    71375, 131322, 71894, 11214, 180279, 168997, 119019, 62025, 180432, 23310, 85953, 41276,
    26750, 26760, 180459, 138409, 54803, 13181, 167208, 75459, 141542, 41385, 172108, 37498,
    48932, 54044, 80966, 168504, 62422, 54064, 22702, 62512, 72860, 111671, 121655, 77752, 62929,
    56061, 180313, 180671, 31096, 120873, 180719, 180499, 180825, 148793, 180842, 67293, 160967,
    144918, 180861, 67594, 180868, 137765, 17097, 180885, 162268, 180746, 180909, 90678, 180921,
    118920, 74435]
private theorem eq45 : m41 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -3, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46c0 : List Nat :=
  [44, 25239, 8118, 38694, 31655, 58949, 115806, 109772, 141166, 25396, 74581, 168029, 8181,
    20309, 74574, 143, 25327, 28360, 31677, 58996, 28408, 70529, 85104, 39201, 74714, 82738,
    150805, 48481, 109826, 79320, 109810, 115894, 8375, 31881, 36339, 20944, 116002, 70191, 31789,
    118176, 82827, 51428, 79620, 118517, 118531, 28478, 20744, 35529, 59557, 59519, 109852,
    141200, 115971, 150828, 33501, 1644, 36563, 76891, 20516, 110372, 168079, 120633, 163197,
    76756, 60041, 145474, 122042, 32913, 59998, 120281, 9301, 21345, 59828, 21283, 118165, 9373,
    154597, 116119, 138196, 110273, 9533, 110061, 118238, 70786, 116054, 180352, 84784, 110229,
    71030, 60080, 9841, 108739, 118222, 101691, 168337, 116246, 79682, 77826, 180809, 76792,
    95701, 60028, 1519, 138208, 50017, 1624, 28635, 157624, 80519, 25873, 60176, 36202, 80484,
    61181, 60110, 47316, 9679, 109953, 155074, 79328, 80236, 1280, 21522, 52893, 70805, 21268,
    116805, 52818, 25871, 120643, 82667, 9569, 30019, 38721, 52220, 60841, 23014, 121439, 167136,
    137939, 111718, 165745, 110301, 9214, 120360, 116780, 33245, 116337, 59586, 116792, 52341,
    52500, 122327, 60683, 142229, 75166, 156511, 71765, 166609, 138506, 167280, 156866, 54268,
    85660, 95223, 29208, 52992, 168175, 11749, 110712, 116443, 110808, 146177, 180939, 62025,
    166713, 180432, 123956, 154387, 112096, 100803, 71525, 32036, 165881, 168427, 4440, 129616,
    4575, 14038, 112717, 54234, 110352, 145467, 76855, 75178, 179022, 124194, 60803, 138397,
    151876, 180386, 120658, 71810, 110505, 156882, 92566, 118329, 128400, 138319, 110652, 2157,
    22371, 138365, 36852, 40206, 146147, 27809, 61532, 123161, 82004, 180775, 26760, 138401,
    130442, 54803, 83591, 180950, 180965, 142298, 3630, 166774, 48932, 124411, 158389, 83723,
    168504, 83205, 96563, 22702, 26889, 21972, 96588, 50120, 180984, 117345, 37638, 2866, 152480,
    168516, 111752, 120783, 22749, 121655, 158468, 120831, 77752, 32103, 30596, 2955, 37827,
    30626, 138866, 152735, 63002, 122061, 39674, 121692, 31726, 100346, 59571, 74750, 28622,
    110178, 167152, 83427, 60770, 154840, 137176, 72506, 165736, 85639, 144479, 124067, 36763,
    93443, 95743, 122092, 48790, 122363, 111244, 180417, 119807, 10610, 37298, 116926, 23233,
    128281, 166561, 129914, 122539, 120714, 138545, 112118, 180459, 122566, 179273, 181004,
    167208, 112222, 75459, 141542, 119884, 124330, 158009, 103200, 181014, 83640, 116613, 72741,
    158034, 97219, 158300, 37498, 30420, 118360, 179122, 181037, 87275, 62317, 166583, 80990,
    26837, 180467, 55397, 179306, 78165, 158648, 156977, 72161, 111648, 78195, 50873, 62572,
    23574, 138990, 138445, 142309, 141642, 77716, 144695, 123261, 117426, 116718, 55498, 62894,
    118627, 62958, 147406, 29980, 32575, 118652, 2975, 112019, 116737, 54214, 142328, 142344,
    181051, 181057, 181085, 166801, 87515, 141788, 64345, 181088, 142929, 179348, 141819, 5205,
    139388, 159280, 159329, 181105, 181135, 181150, 132474, 181154, 64853, 181175, 166886, 65000,
    166907, 167496, 5464, 179458, 139455, 78408, 159563, 98474, 181192, 181205, 141869, 139584,
    159618, 181222, 142430, 141935, 167545, 160215, 66145, 181236, 181255, 122715, 31096, 139922,
    130652, 139944, 142464, 181277, 180495, 172983, 181280, 113315, 130107, 181309, 6805, 140280,
    140348, 142995, 180842, 160743, 174357, 67293, 164767, 67384, 160934, 140597, 117718, 80116,
    140652, 144937, 67600, 134008, 181324, 168608, 95032, 181339, 123515, 180868, 122881]
private theorem eq46c0 : m40 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -3, 4) (1, 1, 0)
  c46c0 = m46c0 := by decide +kernel
private noncomputable def c46c450 : List Nat :=
  [140849, 142100, 140920, 17097, 167061, 24720, 180543, 180885, 180555, 141035, 117868, 165022,
    114929, 8075, 141140, 115054, 181351, 167100, 122956, 162163, 181370, 162268, 181377, 165226,
    180581, 99293, 167849, 181396, 165287, 181413, 167106, 122970, 156099, 167127, 181424, 181440,
    58628, 181463, 181484, 180921, 81805, 180109, 181495, 118920, 123055, 162748, 128022, 180214,
    121396, 95623, 107362, 162975, 135251, 163024, 167992]
private theorem eq46c450 : m46c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -3, 4) (1, 1,
  0) c46c450 = m46 := by decide +kernel
private theorem eq46 : m40 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -3, 4) (1, 1, 0)
  (c46c0 ++ c46c450) = m46 := (fastChain eq46c0 eq46c450)
private noncomputable def c47 : List Nat :=
  [20133, 165420, 8255, 168003, 165442, 20547, 341, 8510, 25524, 145172, 59216, 118147, 166034,
    74613, 154539, 20594, 115870, 33306, 32341, 59397, 9976, 33337, 20665, 1691, 28581, 145130,
    32744, 50768, 8916, 92468, 141263, 33605, 76735, 25623, 151145, 60118, 165488, 781, 33686,
    181507, 20875, 109879, 47142, 166509, 165710, 94469, 21419, 104222, 154654, 36623, 152016,
    166679, 163414, 178977, 52389, 9547, 26335, 75054, 1173, 116137, 70710, 8963, 96079, 168447,
    118683, 21079, 29493, 158179, 22314, 3451, 11228, 10554, 26751, 116960, 136792, 138601,
    165770, 181525, 179104, 39008, 123232, 4456, 1007, 39532, 52366, 100724, 53121, 980, 151226,
    1888, 84844, 1555, 145694, 154657, 168398, 154369, 155090, 107582, 146008, 151433, 118340,
    146860, 169259, 165854, 146192, 123645, 166552, 118733, 166741, 29765, 122603, 116600, 168490,
    158066, 54979, 75509, 165865, 23460, 147067, 81051, 145020, 12393, 147126, 117338, 158684,
    5179, 159094, 166858, 46548, 166973, 66025, 117457, 15439, 181541, 117663, 123277, 73805,
    117913, 179932, 92197, 179953, 181567, 127419, 18588, 18612, 181581, 127769, 115549, 162988,
    171789]
private theorem eq47 : m46 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -5, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [8109, 58940, 79166, 20133, 39156, 48298, 76655, 341, 118147, 59136, 20547, 8510, 20594, 35602,
    32341, 59397, 20665, 130468, 8148, 51445, 8916, 142178, 1028, 3107, 781, 33337, 59216, 25819,
    142167, 141263, 109976, 138013, 115866, 47142, 82270, 109994, 1173, 28581, 181597, 163414,
    109875, 33184, 52389, 36594, 118203, 141307, 29493, 110792, 10554, 26751, 116960, 141399,
    122603, 75509, 12393, 122140, 123232, 117338, 4290, 4456, 20875, 100724, 9217, 9551, 50897,
    1535, 980, 8963, 151226, 38893, 145694, 107559, 32892, 110133, 28826, 21079, 116829, 10979,
    141389, 151433, 146860, 61106, 123645, 23225, 22472, 122585, 165770, 29765, 36997, 138632,
    116600, 30356, 80727, 2665, 111545, 138948, 26820, 39008, 50251, 137274, 61683, 111688, 4479,
    62977, 139074, 55735, 142354, 5179, 87604, 159094, 5190, 141887, 141895, 117457, 181605,
    122740, 167585, 181541, 117663, 181630, 114437, 142073, 31417, 117913, 181636, 181654, 58583,
    127769, 69319, 123078]
private theorem eq48 : m46 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -7, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [36312, 58930, 165442, 58990, 70217, 145130, 27295, 94360, 166034, 25524, 39184, 165420, 70120,
    115870, 20490, 9976, 74613, 95809, 130372, 142801, 92468, 59397, 168807, 92981, 50814, 20433,
    142178, 180760, 181672, 181597, 52285, 32716, 80406, 9061, 25681, 165710, 52420, 151086,
    104222, 154654, 154657, 21079, 109879, 59136, 32744, 52366, 60118, 59713, 1179, 22314, 181686,
    146192, 79389, 181702, 82645, 180313, 20875, 85285, 178977, 50896, 151145, 49534, 52933,
    21687, 70710, 52757, 107559, 145307, 9859, 181717, 10038, 151433, 10384, 165854, 61106,
    181735, 168997, 123645, 169303, 26750, 124875, 163414, 136792, 143618, 124295, 36997, 72074,
    168490, 41385, 179104, 55062, 23460, 142729, 54044, 62422, 72151, 39008, 121772, 147126,
    62512, 61683, 158684, 136339, 144580, 141438, 37842, 122740, 180518, 181541, 181756, 117663,
    144918, 161174, 142769, 119654, 179932, 180909, 181654, 181764, 181581, 69319, 180123, 79114,
    171789]
private theorem eq49 : m46 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -5, 8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 30 m49 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [2, 8109, 58940, 20133, 69925, 58990, 48298, 145130, 92981, 27295, 166034, 80406, 59136, 20433,
    20594, 35602, 25530, 20665, 8916, 142178, 3107, 130372, 142801, 9555, 70120, 59216, 1173,
    142668, 138013, 109875, 25819, 71200, 52389, 141263, 30009, 151145, 166509, 49534, 151086,
    96079, 28781, 26383, 141307, 29493, 179104, 80727, 144580, 141438, 82792, 39532, 9217, 1535,
    52929, 52420, 38893, 32892, 145307, 118203, 10038, 61857, 72429, 158179, 141389, 10384, 61106,
    75430, 124875, 78024, 111415, 86395, 124295, 36997, 34191, 83693, 26820, 62422, 145020, 72151,
    61683, 111688, 30539, 158684, 136339, 139074, 37842, 87604, 144375, 142746, 24085, 15439,
    181777, 181605, 122740, 142991, 144918, 126792, 142769, 114437]
private theorem eq50 : m46 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -7, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [8087]
private theorem eq51 : m40 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -1, 4) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [8087]
private theorem eq52 : m40 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -3, 4) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,3,4) (1,1,0) R00.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,1,4) (1,1,0) R00.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,7,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,5,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,7,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,5,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,3,4) (1,1,0) R00.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,3,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,1,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,3,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,1,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,1,4) (1,1,0) R00.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-1,4) (1,1,0) R00.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-3,4) (1,1,0) R00.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-1,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-3,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-1,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-3,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-1,4) (1,1,0) R00.union m14 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-5,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-7,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-5,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-7,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-3,4) (1,1,0) R00.union m14 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,7,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,5,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,7,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,5,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,3,4) (1,1,0) R00.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,3,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,1,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,3,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,1,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,1,4) (1,1,0) R00.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done38 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,3,4) (1,1,0) R00.union m27 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,1,4) (1,1,0) R00.union m27 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done27 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done39
private theorem done42 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-1,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-3,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-1,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-3,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done41 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-1,4) (1,1,0) R00.union m40 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq41 done42 done43
    done44 done45
private theorem done47 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-5,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-7,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-5,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-7,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done46 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-3,4) (1,1,0) R00.union m40 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq46 done47 done48
    done49 done50
private theorem done51 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-1,4) (1,1,0) R00.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-3,4) (1,1,0) R00.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done40 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done46
    done51 done52
private theorem done0 : Certified 17 29 dirs17 dirs29 (0,1,3) (0,0,1) (1,1,0) R00.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done40

theorem complete : Certified 17 29 dirs17 dirs29 (0,1,3) (0,0,1) (1,1,0) R00.union 0 :=
  done0

end Sun273568.Quad.Geo3.R00.PosZ
