/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R04Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R04.NegZ
/-- Packed bitset 0 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask0 : Nat := sunMask% [
  "ffffff3322f254f7f6f242f05446f5f003f090f2f0f262f23783f1544ffffc4ef419f3ff1333f91052f01f",
  "c2f4ffffff1182f0333ff354f6fc148ff054f7ff7b22ff5113fff262ff5447ff5102ff5022fff222ffffff",
  "ff546fff744eff5843ff5042ff7232ff5fd3ffffffff5983ff5056ff54f6ff7486ffffffff77a2f35482ff",
  "f6f2f254c6f4dc8af8d4a2f0ffffffff93f155cff474ceff5cc7ff5782f074f2f25fd3f5ffffffddfaf876",
  "f2f276f6ff54f6f07fffee7f22aafffffff2c2d85d77fdffffff98aafff223ba3403cf544fcf7c4ece180b",
  "8f10f6889012881fca8cfffffff182f8ffffff5ff6cc36feba5fffe63b22b2903282f666e4d4e6c43fa2f0",
  "1ff6f0f22ab2ffffff546fc4746ed47e67ef122690d476cc1fe286ffffff11e3f010328054f6cc15b7d954",
  "f7c7fffffff082c2ffcac85476c4500ff05036f0fffffff403cf544fc6744ec458038f580680d013f0ffd3",
  "9fffffff5f82f17232a254f6ccf68fb0f4f7f63322a2371393f242c07446cf7222f23022f0ffffff340fc1",
  "744fccf44ec4b88b8f30028031f3913fd395ffffff3982f030138075f7dd34869454f7c6bbaeaf3a26a6ff",
  "46c45557c4ffffff1866f4f226b73407c5ffffff764fc418078f5006cc1096f41ff684g12/9f9e8c7ef6ee",
  "54c6f4d6f7c6bbffaa30228af2f6c0dceefc1122f4d4fff4f222bf36abe3566fc474fec418f38f10a280df",
  "3f801fe284ffffff11a2f010338855f7dd56e6d475ffd7ffffff104a8ffafec0544fc4500ef0b22af2f33b",
  "f3342bff766ff6ffffff1f1b9f988a88101aa0ffca84ffffff118aff111a905dffcc148e9074ffc6ffffff",
  "3c4282ffffff744ec43442f03c62f8f672f23453f1764fcf745ec43c4b8fbfca883452803fca8cffffff35",
  "d3ffffffff74ffcc34d6d2f4f7f6fbaefff20ff2ff42f0ff4ff4f002f0f0f2f0f232f2f40ff1f44ff4f44e",
  "f4f803fff00ff0f012f0ffd2f4fffffff192f0f012f0fdfffdf486f0g12/5202fff242fc5446f49002f4ff",
  "fffff2f2f6f503ff554ff4764efcfc47ffffffff1012f41fc2f6ffffff91d3f55012f474f6fc14c6f475f7",
  "c6332fa2f00382f252c27446c47f16fa782ff0f222b2bc8bf97c4ff4744fc63a23af3f23803012803ff684",
  "fffffff186f2311f8077f6cc34869f5ff7c6f332a21212c2f2f2cf5656c6131ff39fbafaffffffbefbcb56",
  "5fc6765ec61a53af1612831312821fdfc6ffffff9b9bfa12938257f7dfffffff75f7c63323a2303383f26b",
  "c07577dd302bf0b8abf8f223f33423e3f66fe6fffffff9ab8fb8bbc9ffffff3fe3f4ffffff75e7f4307380",
  "76f7cf3fa7f0deffdeffeeff5cf6f6f646f47446d5ffffff5466fcf66ff67667f7554fdf744ef6fddfff56",
  "66f45f56d45fc6d4ffffffd5dfff54d6d4dcfedf54f6d454f7c63326a2300682f247c05646c43206f0ff26",
  "fffa2eb23c07c9544fc4744ec418878f1827c0f136801fd795ffffff9f8efa1016f05cf6ccf486b0ffffff",
  "3ba6a2102783f26ec2f466c45466f6f0a6f0ff26b234f7c154ffcfffffff18278f182fc05036801fe694ff",
  "ffff11e6f1103680f5f7df14a690dcffce7766e65557d7f646c45446d45c46f4feeefef666f67447cdffff",
  "ff766ef65c47cf5557d55656c45fc7c6ffffff55c6f455dec476fffe54c6d455f7d77766f75d66d7f746f5",
  "5546d55546ff5566f5ffeeff7547d5574fd5754ed5ddcfdfffffff55f6dd5fc6d7ffffff55c6f57777f75f",
  "fedd55c6d554ffc73ff6a2f442c2fe62ea5447c41f0ff11422f0ffbbfb3f43cfdcffcdf4fecf1f038f1402",
  "801413801ff287ffffff158ffffebaaa54f6cc54c7d454ffc633f2a210f282f2f2f05cf6c450f2f010f2f1",
  "faf2f234f3c176ffe67ffecc18f3cf12f380ffffff9ffe8cffffff33f2f232f2f35ff6dc36ffb254ffd7ff",
  "afbb940ff2f64fd0dccfdc1f0ff0146ff0f62fb2362ff3g12/3c0fdf944f90f51f901fcf9ffffffffd8ffc",
  "9cbf9854ffdc36afba76f7f67322f21002f2ff42f4544fff10f2f0322ffff322f23403f17c4ff4744ef458",
  "0fff1002f01092f01fc2f4ffffff9b8af81012f154ffff9ffef8fff7c6ff66e6ff0283ff42c0ffceceff02",
  "f0ff22f0ffa2f6ff03cfff4fc4ff4ec6ff038fff2281ff53b1ffcac4ffffffffc2f0ff9aabfff6ccffa6f2",
  "76fff6332ff2900ff2f24ff0544ff5ffffff182ff0f2aff2340fff54fff4744ff4180fff120ff0301ff0g1",
  "2/118fff10fff0dcfffc548ff2f4f7c633a2a2f002a2f242c0f446c4fffffff8faf8fa22b3740bf1744ff4",
  "746fc418038f10f680301f80ffd395ffffffb98ef85012805cf6ccg12/7f2aa211539ff25fc0dececc1f06",
  "f01133f9faaaba3623c1ffffff764ec4ffffff1286801812801fc2a6g12/10928054f6fc14f69054f7c633",
  "26a21ff682facec85446c51026f0g18/544fc5755fdf18078f1206f010f7c01fc68cffffff118ef0501e80",
  "5ff6cc1f8698"]

/-- Packed bitset 1 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask1 : Nat := sunMask% [
  "ffffff3322f254f6f6f242f05446f4f002f010f2f0f222f23403f1544fff744ef418f3ff1113f11012f01f",
  "c2f4ffffff1182f0333ff354f6fc148ff054f7ff7322ff5113fff242ff5446ff5002ff5022fff222ffffff",
  "ff544fff744eff5803ff5002ff7232ff5fd3ffffffff5182ff5012ff54f6ff5486ffffffff77a2f25482ff",
  "f6e2f254c6f4dc8af854a2f0ffffff7f83f154cff474ceff5cc7ff5482f054f2f05fd3f5ffffffddfaf876",
  "b2f254f6ff54f6f07ff7ee3f22aafffffff242c85557ddffffff98aafff222ba3403cf544fcf744ecc1803",
  "8f10f2881012881fc28cfffffff182f8ffffff5ff6cc36f6ba5ff7c63322a2102282f666c45466c41f22f0",
  "1ff2f0f222b2ffffff546fc4746ec47e67ef1022805476c41fe284ffffff11a2f010328054f6cc15b79154",
  "f7c6ffffff500282ffcac85446c4500ff05022f0ffffff7403cf544fc4744ec458038f5002805012f05fd3",
  "9fffffff5f82f07232a254f6ccf48f9074f7f63322a2311393f242c07446cf3222f23022f0ffffff3403c1",
  "744fc4744ec4b88b8f30028031f3913fd395ffffff3182f030128075f7dd34869054f7c6bbaeae3226a6ff",
  "46c45446c4ffffff1026f4f226b63407c5ffffff744ec418078f1006841016f41ff684g12/9f9e8c76f6ee",
  "54c6d454f7c6bbffaa102282f2f2c0dceefc1022f054fff4f222bf3623e3546fc474fec418f38f1022801f",
  "3f801fe284ffffff11a2f010328055f7dd54e6d455ffd7ffffff100a8ff2fac0544ec4100af0322af2f33b",
  "b3340bff766fe6ffffff1f1b9f988a88101a80ffca84ffffff118aff101a8054fecc148e9074f7c6ffffff",
  "344282ffffff7446c43442f03462f0f662b23443f1744fcf744ec43c438fbfca883452803fc284ffffff35",
  "d3ffffffff74ffcc34c690f4f7f6fbaafff00ff2ff42f0ff4ff4f002f0f0f2f0f222f2f40ff1f44ff4f44e",
  "f4f803fff00ff0f012f0ffc2f4fffffff182f0f012f0fdfffdf486f0g12/1002fff242f45446f41002f4ff",
  "fffff2f2f63403ff544ff4744ef45c47ffffffff1012f41fc2f4ffffff1193f51012f454f6fc1486f474f7",
  "c6332fa2300282f242c07446c43f02f0302ff0f222b2bc8bf9744ff4744ec43a23af3f02803012803ff284",
  "ffffff3182f0301f8074f6cc34869f5ff7c63332a2121282f2f2cf5656c6131ff39fbafaffffffbefbcb56",
  "5fc6765ec61a138f1212821212821fdf86ffffff9b9afa12128257f7dfffffff74f7c63323a2302382f263",
  "c07577d53023f0b8abf8f223b23423c1766fe6ffffffb8ab8fb8ab88ffffff3fe3f4ffffff75e7f4303380",
  "74f7cf3fa7f0dcffdeffeefe54f6d6f646d45446d4ffffff5466f4f66ff67667f7544fdf744ed4dccfdf54",
  "46d45f56d45fc6d4ffffff55cfff5456d4dcfedf54f6d454f7c63326a2100682f246c05446c41006f0ff26",
  "fff226b23407c1544fc4744ec418078f100680f016801fd795ffffff9f8ef81016f054f6ccf48690ffffff",
  "3326a2102682f266c05466c45466f4f026f0ff26b234f7c154ffcfffffff18278f102f801036801fe684ff",
  "ffff11a6f010368055f7dd14a690dcffce7766e65557d7f646c45446c45446f4feeefef666f67447c5ffff",
  "ff766ee65c47cf5557d55456c45fc6c4ffffff55c6f45456c476ffee54c6d455f7d77766f75546d7f746d5",
  "5546d55546ff5566f5ffeeff7547d5554fd5754ed5ddcfdfffffff55f6d55fc6d5ffffff55c6f57776f75f",
  "f6dd55c6d554f7c637f2a2f40282f662e25446c41f0ff01422f0ffbbbb3f03cfdcffcc74fecf1f038f1402",
  "801412801fc284ffffff158fffbebaaa54f6cc54c6d454f7c633f2a210f282f2f2f054f6c410f2f010f2f0",
  "f2f2b234f3c176ffe67ffec418f38f10f280ffffff9ffa8cffffff33f2f232f2f25ff6cc36ffb254ffd6bf",
  "afba140ff2f64fd0dccfdc1f0ff0142ff0f62fb2362ff3g12/1c0f9f140f90f41f901fcf9fffffff9d8ff8",
  "9c9f9854ffdc36afb276f7f63322f21002f2ff42f0544fff10f2f0322ffff222f23403f1544ff4744ef418",
  "03ff1002f01012f01fc2f4ffffff998af81012f054ffff9ffef8fff7c6ff66e6ff0282ff42c0ffceccff02",
  "f0ff22f0ff22b2ff03cfff4fc4ff4ec4ff038fff0280ff1391ffc284ffffffff82f0ff9a88fff6ccffa6b2",
  "76fff6332ff2100ff2f24ff0544ff4ffffff102ff0f22ff2340fff54fff4744ff4180fff100ff0101ff0g1",
  "2/118fff10fff0dcfffc148ff054f7c63322a2f00282f242c05446c4ffffff98faf8f222b23403f1544ff4",
  "744ec418038f10f280101f80ffd395ffffff998af810128054f6ccg12/3f22a211139ff24fc0dccecc1f02",
  "f01133f1faaaba3403c1ffffff744ec4ffffff1002801012801fc284g12/10128054f6fc14f69054f7c633",
  "26a21ff682facec85446c41006f0g18/544fc4755fdf18078f1006f010f6801fc684ffffff1186f0101680",
  "5ff6cc1f8690"]

/-- Packed bitset 2 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask2 : Nat := sunMask% [
  "ffffff3322f254f7f6f242f05446f5f003f090f2f0f262f23783f1544ffffc4ef419f3ff1333f91052f01f",
  "c2f4ffffff1182f0333ff354f6fc148ff054f7ff7b22ff5113fff262ff5447ff5102ff5022fff222ffffff",
  "ff546fff744eff5843ff5042ff7232ff5fd3ffffffff5983ff5056ff54f6ff7486ffffffff77a2f35482ff",
  "f6f2f254c6f4dc8af8d4a2f0ffffffff93f155cff474ceff5cc7ff5782f074f2f25fd3f5ffffffddfaf876",
  "f2f276f6ff54f6f07fffee7f22aafffffff2c2d85d77fdffffff98aafff223ba3403cf544fcf7c4ece180b",
  "8f10f6889012881fca8cfffffff182f8ffffff5ff6cc36feba5fffe63b22b2103282f666e4d4e6c43fa2f0",
  "1ff6f0f22ab2ffffff546fc4746ed47e67ef122690d476cc1fe286ffffff11e3f010328054f6cc15b7d954",
  "f7c7fffffff082c2ffcac85476c4500ff05036f0fffffff403cf544fc6744ec458038f580680d013f0ffd3",
  "9fffffff5f82f17232a254f6ccf68fb0f4f7f63322a2371393f242c07446cf7222f23022f0ffffff340fc1",
  "744fccf44ec4b88b8f30028031f3913fd395ffffff3982f030138075f7dd34869454f7c6bbaeaf3a26a6ff",
  "46c45557c4ffffff1866f4f226b73407c5ffffff764fc418078f5006cc1096f41ff684g12/9f9e8c7ef6ee",
  "54c6f456f7c6bbffaa30228af2f6c0dceefc1122f4d4fff4f222bf36abe3566fc474fec418f38f10a280df",
  "3f801fe284ffffff11a2f010338855f7dd56e6d475ffd7ffffff104a8ffafec0544fc4500ef0b22af2f33b",
  "f3342bff766ff6ffffff1f1b9f988a88101aa0ffca84ffffff118aff111a905dffcc148e9074ffc6ffffff",
  "3c4282ffffff744ec43442f03c62f8f672f23453f1764fcf745ec43c4b8fbfca883452803fca8cffffff35",
  "d3ffffffff74ffcc34d6d2f4f7f6fbaefff20ff2ff42f0ff4ff4f002f0f0f2f0f232f2f40ff1f44ff4f44e",
  "f4f803fff00ff0f012f0ffd2f4fffffff192f0f012f0fdfffdf486f0g12/5202fff242fc5446f49002f4ff",
  "fffff2f2f6f503ff554ff4764efcfc47ffffffff1012f41fc2f6ffffff91d3f55012f474f6fc14c6f475f7",
  "c6332fa2f00382f252c27446c47f16fa782ff0f222b2bc8bf97c4ff4744fc63a23af3f23803012803ff684",
  "fffffff186f2311f8077f6cc34869f5ff7c6f332a21212c2f2f2cf5656c6131ff39fbafaffffffbefbcb56",
  "5fc6765ec61a53af1612831312821fdfc6ffffff9b9bfa12938257f7dfffffff75f7c63323a2303383f26b",
  "c07577dd302bf0b8abf8f223f33423e3f66fe6fffffff9ab8fb8bbc9ffffff3fe3f4ffffff75e7f4307380",
  "76f7cf3fa7f0deffdeffeeff5cf6f6f646f47446d5ffffff5466fcf66ff67667f7554fdf744ef6fddfff56",
  "66f45f56d45fc6d4ffffffd5dfff54d6d4dcfedf54f6d454f7c63326a2300682f247c05646c43206f0ff26",
  "fffa2eb23c07c9544fc4744ec418878f1827c0f136801fd795ffffff9f8efa1016f05cf6ccf486b0ffffff",
  "3ba6a2102783f26ec2f466c45466f6f0a6f0ff26b234f7c154ffcfffffff18278f182fc05036801fe694ff",
  "ffff11e6f1103680f5f7df14a690dcffce7766e65557d7f646c45446d45c46f4feeefef666f67447cdffff",
  "ff766ef65c47cf5557d55656c45fc7c6ffffff55c6f455dec476fffe54c6d455f7d77766f75d66d7f746f5",
  "5546d55546ff5566f5ffeeff7547d5574fd5754ed5ddcfdfffffff55f6dd5fc6d7ffffff55c6f57777f75f",
  "fedd55c6d554ffc73ff6a2f442c2fe62ea5447c41f0ff11422f0ffbbfb3f43cfdcffcdf4fecf1f038f1402",
  "801413801ff287ffffff158ffffebaaa54f6cc54c7d454ffc633f2a210f282f2f2f05cf6c450f2f010f2f1",
  "faf2f234f3c176ffe67ffecc18f3cf12f380ffffff9ffe8cffffff33f2f232f2f35ff6dc36ffb254ffd7ff",
  "afbb140ff2f64fd0dccfdc1f0ff0146ff0f62fb2362ff3g12/3c0fdf944f90f51f901fcf9ffffffffd8ffc",
  "9cbf9854ffdc36afba76f7f67322f21002f2ff42f4544fff10f2f0322ffff322f23403f17c4ff4744ef458",
  "0fff1002f01092f01fc2f4ffffff9b8af81012f154ffff9ffef8fff7c6ff66e6ff0283ff42c0ffceceff02",
  "f0ff22f0ffa2f6ff03cfff4fc4ff4ec6ff038fff2281ff53b1ffcac4ffffffffc2f0ff9aabfff6ccffa6f2",
  "76fff6332ff2100ff2f24ff0544ff5ffffff182ff0f2aff2340fff54fff4744ff4180fff120ff0301ff0g1",
  "2/118fff10fff0dcfffc548ff2f4f7c633a2a2f002a2f242c0f446c4fffffff8faf8fa22b3740bf1744ff4",
  "746fc418038f10f680301f80ffd395ffffffb98ef85012805cf6ccg12/7f2aa211539ff25fc0dececc1f06",
  "f01133f9faaaba3623c1ffffff764ec4ffffff1286801812801fc2a6g12/10928054f6fc14f69054f7c633",
  "26a21ff682facec85446c51026f0g18/544fc5755fdf18078f1206f010f7c01fc68cffffff118ef0501e80",
  "5ff6cc1f8698"]

/-- Packed bitset 3 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask3 : Nat := sunMask% [
  "g20/5g11/cg17/efffff4g17/3fffff5fffffcg11/eg17/8g131/efffffcffffffffeffffffffcffffffff",
  "cg14/cg17/dffdg52/afffffffffdffeg14/afffffffff7fcfdf7fdfdfffffef7f2g29/affcg12/bffffeg",
  "136/effffff8ffffffffcffcg14/cg13/ecff2fffff0fa8ff1g17/affdg11/cff8fb8g14/bfbfff5ff5g14",
  "/aff9ffffffffcfffffffddffffc5ffefffff0f80ffff9fffff95ffffffffaff4g11/dffcffcffffffffef",
  "afffefaffffff5g14/6ff4ffffbfffffd5g10/cfff7fffff7fccg35/effeffcffffffbfffafbfafeg13/bf",
  "ag13/bfffefffff6fffffffef7fffffffafafffffff3fffag19/7g34/affffffffeffefffffag14/effeg1",
  "4/efaabg10/effffffbg23/7g13/efeg19/7f6ffeffffff7g17/7g11/7fffffffefeeffffff7g11/7g10/e",
  "g23/cffffffffeffffffff4g11/5g11/eg11/dffbffffffff5g11/5g11/dffag17/efffff7g11/eg14/7ff",
  "eg27/3f3fff7feff7ffffffbffff7ffffff7fffffbfefffffffdfff3ff3ff9fefff5ff3g14/3ff3fffffff",
  "fdffdg10/e7ff7fffffffc1ff3fefbfffc7ffffffffbg14/dffffff7ffffeff3fb7g26/bffeg17/6fffffe",
  "7f7fffff3fbf3f3fbg13/bfbffeffffff7g17/bf6fa3g18/bffffeffeffag14/6fe6g16/cbg30/7fffffbf",
  "fffafffffeffffffdg10/4g23/67ffff75g10/6g11/65fffff5ffff5g24/dffffc5fffdeff6fffffefcfff",
  "fffdg23/effffdfdfcfcfffffddffefffff6fffff7fef7fdfdg12/eg14/cffcffffffbfafabffbfaffffff",
  "affffffffefffffaff2fffff7ffffff7fffefffffffffafffff2fe3g20/eff7g12/bfffbbg120/7ffff7ff",
  "ffffdg17/dfffff7f7ff5ffffff7fdfffdfdffdffffffdg11/7fffff5ffff7g18/5ffffddfdffddfffd7ff",
  "ffbbffdfffff7ffbg12/7f7g15/dfffdfffffff5f7fffffdff9dfffdf5fffdg19/5ffffddfdfdfffffdeg1",
  "0/affffff8g11/cfffff9fffff6ffffddffffeeffffccg10/88g10/8cg23/cffffff5fffdfffbfffdf9fff",
  "fffff6ffffffbf9ffc7f7ff4fffff67ffff7g12/7fbfffffffb4ffbfbfdfdfdfffffffffbffeffffff5fff",
  "fcbfffbeffffffff7ff7df9fffff7ff5ffffffdffffdff3ffffffff6ffdff5g12/df3fffff3ff29fffff9f",
  "dff5g38/eff7ffcfffff7ffaffffffff8ffcff2ff0fffff6ffefffff4ff4fffff6ff6fffff2ff3ffffffff",
  "eff6g11/eg11/cffafff7ffff7ffefffbg10/1g12/7ffff1ffffff7fdfffdg11/5f6fffff4fffbf7g15/7g",
  "11/dffffddfcffffffffeffaff7ff9fbfff5ff5g17/cffffff7fdff5ff6ffcffffd7g10/943fffbfffdf9d",
  "ffffffbfaffcffffff5g19/3ff3g11/affffffffbffeff3ffbg11/7g11/7ffffffffbfe2ffbfefffffeg30",
  "/eg12/9fffcg13/9fbg21/5f7fd5ffffdf7fffffff3ff03fffef9fff8cffffff3fbff4g14/bfba"]

/-- Packed bitset 4 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask4 : Nat := sunMask% [
  "g281/cg88/eg37/7fffdf7fffdfffffff7g47/bg189/eg11/eg66/7g40/e7g10/e6g11/7g11/6g28/eg12/",
  "5g17/6g10/d7g10/cg11/eeg35/eg18/bg17/bg35/7g21/eg54/eg11/efffffag17/eg17/eg18/bg23/7g4",
  "0/effffff7g17/7g11/7g10/effffff7g46/cg17/4g11/dg35/5g11/7g107/7ffffffbg17/bg58/dg10/e7",
  "g11/7ffffefffffcg31/7ffffefffff7g29/eg24/7g11/7g17/bffffeg24/bfffe7g18/bffffeg22/e6g54",
  "/bffffbfffffeffffffdg10/eg23/67ffff7dg10/6g11/77fffffdg178/ag17/2g12/7fffeg17/e7g23/7g",
  "17/bg120/7ffff7ffffffdg28/5ffffff7fffffdffffdg18/7fffffdffff7g84/dfffdfffffff5g15/dg60",
  "/9g23/6ffffdg11/ccg11/eg10/ccg23/eg29/effffffbffffefffff6fffff77ffff7g12/7g10/eg23/eg1",
  "1/ebg16/7g11/5g23/7g29/6g11/7g150/7ffff7ffffffbg10/3g17/1ffffff7fffffdg11/5g29/7g28/ef",
  "ffff7g11/7g29/7fffffefffff7g11/67g22/eg29/3g23/eg17/7g11/7g11/6ffffefffffeg43/9g17/bg2",
  "3/5fffd5ffffdg12/67fffefdfffccffffff3ffff6g17/b"]

/-- Packed bitset 5 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask5 : Nat := sunMask% [
  "g20/7g29/efffff5g17/7fffffdfffffcg11/eg17/eg137/eg17/cffffffffcg14/cg17/dffdg52/efffff",
  "ffffdg17/eg11/cfdfffdfdfffffefff6g29/effcg12/bg148/8ffffffffeffeg14/eg13/ecff6fffff4fa",
  "8ff5g17/effdg11/cffeffbg23/7g14/effbffffffffeg14/7ffefffffeffag11/7ffffffffeff6g14/eg1",
  "3/afffeffffffff5g14/6ffcg10/d7g10/cfff7fffff7feeg35/effeg15/bfeg41/6g17/efbg66/affffff",
  "ffeffefffffag14/effeg14/effag83/eg46/eeg53/cffffffffeffffffff5g11/dg23/dg11/5g11/5g11/",
  "dffeg17/eg35/eg35/eg27/bfefffffffdfffffffffdfffff5g17/7g11/dffdg10/e7g11/5ffffefffffc7",
  "g35/eff7fbg48/6ffffffff7fffff7fbfff7fbg18/eg26/7fag19/bffffeg20/6fe6g16/cbg36/bffffbff",
  "fffeffffffdg10/4g23/6fffff7dg10/eg11/7ffffffdffff5g30/dfffdfffffffffeffffffffdg28/dfdf",
  "cfcfffffddffefffffefffffffefffdfdg27/efffffffffbfffabg20/efffffeff2g16/eg15/6fe3g20/ef",
  "f7g143/7ffffffdg17/dg10/dffffffffdfffdfdffdg24/dffff7g30/dfffd7ffffbbffdfffff7ffbg14/7",
  "g15/dfffdfffffffdf7fffffdff9ffffdfdfffdg24/dg29/8g11/cg11/effffddffffeeffffccg10/88g10",
  "/ccg23/cffffffdfffdg18/effffffbfdffcff7ffcfffff7fffff7g23/cffffbfdfdfdg12/eg11/cbg13/7",
  "g14/dffffffdffffdff7ffffffff7g18/df7ffffffff6dfffffdfdff5g44/dfffff7g11/cffeff6ff0g14/",
  "4ffffffff6ffffffff6ff3g11/6g11/eg23/7ffffffbg10/1g17/1g12/dg11/dfefffff4fffff7g35/eg17",
  "/dfffff5ff5g29/5ff6ffcffffd7g10/94ffffbfffdfddffffffffeffcg41/eg53/effffefffffeg43/9g1",
  "7/9g23/dfffd5ffffdg12/0ffffefdfffccg11/4g17/b"]

/-- Packed bitset 6 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask6 : Nat := sunMask% [
  "g281/eg88/eg37/7fffdf7fffdfffffff7g47/bffffeg184/eg11/eg66/5g35/dffffe5g10/e6g11/5g11/",
  "6g17/cg10/eg12/5g17/6g10/d7g10/cg11/eeg35/efffffcg12/bg51/ef7g17/7fffeg19/7g46/efffffa",
  "g17/eg16/eabg17/bg64/eg47/eg29/eg23/dg17/4g11/5g35/5g11/7g96/3fffff7g23/7fffffbg16/bg1",
  "1/7g29/dg23/3g10/dg31/7g65/7g11/3g17/bg11/7g21/e3g18/bffffefffffag16/e6g17/bg30/7g16/e",
  "ffffffdg10/5g23/67ffff7dg22/75fffff5ffff5g166/effffffbg17/2g12/7fffeg17/e7g23/7g17/bg1",
  "20/7g11/dg28/5ffffff7fffffdffffdg18/7fffff5ffff7g18/5g77/7g11/dfffdg31/dg21/effffff9g2",
  "3/6ffffdg11/ccg10/eag10/ccg23/eg29/7g11/efffff6fffff6fffff7g47/eg11/efffffeg11/7g11/5g",
  "23/6fffff5g23/2bg10/7g41/7g11/bg11/efffff0fffff6g11/4fffff6g11/3g11/6g11/eg11/effffff7",
  "ffff7ffffffbg10/3g17/1ffffff7fffffdg11/7g11/bg17/7g11/dfffffdg10/efffff7g29/effffff7ff",
  "ff7fffffefffff7g11/63g22/effffff7g22/7g23/eg17/7g11/7g11/2ffffefffffeg30/eg12/9fffdg37",
  "/5fffd7ffffdg12/63fffffdfffdeffffff3ffff6g17/e"]

/-- Packed bitset 7 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask7 : Nat := sunMask% [
  "g20/dg11/cg23/dg17/bfffffdfffffdg29/ag146/effffffffcffffffffcg14/dg73/efffffffffdg17/b",
  "g11/dfdfffdfdfffffffff3g32/dg12/bg141/effffff8ffffffffeffeg14/eg13/efff2fffff2fe8g35/c",
  "ff8fb9g20/7ff7g14/affdffffffffeg14/5ffefffff0ff4g11/5g11/4g11/dffcffdg10/ag12/5g14/6ff",
  "effffbfffffd5g10/cfff7fffff7feeg35/effeffdg12/bfeg17/ag13/bfffffffff7g86/ag11/efffffag",
  "34/aag18/bg64/eg47/eg53/cg17/5g11/dg23/dffbffffffff5g11/5g11/dffag17/efffff7g11/eg17/e",
  "g29/bffffffff7ffffffbg19/eg14/bffffeffffff3g17/3g11/dg10/e7g10/c1ffffefffffc7g23/dg11/",
  "effffbg30/eg40/bg13/bffffeg26/7fag19/bffffeg20/7ff7g16/cbg47/effffffdg10/4g23/6fffff7d",
  "g10/6g11/7ffffffdffff5g24/dffffdg136/affffffaffffffffefffffaff2g26/bfffff2fe3g23/7g12/",
  "bfffbbg125/7ffffffdg17/dfffffff7ffdffffffffdfffdfdg27/dffff7g24/dfdffdg10/bfffdg23/7g2",
  "7/df7g13/dfdfffdg47/affffff8g11/cfffff9fffff6ffffdg11/ccg10/88g10/ccg23/cg14/bfffdfdff",
  "ffffff6ffffffbf9ffcff7ffcfffff7fffff7g14/bffffffff4ffbfbfdfdfdg12/eg11/cbfffbfffffffff",
  "7fffdfdffffffffdffffffdffffdg11/6fffff7g12/df7fffff7ff6dfffffdfdff7g44/dfffff7ffafffff",
  "fff8ffeff2ff0fffff6ffefffff5ff5fffff6ffffffff2ff3g11/6g11/eg11/dffaffffffff7ffffffbg10",
  "/1g17/1g12/dg11/df6fffff4fffff7g32/ddg13/bfffffdfbfff5ff5g26/dff5ff7ffdffffd7g10/94fff",
  "fbg18/cg26/bg23/bfffffbg35/bffaffbfefffffeg43/9fffeg37/df7fd7ffffdfffffffff3ff6ffffefd",
  "fffceffffffbffff6g14/bfbf"]

/-- Packed bitset 8 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask8 : Nat := sunMask% [
  "g11/bffffffff7ff3g17/3ffffffffeff7ff5g17/3ff9ffdfffffcg11/8ff1g14/8ff9g132/dfeg15/dfef",
  "ffffeffcg12/dg11/dfffffdffffdg62/dffag14/ag11/cfffff5fffffffffbf2fffbffff9g20/8ff8g12/",
  "bffffbg16/8fffffedffffffffaffffffffdg16/ddffffddffffefffaf9dg10/9g27/bfd9g20/dff9g35/7",
  "fffff5ff3fbfff1fb1ff1g17/9ff1g11/dffbfbffffff6ffffffff7ffffffff3ffffffffeffeffaff9ffff",
  "ffffcff5g11/4ffafffff8ff8g11/5ffffffff8ff0g11/dffcff5dffff6ffffffbf6fafff7fd5g12/df6ff",
  "cfffff7ffffe5g10/c69f7fbfdf7fccg35/edfeff5fffff6ffffffbfeffffffff6g17/6g14/7ff7fffff7b",
  "fffffffaff6ffffffbffff6ffffffffeff6g14/efffffffd7g16/c0ffffffdf9ffcff7ff2g14/7ff7fffff",
  "f9f3f9f9f9f88g11/cffffff9g16/dg10/dg11/cg18/dg17/5g10/d5ffffcfffffddffffcfffffcdg23/df",
  "fffdg15/4fffff5ff0ffffffffcffcfffff1fffffeffcffdff5ff5fffff4ffffffff3ff1ff9fffffdff5ff",
  "ffffffdff0g11/dff8ff1g14/4fffff5ffeffffffffdg14/6ffcg14/cg18/bfcff6ffffffbfdffdg12/bfc",
  "fffffffd6g10/afffffcag11/efffff2fffff6fffffdg10/e6ffffafffffa8ffff8fbfff85g11/2g11/cg1",
  "1/efffffeff7feg13/bg28/7fffff7bf7fafbf7fafff7fag13/bffffeg26/3ffebf7f9fffffcaffffffbfa",
  "ffeg20/7ff7g12/bfbfcbg36/bfaffbdffffeffffffdg10/4g12/dffffcfffff6fffff7dg10/effffffdff",
  "ff4ffffffdffff5ffffffdg17/dffff5dfffdfbf3ffeff6fcfffffd1ffffffff8g14/6ffffdfdfdfdfffff",
  "ffffafcf9f2fc0ffffcf9fdfd7ffffff9f8ffag11/cff8ff1ffffffbfbffaffffafffffeaffffffffeffff",
  "faff2g10/eg13/bfbfbfbf6fe2ffffffffefffffffffbfeff3g138/dfffd7ffffffdfffdg13/dfdfffdfff",
  "fdffffffffdfdfdfdfddffffdg19/dffff7ffffffdfdffdg12/dfffd5dfffd7fffffbff5ffffffffbg12/d",
  "f7g15/dfffdfffffdfdf7fdfffffffffdf9fdfffdfffffffdfdg14/ddfdff5ffffdg11/affffff8g11/cff",
  "fff3fffffefffff5g10/ccffffefffff80g10/8cg11/2g11/cffffffdfffdffffffbdf5fffffffd0ffffff",
  "bfdffcdf7ffcfffff7fffff7g12/bfffdf9ffff0ffdfdfdfdfdfffffffffdffcg11/cbffffbffffffff7ff",
  "edf5fffffdffcffffffdffffdff7ffffffff6ffffffffdff5fffff6df7fffff5ff6dfdfffdfdff5ffffffd",
  "fdffcg29/eff5fffff7ff0ffffffff8ffeff2ff0ffffffffcfffff5ffffffff6ffffffff2ff3g11/6g11/a",
  "g14/affffffff6bffffbbg10/0g14/6ff0g12/dg10/c9f6fff9f4fffff7g15/bfdg14/edfcg11/bffeffcf",
  "bfff7ff6g23/7fffff5ff7ffdffffd6ffffff9fff94ffffbfffdfd5ffffffbf8ffcg26/bffe9fdfbfffdff",
  "cffffffbf9fffdfbffdg10/edg18/9f9faedf9fafbfffeeg24/dffffdfffff6ffffffbfffafffffeafffff",
  "fbfeffeg20/7ff7ffffffbfefafff6ff2ffffefbfefaeffffffbffff2g14/efbb"]

/-- Packed bitset 9 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask9 : Nat := sunMask% [
  "g20/7g29/efffff5g17/3fffffdfffffcg11/cg17/ag137/eg17/effffffffcg35/dg62/dffeg14/ag11/c",
  "g17/2g29/8ffcg12/bg145/dff9g41/dff3fffff1fb9ff5g17/9ff9g11/dffbg26/7g14/affdffffffffcg",
  "14/5ffefffff8ff8g11/5ffffffff8ff0g11/dffeg17/efffff7ff5g14/6ffcg11/5g10/c6ff7fbfff7fee",
  "g35/effeg17/eg41/7g17/ag23/eg44/ag11/efffffag28/bfffbfbag11/eg118/eg51/5ff4ffffffffcff",
  "ffffff5fffffeffdffdg11/7g11/dffdfffffdff5g11/7g11/dffag17/eg35/eg33/bfeg27/bfefffffffd",
  "g18/eg11/efffff6fffffefffffdg10/e6ffffefffffecffffeg18/6g23/eg53/7fffff7ff7fafff7fafff",
  "7fag18/eg48/bffffeg20/7ff7g14/bfebg36/bfaffbfffffeg17/4g17/cfffff6ffffffdg10/eg11/6g11",
  "/7g30/dfffdfffffffffeffffffffdg30/dfdfdfffffffffefffff6fedffffefffdfdfffffffffcg17/eg2",
  "43/dffff7g24/dg10/dffffffffdfffdfdffdg24/dffff7g34/d7fffffbffdffffffffbg14/7g25/dfff7g",
  "13/dfffffdfffffffffdg14/dg29/8g11/cg11/efffffdg10/ccffffefffff88g10/8cg23/cffffffdfffd",
  "g18/cffffffffdffcff7ffdfffff7fffff7g23/cffdfdfdfdfdg12/cg11/cg14/7g11/dffdffffffdffffd",
  "ff7ffffffff6ffffffffdfffffffffdf7fffffdff6ffffffdfdff5ffffffffdffcg32/dfffff7ff8ffffff",
  "ff8ffeff2ff0g14/5ffffffff6ffffffff6ff7g11/6g11/eg14/bffffffff6g17/0g14/6ff4g12/dg10/cd",
  "f6fffff6g41/eg11/bfffffcfffff7ff7g29/5ff7ffdffffd6g10/94ffffbfffdfddffffffff8ffdg26/bg",
  "21/bfbfffffbg35/bfeeffffefbfffeg61/bg28/7g10/affffff2ffffefbfffaeg11/2g18/"]

/-- Packed bitset 10 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask10 : Nat := sunMask% [
  "g11/bffffffff7ff3g17/7g14/5g17/3ff9ffdfffffcg11/8ff1g14/ag137/eg23/effeg35/dg62/dg17/e",
  "g11/cg15/bf2g29/8ffcg12/bg145/dff9g44/bfbfff1fb9ff5g17/9ff9g11/dffbfbffffff6ffffffff7f",
  "fffffff3ffffffffeffeffeffdffffffffcff5g11/5ffafffff8ff9g11/5ffffffff8ff0g11/dg28/d5g23",
  "/7fffff5g10/d79fffbfffffeeg35/eg148/d9ffffffdfdffcfffffeg24/9fbfbfffdf88g35/dg71/7g22/",
  "eg45/6fffff7ff3ffffffffeffeg11/eg17/7ffffffff7ff3g11/7g11/3g14/affbg14/eg35/eg14/dg18/",
  "bfeg14/dg14/eg25/cg12/efffff6fffffeg16/e6ffffefffffecg23/6g29/eff7g50/7ffffefff7fefff7",
  "g20/eg138/dffffeg17/5g17/cfffff6ffffffdg22/6g11/7g30/dfffffff7fffff6ffffffff9ffffffff8",
  "g21/dfdg11/afffff6g11/dg26/dffeg243/dg29/dg10/dg14/dffdffffdg33/dffdg23/7ffffffffdffff",
  "ffffbg40/dg15/dfffffffdfffffffffdg14/dg29/9g11/cg17/5g10/ccffffefffffc8g10/ccg11/ag11/",
  "cffffffdg13/7ffffffff5ffffffffdffcff7ffdfffff7fffff7g23/5ffdg20/cg11/cg14/7ffeff7fffff",
  "dffdffffffdffffdff7ffffffff6ffffffffdffffffff6df7fffffdff6g20/dffdg29/eff7fffff7ff5g11",
  "/eff6ff4g14/7ffffffff6ffffffff6ff7g11/6g11/eg23/7g17/5g14/7ff5g23/dff7fffff7g53/bffeff",
  "cfffff7ff7g23/7fffff5ff7ffdffffd6g10/94ffffffffdfd5ffffffff8g29/bffeg18/bf9ffffffffdg1",
  "0/edg20/9fbfffdfffffffeg63/effeg20/7ff7ffffffbfffafff6ff2g23/2g18/"]

/-- Packed bitset 11 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask11 : Nat := sunMask% [
  "g50/efffffdg17/bfffffdfffffdg11/eg17/8g155/effffffffeg35/dg62/dffeg14/ag11/cg17/2g29/9",
  "ffdg12/bg145/dff9g44/3fffff1fb9g20/9ffdg11/dffbfbg24/7g14/aff9ffffffffeg14/5ffefffff8f",
  "f8g11/5ffffffff8ff4g11/dffcffdfffff6ffffffffefafff7ff5g14/6ffcg11/5g10/c6ff7fbfff7fccg",
  "35/effeffdg12/bfeg41/7g17/ag23/eg17/eg26/ag11/efffffag34/aag18/bg27/dg11/eg36/dg10/ddf",
  "fffefffffddg10/cdg28/dg21/dffcffffffffcffcfffff5fffffeffdffdg11/6g11/dff9fffffdff5ffff",
  "ffffdff5g11/dff8g17/efffff7g29/eg35/eff7ffffffbg19/efffffffdg11/effffffeg11/efffff7fff",
  "ffefffffdg10/e6ffffefffffecffffcfffffc5g11/6g11/cg22/eg48/7ff7fafff7fafff7fag13/bffffe",
  "g26/7fffbfffdg13/bffffeg20/7ff7g16/cbg47/effffffdg10/4g17/efffff6fffff7dg10/eg11/5ffff",
  "ffdffff5g24/dffffddfffdfff7fffffefcffffffdg23/effffdfdfdfdfffffffffefeffffffcffffefffd",
  "fdg12/eg14/cffdg252/dg17/dg10/dffffffffdfffdfdg27/dffff7g24/dffffddfffd7fffffbffdfffff",
  "fffbg14/7g27/df7g13/dfdfffdg24/dg10/dg11/bffffff8g11/cfffffbfffffeg16/ccffffefffff88g1",
  "0/ccg23/cffffffdg10/bdfdffffffff0ffffffbfdffcff7ffcfffff7fffff7g23/0ffdfffdfdg14/cg11/",
  "cbffffbffffffff7fffdfdffffffffcffffffdffffdg11/6g18/df7fffff5ff6dfffffdfdff5ffffffffdf",
  "fcg32/dfffff7ff8ffffffff8ffeff2ff0g14/5ffffffff6ffffffff2ff3g11/6g11/eg14/affffffff7g1",
  "7/5g14/7ff5g12/dg11/df7fffff5fffff7g17/dg15/dg13/bfffffcfbfff7ff6g29/5ff7ffdffffd7g10/",
  "94ffffbfffdffdffffffff8ffcg26/bg14/effffffffbfffffbg35/bfeeffbfefffffeg43/bfffeg13/bg2",
  "5/7ff7g10/afff7ff6ffffefffffeeffffffbffff6g16/bf"]

/-- Packed bitset 12 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask12 : Nat := sunMask% [
  "g20/7ff3g17/7ffffffffefffff5g17/3ff9ffdfffffcg11/8ff1g14/ag153/dfffffffeffeg12/dg22/dg",
  "62/dffag14/eg11/cg17/2ffffffff9g20/9ff9g12/bg27/efffffffffaffffffffdg16/ddffffdfffffef",
  "ffaf9dg10/9g27/bfdg21/dff9g44/3fbfff1fb9g20/9ff9g11/dffbfbffffff6g17/3ffffffffeffeffef",
  "fdffffffffeff5g11/5ffafffff8ff9g11/5ffffffff8ff0g11/dffeffddg13/efffff7fdg15/6ffefffff",
  "7fffff5g10/d7dfffffff7fccg35/efffffdg125/7g17/2ffffffffbffeff7ff6g14/7ff7ffffffff3fbff",
  "fffaag107/7g22/eg45/cfffff5ff0ffffffffcffcfffff5fffffeffdffdff5ff5fffff6ffffffffbff9ff",
  "9fffffdff5g11/3g11/dffbff9g14/cfffffdffeffffffffdg14/effcg14/cg18/bfcffeffffffffdffdg1",
  "4/efffffffd6g16/dag11/efffff6fffff6fffffdg10/e6ffffafffffa8ffffafffff8g12/2g11/cg17/eg",
  "53/7ff7fafff7fafff7fag18/eg41/bffffffbffffeg20/7ff7g14/bffbg42/dffffeg17/4g12/dffffcff",
  "fff6g29/7g11/7ffffffdg17/dfffffdfffdfff7fffffefffffffddffffffffeg19/dfdfdfdfffffffffef",
  "cfffffcdffffcfffdfdfffffffdfcg17/effdg240/dfffdg25/dfffffdffffdg12/dfdfddffffdg24/7g24",
  "/dffffdffffd7ffffffffdffffffffbg40/dfffffdg11/9fffffdg24/dg10/dg18/8g11/cg17/5g10/ccff",
  "ffefffff80g10/8cg11/ag11/cffffffdg10/bg11/0ffffffbffffcdf7ffcfffff7fffff7g23/0ffdg20/c",
  "g11/cfffffbffffffff7ffeffdffffffffeffffffdg16/6ffffffffdff7fffffedf7fffff5ff6dg17/dfdg",
  "32/effffffff7ffcffffffffeffeff6ff4g14/7ffffffff6ffffffff6ff7g11/6g11/eg23/7g17/5g14/7f",
  "f5g23/dff7fffff5g23/dg29/bg11/7ff7g23/7fffff5ff7ffdffffd6g10/94ffffbfffdff5ffffffff8g2",
  "9/bffeffdfffffdffcffffffff9ffffffffdg10/edg20/9fbfff9fbg36/dfffff6g16/eeffffffbfeffeg2",
  "0/7ff7g10/afff6ff6ffffeg18/6g14/efff"]

/-- Packed bitset 13 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask13 : Nat := sunMask% [
  "fffffff3ffffdffffff3ffffddfffff5ffffdffffff3g10/ddg11/bg10/91ffffdg11/bg17/bfffff77g22",
  "/55ffff55ffff55fffff7g10/5dffff7dffff7ffffff7ffff77ffff5g11/7dg10/d5g17/7ffffdffffff7f",
  "ffa55fffcdffffadffff8g12/5ffffc77ffff7ffffff7fffbffffff7g16/eg28/eefffffff7fffd7dfffdf",
  "fffffbdfffff7ffff7fffdf7dffdf7dffdf7g22/efffffff5fffdg12/bfffbeffffffbbffbfdfffdff7fff",
  "fd7ffdg14/bffbfffffff5dffdf75ffdffffffff7ffbfd5ffdf5fffdfffffff31g10/5fffdf9fffdg17/cf",
  "fffff8fffffff5fffcfffffeg16/dff5ffcg11/eaf9g21/dg11/effffb8fffffff3ffbfffffdff3fffffff",
  "fcffffffffdg17/dffdff5ffcffffffff7ffag11/dffffffff9g11/dffdfffffdff7fffffbffbg12/df5ff",
  "ddg13/3ffbfffffdffffffff7ffddfbfffff7fffff1ffffffffddg29/df7fffebbffbabffffff7fffeffff",
  "fe7ffffefffffff7ffbfffffff7fffff77ffee7bg14/af7fffeeffffff3bg10/77fffffffffeg23/afffff",
  "efffffebffffag17/eg18/bbffffffffefffffffbbg14/effffffefffffeg19/5ffdffffffffdfffcf7fff",
  "efffffdffffdff5fffcg13/5ffdfffffdcg19/5ffdfffffdefffffefbg15/8fffffcfdfff9fffff8fbffff",
  "fffffdfdfffdg17/af9fffffffffcfffffff9fffdfffffffdfffffffff9g19/3ffff77fffff7g11/3g10/7",
  "g23/33ffff7g11/b3g10/77g11/7ffffb7ffabffff8ff7fffff5ffcdg13/7ffbffffffdfffffff7ffeg11/",
  "abf7ffafffffcdfffffff5g22/7ffffff3ffbg13/5g11/dg27/cf7bfffff7ffef13ff8g13/bbg10/57ffdg",
  "17/aabg11/7fffdf3ffffbbffffaffffff7fffffffffeeg16/ebg18/77g10/77ffdg12/effffffdffffff7",
  "fffc77ffddg13/7fffe7fffffddffdf75fffefffffff7ffff5fffdf5fffdcfffffffdg10/dfffdfffffff7",
  "ffffff7ffeeffffcffffffff7ffceg17/efffffd7fffcc7fffee7g10/ef7ffef7fffddg11/eg17/cg12/bf",
  "ffaff3fffaf7fffe77fffefffffag16/efffffff7bffffffffebffffff7g12/3g16/bfffbbg19/7fffff7f",
  "fdg14/7ffffffffdffffffff7g11/7fffff7ffffffffcg20/7ffffffffdf77fffff7ffffdffffff7fffddf",
  "fffd57ffff57fffdffffff7ffffddfffff7ffffdg12/57ffff5g23/5g21/ag14/dffdf5fffff55g10/7g17",
  "/7ffffff7ffffddff8f5fffcg19/57ffdg12/eb7fffaffff8ff3fff8ddfffdf5fff81ffff9fbfffe7fffdf",
  "ffffff7fffccg10/eag10/ccg18/5ffffebfffbaf7fffffffffbfffffff7fffafdffdcfffff8fffff8f7ff",
  "feg28/baf7ffbg14/dfffeg10/deffffbaf7fffff7g23/dg29/5fffffbg10/b1g50/eeffffbffffffaffff",
  "cefffff8fffff8fffffeffffdfffffccffffceg10/abffffbfffffccg11/cg10/cfffffff77g10/9g10/97",
  "7g10/1ffff9ffffff7fffffddfffdf5ffff7g10/bbg17/31g10/ddffffdffffbf7fffff3ffffffffaff3ff",
  "f9fdffedfffffffdfff8ffffff7ffffdfdfffc7dffdffbfffff7ffba33ffag14/9fffcffffff5dffceg17/",
  "eg16/eefffffaf7g23/7ffeeg10/eafbffefffffeg20/7fffffffffa7g11/9fffcffffffe5fffdg25/5fff",
  "dfffffdf7g10/e1fffffdfffcfffffff3ffffeg12/bfff9e"]

/-- Packed bitset 14 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask14 : Nat := sunMask% [
  "fffffff3g35/3g23/bg11/1g40/77g41/7g10/7ffffffdg22/5g11/7g11/d5g22/dg28/eg42/7g16/eg72/",
  "7g59/bffffeg19/7g23/bg17/5g17/5g17/7g83/5g17/9g101/dg47/dg11/7g21/dg49/7fffff7g39/dfff",
  "ffefffffebg41/7g10/eg23/eg18/7g10/eg35/efffffag17/eg18/bg17/bg64/efffffeg41/eg29/eg23/",
  "dg17/cg11/dg25/dfffffffffcg49/3g23/3g34/33ffff7g12/7g10/7g22/bfffffff7g41/7g15/bf7g17/",
  "7g22/7ffffff3g65/7ffff13g16/bg11/57g21/ag18/bg10/ag17/eg17/bg30/77g269/3g15/efffffeg25",
  "/bg29/7g142/77fffff7ffffdg28/dg23/dg12/77ffff5g23/5g48/7g35/7ffffddffff5g24/7g17/7fffb",
  "g11/9g17/9fffffeg17/cg11/ag11/cg23/eg41/efffffefffffeg53/eg11/efffffef7fffff7g59/bg10/",
  "b1g51/eg23/efffffcfffffeg11/efffffeg23/cg11/eg18/77g10/bg10/9g17/9g19/5g15/bbg17/7g11/",
  "ddffffdg12/3g11/7g21/eg17/eg13/7fffe33g21/effffff7ffffeg17/eg23/ef7g23/7g15/ag41/ag12/",
  "9g41/7g22/e3g17/3ffffeg12/bfffff"]

/-- Packed bitset 15 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask15 : Nat := sunMask% [
  "fffffff3g11/3g23/3g11/dg11/bg11/3g40/77g35/5g16/ddfffffdffff7ffffff7g10/5g12/dg11/7g17",
  "/7ffffdffffff7fffag12/dffffag12/dg11/7ffffff7fffbffffff7g45/eeg25/dfffff7ffff7fffdffdf",
  "fdffdffff7g30/5fffdg12/bfffbeg16/dff7g23/bffbffffffffdffdff5ffdg11/bff5ffdfffffdffffff",
  "ff1g38/effffff8g11/eg25/5ffeg11/eaf9g21/dg11/effffbg20/bg17/dg17/dffdfffffdg11/bg11/df",
  "fffffffdg20/dff7ffffffffbg12/dg19/bffbg14/7ffdffbfffff7fffff3ffffffffddg29/df7fffeffff",
  "febffffff7fffeg19/7ffbg14/7fffe7g17/7ffffeg18/77fffffffffeg23/ag11/efffffag54/bg64/eg1",
  "1/dg11/dg16/dfffffdcg29/eg23/cg17/dg11/dg25/dfffffffffdfffffffdfffdg37/3g23/3g34/bffff",
  "f7g11/b3g10/77g20/ebffff8g29/bffffffdg10/eg11/ebffffafffffcdg30/7ffffff3ffbg55/7ffffff",
  "7ffff33ffbg13/bbg11/7g20/aabg17/bffffbg12/7g27/ebg30/77g15/effffffdffffff7fffcg23/e7ff",
  "fffddfffff7fffefffffff7ffff5fffffdffffdg37/7fffeffffcg30/eg10/ddg19/7ffefffffdg12/eg17",
  "/cg16/affbfffag17/ag24/7bffffffffebg19/7g16/bfffbbg127/7ffffdg23/5ffffdffffff7fffffdg1",
  "0/dg12/7fffff5g23/7g21/bg25/57g28/7ffffff7ffffddffdf5fffdg19/77g15/ef7fffbffffbff7fff8",
  "g11/afffff9fffffeffffdg11/ccg10/eag10/ccg23/efffffff7g17/7fffeg11/efffffef7fffeg28/bef",
  "fffbg18/eg11/effffbef7fffff7g71/5g51/eg11/ag11/afffff8fffffeg11/dfffffeg11/bg11/cg11/e",
  "g18/77g10/dg10/dg12/7ffffdg12/ddfffdfdffff7g29/75g16/dg12/3ffffffffbg20/dfffcffffff7ff",
  "ffdfdfffdffffdffffffff7ffbe33ffbg14/9fffcffffff7g22/eg25/7g23/7g14/eefbffeg36/eg12/9ff",
  "fcg37/dfffdfffffdf7g10/e3fffffdfffcfffffff3ffffeg16/be"]

/-- Packed bitset 16 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask16 : Nat := sunMask% [
  "fffffff3g23/7g11/7g23/bg11/3g34/bfffff77g22/7g11/7ffffff7g34/77ffff7g11/7g12/7g39/efff",
  "ffafffffeg12/7ffffeg17/bg23/eg29/eg24/bg52/eg24/bffffeffffffbbg11/7g59/7ffff7g12/7g10/",
  "7g42/7g45/bfbg47/bg113/7g41/7g29/7fffff7g45/effffffbg16/efffffeg18/7g34/eg29/eg36/bg41",
  "/bg17/bg28/eg35/efffffeg41/eg29/efffffffbg69/efbfffffffffeg49/3ffff7ffffff7g11/7g34/b3",
  "g17/7g10/7g17/bffffbg108/7ffffffbg16/7g48/7ffff33g16/bg12/7g21/ag18/bg10/eg17/eg17/bg3",
  "0/77g269/bfffffffffeg11/eg25/bg16/7g12/7g41/7g23/7g35/7g71/7fffff7g40/77ffff7g71/77g35",
  "/7g35/7g16/b7fffafffffffbg11/7fffb3g40/ag36/bffffeg29/efffffefffffefffffeg53/eg11/efff",
  "ffefffffff7g59/bg10/b3g51/eg17/efffffafffffefffffeg11/eg17/bg11/eg11/eg115/7g29/7g11/7",
  "g21/eg17/eg13/7fffe77g21/effffff7ffffeg17/eg17/efffffaf7g39/ag31/7fffffffffag24/7g29/7",
  "g22/e3g17/3ffffeg12/bfffff"]

/-- Packed bitset 17 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask17 : Nat := sunMask% [
  "fffffff3g35/3g23/bg11/3g40/77g22/77g11/7g40/77ffff7g24/7g17/7g21/efffffafffffag35/bg52",
  "/eeg24/bg52/eg24/bfffbeffffffbbg17/7g20/bg14/7g11/7ffbff7g17/3g38/eg44/7g15/bfbg33/eff",
  "ffbg29/eg44/7ffbg44/7g23/7g17/7g17/7g11/7fffff7g52/bg16/efffffeg10/bg35/bffffffeffffff",
  "3g11/7g10/eg29/effffffbffffag36/bbg16/bg22/efffffeg35/eg19/7g17/7fffffffffeg19/7ffffff",
  "fffefffffeg29/bfffffffbg33/afbg17/bg46/77g17/3g34/bfffff7g11/b3g10/7g17/bfffbbffffbg29",
  "/bg30/bffffbg37/7ffffffbffbg13/7g48/7ffff33ffag13/bbg11/7g20/babg11/7fffffbg46/bg30/77",
  "g137/7ffeeg13/7ffeeg17/eg29/ef7ffeg18/eg17/eg29/eg11/eg25/bg29/7g20/bg128/7g28/77g40/7",
  "7ffff7g45/ag25/77g35/7ffffffffaf7fffeg19/77g15/eb7fffbffffbg18/a3ffffbg35/ag30/7ffffeb",
  "fffbag11/bg17/efffffafffffafffffeg29/bg23/eg11/efffffafffffff7g59/bg10/b3g51/eg16/eeff",
  "fffafffffafffffeg28/bbffffbfffffeeg11/eg10/eg32/7g35/7g35/7g29/7g33/eg31/7fffe77g21/ef",
  "fffff7ffffeg17/eg16/eefffffff7g39/eg41/e7g23/7g52/e3g17/3ffffeg12/bfffbf"]

/-- Packed bitset 18 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask18 : Nat := sunMask% [
  "fffffff3e2fffefffff2d2f0fcc6f5feabfaf4f6f0f2e6feff8bfff5dfffffdff4fbf3fff7bbf9fbf6faff",
  "dg10/1a2g15/68ff1d6f7ffffe6ffdddffffef6ffd4c7ffdddffff4e6g14/d5fffffddfffdcf7fff4d6fff",
  "ef6ffdff7fffffffffddg10/5f7ffffd6ffffffff77aaf3ddfbfff6f2f2ffffffdeaafadfaff8ffffffffb",
  "bf555fff5fcefffdcf7ff77a2f07cfff25ff7f5g18/76ffff54fef17ffffe7f22fefffffffad2fc7d77fdf",
  "ffffffcaefff22ffe3f0bfffffffffc4ffe7a3bff7ff6fdg19/193fdg12/36feffffffffbf33f7ddffdff7",
  "77f5d5f7d5bfbffbfff7f1f73ff3ffffffd57fd5f57fd7ff77fff73f91fd77fddfffd7ffffffb1f3ffffff",
  "ffd5f7fd95b7dffffff7fffffff9dbffffdbf9f7f7fffddffdg14/5ffff75ff7f77ff7f9bbbffd1fb1f9f7",
  "f1g14/9ff5fffffff7f7fdf7bfbff4fffff76efffffbfff27afff45edffffffffcag11/6fdffdffdfffded",
  "ffcffdff40e9ff9ffffffdfdffffffff98afffffffff5fffff68e9fd5fff7fbffbfbfffbfff5fdff557d5f",
  "fffffff77fff377b7ffffd7fffffff75fd5d977dff557ddbfd7f5dff7d5g21/7ffd5d7f5d6fff6ffffffbe",
  "eadff2fed0deeefcffaafcfffffff62ebf3ffbf7577fdff6fed67afb9f76aa90df7f905fffd5ffffff13af",
  "f4ffffff57fffd56eff577fff7ffffffbffebffafee2767ff6febefaf67ef2g12/777ff7ffffff7f3fbffe",
  "feaafffffffffef7ffffff33g15/e36beb774ffe6fffffffeefefffffff75fecffffffffceefeffffffffd",
  "ffdfffffff55fd5fcffcfffdfdd7c56c47fceccffffff75d7ffffffff75fffd7fd6d7fefffefffffffecff",
  "fffdaf8ff4ff4fc8ff8f7f7f1febffaff0ff5f55ff5f67ef6fd33fffdbff9fc16f0ffd7f5fffffff592f4f",
  "ffffffdfffdf597f1g13/aeefff27efef66ff6feaefefffffff2fefeff2fff777ff7feeefeff7fffffffff",
  "bebefe7ffff7ffffffb3g10/76fffef6eff7ffffe6bfffa2fffb8ffff2cafff6e4fffefefffff1fff6b2ff",
  "fbfdg10/c6fff3affff388fff680fff6e4fffffffff6f6fffffffff7fcbfffbffffffff3f6a6bafeeffafe",
  "ef5676c6ffffffdfbefeg12/575fdff75fd77ef7af76168f3b96865fdff6ffffff9b9ffefffffff7g22/b9",
  "fb9ffa7bcf7577ddbcfbf9fffffff2a7f33fffeff77ff7g13/dbfc9g18/75e7f4ffffff76f7ffffffffdef",
  "ffefffeffddfefff6fef476f6d5ffffff54f6fcf6fff67ffff755ffdff6fef6fdffff76f6f55ff6d6dff6d",
  "4ffffffdg11/dg12/4f7eff76feefceecff6f7ccf646ccffeeffff77ffff6ffeff4fddf75fddf77ffffdff",
  "cffff7ccfdf6ccffd7ddfffffffffefeg13/4c6fdffffff3ba6a2bbffbffbffeafeeeecdfeefffff6f0fff",
  "fff3fffe5g18/7e2fe0ffffffdfe6fffffffff7e6f5fffffff7f7ff17b7b1g120/dffffff7feffdffedfff",
  "fefddfcedddfcfff5767fdffeeff7f6fff5f5fdfff5ed5g12/7ff6dd5fc6f7g18/5fffff57f6f55effe73f",
  "f6affddacffef2ea565fffdf9ff95636f4ffbffb3f7beffffffff6feef5f33df7633f29cff8a5ff6cg19/5",
  "6f7fcffffff54ffef37f6f3befabff6f6f0dcfffffdfaf855f6f1fffffffffbcg10/ecc7ef3ef77f380fff",
  "fffdffeccffffff37f2f6ffffff5ff7fcbeffbbd4ffffffbffb9cdffff6fff0dcdffc9fbff8547ffcf63ff",
  "23f3ff7g12/7e3ffff55ff0fd1ff05fdg14/cffffff5ffffcf7bffbf6fffff76ef6ddcefffffefcffffffd",
  "cfefdfffffff76ef6ff6ff7fddff5f44ef4dc7fffffffffdcdef6dfcff4ffffffdfcffdfffffff4g18/eff",
  "6fffbffff52f8ffcefeff8af8ff2ff0ffaff6ff4bffff5ff5ff4ff6fff7ffff22f3ffffffffdef4fffffff",
  "fc2fcg11/dffa6f777fff7ffffffdfdffffffff555dff5ffffff5f7ff5f7g10/ddfff5f55ff75f7fff7f5f",
  "fd7f7ff7g12/77dfffffffffddfffd55g10/73a3b6f8fbbfff72f6f557f5fffffffcfefcfa2fb77ffbf575",
  "7ffdff6fd4fafb9ff4f6943a3fb6ffdff5fffffff98efcffffff7ef7feg14/abaef9dbdffbdfccfeefccff",
  "affffdbffdfbbfbfffabcdfffffffecfceffffffff9f8cf89f8cffcg28/eff9d7ef7e6ffffffbffeeffafe",
  "ee7f77f7beg22/7f7ff7ff7fff7af7afff66f67af7e67ff7ffffffff3bfef6ffffff7fffff3fe6bf"]

/-- Packed bitset 19 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask19 : Nat := sunMask% [
  "fffffff3a2fffefffff2d2f0f4c6f5feabfaf4f6f0f2e6f2ff8bfff5dfffffdff4fbf3fff7b3f9fbf6f2ff",
  "d7fffffffff182g15/48ff1d4f7ffffe6ffdddffff6f6ffd4c7ffdddffff4e6g14/d5fffff5dfffdcf7fff",
  "4d6fffef6ffdff7fffffffffddfffffffffd5f7ffffd6ffffffff77a2f3ddfbfff6f2f2ffffffdcaaf8dfa",
  "ff8ffffffffbbf555fff5f4efff5cf7ff77a2f07cfff25ff7f5g18/76f7ff54f6f17ffffe7f22fefffffff",
  "2d2fc7d77fdfffffffcaefff22ffe3f0bfffffffffc4ffe7a3bff7ff6fdg19/193fdg12/36feffffffffbf",
  "33b3ddffdff777f5d5f7d5bfbbf9dff7f1f33ff3ffffffd57fd5f57fd5ff77fff73f91dd77fddfffd7ffff",
  "ff91f3ffffffffd5f7fd95b7dffff7f7fffffff9dbffffdbf9f7f7fffddffdg14/5ffff55ff7f77ff7f9bb",
  "bffd17b1f9f7f1g14/9ff5fffffff5f7fdf7bfbff4fffff76efffffbbff27afff45edffffffffcag11/4fd",
  "ff5ffdfff5edffcffdff40a9ff9ffffffdfdffffffff98afffffffff5fffff48e9fd5fff7bbffbfbfffbff",
  "f57dfd557d5ffffffff77f7f377b7bfffd5fffffff75fd5d9779ff557dd9fd7f5dff7d5g21/7ffd5d7f5d6",
  "fff6ffffffbaea9ff2fed0deeefc9faafcfffffff22ebf3ffbf7577fdff6fed45afb9f76aa90df3f905fff",
  "d5ffffff13aff4ffffff57fffd56efd577fff7ffffffbffebffafee2767ff6febefaf63ef2g12/777ff7ff",
  "ffff7f3fbffebeaafffffffffef7ffffff33bg14/e36beb374ffe6fffffffeefefffffff75fecffffffffc",
  "eefcffffffffdffdfffffff55fd5fcffcfffdfdd7c56c47fceccffffff75d7ffffffff75fffd7fd6d7fcff",
  "fefffffffecfffffdaf8ff4ff4fc8ff8f5f7f1febffaff0ff5f55ff5f67ef6fd33fffd9ff9fc16f0ffd7f5",
  "fffffff592f4fffffffdfffdf597f1g13/aeefff27efef66ff6feaefefffffff2fef6ff2fff777ff7feeef",
  "eff7fffffffffbabefe7ffff7ffffffb3fff7ffffff76fffef6eff7fff7e6bfffa2fffb8ffff2c2fff6c4f",
  "ffefefffff1fff6b2fffbfdg10/c6fff3affff380fff680fff6c4fffffffff6f6fffffffff7fcbfff9ffff",
  "ffff3f6a6bafeeff2f6cf5656c6ffffffdfbefeg12/575fd7f75fd77af7af7616871b16865fdff6ffffff9",
  "b9ffefffffff7g22/b9fb9ff27bcf7577ddbcfbf9fffffff227f33fffe7f77ff7g13/dbbc9g18/75e7f4ff",
  "ffff76f7ffffffffdefffefffeffddfefff6f6f474f6d5ffffff54f6fcf6fff67ffff755ffdff6fef6fdff",
  "ff76f6f55ff6d65ff6d4ffffffdg11/dg12/4f7eff76feefccecff6f7ccf646ccffeeffff77ffff6ffeff4",
  "fddf55fddf77ffffdffcffff7ccfd76ccffd7ddfffffffffefeg13/4c6fdffffff3ba6a2bbffbffbffeafe",
  "eeecdfeefffff6f0ffffff3fffe5g18/7e2fe0ffffff5fe6fffffffff3e6f5fffffff7f7ff17b7b1g120/d",
  "ffffff7f6ffdffedfffdefddfcedddfcfff5767f5ffeeff7f6ff75f5fdfff5ed5g12/5ff6dd5fc6d7g18/5",
  "fffff57d6d554ffe73ff6affddacffe72ea545fff9f9ff95436f0ffbffb3f7beffffffff6feef5f339f763",
  "3f29cff8a5ff6cg19/54f7fcffffff54ffef37f2f3befabff6f2f0dcfffffdfaf855f6f1fffffffffbcg10",
  "/ecc7ef3ef77f380ffffffdffeccffffff37f2f6ffffff5ff7fcbeffbb54ffffffbffb9cdffff6fff0dcdf",
  "fc9f9ff8547ff4f63ff23f3ff7g12/7c3ffff55ff0fd1ff05fdg14/cffffff5ffffcf7bffbf6fffff76ef6",
  "ddceffffdefcffffffdcfefdfffffff76ef6ff6ff7fd5ff5f44ef4dc7fffffffffdcdef6dfcff4ffffffdf",
  "cffdffffffd4g18/6ff6fffbffff52f0ffcefeff8af8ff2ff0ffaff6ff0bffff5ff5ff4ff6fff7ffff22f3",
  "ffffffffdef4ffffffffc2f4g11/dffa6f377fff7ffffffdddffffffff5555ff5ffffff5f7ff5f7g10/55f",
  "ff5f55ff55f7fff7f5ff57f7ff7g12/55dfffffffffddfffd55g10/33a3b6f8fbbfff72f6f557d5fffffff",
  "cfefcfa2fb77ffbf5755ff5ff6fd4f8fb9f74f6943a3fb6ffdff5fffffff98efcffffff7ef7feg14/abaef",
  "9db9ffbdfccfecfccff8ffffdbffdfbbfbfffabcdfffffffecfccffffffff9f8cf89f8cffcg28/cff9d7ef",
  "7e6ffffffbffeaffafeee7f77f7beg22/7f7ff7ff7fff7af7afff66f63af7e67ff7ffffffff3bfef6fffff",
  "f7fffff3fe6bf"]

/-- Packed bitset 20 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask20 : Nat := sunMask% [
  "fffffff3g12/dg22/3eg10/ddg10/bfffff7bffffbffffffdg11/eg17/8g131/efffddfffffffffeffffff",
  "dfefffffeffeg12/ddfffffdefffdg10/dg50/3ffeffffffffdffeg13/dbffff33fff7fdg10/d7fff7b3g2",
  "8/99ffdg12/bg18/dffdfff7g11/bg11/bg10/d7fdff57fdffffffff73f9ffdffffffffdffffffff1g18/b",
  "fdg14/dffffffdff9fffffffddffdg14/dfffff5ffff77ffff9bffffd1ff9f9g18/9ffdg14/bfbg21/7g17",
  "/ag11/eg13/dfffffdff70f9ffbffffffffdffffffffb8g17/cfdff7g10/bfffbfff7fdg15/7ffffbffbg1",
  "4/77fdff97ffff57fddffffffdfffddg24/dffffdf7fffeffffffbfeffffffffeffffffffag10/72fbffff",
  "fffff7ffff7fffe7bffbg25/7feffeffffff77ffffffeg25/eag11/efffffag34/aag18/bg23/7g40/eg11",
  "/dg11/dffffdfffffdd7fffdfffffdcffffff7g11/7fffffffffdg21/dff8ffffffff8ffcfffff9ffbffef",
  "fcffdffdffdg13/dbff9fd9fffffdffdfffffffddffdg14/9g17/efffff7g22/3ffffffeg11/eg17/bg15/",
  "b3g10/77ffffffeffffffffefffffaffff8fffffcag11/efffffbffffbefffffdg10/eeffffafffffc8fff",
  "fafffffedg11/eg11/eg13/3fffeg29/eg19/7ffff7fffaff7ffaffbffag13/bbfffeg30/bfffdfffffcff",
  "fffffbg17/7fffffff7g19/cbg30/77g15/effffffddfffffffffcg23/e7fffffddfffff7fffefffffff7f",
  "fff5fffffdffffdg37/76ffefdefcfffffdfffffffffeg11/6ffeffefffffdfdffffffffdffcffffffcfff",
  "fefffdfdg12/eg14/cffdg16/bfffffeaffffffffeffffffffag32/2febffffffffeg10/7eg15/bfbfbbg1",
  "27/7ffffdg17/dfdfff5f7ffdffffff7fffffdfdfffff7ffdg12/7fffffdg23/7fffffdffffdg13/ddffff",
  "ffffbg12/5f7g27/5f7ffff77ffbfdff9fdfffdg19/7g18/7fffbffffbffffff8fffffffdfffcfffff9g10",
  "/dg11/ccffffefffff88g10/ccg23/efffffff7ffffffbffbdddffffffff8ffffffbfbffc5f7ffcf77fff7",
  "g17/7fbffffffff8ffbfffdfdg14/cffffff7ffffefffffbf7fffff77fffdfdffffffffcffffffddfffdff",
  "ffffff7ffeg13/57fffdd7fffffffffddffffdfdffeffffffffdffdfffffff7g18/effeffffffff7ffafff",
  "fffff8ffeff2ff8ffaffeffefffff5ffdff6ffeffffffff2ffbg11/cg11/eg14/afff77g21/dg12/7f7ffd",
  "g12/ddfffdfdffffdf7fffff5ffdff7g15/77dg15/dg12/3bffffdffbfff7g27/7ffffdfd7ffdff6fdffff",
  "ffff5ff9c7bffbg14/98ffcffffff7g19/affefddfffffdffcffffffffafffffbffdffffffffeffdg20/9f",
  "aef99fag36/d7g11/bfffefffffeeg30/7f7fffff7fff7fffafff7ffe7fffeg13/3ffffeg16/bf"]

/-- Packed bitset 21 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask21 : Nat := sunMask% [
  "fffffffbg12/dg23/efffffcffffddg10/bg29/9eg17/cg131/efffddfffffffffeffffffdfffffffeffeg",
  "12/ddfffdfdeg11/effcg36/ddfffdfffffeg14/dffcg13/deg11/cg10/ddffffbfffffffffdg19/9dffdg",
  "12/bg21/dg24/dg22/dg11/ddg19/bg18/bfdg14/ddfffffdg46/bbfbffddffdfdg18/9ffdg11/dffbfbg3",
  "9/eg11/efdfffffffffdfdfffffdfffcfdg20/b8g17/cfdfdg21/dg41/dfddfffffdffddg37/dfffdg12/b",
  "feffffffffeg20/eg22/bffffffeffeg20/effeg14/eg15/bg10/effffffffbffffffffeg26/bfbfffffee",
  "g18/bbg15/efffffffdg14/eg20/dg15/dfffffffdffdfffffcffffffdfdffdg14/dg11/dg24/efffffdff",
  "cffffffff8ffdfffffdfffffeffdffdffdffdg13/dfffdfddg28/dfffdfd9ff9g14/effffffffeg23/effe",
  "g11/eg33/bbg18/effffffffefffffaffff8fffffdeg23/efffffdg10/efffffafffffccffffdg18/eg11/",
  "cg13/bfffebfffeg53/afffffeg19/bbfffeg138/dffffeffffffddfffffffffcg12/ddfffcfffffeg48/d",
  "g24/dffffffeffeffefefffffddffffffffeg11/effeffefdfffdfdg11/cfffffccfdffdg18/eg13/dcffd",
  "g240/dg11/dg17/dfffffdffffdg12/dfdg57/dffffdg13/dffdg53/dffffffffdffdg37/dfffffbffffbf",
  "fffbffffffcfffffffdfffdg28/cfffffefffffccg18/bffffeg11/cbfffbbddfffffffffb9ddffffffffc",
  "ffffffbffffdddfffcg31/dfffcfddg20/cg11/cfffffbg11/edfdffffffffeffffffddg23/ddffffddfff",
  "ddg10/dddg15/dfdg155/dffffffffdg17/dg12/dffffdfdffffdfffffffdffdg20/dg15/dg12/baffffdf",
  "fbg36/dfdfffdffefdffffffffdffdcg19/9affdg26/bffefddfffffdffcffffffffbffffdfffdg10/edff",
  "ffffffdg11/dfeefddg38/dfffffeffffffbfffefffffeeffffffbg36/bffafffeffeg19/bfffeg14/efff"]

/-- Packed bitset 22 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask22 : Nat := sunMask% [
  "fffffff3g18/efffffag10/3g23/bg11/bg18/eg17/affff7ffffffeg16/7eg10/7eg34/7g53/7eg14/eff",
  "ffffffeffaffeffag32/effeg42/7g10/eg11/e7g18/37fff7g13/7ffffb7fff7g24/3g16/bg11/bg13/7f",
  "fff7g17/7bg16/77g10/77g22/3g16/bg18/bg42/7ffff77ffffbbfffff7ffffbg18/bg17/bfbg39/ag11/",
  "eg22/7eg23/eg17/afbff7g18/7fffff7g11/7ffff7g17/77fffff7ffff77g57/bfeffffffffeffeffeffa",
  "ffeffffffff2fff7fffffff7g23/7g15/3faffeg14/eg25/eefffffeg11/ag54/bbg27/effffffffeg23/e",
  "ffeg19/77g17/7g44/eg17/effeffeffaffaffffffffbfffffeg29/3g35/bffbg13/beg10/76fffffeg10/",
  "bffffffefffff7g23/bg15/b3g18/effffffffeffffaaffffafffffeeffffeefffffeg10/beg22/affffff",
  "effffbg18/eg11/eg13/3ffag11/ef7fffeg32/7ffffffffafffffef3bffbg13/bbg34/bbg10/7f7fffbff",
  "ffbffffffffefff7fffffff7g190/76feeg13/76feeffeg11/6ffeffeg11/7fffffffeffffffeg23/eg14/",
  "eg16/bffbfffffeeffefeg12/ag30/7fffeg21/eg15/bfbfbbg127/7g18/efffffefff776fffffeg11/7g2",
  "1/7g51/ag11/eg13/77g10/7fffeg19/77ffffffffbg43/b7fffbffffbffffffeg11/a7ffffbg10/eg23/e",
  "eg35/ebfffbbf7ffffffbffbg11/efffffefffffaf77ffeff7ffeg20/bffffffffeff3g20/eg11/effbffb",
  "f7fffff76fffffeg29/7fffffeg10/77fffff7g29/eg29/effeffffffff7ffeffeffeffaffaff2ffaffaff",
  "effefffff7g17/6g23/effeg14/ag27/77g10/7f7g22/7ffffff7fffff7fffff7g15/7g30/3fffffbffbff",
  "ffffff7g15/effffff7g18/bfffff7fffe3bffbg14/bfffeg11/eg14/affefbg12/efeeffafffffbg11/ef",
  "eg23/eeffbfbg35/bf7g21/ee7f7g29/7fffff7fffffffafff7ffeg18/bffffeg12/bfffbf"]

/-- Packed bitset 23 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask23 : Nat := sunMask% [
  "fffffffbfffffeffffffdffcfccg10/efffefaffffffdffffddfffffdffffbfffffffffdfffffeg13/9eg1",
  "7/cff9feffffffefffddg10/ddcg10/ceg23/dffffcfffffddffffeg17/dg30/effffdfffffffffeffffff",
  "feffffffeffeg11/dffffffffeg11/effcfefffeg59/cfffffdfffffffceffffaeffebfdg11/effffaffff",
  "fffffdg19/9fffdg12/bg13/bfffffffdg11/ddg11/dg22/dg11/ddfffffdg13/bg18/bfdg15/dfffffdg1",
  "0/ddffdg14/dfffffdg10/bbfbffdfffdfdfffdg14/bffdg14/bfbffeg24/dfdffffffffeeg11/efdfffff",
  "dfffdfdffeffdfffefdg20/beg17/8f9g21/dfdfffffddg32/dfdffdfffffddfddg41/dfeg10/beeffffff",
  "ffcdeeffcffeffdfffffffeafffbg18/ag10/dffffcg12/9faffcg12/dfeffdg12/bfffbffffffefefffef",
  "ffffffefffeg54/bbg15/ebfbfbffeg12/efeffffffffdffdffffffffceg14/dg10/dffcffcfffffddfcff",
  "ddg37/eg11/eefffffdffcffcffcff8ff9fffffffebffaff8ffdffdffdg13/dfffdfcfffdg14/bffeg14/9",
  "ff9g13/beffffffffefeeffefeag10/afffeffeg11/eg33/bbg18/efffffffeefffffag10/defffffcg11/",
  "dffffbafffffdg10/cfffffaffffffcffffdcg29/eg13/bfffebaffefffffeffefffeg37/effafffffefff",
  "fffeg12/bbfffeg139/efffeffffffddfffffffffcfeffddfffffffefffefefffeg35/eg12/dg27/efffef",
  "fefeefefffffccfeefdcffeg11/effeffcffdffdfddg10/cffffffcfdffdcg17/eg14/cffdffffffbbaffa",
  "bbffbfffffeefeeffdg23/dg20/efecg23/dg12/bfbfbbg132/dg10/ddfcffddfcfffdfefffffeg11/dg57",
  "/dffffdfeffefbffffffdffcfffffeg13/dg11/bfffeg13/dg12/cffdg26/eg11/effefbffffbbeffbffff",
  "ffcdcfffffdfff9fffffdg10/eg11/cg11/ccg35/ebfffbbfeffffffbffb9cdffffffffcdedffc9fbff9dc",
  "fffcfffffbbfbg17/bfffffdffcfdfffcg17/cg11/effbffbffffffffeffedddffffffffeffffffdcg30/e",
  "fffddg10/dcfffeg12/dg12/eg144/dffffffffddfdfffffffffdffffdg17/dffffffdg10/dg36/dg12/bf",
  "ffff8g11/dfffdg13/afffffffffdfdfffdg17/cfefffeg13/9fffcg26/affef9dfffffdfccfeefdcffaff",
  "ffdfffdfbffbfffafcdffffffffcfcfffffffffdfccfcfffcg34/9dfeffeeg16/eeffffffbeg35/affafff",
  "effeg18/bffffeg14/efff"]

/-- Packed bitset 24 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask24 : Nat := sunMask% [
  "cccecc9888fa88a8afffd9f9a88898ffffffdcecfcfcccdcf98f889999dfffffff999f99f88888cccccca8",
  "8f88ffffffc8a8f8f8f8f9a8a8fd888899fecceddcccfcccccefffddfdcdccfcdfccfcfffffffccceccccf",
  "fcffffffdcccfcfcccecfccceeccceececccecfffffffcedfdfccefeececfcddfdfdffeefecdccfdcdccff",
  "ffddfdcfccfcffffffcdedfeffffffedcffcddddfdddcdfcfffffffdccfcefeffefdcdfcfffffffdecfcfd",
  "fcfdfffdfdcdccfdccccfcffffffa988ffffd9f98888f8ffffffdcecfdfccffc888fffffffffeefefeaaaa",
  "faff88f8ccccfcg12/c8a8f8f888fea8e8f8aaaffbffffffffa8f8faa88ffff9fffaf898ffaa9cfeecfcfe",
  "ecfcfffffffffdddfffdddfeecccfaa888feeeccfaa988fffffffae8fffaa8f8feecfcfbb999fdddddf999",
  "f9f999ffffd9fff9bf99f9d9d9fdfdfdfdddddfffffff999ddfffffff9fb99f99f99fdddfdg13/9bbf9fff",
  "ffffbb9f9fb9f9fccccdcccccfd8a888fffd9f98fb898baaabacceffcffcfcc8f8fc89999ddcfcccc88888",
  "8fc8888cceccca89898ffffff88a8f8f888f9a8aff8888889ceeccfeefefeeccdefffddfdfdfdddddccdcc",
  "cecfcfcdcecccdffcdddddddfddddddddfdfcccccfffffffcccccffffffccfefffeccfcfcecfcecfccdccc",
  "cfeffffff8c8afffff9fb8888fedfccfeccecfefcecfe8cfffa9b9dffccccffa888fef888fecccffeb99bf",
  "bffffff9dbdfbffc8fea8affa8888fbccdfccffffff88988fffdff9c89898989898cefcfcfcdffcffffff9",
  "b9fdfccdccc999999f8d888g18/88b8f9ffddfda9b8fc88998fccdfcdccccfd8f888fffd9f989889998889",
  "9ccecfdfddcfda88f89ffffffdddddf98f889f9f999cccecdf8a889ffffff88a8f9f888f9a8aaf9ffffffc",
  "ecccfff8cfaaeaaefffd9f9ccccdc9c8a98ccfcfcfccccc8c9f899f99fdcccccc8c8888fdb99dccceccbd9",
  "9b9ffffff8ca8f8ff8bf8bdb9fd8c88a9eccfcca88ff8a88f8fffdffba98ff8f88f9aeceffcfccfcebf8f8",
  "8b9bfddeccfccfffffff8cf8fffffffa88fc8ffffffb8aff8f88ff9f8aff8a88f8fffdcccfabafafe988ff",
  "fd9f9febabafafabafefcfcfedcccfadf88fbffddfedfccfb988cfab888fedcccfa988ffffffffab8f8fb9",
  "8f8fabcf8g12/baebffbaebaffffbffaaebbebaebbeeeeffefeefeeaaefaebbfbffffffffaaebaffaefaef",
  "fefeebaebaeffffffaaebfefaebfebbfbffaafbefccefff898fff88afffffdff9999ff9988ff8ccfffcfcc",
  "ffdaaaffa99bffdfecffcfffffff88ff8cccffef99ff9ffffff88aff8f88ff8aaaff8aaaffbccffcc88f8f",
  "889f88ffff9f98af899f8fc98ccfcfcfefccca8ffa8bbfbffeefeeffffffffafafaccfcfcb8f88cffffff8",
  "cf8f8f8f8f8b8f8f8ffffffccccce8c8af88ca8cffff9f9ac88d89c88dafffffffcecccbc8fda9f99dffff",
  "fffcf88c8fcf9cffdfcccac88c8ffffff8faaf8fd88fafcf8f8cdcccdcecffc8a8cf89b999ffff9f98b889",
  "8ff88d8g12/cecfccffffffceecce9b9999fa98f8eeeeeeaa8888ffffff8aa8fcfa88f8eaa8f88a8889ddd",
  "ffdfdddfdffffffffddfdddddfdfdddfdddfdfffdddffdddffddffffdddddffffddfdfdddfddfddfdfddff",
  "dffffffddfdfdffddfdfdffffdfddfdccccdc888af8c8a89ffffbfb9999999fc8daccecfeg12/db99ddcfd",
  "cdc8a88b8f88898ccccdca888b8ffffff88a8f8f888f8afa8ff99f999eccccca8acffa888cffffbfbg12/e",
  "ffdfcfcccfca88f88ffffffeccccca8888affffffeccccca88888ffffffa8a8f8f98ff8b8aaf8a88889cff",
  "ccf8cf8f88cf8affff9f98cf89fddf898ecfcfffffffffcfff8bff9fdecfecc9cf8e8fff988cdfcccacf88",
  "8ffffff8ef8f8fcf8f8acf8f8acf8a9cfccfc8c88f888caffffddf9888ff89f88f8ccecfcfccffd989ff8f",
  "fffffdcccfc8888f9f888f8ccccfcaff8f8ffffff88f8f8f888f8a8aff8f898f9dddddf8888fc8998cfffd",
  "9fdccfcdc988cddeeeffffccfccbbbfff9999ddccccfc888cccfcccccfccccea8a8ccffffff99b9fdf888f",
  "ca8a8fcg127/dfdddfdfdfdfdfdfffffdfdfdfdddfdffddfffdfdfdfddffdffdffdfdfdfffffffdfdddfdf",
  "fddfdfddffdfdfdfffffffdfdfffdfdfdfffffffffddfdceeccd8a9ffd8a88ffff9f9d9bdd9d8a8b8fffff",
  "fffecccd8ffffd9b9dddfecccfffffff9b888feefeef9bbd9fffffff8a8fcf8a8f8f8a8ffd8a889cccddc8",
  "889fc88898fffdbfd98899cb88d9fcdedfcfccdcc888f8cffffffcccdceaaabaefa998ccccdcceccdccfff",
  "fff98abfcf889fca8a9fcc8899deeeeeeaafefeabeaafffffffaeeabebaeabeeefefefeefeeaaefaebbfbf",
  "feeeeeeaaeeaffaeaaeeefeefbbfbbfffffffbafafefaeafeffffffefeeef"]

/-- Packed bitset 25 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask25 : Nat := sunMask% [
  "cccccc8888f888888fffd9f9888898ffffffccecfcfcccdcf88f889999dfffffff999f99f88888cccccca8",
  "8f88ffffff88a8f8f8f8f9a8a8f9888899fcccedccccfcccccefffddfdccccfcdfccfcfffffffccceccccf",
  "fcffffffccccfcfcccecfcccecccccececccecfffffffcedfdfcccfcececfcddfdfdefeefecdccfdcdccff",
  "ffddfdcfccfcffffffcdedfcffffffcdcffcddddfdcdcdfcfffffffdccfcefeffeedcdfcfffffffdecfcfd",
  "fcfdfffdfdcdccfdccccfcffffff8888ffffd9f98888f8ffffffccecfdfccffc888fffffffffeefefeaaaa",
  "faff88f8ccccfcg12/88a8f8f888f8a8a8f8aaaffbffffffffa8f8faa88ffff9fffaf898ffa898feecfcfe",
  "ecfcfffffffffdddfffdddfeecccfaa888feecccfaa988fffffffaa8fffaa8f8feecfcfbb999fdddddf999",
  "f9f999ffffd9fff99f99f99999fdfdfdfdddddfffffff999ddfffffff9f999f99f99fdddfdg13/9b9f9fff",
  "ffff9b9f9f99f9fccccdcccccfd88888fffd9f98f9898baaabacceffcffcfcc8f8f889999ddcfcccc88888",
  "8f88888cccccca89898ffffff88a8f8f888f9a8aff8888889cccccfeefefecccdcfffddfdfddddddcccdcc",
  "cecfcfcdcccccdffcddddddddddddddddddfcccccfffffffcccccffffffccfcfffcccfcececfcccfccdccc",
  "cfeffffff8888fffff9fb8888fadfccfeccecfefcccfe88fffa9999ffccccff8888faf888facccffeb999f",
  "bffffff99b9fbff88faa8affa8888fbccdfccffffff88988fffdff9889898989898ccfcfcfcdffcffffff9",
  "999dfccdccc999999f89888g18/88b8f9fdddfda8b8f888998fcccfcdccccfd8f888fffd9f988889998889",
  "9ccecfdfcdcfd888f89ffffffdddddd88f889f9f999cccccdf88889ffffff88a8f9f888f9a8a8f9ffffffc",
  "ccccfff88f8aeaaafffd9f9ccccdc9c8898ccfcfcfccccc8c9f899d99fdcccccc8c8888fd9999ccccccbd9",
  "999ffffff8ca8f8ff89f8bdb9f98c8889eccfcca88ff8a88f8fffdff9a88ff8f88f98eceffcfccfccaf8f8",
  "8b99fddeccfccfffffff88f8fffffffa88f88ffffffa8aff8f88ff9f8aff8a88f8fffdcccfabafafa988ff",
  "fd9f9fababafafabafefcfcfedcccfa9f88fbffddfedfccfa9888fa9888fedcccfa988ffffffffab8f8fa9",
  "8f8fab8f8g12/aaebffaaebaffffbffaaebbebaebbeeeeffefeefeeaaefaebbfbffffffffaaebaffaefaef",
  "eefeeaaebaeffffffaaebfefaebfebbfbffaafbafcccfff888fff888fffffdff9999ff9988ff8ccfffcfcc",
  "ffdaaaffa999ffdfccffcfffffff88ff8cccffcf99ff9ffffff88aff8f88ff8a8aff8aaaffbccffcc88f8f",
  "888f88ffff9f988f899f8f898ccfcfcfcfccc88ff88bbfbffeefeeffffffffafafaccfcfca8f888ffffff8",
  "8f8f8f8f8f8a8f8f8ffffffcccccc8c88f88c88cffff9f98c88d89c88d8fffffffccccc8c8fd89d99dffff",
  "fff8f88c8fcf9cffcfcccac88c8ffffff8fa8f8fc88f8fcf8f8cccccdcecffc8a88f89b999fffd9f98a889",
  "8ff8898g12/cecfccffffffcecccc9b9999fa98f8eeeeeeaa8888ffffff8aa8f8fa88f8aaa8f88a8889ddd",
  "ffdfdddfdffffffffddfdddddfdfdddfdddfdfdfdddffdddffddffdfdddddfdffddfdfdddfddfddfdfdddf",
  "dffffffddfdfdffddfdfdfffdddddfdccccdc8888f888889ffffbfb9999999f8898ccecfcg12/9999ddcfd",
  "cdc888898f88898ccccdca88898ffffff88a8f8f888f8afa8ff99f999eccccca888ffa8888ffffbfbg12/e",
  "ffdfcfcccfca88f88ffffffeccccca88888ffffffeccccca88888ffffffa8a8f8f88ff8a8a8f8a88889cff",
  "ccf8cf8f88cf88ffff9f98cf89f9cf898ccfcfffffffffcfff89ff9ddccfccc8cf888fff988ccfcccacf88",
  "8ffffff8cf8f8fcf8f8acf8f88cf889cfccfc8888f88888ffffd9f9888ff89f88f8ccecfcfccffd889ff8f",
  "fffffccccfc8888f9f888f8ccccfcaff8f8ffffff88f8f8f888f8a8aff8f898f9dddddf8888fc8898cfffd",
  "9fdccfcdc9888ddeeeffffccfccbbbfff9999ddccccfc8888ccfcccccfccccca888ccffffff99b9fdf888f",
  "ca8a8fcg127/dfdddfdfdfdfdfdfffffdfdfdfdddfdfdddfffdfdfdfddffdffddfdfdfdfffffffdfdddfdf",
  "dddfdfdddfdfdfdfffffffdfdfffdfdfdfffffffffddfdcecccd8a9ffd8a88ffff9f9d9b999d8a898fffff",
  "fffecccd8ffffd9b9dddfecccfffffff8b888feefeef9b999fffffff8a8f8f8a8f8f8a8ffd8a889cccddc8",
  "889fc88898fffd9fd88899c98899dccedfcfccdcc888f8cffffffcccdccaaabaef8998ccccdcceccdccfff",
  "fff88a9fcf889fca8a9fc88899deeeeeeaafafeaaeaaffffbffaaeabebaeabeeefefefeefeeaaefaebbfbf",
  "feeeeeeaaeaaffaeaaeeefeefbbfbbfffffffaafafefaeafeffffffefeeef"]

/-- Packed bitset 26 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask26 : Nat := sunMask% [
  "fffffffffcfffffdg23/effffeeg10/dfdfffffffffdfdffffdddffdcfdffcfcfffffffffecfdfffffffff",
  "dfdffeg134/dffecfffffdg16/edfeg12/dfffffdffdfdffffffffecfcfffffeg27/dffdffffdfffcfcfff",
  "fffffddffffddfbg15/dfdffffffffcg15/bfbfffff9df9ffdefcg14/acf8g11/9bg14/dfdfffbfffff9g1",
  "9/dffeg14/dfffffdffefffffaffdfffffdffeffdg14/bbf9fffdfdffbff9fffdfdff99fdffdfffffd9g48",
  "/bfff9fb9ffddfdg14/bbf9ffffffffb9fdffbfbfdffffcg17/bffffffbfbfffffeffcffffffffcffdbfbf",
  "ffdffffc9f8fffff8ff9dffffdfffffdffffffdfaff8fffffbffeff89fbffdg240/dfffdfffffffffdccff",
  "fdff9ffffffdf9d9dfffefeg12/bfffffdffcde9f9f9fffda88g18/dff8f9ffdffdffb8fc9fbf8g135/eaf",
  "ffffbfbg20/eefeffffffbffffffffefeffffffffbffffffefebffbg10/baffffbbfbffbbffffaffbfffff",
  "fbf9ffdffcf8fffdg11/dfbg12/effcfcdffffddffffccg18/bfcfdcffffffffbffcff9ffdffafffffafcf",
  "fffccefffffffffd8ffffff9g10/bffffffefffefeg11/dffffccffffaffffda8fffcfcfffd9g12/8fffff",
  "ffffcfag22/eg30/eg22/efffffeefffffefffffeg11/eg16/eg121/dfffdcfff8ffffffaffff9f9g10/dd",
  "fffcfcfffefeg15/eeg10/afafffcfcffffbfffffffdff9f8fffbf9fff9ffffffffdffdff9f9ff9ffeafff",
  "ff9f9ffffffbf99g10/efffffdfff9fdg11/8ffffffdfffffcfdbfcffdg21/8f9ffeffdg364/ddfffdffff",
  "d9dffffbfbg15/dg23/ddfffdf9fffffffffddfffff9dg10/df9fffffbfffbf9fffff9fffccfbff8f9fffa",
  "effffbf9fffffffff9ddfffeg13/dbffffdfffeccbfffeffff9c8fffefefffcccfffffffffafafffbf9fff",
  "8f8bfffe9dffcffdff9f9ffeafffffdf9ffffff9ff9fdfffdfdffefffffdffdg12/9fcffffff9f9ffdcfcb",
  "ffcg11/8f9ffdbf9ffeff8fffffbdfffdfdfdcfcffdccfffddfdffffffdfddddg11/effffffffdffddffcf",
  "cdfdfcfffdddcffdcfefffdccffffffdffdfdg147/dfdfffdfffffdfdg10/dffffdfdg34/dg22/dg18/dff",
  "fffffffbdfffffc9g27/eeg10/bffdfffcdcffffffffbc9cfffffeffffddffffffffacfffffffdffadffff",
  "ffffdffffcff99fcffd98fffdbfdffffffbf9f9ffffdfdfffffeffffcdffffffdfffceffffffff999fffdd",
  "fdffddcdg14/bbg12/ddfffeeebffffffffaag17/bg15/efefbg11/bfffafffeafeg21/efeg14/efef"]

/-- Packed bitset 27 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask27 : Nat := sunMask% [
  "g56/dg11/dg11/dfffffcg11/effdg11/dffeg134/dffeg23/effeg92/dfffffdg29/dg15/bfbfffffbfff",
  "ffdg17/bffdg12/bg16/dg47/dfffffdffffffffag11/effdg26/bffdg14/dfffffdg59/dg17/bff9g11/d",
  "ffbffffffffeg17/bg14/effdffffffffcffdg11/cff8fffffaffbg11/dffffffffeff8g11/dfffffdg494",
  "/effffffffbg23/eg26/bfffffffffbg31/affbffffffbfbffdffeg35/eg14/dg18/bfeg11/bffdg14/ag4",
  "4/efffffeg16/ceffffefffffeeg10/dg12/eg88/efffffeg12/eg11/eg138/dg22/dg17/dg54/dffffdg1",
  "8/dfffffbf9ff9ffeffffffff9ffffffff9g17/dfffdfdg11/8g17/cg26/dffeffdg374/dffffffffbg40/",
  "dfffdfdfffffffffdfffffffdg12/9g11/dfffff9g23/9g10/ddg17/dg10/ccffffefffffeag10/ccg11/a",
  "g17/bdfffffdffffdg23/dfffffdffffffffdffdg12/dfdg11/dg20/dg11/dg12/dfdffcffffffffdffdff",
  "ffffdfdffdg11/effffffffdffdffffffdfdffffffffeffdg15/dffffdg149/dg11/dg17/dg86/bg50/dff",
  "ffdeg11/eg10/dfffffffffag21/dfffffff9g21/bf9g19/eg21/bfffffdfffffffeg36/eg60/bfffeffff",
  "ffeg23/eg18/"]

/-- Packed bitset 28 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask28 : Nat := sunMask% [
  "g56/dg11/dg11/dffdffcg11/effdfffffffffdffffeg134/dfffdfffffdg16/edg23/dg47/dg11/dfdfff",
  "fffffddffffddfbg15/dfdffffffffdg15/bfbg11/dffdg17/dg11/dbg16/dg47/dfffffdffeg14/dffeff",
  "dg26/bffdffffffffbg107/bffffffffdg35/dg11/dg11/dg17/dfffffdg11/dg11/dfffffdg263/bfffff",
  "ffffdg20/bffffffffdffbg187/ebfffffbg32/bg61/bffbffffffbfbffdffeg35/effdfffffdfffffdg18",
  "/bg16/dg14/affffffdg19/dg41/dg299/dg15/dfdg11/dfffdfdg59/dg21/dffbf9ff9ffebfffff9f9fff",
  "fffbfbbg22/dg11/8g14/dffcg24/dfdffeffdg365/dffffffffd9fffffbfbg15/dg23/dffffdg11/dffff",
  "ffbg13/dg17/9fffdg11/bfffffff9fffffffffbg19/dbg11/bg47/bffff9g11/dffeg18/dfdfffdfdffff",
  "ffffdffdg14/cg11/dffdg17/dg11/dg14/dffffffdffffdg11/ddg22/dffffffdffffdg11/dg174/dffff",
  "fdfdg15/dfdg86/bffffffdg47/dg34/eg29/9g21/bf9g47/dfffffdg39/bffffffffbg34/efffbg11/bg5",
  "3/"]

/-- Packed bitset 29 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask29 : Nat := sunMask% [
  "fffffffffeg29/effffeeg10/dg20/dffdeffffcg11/eefdg14/eg134/dg26/eg35/eefdg36/dffffdg20/",
  "dffbg26/cg15/bfbffffffff9ffdg17/eef9g12/bg16/dfffbfffffbg22/eg14/dfffffdffffffffaffdg1",
  "1/dg26/bg17/dfffffdbg48/bfff9fb9ffdg17/bbf9fffffffffbfdffbfbg24/bffffffffbfffffeffdfff",
  "fffffeffdg11/dffafffffcffdg11/dffffffffaff9g11/9fffffdg244/dfffffffffdefffffffbffffffd",
  "f9ffdfffeg26/9fbf9fffda89g18/dffbg13/dg140/effffffbfbg39/eg10/bffffffeffbffbg11/ag11/b",
  "ffffbffbffffffbf9ffdffcfffffdg11/dg17/effffffffdfffffdg18/bfcg14/dg14/afffffffdg18/bg2",
  "1/eg18/cfffffafffffa9fffeffffffbg24/bg76/efffffeg163/dffffffffeg13/dg11/dfffefdg21/eg1",
  "1/efffffeg14/dffffdg18/dfffffffdffdffeefffffffdg20/efffffdfffdfdg11/eg12/effffdg29/eff",
  "dg364/dg10/bfffffbfbg40/dfffff9g16/bdg22/bfbfffff9fffffffffefffffafffffff9fffffffffbfd",
  "g17/dfffffdfffefdfffffffffbf9g11/dfffffffffafbfffffffffbf9fffffbdfffffdffff9g11/bfffff",
  "fbffffdfffffdffffffffdffdg12/bg10/9ffdfffbg16/dg11/9fffffbffffffdfdeffffdeffffdfffffff",
  "ffdg25/dffffffeffdfffffffdfffffdeg14/dg166/dg17/dg86/bffffffeg29/eg17/edg10/e9g21/aeg2",
  "0/dfffffff9bfdffdbffffdffdffffffbf9ffffffffdg10/edg20/9fbfffdfffffdg32/dffffffbfffffff",
  "feg50/bfffafffeeg23/eg16/efff"]

/-- Packed bitset 30 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask30 : Nat := sunMask% [
  "fffffffffcg29/eg16/dg11/dg11/dffdffcg11/ecfdg14/eg134/dfffdg22/eg24/dfdg45/dfffffffdff",
  "fdfdffffffffddffffdffbg15/dfdffffffffdg48/dfdg11/9g17/dg32/eg20/dffeg14/dg23/dfffffdff",
  "bffffffdfdff99fdffdfffffdg59/dffdg17/dffffffffb9ffffbfbfdffffdg17/bg17/dg11/dbg10/dbg1",
  "1/dffffdg12/dffffdg11/9fffffdg240/dfffdg10/efffffffbffffffdffd9dfffeg14/bg11/9g29/dffc",
  "fffffffdg10/9g135/eag28/efffffffffbg32/bg11/eg10/bbffffbffbffffffbf9ffdffcf9g15/dfbg15",
  "/efdfffffddfffffdg35/dfffffdffbfffffafdfffffcg10/d9ffffff9g21/eg13/dffffcg22/dbg24/bg2",
  "51/dfffcffffffbffffffdg10/ddfffcfdfffeg17/eeg23/bg10/dfdfffffffffdffffffffdffdff9fbff9",
  "ffeafffffff9ffffffbfbbg10/eg23/ag14/dffeg24/8f9ffeffdg364/ddfffdfffff9dffffffbg39/ddg2",
  "2/9dg30/9fffcffbffcf9fffafffffff9fffffffff9fdfffeg19/dfffeffbg20/dg11/efffffffdfff8f9f",
  "ffffbdfffffdffffdffeg15/dffffdfffffdffefffffdffdg12/dfcg11/dffdg17/dfffffdffeffdffffff",
  "dfffdfdfffffffffdg13/dfffdg31/dg21/cfffffffdg158/dfffffffdg15/dfdg57/dg28/bdffffff9g27",
  "/eeg17/cdg23/dfffffffffecg10/afffffffffdffffdff99fdg18/bfff9ffffdfdg10/cdg10/cg15/dffd",
  "ffdddg29/ddfffeefbffffffffebg17/bg15/efffbg11/bg32/eg16/efff"]

/-- Packed bitset 31 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask31 : Nat := sunMask% [
  "fffffffffcffffeg23/effdffeeg22/dffdffffffffcffdffcg11/effdfffffffffdffffeg132/efdfffdf",
  "fffdg17/edfeg21/dfdg12/efeffefffffeg21/dfffffffdffddg11/dffffdffbg15/dffffffffbfdg62/b",
  "ffbg12/dfdfffdg28/eg14/dfffffdffeffdffffffffeffdffbg20/dfffdfdffbg11/bffbfffffffffbg11",
  "/bfbg80/bfbg12/dg11/bg12/effffcfffffeffffffbg10/cbffffcg11/dg17/cfffffdfffff9fffff9g25",
  "5/efffffff9ffffffbff9b9effffeg12/bfffffeffcfcbffff9g24/effffdfffffdg10/bg135/eafffffbg",
  "22/eeffafffffbfffffeffefeefeffeffffffffeffeffbbbg21/bbffffbfbbfffffdbffffdffefbg15/bfb",
  "fffeffeffeffebfefbdfffffdeg28/eg11/cffefffffbfffffaffffffffdfffefafffcfffffff9g11/bfff",
  "dfefffefeg11/dfffffcfffffeg11/efffdg23/cg55/eg35/efffffeg17/eg137/dfffcffffffbffffffdg",
  "10/bdfffdfcfffefeg15/eg19/effffbeg21/cg11/dffbfbaf9ffeafffffbf9ffffffffbbfbffffffffeff",
  "fbg19/ag14/dffag24/8f9ffeffdg140/dg29/dffdfffffdg11/dg11/dg17/dffdg14/dg123/cfdfffcfff",
  "ffcfffffffbg15/dfdg21/cfdg21/cg19/dg11/9fffcfffffcfdfffafffffff9fffffffffbfbeg29/bg11/",
  "effffdfffdg19/dfffcfdfffff9ffddfdfffffcffeg18/dfdfffdfdffefffffdffdg12/efcffdffffffffc",
  "ffdfffdfeffffffeffffdffcffcffeffdfffffdg11/eg77/eg155/dfffffffffdfffffffdg11/dfffdfdg2",
  "9/dg15/dg40/bdffffffbg15/bdbfffffffffeeg17/cg22/bg11/eg11/afffffafbfffffffffbfffffdfbg",
  "15/dfbg13/eg11/efffffffbg11/dfffffdg31/bfffeeffbffffefffebg17/bfeffffeffffffffefffbfff",
  "ffeffffeag11/eg22/eg14/efff"]

/-- Packed bitset 32 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask32 : Nat := sunMask% [
  "fffffffffdg58/dg11/cffdffcg11/effdfffffffffdffffeg134/dfffdffffdg17/edg23/dfdg45/dffff",
  "fffdfffdg11/dffffdffbg15/dffffffffbfdg80/dg47/dfffffdffeg11/effdffbg20/dfffffdffbg11/b",
  "ffbg106/bg24/bg12/effffdg23/dbg16/dg17/dg11/dfffffdg263/bfffffffff9bfeg17/bffffffffdff",
  "bg29/eg21/bg135/ebfffffbg26/afffffbfffffeg19/eg35/bffbffffffbffffdffefbg17/bg15/effdff",
  "fffdeg40/dg14/ag26/dg35/dfffffdg21/dg277/dfffdffffffbffffffdg10/bdfffdg48/bg34/dffbfff",
  "f9ffebfffffbf9ffffffffbbg14/bg19/ag14/dffag24/dfdffeffdg365/dfffffffffdfffffffbg15/dg2",
  "3/dfdg21/dg31/9fffdfffffdfdfffbfffffff9fffffffffbffeg29/bg11/effffffffdg19/dg11/9fffff",
  "dfffffdffeg18/dfdfffdfdg11/dg12/efeg11/effdfffdg13/dfffffdffeffdg261/dfffffffdg15/dfdg",
  "45/dg40/bdffffffbg46/dg22/bg11/eg11/eg17/bg23/dfbg13/eg19/bg11/dfffffdg39/bfffffffffbg",
  "17/bg15/efffbfffffeg17/eg41/"]

/-- Packed bitset 33 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask33 : Nat := sunMask% [
  "g38/eg29/dffdffffffffcffdffcg11/eg17/eg134/dffffffffdg17/eg26/dg14/effeg35/dg23/bg24/b",
  "fdg80/dg47/dfffffdffeffdffffffffeffdffbg20/dffffffffbg11/bg109/bg24/bg12/eg28/ebffffeg",
  "29/eg281/bfffffffffbg20/bg10/ebg221/afffffbfffffeffffeg14/effeg32/bfbbg11/dffefbg17/bf",
  "ffeffffffffeffffbdfffffdg41/cg14/affffffffdg17/dg23/eg11/dfffffcfffffeg11/eg83/eg35/eg",
  "161/dg10/bffffffdg10/bdg52/bg37/bffbf9ffebfffffff9g24/bg19/eg14/dffeg29/effdg140/dg32/",
  "dfffffdg23/dg20/dg14/dg125/dg17/bg17/dg23/dg53/9g11/dfffbfffffffbfffffffffbffeg29/bg11",
  "/eg28/dg11/9fffffdfffffcffeg20/dfffffdg11/dg12/efeffdffffffffeffdg12/eg34/eg251/dg17/d",
  "g86/bfffffffbg15/bfbg51/bg11/eg17/bfbfffffffffbg23/dfbg13/eg19/bg11/dfffffdg39/bffffef",
  "fffbg17/bfeg13/efffbfffffeffffeg12/eg22/eg18/"]

/-- Packed bitset 34 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask34 : Nat := sunMask% [
  "fffffffffcffffeg53/dg11/cffdffcg11/eg17/eg134/dfffdg22/eg24/dfdg12/efeg30/dfffffffdffd",
  "dg11/dffffdg18/dffffffffbfdg62/bg17/dg32/eg20/dffeffdffffffffeffdffbg20/dfffffdffbg11/",
  "bffbg104/bfbg37/effffdg23/dbg16/dg17/dg11/9fffffdg255/eg17/9bg28/cffbffffbg46/bg135/ea",
  "g28/efffag11/effeffefeg11/eg29/bbffffbfbbg11/dffefbg17/bfffffffffefffffffbdfffffdg41/d",
  "ffffffffbfffffaffffffffdfffefbfffdfffffffdg15/dfffffeg13/dfffffdg21/dg277/dfffcffffffb",
  "ffffffdg10/bdfffdfffffeg17/eg24/bg22/dg11/dffbfbaf9ffeafffffffdffffffffbbg10/efffbg19/",
  "ag14/dffag24/8ffffeffdg369/dfffffdg23/dg23/dfdg21/dg19/dg11/9fffcfffffcfdfffag17/bffeg",
  "29/bg11/eg28/dfffcfdfffff9ffdffffffffdffeg20/dfffffdffefffffdffdg12/efcg11/cffdg17/dff",
  "dffdffeffdg261/dfffffffdg15/dfdg29/dg15/dg40/bdffffffbg27/eeg17/cg22/bg11/eg11/ag17/bf",
  "ffffdfbg17/bg25/efffffffbg11/dfffffdg31/bfffeeffbfffffffffbg17/bfeg13/efffffffffefffff",
  "ag49/efff"]

/-- Packed bitset 35 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask35 : Nat := sunMask% [
  "g38/efffffeeg22/dg11/cfffffcg11/eg17/eg161/eg39/efeg41/dg17/dg27/bfdg65/bg47/eg23/eg11",
  "/efffffbg29/bg11/bg147/eg29/bg308/eg17/bg29/effbg307/eg17/bfbfffffffffefffffffbg51/eg1",
  "1/ag18/eg29/eg348/bg10/eg17/eg24/bg22/eg22/eeg28/efffbg37/eg24/affffeg143/dg83/dg138/e",
  "g11/eg47/eg23/eg35/eg29/bffeg29/bg11/eg32/eg22/eg29/eg35/eg407/bg23/bfbfffffffffeeg17/",
  "eg22/bg11/eg29/bfffffdg19/bg25/eg19/dg41/eeffbg27/bfeg13/efffffffffeg59/"]

/-- Packed bitset 36 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask36 : Nat := sunMask% [
  "fffffffcccfffcecfffffffdfcccfffffffffcfcfdfefeffffcfffffdg10/ddffdfdfdfdffffffffcg10/d",
  "ecfdg13/dcdfdfeceefdcccfddcecffffffffddcffddffefdg14/eg11/ddffffdcfffddcffdcdg16/deffd",
  "fdfffffdedfdg13/deffdddfdg21/deg14/dfffffffffdfffffffffdecfdffffffffeg24/dffddecfdffee",
  "ffffffffb9c8ffffdffdf9f9f9fffffffcecfffeefffbfcg24/cfdfcdg16/9e8f9ffffffbde9f9bafffbff",
  "ffffffa9fdfafb8ffffffffef999ffefdffefdfdfeeg19/dffefdcdffefddfefffdfbbf9ffffffffbe9fff",
  "bb9f9feedfdffbd9fffdffff999f9fdd9ffffdffffbffbbfdd9f9g31/bfbbffdfffdfdfffdg14/bbf9ffff",
  "ffffb9fffbbfbfdfefdfdecdfdbbfbbfffffff9ff99bfeafbbdeeffdffefffffefddffffffffcddf9a999d",
  "ffcddddfffddffdfdfffffff9ba9f9fbb9fbbeaff99a8d99deefdffefeffffefefffdffffdfdddfffffffe",
  "eefffeffefffffffdddfddffdfdfddddfdfdcccdfffffffeeccg16/dfdfcedfdffffffdceeffffffffbfea",
  "ffffffffdeecffffecfffffffffeeeffbffffbdfffffffecffb8f8fffdecffddfffffbbbffffffff9dbdfb",
  "fff9ffbdbfffdcefffdcdfcfffffff9bd88fffdfffd8df999c9899defcfdg14/dfffffffff99999dfddecd",
  "g18/99b9f9fffdfdbdb9fd989d9g121/dfdfdfffffffbeeaefffdffddcccdd9f8fd9dffdfdfeefefbf9fe9",
  "dfdffdffdfcfdcdceffdffddfcdfddff99ffffffffbfbafbffbbf9bdb9fddd9df9fddfdfb99ff9b9cf8fff",
  "dffff9cff9fc8f9bfffffffeffffbfaf8ffdffddffcg10/dffdfffffffffafdfffffffb9fff9ffbff9fcaf",
  "f9f88f9fffffcffffffbfff98ffffffdfffbbbfffffffffdfdffffeffffff9fffffdffffcffffbaffffdcf",
  "ffffddfffdag10/9fffff9f9fffff9g13/efffffeefeffffffffeefffffeg13/eg20/effefffefefffffff",
  "feefeg26/eg124/ddffdf99f8ff99f8affffffd9bf899fdffddddfcfdffffefbfffabfffffffffeeg10/ef",
  "fddfffffbf88fffffff9ffff9f9f9f9bff9f9ffffffdfcecfdccefdfeeeeffffffdfcccfdfeeeg10/efeff",
  "fefffdfdfdfffffffffdccdfffffffdffddg30/ddccfdfffffffaacf9fbff9ffffffffbec99ffecdg27/ef",
  "eg10/cfdfeffffffeccfffffffffacfdfffdf9feadf9ffffffdddg17/dffdfffdfdffddfddffdg10/dg17/",
  "ddfdfdddfddfdffdffdg18/dfdfdffffdffdfdg121/effcfb8fcffb9f8cg24/dffffffbfffabfffffffffe",
  "cfbfff8ffffffffcffdffff88g14/9fffbbefbfbbffe9fdffecf9cfcf9befaaffffffddcf8dffdf899fefc",
  "g23/ecfbefeeffffdcdddfffdfffd9fffffffbffafbfff9f9bff9f9befebbdfdfffdfaff998cfffffdffd9",
  "acff99faff9dcfffdffefffbf9ff9g12/989ffffdcffdffdffdg17/9f9bff9bcaff9f89ff9dddfdfdcccff",
  "dddcg14/dcccdg20/ddfdfffccffdddceffffffffcdffffeedcfffffffddfdfffdfffffceg136/dfffdg11",
  "/dfdg15/dg17/dfffffffdfffdfdfffdg48/d8a9ffd8f99ffffffff9fdffddecg10/eeffffffffddffdfff",
  "ecdffffffffdfcdffeffffffbbdffffffff9a8fff9f9fffeag16/a99fdf8d98fffdffdfaf99dfcbd9ffdfd",
  "fdfeffefff9f8dffffffffddcffabbafffddddfcdffdfeddg15/bb9fffffffff8fd9dfeeeefbbffffbffaa",
  "fffffffbeeabfbeeabffefeffffefefffefafffffffffeeefbafeafffeeeffffffffbfbbfffffffbbfafff",
  "bfbg10/eeff"]

/-- Packed bitset 37 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask37 : Nat := sunMask% [
  "ffffffffeffffcg23/efefffefeffffcfffffdg10/ddffffdfffdffffffffcg10/deefdg13/dcg131/efff",
  "fdg24/eg35/eefdg36/ddfffdg20/dffdg13/ceeg10/cg24/efdffdg16/9eaf9fffffffffbf9beg17/efb8",
  "g24/dfeeg19/dfffffefffefddfefffdffff9ffffffffbebfffbbbf9fefffdffbfdg14/ddfffffdg46/bff",
  "bffdfffdfdfffdg14/bff9fffffffffbffffbfbg16/bbg15/bfffffeffdffffffffefddffffffffcfdfff9",
  "f9fffcfddffffddffffdfffffffffabf9ffbffbfefff9ff9f9dg120/dg14/bg38/dg12/9fffffdffffdfff",
  "fffffbffffffffddfffffffbffbdffffddfffffdffdfffffffffdacg13/df9ffffefeg26/df9f9ffddecg1",
  "9/99fbfffffffffdffff9c9f9g134/eefffffdffdffffffff9ffdfffffdfeffffffdffdffdffdffdg10/df",
  "ffdfcdffdffdbg10/baffffbbf9fdfbfdfd9ff9g14/cfffffdg11/dg10/effffffeffffdfffdffcg23/eff",
  "fffffffb9fff9ffbff9fffffffc8fffffffcffffffbffff8g42/dffffcfffffafffffcfffffddffffag24/",
  "9g19/effeg50/effefffffeg163/dg12/dfffffffffdg11/dddfefdg21/eg11/eg20/dffffdfdfffdg12/d",
  "fffdfffefffffeeeffffffdg20/efffffefffdfdfdfffffffffdfcffffffffdffddg31/dcffdg364/dffff",
  "ffffdfbdg47/dfffff9ffffffffdffdffffbdg18/bfffbfbffffffdfffffbffffbfffafffffffdffffffff",
  "fbfdfffeg23/eg13/dg18/bffafbfffbfbfffbf9bffffbdfffffffeffbfcefffffdffdffffff9ffffdddff",
  "fdffefffffdffdg13/cdffffdcffdffdffdg17/dfdfff9bffff9fffffbddg11/ddeg14/ddg23/ddffffffe",
  "ffdddg10/cdg15/dg12/eg153/dg17/dg35/dg49/baffffcffbg27/eg10/dffffffefdffffffffdfedffeg",
  "17/9aefff9g24/bbfffcdb8fffdffdffffffffbffffdfffdfeffffffffcdffffffffdfcfffffffffdfdffd",
  "dffdffdg17/bbfffffffffcffddfeffeg10/eag13/bg36/affafffeeg21/bfeg16/efff"]

/-- Packed bitset 38 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask38 : Nat := sunMask% [
  "g13/eeg22/efefffefeffffcfffffdg10/ddg17/cg11/eeg15/dcg130/dfffffdfdg21/deg24/dg47/dfff",
  "deffffffefffffffffdd9ffffdg16/dfdg10/cg28/eg17/decg10/e9fffeg12/edfffefbg21/efffffeeg3",
  "4/efffffbg12/eg12/dffffbfffffdffffbbfffffdfffffdg46/bffbffffffffdg30/bdffffbfbfffefdfd",
  "ecffffffbbg15/bfbfffefffffefffffefdfffffffffcfdfbe9f9fffffffdfffffffffdfffffffdfefffff",
  "ffffbfefffff9f9g242/ddfdg15/dfffffffffdf9d9ffffdg16/dfffffffff9f9f9g25/ddfdg15/d9f9g13",
  "5/eaeg13/bfbg10/eeg19/eg14/efffffffbg11/eg10/bbffffbg10/9dfffffcf9g15/9f9ffffffffeffff",
  "ffffdffdffdfffcg25/dffffffffdg17/c8f9fffffcg10/dg23/dg24/cfffffag16/dbg38/efffffeefeg5",
  "0/effeg14/eeg28/eg125/dfffffffcfffdffag17/dffdfcg23/eeg23/ag22/dg10/eefffceefffeeeg28/",
  "eg70/deg10/effffffffdg17/dg29/eg14/effffffffdg272/effcffcfcfffdf8cg46/ecfffff8ffffffff",
  "cfffffff8cg14/dg19/eff9ffcfffffag17/9fffffeg23/effbg11/dg20/effffffffbff9g10/dfffdfeff",
  "ffceg15/9ffffffdffffffefffffdg29/dg22/dffffbfeffffcdffffddfdfdcdffffddg15/dddfdg20/ddf",
  "ffffffffdddfeffffffffcdffffeffcfffffffdg270/8adfffcffbg27/eefffffffffdffffffecg15/eg17",
  "/dfcfffdffffffag16/ed9ffffd99fffdg12/d9ffffdfffeffffffffcfffffffffdfcg15/dffffeddg27/e",
  "ff9ffeeeefbbffffffffbg17/bg15/eg15/baffag28/eg16/efff"]

/-- Packed bitset 39 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask39 : Nat := sunMask% [
  "fffffffefffffeg11/ccg10/efffffeffffffcfffffdg16/dg24/eg17/cffffecffffeefffdceg11/eg23/",
  "eg11/dfffffdffffddffffeg17/dg12/eg17/effffdg24/eg35/eg40/deg15/bdcg10/9g11/ceffffeefff",
  "bfdg28/cg17/9g10/bfefffbeg12/bfffffffcg11/9g35/dfffffefffffdg39/bfdfffdg11/dfffffdffff",
  "bfffffddg34/bffbffdfffffdg18/bg11/bfffffbfbfffeffffeeg19/9ffeaffffeefffffefffffefdffff",
  "fffffdfdffe9f9fffefdg20/bg11/eafffff9f9g122/cefffffffffbfefffffffffdeefffffeg10/eefffb",
  "g18/8g10/ddg16/9dbfffffffffbfbfffdceffffddfffffffff9fdf9fffffffdbdg29/dfffffffffdf9f9g",
  "25/99bg11/bfff9d9f9g134/eefffffdffffccfdfff8g10/effffff9fffffdfffffdffffddffffdffdffcf",
  "fdg15/bg11/bffffd9g16/9cf9fffdffff9dffffc8g10/effffffffdffdffffffcg34/9g17/c8f9fffffeg",
  "23/bg35/cfffffag11/dg44/efffffeffeg50/effefffffeg38/eg131/bffff99ffafffffff9bff9ffffff",
  "fddg10/bfffeg11/eg31/9g11/bg13/efeffeeffffeefeffffffffecffffeeg11/efffffefffffdfdfffff",
  "ffffdfcffffffffdffdg32/dcg10/aaffffbffbfffffffffef9g33/efeg14/eg29/eag250/effefbafffff",
  "9ffcg31/bfffeg17/9ffffffffcffdg25/beg14/efbeffffbeffbfffffffdcffdffdg32/dg11/cg19/bg17",
  "/beffbfffdfffffafff98cfffffdfff9acfff9faffffeffffffefffbfbg22/dcg33/beaffffc9ffffddfff",
  "feefffdddg15/dcg24/dfffffefffdddg10/cg16/dg12/eeg154/dg101/aaffff8g11/9fffffdeg11/eg10",
  "/dffffffeg16/eg17/9g11/eag16/afffff8dfffffdffffaff9ffffffffdfffffeffffffffcfffffffffdf",
  "cg14/cg35/eff9ffeefeg19/beefbg38/affafffeg21/bbg18/efff"]

/-- Packed bitset 40 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask40 : Nat := sunMask% [
  "fffffffcg17/ccg10/cfefffefeffffcg16/ddg17/eg11/eeg15/dcg130/dg78/eg28/dfeg27/9fbffffff",
  "fffdfffffeffffbfcg28/eg17/deeg10/ebg35/bdg41/cg15/bg11/eg17/bfdfffdffffbbg11/dffffbffb",
  "ffddg34/bffbffffffffdg36/bfbfffefdffecg18/b9g15/eg17/dffffe9f9g11/dg15/eg11/afffff9f9g",
  "122/dg65/9g11/dfffffbbbfffffffffdg12/bffffdfffffddfdg15/dfffdfff9g27/dfffffffffdd9f9g2",
  "5/ddg17/d9f9g141/dfffffdfdfbf9g15/bf9fffffdfffffdfffffdg17/bg23/bfffff9fffffdfdff99g11",
  "/dg11/9g10/effffffff8ffdffdfffcg34/dg17/c8f9fffffcg23/bg17/eg17/efffffag11/dfffffbg38/",
  "eg38/eg20/effeg15/efeg26/eg125/dffdffdg16/dffedffffffffdg14/eg10/eeg23/efffffffdg25/ef",
  "cffceg16/deeg16/eg13/dg11/cg11/dg32/deefffffffffaag19/9g33/efeg14/effffffeg11/eg11/ag2",
  "50/effcffcg44/ag10/eefffff9ffffffffcffdffffeag34/effbcg16/dcfafffdfbfffefeg23/eg35/eff",
  "ffffffbffbfffefeffffdfffffeg11/dfff9acfff9g13/efffbfdg57/bfeffffcdffffddffffccg21/dddg",
  "22/ddfffffefffdddfeffffffffcfffffeffefffffffddg12/eg136/dg59/dg59/aabg15/9fffffdg12/eg",
  "10/dffffffeg23/bg10/dfeg10/ag16/edbg10/dffffafb9g14/effefffffcg11/effbffbg14/eg29/aff9",
  "ffeeeeg19/beffbg15/efefffeg11/efeffaffag14/bfbbg10/eg16/eeff"]

/-- Packed bitset 41 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask41 : Nat := sunMask% [
  "fcfffffcg16/edcg10/ceefffefeffffcffffffdfffffffffddfffffffffefeffffdcfffffffffefeffffd",
  "fdfffffffffdcg125/eg35/efffffffffeg29/efefffffeg11/eg22/dddfffffffffdedffffdfffedccfff",
  "ffffffdfdfffeffffafcfffffffffeg17/eeeg15/edeffffdddffefeaffffeg12/dffffedg11/dg10/efff",
  "ffeg18/dffffeg11/efffffbdg10/efffffedg10/bffffdddffffbfffffddffffdffffbbfbff9ddg36/bff",
  "ffffffdg36/9fbffdedfffccfffffdfffffffffafb9bfffffffedefffffefefffffffffbbffefcfefaeefa",
  "fffffffedg17/deffffcfdffbfbffffd9fbg122/cfcg11/eg11/dfffffdfffffcfffefeg17/cfffcg11/cf",
  "ffff9fbfffffffffdg17/efffffddg17/dffffdf9bfbd99bffffdg16/dfffffffffbddfbg26/dffffffddf",
  "ffffffffd9fbg242/ecfeff99fffffefeg15/9fbffffffffeffefffffaffdbfffffcfeg20/8g11/deffffc",
  "cg10/88fbfffdfefffbffffeddefffdfffffbfbffbffbffefdffffffefffffafffffffffdfefffffafffff",
  "fffefffffb9dbg15/ddffffbg16/efffffeefeg19/eeefffffffefefefeg14/effefffffffffeffffeffeg",
  "14/eeg10/eg125/dfffffbfcfffdfdeffffffffbfcbff9fdfffdfdfffffeg17/eeg14/dffffffffag14/df",
  "dg16/ecefbcaafffeeeeffffffffdbdffffbbg10/eeefbfbffffff9g12/eg14/ea8eg14/dfdfffffafffde",
  "g10/a8g16/b9fbfffdg29/efeg14/eeffffa8fafffffffffeffffecfffffaffffaafbffddg17/dffffdfdf",
  "ffffffffdfdg22/dg22/ddg17/ddg135/efceffefdfffffceg28/effffffag10/eeffeffaffffffffeffff",
  "fffcag34/cffbffcg14/eff9fffffbffeffeg17/9fffffeffbg11/eg26/dfffffeg10/ddffbfc9fffcefff",
  "ffdfffabcfffbffbg10/efffbfdg29/cffffff9ffffffffedfffffccdffefeffffcdffffdfffffcfffffdg",
  "10/edfffffdg23/dffffefffffedffeffffffffcfffffcffeffffffffdg263/ceeeff8a9fffcffefffffff",
  "f9bdfffbbbbfffffffffeeeffffffffdf9fffffceg20/9bbfffffffffdeffffcedffffag10/eddffbe99ff",
  "ffddffffdg10/bfdbfeffdfffeffffffffag17/bfffffffffdffffedg21/afbffffadfbffeeeefbag16/af",
  "efbffbfbbfeefeffffefefbfefffffffffefefefaeeg47/efff"]

/-- Packed bitset 42 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask42 : Nat := sunMask% [
  "g37/cfffffefeffffcg16/ddg11/efffffcg11/eg16/dcg161/eg41/eg40/dddfffffffffdfdffffdg16/d",
  "fdffffffffbfcg28/eeg16/deg11/efffffeg12/dg34/eg35/efffffbg11/effffffdg10/bffffddfffffb",
  "fffffdfffffdg10/dddg45/dg36/bfbffffffffeg58/beg40/bfffffffffbg274/9bg31/bg38/dg12/bg24",
  "3/dffffbdfffffefeg15/9fbffffffffeffefffffafffffffffcfeg50/a8fbfffffeffffffffefdg18/bff",
  "efdg24/eg14/efffffffdbg16/dg21/efffffeefeg29/eg20/eg12/effffeffeg26/eg125/dfffffffcfff",
  "dffeg14/dfffffdfdfffffeg17/eeg23/ag33/ecfffceefffeeeg28/eg41/eg24/efffdeg143/dg65/dg18",
  "/dg135/effeffefdfffffceg46/eeg14/efffffffceg34/cffbffcg23/bg29/effbg38/dfffffeg10/dfff",
  "ffcffffceg15/bg13/efffbfdg29/cg22/dffffffeffffcdffffdfffffcfffffdg17/dg23/dg23/cfffffe",
  "ffeffffffffdg269/8adfffcg17/bbfbfffffffffeefffffffffdfffffffcg22/bg10/dfffffdfdffffag1",
  "0/efdfffedbffffddffffdg10/bfdbffffdg12/eg27/dffffeg29/affbffeeeefbag23/bfbbffeg12/eg11",
  "/efefbeg48/efff"]

/-- Packed bitset 43 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask43 : Nat := sunMask% [
  "g37/ceffffefeffffdg16/ddfffffffffefeffffdcfffffffffefeffffdg11/dcg161/efffffffffeg29/e",
  "feg40/ddg10/dffffffdg16/dg10/bfdg83/eg53/eg11/efffffbg11/eg17/bffffddg11/dfffffdg10/dd",
  "g46/dg36/bg10/eg28/eg29/bg11/eg24/effffbg281/bffbg328/dg11/eg17/9fbffffffffeffffffffbf",
  "ffffffffcg22/ag17/eeg10/a8g16/eg23/eg41/eg47/efffffeeg65/effffeg29/eg125/dfffffffefffd",
  "g17/dfffffdfffffffeg17/eg58/eefffceefffeeeg28/efffbffffffffbg28/ebg15/dfffffffafffdeg1",
  "43/dg41/dg22/dg155/efefffefffffffeg47/eg15/efffffffeg35/effbffeg23/bffeg20/bffffffffbg",
  "11/eg32/eg10/dfffffeffffceg29/efffbfdg29/cg34/cdffffdg11/dg41/dg23/cfffffeg11/dg269/8a",
  "ffffcg17/bbfbfffffffffeefffffffffdfffffffeg22/bg10/deffffeg17/efffffebbffffdg16/bffbg4",
  "5/dffffeg22/affffffadffffeeeffbag23/bfbbfeeg22/efeg57/"]

/-- Packed bitset 44 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask44 : Nat := sunMask% [
  "fffffffcg17/dcg10/cfefffefeffffcg16/ddg17/eg11/eg16/dcg209/eg34/ddg22/ddg10/dfdfffefff",
  "fbfcg28/eg18/eg12/bffffeg12/dg76/bg11/efffffeg11/bffffddg17/dffffbfffff9ddg45/dg36/bff",
  "ffdfffffcg16/bfffbffffffffdg28/beffbffffffffdg23/cffffbg132/cfeg29/dg11/eg17/cfffdg11/",
  "dfffffbfbg27/efffffddg17/dffffdfbbfbdd9bffffdg16/dg10/ddg46/d9g245/cfeffb9g23/9fbfffff",
  "fffeffefffffag11/eg20/ag17/eeg10/e8fffffffeg23/bfffffbffffdffffffeg17/efffffag17/bg38/",
  "eg38/eg20/effeg32/eeg10/eg125/dfffffffdg17/efffffffffdfdg23/eeg23/eg14/dg18/effffcg17/",
  "dg18/eg58/dg11/deg10/a9g17/dfbg35/eg14/efffffeefefffffffffeffffeeg16/ddg17/dffffdg13/d",
  "g201/efffffefdg35/effffffbg10/efffeffbffffffffefffffffebg34/effbg20/bfffffbfffffeg23/e",
  "ffbg55/dfffffdbg10/dfffbbcfffbffbg10/efffbfdg36/bg27/cdffffdfffffcg17/dg29/dg11/dffeff",
  "ffffffcfffffeffeg278/abbg15/9fffffbbbbfffffffffeg10/dfdfffffcg22/bbg15/eg17/edffffedbg",
  "10/dg10/bfdbg17/ag17/bg14/eg29/adffffeeeefbag16/bfffbffbfbbffefeffffefeg17/efbeg48/eff",
  "f"]

/-- Packed bitset 45 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask45 : Nat := sunMask% [
  "fdfffffdg17/dcg10/dg12/cg16/ddg11/efffffeg11/eg16/dcg125/eg77/eg40/ddg22/dcefffffffffd",
  "g10/bfcg28/eeg17/efffffdffffffaffffeg83/efffffbg11/efffffeg11/bffffddg17/dffffbbffff9d",
  "g46/dg36/bffffdfffffeg16/bg12/dg26/efbg12/dg23/cffffbg132/cfeg59/efffdg11/cfffffbfbg59",
  "/bfffffbbg327/cffffbg24/9fbg17/ag11/eg20/ag12/effffecg10/e8g11/bg17/bffffbfffffeg41/ef",
  "ffffbbg40/eg29/eg29/eg12/eg34/eg125/dg25/efffffffffdg25/eeg23/eg33/eefffcg95/dg11/deg1",
  "1/dg17/dg37/eg15/efffffefefffffffffefffffeg16/ddg17/dffffdg215/efefffeg44/bg10/efffeg1",
  "1/efffffffebg34/effbg20/bfffffbg29/effbg44/eg10/dfffbfdbg10/dfffbbcg21/bfdg29/effffffb",
  "g27/cdg364/dg23/9bffffbbfbg20/dfffffffeeg21/bg16/eeg16/edffffefbg21/bffbg17/ag32/eg29/",
  "edffffeeeffbag16/bffffffbfbbffeg26/efbeg52/"]

/-- Packed bitset 46 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask46 : Nat := sunMask% [
  "fcfccfccffcfeeeeefdcfffffccedfcccccfccfccfccceffcecccffeffefffffffccdfcfcccccfeeeg10/e",
  "eeefefeeffceffefeeeefffcccdffcc88fcccdcf88a88f989fffaaabffffffffccfccg14/ccdcg13/dcccf",
  "fccffdffaaaafdccccf99b9ffaaffaffbaefff8889fffc88f89898f89a89f999fffffffff8bf88fcffccf8",
  "9ffafcfccffffefffffffffcdddefcfcccfcdefdfafaaaf9d99bf89a8ff898f9fbbaefff9889ff9d9df99d",
  "9ffa8c8cf9affffc8cafff8f8cfccfccf8acaefcacacffeefeg14/cfccfccefdfaaeaef98c8cf8fe8fffff",
  "fffaaeafff8c8fffffeafff898fffa8ffff9fffff8a9fff888ffffccffffaag21/998fffcccfffefffffaa",
  "afffc88fffa8ffff8fafffaaffffaf9ffdddfffdddffdfddffdfdfffffffffddddffffffffdddfffdfdfff",
  "ffddffffffffddfdffddffffddg10/ddfdffddfdffdddg16/8e98fcccfcf888b8f989fff888b9f88898fcc",
  "ffcf88abefcecdcffccdcfffffff88998fccedcfcdffdfaaabffd8898f88a9ff888f8faaabfffa899ff8f8",
  "8fa8d98fb9d99fb9dfffa8ea9fa9c88feffcefa8dfaffffffffccdcfffffffa8d98feccccfecefdfaaeaaf",
  "b8d88fffffffe8cf8faaeafffbefbff8e88f88ff9f88a8ff98ffff8aaa9f88a88fddfddf88aaaf8aa88ffe",
  "fdcfffffff88b98fcceccfccffdfbbbbbfd8a88f88afffcfefcfaaaafff8a8bff9d99f9f9f9f99999f999f",
  "ff999b9fffffffddfddf9b9bbffffffffdddffffffffd9999fdddddg19/99b9ff9b9fdfbbbbfff9999ffee",
  "fcfccefcfecefcffeg10/cfefefccffffccefefdfffdg13/ccffefdcefcfccefdfeeefefdcefcfccffffce",
  "efcfeeeg10/8c8cfe889cfa888efb89fffa88adfaf8ccfecfcefb99bffbb9ffffccfcfffffffe899cfeccc",
  "cfecefdfeaabefbf89ffaeaaffff9fdfbbbbfff888fffaca8f999b9f8a8a8f989g10/88e8fffffffa8faaf",
  "8afa8ffcefcfffffff8a9b8fccfecfffffffaafabfb88b8f88aaffa98f8ffffffffc8a9ff8cf8ffaabafea",
  "abffd89fffc88f9fc8f98fccfdcfc88bafcaf98ffccdcfffffffef998fccedffccefdffbbbbfdc898fc8a9",
  "ffe88f8feafffff889bffcfccfcccdefcccdcfdcdfffffffffcfcecfccfccfccdeefdfdddffccdcfffffff",
  "feffefdccfcffcefdg13/ddfdffcccfcfeeeffffcccfff8c8ffffffff888c8f989fff8f9a9fccfccffcfcc",
  "f88aaaf8a88fffccdffffffff89f99fdddddfccefdfaaaaaf98888f88acfff89f8faaaafffffffffdfccfc",
  "dfdcfddfcefddffffcdfedfffffffcdfdcfefffefcffcefffffefffffffcfffcg13/effeeffffeefcffcff",
  "cdffcg10/edffccdcffccfcfeccccffcdffffccedffecccfeffccfecceefeeeeeffccfcfffffffefddcfff",
  "ffffecefdffffffffdeccfececffffdfdffffffffcccffffffff88898f88888f989fff988a9g13/ccceef8",
  "a8a9ffcfddg13/cccccfeeefffaaaaaf98888f88a8ffaaefffaaaafffaaabff8df8f8f998fc8b98f989fff",
  "88fb9ffa9b8fcffdcfccdfefabbbaffcddcfffffffccfdcfffddcfdfffdfaafbaf98998fffffff899f8faa",
  "bffff8f99ff8cf8fffffff8af88fbabfff888a9f8f888fdcfcff888aaffffffffcddcfffffffff998fccdc",
  "cfccefdfffffffbaaaafffffff888f8ffffffff9999ffcc88fac898f9d9bdfbc9fff9d9f9fcca88fccffcf",
  "8d8aaf8ec88ffccdcfffffff8c9f8fcffccfccffdfaeaaafbfefaf8ca8ffcc8fffeeeefffd8f9ffef89f8c",
  "f99f8cf99f9cffff8cfa9f8cf89ffcfcdffffffffefeg14/8cfd9fcffcdfccffdfffffff9cf99f8cf8ff8f",
  "ff9ffffafffcf89ffcc99f8f8b9f88899f9f9fff9a8fdf888b9fffffffaaebbf8a899g13/aebbbfcccddfd",
  "defdfaaebbf98899f88f9ff888f9faeabfff8999ffdcccfcccfffccdfcffcffffccfedfcccccfffffffddc",
  "eefeefeeffccdcfffffffcddfefccefffccefffeeeeefdccfcfddfdffcccfcffeeeffffeefffccccfcecdc",
  "feeefffdddfffcccfdfcccccfdcfcefcccfefcfcccffccdcfffffffecfdcfcccccfffffffeefeefdccccff",
  "cefffcccfcffeeffffddddffdf9ff8df98f8dc88f9ddfff8dce9fffffffcffecf9dceff8fc88fffcdcffff",
  "fff8dd9ffcdcccfedefdfffffffbfeaaf9ff9ffafefafefeffffdcd9ff8caffc8a9ffc8f8fffabfffc88af",
  "fc888ffedfcffd88affea88fffccdg14/cfdcffccefffffaaffd88fffc8f8ffe88ffffbaafffaaafff8c88",
  "ff8c98ff8d89ff9dffff8ea9ffffffffcffcff8caaffac88ffccdfffffffff8d9affeeeeffceffffaeafff",
  "8c88fffe8ffffefaffafafffac89ffeeccf8aa98fffffff9abfff8efa9f8aa88fcefccf8eaaaf8aa88ffee",
  "dcfffffff8fbf8fcfeccfffffffaaaaafdaa88f9af8ff8aaf8ffffffffaa8bf"]

/-- Packed bitset 47 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask47 : Nat := sunMask% [
  "fcfccfccffcfeeeeefdcdffffccedfcccccfccfccfccceffcecccffeffefffffffccdfcfcccccfeeeg10/e",
  "eeefefeeffccdfcfeeeefffcccdff8c88fcccdcf88888f989fffaaabffffffffccfccg14/ccdcg13/ccccf",
  "fccffdffaaaafdccccf99b9ffaaffaffbaafff8889fffc88f89898f89889f999fffffffff89f88fcdfccf8",
  "9ffafcfccffffefffffffffcdddcfcfcccfcdefdfafaaaf99999f89a8ff898f9fabaafff9889ff9d9df99d",
  "9df88c8cf98dfff88cadff8f8cfccfccf88caef8ac8cffeefeg14/cfccfccefdfaaeaef98c8cf8fe8fffff",
  "fffaaeafff8c8dffffaafff898fff88ffff9fffff8a9fff888ffffccffffaag21/998fffcccfffefffffaa",
  "afff888fffa8ffff8f8fffaaffff8f9ffdddffddddffdfddffdfdfffffffffddddffffffffdddfffdfddff",
  "fdddffffffffddfdffdddfffddg10/ddddffddfdffdddg16/8c98fcccfcf88898f989fff888b9f88898fcc",
  "ffcf888bafcecdcffccdcfffffff88998fcccdcfcdffdfaaabff98898f88a9ff888f8faaabfff8899ff8f8",
  "8fa8d98fb9d99fb8dfffa8ca9fa8c88feffccfa8dfaffffffffccdcfffffffa8d98feccccfecefdfaaeaaf",
  "b8d88fffffffa8cf8faaeafffbefbff8e88f88ff9f88a8ff98ffff88aa9f88a88fddfddf88aaaf8aa88ffc",
  "fdcfffffff88b98fcceccfccffdfbbbbbf98a88f88afffcfefcfaaaafff8a89ff9d99f9f9f9f99999f999f",
  "ff999b9fffffffddfddf999bbffffffffdddffffffff99999fdddddg19/99b9ff999f9fbbbbfff9999ffce",
  "fcfccefcfccefcffeg10/cfefcfccffffccefefdfffdg13/ccffcfccefcfccefdfeeefefdcefcfccffffcc",
  "efcfeeeg10/8c8cfa889cfa888cfb89fffa88adfaf88cfecfccfb99bffbb9fdffccfcfffffffa899cfeccc",
  "cfecefdfaaabefbf89ffaaaaffbf9fdfbbbbfff888dff8ca8f999b9f888a8f989g10/88a8fffffff88faaf",
  "8afa8ffccfcfffffff889b8fccfecfffffffaafabf988b8f88aaff898f8ffffffff88a9ff8cf8feaabafea",
  "abffd89fffc88f9fc8f98fccfdcfc88bafcaf98ffccdcfffffffcf998fcccdffccefdffbbbbfd8898fc8a9",
  "ffc88f8feafffff8899ffcfccfcccdcfcccdcfdcdfffffffffcfcccfccfccfccdeefdfdddffccdcfffffff",
  "eeffefcccfcffcefdg13/ddfdffcccfcfeeeffffcccdff8c8ffffffff88888f989fff8f9a9fccfccffcfcc",
  "f888aaf8a88fffccdffffffff88f99fdddddfccefdfaaaaaf98888f88a8fff89f8faaaafffffffffdfccfc",
  "dfdcfcdfccfddffffcdfedfffffffcdfdcfefffefcffccfffffefffffffcffdcfffffffefffffeffeeffff",
  "eefcffcffcdffcg10/cdffccdcfeccdcfeccccffcdffffccedffccccfeffccfecceefeeeeeffccdcffffff",
  "fefddcfffffffecefdffffffffdcccfececfffddfdffffffffcccdfffffff88898f88888f989fff888a9g1",
  "3/ccceef8a889ffcfddg13/cccccfeeefffaaaaaf98888f88a8ffaaafffaaaafffaaabff8df8f8f998f889",
  "98f989fff88fb9ff8998fcffdcfccdfefaabbaffcddcfffffffccfdcfffddcfcfffdfaafbaf98998ffffff",
  "f899f8faabffff8f99ff8cf8fffffff88f88fbabfff888a9f8f888fccfcff888aaffffffffcddcffffffff",
  "f998fccdccfccefdfffffffbaaaafffffff888f8ffffffff9999ffcc88f8c898f9d999f9c9fff9d9f9f8c8",
  "88fccffcf8c8aaf8e888ffccdcfffffff8c9f8fcffccfccffdfaeaaafbfafaf8ca8ff8c8fffeeeefffd8f9",
  "ffcf89f8cf99f8cf99f9cffff8cfa9f8cf89ffcfcdffffffffefeg14/8cf99fcffcdfccffdfffffff9cf99",
  "f8cf8ff8fff9ffffafffcf89ff8c99f8f899f88899f9f9fff888b9f88899fffffffaaabbf8a899g13/aabb",
  "bfcccddfcdefdfaaabbf98899f88f9ff888f9faaabfff8999ffccccfcccfdfccdfcfdcdfffccfedfcccccf",
  "ffffffccceefeefeeffccdcfffffffcddfcfcccfffccefffeeeeefdccfcfddfdffcccfcffeeeffffeefffc",
  "cccfcccdcfeeefffdcdfffcccfdfcccccfccfccfcccfefcecccffccdcfffffffccfdcfcccccfffffffeefe",
  "efdccccffcefffcccfcfeeeffffddddffdf9ff8df98f8dc88f9ddfff8dca9fffffffcdfccf8dcabf8fc88f",
  "ffcdcfffffff8dd9ffcdcccfcdefdfffffffbfeaaf9ff9ffafefafefeffffdc99ff8c8ffc889ffc8f8fffa",
  "bfffc88affc888ffccfcffc88affca88fffccdg14/cfdcffccefffefaaffd88fffc8f8ffc88ffffbaafffa",
  "aafff8c88ff8c98ff8d89ff8dffff8ca9ffffffffcffcff8caaffac88ffccdfffffffff8d98ffeeeeffcef",
  "dffaeafff8c88fffe8ffffefaffafafff8c89ffeeccf8aa98fffffff9abfff8afa9f8aa88fcefccf8aaaaf",
  "8aa88ffeedcfffffff8fbf8fcfeccfffffffaaaaaf9aa88f8af8ff8aaf8ffffffffaa89f"]

/-- Packed bitset 48 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask48 : Nat := sunMask% [
  "fcffffdcfffffeeg10/ccfffffffffdcffffdcffffffcg15/dddffffdg24/eg17/cffffccfefdccfdfdcef",
  "cfdfdffffeeg29/dfdg14/ccffffeg30/eg15/ddffdffdg16/dfffdfdfffdfddg22/ddffffffffdfddffdg",
  "32/dfffffbffffdddfffb9cfcfffffffd9g10/dcffff9aefffffdg22/cffcffcffdg15/efffffffffbbeff",
  "ffag12/dfdfffffffffdfffffff9fffdfdg33/9f8fffdfcg21/bg11/bfffffff9ffffffffddfffffdfffff",
  "dg10/ddg10/dffffffdfffffdg16/dfffffdg41/ceffffccfdffaafbfffbfffffdf9ffeafbffcffdffaaff",
  "fffefdffddfdffffffff89f9ffeefdffdg17/bg11/aaffffaefbg11/dfffffffffdg11/dfdg21/dfdfffff",
  "ffffdfdfffdfdfffffdg38/8efffffffffbeafff9fffffdeefffffefffffffffbeafffbfag16/cbfffffff",
  "ffdcg16/bbafffffffffbaaffffceffffddfbfffffff9fdf9f9f9fffdbdfffffffffddffff9bbg10/ddfff",
  "ffffffd99f9ffddfdg19/bbbg10/bbffffddffffeffffdcefffffefcg13/dfefefdeg14/dg13/dcffefffe",
  "fcfdcffdg38/affeffffffffaafefbf9fffb8cfdfff8fcffdffffb9bfffbf9fffffdg10/cdfeffcefcffcf",
  "fdg13/bfafffffffffbbbffff9dfffffcfeffddfdf9a8f8f9fdg10/c8f9fffffffbaffbfbfff8ffdffdfff",
  "fffffaffaffcffcg19/bbg17/ccf9fffffag23/bfffffbfffffdfffffbfffff8g17/ag11/dg35/bfffffff",
  "fcffffdccfcfdfdg15/dcffdfdcg11/ddfdffffffffeffeffccfcg38/cg125/dffffddffdfddffefdg17/d",
  "dffdg11/eg17/dg51/efeffccfdffeefeffffffffdcffffeefeffffffffdefffffefffffdfdfffffffffdf",
  "cffffffffcffdg15/eg16/ccfffffffffdccfdfbbbfbfbfbfff9ccf9g67/bbbg10/aaffffaefbff9dg10/8",
  "ffffbfdfffbbfffffedg10/cffffbg25/dg33/bag12/dfbfffffffdfff9fffbfffdfdf9fdf8fdfdfffffdf",
  "afbfffffffffdfdfffffffffbfbfffdfdfdfffdg38/effaffcffdffdffdfbg12/effafdeffdf9dffffbfff",
  "8ffdffdfffffffdcff8fffffffdcffdg26/effffffffbffeffbfdcffdfdcffdf9fffff9cffdffffffffeff",
  "dg35/dffeg16/bg18/effbfffdfffdfcfffd8cfffdf9fffdacfffdcag11/efffffag16/ebffffccffffdg1",
  "7/bg11/eaffff8dffffdcfffdcefffdddg15/dccfcfffffffddg12/dfdfffffffdddfeffffffffcg29/eeg",
  "136/dg17/dg41/dg11/dg41/9fffffdfffff8ffffffbffff9fffffdaffffdfffff8ag10/dg41/bg11/bag1",
  "1/cffffeffdff8dfffffdffffaef9ffffffffdffdff8ffbfffcf8g14/8dfafffffeffcg18/eg10/afffffa",
  "cf9ffeefeg13/bfbfffbeffbffffffffeffffbfafbfbfbfbg15/bfafffefeg19/bbg17/aefbf"]

/-- Packed bitset 49 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask49 : Nat := sunMask% [
  "fffffffcg17/ccfffffffffdcfffffeffffffcg16/ddffffdg24/eg17/cffffecfeffcg12/dfffffeg46/d",
  "dg52/dg59/dg47/dg28/d9g10/ddfffffeffffffdg28/eg18/eg11/eg37/dg41/cfffffcg63/dg10/ddg40",
  "/dfffffdg41/ceffffcdg19/9ffffffffcffffffeg22/c9f9fffefdffdg30/bg130/ceg41/eg22/dg11/dg",
  "29/bfffffeeffffddg17/dfffdbdfffffffffdg19/dg10/99fdffddfdg38/ddffffefffffcg29/eg14/dg1",
  "4/cffefffffdffcffdg63/dfdfff9g15/bf9fffffdg11/dfffffffdg31/bfbfffffdfffffcfeffddg11/dg",
  "10/d9g10/effffffff8ffdffdg14/dffdg38/ccfffffffeg23/bg41/ag11/dg44/eg29/efffffeg23/effe",
  "fffefeg38/eg125/dfffffdg28/ddg84/efeffcg17/dg18/eg13/dg11/cffffffffeffdg15/eg16/deg10/",
  "eg20/9g80/baffffeeffffddg17/dfffbbg22/bg60/bg12/dg23/df9fffdg25/dg15/dfdfffffdg38/effe",
  "ffcg28/dg11/bfffeg14/cff9ffffffffcffdg44/cg16/dcg11/eg77/effffffdfffffdg11/dfffdacffff",
  "fbg11/efffffag22/dcg35/effffcdffffdcffffcg23/ddg23/dg10/ddfeffffffffcg30/eg136/dg59/dg",
  "11/dg65/9ffffffbg11/eg10/dg53/bag11/dffffeg12/dg16/dfffffeffffffdf8g14/affaffffffffdg2",
  "9/bfffffedffffeefeg19/beffbffffffffeffffffefffbg21/afffefeg39/efff"]

/-- Packed bitset 50 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask50 : Nat := sunMask% [
  "fcfdfffcg10/ddfffffdcfffffffffdcffffeefeffdecffffeg11/cdfffedccffffeg15/efeffffeg11/dc",
  "dffffdffffdfdffffffffbd9g51/ddddfffdfffffbbbbg33/ecdffdg10/bg20/cdfefffffdg18/dffefffe",
  "cffffefffffaag10/efff89afffbffffffbfafffddddg13/dfffffc9ceffffffffddfddfeefeefcacffffe",
  "efeg14/dfccffeeffffbefefffffffefeg12/bffffeg11/ddg10/9ffffffedfffdfdffffefffffeg22/ddb",
  "fffccdfffefffffbebfffffffffefffffag11/bffffdddg16/dg10/ddg40/dfffffdg41/cedcg13/bcffff",
  "8f8b9fffffffdcffdfeeefeffffffffccdfffffffffcdd8fdfedcffdffdffaabg10/efff88efffbffffffb",
  "bbfffffeeg41/eg23/efffeeefffffffffeeeg13/efefffeg12/cecfffcg11/cg11/dfffffdfdffffeeg21",
  "/df9ffffecfffcfffffbfbg16/eg10/eeefffddddg14/d9fffffdbdg10/dg16/ddfffffffffdd9ffdddddg",
  "25/dg12/d9ffffeffcffcg11/eg17/eg14/dg14/effeffdffcffcffdfffffeg14/eg138/cfcfffdg10/e9g",
  "10/b9f9ffffffffefeeffaff8fffffdg17/cffffffffafabfffffffffeffffbag10/e8fffffefcg13/dcbf",
  "fffbafbff9ff9ffcfddfffefefdaffaffcefcg11/afdfedfffcefdffbbfbg14/cag10/aag10/cfdfffffff",
  "fdcdg11/dfffdcfedfeefeefdfdfdffdcdcffffffffeffeffdcfcfffeg21/cceg10/efeg123/dfddffdfdg",
  "26/ddfddfefffffeg38/effffffffefffffcdg19/ddffdg11/dfffffdg29/dffdg10/ddg11/dg32/dfdfff",
  "ffffffedg11/bfffd99f9g26/cffdg20/eeffffeafafffffffefeffffbefffeffffffeaffffddg15/9ddff",
  "f99fbfffbffffdg11/bg20/dfffffdfffffffffbfbg27/bfdffffcfdg15/bfffff9b9fff9fdffffcg17/dd",
  "fffffffffd9bfffdcdfffeg35/99fffffddffefdfffffffffeffff9fff9fffffffdeffdffffeff8eff9fff",
  "fddffffffffeff9ffffffffeffdffffebg14/effffeg12/efcg14/9dffffcffbfffffffffefcfffffffffe",
  "g22/cffdfffcg16/efffff8g12/cfcffffdddfffdfffffffffdf9fffdb8ffffbbfbfffffffefefffcb8f9g",
  "19/cdcddfffefdffffbbfffffffefffffe8ag10/c99fffddfdffcdg10/cffffcdfedg26/cddfffffffffdd",
  "fefcdeffffceffffeeeeg27/eeg148/eg29/eg12/bffffefffffeg23/eg16/dg17/ebffff9bbfffbbg11/e",
  "efffabffffcedg17/cg10/aag15/aeg10/bbbfffeccdffefdg10/dg19/dffeeeeffacf8g14/efbafffeeef",
  "ffeffffeeeg10/eg16/ec8fffeeeeffefdffffffff9ebfff8fff9fbbbfbfdefeffefeeeffffffffeedcg15",
  "/eccg10/aag14/eg13/dff"]

/-- Packed bitset 51 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask51 : Nat := sunMask% [
  "fcfffffcg17/dcg10/cfffffeffffffcg16/ddg29/eg16/dcfffffdffffdg12/dg58/dg126/eg11/eg22/d",
  "dg22/ddg10/dfffffeffffffcg28/effffffeg11/eg17/eg31/dfffffdg51/bg11/eg23/dg17/dg10/ddg4",
  "6/dg41/ceg25/9ffffffffcfffffeeg22/effbffffffffdffdg158/cg65/dg11/cfffffbg29/efffffddg1",
  "7/dfffffffdg27/dg10/ddg46/ddffffefffffcg29/eg14/dg14/effeffffffffcffdfffffeg153/cfffff",
  "dg11/dg11/9f9ffffffffeffefffff8fffffdg26/bffbg26/ecg31/bfffffbffeffffffffefffffafffffd",
  "g11/affffffffeffdfffffbg38/eg29/efffffeffeg20/effeg44/eg125/dg35/dg89/dg17/dg32/dg11/d",
  "g11/dg32/dg11/edg17/df9g56/eag28/eeffffddg17/dfffb9fffffbg16/bg36/bg36/cg23/dfffffdg35",
  "/dg58/eg40/bfff9fffffdffffffffeff9ffffffffeffdfffffbg68/eg77/effffffdfffffdg11/dffffbc",
  "fffffbg11/efffff8g64/cdffffddffffcdg16/dffdg26/ddg10/ddfeffffffffcfffffeefeg272/dg23/9",
  "fffffbbg11/eg10/dg30/ag34/ecffffeg12/dg22/eefefffdf8g17/bg14/eeg11/eg16/ecffffeeg21/bf",
  "ffbffffffffeffffffefeg41/bg31/"]

/-- Packed bitset 52 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask52 : Nat := sunMask% [
  "g26/cg23/cg17/dg11/eg35/cdg202/efffffeg58/dcefffffffffdg11/acg28/eeg17/eg12/bg17/dg70/",
  "efffffbeg10/efffffag11/bg23/dg10/ddg46/dg64/bfffbffffffffdg32/bffffffffdg22/bcffffbg13",
  "8/cg11/cg11/dg35/dg11/cfffffbfbg27/efeg21/dfffffffbg11/dg16/ddg10/dg46/d9g10/dg71/dg19",
  "2/9fbg17/ag32/affbfffffffffeffffbag10/e8g22/effffffbffffbfffffefdfffffffffag29/efffffb",
  "bg17/bg22/eg11/eg17/efeg40/eg34/efeg131/dg27/dfdg63/dg23/dg107/dfdfffffffffedg16/99fbg",
  "50/eeffffeafag26/eag21/bddffff9fbfffbg16/bg36/bfbg27/bfdg28/dfffffdffffffeg40/eg46/efd",
  "fffffffffeg29/effbffffdg12/bffffffffefffffffebg49/bffffffffbg11/eg62/bg14/cg27/bag22/b",
  "ag29/effffffbg27/ebbg381/effffffbg22/ebg35/aag15/eeg22/eg12/dg28/affeg17/bg14/eeeg27/e",
  "c8g20/beffffbfffbfbbffbffefeg17/dg59/dff"]

/-- Packed bitset 53 in the quad geo6r04neg z certificate. -/
noncomputable def certificateQuadGeo6R04NegZMask53 : Nat := sunMask% [
  "g18/dfffffffdg21/dfcg17/dg11/eg46/dg11/d9g117/bg61/eg17/efffffffffbg36/ddg10/dffdfffff",
  "ffdedg28/eeg15/efeg29/dg23/dfdg33/dg11/eg17/eg41/dg10/ddg46/dg64/afafdffffffffdg17/dcg",
  "13/bffffffffdffdg25/bg138/cg11/cg11/dg35/dg11/cg35/eg23/dbfffffdg29/dg58/ddg10/dg44/dg",
  "26/dffdg165/dg10/e9g28/aff9fffffdg57/cg22/cbffffbbffff9ff9ffcffdffffffffaffbffcg14/bg5",
  "6/cg10/dcdg11/dffffcffdg14/dcfdg21/eg34/eg161/dffdg86/dg47/dg14/dg11/dg32/dg11/eg12/bf",
  "fffd9fdg26/eg24/eg34/eeg21/bdffffbbfffffbg16/bg97/dfdfffdfdg23/dg21/eg35/dg22/eg17/eff",
  "dfffffff9effffffffdg11/9g11/dg25/eg29/bfffffeg12/eg11/eg29/dg16/eg18/eg12/dg11/9ffffb8",
  "ffffbbg17/cfdg27/eg15/eg18/cdg299/eg23/eg58/ebfffffbg22/ebffffeg84/dg19/dfffffffffcfdg",
  "17/bfffffffffeg35/cg21/beffffag12/eg82/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R04NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R04NegZMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo6R04NegZMask2
private noncomputable def m2 : Nat := certificateQuadGeo6R04NegZMask3
private noncomputable def m3 : Nat := certificateQuadGeo6R04NegZMask4
private noncomputable def m4 : Nat := certificateQuadGeo6R04NegZMask5
private noncomputable def m5 : Nat := certificateQuadGeo6R04NegZMask6
private noncomputable def m6 : Nat := certificateQuadGeo6R04NegZMask7
private noncomputable def m7 : Nat := certificateQuadGeo6R04NegZMask8
private noncomputable def m8 : Nat := certificateQuadGeo6R04NegZMask9
private noncomputable def m9 : Nat := certificateQuadGeo6R04NegZMask10
private noncomputable def m10 : Nat := certificateQuadGeo6R04NegZMask11
private noncomputable def m11 : Nat := certificateQuadGeo6R04NegZMask12
private noncomputable def m12 : Nat := certificateQuadGeo6R04NegZMask13
private noncomputable def m13 : Nat := certificateQuadGeo6R04NegZMask14
private noncomputable def m14 : Nat := certificateQuadGeo6R04NegZMask15
private noncomputable def m15 : Nat := certificateQuadGeo6R04NegZMask16
private noncomputable def m16 : Nat := certificateQuadGeo6R04NegZMask17
private noncomputable def m17 : Nat := certificateQuadGeo6R04NegZMask18
private noncomputable def m17c0 : Nat := certificateQuadGeo6R04NegZMask19
private noncomputable def m18 : Nat := certificateQuadGeo6R04NegZMask20
private noncomputable def m19 : Nat := certificateQuadGeo6R04NegZMask21
private noncomputable def m20 : Nat := certificateQuadGeo6R04NegZMask22
private noncomputable def m21 : Nat := certificateQuadGeo6R04NegZMask23
private noncomputable def m22 : Nat := certificateQuadGeo6R04NegZMask24
private noncomputable def m22c0 : Nat := certificateQuadGeo6R04NegZMask25
private noncomputable def m23 : Nat := certificateQuadGeo6R04NegZMask26
private noncomputable def m24 : Nat := certificateQuadGeo6R04NegZMask27
private noncomputable def m25 : Nat := certificateQuadGeo6R04NegZMask28
private noncomputable def m26 : Nat := certificateQuadGeo6R04NegZMask29
private noncomputable def m27 : Nat := certificateQuadGeo6R04NegZMask30
private noncomputable def m28 : Nat := certificateQuadGeo6R04NegZMask31
private noncomputable def m29 : Nat := certificateQuadGeo6R04NegZMask32
private noncomputable def m30 : Nat := certificateQuadGeo6R04NegZMask33
private noncomputable def m31 : Nat := certificateQuadGeo6R04NegZMask34
private noncomputable def m32 : Nat := certificateQuadGeo6R04NegZMask35
private noncomputable def m33 : Nat := certificateQuadGeo6R04NegZMask36
private noncomputable def m34 : Nat := certificateQuadGeo6R04NegZMask37
private noncomputable def m35 : Nat := certificateQuadGeo6R04NegZMask38
private noncomputable def m36 : Nat := certificateQuadGeo6R04NegZMask39
private noncomputable def m37 : Nat := certificateQuadGeo6R04NegZMask40
private noncomputable def m38 : Nat := certificateQuadGeo6R04NegZMask41
private noncomputable def m39 : Nat := certificateQuadGeo6R04NegZMask42
private noncomputable def m40 : Nat := certificateQuadGeo6R04NegZMask43
private noncomputable def m41 : Nat := certificateQuadGeo6R04NegZMask44
private noncomputable def m42 : Nat := certificateQuadGeo6R04NegZMask45
private noncomputable def m43 : Nat := (sunMask% ["g3600/"])
private noncomputable def m44 : Nat := certificateQuadGeo6R04NegZMask46
private noncomputable def m44c0 : Nat := certificateQuadGeo6R04NegZMask47
private noncomputable def m45 : Nat := certificateQuadGeo6R04NegZMask48
private noncomputable def m46 : Nat := (sunMask% ["g3600/"])
private noncomputable def m47 : Nat := certificateQuadGeo6R04NegZMask49
private noncomputable def m48 : Nat := (sunMask% ["g3600/"])
private noncomputable def m49 : Nat := (sunMask% ["g3600/"])
private noncomputable def m50 : Nat := certificateQuadGeo6R04NegZMask50
private noncomputable def m51 : Nat := certificateQuadGeo6R04NegZMask51
private noncomputable def m52 : Nat := certificateQuadGeo6R04NegZMask52
private noncomputable def m53 : Nat := (sunMask% ["g3600/"])
private noncomputable def m54 : Nat := certificateQuadGeo6R04NegZMask53
private noncomputable def m55 : Nat := (sunMask% ["g3600/"])
private noncomputable def m56 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [80199, 235629, 40275, 40771, 22436, 155146, 91384, 40847, 169962, 91352, 33531, 129379, 48235,
    119947, 63183, 127234, 235656, 219451, 232484, 103769, 9290, 22507, 9417, 9472, 22606, 83105,
    100687, 261603, 55041, 86261, 22610, 85426, 33834, 40955, 35353, 31084, 63337, 37655, 28345,
    163395, 83230, 82206, 173112, 214938, 214429, 86292, 164394, 31201, 230842, 301651, 184818,
    230624, 170015, 114068, 9692, 40317, 99579, 55168, 55266, 85337, 206922, 151950, 63856,
    287226, 318456, 252606, 76007, 481, 1404, 225842, 83736, 23915, 49888, 91905, 1279, 1091,
    200888, 83307, 260728, 55819, 173184, 100248, 10622, 265803, 56204, 1220, 80791, 188671,
    89342, 1260, 63794, 37953, 117998, 76816, 10881, 76413, 164198, 173234, 219688, 64132, 164489,
    76070, 40338, 31456, 33880, 265263, 109712, 75902, 104448, 63963, 175458, 1081, 109646,
    129468, 89409, 146819, 213705, 23157, 83461, 83479, 10365, 151958, 91665, 22844, 51070, 34293,
    164526, 184862, 1052, 170303, 1470, 10380, 120226, 76656, 38463, 23885, 1298, 23146, 76172,
    197427, 249268, 246990, 206082, 55905, 41404, 1521, 236601, 131680, 241269, 243262, 196983,
    309553, 105011, 78013, 215413, 1833, 133698, 136654, 130311, 65299, 266343, 83507, 302574,
    137719, 226200, 215535, 98719, 206365, 29067, 11937, 39005, 348187, 315120, 127529, 81342,
    101244, 43267, 65595, 258648, 65612, 65035, 98637, 173694, 35870, 111261, 3269, 161272, 89716,
    170421, 1737, 98800, 226271, 188879, 112266, 238033, 279807, 236563, 242262, 35934, 127725,
    293949, 144262, 131819, 34390, 166101, 176484, 43167, 232041, 173428, 163493, 65993, 215509,
    197410, 247150, 39293, 232025, 131185, 24493, 278835, 127813, 42336, 25348, 53151, 235791,
    143310, 41769, 12466, 13108, 102668, 58696, 53432, 24555, 156575, 156106, 238066, 80961,
    81366, 159124, 78287, 134318, 4048, 4065, 53210, 279840, 36479, 240853, 323403, 191779, 41966,
    287369, 175836, 66356, 203850, 1708, 159058, 219956, 185841, 183028, 93588, 36148, 314641,
    65747, 39153, 14198, 13008, 31711, 243300, 83791, 267352, 288940, 260859, 258196, 145916,
    176402, 30251, 30418, 109834, 135093, 101190, 197453, 78238, 191604, 196961, 316755, 128221,
    58740, 92953, 337518, 101252, 185957, 76993, 99751, 250959, 197988, 127869, 67651, 153604,
    14323, 112603, 67710, 58127, 37673, 250923, 36278, 267473, 66837, 232845, 98942, 223679,
    54117, 152156, 210647, 24598, 85682, 128420, 252945, 326528, 152169, 196841, 148080, 225141,
    3965, 171406, 43856, 3007, 156315, 121748, 210234, 191996, 83956, 340224, 249410, 43631,
    138711, 145714, 297650, 171505, 67122, 32055, 121871, 51596, 198052, 42840, 105638, 170800,
    32474, 13803, 85489, 248723, 266766, 166516, 270128, 24873, 177154, 156477, 43689, 105730,
    138794, 172898, 189963, 4210, 207341, 15093, 213761, 281494, 36484, 59119, 313031, 4806,
    323277, 40566, 164029, 119078, 133647, 162670, 234979, 144344, 29017, 11230, 87201, 247182,
    144496, 78254, 237298, 81384, 222361, 266092, 66672, 31923, 240388, 153622, 102740, 32304,
    231492, 77557, 279814, 118214, 110075, 250833, 3661, 43422, 77571, 176930, 240294, 106147,
    58846, 68550, 3782, 87531, 145015, 36375, 38037, 54472, 93209, 159512, 88754, 4608, 106288,
    138661, 207483, 43566, 87313, 225777, 220236, 209364, 88559, 211912, 223732, 241369, 136288,
    78541, 177033, 114714, 106478, 263484, 171520, 118397, 81499, 93246, 177105, 24777, 309402,
    270345, 285200, 77050, 190350, 24882, 231237, 265301, 200978]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [25912, 221644, 248748, 68440, 14063, 32596, 283046, 165108, 4844, 28689, 219918, 32154, 48987,
    2241, 119112, 121298, 25437, 66720, 137868, 78299, 37711, 192311, 155335, 235105, 68518,
    119124, 216170, 238103, 66879, 258678, 249347, 154324, 130086, 155352, 309526, 265317, 14762,
    220219, 195489, 220370, 84401, 166663, 3170, 118444, 121892, 113070, 243936, 160736, 347188,
    156731, 329336, 160771, 216249, 297776, 307582, 211483, 354984, 177672, 307596, 249573,
    307365, 335518, 320620, 291171, 144585, 328743, 177759, 241072, 358131, 15693, 344234, 285378,
    340784, 233103, 344046, 309423, 235558, 271346, 282405, 300684, 139351, 296752, 203277,
    356834, 320694, 285539, 171745, 5140, 257260, 113144, 331924, 285591, 330428, 279984, 88787,
    338194, 338215, 116153, 116194, 348608, 358158, 221909, 257722, 350066, 216517, 49777, 227361,
    306406, 195615, 16351, 280043, 259258, 280064, 182051, 317560, 249709, 107415, 297965, 209862,
    259287, 192932, 358173, 334739, 334641, 116617, 350379, 237663, 225955, 210656, 16652, 16671,
    216783, 341092, 70372, 356871, 322175, 167441, 287646, 116777, 293713, 350121, 339313, 94621,
    182183, 149239, 175954, 327688, 70488, 300875, 70826, 70843, 79169, 327394, 333924, 189364,
    252436, 352890, 95041, 195727, 236357, 190661, 284245, 268084, 95096, 160165, 59376, 186871,
    157389, 298178, 140120, 326045, 299739, 285783, 238832, 358189, 71213, 193306, 59577, 271586,
    95298, 6312, 178891, 244893, 59740, 345128, 344412, 204504, 273563, 130625, 123934, 26422,
    149903, 210497, 232102, 326086, 306669, 210515, 193685, 7143, 239080, 316232, 193720, 261114,
    150015, 325653, 162164, 324524, 187088, 328884, 358197, 281946, 168134, 298431, 193798,
    220844, 285916, 348779, 239172, 277019, 157890, 217592, 144643, 217627, 132889, 86130, 72154,
    179084, 150115, 288139, 168225, 86150, 254506, 72322, 168279, 356085, 328912, 124339, 45974,
    289701, 217740, 268615, 7495, 158096, 297027, 213955, 263133, 95954, 124475, 268691, 212821,
    334080, 298580, 344861, 343301, 152526, 136413, 153422, 248238, 280692, 46304, 60765, 217905,
    320458, 324832, 357195, 350238, 7900, 236966, 282826, 270842, 358216, 330823, 287138, 278249,
    96604, 352320, 30708, 160332, 8259, 61380, 286210, 205964, 218025, 182569, 61458, 264478,
    199175, 350262, 194219, 282215, 36859, 317792, 277344, 317811, 182592, 330731, 332726, 324601,
    316564, 316590, 46818, 141316, 239475, 301231, 334672, 239514, 348894, 141365, 319061, 314601,
    279559, 358235, 358249, 47029, 49242, 158763, 26939, 135817, 277523, 26955, 296048, 317884,
    176124, 61756, 324282, 351566, 221209, 350346, 299019, 279577, 20257, 246066, 281179, 61905,
    313599, 269418, 97464, 218652, 129011, 333639, 304661, 264776, 62139, 327236, 199277, 251438,
    180242, 199341, 137084, 133236, 199405, 197494, 191128, 239744, 274287, 330121, 74067, 324085,
    319772, 288685, 240757, 97808, 356243, 47430, 352661, 172456, 288750, 113454, 310973, 345377,
    133292, 235410, 288757, 74547, 327051, 355410, 172548, 151433, 110957, 315083, 307155, 74672,
    250236, 352029, 229736, 223331, 142424, 277759, 339630, 21565, 344731, 316311, 338011, 264996,
    231656, 223388, 314446, 133456, 142564, 194908, 347920, 40677, 299291, 172999, 275833, 354745,
    142609, 143972, 348986, 195023, 195052, 326320, 327095, 213621, 181140, 358268, 188391,
    255991, 286797, 195058, 181161, 191233, 356290, 335439, 317267, 358277, 269798, 75074, 252283,
    75108, 109259, 182938, 195113, 201266, 175232, 130973, 304906, 195188, 130995, 248631, 209023,
    321438, 358290, 256120, 182986, 310737, 129362, 310509, 279651, 219349]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat := [49862,109492,343716,63072]
private theorem eq1c900 : m1c450 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, -2) (1, 1, 0)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, -2) (1, 1, 0) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [39, 75376, 35265, 22282, 34187, 37553, 232005, 27599, 27780, 214862, 91397, 30994, 129944,
    31036, 40851, 134802, 129934, 75743, 119849, 131578, 127277, 119832, 209079, 9356, 158869,
    119821, 83523, 89205, 27622, 704, 163390, 9425, 326, 9362, 224033, 109560, 129882, 197602,
    63721, 55098, 297371, 144384, 236754, 34809, 441, 377, 35526, 55255, 152857, 164293, 211017,
    137247, 49544, 129902, 309381, 99563, 127144, 87370, 294832, 164013, 10678, 203580, 219612,
    164477, 30143, 188692, 183865, 247008, 222249, 31679, 117854, 63244, 9879, 23286, 35361,
    184614, 85915, 240241, 51037, 232557, 120376, 76543, 55203, 1003, 56233, 23595, 114167,
    134096, 102515, 164756, 10113, 34850, 120436, 100944, 104486, 56073, 155474, 224206, 173149,
    175561, 206077, 120397, 252621, 38469, 224968, 34448, 1337, 88875, 25085, 38710, 77170, 28392,
    55792, 164687, 111575, 1603, 41215, 38596, 38932, 82233, 252627, 181314, 35684, 77160, 56103,
    1421, 63922, 76608, 243015, 38767, 104540, 237118, 104400, 257549, 185132, 321792, 104577,
    104594, 42080, 99659, 192243, 25553, 234922, 247522, 274510, 13658, 263423, 52121, 36429,
    134925, 320525, 38591, 101422, 91019, 23664, 1245, 10477, 88925, 48379, 37942, 28447, 219582,
    164653, 10090, 183021, 197798, 92566, 215232, 221535, 155621, 170446, 41512, 236195, 53301,
    284398, 146582, 12209, 90037, 120786, 36161, 25204, 146597, 162684, 249330, 155899, 56481,
    161581, 82631, 11302, 11341, 171294, 226399, 129643, 173824, 12012, 121238, 183874, 241623,
    251677, 153005, 159216, 177269, 57215, 58061, 207248, 92964, 134007, 240839, 89000, 67678,
    115110, 276223, 132384, 130527, 163528, 248922, 93077, 198237, 15361, 2782, 147982, 276414,
    130548, 66197, 301689, 121784, 224208, 23792, 211368, 171494, 278731, 278615, 118140, 340113,
    156345, 68386, 24933, 51649, 28113, 1355, 57645, 76221, 41375, 164717, 52989, 159348, 80822,
    156034, 276270, 85447, 215248, 89963, 221544, 197719, 42017, 25104, 43116, 271284, 65210,
    215283, 295075, 266403, 275796, 41441, 89509, 225082, 56301, 290466, 308650, 159212, 236853,
    256281, 290824, 101520, 100314, 252421, 290412, 138022, 224410, 56902, 279745, 191676, 290785,
    155553, 161639, 191688, 252846, 11290, 65007, 57115, 207146, 250811, 114383, 128162, 215374,
    185948, 65576, 42401, 137402, 81351, 130059, 165550, 42425, 53416, 247477, 138402, 284219,
    215756, 76740, 258764, 241288, 66092, 186191, 258776, 238290, 316779, 122196, 2754, 138140,
    32005, 3669, 185759, 2824, 93160, 15422, 34579, 122969, 4014, 49998, 148143, 38891, 30486,
    118321, 111305, 173578, 66153, 123017, 13679, 131466, 219897, 119781, 220282, 41888, 253347,
    293985, 112911, 147715, 209827, 297555, 314893, 133840, 14163, 118490, 249528, 222626, 156826,
    258948, 113083, 207585, 263512, 233048, 274907, 328702, 227145, 274776, 78911, 244035, 235167,
    349362, 294914, 306423, 244393, 167274, 351637, 222856, 79230, 233478, 316898, 152342, 317649,
    341533, 249806, 345508, 71448, 134706, 298266, 140411, 71858, 84809, 259662, 71961, 84862,
    350570, 26697, 316813, 18722, 235349, 79618, 146570, 358317, 280726, 311280, 150744, 125370,
    8543, 307320, 315838, 322950, 266293, 316861, 86615, 282267, 352818, 174992, 218608, 206899,
    169387, 205249, 337382, 223973, 218729, 97539, 269532, 136498, 20457, 321594, 265986, 277760,
    324159, 302459, 266013, 327163, 281622, 246812, 311022, 109383, 248888, 310524]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [54783, 90926, 80245, 102356, 9189, 88421, 100783, 214878, 103798, 33579, 242966, 54382, 129857,
    54342, 242875, 134048, 27541, 251510, 54393, 127047, 221455, 35391, 90936, 63258, 75637,
    76631, 104933, 91896, 91040, 76340, 89559, 76419, 247043, 183191, 101401, 27852, 215139,
    23043, 119740, 1630, 76462, 305261, 129492, 1715, 93547, 287332, 119756, 132287, 235772,
    202591, 112376, 263333, 50649, 241217, 165561, 78268, 283036, 161297, 101633, 77512, 253022,
    156157, 267392, 242132, 112703, 14010, 153981, 203924, 223787, 148442, 334720, 313809, 242169,
    216327, 103043, 333772, 15829, 195705, 217096, 128724, 291638, 284718, 304378, 352797, 311598,
    20328, 195992, 205870, 296169]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [37184, 261390, 54382, 33579, 214878, 242964, 221455, 63523, 242875, 31231, 100783, 206199,
    22576, 131041, 249171, 63258, 89227, 27636, 10661, 275092, 29899, 76340, 76419, 160527,
    111184, 246911, 98438, 258500, 54628, 1059, 119740, 89559, 10220, 76375, 23604, 10286, 76846,
    155582, 226348, 121533, 12485, 13133, 122140, 242132, 91121, 9256, 84050, 101401, 215139,
    76228, 98601, 223587, 248716, 219656, 92583, 93547, 119756, 302176, 161246, 226527, 159166,
    36178, 92238, 190237, 185594, 165514, 50649, 242122, 226850, 57267, 253022, 105169, 156157,
    232639, 42488, 338079, 28329, 279860, 66254, 203924, 223787, 313809, 242169, 212175, 238652,
    44332, 352113, 217096, 348361, 211272, 71969, 284718, 304378, 311598, 153459, 9033, 20328,
    352902, 195992, 328625, 103317, 326953, 296169, 21482, 325265, 74722, 260639]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [54783, 90926, 102356, 9189, 88421, 103403, 307411, 129861, 134048, 27541, 63318, 50226, 127047,
    104103, 90936, 127057, 221455, 75637, 188655, 251510, 103438, 48434, 99947, 104933, 76631,
    104244, 35391, 54342, 55591, 111967, 91896, 76810, 89559, 76462, 249258, 10322, 305261,
    253022, 68845, 75932, 101401, 127419, 23043, 30188, 247043, 134611, 338658, 129492, 1715,
    98778, 102926, 132287, 202591, 112376, 241217, 283036, 147837, 161297, 101633, 77512, 226886,
    185779, 14010, 15512, 350002, 203924, 148442, 313809, 242169, 15829, 100143, 101922, 195705,
    217096, 128724, 71024, 291638, 187437, 352797, 338333, 153459, 9033, 20328, 194506]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [261390, 102356, 164240, 222150, 9443, 89227, 242966, 221455, 63523, 242875, 31231, 127047,
    75637, 614, 100783, 206199, 76631, 10661, 9256, 27636, 249258, 243107, 316182, 191589, 50998,
    50941, 127419, 76419, 30188, 134611, 10901, 39578, 99947, 76810, 119740, 247043, 76462,
    118898, 10322, 305261, 155582, 170616, 166088, 226348, 248781, 132287, 12485, 200913, 159249,
    91121, 215138, 23043, 91040, 76228, 223587, 41312, 1510, 219656, 1715, 155608, 2213, 92583,
    93547, 302176, 260795, 159166, 67603, 326511, 211351, 235772, 37997, 226768, 293625, 161297,
    77512, 105169, 42488, 279860, 92484, 14010, 357907, 257099, 203924, 223787, 275902, 313811,
    242169, 15829, 238652, 321529, 353865, 195703, 128724, 348361, 249819, 280462, 315570, 7192,
    211272, 71969, 284718, 304378, 338333, 311598, 249933, 315763, 340888, 153459, 9033, 195992,
    107928, 328625, 103317, 326953]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 75376, 261390, 35265, 22280, 232007, 37553, 30994, 119849, 129944, 40851, 164240, 27599,
    91397, 33545, 9443, 131578, 33567, 9362, 9356, 246911, 83523, 163390, 9328, 27636, 109560,
    89227, 242964, 9256, 99640, 63523, 129882, 34794, 27622, 197602, 31231, 63721, 236754, 34809,
    169988, 704, 614, 130026, 326, 100783, 242875, 206199, 345738, 127144, 211017, 164477, 1003,
    24298, 176318, 294832, 240241, 99563, 56233, 120436, 38932, 11057, 279294, 63244, 10678,
    85915, 89359, 38189, 222249, 275108, 54628, 87370, 101096, 118898, 173080, 767, 279731,
    243107, 102515, 155278, 111560, 114167, 38767, 155474, 175561, 183021, 275100, 252627, 144738,
    10113, 28392, 34854, 164687, 76419, 266016, 10220, 188692, 23286, 224206, 257549, 120506,
    134096, 120397, 252621, 192243, 77160, 224968, 38710, 38591, 27847, 30143, 1421, 76340, 76608,
    88925, 248716, 76846, 219656, 82225, 247344, 65879, 80945, 247522, 248922, 13658, 91121,
    156347, 164756, 134925, 51649, 88875, 101422, 91019, 215138, 23664, 230685, 55792, 76228,
    63922, 1059, 223587, 119740, 120556, 48502, 92566, 215232, 92583, 215248, 221535, 93547,
    42017, 161246, 271284, 65210, 295075, 211975, 236195, 53301, 211351, 236853, 226348, 65350,
    248781, 36178, 252421, 249330, 121533, 99659, 121191, 129643, 12485, 262680, 12012, 137402,
    247477, 241623, 102688, 153005, 13133, 12551, 135125, 177269, 92916, 207248, 92964, 111184,
    134015, 89000, 258764, 105169, 290809, 276223, 132384, 192149, 130527, 176554, 163528, 281793,
    14513, 276414, 314586, 66197, 301689, 171494, 28329, 118140, 253346, 340113, 52121, 36429,
    24933, 34448, 85866, 39146, 111583, 41191, 164717, 127440, 52989, 38745, 30195, 219582, 10090,
    80822, 276270, 85447, 11177, 321792, 1755, 89963, 170446, 287332, 302176, 159166, 54652,
    56271, 215629, 275796, 41441, 225082, 195288, 308650, 90037, 258711, 144899, 101520, 25204,
    146597, 162684, 159105, 290785, 28543, 161639, 152117, 31757, 155899, 104674, 235772, 81295,
    57115, 82631, 215338, 226399, 165514, 42401, 183874, 42425, 53416, 317114, 198160, 57981,
    242122, 284219, 138434, 215756, 240839, 76740, 57267, 128270, 232639, 258778, 316779, 286909,
    153806, 42488, 106129, 185759, 232911, 223443, 148143, 118321, 111305, 173578, 129694, 131466,
    211368, 279860, 219897, 263103, 263423, 147715, 325506, 34039, 59122, 289230, 133840, 138343,
    249528, 357528, 207585, 223785, 233048, 274907, 328702, 244043, 69300, 235167, 313811, 349965,
    350985, 238652, 244393, 222856, 352113, 79230, 352864, 316898, 265545, 152342, 40583, 182271,
    299679, 276015, 348361, 351856, 346006, 233549, 341533, 128758, 44913, 193347, 247997, 71448,
    134706, 298280, 140411, 84811, 211272, 236415, 71961, 196662, 284718, 350568, 304378, 279342,
    79408, 301809, 26697, 316813, 124739, 352417, 135718, 204852, 311598, 223084, 254757, 79628,
    349933, 150744, 326316, 280924, 266293, 352818, 358328, 358339, 206899, 169387, 205249, 9033,
    296111, 274235, 337382, 203047, 352902, 97539, 269532, 195992, 180297, 141993, 352647, 328625,
    326953, 296169, 321594, 265986, 21482, 288848, 277760, 324159, 352440, 246600, 313556, 260639,
    352253, 279619, 266683, 266013, 21703]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [34170, 54382, 34187, 33579, 214862, 158869, 75743, 119832, 82106, 119821, 129934, 27780,
    209079, 127277, 63258, 89205, 49544, 134802, 224033, 258500, 35526, 22649, 55336, 131041,
    181314, 54890, 9879, 55203, 28038, 104486, 160527, 183865, 185132, 31679, 38469, 22576, 377,
    196707, 151923, 104400, 247008, 181446, 249171, 84050, 56103, 98601, 89559, 1603, 104540,
    237118, 28447, 10051, 56073, 164653, 64119, 51037, 35684, 39184, 285168, 155582, 190202,
    56481, 11341, 25553, 227005, 67678, 115110, 274510, 238290, 41888, 52941, 9425, 1337, 23595,
    76810, 55991, 48379, 247042, 3237, 156034, 104807, 25104, 43116, 89509, 56301, 159212, 98565,
    31722, 243772, 128088, 224410, 183586, 155553, 252846, 207146, 185948, 50649, 159216, 145923,
    66092, 2754, 4488, 338079, 166902, 130548, 66153, 119781, 220282, 118490, 106913, 113083,
    115771, 274780, 78911, 103043, 78950, 271367, 212175, 306423, 90761, 140189, 299865, 124118,
    84862, 326763, 202869, 179373, 18722, 146570, 125370, 307320, 172288, 20328, 136498, 20457,
    325265, 302459, 151770]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [34170, 22365, 54382, 87, 34187, 54561, 214863, 119996, 33579, 307412, 80239, 119821, 82106,
    83163, 40930, 27673, 134802, 22649, 63258, 224033, 131041, 40910, 127161, 55336, 101072,
    23298, 9895, 55203, 56213, 85322, 161547, 22576, 9879, 28038, 160527, 10708, 185132, 31679,
    38469, 131700, 377, 151923, 234846, 104400, 183865, 112040, 82058, 196707, 84050, 101401,
    104486, 86879, 215163, 99705, 242223, 237118, 247042, 56073, 64119, 31635, 215220, 24326,
    155582, 249073, 221564, 252322, 177254, 57214, 227005, 238290, 23595, 76810, 91042, 98601,
    55991, 231692, 89559, 63831, 1316, 265335, 238009, 104807, 25104, 285168, 56297, 56323, 31722,
    78134, 155553, 147770, 29084, 185948, 121208, 309701, 121606, 135029, 77008, 276495, 250469,
    136750, 177601, 112821, 106359, 166902, 130548, 224209, 302635, 220298, 92484, 81607, 94301,
    340715, 350005, 148394, 113083, 115771, 271367, 257695, 212175, 235262, 351933, 124118,
    295737, 344129, 19472, 307320, 315838, 184103, 27024, 338965, 304646, 352624, 325265, 199763]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [34170, 34187, 214863, 158869, 75743, 209079, 119832, 129934, 27780, 63258, 127277, 40930,
    89205, 49544, 134802, 224033, 35526, 55255, 221455, 85322, 247008, 9425, 9879, 184614, 131706,
    377, 55203, 99947, 104486, 183865, 181314, 31679, 38469, 196707, 50998, 100944, 10322, 185132,
    51037, 120376, 191589, 39578, 164293, 137247, 1337, 320525, 56103, 76221, 76810, 86879, 98601,
    1603, 104540, 28447, 56073, 164653, 35684, 1715, 11341, 121238, 25553, 161297, 67678, 274510,
    238290, 2754, 2782, 38891, 206479, 57645, 23595, 41312, 48379, 37942, 237118, 1316, 156034,
    2213, 25104, 43116, 67603, 89509, 256924, 159212, 56323, 297621, 225767, 100314, 224410,
    155553, 252846, 207146, 185948, 65576, 309701, 251677, 159216, 293625, 145923, 66092, 256315,
    4488, 159249, 112823, 130548, 66153, 119781, 220282, 41888, 92484, 14010, 118490, 257099,
    203924, 258948, 113083, 319300, 341895, 356019, 342424, 235262, 71756, 7192, 259662, 84862,
    18722, 146570, 280726, 83028, 125370, 307320, 315838, 327825, 107928, 20457]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [34170, 87, 33579, 214863, 158869, 119821, 119832, 80239, 27780, 82106, 40930, 134802, 55336,
    146660, 49544, 127161, 131041, 131700, 164293, 9895, 56213, 160527, 91801, 252537, 82058,
    99947, 10708, 10322, 31679, 38469, 22576, 56103, 10051, 39578, 85322, 234846, 86879, 215163,
    112040, 1715, 215220, 24326, 39184, 234910, 11341, 242319, 121606, 177254, 283031, 121632,
    181576, 206479, 41888, 114770, 28102, 354, 50998, 1337, 57645, 55974, 155289, 76810, 91042,
    98601, 55991, 231692, 41312, 48379, 1316, 232647, 238009, 156034, 171034, 25104, 67603,
    285168, 56297, 159212, 56323, 162410, 207117, 249073, 76977, 29084, 309701, 159216, 135029,
    39390, 188725, 25631, 263286, 276495, 152076, 132020, 256315, 136750, 177617, 112823, 106359,
    166902, 130548, 66153, 224209, 220298, 102775, 92484, 257099, 203924, 148394, 113083, 274780,
    261981, 271367, 139420, 257695, 212175, 305074, 264085, 235262, 290499, 90761, 7192, 161499,
    351933, 259662, 124118, 217716, 326790, 315838, 338965, 250064, 20457]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [54783, 75376, 22300, 27516, 35265, 9189, 232005, 9244, 127057, 127047, 134802, 214862, 9219,
    119849, 221455, 129944, 31036, 127277, 9362, 163390, 34835, 129934, 209079, 98455, 23003,
    158869, 119832, 89205, 22694, 88408, 27780, 75637, 50226, 9425, 129902, 164333, 111883,
    103403, 146382, 224033, 51086, 55098, 441, 275221, 48181, 211017, 63318, 137247, 134048,
    309381, 164293, 9879, 152857, 164450, 49544, 55255, 117854, 164013, 76543, 103438, 247008,
    30143, 76462, 237934, 197693, 129882, 249258, 85915, 35391, 31063, 202232, 1337, 243015,
    76631, 134205, 51037, 23057, 34448, 88875, 320525, 34850, 127419, 23595, 30188, 188692,
    252621, 48434, 134925, 28392, 159014, 41375, 76810, 91040, 1603, 48379, 37942, 247043, 91935,
    221483, 41291, 183021, 172831, 99947, 224968, 85866, 57645, 56103, 64699, 23043, 91896, 98532,
    38932, 82233, 265748, 99664, 10322, 185132, 170143, 147235, 90978, 85408, 170685, 56481,
    122306, 316353, 114809, 14928, 136669, 50998, 28113, 25085, 50941, 10113, 55792, 164717, 1245,
    41312, 55684, 10977, 30195, 10090, 104594, 77270, 206218, 2332, 65770, 53301, 275796, 146582,
    89509, 12209, 308650, 234910, 80902, 152117, 201628, 274875, 82631, 250811, 104732, 53416,
    241623, 200913, 66691, 185667, 252910, 232718, 147594, 93077, 51950, 15361, 4540, 226447,
    185759, 185779, 147982, 132502, 68233, 68248, 249133, 13904, 93317, 156463, 122714, 123232,
    122734, 285218, 173981, 68386, 284824, 24197, 93448, 30125, 40414, 129449, 101422, 135064,
    1421, 219698, 230685, 100944, 41191, 38745, 104540, 134611, 252583, 164653, 76648, 197798,
    170529, 159348, 165197, 156034, 117901, 1715, 321792, 215232, 221544, 336156, 104577, 41512,
    261793, 260795, 232599, 171065, 271284, 159166, 119099, 109920, 309694, 326511, 231438,
    128023, 241253, 90037, 120786, 36161, 1913, 225767, 266078, 224410, 56902, 235052, 236867,
    191676, 155553, 161639, 102922, 161581, 31918, 191688, 173497, 207146, 28279, 99653, 112376,
    128162, 215374, 231213, 129643, 323251, 252752, 29103, 317108, 159216, 177269, 58061, 293625,
    114437, 161297, 101633, 77512, 263286, 176554, 115163, 39432, 2782, 138140, 32005, 3669,
    87491, 2824, 93160, 15422, 38101, 156405, 203453, 315161, 339792, 284867, 38118, 13894, 81534,
    115413, 42925, 84370, 336175, 211617, 36109, 152284, 50020, 12861, 100077, 81550, 92484,
    14010, 209827, 94107, 89881, 3138, 3157, 113007, 132185, 133840, 272973, 356269, 357907,
    249528, 237754, 257099, 156826, 203924, 258948, 207585, 233048, 356589, 355316, 306269,
    274776, 275902, 148466, 235167, 107021, 87733, 263532, 34061, 110448, 15829, 358364, 287409,
    101922, 130596, 264055, 152342, 217097, 268117, 333979, 296553, 303321, 302685, 196880, 45082,
    228154, 212703, 168031, 212729, 152793, 168220, 308013, 196332, 99367, 273830, 338333, 358382,
    179487, 249933, 315763, 358317, 280726, 297087, 340886, 153455, 249152, 172795, 126031,
    347334, 153459, 218608, 205249, 9033, 200740, 255769, 300105, 316103, 119042, 331215, 109171,
    327115, 316337, 332330, 109231, 339667, 341862, 47962, 325828, 338583, 62843, 246812, 358389,
    311022, 109383, 342709, 339781, 310524]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [22267, 22282, 49470, 144229, 251510, 102356, 27541, 90936, 91397, 34794, 88421, 275234, 307411,
    127231, 119821, 114053, 129861, 52538, 34809, 297371, 37553, 27622, 27961, 206077, 28102,
    206054, 111528, 31099, 704, 64447, 181314, 29994, 127144, 252627, 10347, 38544, 77160, 38710,
    77170, 30159, 104373, 41215, 132287, 288976, 148194, 68845, 54342, 1003, 51649, 28719, 56233,
    87370, 55624, 120436, 164687, 23286, 120556, 56073, 82378, 338658, 302543, 92566, 221535,
    170446, 284398, 12229, 100395, 290412, 152908, 249099, 31769, 185948, 241217, 176813, 247477,
    251677, 283036, 234922, 240839, 89000, 128278, 276223, 156157, 163528, 316779, 203700, 278013,
    93268, 327547, 14967, 106649, 118421, 15512, 15087, 302622, 293225, 14163, 350002, 148442,
    253559, 241753, 313809, 124208, 350570, 316813, 352797, 258352, 19996, 49231, 297096, 265175,
    316125, 240089, 281622, 62880]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22282, 22466, 27541, 91397, 109560, 34794, 37553, 164240, 85322, 297365, 229982, 27622, 111528,
    704, 102391, 206077, 181314, 9356, 38544, 29994, 132287, 9256, 102515, 164477, 77160, 77170,
    155474, 64380, 35361, 10661, 240241, 275100, 252627, 170330, 80945, 38710, 101096, 30159,
    104373, 104486, 76419, 41215, 23286, 120556, 176359, 338658, 131614, 221535, 155621, 37997,
    309701, 276223, 15496, 99045, 131578, 1003, 76779, 51649, 38591, 87370, 120436, 111583, 76228,
    63922, 52989, 30161, 114167, 237118, 56073, 219656, 302543, 85447, 11177, 92566, 170446,
    302176, 42080, 295075, 284398, 12229, 171141, 128014, 100593, 120644, 247344, 101520, 25204,
    266307, 37914, 57115, 31769, 12012, 251677, 153005, 57215, 234922, 76736, 105169, 128270,
    163528, 316779, 85480, 132020, 248922, 198237, 123095, 348542, 105664, 28671, 263499, 202262,
    191806, 14163, 159833, 253559, 341895, 349362, 79230, 276015, 341533, 345508, 247997, 124208,
    350570, 79408, 146570, 251420, 260048, 354574, 169065, 258352, 352818, 169387, 292994, 50596,
    353679, 325311, 265175, 316125, 195095, 281622, 213656]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [37182, 22267, 164276, 246912, 102356, 49470, 82059, 242941, 275234, 111858, 127231, 246900,
    114053, 200152, 229982, 52538, 31176, 163207, 9339, 240178, 206054, 206077, 28102, 111528,
    27961, 31099, 76846, 181314, 29994, 85322, 77170, 1480, 64447, 10405, 282932, 309703, 148194,
    115580, 76779, 80549, 170999, 31298, 55624, 134933, 35571, 64196, 53039, 31594, 56073, 219654,
    262531, 302543, 243242, 85932, 249099, 11251, 195350, 31769, 92248, 171296, 176813, 80945,
    250317, 185972, 163528, 93997, 203700, 93268, 288976, 156668, 294895, 68845, 78741, 15512,
    112979, 25949, 136793, 203919, 101912, 148442, 115819, 313809, 268793, 258352, 49231, 297096,
    240089, 331219, 30893, 176231, 355885, 144099, 62880, 151835, 126896, 356175, 342028]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [37182, 246912, 91445, 163207, 91397, 49470, 164240, 200152, 82059, 243006, 127231, 297365,
    102391, 37553, 229982, 52538, 114053, 28102, 104103, 85322, 76846, 155474, 131706, 27622,
    31594, 23286, 275100, 64447, 170278, 23193, 27961, 382, 38710, 52989, 134933, 53039, 10661,
    170330, 243242, 37997, 309701, 80945, 306197, 51649, 80549, 89312, 38591, 101399, 55624,
    104373, 30161, 114167, 1480, 160504, 88936, 219582, 219656, 262531, 104244, 846, 131614,
    10405, 11177, 93511, 120829, 101058, 42387, 171296, 176813, 251677, 105169, 185972, 14341,
    207425, 210693, 132020, 115224, 88520, 58363, 203700, 14882, 93268, 30522, 247617, 28671,
    111624, 202262, 115580, 191806, 136793, 99045, 350002, 101912, 115819, 253559, 341895, 251420,
    245699, 354574, 169065, 258352, 297096, 353679, 30893, 176231, 281622, 62880]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [35265, 37553, 27780, 91397, 164240, 9219, 221455, 31063, 164333, 33545, 9328, 158869, 9256,
    119832, 9443, 23003, 89205, 206199, 229982, 40930, 85322, 129882, 27622, 119849, 131570,
    202232, 326, 109560, 99640, 35551, 55098, 441, 242966, 297365, 50240, 236754, 91562, 197602,
    134879, 34850, 164293, 119710, 146382, 131071, 55255, 556, 614, 30143, 188692, 10049, 134841,
    37575, 101096, 262247, 275221, 49544, 135066, 89578, 112019, 131706, 241990, 164450, 50998,
    48450, 294832, 31679, 31694, 76543, 48434, 56103, 10661, 197266, 117854, 82258, 23193, 164477,
    223587, 155474, 109673, 118898, 240241, 134205, 30328, 164628, 55531, 41129, 170330, 99947,
    57645, 114167, 209132, 275100, 191589, 87370, 155278, 231692, 52989, 76419, 37942, 10977,
    82233, 176359, 173080, 99664, 146801, 85866, 38591, 10113, 91019, 86879, 38745, 55684, 219656,
    1316, 112126, 252627, 120397, 38544, 55474, 176321, 1337, 88875, 111583, 120428, 30161, 48379,
    104540, 76846, 10322, 185132, 223615, 767, 131614, 155621, 104732, 51649, 76810, 41312,
    257549, 130390, 105097, 321792, 93547, 170446, 232599, 92655, 275796, 93628, 147235, 224410,
    201628, 137802, 82631, 172755, 101058, 262680, 183874, 309701, 274510, 28329, 164756, 91896,
    249239, 76228, 41191, 219582, 183021, 197798, 232647, 1715, 155608, 52820, 2213, 92566, 36128,
    325880, 302176, 155699, 67603, 248929, 41441, 171141, 195288, 159212, 56323, 100593, 234910,
    226360, 247344, 101520, 56784, 225767, 297377, 37997, 11341, 52814, 29084, 66027, 112408,
    252752, 12012, 121238, 297688, 80945, 267448, 177269, 163504, 66691, 276495, 152076, 39578,
    89818, 257658, 192217, 297716, 132502, 32074, 105664, 28671, 15496, 68386, 101414, 215138,
    55792, 76648, 159348, 11177, 287263, 156081, 159166, 54652, 256924, 166088, 241253, 207117,
    85408, 248781, 25204, 138022, 232421, 161639, 92820, 109848, 11352, 129643, 12485, 42425,
    242319, 135125, 92916, 293625, 114437, 161297, 39390, 105169, 152128, 121646, 130527, 181552,
    42450, 51950, 15361, 4540, 4545, 147974, 231806, 83904, 324451, 203430, 49718, 25694, 253214,
    206634, 87298, 58556, 112823, 38891, 66153, 206479, 211370, 279860, 219897, 110269, 41888,
    118140, 253347, 340113, 114770, 147715, 33789, 316409, 348542, 14924, 177434, 34403, 336175,
    123232, 177175, 115533, 102775, 92484, 202262, 247660, 92022, 159151, 206347, 56271, 225082,
    240317, 192096, 84134, 128014, 1913, 12322, 28487, 54623, 159105, 191676, 200193, 316381,
    247477, 159216, 284219, 258764, 271174, 128270, 290809, 222400, 186191, 258776, 176554,
    132020, 256315, 248922, 281793, 112478, 87501, 118292, 2868, 119174, 132047, 266955, 48750,
    58904, 25656, 146005, 67978, 175789, 171376, 177599, 15461, 243903, 114667, 159249, 322999,
    224208, 144766, 91121, 24083, 4152, 176642, 263103, 123095, 170834, 156405, 203453, 339792,
    283140, 284867, 176681, 84380, 132558, 225173, 173981, 115460, 106737, 14010, 191806, 209827,
    325506, 94107, 90426, 99045, 284822, 133840, 176739, 103022, 357907, 68950, 257099, 203924,
    291126, 319306, 328702, 356589, 253559, 235167, 202770, 118519, 341895, 213985, 154553,
    297842, 69670, 212086, 116136, 329963, 5216, 329981, 183966, 237426, 299580, 320730, 5253,
    210317, 331958, 16238, 300741, 167179, 70104, 198562, 349955, 238652, 5404, 5447, 233331,
    263775, 161139, 16424, 167335, 267914, 174220, 116750, 287622, 339288, 270420, 294106, 52277,
    186546, 118639, 227796, 354132, 167643, 358414, 315387, 348009, 353865, 143442, 318469,
    317639]
private theorem eq17c0 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, -4) (1, 1, 0)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [265545, 342424, 135415, 264085, 217097, 276015, 346006, 268117, 290499, 291709, 213891, 128758,
    295555, 45082, 208456, 358423, 350422, 71756, 298280, 140411, 7192, 276967, 161499, 178977,
    301128, 259662, 358432, 71961, 331579, 320966, 81826, 212703, 298381, 179008, 313764, 348098,
    157956, 212729, 124208, 152795, 168220, 298488, 308013, 284696, 72361, 270245, 72393, 7366,
    18234, 196662, 228649, 350570, 7531, 268632, 187254, 84892, 357514, 124449, 310094, 308834,
    306709, 346073, 336706, 72808, 349933, 303175, 280726, 46398, 311280, 297087, 245699, 326870,
    264383, 346497, 8407, 46671, 334305, 150779, 315838, 223967, 280924, 91334, 354574, 169065,
    258352, 153455, 325149, 284013, 20144, 290129, 151064, 153459, 205249, 9052, 337382, 334566,
    358458, 343523, 218729, 203047, 97539, 327825, 255258, 141952, 107928, 352647, 328625, 103317,
    326953, 20457, 296169, 53869, 237585, 255443, 269689, 135893, 27162, 151444, 175149, 260540,
    206776, 235917, 213481, 320172, 339602, 343662, 352440, 40160, 117520, 313556, 266013, 353679,
    331215, 313336, 182922, 339667, 272229, 296372, 195095, 341862, 325828, 281622, 213656,
    325358, 299396, 109383, 275710]
private theorem eq17c450 : m17c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, -4) (1, 1, 0)
  c17c450 = m17 := by decide +kernel
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, -4) (1, 1, 0) (c17c0
  ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [75376, 22300, 22282, 27516, 232005, 27599, 22466, 134802, 91445, 9362, 129934, 9356, 704,
    129944, 33567, 88408, 27636, 127047, 83523, 63721, 127144, 224033, 63244, 111528, 22961,
    163390, 34835, 34794, 54393, 214863, 34809, 80373, 76631, 10678, 89359, 48181, 38710, 127419,
    243015, 30085, 99563, 211017, 152857, 242875, 1245, 183865, 10901, 134096, 137247, 76462,
    247008, 175561, 243107, 102515, 22694, 129902, 1003, 120436, 1421, 23043, 100944, 164717,
    119740, 38767, 23286, 41291, 316182, 221535, 65879, 316353, 9879, 77160, 224968, 134925,
    320525, 50941, 76221, 111560, 164687, 10220, 221483, 28447, 38932, 120556, 10090, 184614,
    85915, 120376, 237934, 215232, 271284, 206218, 295075, 53301, 146582, 89509, 120786, 146597,
    215338, 99659, 231213, 251677, 25553, 2782, 13658, 301689, 315161, 42925, 156463, 122714,
    122734, 34448, 40414, 243084, 28392, 64699, 23595, 120321, 23664, 91040, 63922, 88925, 30188,
    41215, 30195, 164653, 302543, 252621, 156034, 85447, 64883, 161246, 309694, 211975, 12209,
    56301, 308650, 211351, 90037, 236853, 252421, 56902, 155553, 152117, 57115, 207146, 112376,
    226399, 215374, 137402, 53416, 153005, 234922, 134007, 240839, 76736, 247522, 276223, 29131,
    163528, 316779, 198237, 200248, 4488, 32005, 106129, 185759, 4014, 148143, 173578, 130548,
    66197, 200397, 129694, 129544, 156347, 263423, 36429, 68233, 68248, 341886, 82448, 13904,
    93319, 67335, 105751, 263499, 43000, 290419, 59122, 14163, 249528, 357528, 156826, 258948,
    207585, 223785, 233048, 159833, 274776, 309793, 321529, 195703, 79230, 352864, 152342, 299679,
    235262, 348361, 296553, 341533, 193347, 303321, 302685, 247997, 135534, 134706, 71858, 84811,
    342872, 239241, 284718, 79408, 26697, 316813, 251420, 315763, 83028, 150748, 125370, 266293,
    352818, 206899, 169387, 265986, 277760, 246600, 180843, 111480, 200740, 300105, 97988, 296911,
    325311, 265175, 316125, 338583, 246812, 224827, 311022, 248886, 310524]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [8, 75376, 27516, 22280, 30934, 27503, 34170, 232007, 103805, 246911, 75549, 22355, 27599, 9362,
    100658, 80239, 9356, 129944, 33567, 129934, 83523, 91445, 103785, 27636, 34794, 37226, 30085,
    55336, 34809, 89359, 155178, 75863, 10678, 211017, 214952, 80373, 175561, 99563, 28102,
    127144, 315, 224206, 91801, 247008, 279731, 1003, 120436, 119740, 109978, 86319, 39186,
    162408, 226348, 65879, 358, 48354, 1421, 155289, 1433, 266016, 11057, 161044, 271284, 101551,
    249073, 146597, 14513, 102515, 130026, 224968, 224314, 64699, 120321, 100923, 230685, 248896,
    38767, 10220, 30195, 23286, 120556, 279019, 243107, 156034, 221535, 119757, 88979, 161246,
    12123, 64921, 56297, 103968, 308650, 211351, 90037, 144899, 65350, 86068, 252421, 260763,
    153005, 12551, 37361, 134015, 76740, 188725, 247522, 121650, 25617, 263286, 163528, 207425,
    136750, 106129, 301689, 159611, 171494, 201723, 13712, 220298, 36429, 171549, 39097, 317310,
    82449, 42958, 105751, 92465, 190049, 59122, 163661, 30125, 106913, 223785, 233048, 274780,
    139420, 257695, 171880, 5524, 356019, 352864, 299679, 235262, 210357, 193347, 84811, 351933,
    150085, 273773, 280677, 217716, 304378, 79408, 134017, 26697, 96507, 150744, 266293]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [37182, 75376, 22300, 27516, 103805, 30934, 134802, 75606, 232005, 163207, 91445, 49470, 224033,
    129944, 300, 103785, 88408, 63721, 76631, 28102, 315, 127231, 129934, 80328, 52532, 75863,
    102391, 75639, 211017, 103438, 152857, 129902, 161044, 63318, 50226, 320525, 38710, 10901,
    224058, 98455, 130026, 22694, 127417, 164717, 160504, 221483, 846, 76462, 237934, 170685,
    260763, 358, 382, 159014, 1421, 76221, 215163, 1245, 219923, 247043, 53039, 88936, 38932,
    23286, 262531, 184614, 10966, 252621, 37341, 271284, 266307, 31918, 207146, 11314, 53416,
    2824, 222482, 216095, 316353, 42925, 224968, 134925, 127555, 98519, 10173, 41375, 100923,
    23043, 1435, 88921, 98532, 134933, 30188, 1480, 28447, 164653, 120376, 156034, 119757, 261793,
    206218, 309694, 56902, 316992, 247471, 28279, 226398, 263342, 42387, 137402, 207425, 2782,
    242131, 251680, 4488, 185759, 122306, 93160, 68064, 200397, 301689, 129694, 159611, 67002,
    129544, 3041, 232178, 68186, 122489, 52119, 36429, 278006, 93268, 14928, 315161, 30522, 38118,
    13904, 93319, 257390, 122714, 122734, 152284, 105720, 285218, 100077, 115580, 251093, 90401,
    30125, 249528, 156826, 233048, 338120, 274776, 238525, 295235, 321529, 135718, 150744, 125370,
    349189, 266293, 224677, 169387, 277760, 307193, 274410, 180843, 224807, 213575, 332330,
    109231, 338583, 49825, 310524]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [8, 75376, 30934, 27503, 22355, 103805, 75549, 22466, 91445, 100658, 48181, 91426, 127047,
    80239, 9356, 33567, 103785, 75639, 130026, 300, 37226, 188630, 34794, 144391, 75863, 30085,
    127121, 28102, 127144, 55065, 315, 63445, 261789, 382, 247008, 155178, 161044, 119740, 10220,
    91801, 33680, 127417, 160506, 35576, 11057, 86319, 297621, 185765, 358, 9425, 31797, 320525,
    98519, 27847, 159014, 120436, 10173, 76221, 155289, 100944, 1433, 136921, 1480, 219923, 53039,
    109978, 119757, 173713, 39186, 2376, 162408, 90025, 144899, 101551, 249073, 42183, 260763,
    2782, 242131, 42958, 224968, 224314, 1015, 127555, 23817, 120321, 41375, 100923, 215163,
    38728, 134933, 38767, 23286, 243107, 238009, 311882, 88979, 206218, 171126, 103968, 173742,
    153301, 86068, 165382, 243464, 220073, 138043, 153005, 191700, 15260, 207279, 215763, 57286,
    36241, 121650, 25617, 163528, 207425, 200248, 14530, 210205, 78369, 177621, 159611, 3041,
    220298, 36425, 39065, 122638, 24764, 315161, 13857, 39097, 256951, 317310, 82449, 257390,
    122714, 67335, 105720, 285218, 68310, 48910, 303657, 49959, 134325, 163661, 139025, 223785,
    338124, 238525, 295235, 139420, 257695, 119366, 345889, 321529, 116630, 149080, 44461, 322200,
    94701, 328596, 354823, 184786, 235262, 305337, 193347, 210480, 128846, 315570, 172030, 300494,
    183721, 259693, 280566, 290252, 288176, 146254, 100559, 284718, 334117, 46910, 357588, 205064,
    152657, 125865]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [8, 80199, 27503, 164240, 75549, 155146, 246911, 80239, 169962, 33545, 9356, 40930, 27681, 9328,
    85322, 9290, 28102, 127144, 202236, 119849, 131578, 129394, 119947, 127274, 33567, 198, 91445,
    27659, 214863, 232484, 63183, 100687, 22606, 326, 91515, 225988, 354, 34794, 131700, 252537,
    130026, 99640, 445, 242966, 307412, 31084, 236545, 144391, 86292, 41065, 197602, 607, 214952,
    9895, 75954, 206922, 196951, 63445, 50827, 120436, 127375, 30328, 86663, 155178, 164756,
    224314, 101399, 219923, 203580, 64224, 38767, 10220, 109673, 83445, 118898, 64119, 23159,
    24298, 120321, 23664, 215163, 109978, 11057, 279019, 48434, 87370, 120420, 1099, 76816, 76846,
    31322, 82058, 120484, 767, 243107, 131606, 80590, 38544, 224968, 39146, 155278, 111560,
    230685, 117812, 38189, 10322, 275100, 257549, 101096, 235490, 153566, 101422, 75902, 111583,
    80791, 100960, 206026, 27847, 155289, 51056, 76810, 249239, 86879, 223587, 88921, 86843,
    34450, 55711, 248896, 231692, 119740, 136921, 23479, 76648, 76415, 144738, 1470, 983, 105097,
    11169, 92583, 215248, 2241, 24326, 276283, 57662, 260859, 1316, 88948, 203850, 238009, 117898,
    3269, 52820, 92566, 183028, 93547, 170446, 147204, 311882, 98651, 257358, 155699, 133698,
    275796, 23642, 171126, 192096, 128014, 56323, 173742, 162410, 78102, 166088, 86068, 209255,
    43135, 78134, 302574, 243464, 220073, 271139, 51846, 137802, 80594, 65035, 173690, 165141,
    113847, 321792, 92655, 238033, 284175, 56297, 56738, 166705, 133633, 290824, 143285, 131847,
    249073, 221564, 65824, 102888, 323046, 48364, 181477, 258196, 65350, 121328, 247391, 41676,
    153005, 242122, 135125, 283031, 57214, 276351, 147535, 31923, 152128, 263286, 276495, 66098,
    3625, 250833, 14513, 144532, 253029, 48721, 223691, 306012, 166857, 42672, 106359, 206479,
    23792, 279860, 93242, 188741, 132515, 32074, 238248, 143410, 177164, 122737, 285218, 48910,
    102775, 247660, 82712, 77133, 102688, 331391, 80945, 136241, 188725, 121650, 25631, 181552,
    156190, 163528, 181576, 145889, 31787, 101277, 136750, 119124, 238103, 66879, 112478, 67719,
    235543, 98741, 3782, 276503, 85682, 156219, 267617, 154326, 121711, 3888, 48781, 215567,
    232755, 175789, 171376, 235829, 200371, 4663, 211882, 14754, 284438, 223443, 177617, 279791,
    195489, 112821, 314586, 32453, 14800, 68138, 28329, 78566, 12740, 123080, 177105, 171590,
    39097, 105664, 284867, 28671, 41945, 243827, 67335, 132558, 36109, 175836, 287200, 12865,
    106737, 123284, 92465, 43887, 132595, 138320, 191806, 224465, 81607, 36484, 49959, 12896,
    12933, 300260, 43080, 247477, 156104, 36225, 135029, 134015, 138463, 99749, 258764, 25589,
    159126, 130527, 14432, 98942, 186249, 213752, 189150, 67756, 36375, 24598, 203430, 122992,
    49636, 252959, 166884, 48623, 42641, 289288, 78438, 210234, 78514, 3060, 340113, 171534,
    240992, 198052, 171549, 39065, 39619, 123168, 32527, 166494, 171634, 84380, 13943, 115516,
    14010, 160679, 113912, 43000, 159291, 160693, 133840, 207351, 25053, 68931, 343055, 285277,
    285280, 326570, 197038, 238332, 233018, 332974, 94334, 296751, 227108, 223785, 307592, 243986,
    156871, 328702, 144587, 161912, 161931, 344234, 207718, 156903, 159884, 267751, 307626,
    118519, 186461, 113112, 275179, 192678, 339201, 331924, 54487, 174062, 338194, 338215, 5216,
    238592, 116243, 113942, 167179, 235231, 184389, 5404, 273149, 207967, 233331, 171880, 5516,
    5524, 5542, 297965, 304131, 280143, 291273, 319390, 327667, 167335, 116630, 346564]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [149038, 149041, 210656, 227532, 356851, 16671, 119658, 70372, 356871, 101945, 186534, 94621,
    275408, 331464, 118639, 275438, 282801, 244536, 227796, 322200, 149249, 358414, 348009,
    273373, 119009, 139800, 227839, 220584, 99220, 190515, 154689, 213866, 312186, 198759, 227904,
    26220, 197323, 29444, 332054, 331886, 356811, 167745, 356903, 329994, 94881, 326654, 312220,
    160099, 333507, 117059, 157324, 79195, 70891, 232441, 140047, 143442, 193245, 157357, 345659,
    265537, 313655, 36708, 146089, 160176, 244748, 351386, 184786, 291602, 235262, 241584, 341222,
    295541, 351856, 233549, 17459, 17486, 350144, 322293, 358476, 128758, 312273, 123506, 358480,
    193347, 241402, 358499, 71404, 190739, 334035, 249833, 358520, 290583, 228182, 270661, 45241,
    324924, 95480, 220633, 328852, 302734, 236387, 358541, 144622, 36722, 325770, 323657, 287869,
    301759, 352298, 193509, 233684, 352304, 271728, 343164, 59952, 6930, 358546, 264260, 308753,
    265843, 26409, 353103, 298249, 7082, 306669, 298280, 208650, 320119, 71835, 314048, 71909,
    183721, 233798, 261114, 342533, 325653, 71961, 214533, 352413, 26461, 278218, 346952, 273667,
    324516, 187088, 298381, 354027, 239144, 18043, 193798, 132857, 295693, 217627, 132881, 157962,
    195813, 302861, 72152, 225502, 344118, 308013, 168279, 270245, 280677, 72393, 273821, 217716,
    84892, 197342, 259795, 217760, 7654, 275727, 163027, 134017, 301809, 228703, 262468, 233858,
    190876, 271864, 103263, 358561, 233873, 162234, 152442, 336443, 228725, 136834, 124739,
    338303, 323796, 294337, 187521, 96268, 254759, 286144, 282826, 297056, 348818, 274049, 352392,
    314768, 270842, 274960, 19055, 306788, 315802, 218025, 308202, 357214, 199175, 279355, 279497,
    303008, 37497, 277316, 358579, 317792, 346691, 277358, 358604, 239432, 316590, 179820, 315838,
    205049, 229078, 19594, 300020, 79777, 152657, 353955, 145300, 248410, 245945, 282888, 284013,
    172445, 280999, 354033, 151037, 134554, 279088, 213202, 221209, 176140, 81969]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 22280, 235619, 9138, 34170, 52746, 87, 27599, 29843, 22365, 54561, 91352, 37553, 83523,
    129944, 49490, 231399, 50717, 34231, 129379, 186, 48169, 82106, 9256, 89227, 219451, 161547,
    119996, 30994, 75749, 83105, 83163, 9443, 89261, 35353, 28345, 63523, 83226, 34809, 614,
    131041, 146660, 100769, 55266, 224206, 38535, 27622, 252606, 200888, 101072, 176318, 146784,
    219688, 195264, 55203, 85337, 345738, 173080, 279731, 172730, 160527, 10678, 240241, 226099,
    54596, 134096, 51649, 265803, 38591, 49888, 1052, 99705, 219656, 206082, 31635, 55336, 99579,
    28113, 10146, 89342, 91905, 219582, 41404, 236601, 56213, 1421, 183522, 63920, 173184, 248716,
    23286, 155474, 183021, 252627, 781, 170401, 85447, 1755, 98800, 196983, 104608, 285168,
    266343, 211351, 226348, 36178, 234979, 290799, 170729, 144496, 66720, 84235, 3948, 225842,
    55905, 55991, 175458, 1081, 55819, 114167, 1521, 87133, 48490, 219956, 215220, 302176, 112129,
    232687, 235970, 314641, 160638, 136654, 171090, 39153, 53301, 11584, 288940, 144899, 247344,
    248781, 252421, 226372, 12551, 57998, 177254, 181669, 58740, 258778, 286909, 223679, 3661,
    68574, 58867, 58904, 25660, 326528, 258851, 58556, 119258, 220236, 301689, 324887, 1370,
    76228, 41191, 38745, 265335, 164773, 89716, 171034, 1737, 243128, 225062, 42017, 119112,
    112266, 88979, 215413, 33907, 65256, 188761, 1833, 127725, 293949, 41441, 13008, 90037,
    258711, 101520, 101551, 25204, 11667, 38966, 131523, 121606, 237298, 102946, 284219, 92916,
    192243, 92953, 240839, 105192, 232639, 163098, 42450, 78325, 118214, 114538, 110075, 57405,
    207461, 170780, 128420, 112745, 146005, 267643, 93932, 114611, 196841, 36404, 112805, 265317,
    3007, 127877, 29197, 276414, 173578, 224209, 343902, 67044, 138711, 13712, 297650, 171505,
    196851, 253346, 279840, 147429, 121857, 36429, 4210, 92484, 221644, 281496, 24933, 67583,
    333552, 340715, 350005, 148394, 207585, 177672, 233048, 15693, 253559, 250379, 205746, 263560,
    341075, 358612, 249632, 253662, 212086, 330428, 278059, 233268, 116153, 183966, 49777, 227361,
    113169, 16303, 302255, 16351, 350985, 167355, 149558, 160125, 318469, 352864, 345668, 356671,
    358629, 311632, 299679, 346006, 341533, 275185, 140143, 44913, 270607, 273563, 323638, 343144,
    162967, 193599, 45469, 329046, 161462, 26422, 210515, 161499, 124118, 300346, 124330, 295737,
    304378, 263133, 95954, 311666, 344861, 326790, 60325, 352417, 72796, 283703, 79628, 96507,
    277216, 235875, 346609, 352320, 218059, 194219, 346497, 96827, 351205, 152634, 280900, 266293,
    97112, 187792, 27024, 299019, 61905]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [75376, 22397, 9186, 90926, 232007, 35265, 33579, 22436, 54988, 40910, 22649, 40955, 91384,
    40851, 23298, 31456, 33834, 214429, 76565, 89359, 235656, 27706, 37655, 158897, 183865, 22507,
    63258, 704, 377, 318456, 117998, 185132, 275108, 85426, 102515, 40317, 234846, 55605, 1220,
    294832, 188937, 25553, 132384, 89906, 88875, 80762, 55792, 164687, 34301, 129468, 247042,
    63831, 188692, 221535, 104807, 279807, 207101, 101154, 211975, 131813, 36170, 144344, 146597,
    28543, 289243, 138434, 337518, 66672, 128246, 112603, 238290, 177601, 134318, 223747, 289230,
    274907, 345878, 167249, 333924, 79230, 195727, 152342, 95096, 299739, 26697, 79496, 249895,
    334126, 184103]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [50680, 82022, 22331, 9107, 246894, 52911, 35265, 156, 90926, 22436, 234, 37263, 86010, 22528,
    22649, 119913, 54988, 9511, 91801, 40851, 400, 23298, 54915, 83295, 242817, 103411, 235656,
    22507, 23098, 247421, 27706, 38291, 103909, 23888, 101154, 92743, 207117, 63258, 1003, 234876,
    84050, 55792, 247042, 63831, 1196, 232647, 67603, 207101, 78033, 215629, 2377, 12214, 131813,
    57722, 252688, 83792, 39353, 191700, 185627, 337518, 128246, 293894, 132384, 106170, 258678,
    152197, 2943, 283101, 177601, 303797, 223747, 135346, 79230, 195727, 186859, 348139, 249895,
    240698, 184103]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [40275, 82022, 35265, 33579, 119832, 127234, 232007, 75910, 55041, 235656, 22507, 40955, 91801,
    91384, 236754, 33834, 214429, 1003, 31456, 37655, 89359, 23098, 119710, 9692, 40317, 117998,
    704, 294832, 275108, 85426, 102515, 315, 318456, 211017, 88875, 57645, 109712, 1220, 197427,
    67603, 2064, 242319, 191700, 81366, 132384, 225141, 4048, 1337, 85866, 260730, 55792, 23915,
    1196, 232647, 243243, 161272, 48502, 221535, 279807, 64921, 215629, 90023, 207117, 36170,
    144344, 146597, 337518, 66672, 112603, 132020, 256315, 258678, 145989, 4608, 215884, 42575,
    148080, 134318, 201723, 53210, 67122, 69670, 167249, 107417, 189364, 79230, 195727, 95096,
    340864, 299739, 307818, 295555, 303457, 7192, 297027, 26697, 79496, 298580, 343301, 160332,
    8407, 46671, 316564, 150744, 150753]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [50680, 82022, 156, 119913, 128, 91467, 31035, 55041, 37263, 75910, 83327, 9511, 520, 120150,
    232080, 22649, 117779, 91801, 699, 40317, 63831, 27706, 318456, 11053, 80284, 23098, 37655,
    242817, 315, 234876, 109712, 85426, 75656, 653, 85866, 57645, 23373, 202556, 247042, 1196,
    315101, 38192, 67601, 262130, 83792, 242319, 67813, 57488, 68660, 303797, 135346, 1433,
    247036, 197427, 232647, 104790, 243243, 48502, 279807, 248929, 225729, 2377, 12214, 90025,
    153301, 207117, 36170, 203632, 191676, 176825, 191700, 81366, 66672, 293894, 237958, 118275,
    138229, 177599, 2943, 43922, 237426, 186859, 95096, 340864, 307818, 295555, 351902, 178859,
    123822, 303457, 276967, 7593, 46671, 240698, 141386, 47265, 279577]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 22280, 50680, 52911, 9107, 246894, 9138, 34170, 52746, 87, 27599, 22365, 29843, 156, 54905,
    91352, 50717, 27706, 54561, 48169, 186, 37263, 231399, 315, 22528, 82106, 117779, 119913,
    22649, 234, 54988, 232080, 23098, 83327, 80284, 161547, 128, 34231, 100769, 9511, 83105, 9443,
    224206, 120150, 400, 28345, 226020, 9844, 30994, 158897, 274753, 88852, 219688, 55336, 282395,
    91801, 699, 23298, 31035, 75656, 63523, 262240, 614, 137255, 55266, 104321, 160527, 345738,
    176318, 34502, 38535, 9256, 146660, 224020, 27968, 183174, 38192, 195272, 35640, 290799,
    75910, 75784, 89227, 75749, 234876, 11053, 219582, 236601, 146784, 247036, 206086, 104392,
    101072, 80762, 38591, 23373, 1052, 247060, 99705, 28461, 241159, 54604, 104608, 54085, 165382,
    247421, 84235, 27622, 1370, 10419, 56213, 63920, 55991, 175458, 104535, 23888, 1196, 31442,
    219656, 54582, 1521, 87133, 11145, 1737, 154218, 119112, 88979, 302176, 67601, 65256, 188761,
    53301, 90023, 90037, 288940, 92743, 36178, 153156, 226372, 41482, 170729, 242319, 12533,
    57998, 128214, 191700, 57243, 112443, 66720, 106168, 170780, 57488, 3948, 2943, 68660, 303797,
    181883, 100813, 31288, 183522, 38745, 247042, 738, 232647, 104790, 51719, 64821, 64847,
    243243, 48490, 89716, 171034, 154105, 225062, 42017, 119757, 226271, 112266, 146911, 225729,
    242004, 293949, 39153, 39176, 2377, 12214, 262130, 195288, 13008, 137429, 131813, 211351,
    153301, 258711, 207117, 248781, 101534, 101551, 83792, 260763, 121606, 144496, 12551, 237298,
    39353, 284206, 32278, 112522, 15241, 66658, 25553, 307536, 293894, 232639, 112647, 286909,
    237958, 176926, 207461, 58904, 166842, 105480, 267643, 114611, 152197, 258851, 14729, 25726,
    105535, 48599, 171406, 3006, 127877, 4693, 106413, 13658, 219840, 224209, 84303, 67035, 67044,
    297650, 281496, 84007, 39738, 135346, 85717, 165962, 59126, 284580, 289225, 324887, 333552,
    348556, 340768, 78851, 307606, 303961, 183966, 29428, 302255, 350985, 192850, 5611, 167355,
    237663, 16565, 208218, 345969, 227935, 160051, 186859, 358629, 299679, 285742, 340864, 346006,
    140143, 162967, 287884, 256652, 45483, 17809, 161499, 124118, 352379, 71969, 193767, 326790,
    295812, 200542, 60397, 283703, 79628, 96507, 352320, 218059, 349235, 96827, 314729, 240698,
    152634, 280900, 141386, 351544, 352345, 47265, 27024]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [82022, 22331, 37553, 22436, 129379, 40851, 34809, 103411, 213687, 242817, 200888, 103909,
    91905, 49490, 219451, 63258, 38291, 23238, 63831, 206346, 101154, 35353, 84050, 64492, 55819,
    173184, 23286, 41404, 89290, 221535, 1833, 78033, 136654, 171090, 11584, 256281, 144899,
    252688, 234979, 252421, 146597, 67686, 105192, 238290, 14750, 58556, 283101, 265317, 177601,
    223732, 171505, 121857, 32597, 178531, 149432, 311632, 214406, 8448, 257818, 266293, 73311,
    299019]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [40280, 22331, 214878, 22436, 40851, 63484, 27564, 103411, 34809, 213687, 22466, 164591, 91467,
    34781, 1378, 103909, 206346, 235651, 63258, 98438, 23238, 63831, 28440, 76561, 38291, 163395,
    626, 2128, 55790, 64492, 1081, 1604, 81056, 248716, 89290, 76865, 1833, 266403, 323024,
    171112, 11584, 144899, 2496, 24000, 145915, 111653, 15293, 249308, 67686, 105192, 200932,
    58144, 177601, 219881, 118363, 211520, 346686, 149432, 212344, 17412, 344861, 96230, 8448,
    257818, 266293, 299019]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [82022, 37553, 103785, 103411, 83523, 34809, 127121, 55041, 91467, 242817, 34781, 200888,
    103909, 91905, 49490, 202556, 144962, 67813, 38291, 85866, 136209, 98519, 1433, 173184, 23286,
    41404, 173080, 164773, 76865, 184905, 1833, 171090, 171112, 11584, 258417, 144899, 67686,
    105192, 258778, 177599, 119262, 265317, 118363, 171505, 43762, 237426, 49777, 178531, 149432,
    212344, 295503, 256565, 311632, 17412, 268133, 59468, 276967, 344861, 257818, 266293, 299019]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 40280, 37300, 85307, 183234, 213687, 235651, 230670, 164591, 127121, 34781, 224959, 91467,
    200888, 23238, 243056, 252325, 98438, 38291, 63728, 1378, 98519, 173184, 1604, 109739, 81056,
    49977, 34935, 184905, 24388, 162670, 38911, 118363, 43762, 178531, 334867, 276967, 8448,
    299019]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [82022, 235619, 52746, 9138, 22355, 91352, 103805, 231399, 49490, 9219, 91384, 161547, 119832,
    91467, 55041, 9256, 315, 119913, 91426, 82192, 120150, 164293, 9443, 229982, 27805, 23098,
    34748, 188630, 37655, 214429, 224206, 75861, 119710, 55128, 653, 100658, 83105, 83230, 54628,
    103785, 237867, 200888, 50240, 40317, 614, 49881, 109690, 164489, 30085, 318456, 257337,
    91801, 173080, 80284, 261603, 27622, 99579, 55266, 86652, 146784, 263227, 64132, 85426,
    287226, 164450, 57645, 1279, 10365, 135066, 219656, 240241, 134591, 51649, 1151, 48450, 23373,
    55684, 10977, 219582, 176359, 85866, 225842, 265803, 38591, 109712, 89578, 236601, 183021,
    10737, 207117, 1015, 1337, 129453, 101072, 236697, 64027, 30161, 173184, 31442, 155474,
    161272, 188761, 39186, 195288, 211351, 234910, 101551, 25204, 232041, 11667, 56204, 183522,
    161040, 232647, 243243, 48502, 119757, 309553, 146911, 279807, 127725, 39153, 28886, 171141,
    13008, 90025, 80898, 101520, 176484, 249330, 165382, 54623, 40446, 191676, 260763, 163547,
    3661, 93209, 67902, 155352, 166465, 309402, 10146, 1052, 104456, 1433, 41191, 41312, 1260,
    23146, 1521, 35870, 35743, 98800, 36128, 226271, 88979, 302176, 215413, 67601, 235970, 33907,
    248929, 64921, 41552, 103968, 144262, 31868, 241253, 57722, 303399, 66535, 85408, 248781,
    121298, 41652, 131523, 138400, 242319, 176825, 191700, 66672, 128270, 66720, 132020, 92415,
    58904, 138229, 114611, 206634, 119262, 171406, 4048, 48846, 170800, 177103, 123095, 85489,
    123114, 113892, 42883, 156442, 42958, 177655, 68829, 303657, 265301, 221644, 98519, 91896,
    38745, 207055, 159058, 1737, 215220, 225062, 119112, 56271, 41441, 153301, 166101, 232978,
    162670, 234979, 57809, 237306, 98859, 14263, 286876, 112603, 57286, 121632, 87476, 4448,
    281793, 35813, 110075, 155333, 3681, 110142, 58336, 57405, 106170, 145015, 67813, 253190,
    54472, 266955, 262549, 128420, 25656, 130086, 146005, 4608, 221841, 177599, 114630, 265317,
    114667, 226939, 220226, 127877, 39578, 115339, 83956, 115390, 138711, 3041, 297650, 42805,
    279840, 114774, 147429, 33789, 316409, 123059, 201479, 278006, 348542, 183660, 317310, 181604,
    257390, 66347, 132528, 278849, 66356, 112488, 77750, 115460, 115533, 92484, 281496, 84007,
    181883, 59126, 284822, 203718, 165108, 4821, 176739, 173314, 250379, 282405, 339835, 311985,
    222739, 358612, 82770, 297840, 279965, 69670, 212086, 201357, 183966, 237426, 257722, 16238,
    16351, 5447, 263775, 148971, 154638, 16565, 192977, 16608, 174220, 52266, 174251, 320776,
    107548, 116750, 44461, 52277, 172956, 315387, 94701, 196314, 16928, 129752, 240582, 59243,
    318469, 317639, 238805, 299660, 295503, 312224, 340044, 305316, 346006, 190716, 345072,
    307818, 285791, 295555, 305337, 257768, 258012, 178859, 186991, 273563, 193402, 328310,
    321862, 343144, 59867, 162967, 123822, 228268, 6900, 45444, 45469, 276943, 358646, 315570,
    210515, 303457, 7192, 276967, 161499, 178977, 150015, 259662, 71942, 280566, 300346, 193767,
    182440, 276998, 343224, 232263, 349085, 273773, 152795, 220915, 168225, 146254, 266511,
    228578, 287188, 124312, 72361, 346599, 263133, 358662, 124449, 203379, 72808, 18951, 352320,
    30708, 283829, 46671, 310254, 318382, 316564, 347043, 248374, 354574, 311681, 125865, 97112,
    169324, 187840, 61905]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [40275, 22280, 29843, 33531, 27599, 34170, 50717, 37553, 129944, 22507, 82106, 219460, 235656,
    83523, 127234, 75910, 186, 219451, 40955, 55098, 35353, 80373, 173112, 102515, 34809, 151950,
    103412, 48235, 31414, 49544, 38775, 129379, 33834, 252606, 183241, 85337, 89342, 23915,
    197427, 38535, 279731, 48169, 9692, 89409, 78177, 55336, 1421, 10678, 219688, 195264, 131617,
    80497, 196983, 1833, 226348, 65879, 172730, 260728, 1220, 55819, 188692, 120226, 76660,
    265335, 314641, 144899, 170729, 12551, 57998, 286909, 225141, 132502, 203711, 14949, 270345,
    83307, 1370, 56209, 49888, 175458, 1081, 91905, 23286, 41404, 275326, 219956, 171034, 104608,
    65256, 12123, 35934, 136654, 31711, 266343, 90037, 288940, 36178, 252421, 161639, 121606,
    144496, 181669, 81366, 256315, 42450, 223679, 118214, 58846, 258678, 211342, 324451, 249347,
    49718, 258851, 276414, 173578, 67044, 13712, 53210, 67122, 121857, 42857, 32474, 175609,
    248723, 36479, 203453, 30523, 339792, 106649, 191779, 41966, 215951, 222071, 190350, 4210,
    190049, 257123, 225238, 227361, 107415, 227482, 267914, 263928, 251938, 344048, 291414,
    352864, 356671, 358629, 311632, 299679, 299739, 204504, 172030, 124118, 172120, 281946, 72242,
    298449, 319508, 356085, 328912, 304378, 297027, 298580, 344861, 326790, 343301, 46304, 79628,
    96507, 194219, 266293, 284985, 125913, 97130, 299019]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [21, 22280, 50680, 87, 27599, 29843, 156, 54561, 50717, 128, 37553, 82106, 129944, 186, 50786,
    48169, 75910, 75749, 80373, 232080, 83327, 109580, 83163, 31414, 89261, 258487, 9321, 151950,
    243056, 75656, 252606, 89342, 237274, 699, 170346, 281, 85337, 11053, 10678, 131370, 38192,
    170225, 279731, 119996, 172730, 55336, 55203, 56213, 41404, 38535, 196983, 112129, 226348,
    83792, 83498, 185765, 31797, 55819, 91905, 315101, 99678, 197427, 86957, 89377, 265337,
    206347, 184905, 105010, 232687, 171112, 285168, 262130, 144899, 28495, 170729, 286909, 3948,
    87341, 36429, 270345, 24896, 34781, 234876, 136209, 63920, 55991, 175458, 1196, 195272, 76660,
    131617, 48490, 171034, 42017, 25111, 104608, 101022, 225729, 258711, 203632, 42450, 114539,
    237958, 118275, 68574, 3811, 58867, 170780, 112745, 267643, 57488, 258851, 2943, 261298,
    129528, 303797, 173578, 106413, 67044, 118363, 13712, 253346, 248723, 106649, 215951, 222071,
    225804, 284554, 271346, 16301, 223919, 265824, 251948, 344048, 123791, 172030, 124118, 281946,
    36751, 157910, 298449, 319508, 308044, 7593, 79628, 96507, 194219, 96827, 351205, 351544,
    340854, 306885, 97134, 27024, 299019]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [75376, 21, 30934, 33531, 35265, 83095, 127234, 37553, 164333, 55098, 131071, 9492, 22466,
    258487, 9321, 252606, 151950, 243056, 261789, 161553, 38774, 55065, 76007, 49544, 89342,
    160506, 80497, 34781, 219688, 127121, 50998, 31797, 159014, 30178, 53039, 86957, 66554,
    210205, 185765, 33834, 172722, 382, 260728, 49888, 127417, 10173, 41375, 1220, 188692, 89409,
    41404, 315101, 265337, 206347, 196983, 2376, 14198, 2398, 84134, 120650, 78177, 242131,
    112683, 87501, 129528, 68778, 118363, 53210, 270345, 41966, 63337, 175458, 55817, 1480,
    129468, 35576, 56021, 99678, 1715, 159151, 287332, 25111, 104630, 171112, 31711, 34388,
    288940, 144899, 12322, 28487, 201628, 51950, 223679, 105424, 67122, 121857, 36425, 24746,
    122569, 24764, 203453, 30522, 339792, 177175, 284554, 40574, 202770, 148540, 341895, 119366,
    161139, 345889, 107415, 186546, 309547, 128846, 172030, 239080, 259693, 280577, 331579, 81826,
    281946, 153688, 72246, 86150, 356211, 356085, 46304, 343392, 297087, 324601, 33143, 248427,
    49242, 169127, 284985, 125913, 97426]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [21, 257012, 40275, 50680, 156, 29843, 35265, 27599, 50717, 50786, 127234, 219460, 54841, 22506,
    30046, 232080, 37553, 186, 55098, 258487, 75910, 111545, 183241, 261764, 243056, 9321, 9492,
    231702, 160506, 699, 261789, 38774, 279731, 27765, 55336, 163081, 170346, 86957, 232515,
    109580, 55203, 49544, 11053, 55315, 170225, 302543, 127121, 52912, 34781, 31797, 247060,
    55817, 117868, 30178, 56021, 188692, 55440, 241157, 131617, 265337, 154105, 112129, 101486,
    11598, 2376, 83498, 170729, 286909, 237958, 303797, 118363, 36429, 308892, 55065, 83327,
    172722, 104392, 101428, 129468, 104535, 195272, 76660, 48490, 171034, 42017, 147222, 171112,
    262130, 128055, 101560, 41482, 51511, 93744, 67792, 48750, 170780, 166842, 249347, 49718,
    320564, 3006, 129528, 24660, 67044, 138277, 232931, 291033, 24746, 77661, 186070, 215951,
    195393, 105791, 271354, 202770, 212122, 320405, 148783, 16301, 161139, 116555, 227482, 223919,
    178349, 294133, 91238, 300959, 239047, 322414, 172030, 259693, 36751, 72242, 356211, 316743,
    194306, 150886, 248427, 340854, 306885, 97134]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 50680, 52911, 9107, 37300, 52746, 9138, 27599, 22355, 85307, 29843, 156, 50786, 128, 48169,
    91352, 186, 9219, 50717, 91467, 22528, 231397, 315, 35517, 119913, 9386, 161547, 117779, 9321,
    91426, 232080, 80284, 83327, 31414, 109580, 224206, 82106, 82192, 258487, 75861, 50986, 75656,
    111545, 270121, 170172, 22466, 75720, 55336, 170346, 9256, 75910, 9492, 34748, 699, 88852,
    134069, 134083, 318456, 63728, 49881, 257840, 75749, 34781, 55845, 263227, 200888, 243056,
    247060, 117868, 81056, 109690, 146784, 279731, 127121, 183522, 104535, 163081, 183172, 38192,
    48271, 23373, 101115, 195272, 35640, 11667, 145848, 37655, 11053, 85866, 100813, 56209,
    136209, 1052, 64027, 173184, 31442, 23144, 170225, 76660, 302543, 154105, 112129, 265358,
    184905, 215413, 101486, 211351, 54085, 83792, 83498, 303797, 118363, 234876, 31797, 31288,
    101072, 10419, 98519, 101428, 48460, 55991, 41312, 56021, 89578, 109739, 161040, 265337,
    111254, 51328, 165153, 48490, 171034, 119757, 105010, 33907, 285168, 262130, 171141, 258417,
    56757, 80898, 188917, 207117, 101551, 153156, 163547, 251788, 237958, 106168, 320564, 57488,
    87341, 29197, 67044, 291033, 36429, 122586, 308892, 42883, 123218, 215951, 222071, 77750,
    177655, 225185, 303657, 43762, 104392, 129453, 1433, 241157, 131617, 164773, 64821, 1708,
    225062, 42017, 147222, 247290, 67601, 173713, 207086, 171112, 12214, 13008, 103968, 24388,
    258711, 85408, 203632, 36178, 232041, 2047, 260763, 170729, 286909, 93752, 92415, 102251,
    258694, 170780, 166842, 105480, 66941, 267643, 13598, 14729, 261298, 68660, 226943, 3006,
    4039, 173578, 219840, 191996, 39578, 38911, 24093, 105541, 67035, 87576, 222329, 138711, 3041,
    42805, 114758, 114774, 147700, 33789, 166465, 77661, 348542, 85491, 123114, 181604, 257390,
    35014, 284554, 106726, 81552, 281496, 39738, 59126, 284581, 289225, 176734, 43922, 250379,
    115986, 358612, 171797, 212116, 320405, 210310, 225238, 52221, 216529, 116397, 16301, 192850,
    70167, 116555, 227482, 223919, 16565, 192977, 174251, 320778, 320788, 116750, 44461, 333024,
    52277, 94651, 294133, 315387, 16928, 157131, 208218, 345969, 171943, 157233, 251262, 45309,
    321862, 59867, 123791, 45408, 256652, 358681, 305407, 144045, 276967, 161499, 124118, 315626,
    352379, 182440, 39825, 280612, 36751, 349085, 146254, 228578, 308044, 140743, 296877, 199122,
    316743, 19268, 46671, 146292, 240698, 152634, 323925, 141386, 347043, 194306, 19790, 340854,
    97134, 352345, 27024, 169324]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [22280, 34162, 235619, 87, 37263, 31035, 119832, 49490, 9443, 9511, 83105, 55041, 30085, 173183,
    38347, 219656, 83163, 653, 27805, 282395, 155474, 38535, 146911, 34227, 164293, 50242, 10146,
    225842, 63920, 41191, 175458, 54582, 236601, 176359, 89377, 23056, 88979, 225729, 293949,
    3661, 207461, 84235, 265317, 113892, 24896, 38591, 1521, 82243, 226271, 232687, 56271, 2377,
    144262, 288940, 226372, 41482, 15384, 185765, 58904, 114611, 3948, 258851, 171406, 129528,
    106413, 297650, 253346, 123095, 183660, 220328, 309402, 132528, 181883, 183966, 302255,
    154638, 237663, 214139, 116784, 344048, 162967, 287884, 45469, 225320, 211671, 334867, 193767,
    79628, 314729, 213105, 351544, 299019, 61905]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [40280, 22280, 246894, 34162, 87, 27706, 37263, 9443, 9511, 30085, 31035, 173183, 249172, 38347,
    235651, 1378, 23238, 219656, 38535, 164591, 22506, 75786, 282395, 224020, 88979, 2142, 1221,
    41190, 54582, 236601, 28461, 23056, 146911, 215704, 92208, 252325, 183660, 24896, 98438,
    34227, 260705, 38591, 63920, 32181, 1604, 23888, 117989, 1521, 54604, 82243, 49977, 154218,
    207030, 261396, 226271, 112266, 56271, 25133, 225729, 242004, 287300, 2377, 76920, 215665,
    226372, 41482, 127877, 4693, 53465, 106413, 138277, 297650, 34014, 32508, 192028, 220328,
    309402, 132528, 35033, 237695, 166663, 324887, 167083, 183966, 29428, 302255, 214139, 227682,
    263928, 116784, 208203, 178531, 227935, 334867, 193767, 316920, 79628, 346609, 130838]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [257012, 235619, 54841, 37263, 54905, 119832, 9839, 55128, 90931, 235651, 9443, 83226, 249172,
    653, 31001, 22506, 219656, 64381, 91384, 232515, 83163, 229982, 63528, 54628, 173183, 119710,
    183241, 257337, 1378, 55945, 176359, 249330, 85824, 164293, 50242, 261789, 28393, 1221, 41191,
    55684, 129468, 236601, 155474, 309553, 101560, 3661, 34227, 225842, 38591, 91896, 1480,
    117989, 1521, 86957, 159058, 266935, 88979, 56271, 25133, 2376, 128055, 92726, 163325, 243580,
    306213, 49718, 4608, 243657, 265317, 127877, 129528, 138277, 232931, 183660, 14982, 132528,
    105791, 183966, 148783, 107548, 116784, 146509, 225320, 354010, 259693, 320966, 232263,
    261145, 150886, 248427, 130838, 61905]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [40280, 235619, 257012, 9164, 37829, 37263, 281, 119832, 31035, 54841, 9511, 90931, 235651,
    75786, 31001, 10046, 249172, 40910, 22506, 38347, 91718, 232515, 282395, 146443, 1378, 55945,
    173183, 183241, 63528, 64381, 203608, 231380, 38535, 165283, 34227, 164293, 50242, 261789,
    2142, 28393, 1221, 41190, 258535, 215704, 87586, 34014, 54628, 76555, 1337, 260705, 38591,
    91896, 1480, 129468, 102536, 117989, 49977, 266935, 56271, 25133, 12981, 225729, 293951, 2376,
    76920, 173403, 226372, 129528, 106413, 232931, 32508, 183660, 132528, 105791, 263928, 259693,
    320966, 150874, 150886]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [9069]
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 1, -2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c44c0 : List Nat :=
  [8, 21, 63092, 22466, 54841, 75549, 103805, 91384, 80239, 9321, 9328, 119947, 127274, 54905,
    91467, 232080, 258487, 127161, 9256, 119832, 22506, 161547, 129886, 242811, 231397, 119913,
    232515, 127121, 9492, 131578, 22606, 55065, 164293, 34794, 326, 31106, 185087, 152878, 9839,
    164359, 144391, 261789, 318456, 75861, 63445, 170014, 176291, 183241, 50242, 197602, 41079,
    297194, 120025, 176344, 263227, 64224, 236071, 275759, 1480, 35576, 279040, 131614, 76660,
    85824, 215163, 38728, 23885, 53039, 64045, 10049, 33680, 164489, 99678, 38774, 86957, 222249,
    161040, 48460, 76784, 30161, 163081, 10885, 31621, 183172, 48475, 49881, 109690, 173149,
    89089, 120397, 206018, 10501, 23373, 1260, 89578, 91748, 10737, 99951, 225842, 56105, 111123,
    23144, 38920, 55931, 160506, 237885, 129453, 56194, 164668, 236697, 120436, 120428, 80791,
    34450, 80557, 31797, 231692, 41312, 136921, 56021, 55905, 23817, 173184, 129468, 136209,
    91019, 27847, 51056, 117868, 143113, 55945, 28393, 101399, 98519, 111575, 1433, 52820, 2215,
    98778, 165247, 25111, 261793, 3315, 84107, 243265, 89761, 185502, 34372, 134160, 240317, 1913,
    252699, 28487, 121328, 35756, 185931, 29021, 54623, 203675, 183572, 56411, 147164, 137802,
    188991, 224314, 1337, 91896, 203850, 64821, 11145, 238009, 207055, 159151, 48490, 311026,
    242228, 171065, 33907, 161743, 101486, 41537, 173713, 283008, 41552, 12981, 15167, 12158,
    2398, 98565, 90025, 128055, 166088, 24388, 66554, 81275, 101096, 41420, 80594, 80822, 196999,
    65717, 53264, 56271, 160624, 171112, 23642, 2376, 171141, 162408, 153301, 57722, 131103,
    80898, 85408, 247344, 65350, 2565, 65403, 57809, 272341, 119167, 78325, 14550, 185779, 113868,
    112710, 67792, 154193, 83905, 37422, 59017, 87576, 118363, 138711, 138277, 29236, 3060,
    220298, 114774, 263103, 92420, 192028, 341687, 156649, 201577, 122751, 42958, 152284, 238270,
    177655, 114922, 112960, 52993, 160695, 133840, 30289, 164773, 39186, 281772, 166127, 290445,
    103609, 42446, 132020, 39447, 272924, 242131, 35813, 222440, 122953, 122254, 128348, 138178,
    185765, 2862, 243877, 148016, 166789, 67829, 41781, 122992, 235821, 67902, 88754, 221841,
    36388, 243657, 66941, 249515, 253078, 87317, 166884, 68660, 226943, 201697, 52858, 289288,
    129528, 112821, 303797, 287292, 115339, 4048, 13679, 78541, 41888, 200797, 232931, 78566,
    42805, 12770, 118397, 36425, 173890, 78598, 122586, 175611, 123069, 123084, 188741, 183660,
    123168, 24764, 171586, 242045, 29288, 200957, 39097, 132528, 323395, 177451, 278849, 320260,
    118401, 166610, 35041, 66398, 15031, 15124, 43000, 29393, 201012, 134325, 136793, 99069,
    87476, 281793, 155335, 185741, 138218, 2868, 36375, 119174, 67813, 156223, 181780, 267617,
    41820, 4608, 171376, 58524, 15461, 210876, 54170, 261298, 87341, 191977, 53465, 66153, 66194,
    191996, 91121, 84302, 14800, 67014, 171520, 48871, 155973, 247613, 170800, 278006, 348542,
    30500, 30522, 143273, 317310, 77050, 284554, 52143, 81552, 247660, 289225, 176734, 334377,
    250379, 214457, 358698, 240488, 295235, 210262, 186461, 263604, 190456, 15943, 204082, 101922,
    90518, 167016, 244236, 263661, 256426, 227332, 212122, 257722, 214472, 107274, 265526, 148783,
    235231, 313399, 304094, 171825, 244370, 238652, 204238, 273149, 44299, 5487, 44332, 167280,
    70167, 304131, 113195, 195629, 116630, 357548, 272604, 44382, 295330, 149080, 174220, 16652,
    320764, 175939, 307779, 44415, 341094, 320788, 186525, 44461]
private theorem eq44c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -1, -2) (1, 1, 0)
  c44c0 = m44c0 := by decide +kernel
private noncomputable def c44c450 : List Nat :=
  [287646, 167498, 309002, 182183, 333024, 107565, 275438, 354134, 172773, 341493, 328596, 272611,
    291454, 99220, 44616, 214171, 358715, 16960, 16981, 352550, 341166, 256513, 259343, 336902,
    328295, 162600, 317592, 167799, 100176, 44782, 227971, 99263, 339982, 285791, 6061, 291711,
    358466, 213891, 44829, 268165, 44837, 251365, 305337, 214515, 257768, 44956, 309954, 358499,
    186991, 132728, 268262, 346904, 187020, 244893, 273563, 358727, 274826, 204525, 210408,
    355609, 204597, 146509, 276844, 358738, 204627, 233696, 358681, 306595, 313468, 217282,
    258050, 354010, 308753, 265843, 329519, 157689, 157707, 233767, 298266, 306669, 128846,
    315570, 71835, 299919, 174477, 17908, 178977, 183721, 259662, 259693, 71942, 323690, 316244,
    71969, 280566, 350651, 182440, 331579, 320966, 228471, 102040, 354027, 232263, 244989, 72154,
    212729, 356064, 285936, 336428, 72242, 220915, 288139, 168220, 146254, 228578, 290532, 189560,
    254507, 315644, 268550, 140743, 214650, 95818, 158080, 174607, 179124, 7494, 72468, 46155,
    310068, 332698, 302130, 251392, 124487, 7825, 190876, 304401, 268753, 236050, 252066, 125088,
    358764, 270842, 199038, 8202, 242520, 154912, 283829, 61454, 343416, 228946, 203003, 158504,
    355560, 54309, 318382, 73113, 292283, 19415, 348894, 205064, 150886, 358770, 187645, 301299,
    49193, 50052, 286324, 248410, 229215, 20082, 277523, 174932, 169181, 183133, 281070, 304590,
    8848, 61781, 130838, 33235, 151064, 187840, 8962, 332797]
private theorem eq44c450 : m44c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -1, -2) (1, 1,
  0) c44c450 = m44 := by decide +kernel
private theorem eq44 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -1, -2) (1, 1, 0)
  (c44c0 ++ c44c450) = m44 := (fastChain eq44c0 eq44c450)
private noncomputable def c45 : List Nat :=
  [75376, 235619, 80199, 35265, 30934, 22355, 27503, 91445, 164240, 22450, 90931, 229982, 31322,
    315, 63367, 9219, 130026, 9443, 127144, 131071, 214863, 203544, 202232, 85426, 55098, 252606,
    33545, 37655, 83226, 131706, 63461, 232382, 28102, 317403, 99579, 235646, 82192, 41034,
    164333, 257337, 10966, 164450, 161553, 64119, 120206, 40930, 85322, 173080, 80561, 172722,
    358, 441, 127683, 10173, 64027, 30178, 176359, 279019, 1015, 48379, 10220, 219923, 219582,
    76415, 41308, 161250, 49544, 223587, 52989, 86843, 1099, 10977, 12322, 200890, 135066, 127417,
    64186, 76816, 76846, 1316, 155699, 11598, 14198, 220026, 289141, 260859, 101551, 25204,
    186282, 285218, 68829, 243084, 80305, 85866, 101428, 75902, 104456, 249239, 41191, 55684,
    188692, 112098, 76648, 232647, 98800, 28819, 92655, 165293, 279807, 80876, 171086, 173388,
    120775, 207117, 232978, 86068, 41652, 176484, 165382, 220073, 260763, 163547, 3536, 25301,
    84191, 15361, 32020, 13426, 87501, 210205, 92415, 57405, 48623, 220226, 68778, 28329, 68186,
    87586, 33789, 24746, 24777, 32527, 257390, 13922, 36109, 48910, 177175, 123284, 303657,
    105791, 284822, 201738, 40574, 48434, 57645, 55792, 88921, 31442, 262531, 159058, 311882,
    119757, 302176, 98651, 80833, 65734, 13008, 103968, 34388, 143136, 343847, 290824, 92760,
    248781, 162670, 232041, 42183, 201628, 192291, 51950, 213752, 14530, 66879, 110142, 226603,
    2839, 78369, 43856, 223443, 230114, 3041, 340127, 144573, 240992, 122569, 171549, 156405,
    203453, 82449, 181604, 13904, 207341, 81607, 281496, 220370, 104032, 94138, 4315, 247677,
    32154, 159662, 36532, 94538, 160984, 189219, 15976, 358612, 119366, 5404, 345889, 192926,
    167335, 16565, 355014, 149038, 192977, 16608, 331331, 356871, 116750, 347698, 52277, 331468,
    172956, 91238, 167605, 358414, 273369, 355061, 290499, 358482, 258012, 352566, 135464, 45045,
    208456, 298280, 210515, 71787, 7192, 161499, 217467, 332119, 280577, 87996, 81836, 323131,
    153688, 157962, 290252, 273773, 124208, 288122, 168225, 266511, 356211, 284696, 124312, 72361,
    270245, 72374, 18260, 124449, 212898, 46370, 348818, 18951, 18981, 316564, 266549, 308289,
    300020, 358249, 274140, 145461, 153455, 248427, 284013, 331104, 354033, 125913, 176140,
    158834]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -1, -4) (1, 1, 0) c45
  = m45 := by decide +kernel
private noncomputable def c46 : List Nat := [9069]
private theorem eq46 : m45 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -1, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [257012, 246911, 50717, 156, 91352, 232484, 27765, 249172, 33567, 9356, 127234, 231702, 169962,
    83095, 86792, 206922, 63169, 63528, 104163, 30046, 188630, 50906, 175642, 55845, 699, 23159,
    23664, 224206, 99640, 111545, 86045, 131617, 211351, 3661, 75910, 31076, 53937, 34748, 11053,
    243056, 215138, 76810, 247060, 117989, 109978, 236601, 64132, 30328, 55315, 767, 265337,
    321792, 147222, 247288, 57662, 78102, 198052, 308892, 27681, 34781, 82328, 120321, 183522,
    248896, 100960, 119740, 104535, 219656, 146846, 35870, 111254, 117898, 82552, 215220, 35743,
    266935, 42017, 65162, 112129, 265358, 207086, 262130, 171126, 241253, 144881, 188917, 54085,
    101560, 2047, 65824, 302574, 271143, 114539, 237958, 39034, 121775, 24722, 32474, 42883,
    32074, 41945, 14982, 243827, 67335, 177164, 195393, 29340, 30541, 59126, 202770, 5447, 116555,
    149041, 332448, 119658, 107548, 322200, 358786, 300959, 358808, 233798, 145116, 36751, 302853,
    344118, 72393, 356718, 229078, 150874, 194306, 96911, 169324]
private theorem eq47 : m45 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -3, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [9069]
private theorem eq48 : m45 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -1, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat := [9069]
private theorem eq49 : m45 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -3, -8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 20 30 m49 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [257012, 80199, 37300, 22365, 27503, 50717, 22450, 90931, 246911, 91352, 156, 129394, 104163,
    169962, 198, 33567, 99545, 22820, 249172, 83095, 50906, 9210, 50786, 315, 235651, 80284,
    27681, 203544, 111545, 130026, 28102, 231702, 82058, 109580, 88852, 653, 175642, 37655,
    188630, 270121, 153259, 85426, 31322, 53937, 63528, 83187, 22528, 34781, 317401, 119710,
    82192, 134083, 75910, 1221, 64027, 63728, 75720, 63367, 50233, 699, 170346, 172722, 127683,
    23664, 247060, 104535, 64381, 99601, 64119, 173080, 173183, 27632, 1015, 55845, 1316, 257840,
    279019, 231380, 10974, 31288, 260705, 24298, 64186, 76415, 909, 86045, 441, 170172, 75902,
    223587, 86843, 23479, 794, 35640, 129503, 258535, 78102, 165408, 101428, 243056, 119740, 1099,
    10046, 23293, 117989, 109978, 195272, 41308, 302543, 49979, 154083, 197283, 311882, 119757,
    257358, 165283, 276283, 166695, 133698, 92726, 261487, 143285, 232978, 249073, 251788, 12740,
    59068, 10009, 226144, 120321, 100960, 88921, 38767, 10220, 31442, 120484, 146846, 265337,
    155827, 65162, 112129, 92655, 98651, 247288, 92686, 65264, 207086, 171086, 207094, 173388,
    262130, 171126, 57662, 13008, 103968, 82276, 56336, 162670, 163325, 11627, 232041, 196788,
    78134, 260763, 163547, 210767, 191374, 114539, 58295, 32020, 267592, 175738, 276505, 163621,
    210861, 93976, 3006, 128508, 290683, 114758, 308892, 323618, 132523, 186070, 285218, 123284,
    115516, 30541, 68863, 171727, 325507, 174014, 48434, 134591, 243084, 11053, 85866, 100813,
    55711, 57645, 76816, 76648, 241157, 111254, 117898, 266935, 247262, 197727, 65180, 87389,
    147222, 25133, 65331, 232410, 144881, 188917, 54085, 207117, 236583, 220073, 225104, 243580,
    143354, 39034, 93744, 238103, 144021, 14601, 110142, 106168, 48721, 121711, 320564, 119262,
    156286, 323604, 41863, 159248, 48623, 106359, 121775, 78514, 115357, 222329, 3041, 87586,
    33789, 24722, 123114, 42883, 240853, 32527, 171634, 181610, 41947, 257390, 35014, 106617,
    14982, 13922, 106671, 78698, 114893, 225185, 303657, 105791, 29340, 159616, 138320, 148238,
    106844, 82725, 59126, 284822, 77881, 186125, 15777, 113112, 358612, 329834, 279961, 338194,
    216484, 210310, 70039, 116397, 309777, 257408, 192850, 157042, 107373, 167274, 116555, 16565,
    192977, 339274, 193031, 247691, 332448, 356871, 116750, 334628, 287674, 167510, 331464,
    332566, 167643, 174298, 238763, 345969, 116938, 149391, 357018, 94808, 315444, 350597, 358480,
    123553, 358822, 128790, 352566, 135464, 349459, 351919, 339895, 221998, 193509, 45408, 354383,
    287884, 59917, 307905, 358808, 273667, 36751, 286948, 323131, 302853, 273773, 344118, 95740,
    72393, 204736, 124406, 7654, 354430, 292078, 299459, 348818, 168555, 230322, 353518, 150617,
    183474, 141255, 172281, 168807, 73079, 224709, 150834, 150874, 194306, 96911, 189675, 187608,
    290079, 179937, 145300, 169324, 151087, 350365]
private theorem eq50 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -3, -4) (1, 1, 0) c50
  = m50 := by decide +kernel
private noncomputable def c51 : List Nat :=
  [75376, 50680, 35265, 52911, 235619, 91445, 40910, 164240, 9219, 83226, 9356, 206922, 41034,
    63183, 232484, 9443, 131700, 257337, 29843, 30178, 23159, 86663, 23057, 103768, 127144,
    202236, 35517, 219923, 247010, 258417, 33545, 9386, 99640, 55098, 249239, 76846, 176359,
    55315, 131617, 154105, 211351, 222572, 173578, 40930, 200888, 164756, 224968, 55684, 188692,
    30328, 159058, 105097, 155608, 2241, 309553, 147442, 279807, 11598, 290824, 145848, 223443,
    68778, 28329, 291033, 186282, 170492, 67335, 177164, 215951, 36109, 115533, 251237, 119366,
    347243, 167335, 174251, 119658, 331331, 358786, 233798, 157962, 308044, 248427]
private theorem eq51 : m50 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -5, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [50680, 27434, 9107, 9164, 52911, 235619, 37829, 164240, 50696, 186, 27599, 9356, 37263, 37323,
    127144, 206922, 54337, 103768, 31414, 82085, 75786, 86663, 170201, 29843, 9386, 34227, 224968,
    1378, 56209, 23159, 40930, 131700, 48271, 117884, 203580, 155495, 131617, 75749, 225988,
    35517, 55336, 200888, 127542, 2142, 160948, 128037, 77322, 215704, 67044, 238248, 136195,
    1362, 38591, 249239, 219923, 102536, 55770, 767, 28811, 171034, 235971, 3391, 258417, 211351,
    258711, 145377, 203632, 145848, 170780, 267643, 14729, 223443, 153366, 24706, 291033, 34014,
    25779, 170492, 270350, 67335, 215951, 252373, 4821, 119366, 253819, 227532, 174251, 294133,
    331021, 348412, 225320, 259670, 157962, 145658, 7940, 303008, 245945]
private theorem eq52 : m50 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -7, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [9069]
private theorem eq53 : m50 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -5, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [75376, 50680, 27434, 35265, 30934, 75405, 37829, 246894, 50733, 37323, 251517, 9917, 146443,
    50696, 23470, 82085, 9386, 103768, 52557, 158933, 215169, 30178, 33545, 41190, 117884, 203580,
    170201, 258417, 57800, 63275, 34748, 358, 252676, 76214, 86879, 219923, 243051, 309555,
    137347, 25184, 39489, 29843, 35517, 75658, 224968, 136195, 164731, 102536, 55770, 188692,
    120206, 120510, 55315, 767, 159058, 89651, 279807, 14198, 128037, 77322, 145377, 2507, 147272,
    30250, 43349, 106116, 153366, 68778, 24706, 153200, 170829, 200442, 261939, 115631, 93467,
    119366, 253819, 208035, 183979, 345889, 267925, 119659, 331331, 100487, 264179, 128804, 84742,
    71787, 233798, 259670, 124082, 30664, 266511, 145658, 237221, 7940, 248427]
private theorem eq54 : m50 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -7, -8) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9069]
private theorem eq55 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -1, -4) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [9069]
private theorem eq56 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -3, -4) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,7,-8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,5,-8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,7,-8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,5,-8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,3,-4) (1,1,0) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,3,-8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,1,-8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,3,-8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,1,-8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,1,-4) (1,1,0) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,7,-8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,5,-8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,7,-8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,5,-8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,3,-4) (1,1,0) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,3,-8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,1,-8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,3,-8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,1,-8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,1,-4) (1,1,0) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,1,-2) (1,1,0) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-1,-8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-3,-8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-1,-8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-3,-8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-1,-4) (1,1,0) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-5,-8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-7,-8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-5,-8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-7,-8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-3,-4) (1,1,0) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-1,-8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-3,-8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-1,-8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-3,-8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-1,-4) (1,1,0) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-5,-8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-7,-8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-5,-8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-7,-8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-3,-4) (1,1,0) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-1,-2) (1,1,0) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done43 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,1,-2) (1,1,0) R04.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq43
    sp43
private theorem done46 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-1,-8) (1,1,0) R04.union m45 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-3,-8) (1,1,0) R04.union m45 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-1,-8) (1,1,0) R04.union m45 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-3,-8) (1,1,0) R04.union m45 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq49
    sp49
private theorem done45 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-1,-4) (1,1,0) R04.union m44 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq45 done46 done47
    done48 done49
private theorem done51 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-5,-8) (1,1,0) R04.union m50 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-7,-8) (1,1,0) R04.union m50 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-5,-8) (1,1,0) R04.union m50 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-7,-8) (1,1,0) R04.union m50 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq54
    sp54
private theorem done50 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-3,-4) (1,1,0) R04.union m44 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq50 done51 done52
    done53 done54
private theorem done55 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-1,-4) (1,1,0) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-3,-4) (1,1,0) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done44 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-1,-2) (1,1,0) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done50
    done55 done56
private theorem done0 : Certified 19 29 dirs19 dirs29 (2,1,4) (0,0,-1) (1,1,0) R04.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done44

theorem complete : Certified 19 29 dirs19 dirs29 (2,1,4) (0,0,-1) (1,1,0) R04.union 0 :=
  done0

end Sun273568.Quad.Geo6.R04.NegZ
