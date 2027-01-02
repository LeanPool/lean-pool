/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R04Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R04.NegX
/-- Packed bitset 0 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask0 : Nat := sunMask% [
  "3739f9f3fdffbff9f3337bf1ffffffbbbff13f39f53b39f13f39f533b9f1fbbffd3bf9fb7339f13f39f9ff",
  "fffff33ff33f39f1bbb9fdfbbbf9ffffff8bfcf8fafcff9ffcf8bbfffbcffcfcaafff8eefcfcfafcf8ffff",
  "f88ffdf89bfdff9bfdfdcefdfaaafcf8feffffcafcff9afdf89afcfc8afef8ffffff23baf3f23eff2ffaf7",
  "2ffaff323af322bff3ffffff2abaf33f3af323baf3333bf7b33bfb623bf3a3fafbfffffff23af3ffffffba",
  "baff2a3af3ffffffc1faf4f8feffcffef4c2faf1c8faf2e0fff0c4faf0eafbf2dffaf0d1fff3d9fbf5d1fb",
  "f9f2fbf2e0faf8f4feffc0fafad9fbf1d8fafcc8faf0ffffff557cf4f43dff8ff8f211fbf10838f020bff0",
  "003af00c38f41f38f001b8f01139fdffffff51f9f32039f8f47fffeffaf2ffffff98b8fc0f38f0ffffffcf",
  "b8f9f03cfffff8f1447df54038f120bff10438f30838ffff38f14ffefd15fdf5333bff623bf3667cfdf4fc",
  "fff038f3f23bf398bafd083ff1ffffff81fff2f23fff0ff9fa0079f2467df7a8bffa0f39f24c7df61f39f2",
  "11b9fa1139f71d39fb423ff22039faf47dffd139f3447df6b9f9ff4839faffffff237af6f23eff2ffff2f2",
  "7af2333bf362bff26efef62a7af63f3bf323faf63f3bf7333bfb623bf2f63afaf67fffe23ef262bbf2bbbb",
  "ff2a3af2ffffff093ff0f8bcff1ff9f9287ef00838f06cfff40839f05d7cfc1f38ff29baf01939f51939ff",
  "5939f1fffffffc7cffc938f20a3df298b8fc083ff0ffffff0138f2ff3eff0ffcf14178f00438f0a0fff000",
  "b8f22f39f01ff8f1cdfcfcf339f51139f9623ff23139f9fe7cffc039f29139f098b8fd083af0ffffffa3fa",
  "f2f2fdff0ff8f0ffffff02f8f8ffffff12f8f00af8f89ffcf803f9ff13f9f513f9f94af9ffaafff8f6fcff",
  "e2f8f222f9f09af8fc4af8g15/0fcff9ff8f8ccfcfe88b8f8a0bff4ffffff9f79f1bf38f081bff0f139f59",
  "139f9c039f1a0f9fcf47fffc638f28039f0b8b8fc8a38f2ffffff0f3ff0f43cff4ffcf48cfaf8373bff26b",
  "ff00638f01c78f01f38f005faf0ffffff9db9f9g13/4ffffd438fa0439f09cbffc4c7ff4ffffffabfafafb",
  "beffaffafaaffafbabbafabbbffaebbafbabbafaffffffbbbafabbbbffffffffebbbfaabbafafffeffeffe",
  "ffffffffbfbbfeabfafaffffffc57cf5f87dffffffff447cf508f8f164fff700f8f10878f35f7cf56dfcf5",
  "11f9f5117ff94f79f120f8fff47cffd07ff3f279f598f9fd0f78ffffffff557efcf67eff5ffefc547efc54",
  "7efc77fffcf7feff5c7efcdf7efc55fefc557fff55fffdffffff757ffdf67effd47efe767ffedcfffc7e7e",
  "feffffff23fff6fabfff6ffff6ffffff2afff6f2ffff223ff66a3ff63f3ff62bbff7bbbfff333ffffa3ff6",
  "333ffffeg10/223ff6bbbffeg12/01f8f0f1fcff8ff8f840faf211f9fffbfff951f9f1ffffff9ff8f801ff",
  "f0f3fbf7f1f9f940fff020fff8f4fcffffffff80f9f199f9ff08f8f4ffffff373afaf23eff3ffafb337bfb",
  "ffbafa32fffa323afababafabf7bfab3fafa333bff733bfb723bfab23afefffffff67efe323ffabbbafe3f",
  "3efaffffff3538f0f23cff0ff8f0ffffff44fcff31bff11f38f088b8f8ffbaf281b8ff99bffd1139f95139",
  "f520f8f8f4fcffe27af20039ff98b8fc2f38f0ffffff633af2f3beff2ffaf2677ef62f3af223bffaffffff",
  "2b3bf63f3ef223bbf2733bf7333bfb633bf2233afbff7effe33af2abbbffffffff2b7af2ffffff99bcfcf9",
  "bcffbffafe98f8fc98b8feb9bffd98b8fd99b8fcdfb9fc99b8fc99b9fdbbbdfdd8b9fcf8b8fcfcfcfffaba",
  "feffffff9fb8fc98b8fcffffffab3af7ff3effcff9f58878f58838f7a8bffff83af58838f59f38f5cbb8f5",
  "9939fd9939ffc839ffa838fdfd7cffc8b8f78839f598b8fdg12/8338f2f23fff0ff8f20278f2aabffa33bf",
  "f30238f20fb8f25f7cf603b8f69bb9ff5339ff4639f22f38faf67dffc6fdff023ff29bb9ff0a38f6ffffff"]

/-- Packed bitset 1 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask1 : Nat := sunMask% [
  "3339f1f3fdff3ff9f3337bf1ffffff33bff13f39f13b39f13f39f133b9f1bbbffd3339fb7339f13f39f9ff",
  "fffff33bf33f39f1bbb9fdfbbbf9ffffff8bfcf8fafcff9ffcf8bbfffbcffcfcaafff8cefcfcfafcf8ffff",
  "f88ffdf89bfdff9bfdf9cafdfaaafcf8feffffcafcff9afdf89afcfc8afef8ffffff233af3f23eff2ffaf3",
  "2f7aff323af322bff3ffffff2a3af33f3af323baf3333bf7333bfb623bf323fafbfffffff23af3ffffffba",
  "baff2a3af3ffffffc1faf0f0feffcffef4c0faf1c0faf2e0fff0c0faf0eafbf2dffaf0d1fbf3d1fbf5d1fb",
  "f9f0fbf2e0faf8f4feffc0faf2d1fbf1d8fafcc8faf0ffffff557cf4f03dff0ff8f211fbf10038f020bff0",
  "003af00838f01f38f001b8f01139f5ffffff51f9f32039f8f47fffeffaf2ffffff98b8fc0f38f0ffffff8f",
  "b8f9f03cfffff8f1447df50038f120bff10038f30838ffff38f14ffef511f9f5333bff623bf3647cfdf47c",
  "fff038f3f23bf398bafd083ff1ffffff013ff2f23fff0ff9f20079f2447df7a8bffa0f39f24c7df61f39f2",
  "11b9f21139f71139fb403ff22039faf47dffd139f3447df699f9ff0839f2ffffff233af2f23eff2ffff2f2",
  "7af2333bf322bff2667ef62a3af23f3bf323faf23f3bf7333bfb623bf2f23afaf67fffe23af2223bf2bbbb",
  "ff2a3af2ffffff093ff0f8bcff1ff9f1087af00838f06cfff40839f05d7cf41f38ff09baf01939f51939ff",
  "5939f1fffffffc7cffc938f20a39f298b8fc083ff0ffffff0138f2ff3eff0ff8f10178f00038f020fff000",
  "38f20f39f01ff8f1cdfcfcf139f51139f9623bf23139f9f67cffc039f21139f098b8fd083af0ffffff23fa",
  "f2f2fdff0ff8f0ffffff02f8f0ffffff12f8f00af8f09ff8f803f9ff13f9f513f9f942f9ffaafff8f6fcff",
  "c2f8f202f9f09af8fc0af8g15/0fcff9ff8f8ccfcfe88b8f8a0bff0ffffff9f39f19f38f081bff0f139f59",
  "139f9c039f1a0f9f8f47fffc238f28039f098b8fc8a38f2ffffff0f3ff0f43cff4ffcf48cfaf8373bff24b",
  "ff00438f01c38f01f38f005faf0ffffff9db9f9g13/4ffffd438f20439f09cbffc4c7ff4ffffffabbafafb",
  "beffaffafaaffafbabbafabbbffaabbafbabbafaffffffbbbafabbbbffffffffebbbfaabbafafffeffeffe",
  "ffffffffbfbbfeabbafaffffff457cf5f07dffffffff447cf50078f164fff70078f10878f35f7cf545fcf5",
  "1179f5117ff94f79f120f8fff47cffd07ff3f279f198f9fd0f78ffffffff557efcf67eff5ffefc547efc54",
  "7efc75fffc777eff5c7efc5f7efc55fefc557fff557ffdffffff757ffdf67effd47efe767ffedcfffc7e7e",
  "feffffff23fff6fabfff2ffff6ffffff22fff6f2bfff223ff62a3ff63f3ff623bff7bbbfff333ffff23ff6",
  "333ffffeg10/223ff6bbbffeg12/01f8f0f1fcff8ff8f800faf211f9fff9fff911f9f1ffffff9ff8f801ff",
  "f0f3fbf7f1f9f940fff020fff8f4fcffffffff00f9f199f9ff08f8f0ffffff333afaf23eff3ffafb337bfb",
  "ffbafa32fffa323afababafa3f3bfa33bafa333bff333bfb723bfa323afafffffff67efe323bfabbbafe3f",
  "3afaffffff1138f0f03cff0ff8f0ffffff447cff31bff11f38f088b8f8ff3af201b8ff99bffd1139f95139",
  "f12038f8f47cffe23af20039ff98b8fc0f38f0ffffff233af2f33eff2ffaf2677ef62f3af223bff2ffffff",
  "2b3bf23f3af223bbf2333bf7333bfb633bf2233afbf77effe33af2abbbffffffff2b3af2ffffff99b8fcf9",
  "bcffbffafe98f8fc98b8feb9bffd98b8fd99b8fc9fb9fc99b8fc99b9fd99b9fdd8b9fcb8b8fcfcfcfffaba",
  "feffffff9fb8fc98b8fcffffffab3af7ff3eff8ff9f58878f58838f7a8bffff83af58838f59f38f589b8f5",
  "9939f59939ffc839ffa838fdfd7cffc838f78839f598b8fdg12/0338f2f23fff0ff8f20278f28abffa33bf",
  "f30238f20f38f25f7cf603b8f29bb9ff1339ff4239f22f38faf67dffc67dff023ff29bb9ff0a38f2ffffff"]

/-- Packed bitset 2 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask2 : Nat := sunMask% [
  "37fbfbffffffbffff333fbf3ffffffbbfffbffffff3ffbfffffbff33fbfbg12/73fbf33ffbfbg11/73ffbf",
  "ffffffffbfffbffffffcffcfdffffffbffefbbbfffbfffffffbfff9g18/8ffdf9bffdffbbffffcefdfbaaf",
  "ff9feffffcffcffbfffffbaffff9bfff9ffffff33fbf3ffffff3fffff3ffbff73fbf3g24/33fbf33fffffb",
  "3fbff7ffff7b3fbfbg18/bbfbff3bfff3ffffffc9fff4ffffffeffff6cffff5ccfff6ecfffcffffffeg11/",
  "d9fff7dfffffd9fffdfafff6fcfffcfdfffffffffeg12/d9fffdffffffdffffdffffffbffffb9bfbfddff9",
  "g14/9ffffffff9ffbbf9f99ff9g14/bbf9f9g18/9bfdfd9ffffbffffffeffff9g11/364fff566fff722fff",
  "bffffff2g11/7ffffd3fffffbbfffff2fff3fffffff4g11/3fffffffffd28fff1ffffff85fff2ffffff2ff",
  "fff8cf9fe46fdffadfffag15/dg15/dfdff46fff226fbfefdfdffdff9f777ffffbdf9fffcfffafffffffbf",
  "effffffffeffffaf6fef2ffffff73fffbffffffeg12/bfef63fffffb7ffff63fffff7fffaf6ffffeffef67",
  "bg10/3afff6g127/3fff2g11/7f9fff1f6fcf1f0fffcfffffffffdfffffdfffdfcfcfffffff9fdf9f2fff2",
  "fffffffefcfffffffef3fffff8fffdf8fff0ffffffbffbf3ffffffaffefaffffff4ff8f8g12/0ffffffffd",
  "fffff9ff1ffbff9ff9f94ff9ffaffff8fffcffeff8f6fffbfffffafc4g26/efbccfcfef8f8faa8fffeffff",
  "ffdffffffff9ff89fffbfff9ff9bg10/a8g10/cffcfeg12/cafffaffffff0ffff0ffffff6ffef68cfaff77",
  "fbffaefffag18/05faf0ffffff9ff9f9g18/dffffe77g10/4cfff4ffffffabfafeffffffaffefaaffafbff",
  "ffffbbfffbffffffaffaffffffffbbfafabffbfffffffffbfbfeabfbfag18/bffbfeabfffaffffffe7fcg1",
  "4/e6fcffeaffffe6g10/aff8ffffffffeffcffbfffffb3ffffefffffaafbg15/3fffffeffffeg11/57fefc",
  "ffffff7ffeff54fefcddfeff77fffcffffff5ffeffffffff55fefc5fffffddfffdffffff7dfffdf7ffffff",
  "fefe7fffffdcffff7efffeffffff2ffff6ffffff6ffff6ffffff6afff6g12/6g11/2bfff7bg12/bfffe77f",
  "ffffeg11/3ffffbbfffeg12/65fdf5ffffffeffffe64fff677fdfffffffdg18/65fff4fffffffffdfd66ff",
  "f764fffcfcfdg17/dff6cfff4ffffff37fffbg11/b37fffbffffff7efffaffffffbg11/bffffa7g11/76ff",
  "fab6g16/37ffffbffffe3ffffaffffffbdf9f9ffffffaffefeffffffcdfcffbdfff9fffffffff8ffffffff",
  "8df8ff9fffff9ff9fdddf9fdadfdf8fffcffeffafeg12/affffcg18/2ffef367feff7ffff3g12/2g11/6bf",
  "ff3ffffffbffffb63fffb23fffbfffeffeffef7bbg10/2ffff3ffffffdffcfeffffffbffefeffffffd8f8f",
  "eb9fffdffffffdffaffffffff99f9fd9ff9ffbbffffd8f9fdf8fdfcfffffffffefefffffffffefe98fffcf",
  "fffffeg17/dfffffcdffffecg10/eg11/cfffffdg11/ccg11/dffffcg11/dg20/8fafffffffffef2fff9f3",
  "fafffaf3fffbfffffffff8fffffdfff7fcf6fff9fff7fdfff6f9f2fffffff6fffffffdfff3fffffbf9fffa",
  "fff6ffffff"]

/-- Packed bitset 3 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask3 : Nat := sunMask% [
  "g18/37fbg20/bg11/33g16/7ffff7g18/3ffbg37/bg41/bg23/bg37/bfbffffffff7fffff3fffff77g28/3",
  "bfff33fffffb3fbffffffffbbg22/bbfbff3ffff7g18/efffffefffffefffffeg11/eg202/bg11/b77fff7",
  "7ffff7f7g10/bg11/7fffff7fffffbbfffffffff7fffffff7g11/3g10/3ffff7g18/6fffffaeffff66g46/",
  "7ffff73g18/7ffffbg18/bg17/6fefbg18/eg12/bfeff3fffffb7ffff7g17/effeff7bg10/3g293/eg28/b",
  "ffffffeg59/eeg10/eeg22/abg10/bbg10/bbg45/bffffff7ffffffffbff77g28/77fbf7fffffffffbfbg2",
  "4/77g10/7ffff7ffffffbbfag13/baffffbg21/affffffffbbfafbg18/affbfbg18/bffbffbg11/eg17/ee",
  "ffffeeffffe6g10/ag17/bffffff7g29/3fffffeg28/7fffff77fffffffefff7g13/effffffff77ffff7g3",
  "2/efffffffffeg16/ag11/6g11/7ffff7g12/eg11/3bfff7bg17/7ffffffeg11/3ffffbbg16/eg11/effff",
  "f6g35/77fff7g12/7fffff7ffffffeg22/7ffff7ffffffbffffbg11/b37fffbfffffffeg22/bffffb7g11/",
  "7fffffbg17/37g10/3g11/bffbfbffffffeg11/effeg17/affffffffaffeffbffffffffbffffffffaffffb",
  "fffeffeffeg14/bg23/7ffffb77ffff7ffff7g12/bg12/bfff3g12/7fffff3ffffbg12/bbg10/3g14/eg41",
  "/affffffffbbfbffbffbffbbg11/ag40/eg23/efffffeeg10/eg11/eg35/eg32/bg17/bfffeg19/effffff",
  "fff7fefffffbfff7g17/6g11/bfffffbfbg14/"]

/-- Packed bitset 4 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask4 : Nat := sunMask% [
  "g19/bfbfbg18/bffbffffffff77g16/7ffbf3g18/3ffbfffffffffbg45/dg18/dffdfffffffffbfffffeff",
  "fbfbg23/afffffbfffdffffff7ffff3ffffff7g54/bfbg32/bffbffbbg15/cg11/efffff7fcfffffcfffcg",
  "18/dffff7fffffff9fffdfffff6fefffeg11/eg13/dfffdffffffdffffdg13/bfbfffffdg14/9g16/dg19/",
  "bf9f9g18/9bg21/9g13/4fffffeffff76g22/7ffffdfffffffbfffffefffbg19/3g10/7ag15/ag13/cf9fe",
  "fefffffdfffeg31/dfdfffefff2fefbg11/dfff7fffffdfffffcfffeg251/7g13/dfff7fefefdfcfffcfff",
  "ffffffdfffffffffdfdfcfffffffdfdfdfefff6g17/ef7fffffcfffffcfffcg23/efffffffffcfcg27/dg1",
  "1/9f9g11/cg11/efffbfffffaff7g131/bffff8g25/efffeg18/ddfefcfffffffff9f9g23/eg13/cfffdff",
  "ffffbffffeg11/efffbfbg21/bg11/efeg15/bfefffbfag18/bffbffbbg29/6fdfffefffff6g10/bff9g21",
  "/3g29/3fffffeg16/5g11/7ffffffffefeg11/cffffffdg11/5ffffdg11/dg24/7fffffdfffff7ffffeg12",
  "6/7ffff5g17/6fffdfffffffdg36/7efff7fefffcg25/efff6ffffff3ffffbg17/bffffff7ffffeffffffb",
  "g16/eg12/7g35/3ffffeffffffbg24/dfdfffdg13/dg11/dg11/9fffffbfffdfdg50/7ffffffffeg20/bg1",
  "6/7g23/bg12/bbg15/7ffffffdffffeg19/cfcfefffffdffffffdffbg27/efbg17/efeg13/dfffdg131/bg",
  "11/efff9fffefffef7g13/dg11/cfefffffff7fdfffffbf2g15/dfff7fffffff9fffefff6ffffff"]

/-- Packed bitset 5 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask5 : Nat := sunMask% [
  "g12/bffffbf7fbf3ffffffbbfffbffffff3ffbffffffff77g16/7ffff7fffbfbg12/3ffbg37/bg13/bfffb",
  "g31/bfffffefffffbfffbg12/bfffffbaffffbg11/73fbffffffff3g54/3fbff7ffff7g24/bffbff3ffff7",
  "g31/eg41/bg11/eg52/bffffbg24/bg36/bg22/bbg21/bg11/bf6fff7feffffb6g10/bg11/7g12/bfffffe",
  "fff7g19/3g10/3ffff7ffffffb7g10/3ffffffefffffeffffbg41/7eg22/77ffffbg394/bg53/bg23/7g14",
  "4/bffffbg15/bg47/bfbg48/bffbg17/efbffffffbbfffbfffffffffag11/eg21/bfbfbg18/bffbffbg12/",
  "7g17/efefffffffff6g10/bffeg21/3g29/3fffffeg16/7g11/7ffffffffeg20/7ffeffffffff7ffeg38/7",
  "g23/7ffff7ffffff7g12/eg16/7g11/7ffff7g37/7g23/7fff7g13/6fff7g49/efffffeg33/7ffffff3fff",
  "fbg11/bfffffbfffffffefffbffffffbg29/7g23/3g11/3g11/bffbfbffffffbg14/effbffffbfffffffff",
  "eg11/eg11/bg13/bfffffffffag38/7ffffffffeg20/3g11/7ffff7g12/7g10/bg12/bbg15/7g18/bg12/e",
  "feffbg14/ag27/efffffag13/eg11/effbg156/eg19/efffffffff7fef7fffffff7fffffefff7g35/7ffff",
  "ff"]

/-- Packed bitset 6 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask6 : Nat := sunMask% [
  "bg18/bfbfbg18/bffbffffffff73g16/73fbf3g18/3ffbfffffffffbg10/dffffdg13/bfffbg30/effffbg",
  "12/dffdfbebfff9ffffffcffcfffffffffag16/7ffff3ffffff7ffffffffbfffbfbfbg24/3bg22/bffffbg",
  "18/bffbffbbg10/cg11/eg11/efffffeg11/eg11/dg11/dg53/dffffdg13/bffffdg29/bbf9f9g18/bbf9f",
  "9g18/9bffffbg11/effff9g13/5ffffefffff67g10/eg11/7ffffdg13/3fffbg19/3g10/7bg29/cf9fffff",
  "dfffdg35/dfdfff7fffbfffbg11/dfff7g267/7g21/eg31/eg13/7fff7g19/7fffffefffffffff7g18/eff",
  "ffeffffffdffff9g12/8g14/dffffffffdffffdfffdfffffffaffffffeffffefffffffffeg33/cfffff9ff",
  "fffcg23/bg64/0ffff0ffffff6ffffefffffffffbfffefffeg18/05faf0ffffffdffdfdg23/e77g11/dfff",
  "5g11/effffffeffffefffffbg18/affbffffffffbffafag18/affbg20/bffbffbg11/eg24/bffffe7g10/a",
  "ff9g21/7g29/3fffffeg16/5ffffeffffff7ffffff4fffefffeff77fffeg18/55fffdffffffddfffdfffff",
  "f7dfffdfffffffffefeffffffdcg136/6g11/eg14/dg41/dff77ffff7dg25/dg14/3ffffbg13/7fffbffff",
  "ff7efffeg18/bffffeg12/7g23/37ffffbfffff3g143/6ffffff7fefffffffbg29/3g18/2bfffbg12/bbg1",
  "0/7g16/eg19/bfbfeg12/dffbffffffff99f9fdg12/dbf9fdf9fdfcfffffffffefeg13/9fffdffffffeg23",
  "/cffffffdg22/cg17/ddg16/cg11/dg22/eg11/efff9fffbfffef7g13/dg11/cfefffffff7fdfffffdg17/",
  "dg11/9fffbg10/"]

/-- Packed bitset 7 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask7 : Nat := sunMask% [
  "bfbg16/3fbffffffffbbbffffffdg15/7fdg16/b9g15/bbfffbfbbffbbbg15/9bg29/bfffffefcg17/dfff",
  "ffffffbffffdefdfffafeg14/bffffffaffffeag10/bbg23/bbaffbbbg18/effeg26/efffffffffafeffff",
  "ffffbebg45/eg17/dfffffdg35/cg17/eg11/df7g18/bfffbbbg20/9ff9g27/bb9g20/9bffffbg18/4g11/",
  "cfffff9fffff7g35/3fffff6g17/8g11/afffffag11/bfffffe7g10/07bg29/9fffdfdfffffffffd7dfff6",
  "fffff879fffffffff9bdfff6fffff9fffffffbg130/7g16/efeffedffffecg16/dffcffeg13/7dffdf7g15",
  "/cdfcg14/eeg11/7fffffffeg15/dfefffdfffffffeg15/dfdfffffffffdfdfff7g19/dfff7fffffdfffff",
  "ffeg32/effeg11/cffffffffdffcffdffdg11/bfffff9g14/effffffffbffdfffffeffag15/4g11/cfffff",
  "9g29/5g11/5g29/7fffffcg16/dffffffdfdg16/bbffeebffffefeffffffffdfffffcdg12/b9g23/effeeg",
  "10/eeg31/bffffffffbbbg39/effbffffbbg20/bfffffeg11/dffffffdfdfffffffffdfefff9feffefffff",
  "fdfcg11/cg15/9ffffcff9fffff8g15/bffff99ffffaffaffffffffdg20/eg17/eg14/dg47/dffffffffeg",
  "128/b3fffff5fdg11/efffbfbfffbg16/bff8g20/effffffdg16/bbfbfff9ffffabfeffffffffbf7g17/7f",
  "ffffffffbg17/bg25/bfffff7g40/73ffff77dg21/5bffffffdg10/bbfffdfdfffffffff139fffdb9fff9f",
  "9g39/3bg16/7feffffffffa3g16/bfbfffe7g23/bbg30/eg15/dg18/bbfffffffffefcffffffffdfb9g16/",
  "bdfffeb9g16/beg15/efag130/3ffff67g10/37bffebbfffbbfffffefeg11/eg15/33bffff3bg14/eeffff",
  "aebfffbfbfffaffaffffffff"]

/-- Packed bitset 8 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask8 : Nat := sunMask% [
  "bg18/bfbg33/7g40/bffbg20/bbg55/dg15/efffffbg16/bffffffag17/bg100/bg71/dg86/bg57/bfbg20",
  "/9bg23/5g11/dfffffdfffff7g35/bfffff6g65/5fbg45/dfdfff6fffffefbg11/dfff7fffffdfffffffbg",
  "153/dfffffcg113/dfefffdg23/dfdfffffffffdfdfff7g19/dfff7fffffdfffffffeg35/eg26/dffdg11/",
  "bg29/bg11/ag135/dg23/eg22/ddg13/9g23/eg101/bfffffbg20/bg26/dg11/eg45/bg13/bg15/bffffbb",
  "ffffbffag29/eg32/dg47/dffffffffeg137/dg11/eg98/bg120/7fffff7fdg21/5g23/dfdg17/bfff9fdg",
  "39/3g17/7g35/7g23/bg113/efbg17/eg17/ag147/bfbg53/bg35/affffffff"]

/-- Packed bitset 9 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask9 : Nat := sunMask% [
  "g193/efffffag23/ag41/bfbg74/bfbg123/eg13/7g142/bg47/eg29/ag36/7bg46/7ffffefffffe7bg15/",
  "eg13/bg152/eg29/eg13/7fffff7g156/eg32/effeg47/bg23/bg11/ag33/bg77/eg43/bg68/eeg10/eg32",
  "/bg50/effbfffffbg20/bfffffeg36/bg46/effffffffbg15/bg10/affbg29/eg239/eg50/eg35/effeg10",
  "/7g17/7g101/3fffff7g59/7fffffbbfffbfbg40/bg51/eg24/bbg30/eg81/eg174/7g10/b7bffeg43/7ff",
  "fff3bg20/aebfffbfffffaffaffffffff"]

/-- Packed bitset 10 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask10 : Nat := sunMask% [
  "bg14/dfffbfbf3g11/dg18/73fdffffffff7fffff77fdfdg21/bg13/dffffffdffff9ffffffdffdfdfbfff",
  "bffffffeffffdg18/effdfbg12/dffdfbfag23/afefffffffdffffff7ffff3ffffff7ffffffffbffbbfbfb",
  "fffff7g18/3bfbg25/bg11/bffffffbffbg14/cffffcg11/efbfff3fdffffecfff4g18/dbfff3ffffffddf",
  "ffdfbfff3fefffag11/afffffffaffffeffffcffffffdffffdffffffdffdfffbfbfbfdg28/b9f9f9g12/d9",
  "fffbf9f9f9g18/9bfffdbg11/cffff9f5fdfffffdfdfdffffe9fbf966g22/5ffffdffffff77fffff3fbfbg",
  "15/dfff3fbffdafffdg27/dfff5f9f3fffffffcg23/9f9fbfffffffdfdfffbfffbf8f9g11/dfff7fffff9g",
  "136/2ffff4ffffff5g10/7adfffc6cfff5g18/2ffff6ffffff5fffff5ffff5g12/effffe3fffffdcfffdaf",
  "fffeg11/7g13/dfdf7fdfefcfcfffeg19/dfdfcfffffffdfdfdf7fff7fffffdg11/ef7fffffcfffdfffffc",
  "g18/dffdfcffffffaffaf8g24/9ff9ffffffffdffdfdfff9fffffff8g11/afffbffbffafdg19/dfeffffff",
  "fffdfefef9fef8fcfffcg19/9fffag11/dg21/efefbg15/effffff0ffff0f5fcff7ffdffffffffbffbff66",
  "fff6g18/05faf0ffffffdffdfdg21/efa77ffff9ffffdeffffdg11/efffefffffffefffbfbabfag26/bffa",
  "fag13/bfbfffffbg20/bffbffag11/effff5fffdfffffffff7fdf7bbfff9e6fff7g31/7fffdfffff1g19/3",
  "fffffefdfdag11/5ffffeffffff5ffffff7fefefffffc77fffcg18/55fffdffffff55fffdfffffffdfffdf",
  "ffffffffeffffffffdcfffffffffeg126/6ffffff5fdg11/eg45/dfdfffdfffffcg23/dfdffeg11/3ffffb",
  "g13/7fffbfffffa76fffeg18/bffffeg12/77fffbfeg22/bfffffbffffeg126/6ffff7ffffff7ffffff7fe",
  "ffbffffbeg28/3ffffff7g12/bfffbg12/bbg10/ag16/efdfcg14/bdfafefffffdg18/99fcfcfffffffffd",
  "fdfbf9fdg15/efeg17/cffffffeffff7g11/dffffffefffffeeg22/cffff5g12/ddfffffffffdg18/ddfff",
  "dg12/9ffffaf7ffff5ffdfef7f9ffbbfffa77g22/9bfcfeffffff57fdff5ffdg14/dffdffbfffff9ff9ffb",
  "g11/"]

/-- Packed bitset 11 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask11 : Nat := sunMask% [
  "bg20/bfbg30/73g10/7fffff77g25/bg20/dffffdg17/bg30/effdfbg12/dffdfbg25/afffffffffdfffff",
  "f7ffff3g15/bffbbfbfbg24/3bfbg25/bg18/bffbg14/cffffdg17/7fdffffeefff7g18/dbfff7ffffffdd",
  "g52/dffffdg19/dg29/dfdfdg21/dfdg18/dffffdg12/effff9g24/66g22/7ffffdffffff77fffff3fffbg",
  "19/7fffffffffdg33/9f7fffffffdg35/dfdfffbfffbfffbg11/dfff7g267/7g17/7fdfefdg25/dfdfcfff",
  "ffffdfdfdf7fff7g19/7fffffcfffdfffffdg30/bffbf9g36/dffdfdfff9fffffffag11/efffbfffffafdg",
  "33/efff9fefffcg23/9g64/0ffff0g18/bffbfff6fff6g18/05faf0ffffffdffdfdg21/efef7ffffbffffd",
  "fffffdg11/eg17/bg30/bffafag21/bg20/bffbg14/eg23/bbffffeg66/bfffffeg16/5ffffeg17/efffff",
  "f7ffffeg18/55fffdffffff5dfffdg11/dfffffffffeg146/6g68/dg33/dfdg14/3ffffbg17/bfffffa7eg",
  "22/bffffeg12/7ffffbg24/bfffffbg155/bffffbg29/3ffffff7g16/bg12/bbg27/eg18/bffefeg24/9df",
  "dfdfffffffffdfdfff9fdg15/efeg17/dffffffeg23/eg29/cg17/ddg28/ddg21/ag15/9fffbfffaf7g25/",
  "cfefffffff7fdfffffdg17/dg11/9g14/"]

/-- Packed bitset 12 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask12 : Nat := sunMask% [
  "g179/bg17/bg25/ag21/7g19/bfbfbfffff7g18/bbfbg44/bg17/eg29/eg24/bg52/eg138/7g17/bfffbf7",
  "g35/7fffff7fffbg19/3fffffag37/bf7g53/bg19/7fffffbg160/efffffeffff7g18/effff7g17/7g12/e",
  "g173/effeg47/bg19/bg33/eg11/efffbfefbg25/bfffbg67/7g19/bfff7fff7g19/7fbf3g35/bf7g43/bg",
  "32/bffffbg15/bfffffbg20/bfffffeg11/eg24/bffffeg66/bg10/ag32/eg71/eg146/effffff7g13/eg8",
  "6/eg11/bg28/bg24/bg47/bg167/eg209/effff7g24/eg23/effff7g60/bffffff7g13/bfffffffff7g22/",
  "bbfefffffffff7g28/bfffffbfffffbg11/"]

/-- Packed bitset 13 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask13 : Nat := sunMask% [
  "bg18/bfbfbg31/3g16/7g26/bg20/dffffdg29/dg21/dfbg12/dffdfbfag23/afffffffffdffffff7ffff3",
  "g19/bfbfbg24/bbfbg44/bffbg14/cffffcg17/7fdffffecfffcg18/dbfff7fffffffdfffdfffff7fefffe",
  "g11/eg12/effffcffffffdffffdg13/bfbfbg30/bbf9fbg19/bf9fdg18/9bfffdg17/9g13/dfffff9fff9f",
  "6g27/dfffffff7fffff7fffbg19/3fffffffffdg31/5f9f3fffffffdg35/dfdfffffffbfefbg11/dfff7ff",
  "fffdg136/7g22/7edfffc6cfff5g18/effff6g12/5ffff5g12/effffe7fffffdcffffeffffeg11/7g13/df",
  "df7fdfefdfcfffeg19/dfdfcfffffffdfdfdf7fff7g17/ef7fffffcfffdfffffcg30/effefcg27/9g11/df",
  "dfff9fffffffcg11/afffbfffffbfdg132/4ffff8g21/bffeefffeg18/c5faf0fffffffffdfdg21/efa77g",
  "10/effffdg11/eg15/bfbg30/bffffag15/bfffffbg20/bffbffeg11/eg24/bffffe7g35/7g29/3fffffff",
  "dg14/5g20/eg13/eg18/dffffdg11/dg30/dg10/eg126/6g78/eg25/dffeg11/3ffffbg17/bffffff7ffff",
  "eg18/bg17/7g40/eg145/7feffffffffeg28/3g19/bg45/eg19/dfafffffffdg19/bg13/dfffff9fdg15/e",
  "feg17/cffffffeg23/efffffeeg22/cg17/ddg28/ddg21/ag15/9fffbfffaf7g25/cfefffffff7fdfffffd",
  "g17/dg11/9g14/"]

/-- Packed bitset 14 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask14 : Nat := sunMask% [
  "g21/bg32/77g16/77g25/bg74/effffbg17/bg25/ag16/7ffff3g15/bffbbfbfbg24/3bfbg25/bg18/bffb",
  "g14/eg29/eg24/bg189/bf7g17/bfffb77g22/7g12/7fffff7fffbg19/7fffffag37/bf7g31/bfbg39/7g4",
  "57/bg19/bfffbffbffbg23/eg11/efffbfeg27/bg64/3ffff3f7g16/bffbfff7fff7g18/37fbfbg35/bfff",
  "fffbg38/bffaffbg26/bffffbg21/bg20/bg17/eg23/bbffffeg46/bg19/bfffffeg16/7g29/7g23/77g11",
  "/7g25/eg153/7g112/3ffffbg23/b7g23/bg17/7ffffbg24/bg142/7g77/bg24/bg35/bg29/bg65/effff7",
  "g48/eg65/bffffbf7g13/bffbbfffbf7g25/efffffffff7ffff7g23/bfffffbffbffbg11/"]

/-- Packed bitset 15 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask15 : Nat := sunMask% [
  "g12/3333f33773f3ffffff33b3fb77f7f73fb3f33333ff37bbffffbbff3373f37f77f7fbbbfb33b3f3ffff",
  "ff333ff3bbfbff7f33f3g18/2332f22672f26233f6f2b2fa76f6f63332f2327fff23b2ffafbeff2232f2ee",
  "7ff6fbbbfb22bffa3f33ffffffff32fbffbfbbfbffffff6332ffffffff2332ff2676fa6233f2g18/3a32ff",
  "2ab2ffe676ff2272ff6f77f6fabbff22b2f2ffffff2232f232faff3f33f3effefe2372f2ffffff27f2f2ff",
  "f2f36273f2abfafaf7fff723f6f2b77fff23f6ffa27fff2276f2ff7ff7fafbfa22f3f22f7ff2a272f2ffff",
  "ff3f73fbeffefe2b3ff2ffffffab3bf23f7bf3g18/2b3aff3a3aff2abaffaa3aff2afaf26efff6fabbfe2a",
  "bff2ffffff2a3af23afaff3f3bf3fffffffbbafbffffff33f2f33672f3767ff7b2bfff76f6f73f32f3feba",
  "ff76f6ffb236ff3232f37e77f7fabbfb32b2f3bf32f33232f33ffaff3f3ff3fffeff233fffffffff233fff",
  "afffff663fffaabfff76ffffa33fffb33fff33ffffa27fff223fff6e7fffffbfff2affffbf3fff323fff32",
  "ffff3f7fffefffff2b3fffffffff23bffaf67ffa677ffe22bffa76fffe777fffb33fff23bfffaf3fff223f",
  "fa7f7ffefffffe2ffffa2f3ffa223ffa33ffff3ffffbeffffe2332ffffffff2332f22f76fa623bf66fb2fa",
  "77f7f72332f23333ff2fb2fff632ffaabbff7ef7f6ffffff2fb2f22ffaf23337f3ffffff3f33f3fffefeg1",
  "20/633ff2ffffff737ff3f67ff2733ff362bffa76fff6633ff2723ffff7bffff33fff663ff26f7ffefabff",
  "b62bff27f3ff3623ff2f2ffff7f3ff3effffe33f2f2ffffff233ff226f2faf373f3a2b2fffefefe33f3f33",
  "232ff22f2fff233ff3333f76f7ff6fabbfbffffffff76f6e676f6ffffff7f3bf3effefe373fffffffff37f",
  "bff3f73ff7733ffffbbff77ffffbfbbffbfbbfffffffff777ff3733g20/3f3fff7733ffffffff3ff3fffff",
  "fffafb2f2g12/a6f2f2eefffea2f2fbfffffffbfaf2b2bafff2b2ffa6b2ffa6b2f2fef7f6fabbfaa2b2f2f",
  "ff7f7a2b2ffb3fbffbfb3f3ffffff23b2f3ffffffff32f32676fb6f73f362b2fffefeff2336f3ffffffbbb",
  "bffa276ff62b2f3g13/afefb2fb2f32232f336faffffffffeffeff23f6faffffff23f2ff66f6f76af3ffa2",
  "f3fa76f7f623f2f23ff2ff22f2ffa2g22/a2f3f22ff2f2aaf6f272faffffffffeffffe23b2f2ffffff6776",
  "f62676f26233f2effefeffffff6332f3ffffff22b2ffafbaffaabafafe77f6fabbffaabbff2f72ffa232f2",
  "33faff7ff3f3effffef33ff7fffffff33ff6f67ff6f33ff7fabffefefff6fbbffef23ffff2bffff33ffff2",
  "3ff6fe7ff6fabffef2bff6ff3ff6f33ff7f2ffffff3ff7ffffff3332f2ffffff2ffaf3g12/2abafa76f6f6",
  "2372f23232ff2fbaffea33ff3232f66ef7f6fbbbfba6fff2ffffff3232f2f2faff3f33f3effeff3333f3ff",
  "ffff2332f666f2fa6777ff22b2fb76f6f62332fa3232ff22b2ffb3bfff2232f26e77f6fbfffa22b2f22ff2",
  "f26676fffffaffbfbbffeffefe2332f2ffffff2f36f626f2fa6233f2g12/2732f23f32ff22f2ffe776ffff",
  "ffff6e77feffbbfb77f7f72f32f6aabffa32faff7f77f7effefe6f7ef6ffffff2b3af26e7af2eebbf22bba",
  "ff7efff6abbafa3a3bff2abbffaf3affffffff6e7ff7fabffaffffff2f3af22a3af23afaff3f3bf3effffe",
  "273ff2ffffff673ffa377ff3f63ff266bffa76fff6273ff2363fffaebfffa63fff263ff2ee7ff6febffaa7",
  "bff26fbfffffffff3fffff3f3ffbeffffeg120/"]

/-- Packed bitset 16 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask16 : Nat := sunMask% [
  "g12/3333f33773f3ffffff33b3fb77f7f73f33f33333ff37b3ffffbbff3373f37f77f7fbbbfb33b3f3ffff",
  "ff333ff3bbfbff7f33f3g18/2332f22672f26233f6f2b2fa76f6f63332f2327fff23b2ffafbeff2232f26e",
  "77f6fbbbfb22bffa3f33ffffffff32fbffbfbbfbffffff6332ffffffff2332ff2676fa6233f2g18/3232ff",
  "22b2ffe676ff2272ff6f77f6fabbff22b2f2ffffff2232f232faff3f33f3effefe2372f2ffffff2772f2ff",
  "72f36273f2abfafaf7fff72376f2377fff23f6ffa27fff2276f2ff77f7fafbfa22f3f22f7ff22272f2ffff",
  "ff3f73fbeffefe2b3ff2ffffff2b3bf23f7bf3g18/2b3aff3a3aff2abaffaa3aff2afaf26efff6fabbfe2a",
  "bff2ffffff2a3af23afaff3f3bf3fffffffbbafbffffff33f2f33672f3767ff732bfff76f6f73f32f3feba",
  "ff76f6ffb236ff3232f37e77f7fabbfb32b2f33f32f33232f33ffaff3f3ff3fffeff233fffffffff233fff",
  "afffff663fffaabfff76ffff233fff333fff33ffffa27fff223fff6e7fffffbfff22ffff3f3fff323fff32",
  "ffff3f7fffefffff233fffffffff233ffaf67ffa677ffe22bffa76fffe777fff333fff23bfffaf3fff223f",
  "fa7f7ffefffffe2ffffa2f3ffa223ffa33ffff3ffffbeffffe2332ffffffff2332f22f76fa6233f66fb2fa",
  "77f7f72332f23333ff2fb2fff632ffaabbff7ef7f6ffffff2fb2f22ff2f23337f3ffffff3f33f3fffefeg1",
  "20/633ff2ffffff737ff3f67ff2733ff362bffa76fff6633ff2723ffff7bffff33fff663ff26f7ffefabff",
  "b62bff27f3ff3623ff2f2ffff7f3ff3effffe33f2f2ffffff233ff22672fa7373f322b2fffefefe33f3f33",
  "232ff22f2fff233ff3333f76f7ff6fabbfbffffffff76f66676f6ffffff7f33f3effefe373fffffffff37f",
  "3ff3773ff7733ffffbbff77ffffbfbbffbfbbfffffffff777ff3733g20/3f3fff7733ffffffff3ff3fffff",
  "fffafb2f2g12/a6f2f2eefffea2f2fbfffffff3f2f2b2b2fff2b2ffa6b2ffa6b2f2fef7f6fabbfaa2b2f2f",
  "ff7f7a2b2ffb3fbffbfb3f3ffffff2332f3ffffffff32f32676fb6f73f362b2fffefeff2336f3ffffffbbb",
  "bffa276ff6232f3g13/afefb2f32f32232f336faffffffffeffeff23f6f2ffffff23f2ff66f6f762f3ff22",
  "f3fa76f7f623f2f23ff2ff22f2ffa2g22/22f3f22ff2f222f6f272faffffffffeffffe2332f2ffffff6776",
  "f62676f26233f2effefeffffff6332f3ffffff22b2ffafbaffaabafafe77f6fabbffaabbff2f72ff2232f2",
  "33faff7ff3f3effffef33ff7fffffff33ff6f67ff6f33ff7f2bffef6fff6fbbffef23ffff2bffff33ffff2",
  "3ff6fe7ff6fabffef2bff6ff3ff6f33ff7f2ffffff3ff7ffffff3332f2ffffff2ff2f3g12/22b2fa76f6f6",
  "2372f23232ff2fb2ffe233ff3232f66e77f6fbbbfb26fff2ffffff3232f2f2faff3f33f3effeff3333f3ff",
  "ffff2332f666f2fa6777ff22b2fb76f6f62332fa3232ff22b2ffb33fff2232f26e77f6fbfffa22b2f22ff2",
  "f26676fffffaffbfbbffeffefe2332f2ffffff2f36f62672fa6233f2g12/2732f23f32ff22f2ffe776ffff",
  "ffff6e77feffbbfb77f7f72f32f6aabffa32faff7f77f7effefe6f7ef6ffffff2b3af26e7af26e3bf22bba",
  "ff7efff62b3afa3a3bff2abbffaf3affffffff6e7ff7fabffaffffff2f3af22a3af23afaff3f3bf3effffe",
  "273ff2ffffff673ffa377ff3f63ff266bffa76fff6273ff2363fffaebfffa63fff263ff26e7ff6febffa27",
  "bff26f3fffffffff3fffff3f3ffbeffffeg120/"]

/-- Packed bitset 17 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask17 : Nat := sunMask% [
  "223232ffffffe2323e62327223333267f6762632f3g12/22f63f22323222b23ab373b3ffffff263ff2afbe",
  "ba73333b66f776333f33b2ff3eccdcccffffffd8f88afbbbbb8f9988ecdcfef89f8bg12/88f8888a9888aa",
  "baba99f9b98899888c98c88fbc8abbbbbfc8b898ffffffb8d88c513b73ffffff5111fbd999fb113973f5d5",
  "77g18/11f17313117311117fffffff19f1739d99ff9fbffb33377b319173111f733f517740f000ffffff62",
  "363a4f1f2200518066ff6600f003g12/03f0f10a5f80889c989159b1081108f772e2fffc88ffffff089f10",
  "555f5f32540f98f8ccffffffccdcfec8faae8c9bcceefeee88988bg12/99f9998f98a8899ffc9bdfb988b9",
  "888c98c8g12/889c9899bf99b8d88c013f40fffffff13f0841ff224d7f4465ffc6457f4g13/05ff2843ff2",
  "f233f3af37fb10f3f6015bfc08fbf88f73f3b01bf30113f11f17f04g12/4110c84418a200118ff4dfc6001",
  "0c3g12/00f0a1ffffff24109c9151b908119015f1d19fbddf333fbb1f9191111f9933519ff45464ffffffd",
  "cdccc40322a00110fecfcce989c8bg12/08f0042f3a2280101a9151bffe13000f10e89fbc887b333b20985",
  "0911f11325004g120/233332ffffff4a1038621f32fe9b98ffffff8a989g13/02f810f21011839439b355b",
  "12a1f104654f4ffffffb3f3fb429f91131f11325014801442fffffff85cf8d115f3801540ffd64edf3513g",
  "12/91f5119315138454189155b3881502f614c0affe88b3373b849410999f9fb8dcccc0130fffffffc0120",
  "fe0126f81138fe4d64fb0130g13/82f20f82320f9f139fffffff99131f8412cfafbeafbf333fffffff911f",
  "1fb2722f263000ffffff44744cccb8aa14f100f6f446043017g12/04f0002630001f3018f571b18cb99a04",
  "34c09ffc8877f77facb89cd5ff55b67804a8989cffffff4f58084f1f2281110066f66700b223g12/01f080",
  "1212f0889ffa915ff10ff100acf8c08fbff833373b809110113f113f5f04e6f545fffffffff90862f122aa",
  "f98866ff4622f103g12/22f504aafb88a2f15cbbfdb9ffffff26f5c0afff88f3f33b66ff5cf3ff5972f105",
  "061ff0ffffff46980f443f2284398064dc4e263b23g12/15f91116f880051819f559f10c1901bf3bf39fbe",
  "88b73b3b26bf32151f193c581421f884ffffff611808e998aa31793165dc46211803g13/1f804331802211",
  "81cb159f1391900259cc0ffffff333b3babbfba33fff33f584420110fffffffe899886f133f60118466d54",
  "ffa3323g12/20f5f0225108a89998b151b1391f192d11c2ffbd88bbbbbb20d110333f37305124351f39fff",
  "fff441f29441faa241f286cff6eg18/8fff2c06ff28151f39bfffbb0c3f2cffffff8fbfa8373f3b159f391",
  "51f39347f3cg120/029000ffffff425008465466133113ffffff8b988bg12/62f222ffffff0f18189371b9",
  "0a11004654c4ffffff3b33bf229110131f113ff004223232ffffff40140f41102200110064d4460f1403g1",
  "2/11f11122f2220050189151f1081100041ff0efbcc8b3ff3bffffffd99f993f51f4c45546ffffffc5754e",
  "c45566cc5546f5dd46c6d547g12/c4f546c6554effffffd755ffef5546c45fd7cffdcef77f7fc4d556ff7f",
  "f7f6554e15101affffff7f90085f102a11511875d44e9999bg13/55f4cc9b98a875545ddf55fd195108551",
  "0cadffcf8bbbbbb11919d111f1939500c"]

/-- Packed bitset 18 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask18 : Nat := sunMask% [
  "223232ffffff62323a62323223333267f6762232f3g12/22f23f22323222323ab373b3ffffff263ff2afbe",
  "ba33333b66f776333f3332ff36ccdcccffffffd8f88afbbbbb8f9988ecdcfef89f8bg12/88f8888a9888aa",
  "baba99f9b98899888c98c88fbc8abbbbbf889898ffffffb8d88c111173ffffff5111fbd999fb111173f5d5",
  "77g18/11f17313117311117fffffff19f1739d99ff9fbdfb33337b119173111f733f517700f000ffffff62",
  "323a4f1f2200110066ff6600f003g12/01f0f1021f008898989151b1081100f732e2ffbc88ffffff009f10",
  "555f5f30500f98f888ffffffccdcfec8f8aa889988eefeee88988bg12/99f9998f98a8899ff899dfb98899",
  "888c98c8g12/889898999f99b8d88c013f00fffffff13f0841ff22457f4465ff46457f47g12/01ff0003ff",
  "2f233f3af17fb1093f20153fc08fbf88f33f3b01bf30113f11f17f04g12/4110884010a200118ff4dfc600",
  "1083g12/00f0a1ffffff0010989151b108119015f1d19fbd9f333fbb1f9191111f9131519ff45444ffffff",
  "dcdccc40102200110fecdcce98988bg12/00f0002f322200101a9151bff811000f10e09fbc8833333b0090",
  "10111f11305004g120/233332ffffff421018421f32fa9998ffffff8a989g13/02f010f210110310399351",
  "b10a1f104654f4ffffff33f3fb029f11131f11325014801402fffffff014f8d115f3801500ffd4469f1513",
  "g12/91f5119315138014189155b3881502f414c08fbc88b3373b809410999f9fb8dc8c80130fffffffc012",
  "0fc0122f81130fe4d64f90130g13/80f20f82120f9f131fffffff99131f8412cfafbeafbf333fffffff911",
  "f1fb2722f043000ffffff44744cccb8aa14f100f4f446043013g12/04f0000630001f3018f571b18cb99a0",
  "430c09ffc8877777f8cb89855ff55347004889898ffffff4f10084f1f2201110066f667001003g12/01f00",
  "01210f0889ffa915ff10ff10004f0c08fbff833333b009110111f113f5f0466f545fffffffff10862f122a",
  "af98866ff4622f103g12/22f100aaf98822f118bbf9b9ffffff26f1c0afff88f3f33b66ff54f3ff1132f10",
  "5041ff0ffffff44180f441f2204190064dc46263b23g12/15f91116f800051819f559f10c19013f3bf39fb",
  "c88373b3b26bf32151f1134581421f800ffffff611808e998aa31191165dc46211803g13/1f80033180221",
  "1818b159b13919002518c0ffffff333b3babbfba33fff33f580420110fffffffe899886f113f20110064d5",
  "47f23323g12/20f1f0221100a89998b151b1391f112511c2ffbd88bbbbbb209110333f33305124151f39ff",
  "ffff441f29441f2a041f2864ff6eg18/0fff2806ff28151f39b7ffbb0c1f28ffffff8fbfa8373f3b159f39",
  "151f39345f3cg120/021000ffffff421008465466131113ffffff8b988bg12/22f222ffffff0f10189351b",
  "10a11004654c4ffffff33333f029110131f113ff004223232ffffff40100f41102200110064d4460f1003g",
  "12/11f11122f2220010189151b1081100041ff08fbc8833ff3bffffff999f993f51f4c45546ffffffc5554",
  "ec45566c45546f5d546c45547g12/c4f546c65546ffffffd555f7cf5546c45fd7cffdcef7777fc4d556ff7",
  "f77f4554611101affffff5f10085f102a11111875d44e99999g13/55f44c9b98a855545ddf55fd19110815",
  "10ca9fbcf8bbbbbb119119111f1931500c"]

/-- Packed bitset 19 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask19 : Nat := sunMask% [
  "g21/efffffff7ffff76fefff7g21/6f6g27/efffff77g11/77feg30/ddddffdcffffffdg21/dfcdfffeg11",
  "/deffffdcdfffddg10/cg10/dcg27/5fd7ff5f5g28/ddfff7f77ffffffffdg23/5d7g11/5g29/ddg11/eg2",
  "1/dfcfffffffff7dfffffdefff7feg15/dfffffdf5fff5dg23/efeffffddfffffffeffeg21/ddecfffffef",
  "ffffffeffeefefcccg13/efeffffffddg29/efffffff5fff6f7g23/7fffffffffefffffdfffffffdfff4ff",
  "fffff7fffff7fffffdfff5g31/775fff7dff6f6fff7g25/6f6fef755fdfffdfefff5f5fffdffff7g11/dff",
  "df7d5g23/efffdf55ffcfcdefcffcg22/efefef67ffd75fffeffeeff74effffcddff777ffcfefffdff5dfe",
  "7cg145/effdfddfffffffeffdg20/7f5d7fffefff755fdfffffffe75f4fffffff7f7fff6dfffffdfd5g46/",
  "57g21/dd7fff67eff75fffffdefff74c4ffffddff777ffff5ffffffdffffcg23/efffffffffefefffcffeg",
  "38/dfffffcffeg26/efeg145/ef77777fff777g26/d6f4ffffffff5ffdfffdfffefcdcfffffdg20/5g34/6",
  "ff76fffff7g25/6ff7eg13/ef7effffffff7f77ff6ffffffff7ffeg29/5fff5fffffff6g23/6fcf5f7feff",
  "f55dfdfdfdfffffff7fffefff77g10/ddffffeg35/ddddffdffdg32/dddfdfdfdg34/ddg33/6d55ffeff6g",
  "20/7dfdffefffff5f5fffffffffdf5cffffddffffffff6d7ffffff7ff6f5g27/7ff7g32/6fffef7ff7ffff",
  "ffffefffeg31/6g149/77ff7g44/77g22/77fffff7g11/7g149/75g11/eg22/5cg10/dffffffefffffdfff",
  "ffdg22/5g27/55f7ff5df5ffdg24/dfefffffffff5ffffdffeffd7fcg14/5dffffddfffff5fff"]

/-- Packed bitset 20 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask20 : Nat := sunMask% [
  "g21/eg43/7g33/77g11/77feg37/cg35/eg47/eg33/7g35/7ff7g111/dg41/dfffffdg30/eg41/dfdg37/e",
  "feffffffddg29/efffffff5g29/7fffffffffefffffdg67/777fff7fff7g31/6feg28/7g16/7g25/efffff",
  "fdffffcdg34/e7ffffdg18/ddffff7ffffeffffff7dfffeg145/effdg34/7fff7ffffffffdffdg25/edfff",
  "ffdffdg69/df7ffff7efffdg18/ddff777ffffdffffffdg28/efffffffffefeg81/efeg145/ef7f7fffff7",
  "f7g27/7f4g11/dg17/dg55/efffeg31/efffeg31/eg11/eg65/6fdfff7fefffdddg22/7g10/ddffffeg35/",
  "dg119/6ff7g26/7dfdffefffffffdg18/dffffffffeg11/eg71/7ff7g44/7g391/7g36/dg10/dg18/dg50/",
  "77f7ff5ff5g27/dg40/ddffffddfffffffff"]

/-- Packed bitset 21 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask21 : Nat := sunMask% [
  "g21/efeffffffeffffeg18/e7feg15/77ff7g12/effefeff7f7feeg46/efdg21/effcg14/dffffdcfdffff",
  "ffeffcg11/eefeg14/7ffff7g61/7ff7g11/77g12/77ff7g23/6eg14/5f66ffffffefff66g18/cffff5fff",
  "fffffdfffdf7ff5ef7ffeff7ff7fffffeffffffcfdffdffffdg131/eg17/efffffff65ffcg19/d5fffdfff",
  "ffff77ffff77fff6f7fff77g11/77fffddfffdg32/5df7fddffff4dg22/5fff5fffffff45dfdffffffff5d",
  "f5f7fff7fffdfff77g14/dg11/6g15/effffffffeffffeg18/effef6fffffffffdfedffdfffffffc7ffffe",
  "dffcfc7fffffeffcfffffffdg248/7ff6g63/d5cff7df7cffdfeff7ff7effffcff7f7fcffcg16/7f7g15/5",
  "efffddfdffcff5g33/5fdfffffffffdfdffe7g11/7f7g19/7g28/df7fff7g19/dfffdfffffffffdfdfffff",
  "ffffdff77fff7fffdfdfffffffdfffdfffffdg11/eg16/66efffef67fff7g19/7fefeg11/eff7ff76fff7g",
  "41/eg23/ccefffceg18/effdfcfffffffefffcfffffdg24/eefffdfffffdffffff7ffffeg16/6edfffdc7f",
  "ff4g19/d5fdfdfffffff5fdfff5ffff5ffdddffffffdffefdg16/dg131/6g19/efffcf66ff4g22/dffffff",
  "fffcfddffdffff7fffdf7fffeffffdffffffffecfdg16/7f7g15/7feeffffeefeff6g24/eg37/77f7g139/",
  "7fff77g14/df7fdfffdg30/7ffffffffdfdfd7ffffdfdfdg29/dg12/eg22/eeg24/ddfdfdfffffffdddfdf",
  "fffffffdddcfffffffffefeg16/ddffffffff7f66g14/5dfecffffeffdf4g19/cffdf6g12/df5dffefdd56",
  "ff7ff7cffdfeff7f7fccddg19/eg14/5cfffddffc75dffeg18/ddfcfcfffffff55dffdf5dfd5f5ffcf77ff",
  "edffdffffffffddddfdg12/"]

/-- Packed bitset 22 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask22 : Nat := sunMask% [
  "g21/eg13/eg19/7feg15/7g19/efeffff7g96/dg27/eg81/7ff7g72/eg11/eg41/dg17/eg295/7g23/7g11",
  "/eg17/7fffffffdg19/dg27/eg35/eg17/dg17/cfdfffffffffcfffffffdg316/7efffdg19/cffff7ffffc",
  "g35/efffdfffffcg53/eg185/7g23/7feg24/7g66/dffffeeg21/dfffffffffefffeg31/efffffffffdg28",
  "/eg32/5fdfffffffff7fffff5g19/eg177/7ff7g22/dfffffffffefffffdg19/dfffffffffcfdg37/eg10/",
  "eg65/7g212/7g129/efffffffffefeg58/6g22/dg17/dffffff7g17/7g40/efffdfffdf5g23/dfefffffff",
  "ff7fffffffffdfffffef7g17/dg16/"]

/-- Packed bitset 23 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask23 : Nat := sunMask% [
  "g21/efeg30/e7feg15/7g16/effefeffff7g73/eg35/eg12/efeg14/7ffff7g76/7g67/effff7g234/6g12",
  "0/7g23/7g494/7g12/eg11/efffffffffeg35/eg12/7g65/7g19/7g30/7fff7g108/efffffeg28/eg90/ef",
  "fffeg23/eg43/eg16/7g21/7fffffff7fff7g20/7g11/7fffff7g19/eg177/7ff7g89/7g18/efffffeffff",
  "7g24/eg40/7g139/7fff77g143/eg63/efeg28/77g28/7g19/eg27/7g17/7ffeg45/ef7g25/efefffffff7",
  "g15/eg36/"]

/-- Packed bitset 24 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask24 : Nat := sunMask% [
  "g21/efeg31/7feg15/7fff7g12/effefeffff7g49/eg41/dffffdeg11/cg14/eg14/7ffff7g61/7g14/7g6",
  "0/7ffffffeffff7g18/dg23/eg191/65g22/dffffdfffffff7fffff7ffff6ffffff7g11/7fffffdg37/df7",
  "fffffff5g23/5g11/dfdg15/7fffffffdfff7g387/eg64/7dfffdffeffffeg11/efffffffffcg35/efffdf",
  "ffffcg53/eg34/7g30/7fff7g19/dfffdfffffffffdfdg13/7fffffffdg19/dg11/eg51/efeg18/eg70/ce",
  "ffffeg18/effffeg11/dg31/eg16/7g21/7edffffc7fff7g19/d5fffdfffffff5fffff5ffff7ffffdfffff",
  "fdffeg150/7g64/dfffdffff7g24/dfdg18/7g18/efffffefeff7g24/eg37/7ff7g161/7fdg100/eg23/eg",
  "24/ddfdfdg23/efffffffffefeg17/dg10/7g16/dffcfffffffff7g19/cffdg14/dffdffeffd7g17/7g24/",
  "eg15/dfffffffef7g25/cfefffffff7fdfffffdfffffffefffffffffdg11/dg14/"]

/-- Packed bitset 25 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask25 : Nat := sunMask% [
  "g21/eg51/7g19/effff7f7g124/eg81/7ff7g29/7g339/7g17/7g52/7g35/6g12/7ffff7g12/7g451/7g15",
  "/7g11/7ffffffeg35/eg63/eg185/7g122/eg32/eg74/eg11/eg32/7fffff7g19/eg177/7ff7g107/eg11/",
  "eg63/7f7g212/7g139/eg60/6g65/7ffeg37/efffffffff7g35/7g12/7ffff77g33/"]

/-- Packed bitset 26 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask26 : Nat := sunMask% [
  "effffeffffffe6ff7feefeffe7fff6e7ff7eg19/6fe7ffffef7fffffff7fff7g12/effefef7ff7g17/7ecf",
  "fefdg54/cffcffefffffdffffdcffffddffdfdcffcffffffffeffeg11/eg15/7g11/7ff7g26/7f7f7ffff7",
  "ff7f77g10/77g26/7fff7fff777cg11/efff7fcfff6fcfffffefffeg19/dfffffcfffefcfffffdffffffff",
  "f6fffffeg19/dfffffffff6fdfffecffffffeffffeccfefeccffecg25/dfdfddffcedcdfffcffffffccfde",
  "cdcfcecg12/eefeffddfffdfffceccffffdfffffff7ffffc5fff7cdfff5e5g22/dffffdcfffffeffffff7f",
  "ff5effffff5fff5fffffdf7fffffdfffff7fff7fffff7g12/e7ffffc6fcf7c6f5fff7g37/5fdd7f5fdfeff",
  "fff7f5f5dffdfff7ffffdffdfff7fffdfff5fffffefcfffffffefffeeef6feffffffeefffeg18/eef6ffef",
  "feffcef5ffdff5fffef7fcdff4fcdffcfcfff7ffeefcffdffffdfffcfcg120/effffeffffffeeff7eeeff7",
  "6fefffdg24/cefcfdfff777cff57df7f5f5ffffffd6f4f4fffffff7ffffceffffdffff5fff47cdg17/dff5",
  "f7cfff6cg27/575dffd77cff77cdff5ffcffffffff5f7effefcfff7fffffcffdffffffffceccfffeffffff",
  "feeffefecffeffdffefecffeg19/cfffefffffefdg11/ddfffffcffeg19/ddffffffffefeffeeeffffffef",
  "ff6efcfeefd7f566f6ff6eg18/c4f667efff67dff57efffffffcfdfeffffffdffcfef7f77fffffffddfff7",
  "fffc66fffefcffffffeffffecg11/eg23/cdfcfddffefdfffffffdfffdcffdfffdfffcg12/dffdfffdfffd",
  "ffffffefffedg12/eef566eeffece6ff6eg18/e7f575efffedf6ff7cg23/cf7f77feefffff7fffdfff565d",
  "ffffcfffffff6ffffdcff67fffde4f7ff6eg18/d5fdf5dffcefddfdfdf5fdffdcfd6dfffff7dffefef7ff7",
  "ffeffffdfffffffff74effeecffffffe7ff6efffffff5fd75fdffeg20/dfc65ffff67e5fd7ffdfdfdfdff7",
  "df5fceffffffff7ff7feffffff7fff7fffc65efffeffffffffeffeeeff77feff5f4f7ff7g20/4f5f5ffff7",
  "feefdfcf5f5f5fdff7dfdf5e6g12/eefdfff7fff7fff764g13/6fffff6fffefffffffeff6eg28/6ff7ff7f",
  "fffffffeff6g14/7ff7ffffffff7ffffffff7eg133/7ff7ff7f77ff7f7f7g27/777g10/7ff7f7ffffff7ff",
  "7f7f7g27/777fffefefffffffeg10/dcfdeefdg35/efffeddfdfdfcfdecddfffdg30/cfffefffffffe7ff6",
  "fd5f57fcdf57ff5ff6g19/ccfdefcfff6fffffffd7fdffeffd6fd5ffffcfffffffff7g16/56ffffeg12/6f",
  "fffc6ffdfdfff5ffeg20/5f4effffdeff5f57ffffdfffff56ff5ffeffffdfffffffffdfdfff5fffffff46f"]

/-- Packed bitset 27 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask27 : Nat := sunMask% [
  "g55/7g17/7fff7g42/cffffdg66/dffffdcffffdffffffcffcg11/eg69/7g11/7g76/efffffeg23/dg11/d",
  "g53/dffffcg13/efefecdfffcg25/dfdfdg18/edfffcfcg17/eg16/effffdg13/5g10/e5g27/dg13/7ffff",
  "effffff7g11/7g11/7g29/6fcf7fffdfff7g37/dfdfffffdfffffff7fdfffffdfff7g27/dg15/efeffffff",
  "effffeg18/effeffffffffdffdffdffdfffffffcfffdffdffcfefffffffffcfffffffdg180/eg18/7fff7f",
  "ffffffeg11/7fffffefffffffff7g30/dffffdg27/dfdffffffdffffcfffdffcffffffffdffeffffefffff",
  "ffffcg14/dg18/cfffffdfffffcg22/dg11/dg11/ddfffffcg34/effffeg13/cfeffdffdfff6fffeg18/cd",
  "feffffffffdffdfeg18/dffffef7g11/dfff7g11/eg51/eg20/eg41/eg23/efffffeg23/effdfffffffffe",
  "g35/eg16/dffffeg13/cfffffffffdfffffeg18/d5fffdffffffddfffdf5ffffddfffdffffffdffeg85/7f",
  "ffffff7g29/7g46/effdg27/7g11/efdfff7fffffdfffffdg17/efdfff7g29/6fffefffffffeg65/7g161/",
  "7g39/7g180/eg23/cffffffdg22/cg17/dfffffeg11/cg50/dfffffdfff7g25/cfffffffff7fdfffffdg17",
  "/dg11/dfff7g10/"]

/-- Packed bitset 28 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask28 : Nat := sunMask% [
  "g21/eg13/eg29/7fffffff7g19/efff7ff7g96/dfffffffffdfffffcg11/eg81/7ff7g38/7g32/eg41/eg1",
  "7/efffffeg52/efefffffdg33/dfdg16/eefefceg14/efefffffffdg37/5g45/dfffffff5g11/7g11/7fff",
  "7g33/dfff7g53/7fdfffffdg19/dg27/eg13/eg39/dfffffffefffdfffffcfdfffffffffefffffffdg149/",
  "eg53/dfffffffeg17/efffffffffdg69/df7ffff7efffdg11/dfffffffdfffffffffcg39/dfffffcg53/cg",
  "23/dg285/eg28/effefffeg31/eg43/dfdg33/dfffffffff5fdfffffdg11/efff7g53/dg115/dfff7ff7g3",
  "2/efffff5fdffffff7ffdffeg14/efffff7g33/eg43/7ff7g26/7ff7g212/7g200/7g29/eg10/dfffffd6f",
  "fdg14/7g44/dfffff5g32/eg17/6ff5ffeg14/dfffff5g10/"]

/-- Packed bitset 29 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask29 : Nat := sunMask% [
  "g21/efeg11/eg25/7fef6fffffff7g19/effffff7g11/77f6g36/dg47/dffffffffdg15/eg81/7ff7g12/7",
  "g14/7f7g42/eg11/6g26/dff4ffffffff7ffdfffffeff7ff7g14/dfffffdfffff7g146/eg47/efffffdff7",
  "ff7fffff4ffffffff7g14/7g31/dfffff5dff7g31/6g12/5ff7f5fff5ffffffff7g11/dffdf77g24/eefff",
  "ffdffffecg29/efffff7g11/effffeeffffeddffff7ffffefffffffdg307/7ffd7f6ff7ef77g11/7fd7fff",
  "fddff7f7ffefefffffffffeg25/efffddffffcfeg46/dffffcg29/eg147/efffffff6fff7g25/6fef4ffff",
  "ffff7ffdg17/dg17/5ff7g31/ddffffceg28/ccfefffeg13/effcdg13/effffffffddfeg26/efffffdg32/",
  "6fecff7fffff55fffff7f6g10/edfff7g11/df5ffe7g34/ddg47/dg64/dffdff6ff4g26/6dfcffefffff57",
  "fffff7f7g11/dffffffffeg11/eg26/eg11/eg26/6fffef7ff7g29/7g14/6g152/dg44/7ffffffdg23/dg3",
  "6/eeeg41/7f7ff7fffffffff7f66ff7ff6fffeg22/7g26/eg10/5g29/dffffffff7ffffffff6ff5ffdffff",
  "fdfffff7ffeg41/ddffdf5dffeg26/dffcffffffff5ffdff5ffef57ffefffffdfffffffddfffffdfffff7f",
  "ff"]

/-- Packed bitset 30 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask30 : Nat := sunMask% [
  "g21/eg39/7fff7fffffff7g26/7g11/77f6g93/dg97/7g75/eg11/eg26/dff4ffffffff7ffdffffffff7ff",
  "7g14/dfffffdfffff7g146/eg47/efffffdg11/4ffffffff7g14/7g37/7fff7g31/6g21/5ffffffff7g11/",
  "dffdff7g24/effffffdffffedg35/7g16/eefffffddffff7ffffefffffffdg311/7ffff7eff7g11/7fd7ff",
  "ffddff7f7g40/efffffffffefeg51/cg29/eg147/efffffff6g29/6fff4ffffffff7ffdg17/dg20/7g38/e",
  "g31/efffeg13/effeg26/eg65/eg11/d7g23/7g11/dffffeg35/dg119/6ff5g26/7dfdffefffff7g20/dff",
  "ffffffeg11/eg71/7ff7g44/7g152/dg44/7g200/5g29/dffffffff7g14/dfffffdffffffffeg41/ddffff",
  "5fffeg26/dg11/5ffdfffffffd7ffeg13/ddfffffdfffff7fff"]

/-- Packed bitset 31 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask31 : Nat := sunMask% [
  "g21/eg51/7g19/effffff7g124/eg81/7ff7g29/7g105/7g233/7g17/7g52/7g35/6g12/7ffff7g12/7g42",
  "/eg11/eg59/eg11/eg324/7g15/7g11/7f7ffffeg35/eg63/eg185/7g122/eg32/eg74/eg44/7fffff7g19",
  "/eg18/7g158/7ff7g45/7g61/eg11/eg65/7g212/7g139/eg60/7g65/7g50/7g48/7ffff77g33/"]

/-- Packed bitset 32 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask32 : Nat := sunMask% [
  "g21/eg51/7g19/effffff7g11/7g112/eg81/7ff7g123/7g11/7g17/dfffffdg209/7g17/7g52/7g35/6g1",
  "2/7g17/7g11/dg30/eg11/eg53/efffffeg11/eg324/7fff7g11/7fffffffdfff7f7g40/efffffffffcg48",
  "/dffffeg185/6g42/7g112/eg119/7fffff55fffff7g12/effff7g11/dg157/dff6ff5g32/efffff5fffff",
  "fff7g11/dffffffffeg38/eg44/7ff7g29/7g167/dg44/7g200/5g47/6g11/dffffffffeg41/ddffff5g42",
  "/5fffff5fffff7g16/ddfffffdfffffffff"]

/-- Packed bitset 33 in the quad geo5r04neg x certificate. -/
noncomputable def certificateQuadGeo5R04NegXMask33 : Nat := sunMask% [
  "g21/eg78/7g11/7g194/7g126/7g11/7g233/7g17/7g52/7g35/6g122/7g16/eeg16/eg324/7fff7g11/7g",
  "11/7f7g40/eg63/eg185/7g29/6g12/7g112/eg17/effeg105/7g23/7g172/7ff7g26/7fffffeg12/7g61/",
  "eg38/7ffffffff7g29/7g212/7g113/7g203/7g42/7fffff7fffff7g33/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2880/"])
private noncomputable def m2 : Nat := certificateQuadGeo5R04NegXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo5R04NegXMask1
private noncomputable def m3 : Nat := certificateQuadGeo5R04NegXMask2
private noncomputable def m4 : Nat := certificateQuadGeo5R04NegXMask3
private noncomputable def m5 : Nat := certificateQuadGeo5R04NegXMask4
private noncomputable def m6 : Nat := certificateQuadGeo5R04NegXMask5
private noncomputable def m7 : Nat := certificateQuadGeo5R04NegXMask6
private noncomputable def m8 : Nat := certificateQuadGeo5R04NegXMask7
private noncomputable def m9 : Nat := certificateQuadGeo5R04NegXMask8
private noncomputable def m10 : Nat := (sunMask% ["g2880/"])
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := certificateQuadGeo5R04NegXMask9
private noncomputable def m13 : Nat := (sunMask% ["g2880/"])
private noncomputable def m14 : Nat := certificateQuadGeo5R04NegXMask10
private noncomputable def m15 : Nat := certificateQuadGeo5R04NegXMask11
private noncomputable def m16 : Nat := certificateQuadGeo5R04NegXMask12
private noncomputable def m17 : Nat := certificateQuadGeo5R04NegXMask13
private noncomputable def m18 : Nat := certificateQuadGeo5R04NegXMask14
private noncomputable def m19 : Nat := certificateQuadGeo5R04NegXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo5R04NegXMask16
private noncomputable def m20 : Nat := (sunMask% ["g2880/"])
private noncomputable def m21 : Nat := (sunMask% ["g2880/"])
private noncomputable def m22 : Nat := (sunMask% ["g2880/"])
private noncomputable def m23 : Nat := (sunMask% ["g2880/"])
private noncomputable def m24 : Nat := certificateQuadGeo5R04NegXMask17
private noncomputable def m24c0 : Nat := certificateQuadGeo5R04NegXMask18
private noncomputable def m25 : Nat := certificateQuadGeo5R04NegXMask19
private noncomputable def m26 : Nat := (sunMask% ["g2880/"])
private noncomputable def m27 : Nat := (sunMask% ["g2880/"])
private noncomputable def m28 : Nat := (sunMask% ["g2880/"])
private noncomputable def m29 : Nat := certificateQuadGeo5R04NegXMask20
private noncomputable def m30 : Nat := certificateQuadGeo5R04NegXMask21
private noncomputable def m31 : Nat := certificateQuadGeo5R04NegXMask22
private noncomputable def m32 : Nat := certificateQuadGeo5R04NegXMask23
private noncomputable def m33 : Nat := certificateQuadGeo5R04NegXMask24
private noncomputable def m34 : Nat := certificateQuadGeo5R04NegXMask25
private noncomputable def m35 : Nat := certificateQuadGeo5R04NegXMask26
private noncomputable def m36 : Nat := (sunMask% ["g2880/"])
private noncomputable def m37 : Nat := certificateQuadGeo5R04NegXMask27
private noncomputable def m38 : Nat := (sunMask% ["g2880/"])
private noncomputable def m39 : Nat := certificateQuadGeo5R04NegXMask28
private noncomputable def m40 : Nat := certificateQuadGeo5R04NegXMask29
private noncomputable def m41 : Nat := certificateQuadGeo5R04NegXMask30
private noncomputable def m42 : Nat := certificateQuadGeo5R04NegXMask31
private noncomputable def m43 : Nat := certificateQuadGeo5R04NegXMask32
private noncomputable def m44 : Nat := certificateQuadGeo5R04NegXMask33

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [7277]
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 24 m1 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [18331, 7291, 63846, 63828, 180197, 181048, 43528, 134343, 18429, 63967, 7490, 7511, 26195,
    142121, 174, 205338, 87379, 31341, 53850, 24065, 53913, 107769, 18639, 7482, 43190, 24508,
    68892, 18523, 7552, 43671, 64185, 139763, 69096, 18920, 88346, 131509, 154550, 163701, 8090,
    33223, 7966, 42443, 255985, 7989, 200150, 54188, 222404, 230980, 169405, 105980, 26249,
    144282, 54283, 8147, 121920, 30571, 109879, 174903, 19238, 8988, 85741, 8594, 19690, 113719,
    83787, 182510, 134510, 180331, 8394, 106179, 70879, 109860, 225970, 64473, 190438, 47812,
    69133, 79215, 200327, 36202, 112129, 87412, 190240, 31491, 150363, 259815, 203712, 31543,
    189107, 33957, 108173, 111658, 98689, 69115, 54624, 54466, 36330, 47828, 101059, 180351,
    100968, 210629, 211892, 31403, 1329, 7675, 29745, 64533, 20242, 46559, 26437, 182421, 106291,
    69614, 19561, 176481, 142829, 204672, 48636, 74727, 161772, 189031, 133005, 71895, 135838,
    184093, 36134, 54005, 1565, 206042, 248013, 65145, 55449, 136322, 231023, 113967, 106564,
    1711, 192797, 204648, 10005, 151895, 113839, 195688, 44128, 279527, 246614, 184382, 149396,
    244748, 20548, 26652, 49944, 164300, 176841, 151922, 45487, 79472, 194921, 204710, 136453,
    55793, 46955, 266480, 237254, 102734, 190278, 145624, 88173, 142921, 169884, 66036, 140838,
    10530, 111467, 95412, 1186, 1512, 2001, 133142, 89038, 55864, 2051, 28332, 9866, 83954,
    165949, 161435, 2111, 134764, 2998, 1611, 206544, 72162, 206670, 192773, 183386, 69359, 2287,
    69714, 2290, 86055, 48993, 20527, 193429, 214417, 223148, 101403, 21473, 273438, 156401,
    141957, 29995, 20650, 194940, 9810, 37072, 75140, 92721, 69499, 95036, 140255, 173496, 190833,
    96472, 21709, 177126, 44270, 58029, 86417, 95279, 252205, 28802, 42909, 140095, 58319, 260109,
    96632, 233754, 20184, 3825, 184491, 87744, 80236, 24916, 11788, 145581, 94510, 140391, 141872,
    194971, 24693, 136348, 55624, 3268, 48720, 66438, 46058, 106746, 188301, 48807, 161374, 69433,
    56267, 28186, 57817, 165506, 65287, 107894, 184390, 145657, 211439, 99046, 272615, 140260,
    206810, 174987, 156978, 277151, 41704, 140286, 20140, 35672, 187610, 114829, 197665, 99115,
    109767, 21916, 11410, 256004, 231499, 57165, 90205, 58745, 26882, 170055, 89697, 127282,
    25484, 11585, 133721, 229767, 57450, 211945, 70138, 44748, 22115, 235626, 77745, 29926, 12743,
    240828, 233236, 214918, 114123, 192674, 128803, 1778, 122070, 20123, 89872, 122637, 263828,
    12050, 95010, 107871, 3415, 112309, 102372, 201061, 58220, 2829, 219838, 114661, 101870,
    177332, 66025, 21071, 206957, 50489, 156927, 37593, 268103, 233791, 114953, 277673, 248117,
    145863, 225566, 129574, 115072, 276884, 97148, 242366, 84170, 67291, 229678, 285720, 177688,
    142986, 195102, 59359, 93398, 285737, 285748, 260213, 175552, 271023, 283435, 251271, 160144,
    184890, 285760, 256170, 254422, 4708, 250378, 285782, 285800, 22464, 281649, 278127, 185045,
    173759, 59780, 97708, 157731, 137454, 269883, 141111, 285817, 185177, 81221, 67528, 239892,
    231340, 59996, 269602, 205845, 115598, 259188, 243376, 214531, 268951, 261398, 191404, 137767,
    178192, 81377, 34820, 50953, 155915, 103093, 196323, 279964, 115692, 178291, 205859, 87903,
    81504, 243506, 207853, 285836, 240399, 207863, 222668, 285844, 282118, 173291, 60649, 283972,
    237396, 5508, 118823, 207968, 86857, 266948, 205557, 267611, 282287, 134677, 252119, 51542,
    263430, 227536, 238263, 224441, 285866, 237518]
private theorem eq2c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [133739, 251484, 116332, 285872, 198579, 265418, 226232, 267059, 263411, 232561, 67811, 116386,
    276221, 147144, 224576, 153342, 221246, 232011, 187852, 110450, 233481, 229461, 270427, 39631,
    6154, 227724, 241558, 279059, 260648, 215881, 211677, 112598, 82172, 232159, 271865, 191853,
    260799, 186193, 104154, 168085, 226332, 272970, 82297, 213478, 104200, 147752, 179034, 150674,
    227863, 190076, 230384, 104392, 285899, 208737, 249653, 82599, 144676, 6734, 243757, 6782,
    285918, 259981, 252171, 247185, 40072, 70418, 104668, 236436, 179146, 216060, 138482, 138499,
    240593, 228065, 218766, 117229, 29326, 43371, 285923, 199197, 131190, 202842, 138707, 218799,
    23380, 62425, 117278, 117296, 233321, 179279, 232468, 40375, 131326, 280874, 228180, 52748,
    248948, 52784, 225739, 243130, 285943, 159135, 62494, 202940, 52816, 274559, 159140, 250934,
    186798, 243862, 186818, 151316, 179353, 76027, 264065, 30178, 109338, 234792, 174462, 277793,
    239535, 179406, 209404, 125467, 236809, 70534, 251949, 108931, 278171, 228384, 163371, 274573,
    277047, 98383, 159501, 239617, 127993, 209470, 263283, 228447, 285966, 125636, 174810, 98403,
    280742, 148890, 204191, 169177, 163534, 228495, 209610, 267128, 179985, 273572, 63548, 240188,
    160381, 240698, 181162, 187312, 18035, 285974, 171390, 105613, 68684, 209720, 268504, 53687,
    98568, 68715, 240052, 73509, 239684, 108448, 273603, 63776, 46993, 105791, 181037, 105798]
private theorem eq2c450 : m2c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [47223, 55, 23914, 188524, 181392, 95964, 200073, 18950, 113473, 111253, 31161, 78738, 126839,
    108195, 159824, 63888, 96075, 53814, 73578, 78339, 7444, 18509, 18736, 180241, 85522, 344,
    26261, 7399, 181448, 18868, 53870, 128519, 188219, 160647, 19315, 176434, 227047, 27211,
    53930, 64746, 200207, 88855, 106091, 19134, 206439, 19673, 8177, 30853, 181506, 54766, 209802,
    107718, 94315, 222391, 257363, 231461, 120445, 36337, 100985, 113616, 55036, 69623, 8867,
    88571, 48208, 214292, 94322, 54976, 33557, 48075, 128048, 214318, 1316, 1382, 34086, 48230,
    1097, 65420, 48348, 19152, 172722, 56667, 37550, 106207, 89147, 88912, 154578, 190554, 168547,
    151884, 194235, 55479, 48895, 10136, 131890, 230996, 173398, 26665, 203821, 215500, 25341,
    176916, 157063, 70026, 22131, 184598, 11744, 12868, 48112, 34025, 1372, 1974, 135234, 54807,
    1230, 100955, 1430, 194019, 32842, 44041, 254380, 155339, 113941, 3028, 77255, 109038, 66350,
    189929, 172674, 9500, 111999, 34277, 120850, 140172, 49069, 195507, 161991, 72044, 9195,
    112044, 174920, 65717, 176594, 129130, 173473, 211908, 129178, 154775, 210014, 129241, 231528,
    250180, 77627, 12383, 49701, 169229, 66915, 22015, 166406, 200894, 98833, 136237, 94965,
    22163, 95344, 89748, 107011, 111296, 89780, 95401, 35740, 71810, 8405, 27690, 8735, 200277,
    2040, 76316, 2135, 77327, 55941, 133744, 48475, 127554, 135511, 3253, 30335, 169446, 225364,
    88534, 56216, 182478, 87642, 28171, 65771, 119985, 69481, 56875, 88184, 120888, 12920, 197576,
    99071, 235594, 73709, 77599, 80671, 232974, 75218, 215196, 136522, 25430, 25520, 75266, 71098,
    101879, 165575, 144369, 107077, 190929, 219000, 80762, 67240, 243255, 285996, 191003, 145950,
    13262, 227188, 286015, 207565, 239720, 59731, 97677, 271999, 196258, 286023, 196287, 146441,
    185127, 94542, 262217, 224065, 60006, 267842, 199500, 5477, 115947, 262432, 273793, 14934,
    275649, 275157, 263481, 119558, 258727, 236377, 280861, 224549, 286043, 88626, 6093, 208400,
    76970, 103989, 272227, 87944, 104032, 210395, 246938, 246945, 164040, 82279, 208543, 280015,
    134188, 286062, 265883, 6553, 161187, 16253, 188003, 156113, 208966, 237180, 237195, 62360,
    257912, 40276, 180985, 245335, 243810, 175835, 256866, 228214, 286066, 202946, 125107, 125144,
    99594, 241861, 62653, 118000, 187233, 139312, 156348, 239662, 167885, 183569, 139356, 253730,
    241961, 240163, 92168, 258085, 280217, 282763, 164738, 35328, 183173]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [32766, 70609, 26166, 26177, 180218, 88333, 53800, 43625, 131344, 35935, 88744, 193279, 69043,
    193621, 211567, 113468, 166022, 47677, 63877, 45628, 30363, 31374, 47330, 27329, 8012, 63947,
    78815, 48191, 19101, 8532, 47449, 18766, 54487, 54432, 135082, 168952, 26329, 70913, 215734,
    200365, 35462, 84976, 30803, 27851, 100995, 45539, 87429, 184133, 210595, 89056, 181310,
    237051, 50157, 57388, 195834, 220452, 26132, 70885, 131783, 78904, 1270, 48142, 29936, 135258,
    26475, 76261, 24252, 127180, 200448, 31231, 2081, 96177, 268088, 195497, 9070, 195570, 76541,
    79286, 140646, 10909, 220398, 102708, 238559, 108604, 11043, 189253, 233637, 101755, 3522,
    96533, 58364, 85023, 71276, 98823, 184584, 86151, 136743, 193728, 214815, 220732, 201661,
    226811, 230051, 123502, 123532, 45086, 268303, 71353, 281103, 104079, 191868, 116933, 174247,
    261641, 147774, 280840, 16280, 286084, 6696, 227973, 40216, 121524, 75984, 53066, 256331,
    225305, 18024, 286100, 222360, 246350, 231274, 149056, 286113, 26122]
private theorem eq4 : m3 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [193373, 27182, 24028, 78696, 53764, 35454, 26177, 27158, 190387, 73531, 53777, 100453, 7381,
    35973, 43706, 35935, 88755, 142350, 68897, 33973, 73546, 54593, 193621, 111616, 30277, 74043,
    166022, 26132, 33869, 27529, 48017, 88797, 176328, 7885, 121454, 8012, 47330, 105965, 63947,
    54409, 47974, 31375, 46510, 77088, 47932, 76261, 215734, 24252, 126863, 47677, 189357, 215466,
    54487, 19371, 84976, 134230, 1235, 26479, 100995, 781, 211214, 96177, 211551, 227073, 21465,
    114231, 80630, 84798, 114262, 162063, 231047, 182572, 136162, 195834, 142744, 58785, 71128,
    78904, 1270, 29936, 30803, 106357, 8219, 25083, 54432, 206412, 8532, 144258, 31231, 76541,
    128989, 10678, 190678, 172656, 2316, 109642, 50014, 122121, 87692, 102708, 12127, 195715,
    21643, 282271, 85022, 165538, 209963, 21028, 166151, 22208, 220452, 154866, 58576, 240237,
    286138, 212782, 150929, 123011, 214815, 230008, 285014, 146705, 205523, 205540, 39144, 237554,
    249446, 187865, 51929, 124447, 238143, 116933, 280840, 104495, 286148, 202757, 233113, 167426,
    270154, 40216, 179208, 35038, 75984, 74645, 221712, 198724, 228568, 231274]
private theorem eq5 : m3 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [32766, 193373, 70609, 78696, 26166, 24028, 27182, 53764, 88333, 53777, 43706, 43625, 190387,
    35935, 27158, 45765, 33973, 45628, 88755, 193621, 88744, 166022, 18445, 142350, 7820, 8012,
    18887, 215734, 69043, 33508, 47449, 18766, 24043, 78827, 48191, 47932, 76261, 127180, 74914,
    26329, 111616, 46927, 48017, 45463, 8532, 9638, 233637, 142744, 71128, 131783, 1270, 215466,
    77088, 21211, 33620, 30803, 1235, 128732, 64407, 106357, 26475, 156635, 31231, 154603, 66401,
    140647, 108479, 189218, 102708, 238559, 71276, 20997, 169914, 220558, 58443, 166151, 220452,
    154866, 80620, 242425, 211718, 124447, 61569, 153637, 277024, 116933, 104495, 16280, 6696,
    167426, 40216, 179208, 188465, 273492, 150055, 75984, 286100, 149056, 26122]
private theorem eq6 : m3 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [32770, 24028, 35454, 190387, 53764, 63877, 78682, 131344, 26177, 27158, 73531, 53777, 64025,
    47449, 100453, 74043, 35973, 78366, 27329, 35429, 193621, 78815, 68897, 54593, 30277, 7836,
    222105, 26132, 35462, 176328, 8012, 128537, 47330, 88797, 31374, 47677, 63947, 48191, 54495,
    19371, 48017, 100800, 47974, 31510, 126867, 8654, 70768, 1235, 8019, 76261, 149233, 105965,
    189357, 9068, 36559, 195834, 71804, 46927, 135231, 84976, 33530, 70913, 135082, 781, 144258,
    26329, 96177, 211551, 21465, 80630, 49373, 233620, 231047, 182572, 136273, 225378, 181330,
    102664, 131783, 78904, 19509, 24398, 8219, 24252, 87429, 128989, 71021, 10678, 190678, 164383,
    79286, 49127, 140646, 114231, 274627, 10911, 114258, 108604, 50139, 11163, 21673, 93833, 3522,
    136630, 80546, 86476, 165538, 72754, 21028, 12648, 129465, 34757, 22208, 94487, 4285, 80620,
    89804, 76630, 123011, 73858, 214815, 178046, 286172, 268134, 237320, 285014, 146705, 282380,
    267236, 243552, 199149, 153252, 280376, 254750, 258158, 116933, 82542, 261641, 147774, 280840,
    6696, 250672, 233113, 167426, 270154, 179208, 35038, 230555, 193130, 75984, 164471, 285557,
    228568, 267136, 222360]
private theorem eq7 : m3 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 20 24 m7 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [21, 214878, 63821, 111616, 53764, 24028, 210820, 27158, 78696, 68815, 35454, 27334, 47433,
    68897, 100453, 190387, 235, 18402, 43706, 78339, 63947, 18450, 142350, 26261, 193379, 88755,
    205933, 33869, 78813, 73582, 46510, 108071, 53814, 344, 35429, 74043, 85512, 53777, 76765,
    47385, 181448, 31161, 43123, 24204, 183780, 121454, 7775, 7885, 176434, 54338, 209796, 144883,
    222105, 245795, 31375, 64006, 24252, 139934, 27529, 119894, 211386, 33973, 18700, 28042,
    77088, 84976, 88855, 31603, 206439, 141845, 69623, 134230, 9008, 113616, 24266, 144258, 24008,
    100926, 34025, 46913, 65420, 54495, 34135, 112148, 94322, 47974, 140103, 183277, 168947, 8532,
    64746, 140060, 131577, 135231, 19371, 8177, 48075, 30803, 48017, 1235, 203769, 7697, 106559,
    7716, 190678, 48438, 10125, 31825, 181696, 127243, 136493, 72260, 166050, 195826, 135203,
    78896, 1270, 215466, 88571, 1230, 71582, 192648, 1382, 106357, 64627, 35580, 113671, 211837,
    37614, 168547, 10664, 252538, 48944, 56583, 34277, 230996, 9195, 48754, 35557, 274627, 182572,
    101733, 122322, 238655, 136630, 80546, 136162, 165538, 21028, 70125, 199621, 75266, 142744,
    22208, 93866, 89781, 71128, 1372, 33557, 194019, 26479, 33644, 19271, 69232, 219503, 161476,
    199987, 135677, 129073, 57665, 171494, 55479, 109038, 181358, 77478, 133126, 169622, 189929,
    155509, 190886, 101015, 131890, 142402, 79264, 44390, 1886, 121994, 128775, 140647, 140218,
    88390, 266378, 76351, 189218, 44243, 122121, 49595, 99071, 102298, 10337, 227147, 282271,
    49687, 127925, 3557, 58146, 246634, 20898, 142854, 189296, 177190, 212500, 37435, 193718,
    140744, 76412, 119199, 25430, 20986, 149302, 34247, 85022, 86483, 209957, 25520, 133792,
    135584, 58785, 89748, 36828, 10587, 122714, 204433, 231612, 76630, 58576, 73865, 137347,
    201603, 14080, 59684, 196283, 239929, 5092, 268134, 115951, 178384, 205540, 175699, 233539,
    81817, 199149, 277471, 61201, 236377, 188877, 208400, 246204, 260894, 141375, 116933, 186389,
    32401, 224843, 259354, 127673, 198003, 46328, 220153, 286148, 202757, 233113, 167426, 270154,
    156113, 224906, 179208, 251711, 126980, 26001, 273492, 269723, 209063, 23392, 17630, 278626,
    255430, 198724, 95854, 148990]
private theorem eq8 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [47223, 193373, 26132, 55, 27182, 26177, 35935, 7381, 200073, 18704, 43618, 105879, 69250,
    54766, 18736, 159824, 94124, 55036, 18509, 113473, 161300, 142377, 149209, 106206, 200207,
    94315, 121905, 77255, 140172, 70026, 53870, 25054, 211373, 74968, 150377, 55012, 19134, 31227,
    55941, 109642, 109662, 87642, 29879, 42564, 231528, 112979, 157063, 102852, 166151, 22163,
    107011, 219761, 138109, 6553, 75984, 203493]
private theorem eq9 : m8 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [7277]
private theorem eq10 : m8 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -7, -7) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [7277]
private theorem eq11 : m8 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -5, -7) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [32757, 68754, 68791, 26132, 26177, 78682, 55, 27187, 159824, 180219, 43549, 43618, 18736,
    35973, 24527, 161300, 142377, 54432, 212311, 55036, 180399, 10136, 182320, 99170, 94124, 7569,
    131788, 64623, 19745, 94315, 135170, 156595, 47677, 211422, 200623, 231528, 33269, 31700,
    35710, 129867, 68076, 275349, 218083, 270610]
private theorem eq12 : m8 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -7, -5) (0, 1, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [7277]
private theorem eq13 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-4, -1, -3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [47223, 63821, 55, 26132, 53764, 32770, 24028, 27158, 78682, 190387, 200073, 35454, 26177,
    18950, 73531, 43706, 111253, 100453, 43618, 131344, 35973, 53777, 78339, 63990, 53814, 108195,
    31161, 159824, 18509, 74043, 68897, 78366, 94124, 18736, 7444, 35429, 18450, 344, 26261,
    181448, 54593, 161300, 193621, 63947, 7399, 222105, 142377, 105965, 176328, 7885, 31375,
    161268, 7775, 8012, 24252, 27529, 8177, 131469, 30853, 54766, 19673, 135231, 31510, 181506,
    78904, 19371, 84976, 1235, 88855, 94315, 210996, 120445, 69316, 106206, 48017, 47974, 76261,
    214280, 46524, 132856, 19134, 47677, 70768, 8708, 36337, 26329, 77088, 65420, 54495, 113616,
    206439, 144258, 49127, 46913, 33557, 25054, 1382, 189357, 107718, 171494, 55479, 10136,
    109660, 108604, 225378, 1166, 92666, 1372, 54807, 1230, 64627, 33644, 87199, 106559, 35580,
    70913, 54432, 781, 65029, 96177, 155339, 168547, 129073, 190678, 227073, 77478, 189929,
    166332, 267279, 34283, 164383, 88390, 20026, 114231, 29879, 176635, 84798, 233620, 11037,
    12127, 120880, 195715, 25310, 11163, 210014, 231047, 21673, 182572, 231528, 267937, 22015,
    136162, 72754, 195834, 58785, 80215, 107011, 76630, 102664, 28042, 71810, 131577, 27688, 8219,
    25083, 19745, 140103, 32961, 55062, 145263, 57665, 2135, 128989, 71021, 211551, 36640, 106586,
    55941, 127554, 101180, 190882, 135511, 77503, 1923, 56216, 266378, 76351, 220294, 44243,
    200623, 274627, 165281, 129130, 89849, 65771, 87692, 211908, 162063, 88184, 204567, 99071,
    258499, 21732, 101733, 282271, 157063, 238232, 200855, 127925, 85022, 165538, 200894, 25520,
    203784, 220539, 21028, 12648, 129465, 35710, 89750, 3845, 58485, 22208, 111296, 204433,
    107077, 35740, 240237, 286138, 210062, 114943, 226074, 243255, 22366, 241007, 123011, 214815,
    196283, 185200, 222645, 60006, 268134, 103019, 267842, 274293, 285014, 103146, 234165, 199500,
    146705, 5477, 115947, 153179, 81817, 178663, 29159, 199149, 227599, 277471, 249446, 271620,
    236377, 224549, 153305, 103732, 213292, 188877, 208400, 280376, 271669, 246204, 78246, 234349,
    87944, 258158, 280015, 263120, 238143, 116933, 45168, 217593, 147774, 283789, 233113, 167426,
    270154, 156127, 208966, 179208, 209021, 62320, 257912, 283752, 16819, 35038, 229108, 193130,
    75984, 125176, 213806, 221712, 209577, 17763, 278626, 280217, 95854, 203493, 154397, 248913]
private theorem eq14 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-4, -3, -1) (0, 1, 1) c14
  = m14 := by decide +kernel
private noncomputable def c15 : List Nat :=
  [23914, 210820, 188524, 180219, 113473, 78754, 63877, 85567, 18868, 35462, 92496, 53870, 53930,
    200207, 94322, 231461, 92611, 149233, 19773, 193279, 47385, 73578, 92805, 8019, 128519,
    257363, 9068, 8867, 48075, 25039, 100985, 211856, 254380, 173473, 86476, 70026, 80620, 26347,
    19509, 88571, 214318, 100800, 172722, 8654, 77255, 109038, 189530, 36559, 10125, 195507,
    173398, 80630, 11954, 194445, 31876, 197576, 31679, 3522, 156807, 49701, 156858, 166422,
    232921, 22163, 4285, 89781, 285996, 227188, 178046, 286172, 286023, 237320, 119558, 241499,
    164040, 217660, 286186, 230555, 285557, 183569, 92168, 209697]
private theorem eq15 : m14 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -5, -1) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [32757, 70614, 214878, 180219, 18972, 27187, 47442, 176434, 47385, 85567, 26161, 69044, 78754,
    47433, 24527, 120556, 121454, 235, 142350, 94322, 88313, 73582, 43123, 200207, 183822, 168947,
    18868, 33869, 30296, 8867, 100926, 70973, 92611, 211386, 182320, 1886, 142744, 140060, 26347,
    181115, 203769, 41394, 106357, 100541, 139934, 211856, 183277, 8532, 55893, 10125, 218366,
    21527, 114262, 145188, 95081, 101770, 33269, 156858, 133792, 129867, 134644, 258020]
private theorem eq16 : m14 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -7, -3) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [210820, 27182, 188524, 113473, 18868, 88755, 142350, 43123, 176434, 121454, 53870, 53930,
    33869, 200207, 183822, 87319, 229, 73578, 94322, 126863, 209796, 231461, 48438, 69623, 100985,
    112044, 95081, 8867, 100926, 48075, 194019, 100800, 26479, 43802, 139934, 55036, 168947, 8532,
    254380, 77255, 1886, 173473, 101770, 70026, 142744, 232921, 1270, 215466, 29936, 88571,
    214318, 203769, 106357, 251092, 172722, 183277, 10125, 195507, 173398, 161409, 20682, 21527,
    114262, 88606, 84830, 145336, 11121, 90055, 98833, 136237, 133792, 166151, 37550, 93866,
    154866, 89781, 285996, 286023, 134644, 243484, 133078, 62706, 258020, 40801]
private theorem eq17 : m14 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -5, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 24 m17 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [32757, 70614, 23914, 23924, 78754, 47442, 18972, 85567, 26161, 69044, 47385, 24527, 210820,
    63877, 88755, 36355, 88313, 121454, 193279, 73582, 69020, 19100, 30310, 35462, 8867, 100926,
    92611, 203769, 43802, 195507, 200709, 101770, 92805, 77149, 26347, 1976, 84965, 70973, 214316,
    181115, 19293, 215741, 211856, 8654, 10125, 218366, 101488, 173398, 80630, 122103, 92923,
    157054, 31679, 156858, 166422, 133792, 232921, 155595, 4285, 80620, 89781, 58824, 44968,
    137057, 124447, 32320, 286186, 285557, 92168]
private theorem eq18 : m14 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -7, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [32766, 18331, 63846, 188524, 7322, 26166, 43557, 88333, 68814, 111874, 18445, 63877, 69043,
    43190, 30277, 85522, 71511, 181392, 200073, 108195, 53991, 88744, 43649, 18766, 24043, 27286,
    43625, 43706, 18887, 24008, 7542, 127180, 166022, 190403, 169405, 176434, 151494, 54283, 8147,
    242805, 41221, 94683, 85650, 18912, 222391, 88346, 131505, 71667, 188569, 96104, 106043,
    31478, 94315, 42443, 134981, 88867, 30803, 225970, 64473, 19101, 19648, 8532, 220241, 141851,
    135234, 88926, 100995, 118353, 70879, 33620, 106325, 214292, 214318, 194019, 43945, 45463,
    70995, 200365, 8405, 1974, 48230, 226634, 106513, 27688, 8121, 200277, 19152, 118422, 215734,
    1329, 48107, 21211, 19673, 140050, 8867, 111658, 119926, 100968, 131783, 89147, 109862,
    182421, 26282, 64623, 70804, 29936, 48191, 48301, 72003, 131890, 101479, 30335, 48664, 9195,
    151932, 182478, 89214, 46955, 69623, 211837, 140447, 190472, 231023, 200694, 246614, 135511,
    101365, 111677, 74727, 3253, 71895, 113855, 72044, 199057, 101529, 48720, 36726, 65694,
    167967, 94818, 199575, 84750, 70724, 69573, 87412, 65056, 77182, 45539, 154603, 19879, 268088,
    206042, 199987, 114191, 195497, 9070, 113943, 3028, 108533, 219534, 48641, 101261, 194923,
    112931, 204710, 106710, 55769, 28171, 112044, 161409, 149441, 26665, 109209, 12888, 122131,
    69481, 34507, 173473, 120888, 12920, 95081, 233637, 28698, 162076, 156982, 140689, 106911,
    58673, 187608, 161735, 26823, 57317, 70026, 267508, 57388, 11585, 220543, 90301, 226034,
    70066, 199600, 86098, 89780, 140391, 106498, 122598, 112129, 79356, 69232, 200448, 219503,
    156635, 31231, 144407, 145263, 132601, 69668, 135650, 65145, 77467, 206622, 182494, 20650,
    237254, 28186, 206876, 21558, 102708, 65287, 189876, 233712, 69503, 154775, 173496, 122684,
    89438, 25341, 174981, 20140, 95279, 136522, 2708, 118592, 118465, 24817, 57085, 30497, 21930,
    219060, 72691, 122368, 41772, 169229, 71276, 229861, 11552, 136178, 149332, 41805, 219078,
    136237, 145217, 218931, 41823, 195665, 131740, 150521, 99219, 29926, 233238, 4268, 84864,
    220452, 90408, 21152, 133142, 55864, 194971, 132624, 165269, 154733, 161790, 205398, 50037,
    80077, 190288, 218379, 99083, 57033, 200847, 74542, 90144, 21894, 216716, 256004, 112126,
    140333, 80178, 34706, 166406, 114514, 22163, 144369, 12743, 37550, 24916, 154850, 80620,
    118486, 190929, 114962, 219000, 282995, 226090, 243255, 272667, 242366, 84170, 13262, 177654,
    227188, 170396, 268696, 173626, 77900, 201406, 150831, 273684, 271023, 207340, 162342, 259774,
    22464, 185045, 239720, 59731, 271999, 254284, 268016, 178007, 256280, 240624, 286202, 196258,
    244605, 185127, 70250, 97768, 286213, 134109, 59946, 154984, 129986, 191368, 270714, 178180,
    224091, 202380, 61569, 168317, 246938, 15851, 277024, 234430, 194740, 217516, 208543, 286227,
    150674, 186345, 265883, 6553, 195139, 161187, 285899, 150730, 208741, 16280, 208776, 250671,
    52554, 144676, 227973, 220112, 264425, 286246, 247181, 179126, 239976, 252171, 29292, 247185,
    133615, 254036, 134737, 40090, 188020, 186475, 196884, 124801, 62065, 138457, 214709, 167410,
    68209, 40216, 282901, 226607, 110584, 138698, 219237, 155258, 256047, 153679, 212131, 62320,
    271421, 141519, 283390, 245335, 126996, 237899, 167502, 264351, 186661, 35065, 243810, 228180,
    52784, 286261, 111611, 255297, 127485, 167631, 52824, 75984, 174417, 125107, 68407, 241861,
    271203, 31096, 286282, 279261, 286293, 91528, 91546, 83054, 17040, 150139]
private theorem eq19c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [261766, 45295, 187045, 165900, 98180, 209367, 228303, 205138, 267935, 286309, 276565, 286328,
    83388, 236809, 42203, 17616, 286350, 161158, 32689, 258057, 163430, 214081, 236868, 197315,
    245705, 63359, 179772, 286355, 92062, 118000, 156348, 286370, 256331, 267912, 17971, 203456,
    92168, 269773, 258085, 271275, 282763, 278642, 222360, 171396, 286397, 23788, 29579, 286410,
    274619, 180101, 223306, 286428, 118195, 231294, 151421, 278662, 284289, 286121, 93746, 26122,
    159729, 125734, 273603]
private theorem eq19c450 : m19c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat := [7277]
private theorem eq20 : m19 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [7277]
private theorem eq21 : m19 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-4, 1, -3) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [7277]
private theorem eq22 : m19 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-4, 3, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 24 m22 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [7277]
private theorem eq23 : m19 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-4, 1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c24c0 : List Nat :=
  [26132, 63821, 188524, 32770, 23914, 63854, 78339, 26177, 63947, 63877, 18509, 131344, 53870,
    7399, 7444, 18639, 18736, 200073, 111253, 43594, 35462, 181448, 73578, 29688, 78904, 24635,
    128048, 70913, 131365, 132830, 233585, 536, 76521, 144282, 33902, 33874, 41356, 211567, 48191,
    54379, 200112, 262512, 149233, 105965, 655, 78846, 36154, 209788, 85715, 85631, 113214,
    134981, 100715, 24252, 100821, 200150, 8012, 8155, 31374, 19673, 94315, 74688, 100968, 93790,
    36134, 54495, 54807, 27862, 159854, 26329, 84976, 214292, 8019, 132858, 71700, 54553, 113630,
    169200, 128537, 43091, 70879, 108173, 47828, 54722, 149169, 135082, 46524, 36263, 8916, 54766,
    74900, 19134, 30586, 120445, 70768, 46927, 19509, 27690, 172722, 54432, 194783, 206023,
    199532, 88353, 71810, 26437, 176557, 36371, 31543, 71804, 8177, 28070, 19690, 136782, 192674,
    235162, 48895, 267279, 254447, 56044, 140172, 227129, 173398, 108184, 199862, 69407, 88999,
    55793, 20660, 176645, 44041, 2040, 144407, 254380, 96177, 145263, 163857, 280925, 113967,
    144425, 183403, 109603, 69714, 9500, 2316, 10136, 34283, 164383, 195507, 101052, 72044, 20548,
    36964, 181718, 176843, 184497, 144997, 85885, 140646, 225364, 135894, 48736, 56216, 20050,
    165436, 45487, 20621, 155383, 237049, 9792, 33259, 48807, 65717, 131597, 141872, 55864, 87429,
    200387, 155339, 2135, 86161, 10678, 220381, 101121, 204648, 48906, 252538, 190721, 166332,
    189530, 2290, 195688, 101479, 20483, 101403, 32999, 89086, 145297, 77547, 56875, 96707, 74506,
    12999, 65894, 66697, 200825, 89396, 219307, 210014, 134013, 183253, 106897, 156807, 49701,
    122314, 65995, 161902, 203784, 70082, 195826, 21071, 136237, 102538, 184491, 80236, 216174,
    184139, 184155, 89056, 46594, 36736, 259872, 203821, 108604, 11043, 120653, 120888, 89937,
    92959, 216587, 36753, 21709, 21732, 31679, 72550, 101721, 37851, 164885, 3522, 96533, 76390,
    3638, 31706, 11410, 37348, 126038, 200866, 170055, 102483, 129268, 172154, 260831, 86476,
    57378, 85023, 200894, 25520, 11599, 220539, 226050, 110162, 74226, 98833, 149719, 41823,
    107011, 233361, 38079, 156896, 50925, 140905, 58527, 95412, 12868, 1512, 190472, 72131,
    190697, 154765, 266480, 11954, 160054, 3281, 205412, 86245, 66642, 12965, 37741, 80429, 66705,
    28658, 136464, 3415, 197576, 177094, 188366, 120991, 175541, 267937, 2673, 114794, 58108,
    2708, 244756, 96869, 42681, 231497, 134261, 235549, 101870, 183648, 120665, 156858, 22015,
    165538, 164269, 37938, 232921, 111459, 3839, 42928, 41570, 21123, 111296, 80620, 136743,
    122598, 11816, 69433, 155521, 173199, 69483, 199598, 122502, 34590, 28586, 149623, 188641,
    96470, 180613, 118592, 228600, 211461, 140733, 219838, 120673, 58364, 4285, 121077, 212696,
    216824, 268103, 134043, 122791, 177517, 207140, 226550, 240962, 266291, 190952, 276148,
    243255, 84170, 177577, 87771, 4313, 170258, 90698, 286435, 286455, 93345, 257218, 146097,
    146112, 67378, 242753, 219551, 201352, 285720, 4603, 207340, 260227, 4734, 286015, 170628,
    207565, 152645, 162445, 164321, 217143, 256280, 67467, 178046, 14148, 203905, 162495, 266856,
    166937, 78001, 286473, 218567, 185227, 231342, 97814, 45065, 286480, 244620, 164659, 137622,
    155783, 157827, 133056, 123571, 268303, 191404, 178192, 22683, 286505, 286526, 60189, 237320,
    227401, 157912, 178254, 123673, 249176, 60296, 222668, 267590, 158012, 121106, 286530, 60396,
    224190, 286546, 38937, 51253, 252359, 185439, 160760]
private theorem eq24c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0, 1, 1)
  c24c0 = m24c0 := by decide +kernel
private noncomputable def c24c450 : List Nat :=
  [132298, 146857, 231759, 265272, 5379, 286561, 230073, 261441, 266201, 22784, 262432, 5543,
    233025, 285409, 39144, 243552, 267611, 103440, 252119, 60747, 250557, 143193, 119707, 149978,
    158277, 180845, 130515, 260703, 61007, 249383, 229064, 195253, 286580, 230167, 195270, 193791,
    208185, 130629, 61090, 228692, 67725, 39383, 73156, 61135, 265255, 15225, 133739, 235355,
    158498, 246878, 153252, 249446, 78630, 267059, 232561, 217463, 286043, 15462, 130755, 241499,
    216241, 275206, 261555, 232009, 144636, 286602, 124198, 191721, 253104, 88626, 82022, 264183,
    275248, 275710, 280631, 175269, 108789, 138173, 51922, 260650, 165723, 224710, 211677, 232130,
    286621, 70327, 15716, 258158, 258547, 284621, 191843, 237642, 15872, 241665, 82279, 251555,
    158699, 280015, 120347, 39693, 193310, 225509, 178861, 30134, 258162, 269667, 286638, 211798,
    286653, 175769, 68042, 16016, 199734, 252809, 71412, 270088, 264692, 179019, 286660, 134188,
    127148, 193894, 158732, 186345, 16179, 104378, 230384, 275771, 195137, 6614, 283688, 147774,
    196818, 52510, 252723, 259310, 255231, 270207, 263154, 143588, 180945, 239311, 113087, 109431,
    205081, 239332, 280094, 117158, 180960, 278536, 215626, 214709, 232396, 286186, 218766,
    269699, 226607, 43371, 212122, 148113, 138711, 62360, 16819, 246321, 186649, 35038, 216443,
    23392, 179279, 249736, 261706, 193111, 156168, 121524, 175835, 237956, 286677, 225046, 258792,
    75984, 205094, 271719, 226425, 117453, 186798, 150081, 195184, 240118, 239999, 286696, 241861,
    164471, 151316, 29423, 264065, 125209, 241900, 278052, 198278, 251828, 193548, 163044, 62805,
    276340, 171184, 97969, 171246, 182236, 286716, 179534, 264845, 186955, 276797, 192382, 159334,
    266699, 141537, 193592, 182915, 254508, 165900, 161222, 216338, 279385, 229503, 171327,
    243026, 258401, 218047, 259513, 258809, 125441, 248838, 251949, 261884, 228384, 259614,
    286733, 70560, 174781, 250926, 92073, 228464, 68589, 231300, 187233, 139312, 282750, 285557,
    267128, 240163, 203456, 92168, 187297, 18024, 141707, 63581, 88276, 105536, 267136, 286747,
    99713, 216378, 222360, 105613, 180101, 18139, 183158, 262075, 244019, 98568, 183173, 159754,
    63784, 105791]
private theorem eq24c450 : m24c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0, 1,
  1) c24c450 = m24 := by decide +kernel
private theorem eq24 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0, 1, 1)
  (c24c0 ++ c24c450) = m24 := (fastChain eq24c0 eq24c450)
private noncomputable def c25 : List Nat :=
  [76152, 181194, 23866, 210820, 7296, 82, 76, 105840, 83670, 18445, 204516, 30277, 113, 83725,
    139874, 18656, 113312, 188219, 107669, 74712, 174, 27329, 47483, 150231, 47449, 43832, 26261,
    142109, 160570, 193279, 35475, 30363, 205338, 190401, 78366, 275017, 54264, 54183, 113468,
    160876, 88714, 242241, 220239, 139902, 43116, 204510, 78754, 131412, 200181, 36355, 149155,
    220166, 43635, 220038, 43212, 69076, 85770, 209802, 1961, 70804, 29759, 113159, 206243,
    131520, 1121, 24610, 8967, 181506, 19230, 189844, 228589, 149376, 46480, 69572, 28045, 92496,
    127020, 252822, 92468, 26746, 190749, 257105, 77149, 19534, 1186, 168492, 19152, 107805,
    35617, 160623, 195481, 216547, 242066, 266372, 277751, 42856, 140402, 92805, 106207, 54005,
    88571, 48075, 176481, 64926, 19422, 199546, 139850, 200365, 19271, 180534, 98888, 1649, 66305,
    77335, 79689, 79722, 176865, 106428, 44083, 152260, 194427, 168391, 89450, 13051, 96490,
    77695, 141968, 197708, 71651, 26347, 100800, 140123, 45544, 113941, 77327, 1678, 135757,
    194880, 106229, 27818, 46941, 231415, 28442, 89849, 49373, 220398, 119985, 107871, 31884,
    102086, 84062, 50157, 250148, 96374, 190288, 20734, 182574, 206804, 34645, 49647, 140286,
    12390, 282260, 80151, 3544, 172130, 46110, 2748, 198486, 108685, 10433, 58265, 229826, 136637,
    71276, 266402, 226541, 25580, 177499, 99898, 274644, 114994, 115096, 157178, 59165, 97219,
    234017, 13582, 38351, 229375, 162358, 207583, 238869, 67478, 286023, 169247, 211498, 112457,
    81674, 180801, 86821, 178343, 169286, 191582, 199369, 137819, 231864, 146998, 275157, 81816,
    111819, 192221, 53066, 100048, 286761, 239540, 192333, 209285, 234923, 236626, 253546, 188487,
    46376, 171310, 260942, 236738, 43483, 188130, 286783, 231393, 156330, 252027, 222904, 83501]
private theorem eq25 : m24 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-4, -1, 3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [7277]
private theorem eq26 : m25 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -1, 7) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [7277]
private theorem eq27 : m25 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -3, 5) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [7277]
private theorem eq28 : m25 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -1, 5) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 24 m28 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [27153, 55, 35368, 134925, 46799, 18429, 47385, 18782, 139740, 24065, 78720, 100501, 42347,
    36037, 210841, 64383, 120490, 388, 121869, 176396, 121853, 176732, 53940, 92546, 64214, 8207,
    134220, 85673, 344, 176415, 1382, 85753, 31510, 79072, 8279, 211551, 190184, 206567, 220294,
    85916, 79488, 120009, 69892, 129465, 18806, 71647, 237243, 215962, 156662, 28344, 55479,
    189396, 199045, 243202, 34200, 21455, 46038, 79885, 164398, 56981, 194073, 240261, 59582,
    81565, 167080, 185534, 118786, 237135, 283796, 236365, 268810, 213984, 87065, 267721, 18014]
private theorem eq29 : m25 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -3, 7) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [76154, 210820, 7291, 53764, 55, 180197, 26161, 23924, 53779, 47305, 105884, 63990, 18429,
    190387, 193254, 69044, 88755, 31341, 78754, 53915, 35973, 87379, 193279, 18656, 24065, 63935,
    150231, 205338, 47385, 85567, 7482, 70683, 78366, 154496, 26261, 18782, 74043, 18806, 27329,
    7775, 7552, 24008, 183779, 87312, 7601, 344, 161268, 176326, 43635, 233207, 64309, 180296,
    64473, 139950, 181506, 19216, 107669, 100453, 43618, 35429, 31179, 69096, 222105, 193379,
    87412, 84965, 36355, 92496, 1382, 189117, 189357, 24266, 106313, 88855, 215741, 36302, 19108,
    79157, 88523, 33957, 176706, 36559, 24610, 92611, 29745, 31510, 54466, 8988, 88050, 227073,
    190749, 109688, 220294, 388, 7569, 77149, 131577, 19534, 26451, 1230, 214316, 100800, 31491,
    98689, 69115, 19271, 8708, 36202, 159901, 181561, 55479, 101325, 71074, 66438, 80630, 166422,
    1166, 1372, 48230, 47931, 1316, 259815, 19870, 25093, 36496, 211551, 192773, 1693, 200709,
    44186, 89170, 176594, 46955, 56267, 49373, 194445, 107894, 12127, 152311, 131996, 69892,
    57959, 161668, 2637, 12327, 85264, 77745, 204433, 69600, 92805, 26347, 25054, 47974, 218328,
    45938, 77335, 192797, 151932, 88386, 114231, 165281, 190202, 84020, 89849, 129144, 84798,
    169786, 89886, 121722, 31876, 34527, 162063, 88184, 84062, 122533, 96749, 200803, 269845,
    232694, 190833, 182574, 73705, 206810, 50417, 231528, 30969, 140286, 58029, 20941, 93131,
    77695, 3740, 127280, 44727, 188399, 72754, 161937, 12648, 129465, 80215, 110903, 22208, 49774,
    210062, 114935, 261120, 207232, 269546, 177688, 59359, 286172, 196283, 281066, 137596, 123532,
    59986, 60006, 268134, 278328, 285014, 121126, 238079, 281728, 115947, 170873, 264567, 118823,
    175572, 137819, 73139, 265418, 236377, 190056, 280376, 6154, 209172, 256883, 148272, 213806,
    258019, 221712, 221770, 209243, 275918, 35183, 268176, 117867, 222904, 41024, 209720]
private theorem eq30 : m24 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-4, -3, 1) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [181194, 47223, 7336, 23866, 71511, 105840, 82, 113, 18726, 83670, 24508, 69062, 210567, 30277,
    100514, 53940, 113159, 85753, 36037, 200181, 7995, 85673, 150363, 85770, 139874, 188219,
    47483, 43212, 222391, 2998, 2167, 30363, 106207, 211892, 26282, 176481, 199546, 32961, 133942,
    2111, 220398, 50157, 166462, 96386, 20734, 25580, 212033, 97148, 38349, 175552, 286023, 39110,
    234923, 228495]
private theorem eq31 : m30 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -5, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [32757, 47223, 203630, 24028, 27158, 43706, 107769, 225551, 88346, 43528, 18726, 150363, 30310,
    69020, 19773, 36037, 211892, 18972, 7989, 113159, 53940, 47721, 85673, 24731, 106206, 92666,
    27529, 19371, 181115, 1350, 144258, 161435, 2111, 168547, 80301, 122103, 102006, 157054,
    80376, 11263, 101770, 58485, 44332, 155595, 156927, 89781, 175552, 156259, 228495]
private theorem eq32 : m30 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -7, 1) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [47223, 24028, 7336, 203630, 107769, 113473, 88346, 43528, 24508, 150363, 30277, 19773, 174903,
    30310, 26249, 69020, 182510, 134510, 188219, 68892, 211892, 92666, 25039, 100985, 105980,
    7989, 121920, 183961, 2167, 66342, 29995, 19371, 24731, 232959, 71033, 93833, 133721, 30363,
    106207, 101059, 112129, 26282, 92468, 32961, 161435, 2111, 77202, 168547, 77255, 151895,
    233613, 102006, 75140, 102734, 80376, 156978, 177126, 44270, 22163, 101879, 266277, 58485,
    93869, 226744, 97148, 212783, 286023, 214531, 115692, 282380, 153179, 119558, 67811, 156259,
    228495]
private theorem eq33 : m30 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -5, 1) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 24 m33 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [32757, 21, 181194, 23866, 7296, 83670, 176355, 30310, 188219, 18726, 113, 24028, 100574,
    204510, 36037, 18972, 85673, 82, 47483, 35475, 64185, 30363, 106206, 199546, 189123, 86455,
    38351, 156259, 234923]
private theorem eq34 : m30 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -7, 3) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [76154, 47223, 7336, 214873, 55, 53800, 63888, 18429, 193279, 53913, 41221, 107769, 24065,
    30277, 188219, 7482, 35973, 47449, 174, 205338, 45628, 78738, 47483, 26261, 113468, 70683,
    344, 27329, 30363, 7949, 180297, 113477, 89147, 200207, 199976, 131412, 139950, 47615, 92445,
    7995, 64473, 181506, 69115, 151440, 388, 1097, 222391, 150363, 199546, 54624, 54466, 85707,
    85770, 109010, 78815, 1316, 88855, 46545, 69623, 88571, 87412, 176481, 24610, 194019, 31510,
    92468, 43635, 48142, 1372, 1186, 19152, 1382, 200365, 228591, 151884, 66342, 48439, 149376,
    70891, 211892, 101059, 29745, 64533, 98703, 181561, 24693, 2998, 113941, 211551, 2167, 66305,
    77255, 101325, 182494, 156401, 136453, 80630, 206868, 73709, 140708, 121575, 129465, 70724,
    106207, 26282, 48075, 32961, 71868, 2051, 2069, 85977, 180532, 77202, 174999, 55479, 1693,
    10005, 133744, 21473, 88534, 28171, 189245, 49373, 169786, 200734, 12050, 96749, 114390,
    114400, 119180, 190288, 77599, 177126, 140286, 20822, 26810, 93833, 281669, 133721, 155407,
    22163, 101879, 266277, 77745, 136711, 165575, 233236, 93869, 95401, 12816, 26347, 27851,
    79356, 98888, 161435, 151932, 10909, 28442, 240762, 65771, 220398, 119985, 49434, 95010,
    184390, 88184, 215500, 50157, 189253, 233736, 96374, 57959, 193682, 96386, 197657, 192726,
    20734, 120042, 89450, 157063, 136522, 25430, 177332, 11495, 260109, 226541, 187721, 67032,
    22131, 12728, 102586, 110903, 144369, 187676, 207056, 37550, 226744, 94510, 89780, 89804,
    94979, 216813, 285996, 272659, 97148, 90715, 80916, 134074, 286784, 177688, 38349, 46211,
    252612, 185045, 286811, 137454, 286023, 146441, 91174, 123502, 201831, 123532, 60006, 71353,
    146655, 109249, 235190, 285014, 207853, 286820, 246762, 115947, 110291, 282380, 118823,
    282287, 61144, 275157, 119558, 263411, 190056, 208327, 226254, 67860, 208400, 208445, 91391,
    271207, 174462, 53066, 261814, 285625, 197083, 86951, 261827, 236626, 253546, 46378, 91717,
    91738, 32629, 17469, 40579, 171310, 260942, 87052, 63206, 226492, 187199, 286839, 183569,
    139356, 228495, 253730, 179985, 17991, 92250, 286100, 280217]
private theorem eq35 : m24 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-4, -1, 1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat := [7277]
private theorem eq36 : m35 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -1, 3) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [18331, 180197, 7291, 53764, 210820, 76, 24508, 190387, 87379, 31341, 64025, 53777, 43190,
    18868, 78366, 180508, 88346, 176326, 174903, 100453, 18782, 47385, 108195, 74043, 7836,
    121920, 150231, 68892, 180351, 92496, 69096, 222105, 33957, 112129, 105980, 144111, 189357,
    20242, 100800, 31491, 41370, 257363, 189107, 9068, 128989, 109038, 89170, 50139, 25341,
    174987, 58587, 92805, 1166, 19069, 19534, 19371, 1230, 55449, 168547, 192797, 113839, 48993,
    19989, 233613, 48720, 20026, 114231, 29995, 220294, 80341, 233620, 31876, 231047, 182574,
    95195, 156978, 50417, 34645, 41704, 44270, 80546, 140095, 70026, 127280, 166422, 12648, 22208,
    12743, 49774, 114935, 286850, 115165, 286871, 59359, 286172, 141111, 59986, 214531, 74246,
    267842, 146705, 227536, 173957, 265418, 175258, 224549, 153305, 130788, 254750, 197054, 94276,
    204191]
private theorem eq37 : m35 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -3, 1) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [7277]
private theorem eq38 : m35 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -1, 1) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 24 m38 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [181194, 7291, 7296, 82, 210820, 180197, 23866, 24508, 83670, 76, 105840, 113, 53779, 78754,
    18656, 85567, 31341, 18791, 160876, 47385, 210575, 78366, 160570, 121868, 142109, 242241,
    200181, 149155, 139763, 139874, 18782, 84965, 36302, 209802, 33957, 150231, 43212, 92496,
    64407, 100800, 113159, 218913, 176732, 242066, 44083, 220294, 12174, 71651, 92805, 77149,
    19534, 180351, 176415, 36355, 41370, 28344, 26746, 76869, 71074, 80341, 89849, 31884, 84062,
    166462, 120928, 182574, 95195, 34645, 3544, 80546, 266402, 161937, 25580, 12648, 59359,
    286172, 180801, 86821, 191582, 81816, 275918, 35183, 234923, 156330]
private theorem eq39 : m35 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -3, 3) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [76154, 181194, 35384, 23866, 210820, 7296, 55, 180197, 82, 26161, 23924, 53779, 83670, 105840,
    46799, 18429, 113, 204516, 43618, 30277, 139874, 18656, 83725, 69062, 85567, 150231, 188219,
    47483, 154496, 36037, 193279, 53940, 35475, 18806, 242241, 18782, 27329, 205338, 47385, 78366,
    18726, 275021, 54264, 30363, 131412, 24065, 107669, 204496, 139950, 200181, 85673, 106313,
    43212, 149155, 19216, 78754, 43635, 388, 31179, 43682, 19534, 113159, 220166, 85753, 140402,
    8168, 1186, 84965, 29745, 181506, 131520, 1205, 24610, 139902, 31510, 36302, 100743, 92468,
    181561, 85977, 176415, 214316, 36355, 200365, 8279, 24266, 35617, 46877, 26746, 176732,
    149376, 220294, 344, 46480, 1961, 131577, 176481, 181115, 1382, 100800, 199546, 19238, 25093,
    195481, 113905, 216547, 242066, 199045, 71074, 20598, 220398, 120009, 2526, 12174, 96749,
    12457, 145746, 10497, 161937, 42856, 133214, 92805, 77149, 106207, 7675, 26347, 26282, 92496,
    259815, 19108, 45544, 218328, 19870, 211551, 2167, 77335, 135757, 79689, 19989, 243212,
    190749, 44083, 46038, 80341, 89849, 152260, 65771, 194445, 49438, 31884, 12127, 162063,
    152016, 190645, 69859, 166462, 145776, 152311, 120928, 164398, 161668, 182574, 73705, 20837,
    96490, 142659, 46110, 194073, 129052, 93131, 194954, 77695, 155347, 111443, 25580, 129465,
    177499, 99898, 274644, 115096, 177688, 229345, 38351, 46221, 170462, 162358, 274698, 238869,
    286172, 286023, 218591, 235190, 121126, 178526, 199369, 137819, 286890, 146998, 275157,
    196598, 234843, 234923, 264375, 239596, 17868, 222904, 198182]
private theorem eq40 : m24 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-4, -3, 3) (0, 1, 1) c40
  = m40 := by decide +kernel
private noncomputable def c41 : List Nat :=
  [35368, 76, 142109, 160570, 26261, 120490, 160876, 100501, 8207, 121869, 206243, 79080, 85770,
    189833, 1121, 211892, 168492, 69076, 64926, 220239, 180534, 78720, 29652, 77445, 192623,
    160623, 140123, 156662, 79722, 106428, 250148, 183025, 86455, 170164, 286909, 59582, 207799,
    167080, 5731, 175236, 236365, 265998, 267881, 239540, 225261]
private theorem eq41 : m40 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -5, 7) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [32757, 21, 53764, 7291, 100574, 176355, 70683, 30310, 53915, 26261, 24008, 1230, 112148, 88855,
    33957, 159901, 18972, 19271, 21473, 88390, 86455, 59359, 152597]
private theorem eq42 : m40 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -7, 5) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [21, 53764, 7291, 76, 70683, 47305, 160570, 120490, 26261, 142109, 160876, 206243, 87379,
    211892, 64926, 174864, 85770, 160623, 159901, 33957, 140123, 77255, 215031, 238589, 86455,
    236377, 239540]
private theorem eq43 : m40 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -5, 5) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 24 m43 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [32757, 21, 7291, 100574, 26261, 100501, 160876, 180229, 160570, 18972, 206243, 189833, 181434,
    194390, 192623, 204551, 43116, 180534, 88386, 106512, 48230, 168492, 8967, 112148, 88855,
    33957, 140123, 156662, 79612, 3316, 250148, 96891, 159872, 86455, 220085, 152597, 177997,
    40735, 286927, 159628]
private theorem eq44 : m40 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-8, -7, 7) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 24 m44 maskTab R04.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 23 dirs19 dirs23 (2,1,4) (-2,1,1) (0,1,1) R04.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq1
    sp1
private theorem done4 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-1,-1) (0,1,1) R04.union m3 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-3,-3) (0,1,1) R04.union m3 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-1,-3) (0,1,1) R04.union m3 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-3,-1) (0,1,1) R04.union m3 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq7
    sp7
private theorem done3 : Certified 19 23 dirs19 dirs23 (2,1,4) (-4,-1,-1) (0,1,1) R04.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-5,-5) (0,1,1) R04.union m8 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-7,-7) (0,1,1) R04.union m8 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-5,-7) (0,1,1) R04.union m8 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-7,-5) (0,1,1) R04.union m8 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq12
    sp12
private theorem done8 : Certified 19 23 dirs19 dirs23 (2,1,4) (-4,-3,-3) (0,1,1) R04.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done13 : Certified 19 23 dirs19 dirs23 (2,1,4) (-4,-1,-3) (0,1,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done15 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-5,-1) (0,1,1) R04.union m14 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-7,-3) (0,1,1) R04.union m14 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done17 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-5,-3) (0,1,1) R04.union m14 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-7,-1) (0,1,1) R04.union m14 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done14 : Certified 19 23 dirs19 dirs23 (2,1,4) (-4,-3,-1) (0,1,1) R04.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done18
private theorem done2 : Certified 19 23 dirs19 dirs23 (2,1,4) (-2,-1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done14
private theorem done20 : Certified 19 23 dirs19 dirs23 (2,1,4) (-4,3,-1) (0,1,1) R04.union m19 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (2,1,4) (-4,1,-3) (0,1,1) R04.union m19 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done22 : Certified 19 23 dirs19 dirs23 (2,1,4) (-4,3,-3) (0,1,1) R04.union m19 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 23 dirs19 dirs23 (2,1,4) (-4,1,-1) (0,1,1) R04.union m19 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq23
    sp23
private theorem done19 : Certified 19 23 dirs19 dirs23 (2,1,4) (-2,1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done21
    done22 done23
private theorem done26 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-1,7) (0,1,1) R04.union m25 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-3,5) (0,1,1) R04.union m25 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-1,5) (0,1,1) R04.union m25 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-3,7) (0,1,1) R04.union m25 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done25 : Certified 19 23 dirs19 dirs23 (2,1,4) (-4,-1,3) (0,1,1) R04.union m24 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-5,3) (0,1,1) R04.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-7,1) (0,1,1) R04.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-5,1) (0,1,1) R04.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-7,3) (0,1,1) R04.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done30 : Certified 19 23 dirs19 dirs23 (2,1,4) (-4,-3,1) (0,1,1) R04.union m24 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-1,3) (0,1,1) R04.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-3,1) (0,1,1) R04.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-1,1) (0,1,1) R04.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-3,3) (0,1,1) R04.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done35 : Certified 19 23 dirs19 dirs23 (2,1,4) (-4,-1,1) (0,1,1) R04.union m24 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-5,7) (0,1,1) R04.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-7,5) (0,1,1) R04.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-5,5) (0,1,1) R04.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 23 dirs19 dirs23 (2,1,4) (-8,-7,7) (0,1,1) R04.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq44
    sp44
private theorem done40 : Certified 19 23 dirs19 dirs23 (2,1,4) (-4,-3,3) (0,1,1) R04.union m24 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done24 : Certified 19 23 dirs19 dirs23 (2,1,4) (-2,-1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq24 done25 done30
    done35 done40
private theorem done0 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,0,0) (0,1,1) R04.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done19
    done24

theorem complete : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,0,0) (0,1,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo5.R04.NegX
