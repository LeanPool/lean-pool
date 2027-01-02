/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R08Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R08.PosX
/-- Packed bitset 0 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask0 : Nat := sunMask% [
  "888f8f41541fa14f0f00240f8dg10/800ffff20f4fff068ff3f51fffffff3337bf2f262f081f0f8a9c8f62",
  "f6bf2014ffffffff0ff40fcdcfcf988c8fd0141f908f0f92f40fb8febfffffff100f0ff00f6ff0470f9f15",
  "3fffffff11155fffffff545f4f12141fffffff30f54fffffff18f40fdecccf8c8c9f04151fc4051f0404ff",
  "9dbfffffffff04065ff42f5ffeaebf9f9d9ffffffff5151g13/17151f4c049f3614ffffffff8c8cdfccccd",
  "f8a8e8f00961f808f9f00c60fcffeffffffff898e8ff4cf6ff88e8f31971fffffff11971f2aa63ff89eaff",
  "2960fff878f22960fffffff08f64fcccfffac8c8f25541fa4844f24041facaeg15/51f5ff6060fb5151fff",
  "ffff35551fa6372fbefe8f37951ff62faf24142fffffffac840ffdffdff8ae8ff896fff0860ff0860ff8ae",
  "bffffffff0860ff08f4fffa60ff9971ffffffff3b71ff3b73ff2f60ff2962ff0868ff49f0fffffffff8e0f",
  "fccfcfbaaeaf32f63ff3262f32262fbeaebfffffff3af62ff2afeff2272f33373g13/322f2ff6766f3f362",
  "f7a2eaf32f62fffffff7ee76fffeeefffffff2f363faf262f2f263g13/2f2f2fffafefff263f7f777fffff",
  "ff3f373f2ff63fff3f2f3f37bf6f26af2f362fffffff6fe66fefeeefdeac8ff3341f96240f56644f9aaeff",
  "ffffff92260ff2ff4fffffff33f53fffffff13351f32262f9abe8f9fbc8fffffff7ff44fffffff1ff5ffde",
  "eccfffffffe67effdc4c4f44fdffeeeeffffffff755fdff64f4ff44e4f555ddfffffff555d5f666e7fc45e",
  "6f4e5c4f446ccg13/4cfccfeeeeeff8fd8f88541f89f48f9155ffa8eeffffffff81660ff0ff6ff046ff915",
  "51fffffffb37fbfb3773fe4564fffffffc0448ff0540fffffff88c48feccdcf889c8f00f41faafeaf10140",
  "f99bfbfffffff00f60ff01f6ff0760f111f9fffffff31151fffffff04361f823c0f40149ff4fc4fffffffc",
  "cd44fccdccf88fc8f00ff1fc4ff4f14f46f8afebfffffff08f60ff1ff5ff4f6cf11f59fffffff11f51ff2f",
  "62f02f70ffffffff0ff8fa8fcffffffff2af62fcdfccfccdfcf445fffe67f6f455f4fccg10/4c5f4ffcdfc",
  "ff65f4ff5ff5fffffff57df5f667f6fe45f5f4f7f4fffffff645f4fffffff6eff6fefffeff88e9f10161ff",
  "0060f14060f9aafbfffffff10060fff1f4ff6464f15171fffffff35171f32ae3f50162f12160f70068f341",
  "60fffffff38964fdceedf898f8f20141f80040f80460g13/40060ff15f5ff0060f51151fffffff33373f6f",
  "a62f00f70f8b9cfff84f8g13/08840fcecccf888ffff017ff8806ff4046g14/9117fff44fffffffff111ff",
  "fffffff91f7ff22f6ff0856ffaa9eff4007ff201fffffffff0f86ffdfdfffdfdfff88fe9f9f9e8faabeaf8",
  "8aebfffffff8a8e8ffecfcffa8e8f999f9fffffff9ddfbfbbbfbf889e8f8a9e8feabfefb9df9fffffffcdc",
  "effdccfcf8fce8f2ef63f84840f04f40f8faebfffffff04870ff4ff4ff486ag13/37b7bf66e66f24f68f17",
  "b51ff5d59ffebeffffffff0f860fcccecfffbfbfffffffafaebfafaebfafaebfffffffafaeafffffffffaf",
  "efbfbfbfffffffffbfbfafaeafefffefafbebfefaeafafbeafffffffeffeefefeeef88fcffffffff862f0f",
  "33373g13/00060ff04f5ff0070f11551g13/22262fffffff02140f48148f2014ffffffff29844fccdccf98",
  "cc9f10f41f90041f10049f98aeffffffff1f0f1ff00f5ff0061f55555fffffff11ff1f32263f10f65fffff",
  "ff54449f74545fffffff3bbfbfdcecdfbbbfbf22363fa226ff22262faaaebfffffffaaaefff22ffff2272f",
  "33373fffffff33373f22262f223f2fffffff6227af33373g139/aabeafffffffa2362f22362ffebfffffff",
  "ff22362ff67f6ff6767g13/33373ff2363f32362ffa362f7337bff2362fffffff2ef66ffeffef999fbf111",
  "63ff00e2f10062f98aebg14/00f6ff8272f55577fffffff13373f3f262f1416ff56566f5006ag13/3bf62f",
  "dcceefabafbf62363fe6667f22273feffeffffffff2236fff33f7ff2263f3337bfffffff3337bf66667f66",
  "7f7f23b63f66e6ff33bfffffffff2aa63feeeeffccfceff0f43f88442f80442fa8eebg14/04f6ff146af1f",
  "557fffffff55557fa2663f22562f02742ff4c4bg13/08c42fdddfff8d8c8f2114bfffffff01f40fabaefff",
  "fffff0106aff90f4ff3272f11151g13/a3262ff99e9ff3148ff1048g13/09841ffdcccff88faff2f63ff80",
  "40ff0040ff9aebffffffff137fff20fcff0260g14/1f51ffffffff0162ff6544ff13d9ff89c8ffffffff88",
  "41ffccccf"]

/-- Packed bitset 1 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask1 : Nat := sunMask% [
  "888f8f00141f800f0f00040f88febfffffff000ffff00f4fff060ff1f51fffffff33373f2f262f001f0f8a",
  "9c8f62f6bf2014ffffffff0ff40fcccfcf988c8f10141f900f0f10f40f98febfffffff100f0ff00f4ff006",
  "0f1f151fffffff11151fffffff545f4f12141fffffff30f50fffffff18f40fdccccf8c8c9f04141f84041f",
  "0404ff9dbfbfffffff04061ff40f5ffeaebf9d9d9ffffffff5151g13/17151f44049f2414ffffffff8c8c9",
  "fccccdf888e8f00961f808f1f00860fcffeffffffff888e8ff4cf4ff88e8f11971fffffff11971f22a63ff",
  "89e8ff2960fff868f20960fffffff08f60fcccfffac8c8f24141fa4040f24041facaeg15/51f5ff4060f35",
  "151fffffff35151f26262facfe8f37151ff62faf24140fffffff2c840ffdfddff88e8ff096fff0860ff086",
  "0ff8aebffffffff0860ff08f4fff860ff1971ffffffff1971ff3b73ff0f60ff2960ff0868ff09f0fffffff",
  "ff860ffccfcfbaaeaf32f63ff2262f32262fbaaebfffffff32f62ff22f6ff2262f33373g13/322f2ff6766",
  "f3f362f7226af32f62fffffff7ee76fffeeefffffff2f363faf262f2f263g13/2f2f2fffafefff263f7f77",
  "7fffffff3f373f2ff63fff3f2f3f373f6f26af2f362fffffff6fe66fefeeef9aac8ff2341f92240f56644f",
  "9aaeffffffff12260ff2ff4fffffff13f51fffffff13351f32262f9abe8f9fbc8fffffff7ff44fffffff1f",
  "f5ffdeeccfffffff667effc44c4f44fcffeeeeffffffff555f5ff44f4ff44e4f555d5fffffff555d5f666e",
  "7f445e4f465c4f444ccg13/4cfc4feeeeeff8fc8f80541f80f40f9155ff88eebfffffff80460ff0ff4ff04",
  "6ff91551fffffffb37f3fb3773fc4564fffffffc0448ff0540fffffff88c40fcccdcf889c8f00f41faabea",
  "f00140f99bfbfffffff00f60ff01f4ff0160f111f1fffffff11151fffffff00161f02140f40149ff4f44ff",
  "fffff4cd44fccdccf88fc8f00ff1fc4ff4f00f40f88febfffffff00f60ff1ff5ff4f64f11f51fffffff11f",
  "51ff2f62f00f60ffffffff0ff8fa8fcffffffff2af62fccfccfccdfcf445fffe67f6f445f4fccg10/445f4",
  "ffcdfcff45f4ff5ff5fffffff555f5f667f6f445f5f4f5f4fffffff645f4fffffff6eff6feeffeff88e9f1",
  "0161ff0060f10060f98afbfffffff10060fff0f4ff4464f11171fffffff11171f32263f10160f12160f500",
  "68f30160fffffff18860fdccedf888f8f00141f80040f00040g13/00060ff11f5ff0060f11151fffffff33",
  "373f2f262f00f60f8a9cfff00f8g13/08840fcccccf888efff016ff8006ff0006g14/1117fff00ffffffff",
  "f111fffffffff11f7ff22f6ff0016ff8a9eff4006ff201fffffffff0f86ffdfdfffdfdfdf889e9f8f8e8fa",
  "aaeaf88aebfffffff888e8ffccfcff88e8f999f9fffffff999f9fbbbfbf889e8f8a9e8feaafafb99f9ffff",
  "fffccceffcccfcf8f8c8f26f63f84840f04f40f8faebfffffff04860ff4ff4ff4860g13/37b73f66e66f04",
  "f60f17951ff5959ffebeffffffff0f840fcccccfffbfbfffffffafaebfafaebfafaebfffffffafaeafffff",
  "ffffafafbfbfbfffffffffbfbfafaeafeffeefafbebfefaeafafbeafffffffefeeefefeeef88fcffffffff",
  "800f0f33373g13/00060ff00f5ff0060f11151g13/22262fffffff02140f40048f2014ffffffff08840fcc",
  "cccf988c9f10f41f90041f10041f98aeffffffff1f0f1ff00f5ff0061f55555fffffff11ff1f32263f10f6",
  "1fffffff50049f74545fffffff3bbf3fdcccdfbbbfbf22363fa226ff22262faaaebfffffffaaaefff22fff",
  "f2262f33373fffffff33373f22262f223f2fffffff6227af33373g139/aabeafffffffa2362f22362ffabe",
  "bfffffff22362ff67f6ff6767g13/33373ff2363f22362ff2362f7337bff2362fffffff2ab62feeffef999",
  "fbf10163ff0062f10062f98aebg14/00f6ff0062f55577fffffff11173f3f262f1016ff56566f5006ag13/",
  "3af62fdcceefaaafbf22363fe6667f22263fefeeffffffff2226fff33f7ff2263f33373fffffff33373f66",
  "667f667f7f22363f6666ff333fffffffff2aa63feeeeffccfceff0f43f80442f00442f88eebg14/04f6ff0",
  "462f1f553fffffff55557f22663f00562f02542ff044bg13/08c42fdddfff898c8f01141fffffff01f40fa",
  "baebfffffff01060ff10f4ff3262f11151g13/23262ff99e9ff3140ff1048g13/09841ffdcccff88f8ff2f",
  "63ff0040ff0040ff8aebffffffff117fff00f4ff0060g14/1f51ffffffff0160ff6544ff1159ff89c8ffff",
  "ffff8841ffccccf"]

/-- Packed bitset 2 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask2 : Nat := sunMask% [
  "ffffffdfffbg13/bg11/dddg27/bbffffbfffff3fbfffbb9fbfffffff3d9g13/bfdfdg11/bfbg14/effbg2",
  "1/6g29/7fffffbebffffffffef7fffffffffeg138/9g57/bbbfff3ff7fffffffffb97fffff7g14/d9ffffd",
  "g30/eeg47/77fffeg18/76fffffffffcefcffdffdfffffffffbg16/eefbffffffffccfdfffffffffag17/b",
  "fdg14/e9faffffffffcdfefffffffff8f8ffeefeg26/ebg10/ef6fffffffffbbg23/7g11/36fffffeg15/e",
  "fffffffeg10/bg41/ag17/bfffbg11/bg59/beag10/e76g26/bbffbf3e67efbffeffffbeafffffff7ffeeg",
  "15/efeg26/eg47/eg10/7efdcg20/cfdcg31/ag24/bdg21/bfffffeeg10/eefeg14/eedd9feeffcg37/ddf",
  "7dg26/ddfdffffffffe76ffeffeef6ef6g14/dddddfceddcg127/dfdg15/eeg10/7cffdfffffffff5g15/d",
  "fdfdfeeffffee7fff6f7fdfffffff6c7g15/eg161/7e6eg26/bfbfffffffff6effffafbeg22/bfbfeeffeg",
  "76/6g10/bg11/7g11/ag179/cg27/2ffeff7ffd9ffffdffffbeffffffffefafafefeecg27/eg23/bg17/bg",
  "21/effeffffbfbg11/efffeeg38/7f7g10/99g21/aefefffffffffed6ff4cf4ffea9cffffffffe9fffffcd",
  "cg398/7efeg10/7g15/bfffbffe7eff3e7efffa3feffffffffa3fafffffffeeffffffffeg25/bfbg23/3g2",
  "3/76efbefffffef6ef7ef6g18/affffeg39/e76fffffffffb2g21/ef66ffeeffffabb6ffeef6g14/eaafbf",
  "feeeg27/eeg22/beg21/bffffffafeffbafeg21/beg15/bg17/ag11/7f46g10/2g21/af66g10/9cdg19/df",
  "8ddfffeg123/"]

/-- Packed bitset 3 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask3 : Nat := sunMask% [
  "ffffffdfffbg13/bg12/ddg33/bfffff3g17/3dg16/dg13/bfbg17/bg51/7fffffbg161/9g63/3g13/9g21",
  "/d9ffffdg31/eg47/7g23/7g11/efcg15/bg19/bg57/9fafffffffffdfefffffffff8f8fffefeg27/bg47/",
  "7g11/3g105/bg11/bg59/bg47/bfffefbg39/eg110/dg34/ag47/bg35/efdfdfefffcg247/dfdg27/7dffd",
  "g39/7g15/7d7g177/7f6g39/7fffffbfbg25/bg93/bg23/ag207/3fffff7g23/efefefffffdg99/bfbg11/",
  "efffeg519/7g41/3g18/bffafffffffefffffffffeg25/bfbg51/bfffffffffeg23/eg79/eg11/ag107/bg",
  "11/bg25/eg15/bg17/ag11/7f4g33/ef6g33/df9g129/"]

/-- Packed bitset 4 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask4 : Nat := sunMask% [
  "ffffffdfffbg13/bg47/bfffffbfbfffbbg10/bfdg15/dfdg83/7ffffffefffffffffeg217/7g38/dg133/",
  "bg16/eefbffffffffeeg46/effag11/eg14/eeg195/bg11/bg59/bg13/77g32/bf77efbffefffffeg119/d",
  "cg55/ag53/eg35/eg41/ddf7dg38/e76ffeffeeg25/cedddg127/dfdg15/eeg11/cffdg31/efffffeeg16/",
  "ee7g15/eg162/e6g40/eg35/eg79/6g382/bfbg15/eeg560/befffffag11/affag43/bfbg51/befffffefe",
  "eg28/eg74/eff6ffffffffabf6g27/efeg27/eg53/afffffag40/bg17/bg13/47g34/7g165/"]

/-- Packed bitset 5 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask5 : Nat := sunMask% [
  "88bfaf437fbfff7fbfffffff8dg11/01g11/1ffffbg12/7fff2f7faf3b3fbg13/201g13/efcddfeffeffaf",
  "ff3ffff6bfaffffffffeffbffffffff63fefffffffff7fffffbg22/77ffff63g22/effaffeffefae9fff0f",
  "1fdff63fbfffffffdg11/0c1fdfffffffffbfffff9g11/5fdg19/dc9fdff6g10/8c9fffffffff8adf9f139",
  "f9ffabfbfffffffdg25/bffff19fffffffff1f9fdf3bffbffbbfbff6dfefffdf8g13/88ffefccffffbf9fc",
  "f2f5fbg13/afbg23/1fdfff9fffffffff3f5fdfaf7fffbfffff3f9fbfffffefff1fffffffffbf9feffffff",
  "ffcbf9ffe9g16/dffbffffffffd9fbg14/ddg11/bfdfffffbfffffbfff9fbfffbf8ffcdfcfffffffff9faf",
  "ffffcffbbfbfffffbffbbfaffffffffebg10/affafffffffff3ffff33g17/7g11/3faffabfaff2ffafffff",
  "fffeg18/7fffff3feg21/3g11/3fffff7fffffffff3f3fff3fffffff3fff3f3fffffbfff3f3feg17/efdeb",
  "fcffffffff67fefffffffbabg10/2g28/3f3fff32ffefffffff9fbfeg19/9g66/5g23/7ffff5fffffddg16",
  "/ddg16/eg17/ag11/8g13/dg15/bg23/cfdfffffdfffffffffafffffefdfffffffffa2ffbffaffafffffff",
  "bbbfbfffffff22ffefffffffff7ffff3g10/7f3fffffffff373fbfa67fafeefffff7ffeg260/b9fdf337fb",
  "ff3ffbfffffff9bbfbfffffff1b1fbfffffffff5ffff71fffffffff7fffdfffffbf73ffbf1f5fbg19/bf9f",
  "ffdfffdf999fff331fdffbbg21/555fdg11/dff11fffffffff3f3fffffffff33ffffbb9ffff9dg15/99dff",
  "fffdfdff8dffff29g28/99g16/19g16/afffffbffffff9ffff89ffff1bg11/bfffffdfffdfffffaaff9fff",
  "ffeffffffff8g10/8aff9g11/dff9g10/9fffffbbffbfbbffbf8fffafffffefb9ff9g13/dcffcf8fdf9fff",
  "fffff6ffefffffff8fffbg21/9g21/e6ffef37ffbf57ffbffdff9ffebfffffffff8f9fefccffcfffbfbg11",
  "/bg21/bfag31/bfffefffffffbfbfbfffffafbfffbg11/efffffffeag11/ebg21/abbfbfffffffffbffffb",
  "g29/abfffeabfbfaabfffffffffafbfffeefffffedf9ff6ff9ffebfbffffffffcbg23/1fdg20/6g17/ddfb",
  "g15/bfbffeg10/22bfbff33fffffffffaaffbfffffffag13/3ffff33fffffffff3f7ffffaffbf77ffbffff",
  "fffeabfaf33ffbg140/affaffffffff2ffaffffffffeg10/a2ffag32/effffb3ffbffafffffbffbff2ffaf",
  "ffffffaeffeffeffeff99ffff3ffbfff3fafffffffffbfbg21/3g17/7fffff7fbff7fffff6ffeff89fag14",
  "/bffaffcdfefafbfbf6f7g27/3f3g11/3fffff3fffffffff3f3fff6f7fff7fffff6fffffefffff3g13/bfb",
  "fefffffeefffffafffffag58/aag10/aafffffeg16/aag10/8d9fffa31g15/abbfffffffff111g11/3g21/",
  "e77g10/7fffffd9g15/999g129/"]

/-- Packed bitset 6 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask6 : Nat := sunMask% [
  "ffffffdfffbg13/ag12/ddg33/afffef3fbg15/3d9g13/efdfdg11/bfffffbg13/bg51/7fffffbg159/df9",
  "g57/3fbfff3bg12/dg21/99ffffdg15/bg15/bg43/dfff7g23/1g13/eg15/9g28/ddg29/bfdg15/9fbffff",
  "ffffddfefffffffff9fafffffeg27/bg47/7g11/3g71/7g29/bfff3g11/3f7fffffffff3f3feg43/bfbg39",
  "/bfbfffbfffefffffffffbfeg140/dg34/bg11/dg71/bg505/bg21/7f7g27/3fbfffffffff7fffffbfbg21",
  "/bg97/9g23/bfffffdg13/9g55/9g11/bg35/ddg82/3fffff7fffbfffffffffbfffffffffafbfefcdffeg4",
  "1/eg43/bfbfbg11/bg11/eg523/efffeg37/bffffffbg11/bffafffffffefffffffffeg15/bg11/bg61/eg",
  "23/afffdg41/7g27/bfbfffef7fffffffffeg25/bfbg79/bg35/bg17/bg17/bfbfffffffff5f5g33/ef7g3",
  "3/9f9g129/"]

/-- Packed bitset 7 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask7 : Nat := sunMask% [
  "bfffefdfffbfffffbfffffffbg47/bfffag19/bg17/dffffffeg11/effbffffffffeffbffffffff7ffeg38",
  "/7fffff6g23/effag199/7g41/dg132/eg74/bfffffbffffffffcg14/efffffeg205/3g15/eg32/eg10/ba",
  "g11/2g34/32g10/bg114/7ffffdg24/dg16/eg17/ag83/efffffeg18/effbg19/2affeg37/77ffffafffag",
  "391/bbg34/77g41/bffffbbg22/d9ffffffffdffbg35/bg88/aeff9g14/ag10/aag34/bbffbfbbffbg14/b",
  "ffbg13/dcffcfag23/bfffbg49/bfffbfdfffbg25/ccffcg17/bg23/eg47/bg11/bg11/eg488/affefffff",
  "fffeffbg19/aaffeg32/effffb3ffbg14/7ffefffffffeffffffeffeg11/bfffffbg59/bg11/eg37/eg65/",
  "eg39/bg79/bbg35/bg10/afffffag17/bbg10/3bg34/e7g34/d9g130/"]

/-- Packed bitset 8 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask8 : Nat := sunMask% [
  "ffffffdfffbg13/bg12/99g33/bfbfbfbfbfffbbbfffffffffbddg15/dfdffffeafbfffbg19/bg50/77fff",
  "f63fbffffffffeg11/effeg127/bbffffdf9g27/9g35/3bbg21/33bfffffffffd9ffffdg133/9g28/99g46",
  "/a9faffffffffcdfcfffffffffcfcffccg129/eg29/bfafeg31/3fffbfff3fff3f7fbfffffffafbfag15/e",
  "ffffeefefffffbg13/beefffffffffb27g33/366fafbbg64/eeg46/6efffff7ffffceffcg20/dffdg13/eg",
  "17/afefffffffffdg73/cfffefefffebffag20/bffbfffffff51ffcg37/777fffefbfag19/cddfcfccdfdg",
  "121/eeffffcfdg15/eeg11/cffdg31/6e7ffff77g15/6e7g15/eg125/bbbg33/553g39/73ffffbb9g21/d9",
  "dfdfdfdfdfffffffffbg29/bg41/7fffffbg23/ag15/efff9g14/aafffffffffbaafeg31/bbffbfbbbg16/",
  "bffbfffffffcddfffdddfdfefefag19/bfffbg55/dfff9fffffffffbfffffffffefafefcdcfdfffffbg19/",
  "eg13/afeg33/afffffffffafbfbg11/bfffffffefffefffeg483/baffag68/affbf37fffffaffbffffffff",
  "7ffefffffffeg12/bbfbfffbfbg13/babg47/bfbfbfbfffffffeg23/efffffffbbbfbfeg17/eg47/ef6fff",
  "ffffffabbfbg21/afbffeefffeeg22/bbg46/aag34/eaefffffffffafbfffafbg15/bbafffffffff114g33",
  "/e76g33/d99fdg127/"]

/-- Packed bitset 9 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask9 : Nat := sunMask% [
  "ffffffdfffbg13/bg47/bfffbfbfbfffbg11/bfdg15/dfdffffeeg77/7ffffeg11/eg11/eg202/7g23/3bb",
  "g10/9ffffdg133/bg76/effag11/efffffffffcfcffccg161/eg33/3g11/3g31/eg13/bg13/bfeg45/3f6f",
  "afbg113/eg15/cg20/dffdg31/ag85/dfffeg85/7fffeg23/dddfdfccdfdg127/dg17/eeg11/eg34/6g23/",
  "6e7g15/eg127/bg75/7bfffffbg23/bg120/ag287/eg49/bg11/bg11/efffeg604/bbg23/bg49/bg11/eg1",
  "03/ef6fffffffffabg26/bffeeffffeg106/ebefffffffffafbfffbg17/bg13/eg33/ef6g33/df9fdg127/"]

/-- Packed bitset 10 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask10 : Nat := sunMask% [
  "ffffffdfffbg13/bg47/bfffbfffffffbg11/bg17/dffffffeg77/77ffff67g10/eg11/effeg127/bbg70/",
  "7g23/b3g11/bffffdg133/dg76/edfaffffffffcffefffffffffdfeg167/eg39/7fff3f7fffffffffbfffe",
  "g43/beg11/2g34/37ffffbbg64/eeg46/effffff7ffffceg23/dg16/eg17/eg85/dfffffffffeg36/3ffeg",
  "37/777fffefffeg25/eeg130/cg17/eeg11/eg34/6fffffff7g15/ee7g15/eg126/bg35/7g41/bfffffbdg",
  "21/d9dfffdfdfdg81/7g303/eg15/eg43/efffbg11/bg11/eg488/effeg73/37fffffag11/7ffeg20/bfff",
  "fffffbg65/bg11/eg151/eeg23/bg47/bg34/ebg10/efffffeg18/bg11/3g34/e77g33/d9dg129/"]

/-- Packed bitset 11 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask11 : Nat := sunMask% [
  "ffffffdfffbg13/bg12/ddg33/bfffbfbfbg15/bddg15/dfdffffebfbfffbg19/bg51/7fffffbg10/eg11/",
  "eg130/bbffffdf9g63/7g36/9ffffdg133/bg76/e9faffffffffcdfefffffffffdfcg199/3g11/3f7g37/e",
  "g19/bg47/3fffafbg65/eeg46/eg36/dg34/ag11/dg73/dfffeg41/7dg42/7fffefffeg20/ddg129/eefff",
  "fdfdg15/eeg11/cffdg31/efffffff7g15/6e7g15/eg127/bg33/7f7g39/7fffffffbg119/bg23/bg253/b",
  "g79/bfbfbg11/bg11/eg487/baffag73/3ffffffag14/efffffffeg13/bg21/bfbg49/bg11/eg23/eg79/e",
  "f7fffffffffafbg23/bfbffffffffeg70/bg35/ebg10/afbfffbg17/bg11/5f5g33/ef7g33/df9g129/"]

/-- Packed bitset 12 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask12 : Nat := sunMask% [
  "ffffffdfffbg13/bg47/bg11/bg11/bfdg15/dfdffffeg78/7ffffeg11/eg11/eg202/7g24/bg11/9ffffd",
  "g162/bg50/affffffffcffefffffffffdfcg133/eg69/bfff7fff3f7fbg223/6g11/efffeg20/dffdg117/",
  "dfffffffffeg36/bg46/eg23/efffffeeg130/dg17/eeg11/eg34/6g23/6e7g15/eg126/bg76/7bfffffbg",
  "22/d9ffdfdfffdg81/7g303/eg59/efffbg11/bg11/eg608/bffffffffbg65/bg11/eg152/eg71/bg34/ea",
  "g84/7g35/dfdg127/"]

/-- Packed bitset 13 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask13 : Nat := sunMask% [
  "2efbef04ff00ffffff0fff9026f32206ff0207f14486f10fffffff44f5540ffd01f6f5c424f10fb7f3330c",
  "f51fffffff84f144g12/15ff1572ffff02fff0ffffff8fff1022ff224aff0141f14500f108ffffffccfdec",
  "fff920cff54ff0f10f73ff3308f1f4ffffffa2f32689f9eff8f98820ff04a6fbfa86f908ffffff8fff1fb7",
  "f32a96f108cff14c95f119ffffffc4f54cffffffccf5cff4f5ffb7f33bfdf11ffffffff6f32effffff8cf9",
  "88a6fb2ebbfbfb5dff75ffffff9fff11ffffff37f3119bfbfd11f7ffffffff55f7551ffb1155f77531f33f",
  "bbfbbbg12/b1f31511f33999fbd913fb95befbeaacf98fffffff8fffbaaefbaacff9888cf9cf8cf988g12/",
  "8ffd88ccfdccbdfd9bfffbbb8cf98ffffffffcf98cadfba88cff889ff99dfffffff8ff88g10/bafffffffa",
  "f988f8f9ccf8f9c8fffffffcfdccfff9c8fdfdddf9f99bfbfbbbf8f98cfffffffcfdecf9f9a8f8f9cfffff",
  "8c3afbfag12/5fff543af3221af11258f14518f140ffffff5cf5459ff9005ef5443af1027fff7f18f184ff",
  "ffffdcf5469fffa89afd8cbefb2f2ffbea0ff902ffffff0fff122ffb2a0ff9022ff9f60ff902ffffffcffd",
  "4efff90a6ffd46fffb023fff331fff06ffffff8ff9860ff922cffdce8ff90f76fffe10f950ffffff1fff58",
  "32f36213f54010f54410f1f0ffffff5ff544bffbeaf6f76632f37233f3739cf1f4ffffffd4f54431f160g1",
  "3/3fbff62fb22ffffff1fff93a2fb2202ff6200f94600f903ffffff44fd462ffb224cfd4620f91f33fff38",
  "8f906ffffff8ff906fffd22a8f9ca2ffba6ffffff46fdf4ffffff1ffff122fff222f9f00ffdf401f9f1fff",
  "fff46fdffffffff44fff4f0f9f2f7fff708fff4ffffffaafbf601fdf088f9ff20f9f522fbeaa2fb22fffff",
  "fbfff33f7fff7f6fb2622fb6faafbaeffffff76ffe7affb2266ff6673fbf337ff336eff67ffffffa2fb26a",
  "bffbeeeffee22fb26a6ffea04f900g10/142ffb620ff90004f94414f900ffffff5cfd449ff91154fd442cf",
  "91637fb7b1cf904ffffff84f9040df9208cfbca05f984ffffff01f900ffffff4fff5562ff2202f10008f14",
  "402f901ffffffccfdcc0ff90045f54420f102b3f333g12/e2f3f62fff21f9f98a00fd0fa2fbef20f90ffff",
  "fff4fff5f22f32f13ff1f00ff4f14f19fffffff44f54f1ff93f44f56fa8f98f73f33f2af3g14/0fff2f8ff",
  "98f80fd0f33ffff31ff15ffffff3fff3733ff379bff9d11fff551ff15ffffffd5ff579fff155fff5fb9ff9",
  "ffbffbf19ff15fffffff1ff1dffffff99ff9d1bff552afbfb42f909ffffff0fff9f2ff72f62f12f22f1454",
  "6f5f5ffffffceffed0ff9f146f54522f1233bf7330ff105g12/03f121cefdcd1bf91566ffee00f90ffffff",
  "f0fff9422f326aafbaf00f14f04f104ffffff4cf5440ff90d44ff6433f11733f3371ff31fffffff82f30c0",
  "1f164ffffff10f94cbffffe88f98cffffff9fff9daafbae8af98cffffff88f98cffffffccfdcc9ff9ddfff",
  "fffb8f99fbfffbf8ff98cffffffaff98ccdfdec8ff9cc8cf98c26fbeag12/0fff9066ffe60ffb8044f9c40",
  "4f980ffffffc4fdcc2ffd8855fdd5ecf98f37fbb3g12/95f99505f9a0fcf98814f9f4aafbeaaafbfafffff",
  "f8ffff8eeffee8af9f888f9cc88f988ffffffccfdcc8ffd88ccfdccg12/ccfdccg12/89fda888f98888ff8",
  "cg126/00f900ffffff0fff5122f3ff92ff08ffffffccfdccg12/0ffd0044f54568f11233f33708f1f4ffff",
  "ff80f10421f12488f988ffffff26fbfaf4ff40ffffff0fff5026f36306f14004f14f04f160ffffff44ff4f",
  "0ff94055f555ecffee37f37b1df155g12/15f1618cf9c804f95ff2fbea10fd02ffffff1fff1ff2fb2312f1",
  "02b8f9cf10f10fffffffdcfdee1ff9a2fffffff0f90233fb33bffbfeffffffd4f54e5ff56799f99b18f92f",
  "fafbeafafbaag16/eefafbeafffffffafbeag10/eeffffbafeffeefbfbbffbfbbbfafbaefffffffafbeefb",
  "fbaafafbaafbffbf6ffbea4ffdfcffffff8fff302fffa22ff1008ff9cf0ff100ffffff4ff54f0ff908ffff",
  "ff2ff1423ff3332ff326ffffff9ff1154ff76cffffff0ff9842afbebg12/0fff9133f3bf22f1810ff1cf02",
  "f181ffffff55f5d54ff9a1f4f5d520f18377fff7g12/80f18d1ff1e38af9c988f985eafbfa40f9a0ffffff",
  "6fff1072f322ffffff48f1e440f10g13/cffd8844f54460f1427ff333g12/cff1244ff120caf9886ffb66f",
  "bfbff88f9fcffffffcfffdceaffea9bf9d989f9cc88fdc8ffffffccfdec8ff9c8ccfdeca8f9cabbfbfbccf",
  "ffeffffffc8f9ce99f9fb99f9d999ffdd"]

/-- Packed bitset 14 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask14 : Nat := sunMask% [
  "26fbef04ff00ffffff0fff1026f32206ff0004f14404f10fffffff44f5440ff901f4f54424f10f37f3330c",
  "f11fffffff84f104g12/15ff1522fbef00fff0ffffff0fff1022ff2202ff0100f14500f100ffffffccfdcc",
  "fff9004ff54ff0f10f33ff3308f1f4ffffffa2f32689f9aff8f98800ff04a6fbfa84f908ffffff8fff1fa6",
  "f32a86f1088ff14c95f119ffffffc4f54cffffffc4f54ff4f1ffb7f33bfdf11ffffffff6f32effffff8cf9",
  "88a6fb2ebbfbfb55ff55ffffff1fff11ffffff13f31199fbfd11f3ffffffff55f7551ffb1155f75531f31f",
  "bbfbbbg12/91f31511f33199fb9911fb15aefbea8cf98fffffff8fff98aefbaa8ff9888cf9cf8cf988g12/",
  "8ff988ccfdccbdf99bfffbbb8cf98ffffffffcf98c8df9a88cff889ff99dfffffff8ff88g10/bafffffffa",
  "f988f8f9ccf8f988fffffffcfdccfff988fdfdddf9f99bfbfbbbf8f98cfffffffcfdccf9f9a8f8f98fffff",
  "8c3afbfag12/5fff543af3221af10018f14518f100ffffff5cf5451ff9005cf54438f1027ff77f18f104ff",
  "ffffdcf5449fffa898f9883afb2f2ffbea0ff902ffffff0fff122ffb220ff9020ff9f60ff902ffffff4ffd",
  "46fff9024ffd46fff9023fff330fff06ffffff8ff9060ff922cffdce0ff90f76ffee10f940ffffff1fff50",
  "32f36212f14010f14410f1f0ffffff5ff544bffbea76f76632f37233f37318f1f4ffffffd4f54411f160g1",
  "3/3fbff22fb22ffffff1fff1322fb2202ff0200f94600f903ffffff44fd462ffb2244fd4620f91f33fbf30",
  "8f906ffffff8ff906fff92288f98a2ffb26ffffff44fdf4ffffff0ffff122fbf202f9f00ff9f400f9f1fff",
  "fff44fdffffffff44fff4f0f9f2f7fff708fff4ffffffa2fbf601f9f088f9ff00f9f522fbea22fb22fffff",
  "f3fff33f7ff77f2fb2222fb67aafbaaffffff66ff672ffb2266ff6633fbf333fb336eff67ffffffa2fb26a",
  "bffbaeeffee22fb2626ffea04f900g10/102ffb220ff90004f94404f900ffffff44fd441ff91144fd4424f",
  "91237fb330cf904ffffff84f90405f9208cf98804f904ffffff00f900ffffff4fff5522ff2202f10000f14",
  "400f101ffffffccfdcc0ff90044f54420f10233f333g12/a2f3f60fff21f8f98800f90f22fbef00f90ffff",
  "fff4fff5f22f32f13ff1f00ff4f00f10fffffff44f54f1ff91f44f54fa8f98f33f33f2af3g14/0fff2f8ff",
  "98f00f90f33ffff11ff15ffffff3fff3733ff379bff9d11fff511ff15ffffff55ff551fff155fff5fb9ff9",
  "fbbffbf19ff15fffffff1ff15ffffff99ff9d11ff1522fbeb02f901ffffff0fff1f2ff32f02f10f02f1454",
  "6f5f5ffffffceffcd0ff9f146f54522f10333f3330ff105g12/03f121cefdcd13f91566ffee00f90ffffff",
  "f0fff1422f326aafbaf00f14f00f104ffffff44f5440ff90544ff4431f11733f3371ff11fffffff80f1040",
  "1f124ffffff00f904affbee88f98cffffff9fff9daafbae8af98cffffff88f98cffffffccfdcc9ff99dfff",
  "fffa8f99fbbffbf8ff98cffffff8ff98ccdfdec8ff98c88f98c26fbeag12/0fff9066ffe60ff98004f9c40",
  "4f980ffffff44fdc40ff98055fdd5acf98f37fbb3g12/95f99505f9a0fcf98804f9f4aafbeaaafbfafffff",
  "f8ffff8eeffee8af9f888f9cc88f988ffffffccfdcc8ff988ccfdccg12/ccfdccg12/89f9a888f98888ff8",
  "cg126/00f900ffffff0fff1122f3ff02ff00ffffffccfdccg12/0ff90044f54520f11233f33308f1f4ffff",
  "ff80f10401f12088f988ffffff26fbfaf4ff40ffffff0fff5026f36306f14004f14f04f140ffffff44ff4f",
  "0ff94055f555ecffce37f3731df155g12/05f1618cf9c804f95ff2fbea10f902ffffff1fff1ff2f32312f1",
  "0298f9cf10f10fffffffdcfdce1ff902fffffff0f10233f333bffbfeffffffd4f5465ff56799f99b10f90f",
  "fafbeafafbaag16/eefafbaafffffffafbaag10/eeffffaafeffeefbfbbbfbfbbbfafbaefffffffafbaefb",
  "fbaafafbaafbfbbf2ffbea4ffdf4ffffff0fff102fff220ff1008ff9cf0ff100ffffff4ff54f0ff900ffff",
  "ff2ff1023ff3332ff326ffffff9ff1154ff564ffffff0ff90422fbebg12/0fff9133f3bf02f1810ff1cf00",
  "f181ffffff55f5d50ff981f4f5d520f18377fff7g12/80f1850ff1a188f98900f985eafbea40f900ffffff",
  "4fff1062f322ffffff40f14440f10g13/cff98844f54460f1027ff333g12/cff1044ff120c8f9886ffb26f",
  "bfbfb88f9f8ffffffcfffdcaaffea9bf9d988f9cc88f9c8ffffffccfdcc8ff9c8ccfdcca8f9cabbfbfbccf",
  "ffcffffff88f9cc99f9f999f9d999ffdd"]

/-- Packed bitset 15 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask15 : Nat := sunMask% [
  "ffffeg19/bfffeag11/eg30/bfffbfffffffbg11/9fffecg12/dffffdfeffff6ffff6g25/7ffeg38/7fff7",
  "7efff7ffffffeefffefffffffeffeefefffebefffb8efffdg12/bfffbbg10/eg67/9cffa9eeffffbbg70/7",
  "fff7g19/b3ff3fffffffb9ffffdg132/effbag25/bg45/bfaffaefffffffcffedfffffffcffeffffffcg12",
  "6/6ffff6g29/6g34/333ffff33fff37ffffffafffa6g145/6g16/eeg11/7fff6g30/67fffff7ffffccfffe",
  "g18/ecfffeg17/eg29/eg35/ag23/eg17/daffffaaeffbag25/bff6g31/73fff777ff77efffeg19/eeffef",
  "eefffeg126/55fffcg12/eefffeg42/67ff77f7ff77g12/eefff6g12/cdg124/bbffff3fff7g13/bbg11/3",
  "fff7g37/bffffb9fffdg18/b9fffddffffdfafffbf7g29/bg39/3fbfffbg36/efffef45ff3g13/ebffag43",
  "/73ff3733ff77g13/bffaeg12/ddfffdg24/aeffag44/bg10/dfffbfffffffafffefffffffafffefdcffff",
  "aefffeg18/efffeeg10/eeg34/bg23/bg11/eefefffeg481/effeg20/bffabg43/bffba73ff73fffffefff",
  "ffff7ff6g20/bffffffffbag16/eg44/bffbffffffbffffeffffffffaffeeg11/ag126/eeg22/bbg46/abf",
  "ffbg30/aag10/eefffa44fff1g13/afffefffffffafffeg30/67ff76g30/dbfff9fffffffbg22/eeffeeff",
  "fffffbg38/eabffffbg12/eaffeefffffffbfff9ffffff"]

/-- Packed bitset 16 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask16 : Nat := sunMask% [
  "g24/bg47/bg11/bg11/bg22/dfeg35/7ffeg38/7fff7fefff7fffffffeg11/eg202/7fff7g20/bffbfffff",
  "fff9g167/bg59/cffedg10/effffffdg126/eg69/37ffffff3fffbg11/ag211/6ffffff7ffffeg24/dg129",
  "/dg264/eg47/67ff7ff7ff7g13/eg17/edg124/bbffffbg30/7g41/bffffb9fffdg19/9g87/7g48/eg18/b",
  "g47/bffffbbg17/bg166/eg15/eg59/bg11/eg608/bg74/bg11/effffffffbffeg163/bg47/abg34/eg87/",
  "77g35/dg126/"]

/-- Packed bitset 17 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask17 : Nat := sunMask% [
  "ffffeg19/bfffeeg11/eg30/bg11/bg16/eg17/dfeffff7ffff7g25/7ffeg38/7fff77efff7g19/effeffe",
  "fffefeg26/bg80/cffaffeffffbbg70/7g36/bg227/cfffdfffffffcg171/eg34/37ffffff3fffb7ffffff",
  "bfffa6g162/eeg11/7fff6g30/6ffffff7g29/dg87/eg23/eg265/dfffdg17/eg71/eg13/dg124/bbffff3",
  "fff7g13/bbg11/7fff7g37/bffffb9fffdg19/bfffffffffdfafffff7g69/7fbg46/7dg64/7ffff7g19/bf",
  "fbg18/dg24/aeffag44/bg14/bfffffffag18/cfffffefffeg23/eg46/bg23/bg11/eg635/eg47/bg11/ef",
  "fffffffeffeeg162/bg47/ebg35/eg11/efffff5fff5g13/afffefffffffeg35/7fff6g31/bfffdg82/eeg",
  "19/afffefffffffbfffdffffff"]

/-- Packed bitset 18 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask18 : Nat := sunMask% [
  "g24/bg47/bfffbfffffffbg11/9ffffdg12/dffffdfeg35/7ffeg38/7fffffeg11/eg11/effefffffffbef",
  "fff8g101/dcffffeeffffbbg70/7g23/b3g11/bffffdg135/bg74/effbffffffffcfffdg17/dg161/7g34/",
  "b7ffffff3fffbfffffffbfffa7g162/eeg46/effffff7ffffceg23/dg129/dg246/dg17/eg47/67fff7f7f",
  "f77g12/effff7g12/eg125/bbffffbg30/3g41/bffffbbfffdg19/9fffffffffdfbg35/bg39/7g48/cfffb",
  "g14/bg52/bbg17/bffbg13/ddfffdg24/bfffbg55/dfffbfffffffag17/dcg28/eg15/eg59/bg11/eg608/",
  "bffffffffbg65/bg11/effffffffbffeg139/eg23/bbg46/ebg34/eg11/efffffcg18/bg11/bg34/67fff7",
  "g30/dbfffdg126/"]

/-- Packed bitset 19 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask19 : Nat := sunMask% [
  "g24/bffffbg42/bg11/bg11/bg22/dfeg35/7ffeg38/7fff7fefff7fffffffeg11/effeffefffefefffbg3",
  "4/eg68/cffa9feg76/7fff7g23/3ffffffffbg141/bg71/bg13/cg11/cg171/eg34/333ffff3ffffbfffff",
  "ffbfffag211/6ffffff7ffffecfffeg19/dg87/ag311/eg42/eg23/eg17/edg124/bbffffbg30/7g41/bff",
  "ffb9fffdg19/9g11/ag75/7fbg112/77ff7733ff77g13/bg21/dg125/eg18/effffeg70/bg11/eg618/bg6",
  "4/bffffffbffffeg11/eg163/bg47/ebfffbg43/efffffffffbg13/afffefffffffeg35/7ff76g31/bfff9",
  "g82/efbffffbg12/eag11/bfff9ffffff"]

/-- Packed bitset 20 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask20 : Nat := sunMask% [
  "bfffef9fffbcg12/bfffaf9fffaefffffcg23/dfffffebfffafbfffbg13/9ffffcg12/dffffd72ffff0fff",
  "f4g12/22ffaeffffedc1ffedg17/dfffff4efffffffffbf73ffb708fff4g19/8ffadecffecaefffe8g17/b",
  "7ff3e9fffbdg19/cfffcg13/6g23/6ffbeffffff8cffbg73/5fffff77g23/5ffff77g10/dfffffbffffeaf",
  "ffag13/efffeeefffaeffffeg24/ccffffcbg11/8fffag11/acafffaefffffdg17/cg22/bcfffffdg13/cf",
  "ffcfffffcfffffdg10/bffcffbcfffffffcfffcfffffefcfffffffffcfafffeg19/eff36fffffff8ffe5g1",
  "3/cff75ffff74fffff6feffb6g11/4fffffffcffe6ffffbffafffdfeffff7fffef7fffe6g12/3fff6effff",
  "ffbffff6g16/7effffff7ffff7ffffa6ffff3f3fff37g10/e6ffff2effffefffffeff7ffff30ff74g12/ba",
  "fff69fffecf0ff74g16/75fffffefffff632fff6ffffff9g17/37ff76g13/7g22/a2ff67afffeec4ff66g1",
  "3/4ff76fffffe4ffff622ffbf33g16/9fffb7ffff27ecffefefffeeffffff6ffff6g12/2ffff7ffffff8ff",
  "ff6g24/4ffff6fffffefffff74ffffeg11/62ffff6afffffefffff2fffffa2ff6g14/7ffffffffbfaaff6g",
  "14/6ffffffff7f6g11/37ff3f6eff6ffffffff2ffafffffbfeeffefeeffefe6ffeee4ffe4g12/efff76cff",
  "fefccffedg13/dff7ffffff5dffff4fefff6f7ff7g14/4ffe5g10/efcdffefffffff55ff75g12/66fff6ef",
  "fffeccff74g13/cfffcffff7f4ffff466fff7ffff77g12/eefff66ffff7ffffffccg245/afffff2g29/bg1",
  "7/efffffffff7fffffffafffffbfff7fffff7g13/3fff7g12/eeffee88ffbg19/afffaf8affeg14/dfffcf",
  "ffffdcg17/dfffbfffffff9affadbbg10/dcffecbfffff8affag13/afffaf8fffag37/baffbfbfffbf8fff",
  "afffffffafffffefffefbfffffceffefffffeeg18/6ffff6ffffaccfffeg18/dfffffcffffffefffaf3fff",
  "b7g12/9fffbf2fffa6ffffeddfffffaaffeffag22/cffffc88ffeeg13/cfffdfffffccffffcg12/ccffeg1",
  "3/abffaeafffefddffeg127/eaffeeg12/abffffbffffeg29/eeffffffafffebbffffaafffeffffffaffff",
  "eabffeeg12/3ffffeg18/bfff67bfffee9fff6g23/74g10/eebg23/7fffe79g12/2ffeg20/2ff679fffbg3",
  "0/6fffffff2ffb633ff3fbffffeffffffd5ffef7fff6f9bffbfdcffeg11/aeg16/eeffffeg41/bffffffff",
  "effeffffffffeffeeffffaffeffbg151/bbffffafffffag35/aag22/aaffffbfffffaag10/eafffe44fff4",
  "g12/72fff6ffffffcafff4g23/cffffff66fff6g18/dfffff7ffff6dbfffdg13/cfffcg13/affeefffffff",
  "9fffdg13/cfffcfffffcfffffcffffeefbfffffcg11/9fffffbfffff9fffdfdffff"]

/-- Packed bitset 21 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask21 : Nat := sunMask% [
  "bfffefdfffbg13/bfffffbfffeg37/bfffag19/9g17/dffffffeg23/effbfffffeff7ffeg38/7fffffeg23",
  "/effafffffffaeffff8g23/bg66/eg10/8cg82/7g24/7g16/dg213/bffffffffcg178/bg39/bfffffbf3g1",
  "5/eg17/eg200/7g29/dg16/eg17/eg95/afffffaag28/baff6g37/37ff3fefffeg19/eeffefeeffeg127/d",
  "dg16/eeg46/67ffffffff7g13/eeg16/eg246/ag35/bg35/bfffffbg46/a8ffbg19/bfffeg62/affag13/d",
  "dg10/aaffbg13/afffbfbfffeg38/bffffbfffbfdfffbg19/bfffffceffeg35/efffffeg59/bg11/eg488/",
  "effeg20/ag52/33ff3g14/7ffeg14/effeg11/bg23/eg41/bg11/eg11/eg211/eg35/eeg10/eeffffecg17",
  "/ag11/ag34/67g34/dbg47/bg38/eg32/bg10/"]

/-- Packed bitset 22 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask22 : Nat := sunMask% [
  "ffffeg30/efffffeg59/eg17/dfaffff7ffff7g25/7ffeg35/bff7fff77cfff6g19/affbffcfffefefffeg",
  "49/efffeg40/befffffffeffbg79/7g52/eg95/cg11/dg17/dg47/eg25/cffbcfffffffcfffdfffffffcg1",
  "5/eg34/eg17/7g17/bg12/4g23/dg12/7ffff7g29/6g16/7eg16/a6ffffbf7fffb7g10/e6g175/7fff6g13",
  "/cfffeg12/66fffff7g21/7ffffffecg87/efffff7g17/6g58/6g14/6g22/77g35/eg131/dfffdg23/eg19",
  "/cfffeg13/eg23/efffeg13/dg245/efffff7g65/eg173/bffbg62/bffffffffbfefffafffffffeg18/eff",
  "fffffffeg29/eg40/affffff7g16/bg572/affbe73ffbffffffefffffffdffeg14/cg14/bg65/bg11/efff",
  "fffffeffeeg211/eg35/eg11/efffef5fff5g25/eg35/6fff6g31/bfffdg17/dg43/efffeg16/eeg19/bg1",
  "1/bfffdffffff"]

/-- Packed bitset 23 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask23 : Nat := sunMask% [
  "bfffeg35/eeg23/9ffffffbg11/bffdg11/beeg17/dfeffff77fff7g25/7ffeg13/eeg20/eff7fff77cfff",
  "6ffffffeeffe6fffffffefffffcfffebefffabff9fdg42/eeffeg23/bbfdfbbg10/baeffffffbcfdb9fefb",
  "ffbg71/3ff73g19/bdf73fffffffbg11/bffffebff9g50/effffeffffffbffffffffbg17/9fcfffbffffff",
  "fdg47/eg17/efffffag31/eg11/eg10/bffffbg66/3fff3b7fff7ffff9fdg21/dfdbfffffbfffeb3fff73g",
  "29/eg16/7efffffag10/22bfffbb3fffb7ffffffbfffa6g179/6g12/eefffeg12/67fffff7g16/effdf6ff",
  "fdfffcfdg85/ag11/dg11/efffffffff9g254/bdfbf9g43/efffeg16/eebbffbg14/afbfeg12/b9g124/bb",
  "ffff3dff7g26/7fff7g13/7ff77fffff5g13/bffff39fffdfffffff9ff7dffffffbbffffbbfffdfag58/ef",
  "fff7ffffffbbf767bbff3g19/bbfbfffeffffbbg10/77fd7g43/7fff77g12/77f777b3f737g13/bfbbfb9f",
  "9ffffffffbff9fdffffffbdfbg45/effeffffffdffffffbbffffffffbfafffacffffffafffbcffffffbffb",
  "fdbcfbfdfefffeg59/cg10/affffbg14/bff9bfbdf9fffff9bdbeg251/dfffdg48/6ffff6ffffff6bffff3",
  "ff3f7abf3f6ffffffbff9f731f1ffbafbg193/3fffffffbffaafbfb3bfffbfefffffffdf76ffff7fffffff",
  "ff8fbfffffffbg53/efffffeg10/bffffbfbffffeeg13/bfbg134/bffffbg54/effffbffffffeffffbg18/",
  "aefbfffffffffeffffaffbfffafffffdf9f1g25/eg27/8fffffff7f772fffffbg15/376fffffffaf9f9g12",
  "/bff9fdg48/effff8ffffffabffeabffbfbg12/eaf9febbf9fffbf9f9bbffff"]

/-- Packed bitset 24 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask24 : Nat := sunMask% [
  "g84/bg14/bg19/dfeg35/7ffeg38/7fff7fefff7ffffffeeg11/efffffefffefefffffffdfdg87/bffffff",
  "fffefdbdfefbg101/73g236/eg11/eg130/bfffebbffffbg29/eg36/bffffbffffbfffffffbfffag218/7g",
  "31/dg119/9g254/bffff9g66/bg35/bg125/bbffff3fff7g26/7fff7g37/bffffbbfffdg19/bffffbbffff",
  "fag77/bg35/bg10/77fd7g67/b3f777g13/bfbbg13/bff9fdg84/afffafffffffag17/befffffefffeg75/",
  "bg14/bffbbg13/beg685/bfbffffeeg150/bg95/ag17/affffffefffffffdf1g25/eg75/dg84/bffbg14/e",
  "af9fffffffffbf9ffffffff"]

/-- Packed bitset 25 in the quad geo6r08pos x certificate. -/
noncomputable def certificateQuadGeo6R08PosXMask25 : Nat := sunMask% [
  "ffffeg35/eeg59/eg17/dfeffff7ffff7g25/7ffeg38/7ffff7cg23/efffffcfffffeg80/bg26/effbffeg",
  "76/7g52/eg95/cg11/dg103/eg11/eg15/bg70/3bg11/dg23/dg10/eg36/eg34/22ffffbbffffb7g10/a6g",
  "179/6g30/67fffff7g21/6fffffffcg87/ag23/eg265/dfff9g64/eg20/efffeg13/dg130/7dff7g26/7ff",
  "f7g42/7dfffdg29/dfag71/bff77fbff3g26/eg137/dg65/bffffffffbfefffag26/cfffffefffeg70/bg2",
  "3/bg14/eg557/bffbbffff7g14/dg17/cg80/bffffffbffffeeg227/bg19/eg11/eg11/afffffdfff1g25/",
  "eg35/7fff6g31/bfff9g103/ag11/bg10/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R08PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R08PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R08PosXMask2
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R08PosXMask3
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := certificateQuadGeo6R08PosXMask4
private noncomputable def m7 : Nat := certificateQuadGeo6R08PosXMask5
private noncomputable def m8 : Nat := certificateQuadGeo6R08PosXMask6
private noncomputable def m9 : Nat := (sunMask% ["g3600/"])
private noncomputable def m10 : Nat := (sunMask% ["g3600/"])
private noncomputable def m11 : Nat := certificateQuadGeo6R08PosXMask7
private noncomputable def m12 : Nat := (sunMask% ["g3600/"])
private noncomputable def m13 : Nat := certificateQuadGeo6R08PosXMask8
private noncomputable def m14 : Nat := certificateQuadGeo6R08PosXMask9
private noncomputable def m15 : Nat := certificateQuadGeo6R08PosXMask10
private noncomputable def m16 : Nat := certificateQuadGeo6R08PosXMask11
private noncomputable def m17 : Nat := certificateQuadGeo6R08PosXMask12
private noncomputable def m18 : Nat := (sunMask% ["g3600/"])
private noncomputable def m19 : Nat := (sunMask% ["g3600/"])
private noncomputable def m20 : Nat := certificateQuadGeo6R08PosXMask13
private noncomputable def m20c0 : Nat := certificateQuadGeo6R08PosXMask14
private noncomputable def m21 : Nat := certificateQuadGeo6R08PosXMask15
private noncomputable def m22 : Nat := certificateQuadGeo6R08PosXMask16
private noncomputable def m23 : Nat := certificateQuadGeo6R08PosXMask17
private noncomputable def m24 : Nat := certificateQuadGeo6R08PosXMask18
private noncomputable def m25 : Nat := certificateQuadGeo6R08PosXMask19
private noncomputable def m26 : Nat := (sunMask% ["g3600/"])
private noncomputable def m27 : Nat := certificateQuadGeo6R08PosXMask20
private noncomputable def m28 : Nat := certificateQuadGeo6R08PosXMask21
private noncomputable def m29 : Nat := (sunMask% ["g3600/"])
private noncomputable def m30 : Nat := (sunMask% ["g3600/"])
private noncomputable def m31 : Nat := certificateQuadGeo6R08PosXMask22
private noncomputable def m32 : Nat := certificateQuadGeo6R08PosXMask23
private noncomputable def m33 : Nat := certificateQuadGeo6R08PosXMask24
private noncomputable def m34 : Nat := (sunMask% ["g3600/"])
private noncomputable def m35 : Nat := certificateQuadGeo6R08PosXMask25
private noncomputable def m36 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 35268, 63091, 54794, 34149, 63126, 50695, 164241, 9184, 134807, 63142, 63161, 50730,
    114052, 100676, 100724, 209095, 63212, 220, 63216, 83102, 214868, 214811, 29895, 63254, 40330,
    102525, 219485, 29870, 439, 63375, 85879, 63408, 63450, 63462, 63510, 83172, 83217, 63535,
    9756, 63589, 63673, 63753, 9925, 37886, 27797, 55150, 63561, 22764, 131639, 9836, 144439,
    9877, 119728, 56007, 55839, 63829, 265800, 131664, 64287, 38708, 120599, 1595, 104935, 63910,
    63766, 64701, 64038, 23547, 249271, 237906, 246978, 56159, 98588, 55619, 89336, 215149, 76356,
    10482, 120532, 136216, 55601, 249236, 64358, 64297, 23511, 10586, 131365, 64085, 164482,
    164626, 64713, 64729, 155249, 64527, 64378, 64063, 64074, 163302, 10610, 49906, 64147, 197350,
    99620, 918, 10674, 76471, 117831, 34522, 27993, 258523, 155070, 64552, 55987, 64175, 64200,
    56190, 203572, 31812, 64537, 55376, 221778, 64181, 104414, 64496, 31454, 154080, 64752, 65039,
    65075, 93498, 321794, 154248, 185479, 114308, 65232, 65248, 80664, 64912, 34369, 192088,
    12268, 65328, 84135, 65347, 86071, 65788, 65376, 65493, 172891, 56590, 64995, 165473, 65529,
    65561, 121154, 65578, 64773, 65040, 65066, 196254, 64853, 111166, 48497, 93510, 65638, 65663,
    215268, 65226, 65743, 65273, 65280, 56691, 215646, 65312, 30354, 65372, 252692, 1947, 76711,
    56839, 164936, 65418, 65856, 65875, 66574, 2607, 11207, 121415, 92770, 83812, 155083, 65427,
    80702, 145841, 152113, 56457, 166199, 316995, 247462, 235771, 64985, 87246, 173248, 235789,
    57930, 122941, 197022, 66826, 43412, 236910, 66256, 3078, 14903, 77714, 67302, 66351, 67337,
    303860, 67430, 123314, 67571, 64639, 215601, 80829, 89618, 219954, 64889, 65194, 66495,
    132222, 185266, 90033, 65797, 131947, 65898, 28968, 65913, 23777, 12363, 164968, 306088,
    65920, 66576, 235522, 24030, 274876, 242286, 185938, 66800, 68511, 66844, 104027, 235126,
    51992, 67733, 287320, 67772, 66886, 271185, 13501, 39048, 68646, 148096, 42624, 2936, 156257,
    156292, 253235, 226632, 12718, 274888, 66154, 66169, 225045, 219861, 224215, 128514, 146018,
    67024, 67078, 66220, 138733, 145717, 68150, 295003, 67120, 66275, 51594, 297678, 67162,
    316408, 68227, 29252, 230727, 156419, 146033, 170850, 220340, 66335, 195521, 115566, 67388,
    114956, 68895, 58579, 67398, 3111, 101828, 3124, 25934, 94067, 103001, 89889, 57574, 67599,
    215963, 65173, 64906, 86398, 91006, 11740, 56395, 147143, 200826, 173515, 105310, 32322,
    186017, 211026, 68527, 110110, 145955, 34581, 87533, 93208, 324456, 112722, 85671, 67848,
    68602, 67881, 226472, 13566, 67897, 41815, 66940, 66950, 241346, 210858, 106335, 68042, 68051,
    2973, 237975, 68700, 68111, 313068, 68773, 66975, 39579, 200391, 68128, 67023, 202706, 198040,
    67141, 144574, 68806, 48850, 24135, 38091, 68223, 68271, 68287, 84322, 172749, 68313, 93379,
    43707, 68390, 68873, 68410, 68431, 198102, 67477, 138843, 66457, 67555, 99101, 4548, 176939,
    248984, 68528, 154181, 3757, 3778, 2880, 177345, 250541, 67945, 106260, 243636, 68614, 48605,
    68079, 68762, 68189, 68201, 247608, 156592, 195394, 303662, 68460, 159281, 37483, 68899,
    69318, 69353, 309575, 267742, 161941, 325938, 186359, 275928, 302504, 209399, 32664, 34057,
    205752, 103034, 103045, 257112, 115956, 238530, 69500, 236020, 192647, 341721, 198423, 69526,
    69546, 69564, 69568, 321468, 223867, 349378, 69626, 331922, 167009]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [220412, 69711, 357716, 69757, 204125, 216499, 69795, 16189, 336205, 250574, 207847, 201783,
    69881, 44177, 257137, 356635, 278772, 178187, 175915, 70022, 70044, 70060, 70102, 53575,
    211162, 291201, 116404, 116486, 70160, 294061, 70220, 118605, 5644, 208088, 267924, 192984,
    70332, 186481, 49117, 212266, 227592, 355708, 81682, 335614, 100501, 70421, 309010, 167656,
    266184, 70473, 99199, 204331, 116865, 342382, 113240, 70492, 91277, 70508, 332039, 361832,
    227882, 244628, 70729, 70752, 70780, 59535, 309025, 6240, 71295, 59573, 71311, 71315, 103211,
    95342, 361627, 71372, 71388, 270581, 283247, 212510, 239000, 268311, 242439, 71478, 71498,
    59804, 71509, 71653, 45489, 302797, 7036, 322353, 351044, 132794, 157715, 322369, 280444,
    145634, 71765, 71804, 71852, 71856, 34667, 211276, 217451, 344526, 196434, 71951, 325662,
    288004, 72009, 72021, 72041, 72089, 273717, 45816, 72106, 228526, 189985, 270736, 301151,
    193824, 72165, 349080, 256673, 72191, 232274, 72195, 337159, 72218, 356071, 72224, 268514,
    355442, 72265, 72298, 189559, 72373, 235282, 314081, 277043, 46012, 174635, 268617, 336701,
    60079, 245154, 204760, 84868, 46167, 310578, 354429, 301168, 79467, 302159, 7847, 72515,
    72531, 286120, 179425, 356371, 245519, 60650, 329565, 60739, 146568, 256721, 146638, 72912,
    198976, 72934, 61030, 72985, 73007, 61049, 73013, 252114, 73059, 73094, 73116, 73123, 239451,
    73146, 303046, 222102, 214768, 245733, 347029, 73183, 73199, 73203, 73251, 73273, 340107,
    214748, 35468, 73299, 361748, 91335, 73340, 73350, 187572, 73388, 73404, 150906, 73413,
    305665, 187649, 313527, 258356, 73445, 73470, 286414, 255092, 19972, 36888, 73480, 73516,
    284012, 141681, 284755, 73584, 141747, 73632, 285026, 73718, 73754, 88132, 97441, 61945,
    73779, 255330, 74169, 203085, 282461, 74214, 74234, 74266, 74281, 194616, 97659, 318033,
    345371, 213355, 62466, 345613, 33398, 74309, 74345, 35226, 282763, 239871, 327503, 200679,
    329851, 201191, 74358, 281234, 131311, 74444, 336629, 47458, 102104, 211609, 312586, 37538,
    49330, 74707, 275627, 135977, 266897, 126647, 316062, 234754, 278395, 74853, 74879, 331189,
    113563, 74908, 74933, 74979, 75011, 102150, 142747, 334599, 75039, 195067, 113591, 169703,
    316144, 300599, 252287, 75109, 75122, 195119, 299358, 241534, 75168, 269851, 176247, 256072,
    299368, 117636, 325351, 246818, 75216, 126900, 356168, 142984, 310744, 310507, 195235, 299411,
    75334, 210740, 75360]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [27443, 257015, 27429, 9099, 75404, 80213, 40777, 127019, 27486, 102354, 75477, 67, 75450,
    37273, 80230, 75795, 83078, 80345, 52718, 75514, 54892, 75594, 75601, 203528, 27708, 27935,
    201, 34213, 52935, 30963, 75654, 129867, 29954, 9364, 119701, 28031, 83148, 317394, 120010,
    219437, 9505, 75868, 164434, 256862, 82127, 54931, 99636, 52554, 83194, 256239, 127560,
    100643, 55097, 391, 89221, 63346, 31439, 40301, 49486, 22556, 146369, 38921, 82150, 55070,
    34799, 9892, 80758, 56199, 127975, 127684, 10254, 136914, 224948, 37977, 55483, 80444, 75766,
    28140, 56160, 55659, 857, 89311, 117815, 308617, 170129, 191588, 89315, 104961, 55787, 76223,
    1163, 86858, 83371, 89432, 83574, 76145, 76492, 83353, 28168, 82496, 82251, 88945, 88975,
    243249, 83679, 164699, 120733, 160939, 81034, 48461, 76618, 76447, 241170, 86832, 83539,
    10050, 219569, 76399, 51031, 326491, 223552, 83644, 203855, 92039, 49665, 152747, 56260,
    98671, 306105, 31699, 192105, 243416, 92173, 138023, 3476, 65979, 104681, 131512, 80300,
    84054, 80415, 240893, 63943, 77193, 80774, 99698, 84079, 76630, 76844, 314631, 80608, 137641,
    219973, 231413, 225750, 83766, 77357, 29002, 145813, 56494, 51847, 83833, 121962, 206111,
    28284, 234994, 14411, 58440, 68021, 211894, 78490, 144554, 87591, 36464, 81013, 89164, 84389,
    84012, 261432, 25071, 104526, 51113, 101101, 39138, 76787, 120423, 164724, 80812, 173089,
    77973, 98789, 23955, 241549, 145857, 57741, 83503, 11277, 278839, 243152, 135186, 92330,
    81414, 222555, 115185, 14435, 81445, 88711, 83872, 57411, 195463, 58895, 216027, 84246, 89799,
    84277, 58538, 272879, 2980, 220234, 30490, 66201, 289156, 83957, 153948, 216087, 36422, 81477,
    83982, 33799, 173597, 81516, 24799, 77737, 43726, 29337, 78755, 81577, 29354, 83996, 145738,
    29396, 290424, 138349, 321672, 212079, 327617, 212083, 257127, 69770, 148649, 244283, 325970,
    139684, 84553, 272607, 149081, 333018, 267972, 211696, 253939, 300855, 79045, 110661, 81706,
    201068, 362926, 233441, 157460, 280275, 328044, 45533, 283372, 84764, 259592, 356519, 87989,
    81827, 273707, 143711, 88814, 84943, 81849, 124966, 344634, 350254, 234101, 72873, 320330,
    168843, 125416, 303084, 267164, 195896, 85007, 88075, 194328, 343457, 255067, 288462, 311515,
    169220, 97234, 348464, 314858, 250244, 85173, 80014, 47708, 151683, 197543, 337627, 361073,
    301604, 85273]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [9058]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [75384, 27506, 29835, 82035, 9149, 37297, 85375, 117777, 99604, 38387, 80192, 22571, 35500,
    98434, 22887, 76304, 85539, 197795, 80903, 27944, 9501, 51708, 28032, 290772, 86038, 85574,
    51922, 78461, 127092, 85427, 55028, 1117, 76773, 104446, 77168, 170532, 113851, 311112,
    137678, 77264, 38624, 172872, 2624, 56982, 77561, 83871, 58215, 29225, 200420, 85488, 236792,
    59138, 198636, 87861, 157661, 85795, 79596, 269077, 265608]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [9058]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [90904, 9149, 29835, 82035, 80192, 27525, 261389, 34173, 34181, 75457, 318455, 202227, 85375,
    117777, 86275, 188631, 127092, 83316, 170052, 51708, 82348, 85539, 215231, 80903, 144906,
    111534, 52543, 172731, 77168, 28032, 87360, 48394, 311112, 51922, 52112, 1117, 104446, 41323,
    56044, 109666, 86038, 113851, 336800, 2624, 197827, 56982, 173485, 85475, 48745, 57453, 86102,
    42793, 85488, 243394, 58604, 43936, 16075, 85756, 87861, 94880, 86553, 60774, 125369, 86246]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [75388, 27453, 40777, 75404, 75423, 67, 75450, 126977, 9217, 75535, 22571, 75514, 127128, 75578,
    63189, 82100, 54575, 235485, 111534, 203528, 75679, 75654, 55073, 75718, 55332, 75626, 9314,
    9501, 86260, 76003, 257, 75688, 117777, 76195, 470, 129867, 30948, 100643, 9505, 256239,
    75615, 55070, 55097, 22556, 136914, 27821, 127975, 226077, 76304, 241170, 82251, 10423, 22887,
    49486, 28052, 111988, 51031, 41229, 326491, 37977, 114145, 76409, 76145, 10958, 76668, 75766,
    134917, 57644, 164667, 75900, 76399, 76681, 91669, 56687, 76630, 76844, 76074, 98434, 76553,
    63943, 75834, 76800, 76246, 56094, 76492, 1117, 76758, 1336, 77168, 56143, 37889, 48461,
    76447, 117842, 203855, 57760, 219780, 3428, 293827, 65979, 121746, 207499, 24084, 89808,
    110280, 24799, 77737, 106717, 285233, 78755, 115583, 57539, 59142, 176733, 77193, 104961,
    76223, 76787, 248900, 76256, 170423, 1753, 137678, 92646, 161734, 80875, 152036, 77299, 88892,
    77327, 83679, 77357, 28959, 175684, 2624, 247377, 267434, 145813, 155593, 56469, 56494, 56982,
    278839, 77440, 85616, 220170, 222555, 83871, 58262, 216152, 211075, 68748, 253294, 78490,
    78506, 66183, 130111, 106468, 35414, 77657, 222059, 66315, 28653, 123122, 78643, 101375,
    77680, 122717, 66377, 77770, 192076, 98766, 236792, 138328, 84389, 148233, 30558, 77094,
    76773, 51130, 164724, 76831, 170532, 11433, 159053, 159367, 77973, 311112, 77264, 309552,
    28861, 87005, 78041, 215442, 172872, 78138, 77391, 80673, 121069, 51847, 258608, 206356,
    77430, 87446, 234994, 87254, 92330, 257612, 39416, 58215, 201671, 110141, 58811, 78364, 14662,
    57403, 145982, 177385, 68725, 129667, 43585, 148153, 78515, 78559, 78585, 32050, 266984,
    93243, 173917, 58604, 82472, 138349, 279884, 253576, 216325, 266155, 210940, 119793, 216430,
    275183, 190479, 315234, 273255, 79045, 16942, 341151, 363707, 149374, 297579, 331502, 282576,
    313920, 268180, 146116, 334031, 59718, 157460, 326689, 45533, 157645, 71742, 233775, 305455,
    168005, 193910, 72358, 222090, 328939, 79397, 60191, 79494, 217863, 79596, 204877, 346991,
    79637, 294360, 245549, 315757, 61013, 254827, 346745, 331073, 353362, 284953, 265608, 81934,
    323180, 26785, 221074, 158605, 306877, 230351, 330751, 339522, 303084, 84985, 280932, 85007,
    79706, 54504, 282289, 298942, 330838, 230385, 205125, 169220, 155049, 54751, 61782, 73682,
    331130, 151115, 80014, 180791, 277745, 197559, 80035, 80048, 327370, 98005, 80085, 333304,
    265736, 343818, 118866, 98355]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [27429, 27506, 80192, 80213, 127019, 9099, 80230, 29835, 37297, 75477, 37273, 33583, 34799,
    9149, 52935, 52718, 34213, 27486, 99636, 37865, 219437, 89221, 80444, 80345, 28017, 31439,
    80383, 101079, 55950, 191588, 82093, 52554, 120010, 27789, 214701, 27944, 75930, 9892, 160939,
    55659, 80588, 170129, 27708, 35500, 39138, 127684, 86832, 80812, 10050, 80639, 98671, 192105,
    131828, 29002, 87591, 290424, 9364, 127092, 80300, 164699, 127560, 89315, 50932, 55679,
    134616, 111144, 76497, 82496, 81087, 88945, 307458, 236747, 65827, 67630, 3476, 65996, 81283,
    121962, 28284, 135186, 81414, 58244, 81445, 2980, 78416, 129690, 106459, 13749, 216087, 81516,
    81577, 83996, 29396, 40553, 87706, 107028, 201068, 81749, 94880, 283372, 87989, 81827, 88814,
    168843, 194328, 343457, 36874, 288462, 73548, 97244, 61921, 313590]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [9066]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9066]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [54768, 80192, 127019, 37273, 75477, 75457, 34181, 9149, 127054, 82035, 9099, 27486, 63274,
    37320, 82070, 52718, 214701, 27708, 514, 63618, 82127, 146648, 197677, 219437, 55950, 219569,
    80444, 137207, 80383, 27789, 31020, 160589, 104446, 127684, 10050, 82496, 271137, 29835, 9364,
    127092, 80758, 50932, 109970, 88945, 98629, 210056, 100303, 81193, 80479, 25255, 103541,
    114333, 102225, 90334, 173597, 166973, 185819, 91640, 85867, 164699, 51708, 55911, 87360,
    114343, 82348, 55679, 10045, 112097, 80639, 65712, 98671, 287112, 82614, 147113, 153182,
    81283, 133665, 81414, 51922, 58244, 152248, 93262, 211693, 81577, 81593, 29396, 87706, 87712,
    333762, 328781, 87888, 363725, 81706, 244546, 353385, 82828, 201068, 81765, 94880, 100179,
    238839, 87989, 88814, 85795, 340858, 255120, 20036, 304592, 97244, 47316, 224996, 169691,
    360030]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9058]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [75384, 27453, 257015, 80192, 29835, 9099, 75404, 82035, 40777, 127019, 34213, 9149, 75477,
    34181, 27486, 67, 75450, 75457, 37273, 127054, 75514, 22571, 27708, 52718, 27931, 75630,
    111534, 203528, 75654, 55081, 219437, 28017, 75601, 318455, 136914, 99636, 117777, 82127,
    31439, 137207, 50932, 55950, 9364, 31020, 9505, 22556, 83186, 127092, 51708, 54931, 82348,
    86832, 86038, 129867, 82150, 146648, 55070, 28032, 41323, 112097, 80506, 100643, 75766,
    164699, 80758, 55679, 10050, 857, 37977, 49486, 1117, 87360, 127684, 76447, 219569, 236606,
    76492, 51031, 80415, 48394, 10254, 114343, 76630, 76399, 83371, 86987, 137678, 92646, 98671,
    81193, 249441, 131828, 2624, 65979, 56982, 173597, 76545, 84054, 104446, 77168, 77193, 41229,
    87113, 80444, 81087, 80608, 88945, 170532, 92039, 65712, 83766, 82585, 83679, 287112, 80479,
    77357, 175684, 29002, 56494, 232621, 51922, 58244, 86437, 136312, 78585, 290974, 200420,
    87347, 87664, 29396, 82729, 59138, 176733, 160589, 127560, 311112, 98789, 336800, 98555,
    67630, 172872, 25255, 161625, 51847, 57024, 173485, 11277, 81283, 11863, 234994, 81414,
    115185, 243585, 81445, 110141, 14662, 134313, 206470, 293911, 36422, 122562, 87632, 152248,
    93262, 211693, 81516, 203450, 43726, 133793, 236792, 78755, 81577, 81593, 83996, 261432,
    58604, 78793, 220395, 43936, 210940, 328781, 107313, 139684, 87861, 178268, 272603, 336215,
    16592, 87888, 110661, 81706, 342917, 201068, 94880, 100179, 282576, 238839, 59718, 193639,
    157645, 273661, 332392, 87989, 81827, 88814, 79397, 79494, 85795, 79596, 60774, 265608, 81930,
    125369, 26785, 168843, 294451, 164167, 79717, 19704, 194328, 343457, 36874, 292465, 288462,
    169220, 296051, 97244, 47316, 9009, 61921, 313590, 61981, 354187, 133412, 21780, 196151,
    210726, 126952]
private theorem eq13 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (4, 1, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [102354, 34173, 37833, 82070, 80230, 80213, 27525, 52935, 80345, 29954, 202227, 52543, 56199,
    256239, 877, 89110, 251505, 52554, 188631, 88396, 109970, 83574, 37312, 86260, 317394, 146369,
    39138, 56044, 83539, 82369, 88684, 10093, 326491, 206029, 89141, 111283, 144554, 85488, 77737,
    80300, 9892, 86326, 81034, 164724, 80812, 82251, 203855, 159034, 49665, 243249, 188754, 83503,
    197827, 278839, 14411, 14435, 145982, 148001, 78490, 121786, 87591, 86378, 243394, 84012,
    48988, 149081, 332587, 84602, 233441, 86553, 335278, 213183, 276200, 304592, 86246]
private theorem eq14 : m13 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, 3, 7) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [37193, 75423, 102354, 82070, 34173, 22338, 54575, 251505, 188631, 63618, 226077, 37320, 88396,
    326491, 133981, 202227, 98434, 86260, 91640, 109970, 82377, 76147, 10925, 10958, 82251,
    206029, 89141, 203855, 100303, 247377, 197827, 271137, 114333, 77657, 77737, 185819, 28112,
    160605, 49665, 222039, 103541, 278839, 43280, 83871, 87273, 86378, 78729, 105803, 29342,
    93481, 333762, 315223, 149081, 259387, 217347, 86545, 287154, 304592, 317944, 267225, 277745,
    80074]
private theorem eq15 : m13 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, 1, 5) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [102354, 75423, 34173, 80213, 80230, 52935, 29954, 76758, 80345, 52543, 56199, 52554, 188631,
    256239, 127975, 170129, 89110, 98434, 317394, 22887, 111988, 75718, 39138, 83539, 114145,
    89129, 38773, 326491, 82496, 89141, 203855, 80903, 247377, 197827, 145813, 206111, 77657,
    80300, 9892, 81034, 241170, 164724, 80812, 76844, 82251, 49665, 83503, 121962, 278839, 77561,
    14411, 14435, 83871, 58215, 145982, 177385, 78490, 106468, 144554, 87591, 243394, 24765,
    77737, 84012, 48988, 149081, 211696, 84602, 335278, 97216, 277745]
private theorem eq16 : m13 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, 3, 5) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [37193, 75423, 102354, 81, 37833, 82070, 34173, 22338, 80213, 164290, 54575, 251505, 53971,
    52554, 50229, 63618, 56199, 877, 37312, 188631, 202227, 34764, 86260, 317394, 56044, 109970,
    82369, 10093, 206029, 89141, 197827, 271137, 77657, 85707, 77739, 207338, 185819, 80300,
    76304, 9892, 88396, 49665, 98681, 83503, 222039, 103541, 2121, 43280, 14411, 36323, 86378,
    243394, 29342, 48988, 99260, 217347, 86545, 335278, 213183, 304592, 322695, 86246, 267225]
private theorem eq17 : m13 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, 1, 7) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [9058]
private theorem eq18 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (2, -1, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9066]
private theorem eq19 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (2, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20c0 : List Nat :=
  [54768, 80192, 29835, 257015, 22321, 27486, 75514, 219437, 127054, 91372, 91391, 75601, 22571,
    91429, 91440, 91456, 91503, 127092, 75688, 146648, 75766, 169984, 54931, 54575, 75630, 27698,
    63321, 55081, 75718, 63375, 439, 91519, 86260, 91541, 55248, 55278, 242942, 137207, 63618,
    267320, 91597, 185057, 91565, 225668, 275267, 91644, 206982, 91619, 215053, 55176, 55190,
    271064, 252292, 111128, 10045, 31450, 23282, 77166, 76553, 51695, 75875, 91663, 104446, 51708,
    50932, 28135, 28032, 89563, 28451, 76575, 64074, 10586, 1336, 85867, 10423, 129552, 75900,
    91897, 91706, 82309, 56108, 87360, 91760, 103421, 235949, 231726, 91823, 237906, 133981,
    109658, 104257, 183825, 251594, 91669, 136914, 91802, 64554, 120498, 120231, 246978, 29998,
    48366, 1547, 55776, 64442, 10958, 91887, 82191, 55523, 129506, 183853, 10620, 55542, 249227,
    87103, 56094, 82377, 89364, 85376, 76288, 83629, 1434, 170516, 55679, 112097, 56003, 152747,
    171085, 207093, 249441, 65763, 87014, 192088, 77299, 207239, 82431, 56839, 76939, 175684,
    191828, 11207, 56927, 91984, 163233, 271137, 92236, 109776, 87244, 28244, 65561, 112369,
    43229, 87446, 165515, 133665, 235789, 276335, 49975, 65039, 80639, 92026, 92039, 323547,
    161265, 219954, 93498, 92570, 219973, 203323, 92064, 92579, 112357, 43108, 66495, 309695,
    314640, 80662, 231197, 236091, 287310, 84115, 56308, 207106, 65376, 131947, 82438, 261841,
    80479, 266304, 92173, 222039, 23777, 153182, 65979, 56494, 51847, 57024, 33745, 188707, 77414,
    114333, 206356, 11323, 172760, 42358, 242288, 92996, 207278, 250499, 58215, 191369, 92361,
    14662, 92421, 14887, 92442, 251819, 156534, 94127, 50043, 25975, 129725, 76126, 41421, 64773,
    92515, 51330, 80821, 311112, 93510, 93532, 1761, 154161, 43093, 93599, 92646, 102861, 56758,
    2490, 65875, 77347, 28960, 56869, 102925, 51250, 166199, 56598, 42303, 11372, 102935, 156564,
    318888, 176824, 340901, 92918, 57221, 92937, 103570, 206436, 92966, 92979, 76995, 93011,
    13252, 247506, 78278, 145003, 152130, 58142, 77528, 232633, 12625, 156174, 92330, 115169,
    42461, 51922, 93756, 93116, 147937, 133758, 148264, 4533, 202622, 39509, 54112, 93221, 166382,
    138660, 93964, 262340, 77625, 82659, 77657, 38091, 173917, 175608, 309720, 14875, 25783,
    82686, 93254, 94006, 156443, 77680, 123239, 93347, 29342, 93404, 66399, 115583, 58604, 185819,
    94080, 94101, 30558, 94133, 93549, 92659, 77295, 117970, 78115, 260801, 103858, 92838, 92870,
    131986, 77462, 90106, 119144, 136257, 94150, 136733, 203246, 112564, 128231, 93046, 58097,
    128254, 114490, 153791, 57308, 115146, 94172, 83871, 93087, 94186, 243585, 289271, 93782,
    156203, 93807, 93196, 3778, 87084, 87533, 258799, 211343, 279769, 87545, 67881, 93882, 138244,
    94215, 91106, 210875, 202537, 25720, 105534, 3970, 87338, 270215, 34030, 90334, 28653, 123122,
    93267, 263448, 226957, 215947, 93369, 93379, 4231, 138330, 122830, 94067, 174007, 138843,
    93481, 188845, 195426, 240382, 159133, 114505, 135236, 131408, 58844, 211075, 93824, 202672,
    24593, 48761, 68602, 37425, 67945, 93888, 106260, 93977, 323614, 177633, 94016, 175827, 77739,
    94229, 130573, 58646, 283162, 156679, 160747, 32616, 94243, 222638, 156827, 253521, 352497,
    148417, 139118, 294046, 211108, 341038, 94358, 265819, 274896, 94399, 233064, 181928, 192571,
    345745, 334734, 203986, 333406, 94428, 78930, 241769, 216325, 94476, 222715, 103047, 333762,
    37747]
private theorem eq20c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1)
  c20c0 = m20c0 := by decide +kernel
private noncomputable def c20c450 : List Nat :=
  [5012, 69477, 340260, 233162, 101921, 113118, 216430, 358621, 315223, 328781, 267924, 225954,
    186541, 275419, 94656, 363725, 94677, 149234, 167618, 94719, 94748, 70508, 157138, 157153,
    178600, 70584, 26160, 309844, 247792, 70623, 94828, 94844, 302216, 178632, 94880, 149490,
    311854, 94902, 313920, 17168, 149556, 94940, 94954, 94970, 298139, 345027, 244715, 79270,
    298218, 95155, 233571, 270475, 59504, 259387, 249802, 271597, 95273, 95285, 71315, 95299,
    95322, 189481, 337054, 349985, 59661, 99291, 44968, 294233, 95338, 357775, 212510, 95347,
    95375, 283287, 344406, 268311, 210407, 359532, 361368, 353889, 95475, 327767, 95498, 306600,
    72021, 87989, 95609, 95626, 280607, 95647, 225444, 323123, 157920, 95676, 86132, 245019,
    332155, 72238, 95685, 140705, 95772, 266524, 95779, 235282, 124338, 88814, 259713, 158087,
    95827, 302865, 230237, 268580, 95859, 95898, 298567, 95926, 95942, 217802, 182509, 217816,
    362802, 95983, 7790, 72531, 95999, 60287, 200494, 79516, 72601, 252007, 96079, 191474, 96140,
    136385, 275140, 72780, 289864, 96236, 310156, 96255, 141085, 79596, 248274, 96288, 83020,
    245505, 96310, 179457, 273962, 96351, 96380, 362942, 96426, 60788, 60895, 354497, 96463,
    125103, 338893, 319655, 125131, 295896, 61061, 96544, 96569, 354521, 8171, 353813, 306760,
    316551, 96618, 317197, 8241, 283818, 286219, 199091, 355778, 96655, 8300, 96668, 363734,
    96678, 96726, 96761, 96771, 125262, 96803, 19288, 280840, 254916, 96876, 96892, 96908, 168962,
    97007, 97008, 187649, 218317, 97040, 319713, 289197, 151010, 97212, 97244, 73584, 73612,
    97264, 160413, 97292, 350856, 54335, 73682, 305964, 141814, 255203, 97356, 47372, 134797,
    97388, 317928, 97434, 187894, 224996, 293796, 300170, 97477, 362176, 20311, 274990, 358993,
    107820, 97497, 62120, 199288, 117124, 208723, 250632, 199313, 126168, 231351, 79968, 299119,
    188061, 240963, 62291, 307055, 359172, 296183, 108167, 142049, 262885, 286530, 202026, 97663,
    97667, 213355, 97717, 239871, 97734, 250903, 20888, 97784, 199521, 108375, 74358, 324119,
    62625, 324305, 262913, 97872, 47773, 97945, 88234, 322743, 255752, 97978, 74979, 98005,
    286699, 98026, 313327, 98032, 293548, 169691, 195067, 338575, 98089, 312621, 98102, 175250,
    98156, 88834, 62774, 361381, 262973, 62881, 256072, 356132, 209025, 98268, 221354, 142903,
    98277, 40763, 360884, 136871, 126884, 142971, 111046, 176257, 22159, 343698, 98351, 75332,
    98355, 281485, 63066]
private theorem eq20c450 : m20c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1)
  c20c450 = m20 := by decide +kernel
private theorem eq20 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1) (c20c0
  ++ c20c450) = m20 := (fastChain eq20c0 eq20c450)
private noncomputable def c21 : List Nat :=
  [75388, 75404, 54794, 35268, 63091, 82035, 27453, 9099, 9117, 67, 251505, 37273, 81, 75457,
    63126, 127019, 22338, 34181, 9149, 63142, 134807, 50730, 40328, 82070, 202227, 63254, 75654,
    31020, 111534, 102525, 63161, 50229, 9184, 31439, 64527, 75701, 98432, 188631, 318455, 63462,
    131664, 80758, 203528, 63232, 86773, 37320, 214963, 63216, 265800, 214811, 188689, 28765,
    34910, 63212, 100643, 49486, 55070, 38708, 64496, 76630, 111506, 129867, 83102, 56211, 55950,
    98543, 104414, 197677, 41229, 82150, 28112, 120532, 77193, 88924, 82367, 109970, 76399,
    102216, 120242, 84054, 80415, 114343, 41323, 214371, 51031, 170532, 137678, 65226, 197827,
    56982, 24030, 65493, 11277, 11863, 58688, 81593, 1117, 63910, 28052, 64693, 10254, 857,
    275752, 303597, 154080, 80610, 111166, 89628, 98789, 65638, 98681, 66570, 25255, 28996,
    103541, 2624, 102897, 232030, 173485, 234994, 66694, 66097, 241340, 130525, 43280, 68511,
    87632, 166973, 249149, 98762, 78729, 325504, 220395, 104956, 51113, 81087, 83645, 161589,
    98803, 65663, 215268, 98671, 81193, 98555, 82585, 83679, 65797, 287112, 87428, 81283, 152996,
    152779, 98878, 81402, 66735, 13388, 3630, 236910, 34581, 148001, 87273, 93996, 316408, 13821,
    211693, 173597, 89030, 87653, 170837, 290990, 87347, 122797, 43736, 224391, 81577, 3119,
    29396, 33820, 68949, 329331, 68994, 183917, 161884, 119624, 115797, 334667, 335551, 107054,
    205752, 361147, 272603, 208088, 87888, 116805, 110661, 247758, 81706, 189340, 353385, 99212,
    291447, 208236, 99260, 117062, 308704, 99340, 99391, 335278, 79397, 136837, 268920, 234037,
    315713, 338340, 61049, 331073, 275585, 248420, 141681, 287154, 169220, 61679, 296051, 261169,
    153089, 61921, 354187, 205311, 99437, 199404, 74128, 99462, 110878, 21780, 102150, 360030,
    299368, 269918]
private theorem eq21 : m20 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (4, -1, 3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [82029, 22311, 37306, 75477, 34173, 52718, 37833, 75450, 52897, 52554, 29895, 34213, 27755,
    28017, 164290, 63450, 101423, 144745, 22548, 82127, 27931, 127112, 63408, 50847, 76447, 64192,
    56044, 10093, 50297, 190033, 86987, 65248, 68227, 243394, 207315, 3124, 68899, 55224, 91604,
    100833, 100933, 88945, 65066, 265357, 91980, 232621, 112162, 306194, 14411, 58244, 36323,
    156419, 51640, 207338, 291332, 44791, 184014, 339364, 70927, 292465, 81996, 73899, 210726]
private theorem eq22 : m21 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, -1, 7) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [37306, 22311, 37833, 52897, 80350, 54975, 99546, 27742, 80237, 375, 101423, 164290, 158903,
    82127, 101407, 99605, 232606, 99642, 50847, 56143, 82496, 29870, 103498, 84078, 102528, 83555,
    190033, 111988, 104301, 76849, 98629, 86987, 165284, 166039, 38967, 65615, 3124, 100837,
    100933, 224306, 56161, 136897, 76831, 56069, 76147, 100303, 171106, 91980, 112162, 132311,
    15256, 77519, 181728, 163586, 101710, 211026, 66826, 143213, 36323, 58310, 77633, 51640,
    52128, 207338, 68909, 327268, 59212, 252146, 134548, 158776, 210726]
private theorem eq23 : m21 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, -3, 5) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [82029, 22311, 37306, 52718, 37833, 75450, 29895, 34213, 63450, 82127, 100764, 22556, 55224,
    83555, 64297, 27931, 99642, 63408, 27797, 76447, 64200, 918, 50297, 190033, 76147, 82251,
    86921, 98629, 86987, 65248, 65273, 38967, 278839, 68227, 3124, 68909, 127684, 88945, 65066,
    100303, 91980, 147113, 306194, 211026, 58244, 110141, 156419, 172749, 176733, 210243, 291332,
    82828, 100179, 339364, 59212, 328939, 60650, 73007, 158776, 81996, 73899, 74214]
private theorem eq24 : m21 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, -1, 5) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [37306, 37833, 34173, 52718, 80350, 52901, 22808, 54975, 80237, 99546, 27931, 375, 101423,
    158903, 144745, 232606, 34213, 164290, 55224, 82127, 76447, 247038, 63408, 22548, 37212,
    50847, 103498, 84078, 64192, 56044, 89581, 10093, 83555, 50297, 190033, 135010, 163586,
    113905, 68909, 100837, 100933, 224306, 171006, 56161, 56069, 76147, 86987, 100303, 91980,
    76588, 243771, 38967, 188803, 112162, 132311, 78247, 77519, 306194, 101710, 36323, 81445,
    58310, 77633, 51640, 207338, 291332, 100521, 44791, 184014, 252146, 305686, 88080, 158776,
    81996, 210726]
private theorem eq25 : m21 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, -3, 7) (0, 1, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [9066]
private theorem eq26 : m20 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (4, -3, 1) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [75388, 75404, 9117, 27453, 22311, 127019, 22338, 22357, 153148, 91399, 50730, 134807, 63189,
    248679, 127128, 91472, 29895, 31033, 75654, 31020, 31575, 111534, 102517, 206048, 29870,
    63250, 63274, 63408, 55097, 163067, 220, 35301, 75701, 34891, 510, 100643, 155136, 129867,
    86773, 158903, 9198, 55062, 9501, 37320, 64527, 55241, 101407, 91604, 100764, 76831, 76147,
    56143, 56159, 82150, 77168, 76399, 857, 83555, 197677, 82496, 102528, 918, 221464, 31645,
    82245, 83102, 63875, 252664, 37889, 89336, 185165, 51031, 155249, 41323, 136897, 37618,
    175410, 99642, 55727, 64701, 243060, 23346, 1275, 64175, 102216, 134917, 28052, 22887, 77193,
    27742, 98588, 100953, 109970, 30330, 64816, 102585, 76878, 65226, 38967, 213789, 77494, 58762,
    147828, 102981, 102716, 93243, 230727, 290990, 98766, 78729, 57522, 136661, 160697, 68909,
    1117, 76773, 28416, 86871, 241195, 104541, 154080, 170532, 98629, 89927, 89628, 65638, 137678,
    318952, 102834, 165284, 210056, 100303, 261476, 290820, 303266, 170452, 82614, 92798, 56982,
    24030, 57107, 258608, 118049, 121154, 234994, 223639, 296631, 132311, 102698, 102963, 184168,
    57239, 147390, 181728, 257612, 15326, 211026, 39446, 176939, 203709, 175620, 84332, 170837,
    66335, 106734, 132594, 77786, 68362, 15515, 68873, 68410, 3124, 89889, 82472, 59142, 347645,
    48946, 103017, 104961, 51058, 241170, 56069, 101127, 161589, 261616, 100274, 65663, 266048,
    65280, 152036, 258423, 84135, 120958, 83679, 65797, 102639, 197937, 57776, 2624, 188941,
    151977, 293849, 130324, 24452, 29069, 78234, 242116, 13150, 102956, 122033, 15256, 93675,
    198202, 57292, 186183, 130525, 203145, 66826, 104027, 216152, 192330, 236910, 13432, 99779,
    58310, 87273, 58387, 316408, 211625, 192076, 57539, 103001, 278872, 68949, 159721, 90458,
    68998, 161884, 69112, 110359, 192535, 258969, 69178, 183928, 321852, 238482, 163724, 78883,
    207664, 207703, 279884, 87712, 347408, 189198, 251873, 205752, 323433, 210940, 32685, 116074,
    237389, 349364, 103066, 319421, 87888, 295390, 293719, 227786, 282811, 99199, 313432, 162046,
    103077, 59158, 103130, 59212, 184798, 317663, 244935, 342867, 268514, 341969, 314081, 45954,
    18289, 32972, 96012, 179425, 60764, 294360, 61030, 8026, 8039, 154887, 103270, 231868, 331073,
    79750, 232307, 353954, 248420, 255092, 290575, 340858, 184111, 262870, 155441, 180199, 304659,
    103305, 99433, 330103, 255265, 282736, 103328, 196688, 288576, 205479, 110878, 21780, 80074,
    360030, 319930, 357314, 219342, 195218, 63086]
private theorem eq27 : m20 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (4, -1, 1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private noncomputable def c28 : List Nat :=
  [20, 35268, 67, 9149, 81, 75457, 34181, 37273, 63142, 82035, 9099, 63126, 9314, 22556, 82070,
    52718, 200153, 40328, 131347, 63450, 188631, 63212, 37977, 63161, 80758, 88924, 275752, 63462,
    599, 27545, 203528, 28112, 63910, 51113, 98543, 111988, 65248, 63091, 63216, 63232, 131664,
    55950, 76447, 81087, 88945, 111166, 65273, 103541, 247377, 155593, 11277, 278839, 78316,
    68227, 87664, 68390, 81593, 27797, 80415, 103455, 265800, 120532, 56211, 55619, 119728, 64496,
    188689, 104414, 160605, 170423, 98789, 65743, 98555, 65788, 121415, 102897, 11863, 43280,
    68511, 3630, 87632, 211693, 173597, 81577, 3119, 33820, 361147, 208088, 291332, 100501,
    353385, 297579, 90721, 81765, 72515, 79494, 60650, 96402, 315757, 61049, 275585, 20036,
    141681, 287154, 169220, 47316, 347338, 317944, 61945, 354187, 99462, 102150, 299368]
private theorem eq28 : m27 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, -1, 3) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [9058]
private theorem eq29 : m27 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, -3, 1) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [9058]
private theorem eq30 : m27 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, -1, 1) (0, 1, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22276, 50202, 35268, 52897, 67, 82035, 80350, 63091, 102357, 81, 9149, 127239, 63399, 37273,
    54975, 82070, 251505, 63126, 98432, 86824, 63161, 75745, 275752, 80237, 50229, 318455, 599,
    80758, 103919, 230640, 22505, 164290, 31191, 27545, 200153, 172732, 111067, 100933, 89315,
    64746, 99605, 144696, 9384, 40328, 103498, 28112, 98543, 56161, 28765, 80610, 121415, 11863,
    251752, 58688, 77519, 81001, 63216, 63232, 100833, 131664, 56211, 104956, 160939, 152021,
    266917, 104414, 111988, 41141, 101446, 238286, 98803, 105001, 66472, 134216, 98555, 171106,
    68495, 25255, 103541, 122052, 115045, 58075, 115103, 111201, 230051, 43280, 153331, 3630,
    148001, 87632, 221501, 13821, 211693, 43736, 329331, 208088, 322168, 110661, 247758, 99212,
    291447, 208236, 117062, 96402, 323833, 275585, 191012, 141681, 246157, 102150, 299368, 269918]
private theorem eq31 : m27 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, -3, 3) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [75394, 54794, 22276, 82035, 27453, 52901, 9117, 67, 63126, 37306, 81, 127019, 22338, 9149,
    80350, 34206, 144238, 82070, 80237, 134807, 30977, 129403, 9184, 31020, 40328, 202231, 219421,
    251505, 54975, 22779, 111534, 99546, 100643, 63232, 22948, 50231, 232, 31191, 50847, 63161,
    86773, 188631, 230664, 55167, 23222, 214811, 98432, 164290, 158903, 214971, 104956, 129867,
    9501, 75919, 75745, 33850, 318455, 49497, 82150, 37320, 37212, 225853, 49486, 55070, 63399,
    100933, 28112, 84054, 55950, 101407, 101423, 64527, 197677, 100899, 275752, 172816, 83102,
    64280, 80813, 64746, 99605, 230640, 191335, 41229, 170207, 31693, 76773, 160939, 109715,
    99619, 86871, 111988, 76147, 120220, 214371, 247038, 54594, 82245, 102216, 231053, 154012,
    76588, 103541, 186135, 234994, 224306, 100809, 89315, 56211, 40450, 100953, 84078, 88924,
    98543, 76831, 109970, 28765, 76399, 83555, 211764, 51031, 65040, 65146, 105001, 65226, 101164,
    12189, 91980, 66570, 161624, 38967, 181512, 64995, 101584, 11863, 251752, 175698, 57948,
    100837, 1117, 134590, 28729, 55727, 10254, 114343, 100826, 41323, 136897, 83538, 64399, 80610,
    89628, 65638, 65663, 165284, 166039, 134216, 271117, 171106, 83679, 164936, 170701, 28996,
    64951, 232030, 165457, 132311, 226823, 77519, 163586, 36323, 276396, 165665, 77633, 93996,
    175620, 339816, 106631, 90340, 118481, 160589, 103498, 136201, 80742, 50287, 241195, 56161,
    56069, 98501, 100303, 81193, 232964, 287112, 197941, 30107, 98716, 101212, 114240, 112162,
    138036, 128183, 115045, 153486, 189019, 163576, 101253, 240836, 115103, 98878, 101710, 39446,
    13388, 104027, 153331, 3630, 148001, 43838, 101318, 91098, 119199, 93867, 67860, 203439,
    101802, 243650, 105505, 122599, 87632, 201474, 13821, 211693, 89030, 156420, 290990, 81001,
    211625, 43736, 57522, 118950, 81593, 29384, 203463, 68909, 207541, 329331, 222642, 327596,
    183928, 207692, 207703, 285422, 94482, 69462, 99121, 275949, 208090, 87888, 70355, 99212,
    208236, 116915, 99843, 117062, 59158, 17217, 59248, 186861, 264082, 35103, 271523, 261652,
    276754, 273673, 357845, 95757, 60431, 72792, 234037, 7877, 8114, 8205, 282619, 154943, 323877,
    61310, 202358, 275585, 282867, 88080, 152699, 61551, 321157, 134548, 293762, 296055, 158776,
    155441, 61921, 354187, 180209, 103305, 246157, 308373, 196688, 102088, 281307, 194999, 102150,
    102327, 47965, 269875, 133530, 299368, 269918]
private theorem eq32 : m20 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (4, -3, 3) (0, 1, 1) c32 =
  m32 := by decide +kernel
private noncomputable def c33 : List Nat :=
  [50684, 37273, 63091, 9099, 35268, 22808, 102201, 37833, 75457, 34181, 31439, 27931, 33639,
    75701, 229979, 82127, 63216, 109568, 54384, 265800, 188689, 303387, 272834, 65615, 87458,
    27939, 75654, 375, 120242, 38708, 120532, 28052, 65797, 247540, 68511, 63910, 77193, 76630,
    10093, 34910, 146762, 170532, 86987, 137678, 82585, 56858, 87428, 12653, 145890, 102252,
    165576, 3966, 316408, 207338, 113905, 183917, 107054, 184014, 315713, 338340, 312451, 125313,
    141681, 81988]
private theorem eq33 : m32 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, -5, 7) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat := [9066]
private theorem eq34 : m32 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, -7, 5) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [75388, 50202, 63091, 9099, 37273, 102357, 33639, 75701, 170128, 270203, 35268, 50730, 9384,
    99642, 56143, 91604, 303387, 262155, 65615, 172732, 55097, 265800, 38708, 34464, 34910, 51246,
    102457, 68511, 63216, 235931, 27952, 63910, 28052, 77193, 104961, 170532, 219757, 161589,
    137678, 65797, 56858, 2624, 56982, 24452, 284180, 211026, 66826, 143213, 170837, 98762,
    113905, 325504, 161884, 328545, 205752, 361147, 349624, 315713, 102489]
private theorem eq35 : m32 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, -5, 5) (0, 1, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat := [9066]
private theorem eq36 : m32 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (8, -7, 7) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,7,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,5,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,7,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,5,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (4,0,4) (4,3,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,3,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,1,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,3,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,1,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (4,0,4) (4,1,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 19 29 dirs19 dirs29 (4,0,4) (4,3,1) (0,1,1) R08.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done14 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,3,7) (0,1,1) R08.union m13 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,1,5) (0,1,1) R08.union m13 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,3,5) (0,1,1) R08.union m13 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done17 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,1,7) (0,1,1) R08.union m13 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done13 : Certified 19 29 dirs19 dirs29 (4,0,4) (4,1,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done1 : Certified 19 29 dirs19 dirs29 (4,0,4) (2,1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done13
private theorem done18 : Certified 19 29 dirs19 dirs29 (4,0,4) (2,-1,-1) (0,1,1) R08.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (4,0,4) (2,1,-1) (0,1,1) R08.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done22 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,-1,7) (0,1,1) R08.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,-3,5) (0,1,1) R08.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,-1,5) (0,1,1) R08.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,-3,7) (0,1,1) R08.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 29 dirs19 dirs29 (4,0,4) (4,-1,3) (0,1,1) R08.union m20 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done26 : Certified 19 29 dirs19 dirs29 (4,0,4) (4,-3,1) (0,1,1) R08.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done28 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,-1,3) (0,1,1) R08.union m27 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,-3,1) (0,1,1) R08.union m27 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,-1,1) (0,1,1) R08.union m27 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,-3,3) (0,1,1) R08.union m27 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done27 : Certified 19 29 dirs19 dirs29 (4,0,4) (4,-1,1) (0,1,1) R08.union m20 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done30 done31
private theorem done33 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,-5,7) (0,1,1) R08.union m32 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,-7,5) (0,1,1) R08.union m32 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,-5,5) (0,1,1) R08.union m32 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (4,0,4) (8,-7,7) (0,1,1) R08.union m32 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done32 : Certified 19 29 dirs19 dirs29 (4,0,4) (4,-3,3) (0,1,1) R08.union m20 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq32 done33 done34
    done35 done36
private theorem done20 : Certified 19 29 dirs19 dirs29 (4,0,4) (2,-1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done26
    done27 done32
private theorem done0 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,0,0) (0,1,1) R08.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done20

theorem complete : Certified 19 29 dirs19 dirs29 (4,0,4) (1,0,0) (0,1,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo6.R08.PosX
