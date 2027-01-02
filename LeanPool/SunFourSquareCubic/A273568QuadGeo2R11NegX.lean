/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R11Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R11.NegX
/-- Packed bitset 0 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask0 : Nat := sunMask% [
  "f0604ffcfccef0e80ff05204f0ca88fffffff24100g19/05188ff7262fffffff84000f2ef10f2fa22faf2f",
  "2f44f4488a8cf012f0f8a888f40100f00980fffffff13391g19/8011ffa2322f44554f8a000f429f0f41f8",
  "1f2af26fd44f4ff5755fc5444644cc4f54544444cc64ffffff464546g18/4455cd667f66ffffffcf44444f",
  "cf4fccfccf6ef6e6ffffff802441800f52ffffffff1440808c44ffffff821d40g18/8015caa236fad44544",
  "880470a2cf40f0fc40aaf66fc44ff4faaaffabaeafaaaaafeefeeg14/babag19/aabbffaabaaffeefefeaa",
  "aafffffffeffaaffbfbbfeeefef83204495040e818804ffffff818804ffffff8f898cg18/81118cffffffc",
  "545449f001c939f15e1f80dabf226c54ff4ffffff482f83cf8889481f83488809ffffffce018g19/481189",
  "6a32234c4d45e8000f5e8f09c8f889ffffffcf4f5544644444444e55dd554454455fdd5fffffff464544g1",
  "8/6677ee6f7666555555ccf44456cf4445fc4c6ef766c44ff44f6446575557ffffff445f444fcc44ffffff",
  "464546g18/44f5cc6f7667444544dd555546ff4d44fc446ef66fc44f55757d5571ff13f19f15757d7f3199",
  "13fffffff31911g26/bb33755d55b91d1133ff3371f9113bfb33f77f7f006840104c1f88cf884058008fc8",
  "f8ffffff824900g18/0059c8227a62ffffff8848000fcf4044fc44aaffaac44f44406ff4446ff640eff040",
  "5ff060cff2ffffff42cff0g19/0fff8f37ff3f44ff4c86ff042dff051fff17afff2c54ff422f66f02f62f0",
  "6fa4f42fa0f02fe0fffffff02f30g19/0fff8f2ff22f5ff75f8af60f13ff1f42fb0f3af22fc7ff4f17ff51",
  "37b7331599515f91111ff931ffffff37b7f7g24/37b333ffdd559db111179f1155ff557ff7f7d5df5501a2",
  "f1008602f88a8f48920088fa88ffffff028300g18/00938affffff44c74688820022af22f0fa022af222cc",
  "ffcc733373f22662f2aa22623262g12/22f322g18/223faa223222f66776bb333322af2262ffb22af233e6",
  "6ff63920e0580422188820f898a8188820g30/1811a83a3222fffffff900a11e8fb059f9313af22fdc4f64",
  "08f04308241208a82248b102g14/2102g18/0831ca2b32224c65cf8820070faf024cfa022af22fcc6ff622",
  "22e2222622f3bbf362322233bb33ffffff222332g18/6677ee333333f66766aa2f2232afa263fa222af22f",
  "e67f6610f4f0888cfa0089f05195f1c888f8ffffff0201f0g18/0811ff2233f24c45f4c800f0128ff142f9",
  "f02bf2f2c44ff682f458ffffff828890ea10f8fa8898ffffff82f158g18/821198a2b232c645548e00f08a",
  "8f98e3f890faf233ffffffafafea0f06f20fca884f12000f8ef0ffffff0f4320g18/0f1388ffffffff4746",
  "8f02004fcf444ffe012ff222cf4f4fdcecfccfccffffffffdfdcfcccccfcffffffeeeffeg18/ccddffeffe",
  "fecccdfcceccfcfecffcffffffeefefedfdffd3a22623f37f322aa2662326222aaf2ffffff232322g18/22",
  "33baffffff66f766fa2222aaaffaf2faf2ffffffe66f6e"]

/-- Packed bitset 1 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask1 : Nat := sunMask% [
  "f0604ffcfccef0e80ff05204f0ca00fffffff24100g19/05188ff7222fffffff84000f2ef10f2fa22faf2f",
  "2f44f4488a8cf012f0f8a888f40100f00980fffffff13311g19/0011ff22322f44554f8a000f029f0f41f8",
  "1f2af26fd44f4ff5755f45444644cc4f54544444cc64ffffff464546g18/4455cd667f66ffffffcf44444f",
  "cf4fccfccf6ef666ffffff802441800f52ffffffff1440808c44ffffff821540g18/8015caa236f2d44544",
  "880470a28f40f0fc40aaf66fc44ff4faaaffabaeafaaaaafeefeeg14/babag19/aabbffaabaaffeefefaaa",
  "aafffffffeffaaffbfbbfeeefef832044910406818804ffffff818804ffffff8f898cg18/81118cffffffc",
  "545449f0014939f15e1f805abf226c54ff4ffffff482f03cf8889481f03488801ffffff4a010g19/481189",
  "6a32234c4545e8000f5a8f01c8f889ffffffcf4f5544644444444655dd554454455fdd5fffffff464544g1",
  "8/6677ee6f7666555555ccf44456cf4445fc446ef766c44ff44f6446575557ffffff445f444fcc44ffffff",
  "464546g18/44f5cc6f7667444544dd555546ff4544fc446ef66fc44f55757d5531ff13f19f15757d7f3199",
  "13fffffff31911g26/3b33755d55b9191133ff3371f9113bfb33f77f7f006840104c1f88cf884058008fc8",
  "f8ffffff024900g18/005988227a62ffffff8848000fcf4044fc44aaffaac44f44406ff4446ff640eff040",
  "5ff060cff2ffffff424ff0g19/0fff8f37ff3f44ff4c86ff042dff051fff17afff2c54ff422f26f02f62f0",
  "2fa0f42f20f02fa0fffffff02f30g19/0fff8f2ff22f5ff75f8af20f13ff1f42fb0f3af22fc7ff4f17ff51",
  "37b7331599115f91111ff931ffffff37b3f7g24/37b333ffd5559db111179f1155ff557ff7f7d5df5501a2",
  "f1008602f88a8f40920088fa88ffffff028300g18/00938affffff44c74688820022af22f0fa022af222cc",
  "ffcc333373f22622f2aa22623222g12/22f322g18/223faa223222f66776bb333322af2262ff322af233e6",
  "6ff6392060180422188820f898a8188820g30/1811a83a3222fffffff900211a8f3059f9313af22fdc4f64",
  "08f04308241208a822483102g14/2102g18/08318a2b32224c654f8820070faf0248fa022af22fcc6ff622",
  "2262222622f3bbf362322233bb33ffffff222332g18/6677ee333333f66766aa2f2232af2263fa222af22f",
  "e67f6610f0f0888cfa0089f05111f18888f8ffffff0201f0g18/0011ff2233f24445f48800f0128ff142f9",
  "f02bf2f2c44ff682f050ffffff828810e210f0fa8898ffffff82f110g18/821198a23232c645548a00f08a",
  "8f98e3f810faf233ffffffafafea0f06f20f8a004f12000f8af0ffffff0f0320g18/0f1388ffffffff4746",
  "8f02004fcf444ffa012ff222cf4f4fdcecfccfccffffffffdfdcfcccccfcffffffeeeffeg18/ccddffeffe",
  "fecccdfcceccfcfecffcffffffeefefedfdffd3222623f37f322aa2662322222aaf2ffffff232322g18/22",
  "33baffffff66f766fa2222aaaffaf2faf2ffffffe66f66"]

/-- Packed bitset 2 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask2 : Nat := sunMask% [
  "f7ff7ffdffdffefefffffffffddffdg35/cg19/efffff6ff6ffefef7ffffceffffff3fff9ffffeffffffff",
  "efffeg38/3fbaf6fffcfebffef73ff9fffffff7ffffffdffcff5ff5ff5ff57dddfdffffffffdddfdg37/7f",
  "f77g10/dg13/7ff7f7g10/51ffff57g16/eeg34/eaff77ffff45fffffffaffffdfffffc5ffffffff4ff6ff",
  "ffffbbffbfffbaag50/afeaffffffffbg10/efffbffbfbffffefef93ffd5ddffdf89d8cdffffff999fbdg4",
  "2/dd45c4dfffded3ffdff7ffffbbfafeg12/59ffbfcfbf8fffffffe8ffag35/9fef7f2fcdefcfebffcf5ff",
  "f9g13/dg222/dffdffffffff9dfffffffffb9d9g41/bbbffddfffbffdffbg32/bg54/ef3ff6g12/effff7f",
  "77ff67bbffefffff677ffff55ffff7cffffcffffffffeg38/8fffff7ffcff4cfffff7ffff05ffff17fffff",
  "dfcffff3ff7ff7ff3ffffefffffffffaffag35/8ffffa2fffff7ffafffff3ff1ff7ff0ffbfafff7g10/bff",
  "ffb9d9bffffffff9ffbg40/bbffffdfdddffffbffffffdg22/dg58/efffffff5ffff6ffffef77ff76fffff",
  "7ffff76ddfffeg108/bbfffb59ff3b99f9bdffffff988bbag36/bb322afffffffbffeb7fffff5bfffbffff",
  "ffddcfefffff73ffff13ffffeeg46/ceff32ffff77ffffffcfffff3afffffbfff26g116/5fff9fffffffef",
  "ffeffffffffeg40/6fffa5fdffcdefffeffffff57fff9bffffaf7ffff93fffdffffff8efffcfffffffafdf",
  "8g35/9bafefafef7f4defffafffffff3fff9fbg10/bffffb7ffff7bffbbfffffffefeg37/ag19/6ffff6ef",
  "ffffffffeaefef7fddfffdg20/cdfcg42/cfeffcdffffffefffdfffffffffefedfdfff3fff733ffff3bfbb",
  "bfffffffbbfbfbg42/7fff77fffffbg19/77f7f"]

/-- Packed bitset 3 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask3 : Nat := sunMask% [
  "g13/eg11/dfffdg35/dg31/efeffffffeeg88/bg249/bfag77/bfffffffffeg15/99g10/99ffbg55/dg47/",
  "eeffeg319/bffdg177/bffeg24/cg47/dg23/dg12/dfeg31/ag35/bg29/bffbfeg21/dbg195/dffffeg120",
  "/99fffdffffff99g65/bg327/dg24/eefffeg102/bfffbfffffffeg39/bg35/eeefeg30/dfcg59/dffffff",
  "fffeg116/"]

/-- Packed bitset 4 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask4 : Nat := sunMask% [
  "g15/efffffffffdfffdg35/dg19/efffff6ff6ffefef7ffffeeg15/eg12/eg55/77g10/7ffffffdffeg100",
  "/7f7g35/eg64/edffffffff7g18/abg77/bfffffffffefeg16/dg10/dffdg54/d7g34/dfffeffffffff8ff",
  "eg55/dg17/dg417/7f77ff67bbffefffff67g12/cg13/eg38/dg18/7ffff55ffff57fffffdfcg18/efffff",
  "ffffag38/bg20/3ff3ff7ff3ffbfafff7g196/77ff76fffff7ffff76ddfffeg123/bbfffffffffbg63/7bg",
  "32/eg71/befffffffff7g133/effffffffeg63/77ffffbffffef7g16/8ffffefffffffbfffeg61/bfffffb",
  "g22/bfffbfffffffffeg37/bg19/6ffff6efffffffffeeefef7g27/cffdg59/dfffffffffefeg110/7f7f"]

/-- Packed bitset 5 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask5 : Nat := sunMask% [
  "g15/efffffffffdfffdg55/efffffefffffefeffffffceg15/eg12/eg38/bg17/bff9g14/dffcg13/dg13/",
  "dffdg107/eg58/dffffffdffffffffeg18/eag50/ag36/eg15/dg13/dg55/dfdfffdg368/bg56/dffbg89/",
  "bg29/bffeg24/dffffffffeg62/cg14/cg18/efffffffffaffag50/bfffffbffbffffffffbfeg205/eg12/",
  "ddfffeg124/bfffffffffbg52/bg11/bg104/bg153/eg93/effffefffffffafffeg36/bafffeg19/bfffff",
  "bg22/bfffbfffffffffeg57/effffeg10/eeefeg29/cffcg59/dfffffffffefedfdg111/"]

/-- Packed bitset 6 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask6 : Nat := sunMask% [
  "g15/efffffffffdfffdg61/effeffefeffffffeeg15/eg295/dg27/aag77/bffbfbffffefeg16/dg13/dg4",
  "8/dfffffdg35/cfffeffffffffeffeg43/cdffefffffffdg17/dg423/efbbffeg19/cffffcffffffffeg51",
  "/dg11/dffffdffffffdfeg18/eg12/bg65/affffag20/dg70/bffffffdg89/dg29/dffffeg123/bfffffff",
  "ffbg57/bfffffffbfffbg28/eg71/bffffffbfffeg133/effffffffeg45/dg17/dffff9bffffag126/bfff",
  "bfffffffffeg57/efffffefffffffffeaefeg29/effcg42/cg26/eg23/bbffffffffbg82/"]

/-- Packed bitset 7 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask7 : Nat := sunMask% [
  "g19/d77f5fcffeffffffff7557g20/455fcfff6fefffffffcfffff6ef74f6ff66fef6f6fcfffeg12/8ffff",
  "f5931fff0g10/933dg20/8211ffaaf3ff44ffff8fffff57dfff4ff9ff3af3ffdc5g22/dfdf5f5fff5fffff",
  "fffd7g21/5d5fff7g15/7ffdg12/7f7g26/3ff5faff65ffffffff1f7g20/99feffaffffff4ffff8ff77ffc",
  "fedfcffedfaffeffe6ff7g16/bg21/bg21/eeffffaafaffffffffeag10/effaaffbfbffeeeg19/eg12/dff",
  "ffffdfddg32/cdcfffdg11/edfcedeffeeecffffeg12/dfffef7b3ffff8ff6fffffffdfdg21/791fff6aff",
  "ffffcfefe8ff7fdf8feg13/dfdf7g13/5fff755d7df5g12/d7557g19/6677eeeff6ff555fffccfff7decfe",
  "f45fc6c6ef766c44ff6g18/5f7ff5ffff65ffffffdf757g19/4ff5ec7ff7ff4f6fefdfff774fff6d7ffe66",
  "6ff67fcf6f77g16/bdfffdffffffbfffffffff9dbg37/bfffffbfffbg31/8ffffc5f7ff5g12/d37dg20/82",
  "79fc62fbfeffffffcbfff74feff566fff6aafffee6fff6g12/cfffff5ffff5f5fff7ffffffdfdg22/cfffd",
  "f7fffff4cfffccfff766dff55ffff57ffffff5cg15/3fff7ffbfbfffag11/3ff3g19/afffbf2ffaff7ffff",
  "faaff7ff3ff3f66fb3f3ffafff7g21/dffb9fdffffbdffffffffbg40/dg11/dfffdg30/5bb7fff8ffaffff",
  "ffff3f73g19/4897afffffff46dfefdaff7f66ff6ff2fe3f6eff6fccffeg17/36fb37f7g13/3f73g20/23f",
  "aef2f6fef77ffffbff77f7ef66f2ffb6faf677f66ff7g16/bffbbbfffffffeg36/bafafffffffffbffffbe",
  "afbefffffffaffeffeefeeg12/cfff36fff1f7g15/53g19/9ff9fefff2ffcfffff8fff77afffbefffabeef",
  "f67fcffffeg18/7b33f7f3ff37ffffffb3b73g19/6677ee33f3fffe6fffaaff7f32afa6ebfafe2af26fe67",
  "f66g12/0fffff59b5fff8g10/9315g20/4811ff22ffffcc5ffff8fffff29fff73fbffabf3ffc55g15/8fff",
  "f6fbfbfffbfffeffffffd7f5g20/97f1fffffafec6ffff8efff7fffffffbf8fefbfbf7g18/affffe7f33f7",
  "g12/bf773g19/2f33afffffffff6fefafffff6fff666ffe27afffefef6f6g22/dfffffffdg30/eeg10/ccc",
  "fffcefffffecffcffffffeefeffdfdg15/3fff3fff7bg14/bfbf3g19/3f3bffffffff7fffffffff7g10/bg",
  "10/7f7f"]

/-- Packed bitset 8 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask8 : Nat := sunMask% [
  "g25/dg59/efffef6ff6g38/ag41/afbff7eg10/77ffff7g84/7g65/ag41/bffffff6g11/effffeffedg149",
  "/dg42/cdeg15/effcfdg24/dfffeffffffff8ffeg37/eaffffffefefffffffdfag253/bg158/2g18/eff77",
  "6fff7g24/eg54/7g16/66fff55ffff5g37/eg46/7g12/3ff3f66ff3g42/dg150/4g11/67ff7ffffe7g137/",
  "bg49/bafeg15/eafbg31/cg56/6ffdg11/efffbefffeg134/cg53/e7ffffcfdg10/7ffff77g28/8ffffeff",
  "fffffbfffeg39/efeceg17/bfcg26/bg71/6ffff6efffeg193/7g35/"]

/-- Packed bitset 9 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask9 : Nat := sunMask% [
  "g23/5g13/7ff7g20/cfffcfffffefffffffefffff7ff75f6ff66g30/7ffdg14/b7bg21/aebbffffffff74f",
  "fffefffff77dfffeff9g75/dddfff7g18/dg59/bg25/effeffffffeffffeffffffffeffefffdg193/deg15",
  "/efffeg31/7g42/ddfffeeffffffcfefeeff7fffdfeg42/7g48/7g10/7ffffff7g40/5g16/7g22/decffff",
  "ff7fefefffff777fff6g57/bfbg47/bg42/5g36/aff9ffeffbffffffffeffff7effff5effff7g249/dfdg7",
  "1/dg52/3g20/c9g10/edffffeff7ffeff7ffeff3g36/7g16/3g21/bfaef7fefeg10/77fffffff7fff6g78/",
  "bffeg15/efffeg39/dg43/efffeffefffffefffffefffbffffffeg52/7g26/7g14/7ff7g40/7dfdg15/7bg",
  "21/ecddff27g11/efffffe9fff77fbg51/7g22/bffbfffffafeeeffffeefff7fffffffffbfeg30/7ffff7g",
  "16/3g19/afffag11/efefffff6fff667fff37g180/bfbbffffffff7g20/bg14/"]

/-- Packed bitset 10 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask10 : Nat := sunMask% [
  "g19/dfff5fdg65/7ff77g31/9fbg51/6g11/7dg16/ddg28/dg41/7g63/dfeg48/eg11/effffcffedffffff",
  "ffeg93/effebfffffffefeg75/cdcg15/edfcfdffffffcffffeg18/7bfffffcffeg37/eaffffffefeffbff",
  "ffffafeg37/5dfff5g48/55dfffffffffdfdfff55fdfdffffffd5dff7g72/efefefffffff4fff6g13/dfff",
  "77g28/bg59/bg42/7g45/bg16/eff7fffff7g11/7g127/bfffffeg40/affaff7ffffffbfffff3ffffe7fbb",
  "ffffffff7g25/bffffffbg62/dg90/dg13/6ffffe7ffffffffdg178/bbfefffffffffbfffffeefbeg16/eg",
  "70/effcg15/bffffebfffffffcg131/59fffffcg40/a3fffffeg11/2dfff73g10/d5dg24/bg47/afeeeg19",
  "/afeg33/bf7g52/efffffff6fff666fff67ffffffefff6g181/7g35/"]

/-- Packed bitset 11 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask11 : Nat := sunMask% [
  "g38/df7g30/eg13/6ff76f6ff66fefff6g18/ag23/93g28/efffff5cg10/57ffff4ffbff3bfbg75/7g107/",
  "affffffeg11/effdfffffdfag190/ddefffdg11/effeedfffffeg44/dg27/eeffffffcfefffffffffcfeg2",
  "52/dg20/dg45/bg92/bg16/eff7fffff6bg23/eg23/dg30/7fffffccfffdfffff7edffd5fffff7g136/dg7",
  "7/dg52/7g33/dg13/7ffffe7fffff7g74/efefeg19/2fff6fbff77g72/bafag14/beafbffffffffaffeg19",
  "/eg27/bg28/eg14/afffbefffefffffeg44/b3ff3g25/33fbg14/33bfbffbfbff3bfb7g43/9fdg27/6g23/",
  "7ffbffbffbg20/affffeg18/d7g31/efeceffffdg14/cfeg24/bg23/bfff3g43/7fff77g103/eeffdfffff",
  "ffefeg20/bg59/7g35/"]

/-- Packed bitset 12 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask12 : Nat := sunMask% [
  "fffffffdfdfffffefffff77ffdg59/efffffffe6eg10/66fffffff1ffbffff9affffffffa9fag38/2f3g15",
  "/29faff1ff3ffffffff5df6ffffffff555f7dfffff7ffff7fddg40/7fff7g46/77fffffffff777feg43/eg",
  "16/effff4fce5fffffff56ff7ffffffbbffbfbffbbg50/afefffffffffbg10/effabfffffffefeffffffff",
  "fdd557fdffdf7fffffffddg57/d7df7ff5fdffffffffd75ff7ffffff597fffdfffef7bfffff8ag39/eeg11",
  "/bffffdfafeg13/dg11/7555ff7ffff77ffff7g45/7f7g12/5fdfff55fdfdffffffd5dff7g124/357fff7g",
  "46/bf7g13/7ff3ff5f935g19/bffbfbfffaf7bfb37g42/b2fag16/ef6f76ff67fffffff7ff67ffffff5fff",
  "f7ffffff7bfff7fag45/7g12/42fff553fff5ffffffd7fff7ffffffb3f73ffffe6ffbff3ffag40/affafff",
  "ffffffbfffff3ff7fe7fb2fffffffe7g19/bfffffbg47/bg21/dg22/dddfffffffff7ff7g62/77ff6ff7fe",
  "6fffffffddg127/b3fffffbfffaffeg36/bbfefefffffffbfffffeafbe7g13/efefffffff99f537cfff66g",
  "48/eff3fffffffffbffffffffafcdfbaeg126/d9dfff5fffff7bfffffacg40/7g22/73g10/d5g16/afffb6",
  "fbf7fffaafbeg39/6f6g12/eaaffee3fefeg18/3f57f7effeacfff337ffcffeg54/6fdf646ffe65ffffffe",
  "f4f6g217/"]

/-- Packed bitset 13 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask13 : Nat := sunMask% [
  "g25/dg110/eg38/6g17/7fffff5g11/dff7g13/dfffff7ffff7fddg40/7fff7g131/7ffffffff7ff7g67/e",
  "g25/eg26/dg71/d7ff7ffdg357/dg73/dg34/7fff77g43/6g20/7ff7fff7fffffff7ff77g25/eg59/6ffff",
  "f7g38/7ffeg43/eg15/7ff7g14/7g95/dg34/7ff7g62/77ff7ffffeffffffffddg138/effeg39/efeg264/",
  "dg13/eg40/7g23/7g10/d5g16/effffefffffffefffeg39/efeg19/7feg35/777ffeg57/6ffff6g16/7g21",
  "7/"]

/-- Packed bitset 14 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask14 : Nat := sunMask% [
  "g25/dg98/efffffffffdg58/7dg16/ddf6g13/dg12/ddg104/7g67/4ffefffffffffeg93/effeffffffffe",
  "feg15/dg71/dfdffffdg10/dfdg123/7ffff77ffff7g60/dfdfff77g10/d5dff7g125/dg108/7ffff7g62/",
  "ef6f76ff77fffffff7ffe7g193/7ffffe7ffefffffffe7g95/dg34/7ff7g62/77ff6ff7fe7fffffffddg13",
  "8/eg58/efffeg16/eg13/cfffeg71/effdffeg133/5fffff7fffffffcg63/77g10/d5g16/effff6fff7fff",
  "feg57/eefffef7fefeg24/effffefff7f7ffeg57/6fff666ffe67ffffffef6f6g217/"]

/-- Packed bitset 15 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask15 : Nat := sunMask% [
  "g25/dg167/6g17/5ff7ffffffff75fffffffff7ffffffddg91/7g11/7g68/dfff7g105/eg237/75fffffff",
  "f7g66/dg18/5dff7g124/777g69/7ffffff7g28/ef7g69/7ff7fff7fffffff7fff7g115/7g77/7g17/7g95",
  "/dg22/dfdfffffffff7ff7g71/efffffffffdg138/eg91/7g80/dg150/eg64/7g11/5g25/7ffffeg57/eef",
  "ffff7feg20/7fdfffffffeefff77fffcg66/ef7ffffffffdf7g217/"]

/-- Packed bitset 16 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask16 : Nat := sunMask% [
  "g25/dg59/effffffff6g11/eeg16/bffffffffeffeg38/2fbg15/3ffbff3ffbffffffffdffeg68/7fff7g6",
  "1/eg60/effffffdedffffffff6ff7g16/bg50/afefffffffffbg10/effabfffffffefeg15/dg71/dfdffff",
  "ffdg26/dfffeffffffff8g40/eeg11/bffffdfag15/dg238/dg157/2g20/7f76ff67fffffff7ff67g25/bg",
  "45/7g12/62fff55ffff5ffffffd7g29/ag43/afffffffffbfffff3ff7ff7ff2ffffffff7g73/bg122/77ff",
  "7ffffeffffffffddg128/bfffffffffaffeg36/bbfefefffffffbg10/7g13/efeg17/eeg51/7g18/bg139/",
  "dg13/eg40/7g22/77g10/d5g16/affffefffffffbfffeg39/efeg19/bfeg30/bfffffffffeg57/6ffff6eg",
  "11/ef6f7g217/"]

/-- Packed bitset 17 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask17 : Nat := sunMask% [
  "f5737g10/aeffffffffeefacffffffff5f75g43/6ef36f6fb26fef2f6ffffff9bfbffffffffcffafffffff",
  "ff3g10/d7g34/7g11/57g10/3bg118/993f75g19/aff66g43/e5fffdfffffbadfecfffffcg135/ceffffff",
  "fffdff5g11/dg30/ddefefdffffff7ffffeffcedfffefeg18/cffcedfffffffcff6dffffffdf7g35/6f6ff",
  "fffff5eefefcefceg255/dg11/dg35/dfffffffffbg23/bbfbg33/77g45/7feff677fff6bbg10/5d7ff5ff",
  "ffffcg13/eff6ffffffdffff5g31/ccfffdfffff7edff45ffff77eg11/3ff7fffffffcg23/d7ff7g35/7ff",
  "fffff53ff3f42ff3f7bff7g35/35fffffff7fff7g32/df7fffffff3f9f357ffff5g12/dffffdg19/dfffcf",
  "fffffd7df75g30/4dcfffffffff67ff76fffef67fff76g114/bb33f7ffffffbffbfffffffffbbf7g55/3fb",
  "fff7bfbf77bf37g11/77ffffffeg25/7f77g32/efffffffff2faf3efffeff3ff67fffffff3733g21/7ff7f",
  "fffffff7ff7g33/7f7fffffff33bfbff3fbff3bfb7fffffff1ffffdffffffcff9fcffffffff9ffcg42/4f5",
  "fffffffff1ffff54ff9fc3ffbf6ffffff93f7ffffffff8ffcfffffffffbfffeffffffd7g34/eeffffdg12/",
  "bfcfefbg10/bfbfffffffffbg13/eg11/7ff7g44/efe6efffffffff66ffffffddfffdg19/ddffdg42/cfef",
  "ffdffffffecffdfffffffefeffffffff3f337fffffffbffbfffffffffbg11/7ff7g31/7fff7g31/"]

/-- Packed bitset 18 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask18 : Nat := sunMask% [
  "g15/eg22/7f77g49/6ff6ffffff7g21/efffffffffbg46/7g11/7g11/3bg349/eeg57/efeg43/efffeffff",
  "ffffeffeg45/efefffffff7feg321/bg60/77g47/efff77fff7bbg22/eg28/7g32/eg15/7ffff77g23/eg7",
  "1/7fffff6g45/bg55/bg60/7ff77g30/6g11/7fff7ffffff77fff77g139/bg58/bfffff7bfff7g100/7g10",
  "/77g132/eg54/6g11/3fffff7fffffbffff7g126/bg167/eg13/eg33/bffbfffffffffbg11/7ff7g31/7ff",
  "f7g31/"]

/-- Packed bitset 19 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask19 : Nat := sunMask% [
  "g15/efffffffffeffefffffffff7f7g44/6ef76f6ff66fef6f6g21/afffffffff3g11/7g46/77g10/3bg14",
  "3/afffeg54/bffffefffffeg135/eg74/efffeffffffeg21/efffffffffeff6fffffffff7g45/7fefefeef",
  "feg313/bg60/77g45/7feff777fff6bbg94/7efffe7fffff7eg146/bg116/7ff7g43/67ff77fffef67fff7",
  "eg139/bg58/bffffffbfbfffbfbg48/7g43/2ffffefffffffffeg33/7ff7ffffffff7ff7g43/77fffffbfb",
  "ff3bfb7g22/bg13/eg60/7ffbffbffbf6g126/bg180/eeg10/efeg20/bffbfffffffffbg82/"]

/-- Packed bitset 20 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask20 : Nat := sunMask% [
  "g15/eg13/dg55/efffff6ff6ffef6f7g21/efffffffffbg46/7g11/77g10/3bg146/eeg44/7g20/dg135/c",
  "eg12/dg42/ddefefdffffff7g13/efeg18/dfffeffffffffcffeg45/efefffffffdfeg311/dg119/efff77",
  "fff7bbg22/cg61/cfffdfffff7ffff45ffff77g23/dg63/7ffffffff3ff3f46ff3f7bg38/bg151/4g11/67",
  "ff76fffff77fff76g139/bg60/bffffbfbg26/eg73/bfbefffefffff67g127/effffeg11/dg42/4fdfffff",
  "ffff5ffffd5ffffdbffffeg18/8g12/bfffeg42/eeffffdg12/bfcfffbg22/bg76/6efffffffffeeg35/dg",
  "42/cfefffdffffffecffdfffffffefeg80/7fff7g31/"]

/-- Packed bitset 21 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask21 : Nat := sunMask% [
  "f7fbg11/ag12/eeffffffff7ff7g44/ef7g10/bf7g21/eg68/7g11/3g124/7g78/bg146/eg107/eg22/7g4",
  "5/7fefffeeg316/bg24/bfbg33/77g47/efffffffffbg11/7g89/7fffff7g147/77fffffff7g50/7ffffff",
  "7g41/efffffff7g46/7fff7ffffff77fff7g228/7g35/7g42/bfff7g19/7ff3g24/7g62/bffff3ffb7g97/",
  "6fffff3ffff7g126/bg181/eg21/7ff3ffffffffbffbg21/7g70/"]

/-- Packed bitset 22 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask22 : Nat := sunMask% [
  "g129/dffffddffffddg11/dg11/dfffffdffffdfffffddg10/dffffffdffffdg13/82ffff13ffaf22fffff",
  "3ffdd46ff89g10/ab8fffc90fff8d0aff8f8bffbb26ffc9faffff02ff8f42fff902ff8902ff8906ffff89f",
  "fff89ffffbbffffffffdfcdffcff9ffdf9fffef89ffcf8fffcfcfffcfe9ffdf8fffffa9ffff8fffcfcdfff",
  "f89ffdf99ffcf89ffff00ffff00ffffa2fffdf9fffc44fffcf0fffd1ffffc8ffffc0ffffe48fffc8fffff5",
  "3fffd02ffff88ffff00ffff00fffd42fffd19ffff01ffff4dffbb33ffffffffdc45ff88f1ff9d9ffffaa3f",
  "faa3fff8c09ff8889ff9a01ffc905ffffffff8f01ffffffffc805fffd01ffff44ffff44ffef66fffff7fff",
  "c44ffccf4ffdd5fffefc4g14/dfddfffeeeg10/44ffcf4cfffc44ffdc46fffd5fffffcfffff8cffbb26fff",
  "fffffdc4fff88f6ffdd5fffa884ff89ffff8c8cffc88cff9a0cg10/27ff8ffefff814ff8805ff8804ffffe",
  "cffff76ffef66fffff5ffde54ffeef6ffff7fffeec4ffce4fffce5cffceccffffffffcf4cffff64g10/cff",
  "fce44ffcec4ffff1fffff11ffbb33ffbff1ffdf55ffd9f9ff9d1fffb991ff995fff9d1fff9999ffdb11ffd",
  "913ffff91ff9f11fffd55ffbb37ffbbbbfffff0fffff4ffabfafffdf5ffdcf4ffffffff9dffffa8f0ffa8f",
  "fff9cf8fffffcff9af0ffe9fffffff0ff8ff1fff8f1ffccf4ffaaf2g220/11fffff1fffb33ffb9f1ffdd55",
  "ff99f3fffd1fffb9f1ff9b9fff9d19ff9999ff9b51ffdb11ffff19ffbf33fff911ffddddffdd75ffff2fff",
  "ff0fffab2fffb9ffffdccfff8cffffbf3fffa98fffffffff8c0fffffafff9effffc90fffff0fff8f1ffff8",
  "1fffcc4fffaa2fffff67ffffaeffeb23fffff7fffe66ffeaf2ffff3fffeaa3ffee6fffee2affeaaafffaa2",
  "g10/26fffffaffffffffea2affea22ffffb2ffff10ffab32ffb9f9ffdd55ffccf5ffffffffa890ff881fff",
  "cf5cff8898ff9a30ffc910g15/810ffbf10ff8a30ffff98ffff98fffbbafffbf9ffffddfffaf8fffffffff",
  "afafffa9ffffe98fffa9effff9cfffbf8fffff8ffff98fffabafffa98fffb99ffffa8fffffaffabf2ffbbf",
  "3ffdd64ff98g10/a8a8ff886fff8c28ff8aa8ffffffffc9a0ffff74ff8f21fff8efff8820ff8830g14/bbg",
  "22/bfffffbfffffbbffffbfffffbfffffbbfffffbg10/bffffffbg11/bffffff22ffff22ffaf22ffbbf3ff",
  "fe66g10/7fffffffffaa2ffffe2afffbbbffffffffefeeffff22ffaf22fffaa2ffbff3ffab62g112/00fff",
  "f00ffaf22ffbff1ffff4cffaff0ffbf9fffef82ffaf0fffaff8ffaff8ffbf40ffff53ffff88ffff00ffff0",
  "0ffbf91ffbf42ffff51ffff48ffbb62fffffffffc44ff9af0ffff5fffb8c0ff98ffffdcf8fff8d8ff9acff",
  "fdd64ffff40ff9f40fff842ff9860ff9840"]

/-- Packed bitset 23 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask23 : Nat := sunMask% [
  "g129/dg23/dg17/dffffdg17/dffffffdg18/afffffbg33/bg11/af6fff9fafffff6fffefffffff3fffdf7",
  "fffffbfff8fefff8f6fffffadffffadg26/dfbfffffefffffffffcfefffffedffffefffffefffffbfffdff",
  "dfffffdffdffdffefafffffbfffffag35/ag11/6g11/7g11/bfffff3fffff3fffff6fffff3fffffadffffe",
  "dg26/ddbg15/8fedffa8adffdeeg15/bg11/ccedfffdafffffecffffeeg11/7g23/6g14/dffffffeeeg10/",
  "75ffdffdfffd7fffdd77fffd7g11/ecg26/ddg16/ddecffffffffdeeg12/7ffdffffffdf5ffcce5ffccf6f",
  "fffecg17/5g16/7ffffeeeffffffffcf7efffeecffffffffefeeffff75g14/ce74ffcef6g11/dffffffffb",
  "ff7g14/9d3fffb9bg30/7ffffb7ffbf37fffd7fffff77g11/cg17/5g14/9dffffbdf6ffffffffddfcfffff",
  "fffdffffffbfffffff5fffff7fffff7ffddf4ffabf6g220/bg15/b9f5g15/d7g15/9dfdg10/7g11/7dffbf",
  "f7fffd75g10/77g10/afffffffffb9g18/3fffbbafffffffffbd6fffffffffdffffffbffffff3fffff7fff",
  "ff7fffdc6fffbb2g11/aeg11/7g16/3ffffae7ffffffffefeeffefaefffeeeg10/37g14/ea6fffea27ffff",
  "beffffbcffffffffbbfdg21/8beg14/8cbcffffffffebfeg15/dffffbffcffaabeffffbcffffbcffffffff",
  "fbfdg21/afeg11/effffbefffffefffffefffffdffffbffffbbffffefcfffbbfffffaeg14/bbg22/bbaeg2",
  "6/ebfeffff7fffbf3ffffbffffaa6fffaa3eg38/bg17/bfffffbg12/bg10/bffffffbg18/eeffffaeg28/7",
  "g17/6ffffbg10/efeeffff37ffbff7fffbbfffbff7ffbb77g113/cfffffdg35/6g11/cg17/7fffffdfffff",
  "5fffff5fffff5fffff6fffffdfffffcg33/cf6fffffffffdfffff9fcfffefffffff6fffff5fffffdfffbf7",
  "fff8f6fff8fe"]

/-- Packed bitset 24 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask24 : Nat := sunMask% [
  "g129/dg23/dg40/dffffffdg76/9g11/eg11/dg31/bg27/dfbg45/dffdfffffdg124/edg32/ddg16/eg12/",
  "eeg41/efffffeg58/eg16/dffffffd7g23/eg58/eeg15/dffffffdf7g16/ecg17/5g16/7ffffeeefffffff",
  "feffefffeecffffffffefeeg50/bg17/9dbffffdg42/bg24/cg17/5g15/dg19/eg29/7fffff7g248/b9fdg",
  "15/dg16/bg38/dg22/afffffffffbg19/3fffffeg41/7fffff7g23/aeg11/7g16/3ffffeefffffffffefee",
  "ffefaefffeeeg46/beffffffffbbg23/eg28/effeg35/dg15/bfdg64/bffffbbg18/eg68/effeffffffffb",
  "f7ffffbg52/bg17/bg29/bffffffbg19/efffffeg62/eg11/bff7fffbg293/9fffffeg23/bg14/"]

/-- Packed bitset 25 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask25 : Nat := sunMask% [
  "g171/dg22/dg83/dfbg33/dfffffdg43/bg23/eg189/ddg16/cfedg39/dg55/6g50/dff7g92/dffffffff7",
  "ffeff7fffdg25/dg16/7ffffeeeg10/7effffecg32/dffdffdeg22/bg17/ddffffbbg101/dg19/eg38/ddf",
  "6ffbbg238/bbg17/dg16/ddg70/bg25/eg51/ddffffbb6g24/7g16/bfffffe7ffffffffefeeffffaeg32/e",
  "bfffffbbg21/bbg23/abeg56/bg26/dg41/eg130/7ffffbffffbffffffe7g63/bg30/bg72/6g46/b7g280/",
  "bfdg33/bfffffbff"]

/-- Packed bitset 26 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask26 : Nat := sunMask% [
  "g194/dg31/bg51/dfbg53/ag27/dfbg35/eg12/dg28/ag35/bg41/7g57/dfbg15/afefffabadg52/eeg11/",
  "7g23/6g14/dg20/dg22/7g11/eg27/dg19/eg27/dffffffff7g11/7g23/dg16/7ffffeeeg10/7effffecg1",
  "7/dg44/bff7g14/dfffffbbg31/7g11/7g41/5g20/bff6g11/eg23/dfffff7g14/bff7g236/bg35/bg61/e",
  "fffffffffbg25/eg41/7g17/6g12/eg11/7g16/bffffaefffffffffefeeffefaeg40/b7g20/bg24/abg28/",
  "bfeg26/aeg25/dg128/bbeg27/ebfeg10/7ffffbg10/af7g57/bfffffbg12/bg17/bg24/beg46/7g15/eg1",
  "4/7g14/bf77g227/eg51/bg13/6fffffdfffffdg15/eff"]

/-- Packed bitset 27 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask27 : Nat := sunMask% [
  "g153/dg17/dffffdg17/dg25/eg57/dfffffff6g11/bg11/bfffeg49/bg214/dg16/cffdffffffffdfeg27",
  "/ecg12/edg41/7g21/eg24/7ffffd77g62/ddfeffffffffdeeg15/dffffffff7fffcf7g10/eg18/dg16/7f",
  "fffeeeffffffffcffefffeecg34/7dg45/dfffffdg67/eg33/dg19/eg35/7fffff6g243/bg17/d7g15/ddg",
  "12/7g23/7g53/3fffffeg10/d6g23/bg11/7ffffd7g30/7g16/bfffffe7ffffffffefeeffffaeg16/bg46/",
  "bfdg21/cfeg14/dcbcg47/cg15/bfdg47/eg22/bg18/eg15/bg25/eg40/7ffffbffffff7g100/bg18/eeg3",
  "4/7g17/6ffffbg18/bg18/7g119/cg53/dg35/7g17/dg57/bfdg42/"]

/-- Packed bitset 28 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask28 : Nat := sunMask% [
  "g141/dg41/dg10/dg67/bfffffbg11/bg17/3g53/dg11/bg11/8fffffcfffffefffffbg35/cg18/3fffffb",
  "fffff7fffdf9g15/dfffffffdfffdfffffff3g11/dg11/7fffdfffffdg30/6fffccffffdddg10/effffff5",
  "dffddcdffffffffdf55ffffffffdg11/cdfdffffcg29/c7ffeefeg10/e6g16/dg18/5g14/dg37/efff98g1",
  "0/bfafff9fffffffefffffffffbfbg11/bfffdffffffbffffbefffffdbg17/7ffffffdffffd7fffeg13/6f",
  "feeffffff5cffffccffffffffdf5dfffffdg17/dffeeg19/bffbffbfffff7ffddfdffffffffbffffffdg19",
  "/bfffff7fffff7ffdg11/bg26/eg11/7ffffffffddg11/9fffffffeg15/dfffffff7fffffffffbfbfffefe",
  "ffaag234/7g11/dfffbffffffddfffffffffbbbffffdg12/7fffffdfffff7g10/bg11/dg18/7fffbbfffff",
  "fefff9g13/eg21/bg13/7fffdfdfffffffffccffffefeg17/7bg11/7ffeeffffffbfffffa3ffefffffff6f",
  "ffffaafffbb3g10/bg15/eeffffffbg18/6ffbbfbffffffffeg13/b3ffaag10/bbbafffb33g21/bfffffff",
  "affbabg18/bfffffdg11/8g11/ag17/eg11/dg23/ag23/eg15/9g13/eff89fffffdfcg15/dfdfffffdffdf",
  "fffffbffffbffdffedg52/bg17/bg24/bg30/7ag32/eeefffff6efffffbg16/3g22/bg126/7g11/5fffbff",
  "fffffdfffffbfffbf9fffffffffbg13/5fffffbfffff7fffffffffbfffffbg38/dg23/dfffffdg17/5g24/"]

/-- Packed bitset 29 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask29 : Nat := sunMask% [
  "g280/bg83/bg23/eg66/bg71/7g70/7fffffedg32/cfffffffeg48/6g50/dg95/dg12/eg31/dg34/7effff",
  "ccg35/dffeeg88/dg80/eg39/efeffeag311/bg60/eg51/ceffffefeg41/bfffffe7g16/aag32/eeffffff",
  "bg48/7g16/beg35/efffag25/dg41/eg135/bg10/eg169/6g46/bg150/dg47/7g84/dg42/"]

/-- Packed bitset 30 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask30 : Nat := sunMask% [
  "g268/bg11/bg17/3g77/8g11/eg66/bg11/9g47/dg11/7g152/effeg47/dg56/dg53/dg12/eg31/dg34/7e",
  "ffffccg35/dffeg86/7ffdg72/bfffffffeg23/7fffffffffbfffffefeffeg301/7g10/bg46/dg13/eg35/",
  "7fffdg12/effffefeg41/bfffffe7g16/aag33/effffffbg144/8g29/eg93/bg41/bg10/eg162/eeg29/bg",
  "173/dg11/9g29/bfffff7g54/dg29/dg17/5g24/"]

/-- Packed bitset 31 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask31 : Nat := sunMask% [
  "g280/bg174/bg59/dg11/7g45/effffdg19/7fffffedg35/dg39/eg12/eg17/dg18/dg56/deg52/dg44/dg",
  "23/7g10/7effffccg35/dffeg35/dg53/dg59/dg20/eg41/effaag358/dg13/eg41/dg59/bfffffa3g10/e",
  "fffffaag40/bg21/bffbg22/bbg14/bfbag35/affbag25/dg23/ag17/eg35/ag39/bg52/dffffffbg10/eg",
  "169/6g46/bg283/dg17/dg24/"]

/-- Packed bitset 32 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask32 : Nat := sunMask% [
  "g280/bg17/bg65/bg17/cfffffeg41/cg148/ddg17/ddfffdcdg32/cdffffffcg48/6g50/dg59/dg35/dff",
  "ffffbfffffeg31/dg23/eg10/5cffffccg35/dg165/bfffffffeg35/bg279/bg41/bg35/bg24/eg51/ccff",
  "ffffeg41/bfffffe7g10/7fffffaag33/effffffbg22/bg25/7ffeg13/beg40/bg159/ebg41/bg172/efff",
  "fffffefffffbg16/bg173/dg41/bfffff7g84/dg42/"]

/-- Packed bitset 33 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask33 : Nat := sunMask% [
  "g194/dg31/1g21/dg25/3fffdf9fffffffffdg31/5g11/abg20/dfffffdfbfffffeg29/e9ffffffffdffdg",
  "29/9g11/9g11/9g23/bg17/3fffffdg11/3g11/9g32/daffffdfbg15/ae2bffabadffffffffdbf5fffffff",
  "fbf33g11/5fffff1g10/46g11/7ffffffffdffdg10/e6g14/dfddg17/dg17/7ffff5g11/ddg20/deffffdf",
  "dg45/dffffffff7fffff7fffff5g10/77g11/dg11/effff7g17/7effffccffffffffdfddg23/5ffcfdg12/",
  "5ffffffffbff3ffffffffdbfbffffffffbff3ffffffffbffffffbf9g11/3fffffdff9ff1fffff7fffbf7g2",
  "9/5g14/dfffffbffefffffffffefeg23/dffbff7g11/4ffaaf6g236/bg11/dfffffffdg15/bfbg15/dfdg1",
  "6/bg10/dg13/6fffffffffbg11/dg13/eg41/dffffbg10/bb6g12/eg11/7g16/bfffffe3ffffffffeeaaff",
  "efaag33/bffffffb3g20/bffbg20/bfbg27/effag17/efffffaffaafag11/9g11/dg11/8g11/ag11/bffff",
  "feg11/8g11/bfffffefffffafffff9g32/dbg10/bg29/cbf0fffffdff9ff1fffbfffffbf5ff8ef0g44/bg1",
  "1/bfffffbg12/bg10/bffffffbg24/2g46/e2g15/efeg11/bg15/eb6g228/cg23/cg21/efffffffdg11/4f",
  "ffffdfffffdg11/cfffefc"]

/-- Packed bitset 34 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask34 : Nat := sunMask% [
  "g194/dg31/bg21/dg29/dfbfffffffffdg43/abg20/dfffffffbfffffeg29/e9g178/bg15/efefffabadff",
  "ffffffdffdg23/dg16/66g11/7ffffffffdg14/eg14/dg20/dg17/7ffff7g12/dg20/deg52/dffffffff7f",
  "ffff7fffff7g10/7g12/dg16/7g17/7effffecg11/dg23/5g26/bff7ffffffffdg11/bg20/dg11/3g17/7f",
  "ffff7g29/5g20/bffeg11/eg23/dg17/dffbff7g236/bg97/efffffffffbg11/dg13/eg46/bg25/eg11/7g",
  "16/bfffffeg11/eeffefaag33/bffffffb3g20/bffbg22/bg30/ag23/bffbefag141/bg10/bg29/ebf0g15",
  "/bfffffbffffaff2g62/bg12/bg17/bg24/7g47/7g15/eg29/ef7g228/cg65/6fffffdg21/efe"]

/-- Packed bitset 35 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask35 : Nat := sunMask% [
  "g194/dg79/7fffffbg75/dfffffdg38/bg53/9g35/bg23/dg11/3g11/bg33/effffdg19/7fffffedffffff",
  "ffdff5g76/eg17/dg18/dg56/deg52/dg44/dg34/7effffccffffffffdfddg23/dffefdg21/bffbfffffff",
  "fdbg10/bg32/3ffffffff9g12/bg46/dg20/eg26/bg17/beg346/bg11/dg13/eg46/bg54/bfffffe3g10/a",
  "bffffaag33/bffffffbbg20/bffbg22/bg30/bg23/bffbefbg141/bg40/dbg10/9ffffffbg10/eeg77/bg1",
  "0/bffffffbg72/2g330/dg17/dg24/"]

/-- Packed bitset 36 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask36 : Nat := sunMask% [
  "g194/dg31/bg21/dg29/dfbg53/abg20/dg13/eg30/9g41/bg11/9g35/bg17/3g29/bg33/affffffbg15/a",
  "f3fffabadffffffffdbf5ffffffffbf37g17/9g118/ddg20/deffffffdg45/dffffffff7g11/dg10/7g12/",
  "dg34/7effffccffffffffdfddg23/dg26/bff3ffffffffdg11/bg11/bffffffbf9g11/3fffffdffdff7fff",
  "ff7fffbg65/efeg26/bff7g14/bg337/6g21/dg13/eg46/bg54/bg16/eabffefaag33/bffffffbbg20/bff",
  "bg20/bfbg30/ag23/bffbefag141/bg43/0fffffdffbff3fffbfffffbfdfffffcg44/bg11/bg18/bg10/bf",
  "fffffbg24/7g46/eg277/cg45/eg43/dfffefc"]

/-- Packed bitset 37 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask37 : Nat := sunMask% [
  "g194/dg85/bg83/bg90/9g11/9g47/dg23/bg32/deffffdg17/efffffffedg35/dg53/6g14/dfdg18/dg56",
  "/deg52/dg44/dg34/7effffccg35/dffeg23/bff7ffffffffdg11/bg32/7ffffffffdg12/bg46/dg20/eg4",
  "1/effaag311/bg34/bg11/dg13/eg41/dg17/eg24/7g16/bfffffe3g10/efffffaag33/bffffffbbg20/bf",
  "fbg22/bg54/affbafbg23/dg11/8g11/ag17/eg35/efffffbg33/bg59/bg10/eeg64/bg30/bg72/6g46/bg",
  "253/dg29/dg17/dg24/"]

/-- Packed bitset 38 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask38 : Nat := sunMask% [
  "g153/dg11/dfffffdffffdg17/dffffffdg18/ag39/efffffffag11/bfffff2g11/bg11/bfffefafffffaf",
  "ffff9g35/bfffffdfffff8fffffcfffffefffff8g17/efffffdfffff9fffffcg148/ddg16/dfdfffffffff",
  "ecg17/efffffffffcccfffffcffffff4g38/eff4g21/efeg23/dffdef6g56/dbfffffdg10/da0g11/bfffd",
  "ffffff91fffe80fffdf3fffffeg18/dg16/7fffeeccg10/5efffeccg34/5dffdg26/bg15/dfffffdfdfffb",
  "g17/bfbg14/dg12/bg13/6g33/dg11/bfffffffeg26/dffffffffbffddf6g226/3g34/d5ffffdffffdbdff",
  "ffd5fffdf9fffff5g11/bfffff7ffff91fffffffffdf7g22/bg18/3fffefeg10/deg23/bg10/d7fffcc6ff",
  "fff2fffff77g17/7g16/bfffffe7ffffeg11/aafffbbbg27/afbffff3g22/bfdg20/ecd4ffcbg10/dcbcff",
  "db3g22/d55ffff1fffff3fffffdcg15/bfdg27/bfffffffeg10/9eg21/bbg17/bbg15/bfbg26/ebg36/7ff",
  "ffbffffff3fffff7g94/bg18/62g34/7g10/bbfffff6efffbbbg16/bg18/3ffff7g113/9g35/9fffffdfff",
  "ff9g17/5g11/bfffff5g11/9g12/1g41/5fffbg11/bf9fffbg31/3ffffff"]

/-- Packed bitset 39 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask39 : Nat := sunMask% [
  "g171/dffffdg17/dg25/ag65/6g11/bg15/efeg262/ddg18/dg10/cg27/edcfffffdffffff7g41/7g21/eg",
  "29/ef7g56/dffffffdg10/de0g15/dg12/c4fffdfffffffeg18/dg16/7fffffeeg11/efffeccg34/5dffdg",
  "42/dg73/eg33/dg11/bfffffffeg26/dg276/d7g10/bfffffdffffffbfffff5g17/7g17/7g41/3fffffeg1",
  "0/deg23/bg16/d7fffffbffffff7g17/7g16/bfffffe7g16/aeffffbg35/3g24/dg21/efeg14/dcbcfffbb",
  "g35/bfffffdcg17/dg27/bfffffffeg10/9eg40/bg45/ebg36/7ffffbffffff7fffff7g94/bg18/66g34/7",
  "g10/bffffffeffffbg18/bg18/7ffff7g222/dg45/bg11/bfdfffbg38/"]

/-- Packed bitset 40 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask40 : Nat := sunMask% [
  "g176/dg17/dffffffdg78/bg17/bg280/ddg18/dg10/dg27/eddfffffdg48/4g110/dg17/dbg16/dffffff",
  "9ffffeeg31/dg22/dcg10/5effffccg34/ddffdg150/dg11/bfffffffeg26/dg276/ddfffffffffdbfffff",
  "dg12/5g22/9g10/dg24/bg24/eg46/dffffedg48/bfffffe7g16/aafffbbbg27/efbffffbg22/bg25/7ffe",
  "g13/befffb3g58/bg29/bg18/dg87/ebg41/bg107/bg73/efffffbg16/bg173/9fffffdg35/bfffff5g11/",
  "dg54/7g17/dg42/"]

/-- Packed bitset 41 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask41 : Nat := sunMask% [
  "g171/dg22/dg73/bg11/bg17/bg65/bg11/8fffffcfffffeg35/dfffffeg148/ddg18/dg38/cddfffffcg4",
  "8/6g50/dg59/dg35/dg11/eeg31/dg16/7ffffffeg10/5effffccg34/ddffdg89/dg60/dg11/bfffffffeg",
  "35/bfffffeg261/d7g10/bfffffdg12/7g22/bg10/dg24/bg24/eg51/ccffffffeg41/bfffffe7g16/aag3",
  "3/effffffbg22/bg23/effffebg12/beg40/bg24/dg134/ebg41/bg107/bg72/6ffffbfbg16/bg173/9g11",
  "/9g29/bg17/dg72/dg42/"]

/-- Packed bitset 42 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask42 : Nat := sunMask% [
  "g153/dg11/dg10/dg17/dffffffdg18/ag39/eg53/efafffffbg256/ddg16/dfdg10/cg27/edcfffffdfff",
  "fff7g38/eg113/dg19/0g11/bfffdffffffd5fffffafffdfbg24/dg20/efdcg15/eccg34/ddffdg116/6g4",
  "5/bfffffffeg26/dg276/d5ffffdfffffbfffffdffffdf9fffff5g11/bfffff7ffffb7fffffffffdg47/ef",
  "eg46/d7ffffdg13/7g34/bfffffe7g16/aafffbbbg34/bg24/dg21/cf5ffcg11/dcbcffdb3g22/d75ffff9",
  "g11/dcg45/bfffffffeg10/9g41/bbg17/bg26/ebg36/7ffffbffffffbg100/bg234/dg35/9fffffdg23/5",
  "g29/dg12/dg45/bg11/bfdg42/"]

/-- Packed bitset 43 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask43 : Nat := sunMask% [
  "ffffff9d5b35fffffff59f351d1f33f73b33151b31351b3717fb35351f31bdbbb9ffffff571bf11d1bffdf",
  "1b31151b33ffffff551f31ffffff447bf2aebfae4c13330417f3ffffff373b73359333a6f32f241722ac9b",
  "aaffffff06f3e20c1bf34657668fdbaaffffffc41f22ffffff054fa4262fa6ffffff151ff70417e5g12/0e",
  "f7a4262faefd8facffffff8e8fff0c0ff54c07a48f9facffffff44f7affffffffefaabfeafaffebab9fdbf",
  "fbfcfeeffdbbb9fdfffffefaaffffffffcfaabfffffffefae9fcabf9fceeedfcaaa9fffffffceea9ffffff",
  "04422f3f7f3f06923f04f62f04122f1f133f35133f4ef22f3f06ffecceefffffff26f2efffffff44022f04",
  "822fffffff4606ffffffff564a20662f26fcdfb94c0e23ffffffdd9bb9759b33ffffff662f28ec8aa8ffff",
  "ff460af0cf8bf9662a26640e20ffffff444e20ffffff244620362f2e2416312406233f1731bd9fb93d1f33",
  "26f620f40f22fd8ea9ffffff2606e02d4ff1ec8ea8g12/648624ffffff8446a02f2fa64416b1ffffff0616",
  "e21557b13517b307f6f0ac8fe9aeaeaaffffff0606e02cfff14c86f0040ea0ffffff4486a0ffffff466e6d",
  "f66f6f447e754c6e675d7f75777f77ffffff56ff64646e6cedfeecffffff466eecffffff466e64g12/d77f",
  "75ffffff0c4a60262f2604123104062344d6761d173575133f26f222f51f31affaa8ffffff362fe2fc4ff5",
  "c5222004f220ffffff6626ffffffff17f3bf2e2f760632f1ffffff17f33f9fbbb9ff3f3306f230f66674g1",
  "8/0e2bf1462231062230ffffff6627b0g114/2662ab6f6fe7a632f32e26a33e32eb373bb33733b33ff2f3f",
  "fffffaeafabffffff2f33e32e2bf37733bb2662a3ffffff6626f3ffffff8cdab8aebffe8c9ab99c9fbb8e9",
  "ab89dffbdfddfff8efab8ac9eb9g12/8e9af8cc9bf9ffffff8c9fb8ffffffec9eb8ffffff8cdeafffffff4",
  "4f63f84d62f04922fb7f33f3593bfffffff35973fac9aafffffff0692ef0cdbff44b22fa6b22fffffff4c9",
  "e2ffffffff542f2ff2f36f51233fffffff51222f51333f5137ff7f66ff50622fd8aaafffffff7f2f2fd0bf",
  "7f50222f50ff2fffffff506a2g12/bfbfffaebabfffffffaebaaebfbbffffbbbfaefaaeg18/efaaeeaeaff",
  "feefabeg12/eebeaeffffff0cca2f6eaf2f2c923f0c862f4e9a3f1d933f3d933ffef2affc862fbebaaffff",
  "fff0e92ef0c8bff6fe2af0d822fffffff4c862g19/2432711d37f304336015b371353b7316f360ffffffac",
  "aae8fffffff66fe02c2bf1c42260842af0fffffff42f60ffffffa4422f666f6f44567f24063f04522f1513",
  "3f351f3f26f22f24066fec8faffffffff602ff0cfbffcc8aaf26222fffffff44262g13/26afb626f23bafa",
  "fbb2ff23237b33bffffff66f67626f633beaafaffffffaeaafa2eabf366b23226a3f2ffffff66a772fffff",
  "f044aa1a62f26f512310446638412f01513317d33bb07f270fcf620ec8ab8ffffff2602e00c1ff94402600",
  "e0220ffffff440660g114/1f42f42f2f660f12755f37774f127c1f1375ff57f71ff7f52f4665af8aefffff",
  "ff0f02e40f0bf54f026c4f02e4ffffffff8eec"]

/-- Packed bitset 44 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask44 : Nat := sunMask% [
  "ffffff155b35fffffff51f35151f33f73b33151b31351b3717fb35351f31bdbbb9ffffff171bf11d1bff5f",
  "1b31151b33ffffff551f31ffffff0473f2aebfae0413330417f3ffffff37337335133326f32f241722ac9b",
  "aaffffff06f3e20c1bf34657668fdbaaffffff441f22ffffff054fa4262fa6ffffff151ff70417e5g12/06",
  "f7a4262fa6fd8facffffff8e8fff0c0ff54407a48f9facffffff44f7affffffffefaabfeafaffebab9fdbf",
  "fbfcfeeffdbbb9fdfffffefaaffffffffcfaabfffffffefae9fcabf9fceeedfcaaa9fffffffceea9ffffff",
  "04422f377f3f06123f04f62f04122f1f133f35133f06f22f3f06ffecceefffffff26f2efffffff44022f04",
  "022fffffff4606ffffffff564a20662f26fcdfb9440e23ffffffdd9bb9751b33ffffff662f20ec8aa8ffff",
  "ff460af0cf8bf9662a26640e20ffffff444e20ffffff244620362f262416312406233f1731bd9fb9351733",
  "26f620f40f22fd8ea9ffffff2606e02d4ff1ec8ea8g12/640624ffffff0446a02f2fa60416b1ffffff0616",
  "e21557b13517b307f6f0ac8fe9aeaeaaffffff0606e02cfff14406f00406a0ffffff4406a0ffffff466e65",
  "f66f6f447e75446e67557f75777f77ffffff56ff64646e64edfeecffffff466ee4ffffff466e64g12/577f",
  "75ffffff044260262f2604123104062344567615173535133f26f222f51f31affaa8ffffff362fe2fc4ff5",
  "45222004f220ffffff6626ffffffff17733f262f760632f1ffffff17f33f9fbbb9ff3f3306f230f66674g1",
  "8/0e2bf1462231062230ffffff662730g114/2662a36f6fe72632f32626a33632e33733b33733b33ff2f3f",
  "fffffaeafabffffff2f33e32e2bf37733b32662a3ffffff6626f3ffffff8cdab8aebffe8c9ab99c9fbb8e9",
  "ab89dffbdfddfff8efab8ac9eb9g12/8e9af88c9bf9ffffff8c9fb8ffffffec9eb8ffffff8cdeafffffff0",
  "4f63f04d62f04922f37f33f35933fffffff35973fac9aafffffff0692ef0cdbff44b22f26b22fffffff449",
  "62ffffffff542f2ff2f36f51233fffffff51222f51333f5137ff7f66ff50622fd8aaafffffff7f2f2fd0bf",
  "7f50222f50ff2fffffff50622g12/bfbfffaebabfffffffaebaaebfbbffffbbbfaefaaeg18/afaaeeaeaff",
  "feefabeg12/eebeaeffffff0cc22f2eaf2f2c923f0c862f0e923f1d933f3d933ffef22ffc862fbebaaffff",
  "fff0e92ef0c8bff6fe22f0d822fffffff4c862g19/24327115377304336015337135337316f360ffffffac",
  "aae8fffffff66fe02c2bf14422600422f0fffffff42f60ffffff24422f666f6f44567f24063f04522f1513",
  "3f351f3f26f22f24066fac8faffffffff602ff0cfbffcc8aaf26222fffffff44262g13/26af3626f233afa",
  "fbb2ff23237b333ffffff66f67626f633beaafaffffffaeaafa2eabf366b23226a3f2ffffff66a772fffff",
  "f044221262f26f512310446630412f015133135333307f270f4f620ac8ab8ffffff2602e00c1ff14402600",
  "60220ffffff440660g114/1f42f42f2f660f12751f37770f12741f1375ff57771ff7f52f4665af8aefffff",
  "ff0f02e40f0bf54f02640f0264ffffffff8eec"]

/-- Packed bitset 45 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask45 : Nat := sunMask% [
  "g20/dff5g17/7ff7g50/7g11/7g16/effff777g16/77ffff77ffffeg33/df66g14/df7fffffffff5g17/df",
  "ffffdg50/d7ffff7dg27/efffffeffffffdg10/eg17/eg69/7g75/effeg20/7f6f6f7f7ffeffffffffeg15",
  "/7fff77g36/7fef6f7ffff7ffffff7f7ff7g116/57ff7f7ff75f5ff5ffffffdfdfffffffff7f77g37/ddfd",
  "ffffffff7ffffff7fd7f7ffffffdfffefffff6fffff75ffefeffffffdffff77g42/4fef6g33/7f777f5g11",
  "/dfffffff777f7f7g41/777ffff7g24/6f7f777f77f7g27/eg32/6fef776ff6f7ffffff7ff7f7g114/7ff6",
  "ef7ffffffff7ffffefeffffeffffffff7ffffffffeg32/7fffff6ff6ffffffff7ff7g11/efffffffeffdg1",
  "2/efeg15/eg31/dg11/eg18/dfdeefffffff5ff7ffffffffcfdeefffff7f7ff7g47/6g10/dg11/46ffff7f",
  "f7ff5g11/defeffff77ff777ffffeeg33/cf66g48/effeeg54/eg26/efffefffefffdfffffffffcfdg18/e",
  "g34/efefcg13/dg119/66ffff7fffff57ffffcffffffeg59/7g10/77g23/7ffffeg13/7g43/efff7feg23/",
  "7fdeeffffffeffd775ffcfffffdffcffff777ffffffffeg31/d7fdf647ff6f6ffffffffd777g216/"]

/-- Packed bitset 46 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask46 : Nat := sunMask% [
  "g44/7g50/7g33/77g23/77g38/dffeg14/df7fffffffff5g17/dg63/dg215/effeg238/d7ffffffffdg23/",
  "7ff7g38/dg17/7fdff7ffffffdg19/eg57/4fff7g35/77g24/7fff7g41/7ffffff7g24/7ffff7g72/6ffff",
  "7ffffff7ffff7g117/7g80/eff7g128/dfdfffffffffdff7g71/6g10/dg11/eg77/cffeg107/eg242/e7g1",
  "6/cg66/7g35/7ffffeg57/efffffeg23/7fdffffffffeg72/7ff6f7ffffffffdf7g217/"]

/-- Packed bitset 47 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask47 : Nat := sunMask% [
  "g41/7g53/7g35/7g16/77fffff7g38/df7g15/df7g84/dg34/eg12/dg202/eg228/5g59/dffdffffffff7f",
  "fffffffd7f7g23/dg16/77g46/7g59/77g47/7fffff7g35/7g65/7fff7f7fffffffff7f7g201/7g11/7g12",
  "0/eg29/7g153/dg493/7g47/7g42/dg16/77g41/dffff75fff7f6fffffffff777g216/"]

/-- Packed bitset 48 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask48 : Nat := sunMask% [
  "g44/7g50/7g59/7g56/dg29/dg63/dg241/7g33/7ffff7g42/7ffff7ffffff7f7ff7g116/dfffffffffdg6",
  "5/dg17/7fdff7g26/eg57/6g43/7g21/7f7g44/77ffff7g32/7g63/6ffffffff7f7ffffff7ff7f7g134/eg",
  "63/eff7g11/7g116/dfdfffffffffdg85/dg11/eg77/dffeg107/eg242/e7g16/cg66/7g11/7g86/efffff",
  "eg23/7g35/7g47/7ff7f6fffffffff7f7g216/"]

/-- Packed bitset 49 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask49 : Nat := sunMask% [
  "g44/7g50/7g58/7g39/dfeg15/df7g91/dg215/eg251/5f5g63/dfdg17/dff7g28/eg55/4fff6g37/7f5g2",
  "1/7fff7g41/77fffff7g30/7f7g65/ef777ffff7g11/7g118/eg17/eg61/eg37/dg93/dfffefffffff5g10",
  "9/5g23/7g41/dfeeg107/eg106/eg319/efffffeg23/7g77/7fff647ffff7g10/7g217/"]

/-- Packed bitset 50 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask50 : Nat := sunMask% [
  "g10/75g28/77fffff7ffffffffdf7dfffffdffffffffdffdffffffffdf7g15/df75g62/dg23/dg17/dg13/",
  "bg21/dg25/bfff9fbg23/bg29/abg22/efffffbbg33/ae9fffbfffffffdfffbfbg22/bg21/dfbfffffbfff",
  "bfbfffffffff9fffffdg23/9fbg15/dg13/28g11/9g16/bbg14/af28ffabacffffffffcaf0ffffffffbf37",
  "fffffeffffffffdef0g119/dg11/5ffffffffdeg22/dffdg26/dff7fffff7ffffffffdef7g10/6g12/dg16",
  "/77g14/ef6cffffecg11/dg10/7g29/efffffffffbf77ffffffffdfffffff37ffbbbfffffffff9f3ffffba",
  "9g11/3fffffdfffff7fffff7g32/bff5g20/bff7fffffffffefdg21/bfdffbff7fffbg10/bff5g118/eg12",
  "/7fffffffffeeg12/7g14/efeg11/e7g17/7g22/bfffffffffbg11/dfffffffbg15/9fbg15/dffffffbg22",
  "/9fbg11/eg11/7fffffffffdaefffff7g15/9f7g22/bg11/bg25/eg11/bg16/bbfffbg11/eaaffcfaag11/",
  "afffbffffdg17/dfbbg20/bg12/befffffffffbbbg28/efeg26/beeeg141/bg10/bbg19/8ffffffffefe0f",
  "ffbfdffbf71fffbg10/bf70g10/bg11/7g11/efffffbfffbfbfffffffffaeffffafag10/bfffffbffffbfb",
  "ffffbg71/e3fffag11/ebfffffbffffffbffffbg10/bf7g11/a1g10/75g16/33fffbbbfffffffffe28fffb",
  "b9g10/e0fffffdffff7dfffbf2fffffffffee0g119/dg28/77g15/e6g18/7g10/7dfffff6fffffffffeec"]

/-- Packed bitset 51 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask51 : Nat := sunMask% [
  "g10/7g54/dg11/dg28/7g63/dg23/dg17/dg65/dg55/eg65/eg149/eg51/efeeg11/7g10/7ffffffeg11/7",
  "g131/5g62/dff7fffff7g11/7g10/6g12/dg16/7g23/ecg22/7g59/7g24/dg23/7fffff7g35/5g23/7g35/",
  "dg23/7g141/eg30/eg161/eg22/effffff7g129/cfeeg20/dg17/dg78/eg216/edg11/dg80/eg107/eg43/",
  "7g11/eg12/5g16/7g24/dg10/e5fffffdffff7dfffff6g11/7g203/eg12/"]

/-- Packed bitset 52 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask52 : Nat := sunMask% [
  "g194/dg17/dg13/bg21/dg29/9fbg53/abg136/bfffbfbfffffffffbg29/bfbg42/bg32/afbfffabaeffff",
  "fffffbf2ffffffffbf37g17/3g119/dg20/deg52/dffffffff7g11/7g10/7g12/dg16/7g17/7effffecg11",
  "/dg50/bf77ffffffffdfffffff3fffbfbfffffffffbf3ffffbb9g11/3g11/7fffff7g35/5g20/bg12/eg25",
  "/dffbg17/bff7g334/eg11/7fffffffffdg23/bf7g34/bg37/bg16/bg16/eaaffefaag40/bbg20/bg23/bf",
  "bg30/eg26/bg144/bg10/bg20/bg11/4fffffdffff73fffbg10/bf71g44/bg11/bg18/bg10/bffffffbg71",
  "/ebg29/bffffbg12/7g228/dg45/eg19/7g10/7g18/d"]

/-- Packed bitset 53 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask53 : Nat := sunMask% [
  "g170/dg23/dg17/dg65/dg55/eg64/eg202/efeeg11/7g10/7g18/7g167/dg26/dff7fffff7g11/7g10/6g",
  "12/dg16/7g15/ef6cffffecg82/7g23/edg65/5g59/dg23/5g172/eg161/eg47/7g107/eeffcfeeg20/dg1",
  "7/dg284/eg11/5g10/75g16/75g22/7g34/effffefeg100/effffeg55/eg11/7g17/7g16/e6g29/7g204/7",
  "g29/d"]

/-- Packed bitset 54 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask54 : Nat := sunMask% [
  "g194/dg53/dg29/dg55/ag29/bg36/dg11/dg28/bg33/bfbfffffffffbg29/bfbg59/bg15/afaeffabacff",
  "ffffffdffcffffffffbfbg18/cg140/deg52/dffffffff7fffffffffef7g10/7g12/dg16/7g15/ef7effff",
  "ecg11/dg50/bg11/dfffffff3fffbbbg18/dg11/7g11/7fffff7g35/5g59/dffbff7g14/bff7g226/bffff",
  "fffffbg35/bfbg59/eg21/deg59/bg54/bffffbg12/eeffcfaeg38/dfbg21/bg23/bbbg30/eg26/befeg14",
  "1/bg10/bbg19/effffffffeff4ffffffffbf75fffbg10/bf74g56/bfffffbg12/bg10/bffffffbg72/3g15",
  "/eg13/bffffbg10/bf7g24/7g16/7g17/6eg17/4fffffdffff7dfffff6fffffffffee4g185/7g11/dg15/e",
  "ec"]

/-- Packed bitset 55 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask55 : Nat := sunMask% [
  "g26/dg13/77ff7g32/dffffffff7f7fff5ff7ffffff7fff7g23/77g16/77fffff7g27/7g10/df7fffdg11/",
  "df7g25/dg59/7f7fffdfdg24/eeg12/dg51/eeg75/7g41/7g29/6g15/eg17/7ffff7g24/7ffff7ffffff7f",
  "ff7f6f6ff6ffffff7f7ff7g116/dfffffffffdffff5g60/dfdff7fffff7ffffff7fd7f7ffffff7f6feg12/",
  "defeg13/77g42/7f7f7g37/df7fffdg15/777f7g31/effffffddffff56ff7f6g21/7ffffffffdf7ff5g59/",
  "d7ffff5ff67f7ffffff7f77f7g128/7fffefeeeg46/7g10/7fffeff7g10/77g20/dfffffdfdg45/cg17/cf",
  "dg11/dfffffffffdfdeefffffffdfffffcffeeg11/7f7g29/4ffeeg39/cg77/dg17/dg75/effeg216/edff",
  "fffddffffdcffffeg20/66g14/efceg47/7ffffffffdfdfff6f6g11/777g41/7g47/7fffeg12/7ffffffff",
  "7fffeg12/dfffeg12/777g29/7fffe5fffffd7fff7dfffff6g10/77g200/effeg12/"]

/-- Packed bitset 56 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask56 : Nat := sunMask% [
  "g44/7g50/7g53/7fffff7g56/dg27/dg59/7f7fffdg211/7g29/6g33/7ffff7g42/7ffff6ffffff7f7ff7g",
  "116/dg75/dfdffffffff7ffffff7fd7f7g24/efeg14/7g42/7f7g41/7g20/77f7g44/56ffff6g32/7g63/7",
  "ffff7fff7f7ffffff7f77f7g128/7fffefeg59/7fffeff7g10/77g26/dg65/eg23/dfdeg14/cg91/cg77/d",
  "g353/66g16/dg77/77g107/7ffffffff7g35/7g40/dg11/6g11/7g216/"]

/-- Packed bitset 57 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask57 : Nat := sunMask% [
  "g40/7g36/dg24/7fff7g23/7g17/7g63/df7g85/7g33/eg12/dg51/eeg147/eg38/7g24/7ffff7ffffff7f",
  "ff7f7ffff7ffffff7ffff7g116/dg14/7g60/dfdff7fffff7ffffff7fdff7ffffff7fefeg12/dg16/7g85/",
  "dg21/7f7g33/eg13/6g35/dffff5g59/dg18/7ffff7g198/eg133/deefffffffdg21/7f7g73/cg77/dg17/",
  "dg295/edffffffdffffdeg25/eeg80/eg15/7g89/7g29/eg65/e5fffffdffff7dfffff6g11/7g203/eg12/"]

/-- Packed bitset 58 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask58 : Nat := sunMask% [
  "g106/7g23/7g24/7g27/7g28/df7g85/7g281/7ffff7g24/7g17/7ffff6g11/7g192/dfdff7fffff7fffff",
  "f7fd7f7g197/dfff7feg21/7g83/7f7ffffff7ff7f7g183/7g14/eff7g86/cg17/eg25/deg32/7g29/4g43",
  "/cg77/dg353/e6g65/7g16/eg12/77g89/7fffeg12/7g97/6g10/77g216/"]

/-- Packed bitset 59 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask59 : Nat := sunMask% [
  "g40/77g35/dg10/7g41/77g16/77fffff7g27/7g10/df7g15/df7g118/eeg12/dg52/eg147/eg38/7g29/7",
  "g10/7ffffff6g11/7g116/dg14/5g62/dff7fffff7ffffffffd7f7ffffffffefeg12/dg16/77g46/7g59/7",
  "7g47/7fffff7g21/7g13/7g69/7f7fffffffff7f7g183/7g17/7g130/deeg29/7g35/eg39/cg77/dg17/dg",
  "295/edg38/e6g65/7g29/7g42/7g47/7g16/7g12/eg12/dg16/77g35/5fffffdffff7dfffff6g10/77g216",
  "/"]

/-- Packed bitset 60 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask60 : Nat := sunMask% [
  "g11/7fffffffdfff5g13/5ff7ff5dg16/dfffdffffffffdffdg10/75f7fff7fffffffdg23/cbbf7g13/7bf",
  "ffff9bf7fffffff6bffefc9bfefffffff6fbfeffbbf7f7dff7fffbfefffffff4dffeg11/7g43/7bffffddf",
  "fdffffffffdfffffbff5ffdff5fffffdfffffff5g14/affffffffefffdg13/dffbffdg20/effffffffeffe",
  "dfeeg10/cffadg21/e2ffffffffefeg16/bf7ff7bfbfffffffffafffffeg10/7g12/bf3ffeff2ffffffff6",
  "aeg11/eaeg25/dbfbffdfbbfffffffffafaefdabacffffffffcefcffabfdffbfbffdffacfffffffffefeg1",
  "0/6ffffffffeg17/dfffffddg10/7ff7ffddg11/cfefffefffffdg17/df7g20/dfff5g13/dg45/5ffdffff",
  "5fff5fffffff5dff7fffffffffe6ffffffffcfff5g13/7ff7g15/ef6ffdffecfffffff6eeecfffffff7ff7",
  "g29/77ffffffffbbg16/bf3fff9bbg18/dg11/7fffff7ffff37ffff75g21/bg11/ef5g14/bffffffff7fff",
  "fffffeg24/bf5ffbff5fffff7ffffffffaff7g117/aaffffffffefag15/7fffff7fbbg14/effag10/bfffe",
  "fbfff7fffff6fbaffffffff6feg12/beffffffffbafdg16/bffddg10/ebfbg21/bbfdfffffffcfffcfffff",
  "ffefebefffffffffeaffffffffefeg18/3ffd9bbg14/c9g11/daeffeffffffff7ffefb3ffffffffcff2g10",
  "/af6fffffffdbaf7g13/5bfbff59bg10/afeefd8faefffffff7fef6ffaff7f7fff7f5fff6fffffff78ef7g",
  "19/ebbg22/bbbg28/aeeffafffffffbg14/ebeeefffffffffa2ffffffffcfag15/dff7ffffbbffffffffef",
  "f2ffefbag11/effefbffffffbffffbaffffffffcfeg42/7ff7bbf7g13/eabeefffffffeeff6feabfff7bff",
  "7fffbfffffffff6af66fffffffffafffffffffcfeg15/7bffff5g11/6affffcag10/6eafffefbffffbffff",
  "7fbfffffffff4ag22/efag15/7ff7g14/6ff3g14/eebfefebbf7f7ff37fefbfefffffffeaf77g11/7fffff",
  "ffdfaf5g13/5ff3ffdfbbffffffffeff2efcfbbffffffff6ffe4fefffdf7ff75fefb25fffffff4fe66g117",
  "/af6g28/7fffdff7ffffffffef6fffebg10/eae4ffebf5ffdffdfffbe4ffffffffeeee"]

/-- Packed bitset 61 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask61 : Nat := sunMask% [
  "g19/dfff5g13/7g57/7fffffffdg23/dbg16/7g35/6fffffffbfff7dg16/4dg89/dffffffffdg35/dg52/e",
  "g14/cffeg22/eag83/ag22/eeg63/cffcg13/dffedfffffffffefeg127/dfff5g62/dffff7g11/5dff7g10",
  "/7g12/5g16/7g33/efeeg10/7g59/7g36/7g10/37fffff5g21/bg13/7g65/7fffff7g11/7g117/aag26/7g",
  "43/bfff7fffff7ffeffffffff7feg12/bfffffffffbg60/bfffffffffdfffdg21/eag29/7g33/dfeg14/ef",
  "bbffffffffcg13/efffffffffdbg16/7g35/7fff7fffffff7fff7f5fff6fffffff7dff7g88/bg14/efeeg1",
  "0/ag93/cfeg119/afffffffffdg17/7g35/eg17/7fbfffffffff4g41/7ff7g32/eeffffffbg11/bg37/7g1",
  "6/7g35/eg11/77ffffe7fffffffffe6g213/eefe"]

/-- Packed bitset 62 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask62 : Nat := sunMask% [
  "g194/dg83/dg55/ag65/edg16/eg23/ag33/bfbfffffffffag37/afffffffffbg43/bg15/afeeffabacfff",
  "fffffdffcffffffffbfbg18/eg10/6g51/dg43/7g87/dffffffff7g11/7g10/7g12/dg16/7g15/ef7fffff",
  "ecg11/dg10/7g29/7fffffffffbg19/3fffbbbg18/dg11/7g11/7fffff7g35/5g23/7g33/bfdffbff7g14/",
  "bff7g226/bfffffffffbg35/bg24/bg36/ag29/3fffffbg27/dbeg16/bbg36/7g16/bffffbg10/efeeffef",
  "aeg23/7g14/dff7g20/bg23/bbbg28/bfeg26/befeg152/bbg18/eeffffffffeff6fffbffffbff7fffbg10",
  "/bf76g56/afffffag12/bfffffbffffbffffffbg72/7g15/ebfffffbg11/bg10/af7g24/7g34/6eg16/e6g",
  "10/77fffff7fffffffffee6g148/7g22/bg13/7fffffdfffffdffffe6fffffffffeee"]

/-- Packed bitset 63 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask63 : Nat := sunMask% [
  "g40/7g24/dg11/dg10/7g42/7g23/7g14/dg23/dg17/dg65/dg55/eg12/dg52/eg17/eg23/eg83/eg22/ee",
  "g51/efeeg11/eg16/eeg143/5g62/dffffffff7ffffffffdff7g10/7g12/dg16/7g23/edg22/7g59/7g24/",
  "dg11/7g11/7fffff7g35/5g23/7g35/dfffff7fffff7g11/7g117/eeg53/eg29/eg130/eeg29/7g35/eg40",
  "/eg13/7g38/cfeeg11/6g11/7g14/dff7g172/eg11/eg17/eg90/eg39/eg52/eg85/7g47/7g17/7g24/5g1",
  "6/7g35/e4fffffdffff75ffffe7g10/77g197/dg18/"]

/-- Packed bitset 64 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask64 : Nat := sunMask% [
  "g23/dg41/dg22/75fffff7g98/dg32/7g50/dg20/7ffdg31/ag53/eg11/eg17/edg22/2g27/bg23/eg31/2",
  "g23/eeg62/cg19/eg23/eg51/dg23/dg44/5g59/5ffdffffffffdg22/7g12/5g16/7g23/ecffffffffefeg",
  "11/7g57/bfbg47/bg42/5g57/bf5fffff5fffff7g238/bfffffffffbbfdg57/bfdg11/dg22/eg29/3g33/d",
  "feg11/7fffff3g24/eg11/7g16/bg21/efaeg17/7fffff7fffff6g32/bbg96/bg10/bg59/bffffffbfffff",
  "bg53/7g33/eg14/7g56/bg23/bg18/bffffbffffffbg54/7g33/effffffbf7fffff7fffbfeg35/7g52/eg1",
  "1/77ffff77g160/7g22/bg12/effffbffffdffffffbg14/"]

/-- Packed bitset 65 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask65 : Nat := sunMask% [
  "20c21cffffff2062563151156cf464704f073f4115af6f0428410fb755ddaec88d64400effffffa0f19fe0",
  "4004224006226006ffffff2c42f4ffffff2460f53151f566f6f6644ff42263f72460f62043f435f1f5aef8",
  "fc6f40ffffffffa0dfff6444f4aac8fc2264f4fffffff1422ffffffff37577f15137f4f466f17f3ff04137",
  "f46236f241a7ff737ffcc8fef0402efffffff0d03ff2402ef240a6ffe8aeffffffa0caf4ffffffa068f4b1",
  "59f5e6fcf4ef4ffca449f5af68f4e2c9f5b559f5edcdfce049feffffffa0d8ffb048f4f64efca268f4g133",
  "/dddfffdfdffeccfececcdfdffffffeccdecffddfdfffffffecceeffffffecfcffffffffeecfedeeedecg1",
  "9/cfcdd755dd564fc6d666f67644fd5646f55f44f45ffffffedcccfeccccfffffffe4dc5f645c4f664d456",
  "67c47g18/b1755f315d17ffffff615f06244517ffffff20550635d557accc8e6ff60effffffa4d41f28c40",
  "f2a44062ff406ffffff3f424g13/3f5155fff4657f6ff63f41553f60443f41443f51f7bfc8cc7f4f4fffff",
  "ffbfd07f3ff04f3f40443f604cffffffa8cb8dffffffa9f9ddb9ffbdecfdefe8cf8da8c99dace99de8c98d",
  "bffbffffffffe8c98fffffffaad99fa8f98dffffffaee98dffffffa8ebfcffffff286bf47d5ff5g12/226f",
  "f53579f52049f43559fdacc9fc6049feffffffa0dbff6c4df4224df4a2e9f4ffffff6446dcffffffe4645c",
  "75d55df6f67ef54f5f6c455fffffffe545de75555decfcdcf4555effffffe4d45f64465c7755dd66645g11",
  "5/a0c206ffffff206054b1713564f464644f442041153ff115226b673751f5fccf8c65f44effffffaff23f",
  "204f043a44046664ffffffff715ffdg13/9dd9de4f467604f0560451f6f6627715ff5fff555g18/e0d41f6",
  "0440562441566740dffffff62e6b6ffffffa2e67677f7776ff6f663ff2622e73726e6a6b3f737ffffffbee",
  "fae62e6aeg18/62e6267bf737ffffff63c204ffffffa2e054bbd99d66f464ffffffaffb9d66f484ffffff3",
  "7d955aec88c62c00ffffffffad89f26e00466c46422e204ffffffefcfdcffffffbffddfbfdd9deffcfcefc",
  "ffcefcd9dffffffafeffebfffffafcfdcefcf9effffffafdc9fafcc9cafeebeafee9cffffff28620cg12/3",
  "1731df4f46c706f0f22611dacf89e60614e35715dececcc60600effffffa4ff1f20e00ca2680f22680cfff",
  "fff22d74fffffff20715f75d557ecfdec6c5ff4a25155247144ffffff355955acd9cc605f4effffffa0d15",
  "ff8dbcc6273662af144ffffff246204ffffff246054bdf99d65f4e4646f042461152ff044f57115b5f155b",
  "fe89c64600effffffb4f21fffffffaee88c266824ffffffb9d335ffffffb1f15531d115ffffff71df353ff",
  "93535f1157fd55535d175bddd9d73d11fffffffb1d1ff31d155fbd11533f115ffffff2042f4ffffff206ff",
  "4f151f5f5f7f5e24ff46049f5f560ff2041f43551f5aeeafe644ffeg12/2048f42240f46260ffffffff30f",
  "22cffffff31f17fffffff64f46ce07f2cffffff64f4ec20713effffffbff8ace8f8ffffffffa0f03ff8f9a",
  "ca2702c227ffcffffff"]

/-- Packed bitset 66 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask66 : Nat := sunMask% [
  "204214ffffff20625631511564f464704f073f41152f6f0420410f375555aec88d64400effffffa0f11f20",
  "4004224006226006ffffff2042f4ffffff2060f53151f566f6f6644ff42263f72460f62043f435f1f5aef8",
  "fc6f40ffffffffa0dfff6444f4aac8fc2264f4fffffff1422ffffffff37577f15137f4f466f17f3ff04137",
  "f46236f24127ff7377fcc8fef0402efffffff0d03ff24026f24026ffe8aeffffffa04af4ffffffa068f4b1",
  "59f5e6fcf4ef4ff4a049f5af68f4a249f5b559f5edcdfce049feffffffa0d8ffb048f4f64ef4a268f4g133",
  "/dddfffdfdffeccfececcdfdffffffeccdecffddfdfffffffecceeffffffecfcffffffffeecfedeeedecg1",
  "9/cfcdd755d5564fc65666f67644f55646f55f44f45ffffffedcccfeccccfffffffe4dc5f645c4f664d456",
  "67c47g18/317557315517ffffff615f06204517ffffff205506355557accc8e6ff60effffffa4d41f20440",
  "f2244062ff406ffffff3f424g13/3f5155fff4657f6ff63f41553f60443f41443f51f7bfc8cc7f4f4fffff",
  "ffbfd07f3ff04f3f40443f6044ffffffa8cb8dffffffa9f9ddb9ffbdecfdefe8cf8da8c99dace99da8c98d",
  "bffbffffffffe8c98fffffffaad99fa8f98dffffffaee98dffffffa8ebfcffffff206bf4755ff5g12/226f",
  "f53579f52049f43559f5acc9fc6049feffffffa0dbff644df4224df42269f4ffffff64465cffffff64645c",
  "75555df6f67ef54f5f64455fffffff65455e75555decfcdcf4555effffffe4d45f64465c77555d66645g11",
  "5/204206ffffff20605431713564f464644f442041153ff1152263673751f5fccf8c65f44effffffaff23f",
  "204f043244046664ffffffff7157f5g13/9dd9d64f467604f0560451f6f6627715ff5fff555g18/e0d41f6",
  "04405624415667405ffffff22e636ffffff22e67677f7776ff6f663ff2622e73726e62633f737ffffffbee",
  "fae62e62eg18/22e62633f737ffffff23c204ffffff22e054bbd99d66f464ffffffaffb9d26f404ffffff3",
  "7d155aec88c62c00ffffffffad89f26e00466c46422e204ffffffefcfdcffffffbffddfbfdd9deffcfcefc",
  "ffcafcd9dffffffafeffebfffffafcfdcefcf9effffffafdc9fafcc9cafeebeafee9cffffff20620cg12/3",
  "1731df4f46c706f0f22611dacf89e20614e35715dececcc60600effffffa4ff1f20600c22600f22600cfff",
  "fff22574fffffff20715f755557ecfdec645ff4225155247144ffffff355155acd9cc605f4effffffa0d15",
  "ff8dbcc22736622f144ffffff246204ffffff246054bdf99d65f464646f042461152ff044f57115357155b",
  "fe89c64600effffffb4f21fffffffaee88c266024ffffff31d335ffffff31f15531d115ffffff71df353ff",
  "13535f1157fd55535d175bddd9d73d11fffffffb1d1ff31d155f3d11533f115ffffff2042f4ffffff206ff",
  "4f151f575f7f5624ff42041f5f560ff2041f43551f5aeeafe644ffeg12/2040f42240f42260ffffffff30f",
  "22cffffff31f17fffffff64f46c607f2cffffff64f46c20713effffffbff8ace8f8ffffffffa0f03ff8f9a",
  "c22702c227ffcffffff"]

/-- Packed bitset 67 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask67 : Nat := sunMask% [
  "f7ebfefffffffffaffffff77ffffefffefffff7b37fffffffffbaff7g26/bff76f6ff7fb26ff7b77ffffff",
  "ff66g11/ag11/7g10/73g10/eg35/7g11/77g119/eg21/efffeffeffffffbfffffffffafbg33/afffffffe",
  "fefffbg165/eeffeg40/eg28/efffffff7g14/7g46/efffffefff7g122/62g18/77fff77fffeffefff3g10",
  "/ebefff77f7g33/a66g14/eg25/efffeffffffbg10/efeg29/bfffffeg20/bebfeg17/7g13/37g10/aebfe",
  "f77g29/6g12/bfffffffff76ffefffffffffefefffffff7ffffffefffff7g11/effff7g29/66ffff7fffff",
  "77g139/77fff777fffffff7f3g11/bfff7f7f7g25/7ff7fffff77g37/6f777ffeffff7777g44/66f7ff6fe",
  "77f77f7ffffffffbfffefffffffffefeffff77fffff6g10/37g10/bg38/2fef6g13/7f6f6fffffffffefff",
  "ffffff7f7eg26/7ff77g25/7ff7ff7fef6f7f77g12/eg23/efffffeffffbg12/eg56/73g21/7f77fffffff",
  "f3f33ffffffffbfbfff777g24/bfffff7ffbfbfff77b7g29/77fffffefffffeff7f77g16/77g33/b66fffb",
  "f7g136/7g16/b3g16/7g30/7g11/7g34/7g57/eeg24/3g11/bg35/bg30/bffbfffff7ff7g13/"]

/-- Packed bitset 68 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask68 : Nat := sunMask% [
  "f7fbg24/eg56/76f7g10/bf7ffffffff7eg11/ag70/7g439/eg28/eg22/7g46/efffffeg127/eg89/aeg12",
  "2/bfbg33/b7g47/6g12/bg10/7g82/e7g157/77g25/7fff7g28/7ffffff7g37/7ff7g56/6ff7ffffffff7f",
  "f7ffffffffbg13/eg75/2fff7g230/7bg33/bg17/77g34/bfffff7fb7g45/7ff7g16/77g33/beffffbf7g1",
  "71/7g30/7g104/eeg24/3g11/bg69/bg22/"]

/-- Packed bitset 69 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask69 : Nat := sunMask% [
  "g22/77g16/bg41/bfff7f6fffff37ff7f77g569/7g71/7g213/bg127/eg17/7g170/7g11/7g139/77g64/7",
  "fffff7g53/7g45/7f7fffff7fff7f7g29/77g16/bg54/7g17/eg107/eg34/bg107/3g41/bfffff7ffffbff",
  "ff7b7g29/77g16/7g17/7g34/bf7fffbf7g136/7g65/7g209/bg25/"]

/-- Packed bitset 70 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask70 : Nat := sunMask% [
  "f7g83/7ff7ff7ff26fffff7g317/eg214/eg98/efffffeg163/3g17/7g35/beeg51/bg69/bfffeg31/3g75",
  "/eg11/eg67/eg167/7f3g15/7fff7g28/7fffff77g49/7f7g45/7ff7ffffe77ffff7g24/eg73/2fff6g265",
  "/3f3g51/bfbfffffb7g66/7g33/bfefffbf7g171/7g30/7g104/eg107/bg22/"]

/-- Packed bitset 71 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask71 : Nat := sunMask% [
  "f7g53/7g29/77f6fffffffff7f7fffffffff7eg11/ag70/7g11/7g427/eg98/efffffeg127/eg89/beg122",
  "/bfbg33/bg61/bg23/eg69/e7g11/7g156/7g15/7f7g27/7ff7fffff7g52/7g46/7f7ff6fffff77f7g22/e",
  "g75/6g19/7g51/7ff7g26/7ff7ffffffff7f77g118/bg33/bg53/bfffff7fb7g65/7g40/bg173/7g30/7g1",
  "42/bg69/bg22/"]

/-- Packed bitset 72 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask72 : Nat := sunMask% [
  "ffff1cg16/55g16/37ffef84ffffffffdfddffdf9dffff0eg10/bfffdf4fffffb7ffef0eg11/dg17/dg17/",
  "7ffecfffffffefffdfdfffcfcffdg11/dfffffdffffffdfdg16/bg17/77g20/eff6g22/7g17/6fffffb7ff",
  "efaeg261/dg10/dffeffddfdffffffffefeg27/edeeg50/eff5g15/cffffdeg10/dfffffdffffffffdfffd",
  "f7g56/dfffffddffffff8ffffe0effffffffdfbfffdffffffd17fffd07g10/eg17/ddg16/dfffefccfffff",
  "fffdffffffaccffffcfffffffffdg12/bfffffbddg11/dg17/dg15/dfffff9fdfffbg17/bg10/dg18/9fdg",
  "11/eg17/7g17/7fff9f7ffcbfeg26/dfffffdg26/eg34/7fffffffffeffeffff7ffffefeffff7eg16/7g13",
  "2/eg16/75g15/d77fff9f5fffbffffddfdffdf9cffff5g11/bfffff7fffff7g52/d3fffefbg10/d7g21/df",
  "bfffdffffffd7ffffd3g12/6g16/77g16/bffffea6g16/aeffffbg24/7g16/84g16/ddg16/9ffffc84g14/",
  "dcacffca0g17/effffd75ffeb0g11/dcg16/ddg29/eg14/cf9effffffffdfffffdfdfffffbg17/bg35/3ff",
  "ffbbfffebg36/7ffffb7fffeb7g70/bg29/bfffffbg120/37g16/77g21/bb7g10/7fffffbffffbbg22/bf7",
  "fffb37g11/dg17/dg21/9fffffbfdfffdfdfffbg29/9fdfffbg13/dg41/dfffbg11/9fdg29/dg12/"]

/-- Packed bitset 73 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask73 : Nat := sunMask% [
  "fffffeg17/7g16/3g23/bfffff3eg10/bfffff6fffffb7ffff7g70/eg132/eg303/eg102/eg37/7g76/beg",
  "22/bg76/aeeg27/bfffffbg121/eg17/7g26/eg107/eg14/eg173/7g40/bg23/7fffff7g53/3g17/7g23/b",
  "g17/7g12/6g17/7g16/bg23/aeg29/7g17/eg57/eeeffff7g17/effffff7ffff7g12/eg65/eg76/3g47/7f",
  "fffb7fffff7g70/bg29/bfffffbg121/7g58/bfffffbg30/7g177/bg44/"]

/-- Packed bitset 74 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask74 : Nat := sunMask% [
  "g153/dg11/dg10/dg17/dffffffdg18/bg39/eg25/7g24/7ffffbg262/dg17/dfdg10/eg28/dg52/effdg3",
  "8/dffffffffdfffff7g56/dffffffdffffffdfffff2g11/bfffdfffffff57fffd17g29/dg16/dfffefccg1",
  "5/eccg34/ddg119/eg35/7fffdf7fffbg34/dg260/5g15/d77fffdf5fffbfffffdfdffdf9dffff5g17/7ff",
  "fff7g53/3fffeg12/dg24/bg10/dfffffd7g12/7g17/7g16/bfffffe7g16/aeffffbg77/dffffcfdg14/dc",
  "ecffdf4g22/d75ffff5g11/dcg106/bg45/ebg36/7ffffbffffff7g100/bfffffbg247/dg21/dg11/dfdg3",
  "3/dfdg17/dg45/bg11/9fdg42/"]

/-- Packed bitset 75 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask75 : Nat := sunMask% [
  "g23/7g16/7fffffe6g22/2g11/bfffff6fffffb7ffef2eg51/dg17/dffffdg17/dffffffdg84/7g23/bfff",
  "efaeg261/dg16/ddfdg10/eg27/edeg54/5g21/eg16/dffffffffdfffdf7g56/dfffffddffffffeffffe2g",
  "15/dffffffd37fffd27g29/dg22/eeffffffffdffffffaecg33/bfdg11/dg33/dfffffdfdg65/eg44/ebg3",
  "4/dg260/5g15/dg11/bffffddfdffffbfffff7g17/7fffff7g53/3g41/bg10/d7ffffd7g12/7g17/7g16/b",
  "ffffee7g16/aeffffbg60/dg21/cecg14/dcacfffbag22/dfdffffag12/cg17/dg46/bg23/bg63/ebg36/7",
  "ffffbffffef7g100/bg235/dg39/dg11/dfdg33/dfdg63/bg11/bg44/"]

/-- Packed bitset 76 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask76 : Nat := sunMask% [
  "fffffeg17/7g17/7ffeff6g47/7g53/7ffeg18/efeg112/7g29/bg375/eg18/eg108/efffff3g23/37ffff",
  "37g52/eeg15/aeeg27/bfffffbg121/eg41/7g125/eg173/7g40/beg82/3g41/bg17/3g12/6g17/7g16/bf",
  "fffea6g16/aeg105/eeeffff7g24/7ffff7g12/eg62/eg85/bg41/7ffffb7fffff7g70/bg29/bfffffbg39",
  "5/bg44/"]

/-- Packed bitset 77 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask77 : Nat := sunMask% [
  "ffff7g13/3ffff5g12/bfcf3fefffe4ffffffbfdffdafdffd6fff2effffffefffbfefdf347fff372fef66f",
  "fffffffcg15/7ffdg14/afefff6ffcffffffff3fffffaffcff6fceffffffffefdfff7fdffffffdff2ffcg1",
  "0/cf6g18/7g21/ef6fffffffffb7fffdeffffce2effffffffde3fffdf2efffbbfffeeeeffffffffcff4g12",
  "/bffff7g12/afcfffeffff4ffffffffdffdefdffcfffffeffffffefdfffffdffcfffffdafeg153/efddg16",
  "/ddfdffffffffcfeefffffffffcg13/defedeeg24/7ffff7g12/efcfff6ffff5g18/efdeefffffffefdd7f",
  "efdfef7fff75effc77g29/7g30/7fdd7fefdceeeffe6fffffffefdcffffdfff7ffd7f6ffc66ffffffffcf6",
  "g13/3ffdfdg12/bfcd7ffffceeffffff3fd9ffbff8ec7fef6g10/c7f3fff6f7fff7f7fe87g11/edg17/dg1",
  "4/cdbfeffdfdffffffbffbg22/ddbfafffafffffffefefedffffffffeffcg17/5g12/efeg15/bfd9fdaff9",
  "ffffcbfeffffffefffffefdff5fffff7affff4ffffffffcffcg12/7g17/efcg15/7fdffdeffffcffdfffff",
  "ffffefdfff6fdffc7fffff6feg121/77g15/df5g14/ddg16/d9fdffffbfffff7g11/7fffff37ffff75g14/",
  "dg18/dg16/ef3ffffeg12/7g21/df3fffff7ffffd3ffffc7fffffffffeff6g12/7ffff7g12/afff3ffffef",
  "6g12/bfffae6feeaeg18/7ffff7g14/efecg12/bffdfdg21/cecffffffbfdffdbfdcacffeaafffffffffdc",
  "bfbfffacfffdfdffefeg12/cg12/bffffdg12/efffbg13/bg10/eefffbeffffffeffeffafffbcg36/bg17/",
  "bfff3g41/3f3fff3ffffbff3ffb7g25/7ffdg14/afdd7f6ffdefffffffffd97fafd9ef6fdfefffffffffdd",
  "7fffdfef7ffb7f2ffbeg12/6g12/bg17/efffff7ffff7ffffffbffbffbffbfffffafefffffffffeg11/bff",
  "fffbf7g10/7g13/3ffff7g12/bfff3g13/3ffbffbfffbffffbbg13/7fff7fffff37bg13/eff4g15/df7g12",
  "/efeffffffcffffffff7ffdfdfffeff7g17/effff4fffdf56fecg12/7g37/7ffdg14/bffbbffffbg11/d3f",
  "ffffbffffb3f3g11/"]

/-- Packed bitset 78 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask78 : Nat := sunMask% [
  "g23/7g16/7g30/eg16/7effff77ffeff6ffffffffcg15/7g17/bg29/eg17/7fdfffffffff2g109/eeeffff",
  "fffffcg93/afeg212/defeffeg24/7ffff7g42/effeg10/dfffffdg131/eg15/7g17/bffdg26/7fff7g13/",
  "3fff6f7fff7f7ffb7g12/dg33/dg40/dfffbfffbg21/effcg17/7g45/bfeg12/efdffdffffffag13/cffcg",
  "12/7g61/dfff7ffffe7fffff7feg140/7g46/7g17/3fffff75g14/dg37/7g47/7fffff7fffff7g12/7g17/",
  "7g16/3g28/eeeg23/7g14/effeg63/aag13/bfffbeffffffffefeg47/bg30/eg12/affffeg54/bfff3g43/",
  "7ffffffffbff3ffb7g25/7g17/bffdg26/6g13/dfffffffff7ffbff2ffbg134/7g17/bfff3g47/7fffffff",
  "bg13/effcg83/cg106/bffffbg14/"]

/-- Packed bitset 79 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask79 : Nat := sunMask% [
  "g40/7fffffe6g22/6eg16/7fffff77ffef6eg51/cg17/cffffdg11/dfffffdffffffdg37/7g38/dfffffff",
  "7g11/bfffff6effffbfffefeeg261/dg16/ddfdffffffffdfeg27/edeg54/7g20/deg10/dfffffdg12/cf7",
  "g62/ddffffffeefffe6fffffffffdfffffdffffffd7ffffd67g29/dg16/7ffffeeeffffffffdffffffeecg",
  "28/7ffffb7g12/dg33/dfffffdg34/dg32/cg17/5g35/dffffffffdbfeg14/dffdg239/7g17/5g15/dg16/",
  "ddfdffffbfffff7g17/7fffff7g53/3g17/7g21/dfbg10/d7ffffd7g12/7g17/7g16/bffffef7g16/aefff",
  "fbg24/7g35/dg21/ceeg14/dcacfffbag22/dfdffffeg12/cg64/beg17/eg106/7ffffbffffff7g100/bg1",
  "9/6g57/bg37/7g119/cg39/cg11/dfdg29/cfffffffffdg71/bg44/"]

/-- Packed bitset 80 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask80 : Nat := sunMask% [
  "g40/7g30/eg16/77ffff77g33/dg41/dg16/dfffffdffffffdg37/7g38/dffffffffeffffffffdfffffdff",
  "ffffbg19/dg32/dg41/dffffffffdfffffdg158/ddg91/7g45/eg10/df7fffdfefffff7g36/7g45/eg24/7",
  "g17/eg18/dg16/7g22/eecg16/7fffff6fffff7g18/dg32/ddbg39/dfbfffffbg24/eg17/5g45/bfeg17/5",
  "fffff7g249/dfdg71/dg52/3g39/df3fffff7fffff3g18/7g17/7g16/3g23/aefffefeg23/7g16/eeg63/a",
  "g19/eg23/cg59/efffffeg16/beg58/3g41/3fffffbffffbg107/bg19/eg57/bg29/bg54/bg23/bg23/7ff",
  "fff37g17/4g15/dg41/eg25/4g22/7g58/bg18/7g10/bg14/"]

/-- Packed bitset 81 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask81 : Nat := sunMask% [
  "g23/7g16/3g29/2eg10/bfffff7effff37ffff77ffffffffeg60/eg138/bg78/efffffeg17/eg257/7g71/",
  "7fffff7g76/eg39/eg37/7g22/aeeffff6g23/7ffffb7g117/effeg17/7g47/eg38/effeg59/eg23/eg149",
  "/7g40/bfffff7g17/7fffff7g53/3g17/7g23/bfffff7fffff7fffff7g12/7g17/7g16/bg23/beg29/7g14",
  "/effeg57/eeeffffeg17/eeg23/eg34/bg30/eg17/eg58/3g47/7ffffbfffffb7g47/7g17/7ffffbg29/bf",
  "ffffbg139/7g40/bfffffbg24/7g17/eg83/eg81/bg44/"]

/-- Packed bitset 82 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask82 : Nat := sunMask% [
  "f7fffeffffffffefffffff77g16/bg14/7g11/7ff3eg10/bfffff6ff7ffb7ffff77ffffffff66fffffffff",
  "eeag52/7g16/6f6fffbfbffff77f7g93/eeg302/eeg62/7g63/efffffff7ff7g79/beg10/bffaffeffbffb",
  "g16/ag89/bfffffbg21/bfbg21/bg29/ag17/afbg11/bfffffffffbebfefffffffaeffefffff7g13/bg17/",
  "7g11/2effeg49/eeefeg21/7g28/7g16/e7ffffff7ffff77g129/bffffffff77g13/bf7g15/7f7g13/eg10",
  "/bff67f6ffbff3g15/7g34/bf73g41/bfff767ff7ff3ff7777ffffffff7f6fefffffffefeffffff77g16/b",
  "g50/7f7f7g15/6fffffffffeg41/7ff7ffffffff7ff7g14/6f66ff7fff7f7f77fffffffffeffeg34/bg27/",
  "effeg39/bg33/bff3g47/7ffbfb7ff77b7g29/77g16/77g16/7fffffffff7g18/bfffffbf7fffbf7g129/b",
  "ffffff77g33/7g12/bg16/37ffff7f7f7fff7g63/7g35/7g27/bg71/bfbfff7f7g14/"]

/-- Packed bitset 83 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask83 : Nat := sunMask% [
  "f7g53/7g26/bfffff6g11/7fffffffff66g11/bg82/77g538/7g120/ag89/bg27/bg71/eg23/bebfffffff",
  "ffag107/efeg23/7g45/e7ffffff7ffff77g138/7g16/7g15/7f7g27/6ff6fffff3g52/7g46/7f7ff7ff7f",
  "f7777g20/efeffffff7g68/7f7g17/6g51/7ff7g26/7ff6ffffffff7f77g118/bg84/7ffbfbfff77b7g29/",
  "7g35/7g40/bg173/7g30/7g112/7g27/bg71/bfffff7f7g14/"]

/-- Packed bitset 84 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask84 : Nat := sunMask% [
  "fffffeg64/3eg10/bfffff6fffffb7ffff7fffffffffeeg81/eg15/7g94/eg438/7g82/beg13/efffffbff",
  "bg16/ag89/bfffffbg118/ebfeg17/7g13/bg17/7g137/eg153/7g13/bg17/7g15/eg13/6g59/bff3g41/b",
  "g14/7ff7ffffffff7fefeg17/7g16/bg70/eg54/7ffffffff7ff7g14/7ff7ff7fff7f7ff7g12/eg34/bg27",
  "/effeg39/bg36/7g47/7ffbfb7ff7fb7g30/7g17/7g57/bf7g137/7g46/bg26/7fff7g205/7g16/"]

/-- Packed bitset 85 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask85 : Nat := sunMask% [
  "fffffeg16/77g16/bg29/3g11/bfffff6fffffb7ffff77ffffffff6eg64/7g29/7g464/7g71/7ff7g79/be",
  "g39/ag89/bfffffbg118/ebfeg17/7g47/eg104/7g17/7g151/77g64/7fffff7g15/7g37/7g45/7f7fffff",
  "ffff7f7g10/efeg16/77g16/bg54/7g15/eg54/7g11/7g17/6ffffff7ffff7fffffffffeffeg34/bg30/eg",
  "39/bg36/3g47/7ffffb7fff7b7g29/77g16/77g16/7fffffffff7g24/bf7fffbf7g136/77g46/bg24/7g22",
  "8/"]

/-- Packed bitset 86 in the quad geo2r11neg x certificate. -/
noncomputable def certificateQuadGeo2R11NegXMask86 : Nat := sunMask% [
  "g88/6g11/77ffffffff6eg64/7g18/eg10/7ff7g525/efffffff7ff7g120/ag89/bg81/ag17/eg24/ebg51",
  "/7g11/2g108/7g16/e7g215/7fefffffbg15/7g83/7f7ffffffff77f7g170/7ff7ffffffff7g17/7ff6g11",
  "/7g203/7ffbfb7ff77b7g48/7g16/7fffffffff7g30/bf7g215/7g205/7g16/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R11NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R11NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R11NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R11NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R11NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R11NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R11NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R11NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R11NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R11NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R11NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R11NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R11NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R11NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R11NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R11NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R11NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R11NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R11NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R11NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R11NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R11NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R11NegXMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R11NegXMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R11NegXMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R11NegXMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R11NegXMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R11NegXMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R11NegXMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R11NegXMask29
private noncomputable def m30 : Nat := certificateQuadGeo2R11NegXMask30
private noncomputable def m31 : Nat := certificateQuadGeo2R11NegXMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R11NegXMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R11NegXMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R11NegXMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R11NegXMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R11NegXMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R11NegXMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R11NegXMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R11NegXMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R11NegXMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R11NegXMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R11NegXMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R11NegXMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo2R11NegXMask44
private noncomputable def m44 : Nat := certificateQuadGeo2R11NegXMask45
private noncomputable def m45 : Nat := certificateQuadGeo2R11NegXMask46
private noncomputable def m46 : Nat := certificateQuadGeo2R11NegXMask47
private noncomputable def m47 : Nat := certificateQuadGeo2R11NegXMask48
private noncomputable def m48 : Nat := certificateQuadGeo2R11NegXMask49
private noncomputable def m49 : Nat := certificateQuadGeo2R11NegXMask50
private noncomputable def m50 : Nat := certificateQuadGeo2R11NegXMask51
private noncomputable def m51 : Nat := certificateQuadGeo2R11NegXMask52
private noncomputable def m52 : Nat := certificateQuadGeo2R11NegXMask53
private noncomputable def m53 : Nat := certificateQuadGeo2R11NegXMask54
private noncomputable def m54 : Nat := certificateQuadGeo2R11NegXMask55
private noncomputable def m55 : Nat := certificateQuadGeo2R11NegXMask56
private noncomputable def m56 : Nat := certificateQuadGeo2R11NegXMask57
private noncomputable def m57 : Nat := certificateQuadGeo2R11NegXMask58
private noncomputable def m58 : Nat := certificateQuadGeo2R11NegXMask59
private noncomputable def m59 : Nat := certificateQuadGeo2R11NegXMask60
private noncomputable def m60 : Nat := certificateQuadGeo2R11NegXMask61
private noncomputable def m61 : Nat := certificateQuadGeo2R11NegXMask62
private noncomputable def m62 : Nat := certificateQuadGeo2R11NegXMask63
private noncomputable def m63 : Nat := certificateQuadGeo2R11NegXMask64
private noncomputable def m64 : Nat := certificateQuadGeo2R11NegXMask65
private noncomputable def m64c0 : Nat := certificateQuadGeo2R11NegXMask66
private noncomputable def m65 : Nat := certificateQuadGeo2R11NegXMask67
private noncomputable def m66 : Nat := certificateQuadGeo2R11NegXMask68
private noncomputable def m67 : Nat := certificateQuadGeo2R11NegXMask69
private noncomputable def m68 : Nat := certificateQuadGeo2R11NegXMask70
private noncomputable def m69 : Nat := certificateQuadGeo2R11NegXMask71
private noncomputable def m70 : Nat := certificateQuadGeo2R11NegXMask72
private noncomputable def m71 : Nat := certificateQuadGeo2R11NegXMask73
private noncomputable def m72 : Nat := certificateQuadGeo2R11NegXMask74
private noncomputable def m73 : Nat := certificateQuadGeo2R11NegXMask75
private noncomputable def m74 : Nat := certificateQuadGeo2R11NegXMask76
private noncomputable def m75 : Nat := certificateQuadGeo2R11NegXMask77
private noncomputable def m76 : Nat := certificateQuadGeo2R11NegXMask78
private noncomputable def m77 : Nat := certificateQuadGeo2R11NegXMask79
private noncomputable def m78 : Nat := certificateQuadGeo2R11NegXMask80
private noncomputable def m79 : Nat := certificateQuadGeo2R11NegXMask81
private noncomputable def m80 : Nat := certificateQuadGeo2R11NegXMask82
private noncomputable def m81 : Nat := certificateQuadGeo2R11NegXMask83
private noncomputable def m82 : Nat := certificateQuadGeo2R11NegXMask84
private noncomputable def m83 : Nat := certificateQuadGeo2R11NegXMask85
private noncomputable def m84 : Nat := certificateQuadGeo2R11NegXMask86

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [6800, 39806, 25010, 6828, 50292, 50333, 6870, 6911, 250, 38504, 185, 40507, 25150, 6940, 70700,
    188280, 70577, 70663, 7013, 211, 7034, 168366, 65832, 6986, 7068, 63810, 464, 81326, 22539,
    7109, 72651, 7097, 17271, 7157, 1061, 7477, 1287, 1175, 7257, 22855, 615, 34041, 7557, 155723,
    7360, 227390, 7391, 129310, 203133, 7440, 162925, 7695, 31979, 7813, 125086, 7433, 87607,
    7600, 7295, 509, 7353, 113297, 118683, 7715, 7772, 7781, 66286, 41148, 70743, 25902, 71012,
    7706, 81426, 880, 81659, 7993, 7733, 180763, 41225, 28935, 71042, 7168, 29624, 8134, 120664,
    8010, 18274, 8288, 151694, 69138, 8112, 34428, 7673, 129371, 44792, 158921, 18125, 8022,
    184664, 78689, 66075, 8278, 8198, 198280, 867, 8323, 8342, 101620, 167272, 8394, 76994, 8256,
    8150, 64100, 65912, 8214, 7942, 207016, 8479, 194669, 60801, 8505, 180857, 9059, 164328,
    81713, 8707, 8730, 32088, 9194, 81684, 77014, 113864, 212465, 8906, 9219, 8624, 141902, 8969,
    8982, 246324, 225659, 8643, 225665, 79860, 9046, 115352, 9674, 1558, 1593, 45309, 8810, 61492,
    113359, 18555, 99368, 86520, 34778, 160407, 206469, 42647, 9317, 11039, 46184, 26733, 10122,
    9507, 201905, 147837, 10803, 176648, 10842, 9631, 78829, 10864, 9728, 100834, 185090, 78939,
    9241, 9253, 32215, 26600, 217355, 9338, 9817, 9838, 9859, 81773, 225627, 26093, 46770, 9369,
    247478, 82177, 84926, 10997, 222402, 11055, 11057, 11081, 11839, 11116, 102528, 11135, 86084,
    82327, 172956, 11171, 11232, 42520, 10246, 106072, 10261, 11942, 101832, 10298, 10330, 120116,
    11978, 218392, 204055, 42394, 82052, 167351, 87444, 10509, 170545, 228149, 10570, 10602,
    109176, 11705, 11745, 10730, 11775, 108196, 43876, 92539, 9610, 10896, 46594, 9881, 185021,
    10934, 9897, 32494, 61639, 107060, 87851, 113919, 26696, 3195, 11861, 11212, 102438, 10160,
    11295, 9487, 164623, 174071, 29268, 168468, 26242, 34893, 183581, 11433, 101841, 10390, 11478,
    11514, 182450, 142014, 11589, 100868, 10453, 64546, 9557, 10476, 10486, 11606, 198839, 11628,
    71217, 12037, 86026, 106814, 188868, 170569, 12064, 10684, 2571, 11738, 2588, 35682, 157499,
    10764, 85131, 2671, 47240, 11804, 9593, 10828, 47704, 10922, 35352, 11918, 207425, 11356,
    11491, 129716, 12006, 122100, 11690, 18840, 103002, 79089, 246382, 12102, 12153, 229815,
    12182, 221444, 62146, 12204, 12234, 12277, 54778, 246408, 12368, 74545, 12394, 147480, 4160,
    12431, 117978, 202088, 242393, 246423, 130514, 130540, 165156, 141435, 244516, 179380, 12527,
    103486, 12550, 4384, 181127, 12601, 12687, 179307, 130770, 142690, 248427, 12853, 27165,
    12905, 12912, 12981, 13002, 13029, 13056, 251747, 13098, 244161, 13126, 245268, 62387, 162438,
    13226, 13283, 13302, 246488, 36553, 152696, 218423, 83364, 83387, 13347, 137656, 126161,
    258946, 145876, 13398, 150177, 139000, 139012, 5050, 246539, 244068, 156401, 156026, 246564,
    13649, 237361, 13705, 13752, 106943, 116573, 139198, 13814, 13833, 65677, 219653, 186056,
    193379, 193871, 216417, 238459, 103843, 261481, 169947, 13996, 14012, 245343, 14101, 171540,
    14156, 247924, 236834, 14188, 14214, 197153, 14236, 208004, 56443, 169780, 165996, 111083,
    111100, 161236, 153354, 5571, 155576, 30509, 246018, 37369, 131808, 14666, 14777, 94337,
    193409, 226739, 27517, 246683, 14874, 14881, 175223]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [232863, 246705, 5912, 14931, 166192, 14963, 153611, 132276, 204987, 236589, 15078, 246759,
    15142, 137246, 15168, 265902, 15235, 37534, 200500, 15253, 104786, 33102, 153818, 241329,
    21608, 15391, 234443, 15440, 216018, 6538, 15478, 15497, 166494, 15590, 111726, 15609, 132986,
    15641, 15663, 15669, 173470, 95154, 261414, 246888, 218104, 220568, 49582, 163898, 180456,
    133233, 15839, 261768, 173516, 105207, 182823, 162625, 15872, 246900, 155068, 76296, 15978,
    205962, 15994, 187629, 16010, 16019, 16133, 16149, 151480, 124357, 58158, 178987, 253675,
    16460, 248055, 95658, 16556, 246957, 223803, 106364, 76665, 80670, 16687, 30830, 39769,
    238715]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [22218, 77896, 44113, 22387, 44132, 22326, 25107, 115025, 16918, 292, 16956, 63922, 22677,
    68983, 97631, 17309, 6960, 70318, 65797, 150455, 76908, 25369, 22423, 59282, 25125, 311,
    59310, 17116, 64968, 22794, 22573, 63982, 7052, 17199, 22613, 17237, 64023, 274, 25168, 70645,
    180727, 79704, 31814, 22725, 59415, 66257, 22819, 17168, 27954, 38560, 50946, 80705, 18899,
    81474, 25904, 29641, 51163, 22908, 51326, 23173, 44951, 45271, 17753, 90881, 7551, 95860,
    34175, 100373, 234029, 40922, 91591, 125005, 22991, 19568, 96034, 137783, 25631, 81165,
    247461, 18242, 25392, 1358, 18060, 84635, 29909, 247341, 515, 120612, 22970, 40436, 22774,
    25520, 24290, 64068, 25876, 22927, 86061, 25920, 25712, 151003, 25321, 24134, 189764, 2783,
    23276, 76958, 9693, 71399, 222653, 174290, 19125, 8880, 106675, 164468, 19782, 26127, 35757,
    180199, 24167, 51193, 26397, 17711, 8233, 68631, 179953, 169539, 18449, 207374, 18492, 195467,
    193661, 140358, 2233, 194500, 1763, 99440, 121362, 23407, 46653, 46727, 19877, 19935, 25839,
    130185, 9386, 23466, 183293, 243805, 138472, 200120, 47463, 26936, 67114, 7964, 41134, 25754,
    19610, 9000, 51912, 213201, 99345, 121271, 2186, 204008, 38947, 98189, 26021, 26554, 46616,
    160257, 26563, 73381, 25814, 107292, 96506, 93183, 26143, 176862, 81066, 73438, 109108, 53703,
    212488, 185025, 3165, 92684, 92744, 92404, 20186, 90983, 3887, 26806, 66520, 19382, 69373,
    173188, 20357, 26889, 60588, 24761, 18803, 203172, 128647, 62055, 53426, 26970, 185421, 91665,
    18415, 34506, 229780, 84518, 102136, 183207, 114917, 44737, 98756, 33674, 17615, 18447,
    115293, 170242, 1440, 19664, 19014, 2800, 180802, 34724, 26492, 52036, 29980, 3004, 26496,
    26042, 138558, 19813, 46007, 26063, 45581, 99562, 26101, 102526, 81224, 81788, 20102, 20118,
    80972, 61719, 3080, 69306, 80046, 137428, 136900, 3807, 23493, 225451, 142321, 20390, 32668,
    102572, 221384, 26906, 73693, 102601, 176290, 88254, 107381, 47186, 4024, 47222, 82082, 46308,
    35724, 47671, 39323, 109191, 32396, 103098, 27023, 12137, 27029, 27046, 54642, 198942, 103252,
    193761, 185511, 134977, 229716, 88408, 240155, 4220, 116112, 27103, 106858, 12725, 225799,
    203028, 20677, 207687, 20713, 241041, 20729, 185792, 223847, 127030, 151563, 24869, 30291,
    4882, 27227, 13638, 178652, 55729, 232465, 247143, 205745, 36725, 190948, 241603, 143473,
    263337, 233454, 252615, 48218, 186237, 36982, 14036, 21220, 224701, 72079, 202490, 230507,
    204791, 179070, 94161, 106476, 21503, 48743, 147162, 228529, 232787, 253499, 182690, 196280,
    249631, 27535, 27541, 27555, 153674, 195236, 15280, 67657, 104842, 191476, 107023, 132677,
    243609, 41740, 21651, 67677, 186718, 244221, 49231, 6728, 247538, 253803, 30653, 57687,
    205269, 49647, 241093, 258860, 21741, 21827, 63599, 159485]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [13, 27930, 67960, 16826, 169380, 6850, 16864, 72636, 59127, 28373, 39835, 28409, 146, 28496,
    17019, 441, 28457, 28443, 65019, 17077, 6832, 97474, 135857, 28163, 40247, 22601, 149848,
    59142, 69066, 129256, 59572, 27994, 7266, 29408, 28672, 69118, 31884, 788, 173682, 28726,
    99721, 77991, 120513, 28559, 78211, 78737, 28560, 183026, 51091, 189713, 108813, 26383,
    216100, 101055, 52070, 121889, 107231, 26669]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27930, 67960, 16826, 169380, 6850, 16864, 72636, 79693, 17295, 163650, 412, 17004, 170030,
    40247, 22601, 135857, 28163, 59572, 27994, 22415, 42333, 17398, 188744, 65019, 17077, 78211,
    189713, 17642, 134164, 80786, 19136, 119229, 61695, 86157, 17043, 64256, 1154, 159575, 28005,
    23225, 8379, 19795, 23377, 77320, 20143, 86552, 28218, 146973, 28234, 160107, 32649, 19510,
    20472, 245115, 262533, 138861, 36513, 221135, 210739, 93961, 139357, 94635, 6751, 95090,
    33340]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 27930, 16864, 16826, 169380, 29123, 28373, 22273, 72636, 79693, 27936, 163650, 412, 7139,
    135857, 17295, 170030, 28457, 144, 28163, 59142, 22601, 6832, 17004, 16972, 33610, 28672,
    28044, 17077, 29408, 31884, 134269, 50391, 120535, 189713, 108813, 96007, 108826, 23225,
    80786, 32458, 121889, 119229, 26669, 28218, 28234, 32560, 182327, 86580, 32649, 54520, 115773,
    19510, 182495, 264764, 178513, 12699, 184083, 93961, 252664, 139357, 246625, 6751]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [13, 67960, 6850, 169380, 16826, 39777, 59127, 22275, 72638, 17295, 59182, 412, 163650, 188721,
    28163, 79693, 17004, 28443, 28498, 135857, 149848, 40247, 97474, 67970, 170030, 127332, 69118,
    102078, 65019, 7266, 173682, 28927, 17413, 31301, 78211, 26383, 30933, 50984, 8379, 99400,
    101055, 19136, 107231, 174690, 77320, 86552, 61695, 160107, 28997, 200214, 53382, 19537,
    20472, 182495, 178513, 103426, 244553, 88817, 139357, 94635, 257219, 6751, 30634]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [16826, 169380, 6850, 16864, 23995, 105, 16918, 292, 163650, 412, 17004, 170030, 17020, 446,
    59182, 27936, 97627, 17305, 59310, 17116, 79693, 17295, 67970, 16972, 176242, 416, 17132,
    59326, 63982, 7052, 67988, 454, 38551, 17097, 17199, 22609, 17158, 173940, 86157, 17043,
    167851, 569, 79704, 31814, 17168, 378, 27954, 7080, 65019, 17077, 134198, 87620, 17455,
    164065, 95860, 40922, 7516, 170046, 120535, 17413, 80705, 18899, 18252, 25406, 34409, 40299,
    17237, 64023, 17642, 17839, 705, 134164, 102078, 28044, 17398, 17914, 188744, 195336, 19568,
    96034, 17903, 29549, 172862, 25660, 164468, 19782, 168039, 125141, 43817, 189835, 233204,
    18150, 44737, 17711, 179953, 17615, 207374, 18492, 170242, 1440, 60877, 18505, 167911, 35317,
    66347, 32447, 125364, 18730, 3610, 10740, 1358, 18060, 34506, 102136, 19610, 9000, 18447,
    115293, 18971, 19625, 2783, 9693, 71399, 91874, 80786, 19077, 66103, 32416, 19125, 19136,
    2293, 2311, 19795, 19813, 23377, 46007, 19836, 146718, 19296, 20102, 164737, 20143, 86552,
    115394, 28218, 146973, 164771, 136900, 92404, 109124, 20186, 30094, 66520, 3446, 19382, 3916,
    127177, 121050, 115773, 65524, 18803, 19510, 145716, 121671, 19539, 38698, 20472, 185421,
    31489, 18227, 96214, 25700, 156603, 18265, 108020, 19664, 19014, 137853, 2214, 52036, 29970,
    19711, 19187, 97569, 8614, 51864, 107231, 19935, 86620, 9386, 201163, 176862, 129977, 183293,
    26669, 88082, 52233, 200120, 92684, 114571, 99578, 53000, 185236, 73671, 20415, 18789, 30225,
    206894, 35210, 18848, 140399, 134849, 206011, 12089, 117929, 20506, 27054, 20512, 245115,
    20553, 103316, 136679, 88400, 74654, 232327, 262533, 39344, 171090, 20665, 20677, 20688,
    241561, 20713, 13145, 207722, 36428, 36513, 20784, 187458, 223847, 233287, 151563, 116347,
    13371, 13416, 255954, 190834, 210739, 55729, 21107, 21135, 153156, 210387, 21381, 224701,
    247163, 64792, 139357, 94094, 184046, 21459, 204791, 27458, 249631, 197242, 245681, 238813,
    106509, 132677, 250624, 221857, 104999, 246233, 49231, 6618, 6684, 211116, 6751, 57663, 95090,
    30653, 77805, 49647, 33340, 21741, 237406, 98710, 33444, 21801, 21837, 21856, 227928, 176187,
    21910, 63599, 22015, 63679, 220257, 85557, 187208, 22047, 159485, 67901, 158893, 89559, 22115,
    239181, 22202]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [22273, 22218, 77896, 22227, 63761, 44113, 22387, 44132, 22326, 40247, 22601, 100718, 22380,
    22573, 64968, 22794, 81474, 25904, 90881, 7551, 40436, 22774, 22908, 51326, 22415, 42333,
    135896, 22458, 23173, 44951, 120612, 22970, 125005, 22991, 99440, 121362, 22677, 68983, 24134,
    23225, 22992, 189764, 8379, 156434, 23276, 76958, 170587, 26265, 60588, 73685, 53426, 39323,
    78545, 29571, 22725, 59415, 84831, 164253, 183207, 114917, 8233, 68631, 222531, 29777, 213201,
    193661, 247729, 38947, 23055, 1763, 26127, 23466, 174690, 77320, 35757, 138472, 28234, 32560,
    102572, 82082, 185456, 185566, 223682, 184083, 165440, 86930, 88817, 23664, 112889, 205745,
    23705, 72079, 224856, 262167, 27535, 49063, 212010, 244221, 253803, 241093]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22227, 63761, 42317, 41983, 23974, 50276, 167111, 23961, 70, 25028, 33972, 100718, 22380, 6927,
    178301, 50404, 22646, 44340, 22662, 675, 44577, 24099, 59277, 100170, 95896, 70916, 39990,
    100373, 91591, 77940, 6950, 24118, 86196, 34569, 66027, 86209, 24355, 120612, 22970, 51122,
    28108, 24254, 844, 23225, 8379, 208775, 23237, 144, 28498, 24069, 187735, 29509, 147527,
    183767, 1829, 168449, 18563, 961, 2675, 45997, 24655, 92277, 24423, 150364, 9423, 118510,
    46925, 81963, 52893, 44005, 4015, 130112, 185065, 31096, 127146, 170654, 93044, 44070, 99767,
    239850, 248692, 184083, 185792, 4880, 88817, 261401, 176537, 251993, 23705, 5445, 98837,
    56855, 111383, 49063, 166263, 111463, 123799, 191764, 191814, 173630, 124796]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [22273, 22218, 63761, 50276, 44113, 44132, 25028, 22601, 23961, 100718, 22573, 178301, 40782,
    28559, 167111, 59277, 64968, 22662, 24099, 72636, 68316, 7863, 100170, 100373, 68983, 247341,
    17526, 22774, 22677, 72401, 168830, 125005, 22991, 86196, 66027, 22970, 51122, 24134, 8379,
    86209, 24355, 164284, 192494, 121362, 144, 42333, 31301, 6950, 187735, 81474, 78299, 23225,
    799, 945, 28733, 32007, 136751, 168974, 170587, 99509, 22725, 25878, 44846, 84831, 32022,
    147527, 25754, 127563, 38947, 2994, 248393, 92277, 150365, 26127, 102518, 129985, 73438,
    109108, 138472, 28238, 227277, 151281, 76978, 62055, 68673, 103098, 185566, 240155, 116047,
    122522, 207687, 184083, 185792, 165440, 112889, 250819, 72079, 243730, 49063, 226872, 216156,
    153933, 84122, 221217]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [22275, 77896, 22227, 23974, 22387, 70, 22326, 40247, 167111, 22380, 22575, 6927, 24092, 120513,
    23961, 24099, 22794, 44340, 59277, 72638, 533, 120578, 95896, 91591, 22677, 515, 42020, 40436,
    68983, 34003, 84620, 125005, 22991, 24118, 34569, 120612, 28108, 23225, 189764, 86209, 24355,
    162974, 24412, 99440, 50391, 22415, 28498, 77940, 24069, 25904, 149221, 24259, 18133, 799,
    8379, 28733, 60157, 34620, 26265, 26363, 59415, 64068, 7244, 164253, 168904, 29509, 51912,
    213201, 2800, 24617, 127579, 24423, 25814, 107292, 23466, 77324, 80964, 35757, 118511, 147779,
    159103, 122079, 26889, 24780, 24479, 219233, 27029, 185456, 229716, 122408, 24869, 86930,
    4882, 88817, 260396, 226674, 23705, 158138, 128237, 262167, 43281, 244221, 220740, 206851]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [22218, 169380, 22273, 27930, 63761, 44113, 6850, 44132, 16864, 72636, 22326, 6832, 25107,
    22310, 109, 22573, 163650, 412, 17004, 170030, 27936, 97631, 16918, 292, 22601, 64968, 79693,
    100718, 22677, 68983, 16972, 22662, 17116, 17295, 67988, 28559, 178301, 7052, 28163, 144,
    31301, 17158, 80705, 100373, 31814, 50946, 247341, 79704, 7516, 17237, 22725, 17077, 31920,
    22774, 22458, 25520, 23199, 84635, 17168, 95860, 17526, 22970, 51122, 25631, 120535, 22613,
    17839, 22991, 51453, 188744, 147527, 7896, 29571, 28044, 44951, 17642, 51163, 23225, 22992,
    189764, 59912, 40299, 23276, 184802, 32057, 46727, 18892, 7964, 96034, 25878, 81474, 159575,
    43817, 31884, 24134, 9693, 164319, 125544, 35317, 193684, 1763, 46007, 121362, 19382, 18730,
    77991, 18060, 125005, 25321, 69122, 19610, 71399, 31699, 26046, 3036, 160257, 19813, 23377,
    203984, 32473, 19296, 102526, 9386, 20143, 183293, 28218, 146973, 136900, 170587, 66520,
    32668, 165064, 216283, 19510, 71678, 151281, 38698, 62055, 1350, 96212, 84518, 102136, 18265,
    164253, 7907, 24167, 32022, 26397, 68631, 146793, 25754, 18447, 80786, 19664, 193661, 38947,
    3004, 98179, 194500, 23055, 167950, 9797, 173778, 99562, 96506, 26127, 23466, 32502, 73438,
    109108, 26669, 140510, 212488, 243805, 28234, 178379, 32560, 20253, 227277, 3887, 26806,
    173188, 32649, 96884, 115773, 32327, 32688, 3588, 82082, 68673, 109191, 32396, 103098, 239850,
    240155, 116047, 245221, 171090, 207687, 20713, 13109, 184083, 185792, 165440, 223847, 190834,
    210747, 205745, 14036, 32857, 21167, 93961, 210387, 256038, 252664, 202490, 123607, 225997,
    243730, 27535, 49063, 153678, 226872, 41722, 111533, 132677, 206929, 33114, 153933, 246233,
    33187, 6751, 33200, 247538, 253803, 30653, 57687, 33263, 49647, 33340, 33350, 140125, 79567,
    187006, 33440, 21801, 145076, 21837, 38243, 58809, 223861, 235310]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [70285, 16826, 22387, 7139, 158446, 29123, 59142, 22794, 17305, 150455, 28457, 33529, 63982,
    33610, 66257, 60150, 40782, 7551, 76958, 18899, 68007, 112946, 50391, 59415, 1154, 33775,
    229780, 71066, 33721, 34408, 46653, 43931, 81332, 27954, 59282, 65946, 28608, 33686, 25904,
    90881, 84831, 8233, 98756, 33674, 115293, 164295, 222653, 164468, 99440, 51864, 20102, 182327,
    90066, 102572, 73693, 99509, 106858, 152549, 148240, 139357, 241093, 238867, 63599, 128548]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [70285, 16826, 67955, 25028, 29123, 17305, 40782, 59326, 33529, 63982, 416, 64094, 72401, 78299,
    112946, 136751, 97560, 17132, 17020, 378, 66027, 33721, 115293, 101698, 45997, 145716, 65019,
    25904, 98762, 180770, 91874, 164468, 162753, 69576, 164771, 92748, 121514, 125364, 88400,
    265512, 122522, 171110, 151563, 21302, 139357, 95090, 220933, 63599, 84142]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [70285, 67955, 25028, 29123, 188247, 7139, 158446, 59142, 59326, 274, 68805, 120628, 44155,
    150455, 28457, 64006, 31271, 64094, 40782, 44285, 59361, 60045, 17720, 136751, 378, 65011,
    112946, 97560, 1154, 33775, 78299, 7551, 64129, 25728, 33721, 33674, 162753, 125364, 33529,
    22423, 65946, 25920, 634, 64298, 98762, 34408, 180552, 91875, 222653, 164468, 92218, 69576,
    35475, 99026, 134597, 102572, 99772, 91368, 106858, 152549, 148240, 220933, 84142, 238520]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [16826, 77896, 22387, 22794, 17020, 19568, 63982, 59326, 18899, 7551, 59415, 22423, 1154,
    120612, 59282, 22415, 17309, 25904, 90881, 76958, 99440, 64023, 81332, 27954, 66257, 229780,
    8379, 51326, 247461, 34409, 8880, 164468, 46653, 35757, 69373, 127177, 40868, 17199, 18227,
    84831, 71066, 8233, 115293, 222653, 19795, 73381, 20102, 80972, 3080, 92744, 71509, 102572,
    73693, 185421, 185511, 88400, 106858, 39344, 148240, 36513, 20784, 151563, 21302, 139357,
    204791, 27541, 49231, 95090, 205269, 241093, 63599]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [77896, 16826, 22275, 67960, 22227, 22387, 16864, 22326, 6850, 72638, 44132, 97474, 115025,
    24020, 23999, 22573, 163650, 412, 17004, 170030, 59182, 17309, 292, 16918, 40247, 22794,
    17295, 22380, 22677, 68983, 67970, 44340, 59310, 79693, 454, 120513, 6927, 63982, 135857,
    50391, 28498, 173940, 18899, 79704, 91591, 38560, 515, 31814, 170046, 64023, 59415, 65019,
    50910, 40436, 135896, 24290, 91725, 29909, 27954, 120612, 40922, 42020, 28108, 81165, 17413,
    17199, 705, 125005, 17398, 41039, 29509, 8106, 102078, 78545, 23173, 134164, 29641, 24134,
    176618, 8379, 156434, 34409, 76958, 19877, 45595, 23088, 18206, 64068, 19568, 41134, 25904,
    189835, 28005, 173682, 189764, 51677, 2783, 167911, 113846, 193661, 179722, 99440, 19813,
    92404, 99721, 10740, 1358, 151003, 22991, 24348, 9000, 200161, 34720, 64414, 19125, 26563,
    19795, 46007, 60498, 208791, 19935, 20102, 20143, 86552, 80972, 115394, 200120, 146973, 20186,
    26265, 122079, 26889, 65524, 47186, 29734, 23605, 20472, 108220, 25702, 18052, 84831, 156603,
    34506, 229780, 155105, 24163, 168904, 26397, 97511, 8233, 51912, 115293, 213201, 99345, 2800,
    247729, 140358, 29980, 19136, 1763, 39020, 173760, 215959, 107231, 25814, 107292, 25839,
    30028, 96506, 20089, 174690, 77320, 35757, 212488, 3080, 138472, 10084, 160107, 26806, 3894,
    105983, 159103, 69373, 173188, 102572, 30202, 24479, 88254, 107381, 19539, 20429, 213010,
    219233, 27029, 261291, 229716, 248692, 39344, 20677, 36521, 20784, 151563, 13335, 24869,
    86930, 4882, 88817, 260396, 113507, 205745, 36851, 21216, 23705, 158138, 216456, 247163,
    139357, 135409, 139362, 204791, 30483, 242088, 128237, 27535, 15069, 94635, 104842, 70039,
    256901, 221857, 6728, 30634, 15572, 258456, 95090, 30653, 57791, 205269, 178013, 49647,
    241093, 258860, 21741, 27786, 58368, 208593, 176187, 21906, 209287, 38332, 167037, 238331]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [30847, 169380, 44113, 188721, 31260, 39777, 149848, 64968, 97627, 65797, 28443, 30873, 7052,
    127332, 22819, 136740, 24092, 90881, 23276, 80705, 19589, 668, 31301, 22725, 64256, 96125,
    84518, 60136, 201291, 40298, 23407, 31209, 17168, 28054, 76908, 118264, 1090, 24532, 81474,
    7551, 164253, 98756, 33674, 68631, 18447, 85685, 106675, 19782, 121362, 8614, 136900, 31376,
    28997, 82082, 26363, 39315, 103252, 177282, 122775, 6751, 253803, 159485, 145329, 27894]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [30847, 169380, 27921, 70, 39777, 97627, 24092, 17132, 30873, 7052, 176242, 78188, 34003,
    149221, 668, 60157, 150042, 59326, 446, 7080, 34569, 201291, 18447, 38976, 24655, 121050,
    17085, 81474, 33668, 38736, 32416, 19782, 134339, 81070, 164737, 47418, 85000, 3610, 247062,
    27054, 122408, 12612, 20713, 132516, 6751, 148791, 33340, 149100, 159485]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [169380, 22218, 44113, 64968, 446, 96034, 7052, 17132, 80705, 90881, 22725, 25369, 64256, 22970,
    76908, 42333, 97631, 81474, 7551, 23276, 121362, 17237, 17168, 28054, 22819, 84518, 23225,
    22908, 137783, 40299, 174290, 19782, 23407, 26127, 3887, 121671, 25190, 22613, 31489, 164253,
    60136, 68631, 18447, 106675, 23377, 99562, 102526, 81066, 53703, 136900, 242807, 18803, 82082,
    39315, 12137, 27054, 103252, 171090, 20713, 177282, 190834, 210739, 247143, 224701, 132516,
    132677, 6751, 253803, 57687, 33340, 159485]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [30847, 27921, 70, 39777, 31413, 188721, 31260, 149848, 17132, 25168, 72759, 31446, 137, 65797,
    28443, 44308, 41109, 78188, 24092, 31247, 31471, 38602, 107679, 60157, 7080, 17085, 668,
    150042, 64256, 96125, 90881, 149221, 137727, 125026, 201291, 98756, 134339, 3610, 30873,
    25369, 118264, 25712, 195320, 207080, 33668, 40298, 38666, 32417, 106675, 19782, 42664,
    138417, 77264, 89895, 47418, 185058, 79498, 82082, 103252, 177282, 122775, 148791, 149100,
    105690]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [32, 167726, 167111, 23961, 57, 70, 25028, 25051, 23995, 105, 44155, 137, 28900, 230, 144, 172,
    70577, 211, 28498, 126798, 17158, 173940, 43396, 185, 40507, 198, 176242, 416, 250, 16919,
    277, 25131, 38504, 293, 313, 25175, 33972, 97901, 378, 7080, 351, 77940, 6950, 67988, 63810,
    464, 454, 119826, 172766, 167851, 155324, 569, 604, 198733, 31295, 59677, 17825, 719, 723,
    189189, 184242, 141264, 188763, 614, 634, 7556, 195320, 742, 762, 125012, 18168, 1033, 38587,
    24267, 953, 64263, 1157, 17998, 1244, 43951, 66061, 86178, 1296, 65847, 1125, 120845, 1791,
    961, 2675, 164030, 1084, 24145, 1315, 1061, 113179, 1257, 1287, 102189, 1279, 170242, 1440,
    1558, 107099, 1689, 61492, 115497, 164714, 167955, 192528, 70384, 3097, 26673, 138484, 66882,
    176274, 1797, 61303, 162974, 164284, 108532, 108020, 1962, 2831, 2067, 1676, 19073, 2214,
    1702, 179864, 151869, 146544, 192353, 2307, 46744, 129644, 100455, 86682, 82217, 32480,
    224429, 78965, 3066, 241806, 3173, 3208, 80987, 11202, 150951, 211295, 109124, 90015, 109332,
    3446, 90058, 69345, 189880, 2698, 84654, 79572, 1910, 136780, 66299, 1513, 46414, 158500,
    1983, 134494, 2085, 121230, 2854, 2874, 2137, 66103, 2944, 2186, 2204, 3718, 41261, 2268,
    68124, 2293, 107739, 194759, 168952, 23348, 46616, 53538, 121336, 220602, 167342, 125628,
    92277, 24423, 25793, 84566, 32228, 35027, 207108, 26136, 232241, 149402, 3130, 3162, 3219,
    74248, 3263, 24699, 121468, 3328, 30120, 52893, 52900, 127917, 135929, 2492, 3946, 3516, 3990,
    4015, 2928, 207394, 168039, 125141, 190070, 137908, 160407, 9317, 136754, 32160, 96340, 3772,
    92823, 3366, 3887, 3430, 167406, 3957, 69373, 237268, 246382, 54606, 237450, 170768, 27054,
    248594, 12277, 251092, 194821, 251393, 256012, 4144, 4160, 88408, 170926, 248148, 4204,
    141435, 4250, 62311, 4319, 151314, 4346, 4368, 12568, 4405, 202171, 190557, 4538, 4556, 69783,
    265534, 4630, 36196, 4681, 4712, 4767, 4812, 98383, 190892, 106924, 255021, 96962, 261249,
    177394, 27315, 147358, 20918, 247131, 30321, 178672, 96978, 202359, 5098, 194179, 5123, 48008,
    5199, 160842, 213111, 241602, 5203, 211402, 5260, 5274, 244954, 5302, 177468, 201423, 5317,
    101335, 21073, 215275, 108381, 36993, 153214, 5445, 5482, 97039, 196185, 107473, 194157,
    262692, 249146, 206997, 62836, 64817, 94257, 228528, 216670, 206376, 229634, 75538, 75585,
    5788, 242643, 5808, 232573, 5868, 5889, 264840, 261967, 132201, 5932, 161502, 30553, 6083,
    6160, 111463, 211805, 224952, 199611, 256452, 106996, 198040, 63185, 181746, 169921, 37605,
    227815, 6393, 6431, 135590, 132992, 27725, 173470, 146736, 205212, 197323, 202731, 33293,
    221942, 76168, 214019, 235184, 133232, 144834, 228724, 173516, 140943, 236978, 218153, 196585,
    220174, 251567, 226145, 215578, 210596, 16018, 83826]
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-2, -1, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [6850, 16864, 23974, 50276, 39806, 6828, 114162, 107136, 39824, 28402, 65817, 91499, 188280,
    7034, 70671, 7021, 95944, 140250, 17132, 59326, 81403, 7577, 17455, 164065, 17477, 34283,
    95860, 44526, 40922, 96064, 33757, 86079, 81426, 880, 134198, 87620, 29509, 147527, 40995,
    45217, 184427, 180101, 34319, 73053, 120797, 40304, 86466, 24335, 34506, 102136, 172782,
    112928, 68040, 149978, 18892, 18206, 43494, 59828, 65389, 1823, 72670, 33644, 31489, 18227,
    71399, 60877, 10852, 10864, 167911, 19125, 35317, 42598, 100834, 32447, 179361, 219207, 9897,
    9423, 61611, 129977, 222402, 61125, 183155, 46925, 3195, 84985, 114571, 11232, 81963, 164619,
    101845, 44005, 86493, 18067, 40013, 134447, 180254, 149324, 134448, 91874, 19664, 19014,
    18538, 34716, 155378, 112392, 2170, 151851, 32416, 100770, 52036, 29970, 137560, 125562,
    142364, 115250, 179496, 19769, 248393, 127579, 19795, 86520, 34778, 23377, 121928, 19258,
    9859, 134527, 201163, 78049, 146674, 79005, 11057, 52233, 33811, 213040, 19327, 20253, 151042,
    79025, 10179, 127649, 217389, 105983, 66241, 31039, 42748, 10371, 117929, 103162, 20512,
    136946, 12342, 136679, 74654, 260468, 35996, 242024, 242042, 136409, 55062, 137441, 88596,
    165371, 116260, 152499, 47725, 13638, 110402, 226520, 224473, 222957, 48285, 200395, 153156,
    104054, 110866, 132099, 196280, 228604, 97130, 33061, 128292, 6208, 43251, 135551, 197242,
    197253, 85416, 260602]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [22227, 63761, 135855, 126881, 30886, 41992, 100718, 22380, 102078, 28044, 17237, 64023, 18252,
    25406, 17815, 117545, 97627, 17305, 71012, 7706, 50333, 6911, 79693, 17295, 1207, 7189,
    114274, 129312, 78622, 81408, 68152, 85050, 19568, 96034, 38624, 168802, 44807, 8022, 17903,
    60121, 29549, 198280, 90765, 82171, 9425, 82258, 92654, 151027, 35791, 150377, 10140, 118512,
    11918, 11356, 178495, 35937, 106943, 251993, 43103, 246705, 177869, 123799]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [16826, 169380, 27921, 67955, 30886, 41992, 158453, 25095, 100718, 22380, 127366, 126868, 18242,
    25392, 128751, 118237, 188721, 7139, 31763, 113, 59310, 17116, 50515, 59393, 97627, 17305,
    193044, 70986, 1209, 7195, 68315, 120581, 66655, 65089, 9098, 156727, 72488, 217337, 79693,
    17295, 29468, 44376, 120330, 84414, 28078, 51342, 96204, 38716, 114274, 129312, 79748, 25350,
    135958, 121716, 1632, 39006, 106423, 136933, 164629, 61895, 38624, 168802, 112377, 125163,
    34041, 155723, 78622, 81408, 121114, 117672, 225627, 80926, 182408, 90765, 138447, 11081,
    3116, 35791, 89930, 203501, 47051, 43674, 42265, 20215, 107320, 43721, 145685, 20299, 181049,
    177015, 243465, 241826, 43103, 159310, 231111, 177869, 23756, 144444, 233765, 251332, 159351,
    238106]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [63761, 33529, 169380, 67955, 22573, 100718, 135855, 126868, 7139, 102096, 41992, 29468, 18252,
    71012, 17116, 225606, 40425, 17815, 84414, 95964, 65089, 70986, 120330, 50515, 51342, 1207,
    120581, 8134, 178390, 135958, 121757, 127366, 97627, 91642, 38624, 120877, 34041, 78622,
    60121, 25350, 121114, 198777, 39006, 81788, 182408, 11081, 26669, 165033, 248438, 79693,
    43483, 7781, 112377, 129312, 81501, 17903, 102457, 127737, 61035, 96454, 80926, 90765, 82171,
    9425, 226631, 42265, 20215, 68152, 26242, 107320, 96848, 20299, 61895, 178495, 177015, 237103,
    204401, 153188, 231111, 177869, 178075]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [22227, 30871, 16826, 27921, 22575, 22380, 127366, 126881, 188721, 100754, 30886, 84414, 25392,
    7706, 59310, 50616, 91515, 117545, 29468, 25438, 66655, 193044, 44376, 59393, 38716, 7189,
    68315, 29624, 65364, 121716, 40031, 126868, 17305, 70328, 168802, 34323, 155723, 81408, 44807,
    79748, 117672, 1632, 79787, 107231, 225627, 20059, 10004, 80046, 89930, 17295, 70743, 25385,
    114274, 125163, 22755, 29549, 136331, 155451, 125321, 87768, 3116, 151027, 35791, 150377,
    216898, 43674, 10160, 42265, 136933, 92901, 145685, 20299, 85050, 181049, 35937, 136429,
    243465, 43103, 219839, 112758, 33321]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16826, 169380, 158453, 25095, 188721, 7139, 50440, 44410, 79693, 17295, 221320, 86138, 29468,
    84414, 59310, 17116, 22415, 42333, 50333, 6911, 72381, 95, 17004, 170030, 80688, 64050, 72636,
    127366, 31763, 126868, 113, 50515, 59393, 95948, 140254, 39824, 28402, 44376, 120330, 28887,
    77909, 39894, 50340, 17020, 446, 17526, 42020, 33757, 86079, 81403, 7577, 72706, 59538, 33568,
    156352, 399, 169965, 81426, 880, 78299, 149221, 193044, 70984, 140262, 68315, 201684, 120581,
    66655, 65089, 43483, 25385, 1209, 7195, 34041, 155723, 183709, 179855, 147566, 120348, 231712,
    51458, 170162, 29509, 147527, 81040, 43494, 59828, 135958, 121716, 194486, 105924, 18892,
    28078, 96204, 18206, 68402, 32064, 120797, 24321, 114274, 29481, 129312, 77131, 65389, 121114,
    117672, 1823, 1486, 200144, 198077, 9098, 137853, 2052, 2105, 72488, 45759, 19711, 121014,
    196923, 19842, 134496, 134527, 176726, 106758, 77336, 47436, 79005, 35764, 80052, 115550,
    35818, 121494, 203464, 122010, 175892, 60747, 43449, 1049, 44971, 44849, 120803, 164295,
    85685, 10852, 18513, 34716, 1632, 156727, 2170, 42598, 164915, 217337, 39006, 115250, 179496,
    121409, 89827, 101093, 80926, 115479, 179361, 219207, 80017, 78049, 182408, 109244, 89895,
    87829, 61125, 183155, 61733, 3116, 147663, 33811, 89930, 190206, 134597, 164795, 47051, 43674,
    20215, 221396, 164619, 69595, 127649, 53911, 26211, 149431, 121994, 54475, 107320, 43721,
    39097, 145685, 11382, 118741, 101845, 20345, 35560, 10371, 91009, 82037, 194773, 181049,
    165109, 170841, 54730, 152327, 12472, 4299, 177015, 242034, 122408, 122522, 88604, 47725,
    98390, 204401, 110400, 140741, 206073, 160821, 255553, 262302, 229976, 101288, 241836, 194537,
    56068, 48285, 157186, 263598, 252501, 43089, 171567, 228433, 234253, 212199, 48731, 228572,
    193962, 262410, 166104, 132099, 228604, 219839, 243195, 230112, 135499, 228640, 177859,
    123731, 171949, 144444, 195143, 135551, 94774, 233791, 251332, 76106, 15681, 87069, 133222,
    49591, 238106, 230241, 230767, 223347, 156216, 49749, 180532]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [39806, 6828, 27921, 67955, 23974, 50276, 33529, 30871, 30886, 41992, 135853, 126883, 34517,
    72887, 188280, 7034, 40425, 91515, 81775, 11837, 29377, 63987, 40995, 38624, 168802, 45217,
    78678, 187331, 25739, 187345, 113188, 125033, 79748, 25350, 86394, 227400, 167911, 35317,
    90765, 35791, 20253, 105983, 136946, 35996, 243465, 104054, 231111, 128292]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [33544, 118218, 33529, 30871, 23974, 50276, 27921, 67955, 135853, 126883, 267, 22713, 65832,
    6986, 167820, 64990, 80673, 44243, 31271, 41109, 18326, 98964, 81775, 11837, 29377, 63987,
    40425, 91515, 85838, 22748, 24500, 95990, 38624, 168802, 78678, 25739, 113188, 125033, 79748,
    25350, 86394, 227400, 9972, 130022, 53788, 53022, 255442, 261660]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [39806, 33529, 67955, 23974, 50276, 27921, 6986, 41992, 135853, 98123, 100718, 7034, 22573,
    167820, 128751, 115128, 22343, 63987, 34517, 40425, 31271, 64990, 85838, 95887, 11837, 44243,
    95990, 91642, 38624, 112340, 189741, 184167, 135913, 25739, 113188, 125033, 25631, 25350,
    227400, 167911, 35317, 130022, 20253, 105983, 164836, 255442, 254834, 231111, 128292, 264562]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [6828, 30871, 27921, 23974, 50276, 67955, 65832, 30886, 126883, 78281, 22380, 188280, 22575,
    64990, 34058, 118237, 24005, 29377, 72887, 91515, 167820, 41109, 22748, 61277, 81775, 80673,
    24500, 70328, 34534, 18351, 168802, 17351, 124885, 78678, 25739, 125033, 79748, 81165, 86394,
    167911, 35317, 9972, 20253, 164806, 105983, 82652, 261660, 243465, 242348, 104054]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [100718, 33529, 50276, 67955, 23974, 39806, 169380, 25095, 7139, 41992, 135853, 6986, 29468,
    44410, 28402, 221320, 31271, 95948, 42333, 84414, 31763, 79693, 7034, 140250, 64050, 50515,
    17132, 17116, 120330, 128751, 7581, 72636, 22573, 33757, 70916, 115128, 65089, 51342, 18242,
    86079, 72706, 127366, 43483, 78622, 184427, 34517, 113188, 70986, 97627, 40425, 81426, 91642,
    40995, 1209, 34041, 120581, 73053, 169965, 118282, 24321, 189741, 96064, 135913, 115040,
    135958, 85838, 18892, 43494, 129312, 120877, 81501, 201684, 25350, 121757, 239007, 149374,
    222402, 11081, 24290, 96034, 7781, 44971, 120797, 38624, 86485, 87620, 189822, 120350, 147527,
    227400, 180790, 10852, 167911, 35317, 115250, 134527, 101093, 80926, 219207, 182408, 90765,
    82171, 109244, 96294, 3116, 248438, 105983, 256255, 101845, 60747, 95990, 45217, 112340,
    112377, 59828, 102136, 121114, 117672, 121716, 1823, 121120, 200144, 164346, 9098, 19014,
    137853, 2170, 100770, 125562, 39006, 179496, 248393, 61035, 19258, 96454, 11808, 61611, 11057,
    52233, 33811, 46925, 203501, 20215, 20253, 73947, 121952, 79025, 164619, 230388, 203464,
    107320, 96848, 20299, 3906, 61895, 40153, 82037, 181049, 12342, 147484, 242042, 125963,
    193854, 177148, 165371, 98390, 204401, 249046, 131203, 188427, 255553, 262302, 55984, 106604,
    104054, 30385, 227024, 234253, 212223, 252730, 228572, 14818, 231111, 132099, 97130, 263682,
    199533, 177869, 144444, 259570, 233765, 140012, 77751, 222305, 135660, 238106]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [72401, 6850, 17271, 113, 188721, 126868, 59326, 98123, 81403, 91516, 95887, 95860, 8134, 23215,
    31255, 91663, 102096, 178390, 102457, 95964, 201887, 9859, 9425, 176724, 32272, 39824, 31489,
    233204, 71399, 10864, 19125, 137560, 121014, 145637, 9241, 92303, 32057, 86620, 81788, 78049,
    226631, 11918, 130229, 10371, 122021, 35996, 122522, 237103, 47725, 110402, 176307, 153188,
    216560, 48804, 135551, 140033]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [16826, 72401, 17295, 188721, 22343, 28887, 72381, 98123, 134147, 22415, 81403, 95860, 86138,
    225606, 102096, 59538, 31255, 880, 187366, 66655, 95887, 68402, 7195, 114274, 155723, 183709,
    51458, 65389, 80017, 176726, 39824, 44243, 80688, 45072, 28078, 51090, 45163, 184167, 115136,
    29509, 207381, 194482, 72488, 154631, 217337, 179361, 78049, 61125, 61151, 130022, 43674,
    118741, 10371, 175892, 164836, 165109, 255442, 152327, 177015, 122522, 47725, 110402, 153188,
    135551, 230241]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [95797, 29123, 22343, 28887, 98123, 134145, 118234, 91516, 141802, 102096, 8142, 23215, 31255,
    68402, 145483, 66655, 34372, 91754, 22464, 95887, 95964, 7195, 178390, 102457, 72488, 112358,
    81199, 176724, 32272, 51090, 17720, 96005, 66286, 45163, 150487, 79860, 117744, 47268, 217337,
    121014, 127594, 81788, 136789, 9425, 138447, 101148, 130022, 226631, 96710, 121473, 130229,
    164836, 54076, 165109, 152327, 110379, 152959, 153188, 56697, 226012, 123798, 140033]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [16826, 114162, 113, 188721, 72381, 6911, 28887, 17295, 134147, 95860, 126868, 59310, 22415,
    81403, 29377, 59326, 59393, 880, 225606, 66655, 23215, 39824, 7195, 114274, 155723, 65389,
    194486, 72488, 45759, 121014, 81199, 176724, 80688, 28078, 68402, 45163, 125163, 183709,
    29509, 32416, 42598, 217337, 196923, 9859, 179361, 86620, 80017, 78049, 138447, 79005, 89930,
    43674, 10371, 165109, 54730, 152327, 35996, 177015, 122522, 90348, 47725, 110402, 48804,
    135551]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [22380, 30871, 23974, 27921, 50276, 6828, 16826, 158453, 188721, 30886, 126883, 65832, 84414,
    50440, 39824, 86138, 140254, 41109, 22415, 29468, 113, 188280, 17295, 95944, 80688, 59393,
    59326, 59310, 44376, 81407, 118237, 72636, 22575, 86079, 34058, 39990, 66655, 38716, 33757,
    25392, 33568, 126868, 25385, 180101, 81408, 78678, 193044, 72887, 17305, 91515, 70328, 880,
    7195, 45217, 155723, 68315, 34319, 399, 59976, 120787, 18351, 44526, 17351, 72430, 121716,
    22748, 18206, 114274, 59828, 22755, 34331, 140262, 79748, 40031, 225627, 32525, 89964, 11232,
    25520, 19568, 70743, 1049, 168802, 24321, 18075, 134198, 147564, 43580, 29509, 86394, 1464,
    167911, 34716, 35317, 42598, 80926, 10004, 87831, 79005, 61125, 3116, 35791, 150377, 89930,
    53732, 190206, 20253, 164619, 109313, 43449, 24500, 34534, 40995, 43494, 125163, 34506, 65389,
    135958, 121114, 117672, 102322, 1486, 164360, 134448, 1632, 112392, 2170, 72488, 52036, 19711,
    179496, 127579, 125321, 121928, 87768, 9859, 201163, 9423, 78049, 138447, 46882, 84985,
    216898, 43674, 42265, 30080, 127499, 53911, 136933, 105983, 145685, 31039, 185182, 11413,
    101845, 122008, 53062, 12098, 177015, 242024, 136409, 88604, 36300, 157710, 36313, 47725,
    243465, 226520, 152974, 47949, 255553, 143400, 262302, 186096, 241836, 56044, 158799, 254544,
    43103, 234243, 228572, 48830, 244400, 166104, 219839, 48920, 252189, 188509, 128292, 104707,
    251332, 189442, 159351, 140078, 158229, 83811]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [34003, 16864, 7157, 31763, 7139, 127366, 17132, 78281, 7577, 40430, 61277, 40922, 29624,
    146813, 158437, 45133, 100754, 65364, 136331, 25438, 1629, 11057, 35766, 151027, 115714,
    28402, 18227, 18150, 71399, 18538, 2052, 70359, 19125, 100834, 78939, 127597, 45595, 88082,
    33811, 80046, 127649, 73959, 72535, 92901, 11356, 136946, 122408, 136429, 79266, 226662,
    48285, 132099, 228604, 175677, 112758, 33395]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [169380, 34003, 79693, 7139, 24005, 77909, 95, 78281, 25281, 42333, 7577, 40922, 221320, 50616,
    100754, 156352, 158437, 81426, 65089, 41368, 61277, 32064, 1209, 129312, 34041, 179855,
    231712, 1823, 147663, 35764, 28402, 80673, 64050, 78736, 96204, 23154, 125065, 124885, 51074,
    147527, 9098, 156727, 121205, 222663, 105920, 212333, 219207, 9972, 183155, 33811, 69595,
    127649, 164806, 121494, 107320, 181049, 170841, 261660, 4299, 122408, 48285, 132099, 228604,
    112758, 233791]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [169380, 31763, 107136, 7139, 95, 50333, 77909, 79693, 25281, 40922, 127366, 17116, 42333, 7577,
    63987, 17132, 50515, 81426, 50616, 65089, 146813, 28402, 1209, 129312, 34041, 1823, 198077,
    9098, 2052, 105924, 98797, 35766, 64050, 96204, 32064, 112377, 125065, 179855, 147527, 91874,
    10852, 156727, 2105, 134527, 182408, 11057, 183155, 88082, 147663, 33811, 203501, 127649,
    107320, 136946, 181049, 170841, 12472, 4299, 122408, 193294, 226662, 48285, 132099, 228604]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [63831, 39777, 24005, 77909, 78281, 25281, 128744, 40430, 100754, 34260, 29624, 146813, 158437,
    32064, 81385, 119796, 113030, 65089, 76882, 25438, 61277, 1209, 65364, 136331, 9098, 45652,
    98797, 35764, 115714, 78736, 38602, 30935, 41148, 125065, 81353, 9046, 89794, 156727, 2052,
    150502, 92296, 9972, 80046, 151027, 73623, 203501, 47006, 164806, 72535, 162990, 92901, 35080,
    24435, 170841, 4299, 139142, 47931, 251992, 41637, 104561, 112758, 33395]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [63761, 67955, 169380, 100718, 25028, 6850, 33529, 41983, 24055, 23995, 33972, 44155, 22713,
    17132, 97627, 6950, 40782, 211, 41992, 17020, 67988, 72401, 17158, 17271, 17097, 144, 79693,
    120535, 22609, 86157, 80705, 7781, 40995, 91663, 38734, 1350, 96212, 66027, 86493, 43411,
    102096, 184599, 7695, 96064, 155324, 31920, 115128, 124947, 102124, 22970, 68018, 119006,
    87620, 129310, 17455, 17436, 112847, 17381, 234029, 100170, 50552, 25539, 81659, 7257, 7530,
    234476, 113179, 17477, 96034, 81426, 44971, 78299, 113031, 72887, 112340, 25702, 23225,
    188763, 146793, 7942, 151694, 17984, 17526, 24254, 137774, 233204, 98762, 23019, 96005,
    101693, 23215, 8061, 146813, 821, 136751, 147527, 73096, 18252, 38624, 1125, 18060, 8134,
    43951, 43817, 18265, 17903, 17914, 799, 60121, 29562, 17951, 95988, 120797, 120877, 87432,
    17825, 184230, 102136, 178390, 29481, 1147, 51234, 222614, 73053, 96413, 168974, 79860, 51939,
    45997, 23377, 187409, 8614, 10842, 164407, 180790, 60801, 9693, 125232, 47307, 121014, 248393,
    86520, 24655, 213236, 81628, 8624, 26602, 109101, 9817, 121147, 129514, 179043, 2752, 164295,
    209262, 164319, 1558, 167911, 102209, 35317, 3718, 19136, 32458, 25660, 125562, 105920,
    115250, 121287, 168952, 92277, 32057, 96848, 107336, 30139, 10330, 96367, 26274, 40137, 69645,
    76978, 2588, 145731, 68687, 80786, 19664, 19014, 137853, 32090, 155388, 19077, 2862, 2874,
    19155, 142364, 23055, 26046, 102240, 10922, 19905, 19941, 10969, 154692, 222402, 165011,
    26669, 118510, 165033, 129673, 69576, 248438, 52795, 11295, 96708, 79025, 3916, 256255, 53243,
    69244, 213070, 54312, 3644, 38877, 211335, 2012, 19065, 108548, 53613, 81788, 96515, 117839,
    9425, 176724, 77336, 183293, 140510, 115394, 3099, 61165, 176282, 35475, 102436, 226631,
    11918, 53869, 174071, 3816, 92823, 112518, 32609, 121514, 135921, 44005, 3950, 4015, 34909,
    54076, 185236, 125366, 220800, 100868, 12004, 185251, 12017, 20415, 151259, 53291, 176290,
    11649, 138269, 122385, 128822, 40815, 211316, 112440, 134413, 212813, 237071, 18517, 60446,
    2085, 96294, 52233, 26673, 33811, 80987, 246354, 28238, 52766, 66472, 134597, 137428, 20165,
    92456, 9465, 127498, 121473, 71529, 197620, 35551, 195058, 96842, 101845, 243628, 19429,
    96884, 142014, 170630, 152098, 66635, 24803, 27046, 12259, 231313, 136956, 229850, 257875,
    231331, 82783, 12342, 242393, 263932, 165156, 136982, 71771, 210940, 74706, 180053, 116145,
    232327, 4350, 169434, 136395, 222696, 125963, 130732, 114677, 193854, 248758, 122522, 171075,
    171110, 261950, 204260, 136149, 208892, 248770, 126083, 241041, 240407, 248817, 36410, 181334,
    152579, 135209, 36521, 110196, 13302, 13380, 248852, 255954, 171296, 106880, 219575, 55629,
    204355, 62573, 210747, 157826, 246539, 218792, 106943, 224448, 249046, 202357, 21167, 97701,
    162510, 98837, 37034, 241663, 196185, 14226, 206621, 228494, 263306, 250383, 161106, 78477,
    106176, 223086, 104116, 176067, 14355, 111083, 131706, 97066, 262683, 5571, 111112, 123319,
    237320, 37347, 111182, 114932, 97720, 144221, 56697, 249146, 104360, 148519, 14777, 146080,
    193409, 209741, 111309, 75538, 37380, 111348, 72173, 98857, 97130, 212982, 177818, 211751,
    132245, 14949, 14980, 33063, 101449, 248869, 15142, 248894, 23756, 33087, 188167, 119142,
    132544, 171976, 111533, 100085, 67604, 132591, 169921, 197242, 144477, 209012, 70039, 216176,
    99182, 230597]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [128414, 72312, 244477, 205127, 105040, 6618, 192995, 98657, 6630, 212111, 243377, 124175,
    212718, 230231, 43344, 211116, 169283, 140012, 95116, 205991, 205204, 149712, 172211, 247229,
    33279, 246888, 133213, 245017, 49582, 154327, 111778, 140033, 221096, 220933, 186855, 33330,
    189011, 259647, 49720, 261784, 175502, 15994, 133471, 105332, 230980, 166701, 174932, 259427,
    191897, 198295, 124357, 182067, 148962, 105495, 58171, 133589, 145076, 21837, 166818, 33459,
    95612, 16441, 21910, 248658, 239138, 21939, 232712, 140129, 187074, 38243, 207307, 231676,
    200060, 23906, 41914, 24988, 246987, 127316, 248951, 105690, 187208, 192149, 38332, 22047,
    154509, 238881, 202922, 187673, 202937, 65771, 244832, 167037, 179711, 38386, 223861, 38400,
    241764, 40221, 265610, 38435, 196828, 239181, 226335, 248968, 167097]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [70285, 32, 27930, 6800, 6832, 29123, 44113, 22273, 158446, 38495, 64968, 44189, 22601, 40507,
    38504, 102053, 292, 109, 254, 178301, 44285, 412, 77940, 17116, 7139, 16904, 59361, 28559,
    28900, 70663, 188247, 464, 227390, 22677, 91516, 180723, 31763, 31271, 44336, 17004, 17077,
    7109, 91705, 22573, 170046, 7068, 95860, 112946, 64129, 33721, 151814, 17720, 84635, 245561,
    233156, 33674, 60174, 8112, 378, 7754, 64298, 51453, 18274, 8214, 96111, 95964, 8256, 7189,
    91846, 7477, 17861, 69122, 91958, 173778, 92357, 150365, 18892, 180763, 50946, 45133, 1325,
    81474, 51122, 196897, 180770, 1888, 108892, 78939, 46727, 99536, 19296, 96506, 102526, 61639,
    164771, 32560, 19382, 11478, 39304, 32396, 85838, 17789, 7673, 18447, 222539, 8486, 180552,
    102687, 71399, 101702, 10864, 45685, 134670, 212465, 32150, 26127, 207108, 71483, 20069,
    129985, 11008, 3046, 11081, 141417, 53762, 26733, 11171, 26746, 178379, 99026, 92726, 92748,
    20235, 23113, 74276, 202032, 99045, 88114, 66520, 122021, 10390, 122037, 32649, 41517, 3529,
    92971, 28262, 11705, 151281, 121651, 170710, 9593, 91368, 229815, 194821, 190477, 260201,
    179380, 171090, 130852, 237626, 190834, 110402, 178672, 178699, 245343, 93961, 128255, 65741,
    234740, 28339, 163898, 95248, 262821, 255776, 111940, 252912, 201495, 33440, 248376, 235259,
    253681, 180156, 84142]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [6829, 187309, 59326, 22218, 22662, 64006, 22464, 39806, 68805, 90900, 7896, 65832, 7600, 28457,
    28163, 79704, 91615, 81332, 25878, 91868, 34351, 51060, 68631, 34454, 40664, 85110, 82082,
    7097, 22423, 60045, 33684, 168830, 7993, 167272, 204045, 32223, 19243, 9830, 26101, 54408,
    141297, 227277, 34893, 3588, 12153, 12601, 29281, 93878, 123042, 95078, 57687, 95122, 33350,
    89298]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [167726, 23961, 6829, 28402, 50276, 23974, 39806, 313, 167851, 22464, 40425, 59326, 90900,
    70916, 416, 169338, 29468, 187735, 50881, 31295, 95797, 60206, 25878, 45217, 96227, 81713,
    164468, 40664, 96454, 54408, 3087, 10122, 19327, 115731, 21182, 95122, 174916]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [33945, 6829, 50276, 187309, 64006, 167851, 22464, 40425, 39806, 90900, 22218, 95797, 187735,
    70916, 7898, 68805, 79704, 91615, 28163, 68080, 45217, 68631, 25878, 91868, 84478, 51399,
    184731, 34454, 122357, 63946, 60206, 60045, 174482, 96227, 99562, 34893, 71362, 214974, 29281,
    249465, 93878, 123042, 95078, 57687]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [6828, 50276, 313, 22218, 59326, 64006, 39806, 446, 40425, 90900, 65832, 70916, 7360, 7896,
    79704, 169338, 28163, 416, 63810, 187735, 7080, 45217, 25878, 91868, 33684, 203133, 22991,
    25350, 145716, 185, 145462, 68631, 81713, 2944, 164468, 32215, 32044, 19237, 9838, 10122,
    26242, 34893, 97686, 3588, 82082, 12153, 103486, 214974, 15641, 33350, 89298]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [167726, 32, 23961, 167111, 29123, 39806, 23974, 50276, 28402, 38504, 293, 7139, 7052, 31209,
    98123, 40425, 126798, 145450, 7034, 313, 277, 91516, 29468, 31271, 169965, 187735, 22464,
    63810, 50340, 17116, 254, 44336, 120330, 70916, 34041, 31763, 118234, 173940, 454, 167851,
    40947, 127366, 146669, 154581, 604, 65089, 22573, 1037, 135913, 113188, 95948, 24321, 125012,
    42333, 60747, 95887, 51342, 189741, 129312, 198733, 31295, 115040, 167231, 185, 50515, 43483,
    91642, 201684, 70344, 78622, 953, 233156, 121757, 95964, 102189, 1325, 1257, 50881, 51122,
    135958, 42204, 112358, 115499, 32272, 11081, 118298, 18892, 120845, 17720, 1084, 112377,
    91806, 120350, 2735, 1845, 179864, 66341, 194759, 96454, 150365, 102526, 232241, 90765,
    149402, 47495, 96726, 20299, 109031, 90058, 130229, 85838, 1157, 66286, 45217, 1234, 59828,
    38644, 115136, 18168, 121120, 164328, 10852, 10864, 1969, 185293, 34716, 2944, 2247, 18555,
    61035, 39020, 183564, 8969, 125672, 84566, 115507, 207108, 61611, 182408, 3087, 115413, 46925,
    130044, 121952, 115561, 164619, 115731, 230388, 109403, 203466, 160468, 85050, 248991, 101261,
    119403, 4144, 130550, 135061, 198662, 188052, 177148, 181206, 237103, 229757, 106105, 96962,
    110383, 176307, 255726, 158077, 104054, 191102, 116877, 252730, 150726, 48804, 216670, 231111,
    132099, 156987, 235055, 132386, 123648, 177869, 75697, 243572, 133014, 213939, 243123, 235184,
    133232, 203308, 135660, 218163]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [70285, 6800, 158446, 44285, 64958, 188247, 146639, 64994, 230, 42002, 7398, 95860, 176242, 416,
    7070, 70663, 40507, 33759, 178301, 464, 378, 96227, 196897, 9631, 71399, 127563, 97584,
    145561, 129909, 96506, 26127, 86620, 130185, 20069, 61639, 98034, 170517, 107320, 19382,
    106085, 110402, 245343, 95078, 246116]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [57, 25051, 22343, 70, 158446, 135853, 464, 188247, 16919, 176242, 81501, 230, 221320, 216257,
    43396, 70577, 42002, 378, 141802, 40507, 961, 1279, 150487, 614, 80926, 130185, 136789, 3208,
    64263, 1791, 119685, 170242, 61358, 200144, 108020, 151869, 185005, 192353, 2307, 108099,
    97584, 125141, 127594, 11808, 29818, 101148, 3116, 203501, 130022, 20253, 107320, 53022,
    28147, 61895, 4250, 152327, 151314, 108239, 226008, 224952, 144444, 63185, 123798, 77751,
    196600, 196615]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [70285, 25051, 184571, 6829, 158446, 188247, 239198, 91791, 44285, 42002, 7070, 7398, 150487,
    70663, 176242, 1279, 81501, 80926, 3208, 150370, 22343, 68787, 40304, 7189, 96227, 84635,
    146914, 196897, 129561, 1945, 127563, 1646, 97584, 98026, 127594, 96506, 26127, 29818, 130185,
    136789, 113919, 203501, 178379, 99026, 73947, 107320, 106085, 109892, 209949, 160631, 233364,
    108239, 133295, 196615]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [16864, 25051, 70, 135855, 168394, 16919, 464, 44285, 59326, 81403, 70663, 176242, 230, 28044,
    416, 378, 40304, 150487, 43396, 40507, 1207, 1279, 81501, 614, 1689, 201887, 80926, 3208,
    64263, 1791, 961, 31489, 1287, 723, 170242, 136812, 71399, 108020, 46414, 45351, 151869,
    137560, 154682, 179496, 192353, 2307, 125141, 86620, 176862, 61639, 113919, 114571, 47051,
    20253, 107320, 3446, 167406, 122021, 4250, 151314, 165371, 110402, 108239, 5445, 132160,
    224952, 63185, 231997, 37625, 77751, 196615, 178075]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [70285, 32, 6829, 6800, 39806, 50276, 22273, 28402, 158446, 29127, 95797, 64968, 22601, 146639,
    109, 102053, 42002, 22464, 64994, 44285, 7139, 187735, 63944, 28559, 188247, 22573, 178301,
    72636, 7398, 70916, 31763, 254, 40425, 84635, 95860, 112946, 167851, 50340, 91516, 102083,
    91526, 170046, 44336, 96227, 84478, 64129, 31295, 91615, 7070, 1037, 245561, 84367, 51399,
    44682, 96111, 7898, 70663, 31271, 29468, 95948, 45217, 51453, 87652, 69122, 206279, 85838,
    95887, 18884, 95964, 120845, 17720, 33684, 50881, 196897, 64298, 28022, 233156, 34454, 8112,
    96454, 122357, 17116, 198, 68787, 180763, 60206, 7189, 146914, 9631, 121757, 101702, 1945,
    91958, 212465, 145561, 32150, 40664, 150365, 102526, 61639, 19382, 134791, 11478, 109191,
    66286, 129312, 51122, 42204, 2735, 164328, 129830, 173721, 1969, 127563, 141861, 134670,
    19795, 183564, 84566, 96506, 26127, 207108, 130185, 182310, 20069, 3046, 11081, 54408, 3087,
    26733, 96634, 178379, 99026, 118519, 113411, 121952, 115731, 74276, 29866, 159037, 154773,
    114576, 101237, 11356, 61807, 98824, 11978, 117919, 122037, 26303, 28262, 122136, 12062, 4050,
    118364, 35247, 91368, 71362, 130550, 260201, 135061, 188052, 249465, 255671, 4880, 96962,
    176307, 239534, 245343, 93961, 211528, 255750, 177554, 65741, 95078, 133014, 95122, 213939,
    218163, 105285, 174916, 24955, 98726, 248376, 209085, 180156, 112248, 84142, 97455]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [27930, 33945, 38504, 22310, 44113, 187309, 17004, 59361, 64006, 22677, 59359, 68805, 17861,
    18274, 92357, 6832, 7109, 7754, 50946, 174482, 68080, 91868, 8214, 119203, 151527, 40071,
    46727, 19296, 11937, 32649, 237626, 110400, 94121, 101597, 235259]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [23961, 23974, 167111, 38504, 176242, 43483, 212451, 127366, 185, 63810, 68080, 176618, 91791,
    129561, 10864, 19109, 97584, 98026, 59359, 112377, 127431, 70344, 8010, 167231, 189782, 97923,
    68051, 10852, 45351, 61035, 151527, 29818, 98044, 73947, 11937, 221432, 233364, 203308, 33516]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [23961, 23974, 22218, 22310, 187309, 127366, 59177, 212451, 29207, 64006, 167815, 59361, 615,
    6832, 22677, 68805, 174482, 68080, 17840, 91791, 97584, 98026, 59359, 7109, 7754, 118298,
    42227, 50946, 141207, 127431, 115136, 17861, 129384, 97923, 73292, 23037, 92357, 29818, 98044,
    11937, 96380, 237626]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [167726, 23961, 23974, 38504, 22677, 615, 40507, 6832, 464, 118298, 50946, 8214, 71399, 23037,
    10864, 164468, 97584, 115507, 86620, 221432, 64645, 110402]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [167726, 6828, 23974, 39806, 23961, 16864, 50276, 167111, 28402, 38504, 180705, 135855, 178301,
    416, 313, 7052, 40507, 176242, 59326, 17237, 464, 187735, 17116, 7080, 188280, 28498, 44336,
    454, 120569, 7516, 7034, 100373, 378, 7097, 65019, 34041, 167851, 173940, 70916, 81403, 91526,
    70663, 24099, 95860, 71012, 604, 675, 7295, 198733, 31295, 7068, 28044, 31489, 120664, 112928,
    86209, 51342, 129312, 953, 17168, 1033, 45217, 1257, 167231, 95964, 1207, 40304, 51122, 18168,
    25350, 19610, 207374, 170242, 52429, 164468, 11055, 1287, 1440, 71399, 32447, 201887, 2293,
    2307, 19795, 168039, 203764, 40057, 150365, 19296, 176862, 61639, 87851, 11081, 46925, 10122,
    113411, 151042, 159037, 154773, 26242, 3446, 167406, 23522, 3516, 11514, 65524, 130112,
    134805, 61230, 12037, 18892, 1061, 18447, 9631, 158500, 60877, 1593, 10864, 121216, 113864,
    66103, 180891, 100834, 137560, 154682, 188679, 19813, 121928, 183564, 84566, 92218, 86620,
    207108, 86657, 20069, 113919, 241806, 3195, 19327, 20253, 2432, 164623, 90015, 10246, 207425,
    101832, 19382, 160468, 11356, 10371, 101261, 151583, 24744, 115773, 203160, 54583, 117929,
    12153, 221432, 12366, 88408, 74654, 141427, 242042, 188054, 247795, 142751, 237103, 251747,
    13126, 69838, 129045, 261401, 110402, 239534, 245343, 56286, 168568, 104054, 241669, 210387,
    181634, 184046, 231111, 256955, 243730, 264840, 132160, 111383, 243547, 210885, 112779, 94558,
    153652, 177869, 239067, 144458, 43251, 63185, 231997, 65741, 88926, 49652, 182823, 133479,
    247245, 126632, 22015, 176223]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [22273, 25010, 6800, 44113, 109, 24020, 72636, 44285, 22539, 29123, 40425, 6870, 22573, 6911,
    292, 615, 79704, 6940, 113297, 185, 17295, 63810, 38551, 70700, 63982, 31271, 42333, 146639,
    7733, 141692, 705, 25505, 1797, 42204, 22677, 31301, 77940, 180763, 8256, 7772, 71042, 189835,
    33721, 135958, 1417, 81713, 101702, 38947, 45407, 32215, 9838, 46770, 102518, 222164, 73436,
    17720, 66286, 84635, 18150, 32022, 188318, 198280, 18971, 164328, 127563, 151833, 176825,
    2994, 98179, 8906, 129985, 20235, 170587, 47115, 66520, 182450, 165064, 103098, 229815,
    152283, 103486, 12989, 13056, 207687, 207722, 262498, 176518, 15641, 28339, 16556]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [32, 40425, 277, 293, 120330, 70, 25051, 126798, 44285, 63810, 127366, 168394, 31763, 22573,
    614, 91516, 50515, 169965, 125012, 63982, 31271, 29468, 95948, 141692, 64263, 86178, 34283,
    233156, 121757, 73436, 60747, 120845, 1084, 961, 24335, 1279, 81501, 723, 135958, 1797, 42204,
    99434, 3087, 3208, 109031, 90058, 185, 1157, 17720, 66286, 91642, 65847, 112377, 102189,
    102457, 183767, 2735, 46414, 10852, 198777, 1969, 9130, 1689, 52036, 2268, 179496, 61035,
    151520, 96454, 182408, 90765, 149402, 130023, 47051, 121450, 115561, 115731, 107320, 127917,
    20299, 85050, 248991, 4144, 4250, 151314, 142690, 165371, 116244, 4712, 176307, 5445, 225999,
    41674, 203308, 135660]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [70285, 32, 158446, 6800, 42002, 105, 44285, 29123, 127366, 22573, 31763, 615, 72636, 64994,
    146639, 31271, 95948, 141692, 198, 188247, 29468, 33759, 233156, 77940, 169965, 120845, 7772,
    50881, 1417, 42204, 121757, 81713, 102526, 17720, 91642, 84635, 164328, 10852, 91958, 173721,
    1969, 127563, 96454, 115507, 73436, 3087, 88114, 115615, 90058, 103195, 179380, 116244,
    176307, 176518, 95122]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [32, 22227, 25010, 6800, 59182, 277, 293, 67970, 70, 17295, 105, 17305, 102078, 126798, 168394,
    22646, 63810, 63982, 25406, 705, 189189, 8256, 86178, 33757, 125012, 185, 77940, 66061,
    189835, 198280, 8906, 61125, 90058, 19568, 1084, 66286, 71042, 880, 59828, 86341, 723, 18150,
    29549, 183767, 81713, 168449, 9130, 52036, 18563, 151520, 40686, 25793, 8982, 46770, 149402,
    102542, 11861, 114571, 130023, 170517, 20235, 81963, 229815, 5445, 246705, 15030, 15641,
    187629]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [22227, 27921, 16826, 70, 22380, 42317, 16864, 30871, 33957, 105, 33974, 137, 267, 77940, 17305,
    59326, 24092, 70577, 30886, 446, 7157, 173940, 34003, 454, 38551, 17413, 28498, 17295, 17199,
    17043, 18899, 70743, 17788, 45133, 45217, 34569, 25700, 18052, 18067, 71037, 100754, 17513,
    162925, 44526, 50910, 172766, 34058, 689, 22526, 120612, 17564, 34204, 134198, 7440, 164065,
    34175, 99325, 151799, 7598, 95896, 906, 73137, 7993, 22855, 34220, 22558, 1257, 34283, 19568,
    1049, 880, 149221, 34517, 34373, 34534, 96212, 189189, 8379, 65912, 97511, 34428, 1234, 42020,
    844, 95840, 18150, 29589, 33668, 30935, 34367, 23215, 105879, 34547, 146813, 29509, 60157,
    90726, 25406, 65847, 168802, 1358, 29624, 156603, 66061, 189835, 44807, 162264, 29549, 28733,
    195336, 89713, 24502, 24335, 34323, 70344, 705, 34470, 34506, 65364, 30969, 77131, 206412,
    38644, 34319, 34591, 34620, 9046, 151969, 19795, 24655, 51864, 23087, 176648, 1464, 34953,
    2783, 9059, 160386, 34645, 2052, 127579, 45997, 34778, 34806, 18638, 151875, 217355, 141902,
    9336, 125181, 34697, 51492, 51677, 84540, 85685, 78418, 80786, 158500, 167911, 99400, 172862,
    34716, 35253, 112392, 2874, 194482, 61492, 35317, 8531, 24423, 45595, 216898, 34858, 42520,
    3785, 19344, 190269, 82395, 26799, 10482, 24780, 24465, 62029, 155378, 122257, 34720, 247729,
    52036, 29970, 19136, 19711, 9192, 142354, 168952, 23356, 2311, 138098, 107231, 79969, 150364,
    211259, 20059, 47418, 207417, 10004, 35331, 35352, 92667, 35414, 102843, 11232, 30094, 109313,
    34893, 31039, 35082, 185394, 24736, 35171, 128866, 18774, 24793, 10789, 9214, 61019, 34998,
    19935, 115497, 19296, 30028, 138417, 70392, 174031, 107062, 35379, 80046, 35766, 151027,
    53757, 240353, 35812, 85000, 24691, 81963, 31023, 30124, 162990, 52893, 92901, 11356, 11433,
    28147, 169908, 3957, 10362, 35875, 30179, 35144, 35167, 203734, 35891, 180913, 34922, 35635,
    142017, 12062, 35210, 3608, 11738, 18840, 108077, 127461, 127973, 35711, 35247, 35724, 134849,
    164919, 194759, 34988, 167955, 201163, 78049, 84890, 82217, 20118, 89895, 9984, 174540, 77324,
    53732, 164623, 3358, 127671, 3894, 92887, 24715, 20314, 193723, 24435, 40152, 31040, 229293,
    35126, 88168, 114221, 35621, 12064, 170664, 35740, 229815, 12234, 62162, 220648, 157543,
    257664, 205822, 198985, 20553, 242831, 88408, 140557, 235313, 247773, 262596, 35996, 36015,
    242024, 229489, 122408, 12612, 170993, 36048, 200327, 207542, 223630, 157668, 36192, 24841,
    207658, 36300, 36313, 247831, 90814, 159908, 36374, 36410, 36428, 219489, 171202, 36463,
    36469, 165490, 36521, 148303, 36553, 36576, 36609, 131008, 30291, 143173, 177336, 248852,
    4927, 36678, 36697, 219617, 210747, 244068, 190892, 207779, 218794, 226520, 214299, 32793,
    20948, 30339, 139162, 131159, 108262, 152936, 217803, 224473, 93583, 47931, 48008, 36773,
    193389, 36820, 131378, 238459, 36847, 221688, 13897, 36851, 36886, 160910, 13914, 199339,
    178737, 36970, 21087, 157120, 69943, 119779, 153156, 227374, 32857, 104027, 159310, 247909,
    37084, 247924, 161037, 37132, 37146, 37161, 153299, 64792, 75282, 114052, 37187, 239219,
    116941, 181634, 37221, 37244, 192913, 94094, 37293, 169825, 37382, 246705, 132203, 48920,
    211730, 15069, 37452, 246743, 166263, 144381, 244696, 199611, 37520, 29077, 189668, 241329,
    37669, 37690, 37706]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [166444, 127078, 223265, 37754, 156428, 37775, 156128, 70141, 113716, 177910, 208460, 263442,
    31151, 154977, 218977, 154200, 15609, 148791, 207290, 95100, 67701, 149706, 247229, 49498,
    189457, 218104, 176140, 258502, 33933, 249326, 140078, 203317, 220166, 191853, 162667, 162879,
    259647, 15905, 205312, 155068, 15925, 15978, 33395, 215648, 21731, 27786, 166701, 37900,
    111927, 203330, 30748, 37952, 238177, 33444, 16262, 38026, 38042, 33459, 191975, 89277,
    178189, 248055, 38149, 218907, 38181, 38201, 38220, 58530, 205433, 187074, 209287, 38224,
    124465, 38243, 23928, 200078, 38278, 22047, 106383, 238881, 166987, 238906, 85581, 38355,
    38373, 167037, 38400, 145422, 198632, 260069, 126726, 95726, 16735, 172704, 76814, 218312,
    38435, 38473, 239181, 235310, 87351, 22202, 238520, 203003, 59067]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [30847, 167726, 67960, 25010, 97474, 39777, 22387, 22275, 31260, 44189, 22794, 38495, 40247,
    185, 250, 28423, 16918, 23999, 38508, 6927, 31247, 163650, 6950, 59310, 188721, 38518, 31471,
    120513, 230, 7013, 31413, 63810, 7360, 68983, 40430, 70641, 113, 41109, 22658, 170030, 22539,
    65019, 60327, 22575, 7516, 81324, 40922, 668, 137727, 201291, 31956, 38602, 29909, 134187,
    84438, 17760, 98756, 69138, 7080, 95976, 207080, 8288, 41039, 59937, 207016, 25438, 76994,
    1207, 64276, 1175, 134103, 24348, 60932, 173760, 145655, 118511, 41225, 18206, 38560, 24159,
    91663, 25904, 28108, 24563, 38736, 51662, 9790, 9241, 19877, 174690, 164737, 80972, 115394,
    212488, 96562, 11861, 92404, 168468, 113670, 88254, 22748, 38735, 129371, 29785, 115293,
    231304, 182365, 38666, 19125, 100834, 38980, 25671, 9219, 30988, 149860, 225627, 79988, 78944,
    241227, 77264, 20089, 112488, 82177, 81070, 61108, 11039, 35757, 3130, 174567, 150057, 147779,
    69218, 20186, 73959, 73979, 11327, 160107, 146855, 29268, 3401, 2473, 39126, 173127, 217394,
    2523, 39184, 88200, 69677, 122079, 167351, 122088, 198839, 79498, 154815, 248279, 12394,
    242393, 62311, 39344, 109992, 39398, 20784, 228604, 182709, 161502, 236589, 94635, 262365,
    135647, 233025, 178098, 76296, 150230, 16054, 148949, 239775, 250731, 261006, 261902, 39658,
    21906, 39669, 149100, 133730]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [39807, 64931, 17132, 77896, 44340, 44308, 76882, 6828, 72759, 29494, 8106, 6986, 125086,
    135857, 28443, 31814, 120605, 28054, 64068, 164206, 7661, 25306, 91416, 8233, 40070, 74324,
    102572, 72651, 25369, 107679, 84620, 24532, 81659, 8394, 87711, 9261, 40057, 87802, 78067,
    11108, 61719, 11295, 159103, 30202, 246423, 40691, 248427, 132324, 40336, 258456, 144852,
    168256, 205269, 40844]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [32, 167111, 39807, 39824, 23974, 50276, 6828, 25131, 569, 76882, 91515, 17132, 29494, 39990,
    176242, 31796, 84414, 24069, 41235, 198733, 63831, 64068, 40460, 40995, 41357, 8707, 19782,
    87768, 40070, 87802, 99565, 46184, 217389, 61873, 150332, 168256, 174970]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [39806, 23974, 25131, 77896, 17132, 44308, 6828, 17020, 91515, 29494, 6986, 39990, 227390, 8106,
    31814, 31796, 135857, 176242, 464, 378, 24069, 40995, 64068, 164206, 24534, 7391, 125005,
    79748, 121050, 40507, 8233, 59736, 8707, 53538, 19782, 179166, 9253, 40057, 46184, 11116,
    10160, 11295, 130292, 102572, 30202, 12368, 246423, 148124, 258456, 182823, 40844]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [16843, 39807, 23974, 64931, 44308, 569, 76882, 91515, 6828, 29494, 77896, 63831, 24069, 39990,
    8104, 72759, 31814, 120605, 135857, 101938, 40995, 8233, 64068, 164206, 41008, 41077, 91416,
    40469, 219227, 40980, 40528, 107679, 40460, 41357, 3080, 11295, 82528, 40691, 148124, 83019,
    132324, 40336, 144852, 205269]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32, 167726, 167111, 23961, 39777, 6828, 50276, 23974, 39824, 250, 16919, 188721, 63982, 43931,
    78281, 91515, 172, 163992, 188280, 25131, 25175, 40430, 84414, 41109, 399, 24069, 76882, 464,
    39894, 59310, 38508, 22658, 44376, 39990, 155723, 113, 128744, 67988, 17158, 146669, 569,
    126868, 40947, 50935, 119826, 66655, 22575, 38591, 17351, 78678, 140254, 120787, 762, 22415,
    38716, 61277, 43449, 18351, 114274, 198733, 31295, 72430, 167245, 40507, 59393, 25385, 70328,
    140262, 81408, 184230, 24267, 84438, 40031, 25438, 24145, 41235, 113179, 1279, 28108, 121716,
    41214, 45652, 225627, 3097, 115714, 18206, 119192, 38602, 1791, 164030, 45196, 125163, 147564,
    77959, 64349, 18503, 1962, 2085, 87768, 29829, 80972, 118511, 35791, 3217, 74248, 42265,
    109332, 127625, 72535, 85032, 22748, 64263, 41148, 40995, 17984, 43494, 51074, 222614, 742,
    102322, 8730, 1593, 203701, 42598, 100834, 41261, 38783, 115250, 53538, 167950, 125321, 68850,
    32228, 152010, 225659, 99565, 9423, 61591, 102750, 224433, 3130, 89930, 84985, 42486, 40589,
    68152, 11309, 185182, 101845, 61863, 61873, 122008, 53062, 3977, 54606, 74456, 243307, 237605,
    136429, 249439, 83044, 201620, 177236, 157710, 47725, 243465, 231441, 228901, 143400, 226662,
    93620, 5260, 13882, 158098, 43072, 5427, 43103, 149623, 5788, 41633, 175677, 148592, 151439,
    128292, 136223, 191388, 218478, 189442, 154305, 49652, 226113, 106321, 16018, 83824]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [30847, 25010, 31260, 31247, 40764, 31413, 40848, 33629, 28900, 31216, 179144, 40922, 176242,
    416, 81324, 7013, 185, 86077, 6927, 63810, 7080, 41357, 24563, 78829, 19125, 24617, 160370,
    31579, 79632, 170503, 35757, 212488, 212407, 88082, 47463, 174567, 11861, 92404, 43674, 90955,
    228604, 236589, 264662, 144852]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [25051, 57, 24005, 25028, 31260, 126883, 63810, 31413, 293, 416, 22755, 28900, 86138, 931, 198,
    211, 31216, 7080, 34260, 185, 2675, 102189, 81353, 7556, 86682, 3116, 47463, 73623, 120845,
    1157, 7221, 135980, 1440, 1486, 156751, 2831, 2067, 19073, 73505, 2214, 168039, 160370, 92296,
    80926, 9972, 138447, 46882, 86692, 47006, 43674, 53788, 53869, 136933, 105983, 170841, 251092,
    256012, 139142, 241836, 201423, 251992, 5482, 117185, 199786, 148837, 158229]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [6850, 57, 25028, 126881, 50424, 293, 63810, 31247, 17132, 7577, 7013, 28900, 416, 102078,
    176242, 7080, 86466, 81353, 185, 198, 7189, 102189, 22755, 7556, 107099, 1629, 86682, 3116,
    120845, 1157, 18227, 2675, 1061, 59677, 1440, 71166, 18538, 2831, 155476, 2067, 19073, 2170,
    2204, 2214, 19125, 219157, 168039, 185021, 129977, 88082, 92684, 11861, 43674, 109124, 3772,
    73959, 43721, 105983, 251092, 256012, 136409, 174750, 236227, 201423, 56091, 5482, 228604,
    117185, 111463, 33321, 148837, 158229]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [30847, 57, 78665, 39807, 31260, 31413, 39884, 7933, 31247, 31216, 81324, 81353, 179144, 7013,
    416, 102189, 22755, 82160, 86682, 3116, 24005, 353, 1209, 86466, 29909, 41357, 24563, 18096,
    248251, 80859, 24617, 38992, 84840, 160370, 92296, 185021, 77264, 20089, 138447, 35757,
    212488, 86692, 47463, 73623, 43674, 90955, 11413, 254293, 213535, 36326, 118154, 117185,
    205181, 148837]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32, 39806, 50276, 6828, 167111, 6850, 23974, 23961, 39824, 250, 24035, 126881, 6927, 176242,
    25131, 63982, 185, 416, 17132, 63810, 64023, 24069, 59310, 378, 144, 7034, 22658, 67988,
    43911, 170046, 188280, 91591, 7080, 72651, 17077, 155723, 569, 17158, 39990, 7577, 118308,
    7013, 59277, 119826, 40922, 7706, 44577, 509, 31295, 198733, 102078, 81324, 18227, 8010,
    172782, 24355, 38716, 114274, 24267, 27954, 38587, 40995, 113179, 167245, 25438, 86466, 7189,
    28108, 742, 79748, 9000, 18492, 1440, 218607, 19782, 26093, 1061, 170242, 60877, 1629, 19073,
    66103, 19125, 125141, 23377, 219094, 19243, 225627, 9881, 9423, 46184, 115394, 118511, 92684,
    11861, 109124, 10160, 3772, 2432, 3342, 42748, 3933, 185207, 41551, 188868, 38698, 170654,
    42528, 2649, 85131, 18206, 1287, 115293, 78829, 42441, 10864, 18538, 155476, 19109, 100834,
    18553, 32447, 3718, 68114, 2293, 8906, 46007, 19258, 68850, 42664, 32228, 129644, 185021,
    9897, 3130, 88082, 174567, 154723, 92404, 11918, 42486, 127649, 11311, 217389, 105983, 23522,
    69345, 101841, 120116, 42394, 11491, 38849, 19539, 213062, 24486, 27054, 20512, 12285, 136679,
    243881, 118582, 246423, 265312, 12625, 136429, 88596, 83044, 260897, 126161, 145876, 42844,
    88859, 243465, 260396, 239893, 20918, 174750, 47899, 242453, 176537, 193876, 222957, 236227,
    201423, 42985, 43020, 43062, 43103, 43161, 56855, 228604, 21532, 236589, 43200, 128292, 97178,
    221857, 246807, 6684, 43344, 15641, 133014, 15813, 135647, 168284, 43377, 42170, 158893,
    50237]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [22275, 6800, 25010, 22387, 23999, 22310, 72638, 31247, 7109, 39777, 91515, 50292, 22575, 50333,
    16918, 7557, 31814, 25150, 7715, 40507, 79693, 464, 17097, 168366, 7052, 41109, 22415, 33629,
    28935, 101966, 17839, 7887, 61303, 41214, 50391, 68983, 6950, 41225, 76994, 7168, 25902,
    43817, 201291, 121716, 149947, 8707, 162317, 213201, 38980, 9253, 107292, 11116, 102528,
    80964, 41450, 38602, 41148, 29909, 8022, 17872, 168904, 233204, 19625, 8730, 45675, 99345,
    2800, 113864, 24617, 149339, 147779, 20186, 26265, 2473, 99673, 10684, 29734, 30261, 12368,
    229716, 242393, 83387, 24869, 258946, 13416, 252140, 5848, 182823, 233025, 80670]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [167726, 91515, 16919, 25175, 44376, 57, 25028, 172, 31247, 464, 126868, 50424, 113, 22575,
    7556, 40430, 399, 59393, 762, 7052, 140254, 84414, 41109, 101966, 1157, 1296, 17477, 84438,
    40031, 107294, 43449, 1791, 164030, 2675, 120797, 102189, 22755, 59677, 61303, 121716, 41214,
    71416, 99565, 86682, 109332, 127625, 40507, 38602, 64263, 41148, 70328, 1125, 1279, 125163,
    136331, 1829, 64349, 107099, 19014, 134494, 2170, 2204, 79787, 42598, 41261, 136104, 125321,
    87768, 40686, 9973, 35791, 89930, 74248, 3263, 43674, 42265, 40589, 68152, 43721, 9528, 61863,
    61873, 54606, 251092, 256012, 4384, 136409, 219430, 4538, 113505, 211480, 175677, 111463,
    218478, 189442]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [167726, 63761, 6800, 25010, 27936, 16919, 25175, 16972, 25028, 79693, 23995, 97627, 28044, 172,
    50424, 50404, 464, 7052, 18252, 17825, 188763, 76994, 1296, 86079, 762, 40507, 6950, 43951,
    43817, 8022, 113864, 219207, 109332, 96034, 164030, 41148, 7168, 81426, 43494, 60075, 59677,
    17903, 233204, 1829, 8707, 168449, 19014, 18563, 136104, 151520, 40686, 246324, 35027, 46780,
    129977, 170503, 9973, 61639, 102528, 74248, 2473, 44005, 242393, 106943, 253416, 111463,
    15839, 182823]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [30847, 167726, 31260, 25010, 31216, 23995, 31247, 39777, 126868, 22575, 113, 7557, 72638,
    40848, 33629, 140254, 41109, 101966, 43396, 31413, 84414, 86077, 84438, 6950, 399, 1791,
    25902, 41235, 149947, 40031, 41214, 8707, 80972, 38602, 70328, 29909, 8730, 60932, 42598,
    41261, 173739, 24617, 87768, 107292, 99565, 224433, 109332, 130093, 39184, 12394, 168485,
    219430, 5848, 175677, 168256]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [30847, 167726, 39807, 25010, 6828, 23974, 22275, 39824, 31260, 39781, 63831, 22794, 40247,
    33629, 23999, 28423, 31216, 76882, 40848, 31247, 188721, 24069, 40980, 120513, 31413, 22575,
    6927, 72638, 179144, 39990, 113, 38508, 91515, 29909, 40922, 668, 569, 39894, 40430, 59245,
    118308, 7516, 22658, 41008, 41357, 137727, 198733, 120605, 81324, 38591, 134187, 69037,
    194712, 41077, 59937, 8104, 7013, 140254, 84414, 41109, 40995, 41039, 24348, 40970, 149989,
    22748, 25438, 18198, 61277, 38602, 1791, 41235, 24534, 24563, 128788, 207080, 84438, 91416,
    69138, 87768, 219227, 59310, 43396, 353, 41225, 40460, 1209, 18096, 40017, 78829, 60932,
    80859, 38980, 9219, 31579, 149860, 40070, 80972, 118511, 11861, 92404, 41477, 168468, 107381,
    41148, 114274, 28108, 41200, 64349, 8730, 195380, 41251, 173739, 24617, 19717, 30988, 23377,
    68850, 32228, 225627, 79988, 87802, 99565, 77264, 20089, 92616, 11039, 82261, 35757, 212488,
    3130, 106696, 47463, 174567, 73917, 11918, 81909, 100498, 41498, 86765, 146855, 106072, 10285,
    185182, 3933, 66584, 39126, 61873, 185207, 41551, 140518, 88204, 220800, 23132, 53218, 11649,
    79498, 82528, 74456, 248279, 243307, 148149, 83019, 83046, 185794, 5788, 175677, 21532,
    236589, 94635, 39514, 181824, 233684, 176119, 154305, 144852, 135647, 168256, 49652, 226113,
    16054, 41827, 174970, 223749, 40376, 149100, 39702, 133730, 220253]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [67960, 16843, 250, 24020, 22387, 64931, 170030, 31471, 44308, 68983, 193213, 72759, 134103,
    8288, 145655, 97474, 22539, 95976, 101938, 40528, 38560, 164206, 207016, 162289, 40665, 40681,
    19877, 115394, 160107, 82051, 109992, 228606, 21595, 148915, 148949]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [167111, 50276, 23961, 250, 416, 25385, 59469, 126868, 40507, 464, 101938, 59912, 7933, 248251,
    100834, 188679, 84840, 160370, 193213, 125163, 100725, 184230, 120664, 167245, 41172, 149233,
    128769, 42598, 219157, 125321, 40681, 79632, 86692, 11413, 82051, 118582, 118154, 218478,
    140174]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [32, 167111, 50276, 250, 68983, 7557, 185, 97474, 63810, 119192, 38560, 207016, 19125, 100834,
    212305, 19782, 160370, 224433, 88082, 204123, 118582, 228604]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [167111, 50276, 77896, 24020, 64931, 126868, 27943, 78329, 59469, 44308, 64981, 31471, 7557,
    97474, 68983, 101938, 40528, 72759, 244914, 7933, 84840, 160370, 193213, 22539, 119192, 95976,
    38560, 200865, 18009, 100725, 51074, 134103, 168406, 149233, 214782, 212305, 145655, 79632,
    86692, 82051, 226610, 109992]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,7,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,5,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,7,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,5,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,3,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,3,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,1,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,3,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,1,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,1,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,7,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,5,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,7,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,5,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,3,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,3,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,1,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,3,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,1,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,1,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (5,3,3) (-2,1,1) (0,1,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-1,-1) (0,1,1) R11.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-3,-3) (0,1,1) R11.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-1,-3) (0,1,1) R11.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-3,-1) (0,1,1) R11.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,-1,-1) (0,1,1) R11.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-5,-5) (0,1,1) R11.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-7,-7) (0,1,1) R11.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-5,-7) (0,1,1) R11.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-7,-5) (0,1,1) R11.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,-3,-3) (0,1,1) R11.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-1,-5) (0,1,1) R11.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-3,-7) (0,1,1) R11.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-1,-7) (0,1,1) R11.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-3,-5) (0,1,1) R11.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,-1,-3) (0,1,1) R11.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-5,-1) (0,1,1) R11.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-7,-3) (0,1,1) R11.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-5,-3) (0,1,1) R11.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-7,-1) (0,1,1) R11.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,-3,-1) (0,1,1) R11.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (5,3,3) (-2,-1,-1) (0,1,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,7,-1) (0,1,1) R11.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,5,-3) (0,1,1) R11.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,7,-3) (0,1,1) R11.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,5,-1) (0,1,1) R11.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,3,-1) (0,1,1) R11.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,3,-5) (0,1,1) R11.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,1,-7) (0,1,1) R11.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,3,-7) (0,1,1) R11.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,1,-5) (0,1,1) R11.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,1,-3) (0,1,1) R11.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,7,-5) (0,1,1) R11.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,5,-7) (0,1,1) R11.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,7,-7) (0,1,1) R11.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,5,-5) (0,1,1) R11.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,3,-3) (0,1,1) R11.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,3,-1) (0,1,1) R11.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,1,-3) (0,1,1) R11.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,3,-3) (0,1,1) R11.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,1,-1) (0,1,1) R11.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,1,-1) (0,1,1) R11.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (5,3,3) (-2,1,-1) (0,1,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-1,7) (0,1,1) R11.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-3,5) (0,1,1) R11.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-1,5) (0,1,1) R11.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-3,7) (0,1,1) R11.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,-1,3) (0,1,1) R11.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-5,3) (0,1,1) R11.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-7,1) (0,1,1) R11.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-5,1) (0,1,1) R11.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-7,3) (0,1,1) R11.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,-3,1) (0,1,1) R11.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-1,3) (0,1,1) R11.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-3,1) (0,1,1) R11.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-1,1) (0,1,1) R11.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-3,3) (0,1,1) R11.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,-1,1) (0,1,1) R11.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-5,7) (0,1,1) R11.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-7,5) (0,1,1) R11.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-5,5) (0,1,1) R11.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (5,3,3) (-8,-7,7) (0,1,1) R11.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (5,3,3) (-4,-3,3) (0,1,1) R11.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (5,3,3) (-2,-1,1) (0,1,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,0,0) (0,1,1) R11.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,0,0) (0,1,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo2.R11.NegX
