/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R11Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R11.NegZ
/-- Packed bitset 0 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask0 : Nat := sunMask% [
  "6f64556f66ff6f6e7f4f445f5f445efffffffff45ccfcddf5f44547f66f6cfeddf5f5555cff45f5ff4f4ff",
  "4456ffffff5f4554ffffffe4c445e6e6ffc54c5fe6666g19/cf444ffc4444f66666c5646cffffffccccccc",
  "cccfcf44446ffffffc44c44f55555eccccf6e66ff6c4c4f6ff44f7c644ffffffffcf44f6f454f7e444f6ee",
  "e6fed744f6c444ffd557ffe44fffcf44fffffff7d555f6c444ff44645676fefcf4c4dffffff544446fffff",
  "ff55d5d44644f5444466f6666c564444cff44f64f444444f4f44446ffffffccccccffffff64ecf766feff4",
  "46eff4c6cg15/57dfff46fffffffff666ef6c56cf6ffffffe66ef6446ff6fceefeffffff466cf6c46cf6ef",
  "fccdffffffccdcfdcccccddccccefffffffcccceccfccfddddddfeeeeeffffffddddddccccccfffffffccc",
  "ceffffffeeeeeeffffff644f45eeffef444f6d444f4f766f76fffffff45f4c644f5f54ff447f7f77cdefce",
  "ffffffd57f5f444ffff4cf46ffffff4c7f46ffffff6f44476f66ef4f4c4d4f4444g14/464c4f444fdfccdc",
  "7f6666df66444f446fcf44444f44f4ff44c6ffffff4f5ff4cf4f44ffffddg12/dfffdddffdg11/dddfffdd",
  "fdffddg13/dffddddffdfdfffdfffffddg10/dffdffdddfccccf7e66eff44d4f744444744446fffffff44c",
  "4c74444f7f4444fefe66fd644ffcccccffffff7444f4f44446g12/74c44464f47d6666ff557d7d44647f54",
  "6476fffffff5757d446cff546474666677c56474447c74c57f7f4664g14/4464f4deecfcg109/ddfddffff",
  "ffddffdddddfdfdddfdfffffffffdfdddfdfdfdddfddffffffddffddffffffdddfdddfdffdffdfdg13/ddd",
  "fddeffccdffffffffcccdffceccffeeefffffffffcccfffffffffefefefeeeeeffcccefeeeeefdcccefcff",
  "cffccceffffffefeeeeg12/666fef464c6d464464564466fffffff6f46cffffff5656f477777fc76464575",
  "ff7ffffff4f44f4fecceeffffff467465c645747d5f55677feg13/555f46fffffff5fffc455f4f557fffff",
  "ffffc57f54455f44e5ff4fcddffff75f46ffffff475f65455fc4744cc56667ff444c4d44444df444c6ffff",
  "fff644fc44444fd54444666666c56444ffffffc444444444g14/c444444645446f7ff7777fff4cdffd44df",
  "f4d45ff6fffffff45ffc4fdfff5c5ff4fffffff57ff4f45ff4f45ff44f7ff4f55ff7ffffff555ff5g120/7",
  "f7fff5d5ffd5d5f7d5dff77g12/5d5f7f7f7f777fff77df7f757fff77dd5f7fdddffdff7f77ffffff5f7ff",
  "55d5f75"]

/-- Packed bitset 1 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask1 : Nat := sunMask% [
  "g115/6f6ffffffffe6f66g22/77ffffeeff6f666f7f66g18/ef6f7f7g13/7ffffffffeffef7fffffeefeff",
  "76g21/777ffefeefffffffef766feef6g10/7ffffef67g21/7fd5f7ffffffddddg24/757fffdfffff7f77f",
  "7f777f7dffff5ffffffff7ff5f7f7g27/6fefffffeffcefeg21/57fffffffffe66ef7ff7cf7g13/46ff6g1",
  "8/e5fdg17/cfdceeccdg21/dfffffffffeeeeeffffffdffdfdg14/eg131/dfffefeeefffeeefffcfecg24/",
  "dfccdcffeffeffeeefeffeg10/ddfdg18/efcfccffffddg12/dfffdfdg20/dffdfffdg13/dffdfdfffffff",
  "ffdg24/ddffdffffeefffffeg27/777fff7fff7ffeff76fd7f7g14/ecffdf66f77g12/77ef76ffff7d6f66",
  "ffffffffcff4ffdff577g12/757dfff6647466f677ffffffc4fcf6fffffff66g23/effeg125/dg30/dfdfd",
  "ffffffffdffdg18/dg28/cdg14/ceccg32/efeeeffccdfffffeffffffffcffdffeg134/d677feg13/555ff",
  "7g18/d7g10/e77f77f5fff5fffffffddfffff7g15/67ffe6ffffef767fffffffefc65f6df5fff7g18/d75f",
  "65767f66e57f7dg13/45g21/77df757ffff7f77fffffdffdf7dff5f5dff7g12/7fffff7e7ff6g11/7f4fff",
  "4ffffffff7ff4g140/7fffffdffdff5f7dfdfff7g13/d5fffff7ff7ffff77fffffdfffff7g14/7f7g15/5f",
  "75"]

/-- Packed bitset 2 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask2 : Nat := sunMask% [
  "g234/efffeg28/eeg10/eg48/ddg37/dg82/dg24/dg35/dg46/ceeecdg47/dg152/eg11/cffcg40/efeg13",
  "/dg21/efefefffffddg12/dg52/dg116/dg23/effeg51/efeg13/efefefffffffeg27/eg156/dfdfdfffff",
  "fffdffdg264/defffeg14/dg22/dg18/dfffdfffffffddg155/dffdffdg44/dg167/dg19/ddg20/dg42/"]

/-- Packed bitset 3 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask3 : Nat := sunMask% [
  "g115/eg44/eg11/eg24/7g27/7fffffefffff7g23/7g66/d5ffffffffddddg24/7dg19/7g16/7ff5fff7g1",
  "43/cfddffdfdg21/dg176/efeg55/eg39/dfdfffffddg12/dfffdfdg81/ddg42/7f7g35/dffffffff7g12/",
  "7g11/7ff7g11/7g20/7f7fffff76f6g25/e7g152/dg30/dfdfdg276/dffffeg13/ddg22/dg30/ddfffff7g",
  "28/e7fffffffefff7ffdg26/5fe7g11/dg13/e5g23/dffd7ffff7ffffffffdffdfffff5ffdg15/7g10/7g1",
  "1/7g14/7ff5g140/7ffffffffdg25/d7fffff7ff7g32/7g17/5ff5"]

/-- Packed bitset 4 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask4 : Nat := sunMask% [
  "g115/6f6g35/77ffffeeffffffff7f66g22/7f7g22/eg16/7g22/777g19/eefeg10/7fffffff7g23/d5f7f",
  "fffffddddg24/75g10/7f77f7f7f7f7fffff7ffffffff7ffffff7g76/7ff7fffdg16/7g42/cfddffdg23/d",
  "fffffffffeeeeeffffffdffdg152/efefffffefeg31/dfffdg11/efeg35/efefefffffdg13/dfffdfdg20/",
  "dg23/dfdfffffffffdg33/eeg33/777g10/eff76fdff7g15/cfffff7f77g12/7fef7fffff7d7ff7fffffff",
  "fdff5fffff577g12/7d7ffffff4746ff67fffffffdcfcf6fffffffe7g26/eg125/dg30/dfffdg276/dg18/",
  "555ff7g18/d7g11/7ff77f5fff5fffffffddfffff7g129/7ffff7ff7fffffdffdf7fff5f5dff7g12/7ffff",
  "f7efff6g11/7f5fff5ffffffff7g149/dffdffff7dfdfff7g13/d7ffffffff7ffff77g11/7g14/7f7g15/7",
  "f7f"]

/-- Packed bitset 5 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask5 : Nat := sunMask% [
  "g109/efe77e6e6g32/ef667ffef66ff676e6f766ffffffffeeeefeffffffff7777g13/77g10/ef7ff6e6e7",
  "f6ff66fff777g10/eef6f677ffff66f6efeffff76ff6e6effff777ffeeffffff77g13/6e7e6ffd5f75777f",
  "ffff5d5fffffff555557fffffffddfdd55757f57ff5f7f7777d57ff57ffff7f7ff775f77f5g25/eecff66f",
  "eff646eff4c6eg22/6fffffffff666ef7ff6cffffffffe66ef6546ff7g18/e6fefefffcedffffffeffdfde",
  "ccccffddddg11/ceecfcfffffdddfeeeeefffffffdddfdeccefeg31/eefffffffff674f6f464f4f777f77f",
  "ffffffedfcfffffff56ff4cffffffdfefffffffffd7ffdf466fffffff77g20/eeffffffffefccddcfccfdg",
  "14/eeffcfefffdffcddffffffffeeffefeeffffffffcffcg20/eg10/dg12/dfffdfdg15/dffffdffdfffdg",
  "13/dffdddfffffffffdg28/ccff7f6efff76f7g22/efcg15/e76fd64g16/edfcff7777g13/7fe7efffffff",
  "e67ffffffff4f647f5df577fffffffdfffdfffffffef47d6f7677ffffff5c7cf4cd7f7f6e6g22/efefeg10",
  "9/ddg10/dffdddddfdg15/dfddffdfffdfffdg20/ddfdfdffffdg27/cedg15/eccg14/cecg15/efeefffcf",
  "defeeeefffddffffffdg133/d5ff7f77g16/55f57fffffffdfffdf55f7ff7g11/57ff5f55fd5f5ff5ffdff",
  "fff7fff7g13/7ffeg109/7ffff77f7fffecdffd75fff5f55ff7fffffffddffd6g18/57ff5f45ff4f45ff67",
  "f7ffff7fff7g132/7fffff7f5fff5f5f7d5dfff7g12/5d5fff7fff7f7fff77df7fff7ffff7ffffffdffffd",
  "ff7f7g13/7f7f7f"]

/-- Packed bitset 6 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask6 : Nat := sunMask% [
  "g115/7g38/7ffeffeff6ffe6f7g27/7g13/7g26/7fff7f7g13/7f7f7fffffffeeg10/6effffffff7ffefff",
  "fffff7g24/5f7ffffffdddfffffff5555d7g12/75ffffdfffdffffffff57ff57ffffff7g78/7g11/7ff7ff",
  "7dg59/dfdfdfddg22/dfffffffffeeeeffffffffdfdg160/eeffffdffdg24/dffcddffffffffeeffeffeg1",
  "1/dg20/eg23/dfffdfdg20/dffdfffdg16/dfdfffffffffdg34/6g49/76fd6g23/7f77g13/7ff7ffffffff",
  "f77g17/577g21/47deff677ffffff5cfcf4edff7ffeg23/efffeg125/dg30/dfffdg20/dffdg35/edg16/d",
  "dg32/efeefffcfdfffefefffddg144/7g19/77f77g13/5ff7ff7g11/dfffdf5fff5fffffffdfffffffff7g",
  "126/7ffff7ff7fffffdffdf5fff5f5fff7g12/7g19/7ff7f4fff4f5g11/7fff7g132/7fffffffdfffff5f7",
  "d7dfff7g14/7fff7fffff7fff77g11/7g14/7f7g13/7f7f7f"]

/-- Packed bitset 7 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask7 : Nat := sunMask% [
  "64ff44f44444eccccc77777g13/c44f4ffc5fc44f5444dcecfc54444f55f5f5ffffff4445ef55df5d4664f",
  "5ffffff4454566eff66f6f677effeeeg21/77f6ff666eefeeef6ff6666f66f77f7f766f676ffffff77ff77",
  "66f6f6ffffff77f6666eff44ffffffffdddd5d55555d7557ffffffeff66f6f766effffffdcfcfcffffff4c",
  "fcf44cf4564c5de55dff55ffddfdg12/75ff5575f555fcccccffffff555555ffffffcc444f64f4464ef644",
  "7f66665454454ffff466f676444565555f55ceccfcffffff5f5555effffeeff446fffddffff5d7dffdffff",
  "ffffcfef7fef74c6cf744fffeeeeff644ffffff6cf7656cf6767df7fd7efecfeffffffcf746fffffff755f",
  "5feccccc55555f777777ffffffc4c44f64f446ffffff746466ffffff44f4f6fffffff6676777ff77f644f5",
  "ffffff44d444f4ffcc6444c4eccccc5555d55555d5fffffff447cf7555f54654c4ffffffdccccd4cf4fe44",
  "54df6445e55f5fd55775f5ffffff4454c664ff54644445eccccc555555f5f557ffffffe444cff45544c654",
  "56d57575f44c4544f6f4ccdcde44456555ff55f646f4ffffffc45f446fff4ef66c4ceefeee577d5f5f7f5d",
  "ffffffc46c4ff47d4c467f4c556c6f4d6c4d64fcfcffffff446d6d55ff5f466cfcffffff467f5c64ff56f4",
  "4d54ecdddcffffff777777ffffffcf455f667776ffffff5c6574446555fefffcffffffcfcdfd5f5f55ce45",
  "f4ffffff44df5664ff4475d575eccccc555df5f75555ffffffc4466f64f44f675444f46464ffffff44fcf4",
  "445f56444ff5555f55466ff4ffffff4454c476ff7ef6667eeeeeff77f77g13/e676ff6e767f66777efeeef",
  "effffff66fefe66767e66677f77ff7f6f66feffffff66767efffffffffdddfddffdddfdg15/ddddffddddd",
  "dfdddfddfdfdffffffddfdfddddddfdfddfdddffdddfddfdg12/64ff44644464ffffff5d575577777fffff",
  "ffc44f4f6456445f555f54656454444566f6f6455456c4656d555f554646f4ffffff44f44g109/75ffd5ff",
  "fffffdddddffffff555555ffffffc5c45f65f44f475744f564f445544545f4f545745645c567575f574f4c",
  "f4g12/6fff456f6ff4efffef5f5f5d5fff5dg12/ef5f444f5f445f6f644f4f554fffff4f5f564f4f65ff5f",
  "5dcfcffcffffff4f5f4465ff44667f66fcdfcc555f5575df55ffffffdd5fff64df4446ff44d67f646f7f67",
  "44fff4447fd6f45f6555ff55465ff4g12/66ff66666666fccccc5f555dfdddddffffffd4c46f7454544754",
  "4454746444644fccfffc445456444575555ff5c65ff4ffffff445444f5ff4e7f5546fddecc55557555f5f5",
  "fffffffddccff57c4457544477f67655d45ff7f4f455ff5f5555fd5f5f5d7754f4ffffff555f64"]

/-- Packed bitset 8 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask8 : Nat := sunMask% [
  "64ff44f44444eccccc77777g13/c44f4ff45fc44f5444dcecfc54444f55f5f5ffffff4445ef55df5d4664f",
  "5ffffff44545666ff66f6f677effeeeg19/7f77f6ff666eefeeef6ff6666f66f77f7f766f676ffffff77ff",
  "7766f6f6ffffff77f6666eff44ffffffffdddd5d55555d7557ffffffeff66f6f766effffffdcfcfcffffff",
  "4cfcf44cf4564c5de55dff55ffddfdg12/75ff5575f555fcccccffffff555555ffffffc4444f64f44646f6",
  "447f66665454454ffff466f676444565555f55ceccfcffffff5f5555effffeeff446fffddffff5d7dffdff",
  "ffffffcf6f7fef74c6cf744fffeeeeff644ffffff6cf7656cf6767df7fd7efecfeffffffcf746fffffff75",
  "5f5feccccc55555f777777ffffffc4444f64f446ffffff746466ffffff44f4f6fffffff6676777ff77f644",
  "f5ffffff44d444f4ffcc6444c4eccccc5555d55555d5fffffff447cf7555f54654c4ffffffdccccd44f4fe",
  "4454df6445e55f5fd55775f5ffffff4454c664ff54644445eccccc555555f5f557ffffffe444cff4554446",
  "5456557575f44c4544f6f4ccdcde44456555ff55f646f4ffffff445f446fff4ef66c4ceefeee577d5f5f7f",
  "5dffffffc46c4ff47d4c467f4c556c6f456c4d64fcfcffffff446d6d55ff5f466cfcffffff467f5c64ff56",
  "f44d54ecdddcffffff777777ffffffcf455f667776ffffff546574446555fefffcffffffcfcdfd5f5f5546",
  "45f4ffffff44df5664ff44755575eccccc555df5f75555ffffffc4466f64f44f675444f46464ffffff44fc",
  "f4445f56444ff5555f55466ff4ffffff4454c476ff7ef6667eeeeeff77f77g13/e676ff66767f66777efee",
  "efeffffff66fefe66767e66677f77ff7f6f66feffffff66767efffffffffdddfddffdddfdg15/ddddffddd",
  "dddfdddfddfdfdffffffddfdfddddddfdfddfdddffdddfddfdg12/64ff44644464ffffff55575577777fff",
  "ffffc44f4f6456445f555f54656454444566f6f645545644656d555f554646f4ffffff44f44g109/75ffd5",
  "fffffffdddddffffff555555ffffffc5445f65f44f475744f564f445544545f4f545745645c567575f5747",
  "4cf4g12/6fff456f6ff4efffef5f5f5d5fff5dg12/6f5f444f5f445f6f644f4f554fffff4f5f564f4f657f",
  "5f5dcfcffcffffff4f5f4465ff44667f66fcdfcc555f55755f55ffffffd55fff64df4446ff44567f646f7f",
  "6744fff4447fd6f45f6555ff55465ff4g12/66ff66666666fccccc5f555dfdddddffffffd4446f74545447",
  "544454746444644fccfffc445456444575555ff5465ff4ffffff44544475ff4e7f5546fddecc55557555f5",
  "f5fffffffddccf757c4457544477f67655d45ff7f4f455ff5f5555fd5f5f5d7754f4ffffff555f64"]

/-- Packed bitset 9 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask9 : Nat := sunMask% [
  "g117/6g35/777g12/eff66g24/7fffff6g11/7g20/77g20/7f777g10/effffffffeffefffff67fff7fffff",
  "ff7g19/7fff55ffffddffddddffffffdf7555g12/7ff777ffffffff77777f555ddffff5fff77fff5ff5fff",
  "f7g139/efeccddffdg34/eeeeffffffdffdg36/dffffffdeffefcefcdcfffffffffdddg33/cfdfffffffdf",
  "fcdfffddg22/dddfffffdfefceefefeeeg45/eeefeffeffcffcdfffeg14/effffffffdfdf7fff5ffffccce",
  "ffeefdfff5fdfff7g17/7g13/6ffe6ffffdfdfffffffffdfdg11/effffff7fffddffffffff6ffeg12/7f7f",
  "77g12/7f7ff7g10/767f6f7g15/cffdffff77ff6ff7ffffff7fdf7fffff757ff5fdffffffdffdfffff575g",
  "12/7ff7g11/677ffffffcffcf4efff7g11/77fffff7ffffff7ff7f5ffff7fff7fffffeffffff7g53/7ffff",
  "67ffffff7fff6g32/dg54/dfffdfffdffdg245/dffffffffddfdffffff5f55f5g30/6ff475eff4f5ffffff",
  "ffd5ffff7f7ffffff6g16/ddff6ffcffffefff7f5dffffddg26/6f66ff5f7dg10/dfff4g14/effffffffdf",
  "557ffff7ff7ffeffdffdff7ff57fdff5g12/7ffff7g11/66f7ff7fffff5ffffffff5ff5ffffffff7ff6g12",
  "8/55fffffffdfff575fff5f5g14/7f7g10/777ffd57ffff7f5ffff7fff75ffff7f7fff7g11/5f75"]

/-- Packed bitset 10 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask10 : Nat := sunMask% [
  "g117/7g35/7g17/6g25/7g39/7g22/77g29/7ffff7g32/5ffffffffddddg24/7g20/dddg14/7ff5g148/dd",
  "g274/dg27/dfdf7g23/dg56/dfdg18/7fffddg42/7f7g35/cffdg18/7g10/5g123/7g53/7ffffeg103/dg2",
  "52/dg18/dg40/7g20/7g26/dff7g11/7g44/dg14/4g23/dffd7ffff7ffffffffdfffff7ff7ffdg15/7g22/",
  "7g14/7ff5g140/7ffffffffdg26/7g41/7g17/5ff5"]

/-- Packed bitset 11 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask11 : Nat := sunMask% [
  "g117/7g35/7g17/6g25/7g60/7f7g21/eg13/7g31/d5ffffffffddddffffffdffdddg12/7g13/77f77ff5d",
  "ddg13/7ff5g147/cdddffdg36/eeffffffdffdg152/efeeffffeeg47/effeffeffcffcg28/dfdfffffdg13",
  "/dfffdfdg44/dfdfffffffffdfdg22/ddffffffff6g33/7f7g14/6g20/cffdfffff7g12/7fdffffffff57f",
  "f7ffffffffdffdfffffdfdg12/7g14/6f7ffffffcffcfceg49/eg65/eg44/dg58/dfffdffdg245/dg18/df",
  "fdfdg30/7ff4f5fff4fdfffffffffdffff7g26/dff7fffffffeffffffdfffffdg26/7fe6fffffdg14/5g23",
  "/dfff7ffff7ffffffffdffdfffff5ffdffdg12/7g17/7ffff7fffffdffffffff5g143/7ffffffffdfffffd",
  "fffffdg14/7g14/7g11/dg14/7g17/5ff5"]

/-- Packed bitset 12 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask12 : Nat := sunMask% [
  "g117/7g35/7f7g15/6g25/7fffff7g11/7g20/7g21/7f7g295/ddg88/dg10/effffffdg11/dg33/cfdffff",
  "fffdfffdg27/dfdg73/dfffdg27/dg27/dg35/eg22/dg11/effffff7fffddffffffff6g33/7f7ff7g32/df",
  "fdffffffffeg11/dg92/7fffff7g11/5ffffffff7g83/6g87/dfffdfffdg257/dffdffffffdg35/6g55/6g",
  "11/7g41/5ffdg14/dg23/dg17/dfffff7fffffdg15/7ffff7g12/6f7g32/6g128/7g35/7g17/dg23/7g17/",
  "dff7"]

/-- Packed bitset 13 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask13 : Nat := sunMask% [
  "g117/7g35/7f7g12/eg28/7fffff6g11/7g20/7g21/7f7f7g19/efffffffff7g11/7g293/eg47/dfffffff",
  "effefcg16/dg33/cfdfffffffdffedg27/dfdg73/dfffdg27/dg12/efcffffffdfffffdg35/eg10/dg11/d",
  "g11/effffff7ffffdffffffff6ffeg30/7f7ff7g10/7effeg17/dffdffff77ff6ff7ffffff7fdf7g12/dg1",
  "7/dg42/eg16/7fffff7g11/5ffffffff7g83/6g91/dfffdffdg264/dffffdg39/6fdg44/7ffeg10/7g33/7",
  "f6eg46/77g11/effffffff7ffffffffdg12/7ffff7g11/eeg19/dg11/7ff6g128/7g13/7g21/7f7g11/7ff",
  "fdg23/7f7g15/5f77"]

/-- Packed bitset 14 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask14 : Nat := sunMask% [
  "fdff55f7d7f5ffffff77ff7g21/dff5g18/55f7fdffffff55f7fff7ff7g13/dddfdffeff77f7f7f7effeg3",
  "0/77fffffffeff6ee7f67fffffffeefefeg10/77f6fff6g13/effeg13/7ffff7ffff77g12/6fff7effffff",
  "fefffeffffff6efffefeff766effe7ffff77g19/dff5577fff5fccecfffffff5fd755g12/64ff7fffffff7",
  "fe66e5cd6574ffffce6f6764fff65ffff77feeffeg18/effff6g12/dg31/efffffeffffffffeeffff6dfff",
  "f7fffff7ffeffeg20/dfffecfecdg24/eefffefffffffeeeefffffffddg41/effff66f6f4eececd57dfd57",
  "7f7d5g12/77dff5g12/decedfffffffd7f6df66f7effffffff7g11/edfcefeffffeeeeffeccedfdddffdg1",
  "9/cfffdg13/eeeffeefeffccfeffccfffdg18/ccdfddg11/dffffffdfffffdffffdg13/dfffdg19/dfffdf",
  "ffffffdfffdg18/dffffdffff77f7eff4g30/77fff6ffffff7fef7efdeg20/dffff77ffeff6g11/efcffd5",
  "77d7f5ffffff5fdffdf7f7d5g27/6ffffffff66fefec4ffd646fff5fffffff6eff7ffffffdfdfddffff7ff",
  "7e6ffffeeffffff7g34/efffffffff7fefffff6g16/eg26/dffffffddg46/ddfffdfdffdfdffffdg25/cff",
  "cdefceeffffffffddfddg18/effffdfffffffeffeffeceddeffeffffffffecffedfffffffeg10/ecfecg11",
  "0/dffddfffffffddfddffffff55f75dg12/75ff7g13/55d65f55f6fdd5f65eddffeff7ff7fffeffeg16/ef",
  "6ffff6efffef7fff7g31/7fff6e6fff776fffffeffff66fff67g18/efffeffffff7fffff6fcdffd75fff57",
  "5fff5g12/65fff4fffffffefffe6ffffff4fffcf4fff6f4fffff7fff7f6fff6g121/dff7ffffffeffdfedd",
  "5df77d5fff5g13/7fff6g10/7ed5df7ff7g10/dffffdffff7ff7fff6ffffffdddfec"]

/-- Packed bitset 15 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask15 : Nat := sunMask% [
  "g154/7g13/efff7fffffffeg16/7g22/eg23/7g13/7fff7g19/6fffffffff7g11/7g23/55ffffffffdfdff",
  "fffff5ff755g12/7fff7g10/77f5fd75f7fffffffff7ffffff5ffff7g25/eg17/dg31/efffffefffffffff",
  "eg10/7g36/effefdg38/eeefffffffdg155/efeeffefeeffdffffdg38/eeffeffeffcffeg50/dfffffdg46",
  "/dg11/dg32/eg33/7g15/7effeg20/dffff77g27/7ffffffffdffffffff7f5g27/6ffffffff6ffefecg39/",
  "7g17/7g103/dg57/dffffffdg245/dg18/5ff7fdg12/7fff7g13/5fd67f7ff7fdg16/7g132/7ffffffffdf",
  "fdfffff5fffff5g12/7g17/6g10/cg17/7g140/dfffffff7ffffff5g28/7fffdf7g23/7g19/"]

/-- Packed bitset 16 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask16 : Nat := sunMask% [
  "g115/7fff7g34/7ffffffffefffee7g27/7g36/7fffffffff7g47/7f7fffffffff7g30/7g12/7ff777g13/",
  "6ff7g13/7efff7fffffff7ff7f6ffff7g30/effff6g12/dg31/efffffeg15/dffff7g91/dg100/dg11/d7f",
  "fdf66g46/dfdffdg38/eeffeffeffdfffffcg23/eg16/dffffffdfffffdg46/dg43/7fffdg46/7g24/dfff",
  "f7g30/dg16/ddg27/efffffffffefeffddffdfcefffdg31/7f7g47/eg11/efffff7g43/dffffffddg58/df",
  "fffdg46/ddg18/eg15/eg10/effffffffeffffdg157/dffddg13/5ff7g14/5d6fffffffff5f75ffffffff7",
  "ff7g138/effffff75fffdf5fffdg13/5g16/6ffffff4fffdf5g11/7g148/dfdf7g35/7fffdg15/dffffdff",
  "ff7g19/"]

/-- Packed bitset 17 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask17 : Nat := sunMask% [
  "g117/7g36/77g12/eg11/effeg13/7fffff6g58/7g12/eg16/7g11/77g132/effffeg44/efffffefffffff",
  "ffeg22/eg70/eg55/6ffefcffffffdfffd5g23/7g12/dfcfdfffffffdffedg27/dfdg19/dg53/dg31/dg14",
  "/dffffffdg88/dg11/dg71/dg30/7ff7fdg45/6g14/eg10/dg11/7g11/dffffffffeg13/7g34/eg34/eg33",
  "/dg64/dg300/dg11/dff67g11/7g30/eg10/7g35/7g60/eg35/7g11/eeg28/7fffff6g142/77g34/7fffdg",
  "32/7ffffffffdffd"]

/-- Packed bitset 18 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask18 : Nat := sunMask% [
  "ffffffffd7f5ffffff7fff7g79/dfffdg12/7g35/7g11/eeg27/77fffff6g30/7g23/effffeg11/eg16/77",
  "g10/77g132/effff6g44/efffffeg14/7g144/7ff7f7g35/7g12/dg11/dff7dg29/ceg18/dffffdg48/dg3",
  "4/dg11/dffffffdg88/dg11/dg71/dg81/eg25/dg18/dfffddffffffffe6g47/eg34/eg98/dg30/efceg12",
  "/ddg18/eg15/eg24/dg18/effecg184/75g11/7g30/6g46/7g60/6ffffff7g23/effff6g11/eeg16/7g11/",
  "7fffff6g138/dfff77g23/7g35/dg11/7ffffffdffffd"]

/-- Packed bitset 19 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask19 : Nat := sunMask% [
  "g117/7g32/7ff7f7g12/eg11/6ff6g13/7fffff6ffffff7ff7f7g18/df7g21/7f7f7g25/5fff7fffffff5f",
  "ff7g282/7g36/7ffff7ff7g13/d5ffffff7ff7ffffffffdf7fd5g20/77g16/dfddffffff5ff7dg18/7ffff",
  "ffff57d7ffffff7ff7ffffffffdg53/dfffdg27/dff7fffffffffeffffffffdg41/effffdg17/d7g10/eff",
  "ffff7ffffdffffffff6g33/7f77f7g14/eg17/dffddfdffdffeg11/df7g47/7g29/7ffffffdffff55fffff",
  "7g10/d5g22/7g49/6g53/dg53/dfffdfffffffdfffddg294/efffefffffff6ff67g39/6g11/7f7g23/77g1",
  "4/cffdg10/dfffdg14/effffffffdf57ffffff6f7fefffffffff7f7g23/77g12/efffeg15/dffdffffddff",
  "7ff6g128/7fdg11/7g21/7f77g14/dfdg21/5f5g15/7f7f"]

/-- Packed bitset 20 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask20 : Nat := sunMask% [
  "g117/7g35/7f7g24/eff7g13/7fffff7g11/7g20/7g21/7f7g39/7g323/7ffff7g90/dfffdg37/7ff7g62/",
  "dfffdg27/dff7g84/7g10/effffff7ffffdffffffff6g33/7f7ff7g32/dffdffffffffeg11/dg92/7fffff",
  "7g11/5g72/eg107/dfffdg363/6g11/7g26/7g32/dg23/dff7g20/7g26/7g47/6g128/7fdg33/7ff7g38/7",
  "g21/"]

/-- Packed bitset 21 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask21 : Nat := sunMask% [
  "g117/7g35/7f7g12/eg11/eff6g13/7fffff6g11/7g42/7fff7g25/7fff7fffffff7fff7g319/7ffff7g16",
  "/dfffffff7g55/dfdfffffff7fffdg18/7g10/d7ffffff7ff7g62/dfffdg27/dff7fffffffffeg50/eg23/",
  "7g10/effffff7ffffdg42/7ffff7g35/dg107/dfffff7fffff7g10/d5g22/7g49/6g475/eg13/7g23/77g7",
  "0/eg11/7g23/77g12/efffeg30/6g130/dg11/7g23/77g14/dfdg23/7g17/7f"]

/-- Packed bitset 22 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask22 : Nat := sunMask% [
  "g153/7f7g24/eff7g13/7fffff6fffffffff7f7g42/7g29/7g11/7fff7g282/7g41/7g90/7ff7g19/7ffff",
  "fffff7f7ffffff7ff7g62/dg34/7g84/7g10/effffff7ffffdg47/7g35/ddfdffdg107/5fffff7g11/5g72",
  "/6g107/dg11/dg311/eg43/eg38/7g32/dg49/7g24/7g35/dfffffdfffff6g228/"]

/-- Packed bitset 23 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask23 : Nat := sunMask% [
  "g150/7ff7f7g12/eg11/6ff6g13/7fffff6g11/7g42/7g29/7g11/5fff7g342/5g18/dffff5g38/dffdfff",
  "fff7ff7g19/7fffffffff7f7ffffff7ff7ffffffffdg53/dg34/7fffffffffeg50/eg23/7g17/7ffffdg45",
  "/7f7g35/ddffffdg101/dfffff5fffff7g11/5g22/7g49/6g119/dg355/eg38/7g14/eg51/7fffeg11/7g2",
  "4/7g12/efffeg18/dfffffdfffff6g182/dg23/dg21/"]

/-- Packed bitset 24 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask24 : Nat := sunMask% [
  "ffffffffd755ffffff7fff7g13/dfffdg43/7g17/dfdfdg10/777g33/7f7g12/efffefffffff6ff6feg10/",
  "776ffff6ffffff7fff66g18/5fffdg13/efff6g18/cg12/4fffd7dffffd5fff5g133/efff56g10/dg17/7g",
  "15/efefffefdfffffffeffff6g10/dg55/cff64g17/6g34/7f7ffffffcff744ffffff6fd6f4g27/7cffff7",
  "g16/dfcdffffff7ff6dffffffdfffffffff7f7ffffffcfd6c6ffffff6ff6e7ffffffdfffdg13/eff6fffff",
  "7g11/7fdfffffdffffffcffedeg28/e5ffffffffeefcffffff5g41/efeg15/dfffff5fffff6feffeffffff",
  "6ffffdg11/dg24/dg22/dg18/dffffddg29/7ff7g26/eff6eg16/6edg12/6ffff7fffffdffffd76ffff7ff",
  "ffff7ff7d5fffffffff67g11/7g34/eg14/6g17/6ff7g54/dg18/dg18/dffffddfffdg25/6fc66fffffff7",
  "fff55g12/effffffff7f7g10/6g24/d7fff776ff7f7ffffff6ff64g166/6fcffffdg10/6deg10/7g27/eff",
  "6g10/7g24/7ffffffffef7fffeg25/7g25/6fff66ffffff7fff7g24/7g10/6eefffefffffff6ffff6fffff",
  "d7ffff77ffff6g30/dfff5g13/dff66g17/7fffffeg13/dfffffffdff7effff7g22/57ffffffdfff77g16/",
  "dffffff7g14/dfdg13/dffffdg11/7g10/7d"]

/-- Packed bitset 25 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask25 : Nat := sunMask% [
  "g117/7g37/7g12/efffefffffffeffeg13/7fffff6ffffff7ffff7g18/7g40/eg12/7g11/7fff7g293/eg4",
  "7/ddffffff7ff7fdg50/dfddffffff7ff7dg18/7fffffffff7d7ffffff7ff7ffffffffdg38/7g14/dfffdg",
  "30/7fffffffffefcffffff5g41/eg23/7g10/effffff7ffffdg83/ddg81/eg24/dffffd7fffff7g10/d5ff",
  "fffffff6g12/7g34/eg14/6g118/dg315/6g43/eg10/7g24/7g10/7g59/eeg10/7g24/7g10/6eefffeg19/",
  "7ffff7fffff6g142/77g23/7g14/dg43/7f"]

/-- Packed bitset 26 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask26 : Nat := sunMask% [
  "ffffffffd7f5ffffff7fff7g96/7g48/eg11/effffeg10/77fffff6g30/5fffdg36/eg12/4ffff7fffffdd",
  "fff5g133/effff6g10/dg17/7g15/efefffefffffffffeffffeg10/dg58/ecg61/efffccffffff7ffff7g2",
  "8/cg24/dffffff7fffdg18/7g10/ceffffff7ff7ffffffffdg38/7g14/dg34/dg11/dffffffdg88/dg11/d",
  "g71/ddg32/7g47/6eg13/6ffff7fffffdffffd7fffff7g10/ddfffffffff6g12/7g49/6g149/6fc6efffff",
  "ff7fff55g23/7g10/6g24/dffff77fffff7ffffffeffecg166/6feg15/7deg144/6fffe6ffffff7g28/7g1",
  "0/6eeg11/6ffff6g11/7fffff6g34/7g17/6g17/7g27/dff7fffff7g34/77g23/7g35/dg23/d"]

/-- Packed bitset 27 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask27 : Nat := sunMask% [
  "ffffffffdfffffffff7g65/7g19/dg63/eg11/6ffeg13/7fffff6g11/7g18/7g21/7g18/cg12/5ffff7fff",
  "ffd5fff7g342/5g65/dffffff7g22/7g11/7ffffff7g11/dg53/dg34/7fffffffffeg50/eg41/7ffffdg59",
  "/dg23/ddg81/edg17/7fffffdfffff7fffff7g11/5g22/7g49/6g94/dg24/dg314/eg146/6fffefffffff7",
  "fff7g24/7g10/6eefffeg12/7fffffd7ffff7fffff6g228/"]

/-- Packed bitset 28 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask28 : Nat := sunMask% [
  "ffffffffdff5g106/77g76/77fffff6g10/eeg59/eg17/7fffffdffff7g275/7g65/ecg64/edg17/dg11/7",
  "g10/eeg65/dg41/dg62/eg44/dg83/dg81/eg19/7fffffdfffff7fffff7g11/dg224/df7g11/75g23/7g10",
  "/7g29/77fffff7g177/efeg17/eg148/66g35/7g10/6effffeg12/6fffffdfffff7fffff6g34/7g17/7g17",
  "/7g27/dff7fffff7g120/"]

/-- Packed bitset 29 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask29 : Nat := sunMask% [
  "ffffff57d7d513ff11379f391393b1f393131bdf939b9f99fbbbbffbb3331f9351g12/339315139f33ffff",
  "ff139b199bbb9dfffffff3ff1113ff114fff4cffffff8aff9a0fff838fff0202ff003affa253ff0013ff11",
  "13ff9b27ff04ffff1346ff6412fff98aff88g12/02df1006df00f2de8102db126afaf28fdf88ffffff3bfa",
  "6a12da0017db3113fb3322fe144ffa139ffb3542da0f8ffaf8ffffff0f82818a9f8a8f8f889f93918a8ada",
  "0afa8f8a8f880e92847ab2a21a8283ffffff13939362828f8f829302a2a482828c8aaa88ffffff0f8f040f",
  "cf002f8f8f0f8e094f8e12ffcea2ffffff0ffe003faea2ff9f111f9f111f9f533fcf048fffdbdfffbd3fae",
  "2a8faf88ffffff339f11ffffffbf9f99339313739313ffd393bb9f9977d75d3bb3333393133393113f93ff",
  "33939533931373f33577d77dbbbf99ffffff13d71302cf01ffffff02c60122c6128ad68282cf028afec83f",
  "e6221ff60013df3113f71323c604fffffff2e62442e60acaee88ffffff02f20ff6ff4506ff4102ff0102f2",
  "1b2af2a392ff0f06f2033af32312f20f17f3151bfbf333f7f502f213fafbbd4ef64d8afa89ffffff9b9fff",
  "8afffa8ecff88e8efdca8efafffffffa8ff88b9ef8baaefaba8ef89bdff9fffffffa8efececfff8aaefc8a",
  "8ef88afff8ffffff53bb31139f31ffffff9b9bb9bb9bbb5fdff7939f3573db333bbb379bbbb9ffffff57df",
  "77bffb3513fb3313bb3513bb3g13/ca8a88ca9f88ce8f88fa8a8dca8a9acbca8bca8f88cfdeccfbeaaaff8",
  "a88fbbbbbdf9b9bea8a8cffffffcaaaacffffffcfeeccffffff038201078f40078f0003820f9b8ada8bc28",
  "2ffffff0392107fe66657cfcf57d7f5139333238204ffffff03a22403ff088baaa8ffffff13b311ffffff3",
  "7bf1113b31113b3f33bf3f7bfbf1f13b3113bb333ffffff93f31113b317b3b39f17b71377f77557f75g13/",
  "02c24f0f8f01068f410f820f0282130aca83828f0122f3f33aa223ffffff33f3b79b9b9b22820746d65702",
  "a22502f20d8aaa89g115/2c248f2cf08fffffffacaf9f3f33ffecfdef6cf4ef2f348faf22af2f21affffff",
  "f3d31bf2ca0ff2e23bfaeaecf2c208faea88fffffff2833242cf12ce8f9af382134682124ec6d6c28f56ca",
  "9f1f7aa633528f1fd3979357d777628356ca8e9b62a2f752931ag12/22af22228f00268fa0f2ff23268f92",
  "2aef83a28f4f73ff113aaf623f8f0833df1f339f13228f0666cff7g12/aaaf88ffffff82a20ffa8f88a68f",
  "20a386018a8a9a8ac282828ff4829321baaa2f928220db9f1593d317e2830482829782af24828208g12/bb",
  "fb9fffffff9fff9dfffffffbfbffbbfb9fbbffbf9bfb9fbbfbfffbfb9dbfffbg12/ddfffdfbbfbbd9bff9d",
  "9bfb9d"]

/-- Packed bitset 30 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask30 : Nat := sunMask% [
  "ffffff57d75513ff11379f31139331f393131bdf939b9f99fbbbbffbb3331f9351g12/339315139f33ffff",
  "ff1393199bbb9dfffffff3ff1113ff114fff44ffffff8aff9a0fff838fff0202ff003aff2213ff0013ff11",
  "13ff1323ff04ffff1346ff6412fff98aff88g12/02df1006df00f2da0102db122afaf28fdf00ffffff3bfa",
  "6212da0013db3113fb3322fa140ffa131ffb3502da0f8ffaf8ffffff0f82818a9f8a8f8f881f93918a8ada",
  "0af28f8a8f880292843ab2a2128283ffffff13939322828f0f829302a2a402828c8aaa88ffffff0f8f040f",
  "8f002f8f0f0f8e010f8e12ffcea2ffffff0ffe003fae22ff9f111f9f111f9f533f8f048fffdb9fbfbd3fae",
  "2a8faf88ffffff339f11ffffffbf9f99339313339313ffd393bb9f9977d7553bb3333393133393113f93ff",
  "33931533931333f33577d77dbbbb99ffffff13d71302cf01ffffff02c60122c6120ad68282cf028afec83f",
  "e6221ff60013df3113f71323c604fffffff2e62402e60a8aee88ffffff02f20ff6ff4506ff0102ff0102f2",
  "132af2a392ff0f02f2033af32312f20f13f31513f3f333f3f502f213fafbbd46f64d8afa89ffffff9b9fff",
  "8afffa8e8ff88a8efd8a8efafffffffa8ff88b9ef8baaefaba8ef89b9ff9fffffffa8efececfff8aaefc8a",
  "8ef88afff8ffffff13bb31139f31ffffff9b9bb9bb9bbb5fdff7939f35339b333bbb379bbbb9ffffff57df",
  "773ffb3513fb3313bb3513bb3g13/ca8a88ca9f88ce8f88fa8a8dca8a9acbca8bca8f88cfdeccfbaaaaff8",
  "a88fbbbbbdb9b9bea8a8cffffffcaaaacffffffcfeeccffffff038201038f00078f0003820f9b8ada0bc28",
  "2ffffff0392107fe66657cf4f57d7f5139333238204ffffff03a22403ff088baaa8ffffff13b311ffffff3",
  "7bf1113b31113b3f33bf3f7bfbf1f13b3113bb333ffffff13b31113b31733b31f13b31377f77557f75g13/",
  "02820f0f8f01068f010f820f0282130ac283828f0122b3f33aa223ffffff33b3379b9b9b22820746d65702",
  "a22502f20d8aaa89g115/2c208f2cf08fffffffacaf9f3f33ffecfdef6cf4ef2f348faf22af2f21affffff",
  "f3d31bf2c20ff2e23bfaeaecf2c208faea88fffffff28332428f12ce8f9af382134282124ec6d6c28f5642",
  "9f1f7aa233528f1f53931357d777628356ca8a9b62a2f752931ag12/22af22228f00268f20f2ff23228f12",
  "2aef83a28f4f33ff113aaf623f8f00339f1f339f13228f0666cff7g12/aaaf88ffffff82a20ffa8f88a68f",
  "20a382018a8a9a8ac282828ff4829321baa22f928220939f15939317a2830482821782af24828208g12/bb",
  "fb9fffffff9fff9dfffffffbfbffbbfb9fbbffbf9bfb9fbbfbfffbfb9dbbffbg12/ddfffdfbbfbbd9bff9d",
  "9bfb9d"]

/-- Packed bitset 31 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask31 : Nat := sunMask% [
  "fffffff7d7f557ff19bf9fbffffffff7df1f1fdf9f9f9fb9fffbbffff33bg18/37f39ff7bf3bg12/9fbb9f",
  "fffffff7fff1g19/aff9f8fff8f8fffb2fbffbfbeffaad3g10/bbffbbg10/33e6g10/8afffcg12/1fff199",
  "fdfd9fffffffbdf1f7fffff9fdfb9ffffffbbfffbg12/1fff333bfff5ffff77bg23/bffff3aeffaaafffaf",
  "fffffffeafff2effafbeafbf2ef2a67ef2aa3eaff3ffffff37b3b36ff2affffbbg25/affff44fff08afaf8",
  "fffffffffef3g13/3fff1fbffeabg12/5fff573fff15fffffbg26/9g23/dfdffffb9fbfffb9ffffddbffbb",
  "bbfbbffffffffbf9fffbffbbg10/bffffffffbfbf9dg12/46ff45g13/6cf5fcefecfffffffcefeccffffff",
  "5ff6fcffffff57f7d767f654fffffffeeefffffffffeffccg13/6ff558efff9fffffff6ff5f2ef6bf96ff3",
  "fffffffbfff3bf6feffffffff9ffffb37f7fff7ff3bg12/8eff9ffffffffbffff9bfffb9ffffdfffffffbg",
  "15/d9bfff9bbfffbbbg29/bg10/9bfffdfffffff3bff913ff7bg13/b9fbf5fdg15/3bffff9bbbf9fffffff",
  "7df7fbffbbdfffb3bg25/a9affcaff88g13/e9f9fcbdf8fffffffcffecdfbfaaeg12/df9f9beafaccfffff",
  "feabfffffffffcfffccffffffa3a2f367ff66afafeafffffffbafffabeaffffffff67f7767ff66eg12/7ff",
  "777g12/bfa2ffffffffabfaaeffffffbff3f1ffffffbfbf9bfffffff3bffffbf3ffffffff33f3133bf73bg",
  "12/3bb337b3f39ff7f7f7f7f7g20/eec6ffffffffee9fc9fffffffa8f1faacaafaa8fb9bff3f3baf22bg12",
  "/bbbb9beef6f7ffffffaef2ffffffffeefecdg115/efaf8g19/7ff3ffffffff6cf7ef6f3fffef2faf6f2fa",
  "fffffff7d31ff6fb2ff7f77ffeeafffffffffeff8dg114/afaffaaaffb8efafa9fffffff6cfbf3fffbfa3f",
  "f7fffffff3aff6e3faff8fffffff3ffbbf2ff3ff7g16/babfaeffffffa3effffafff9feeffbg12/cacfff8",
  "acff58bfff1baffffb2effbg12/effff5f3fff7a2g34/9fffbdfffffffbffffbbffbfbbffff9fffbfbbfff",
  "ffbg21/dffffffbbg10/dffffd"]

/-- Packed bitset 32 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask32 : Nat := sunMask% [
  "fffffff7d7f5g26/dfdfdfdffdg30/77f7dff7ff7g13/dg12/7fff7g30/effff6fffffffefffff7g26/77f",
  "eg11/efffeg12/7fff7g59/7f7fffffffff7g30/7eeffeg20/effeffeffffefffeffff6ef7eg16/6ff7eg3",
  "1/effff65fffffefeg36/eg20/7ffff7g32/dg31/dg11/ddg20/dg45/47ff4dg19/effcfffffffceffcdff",
  "ffff5g11/d7ffdf67ff57g22/eeg16/dfdffffdg48/dg29/dg23/dg28/ddffffdg48/dffffdfffffff7fff",
  "dffff7g21/dg44/dffff7g70/ecdfffeeg13/dfffdfeeffcdfffffffeg10/cfffecfffffff7f7fff7ff6ff",
  "fefeg15/eeg17/eeg16/7g16/eg12/eeg12/dg10/dg29/dg29/dg44/effcdg13/efeeffffffdfffffffeff",
  "eg17/dg26/efeeg152/7df7efffffffff6fff7f6fffffffff7f75fffffeff7ff7fffeg13/edg114/effffe",
  "eefffdfffffdg19/7ff7fffffff7eff6f7g12/7ffffffff7ff7g28/e7effffefffdffeg17/cfffdfdffdcf",
  "fffdfefffff6g16/effff5f7fff7g36/dg29/dg34/dg18/dffffd"]

/-- Packed bitset 33 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask33 : Nat := sunMask% [
  "fffffff7fff7g10/bg17/9fffffb9ffffbfffff3bg18/77fffff7ff3bg25/7fff3g28/9fdffff3fbffbfff",
  "ffbbd7g11/bffbbg10/bbg13/bfffdg12/7fff3g59/3g42/7ffffbbffffbg17/bg11/bfffffff7ffffbg16",
  "/bfffffbg30/75fff1bffff9g35/bbg16/5f7fff15fffffbg58/9fffffb9ffffddffffbbg22/bg37/5fff5",
  "g23/dfffffffdfffdfffffff5g11/d7ffdf77ff5dg23/dg16/dg23/bfdfffbg11/bbg17/bg10/bbg12/dg1",
  "7/dfffffdg29/dg53/dg16/bfffffbg37/bfffffbfff9g16/bdffffbg26/bffffdfffdg20/bff9fffffffd",
  "fffddfbffbg13/dfff9ffbffddfffffffbg10/dffffdfffffff3fff37g10/bg13/bg65/bffbg23/9g14/bg",
  "10/73ff5f7bff3bg13/bff3ff3ffdff7g45/9g13/bffbffbffb9fffffbfbffbbg13/bff9bg149/bg31/7g1",
  "7/7fffbfffffff7ff3fffffbff7ff7g17/bg120/bg10/bbg19/7ff7fffffff7bff7f7ffff9fffffff3ffbb",
  "f3ff3ff7g17/bg11/7g34/dffff5dffffdfffffff7g21/5g42/dfffbdg19/bffffdfffbffbfffffbg21/df",
  "ffffffbg16/"]

/-- Packed bitset 34 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask34 : Nat := sunMask% [
  "ffffffffd7f5g24/dfdfdg37/7ff7ffffff7g30/7g30/effffeg11/eg28/77g17/eg76/777ffff7ffff7g1",
  "33/effff6g10/dg35/eg17/5fffff77g64/dg107/cg19/dffffdffffffdff7df7ff7f7g22/ceg18/dg53/d",
  "g29/cg23/dg88/dg11/dg24/dfdg21/dffffdg17/dg32/dg27/cfdfcg16/eeg24/dg18/cfffcdffffffffe",
  "6g82/efffffffffeffeg119/eg12/ddg16/eg17/eg46/ecg155/7g10/6feg15/75g11/7fffeg13/eg115/e",
  "feffeg30/efff7g11/6effeg19/7g31/efeg27/dfefffeg19/eg20/5fffff7g36/dg64/dg18/dffffd"]

/-- Packed bitset 35 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask35 : Nat := sunMask% [
  "fffffffff7f7ffff99ffbfbg11/3fffdf9g10/bbffffbbbg18/7ff3ffffbf3g15/bbbg12/3g22/dfefffff",
  "effffaffffbffffffbg16/bbg10/37eg16/eg12/7fff19ffdfddffffffffdf1f7fffffffffbg12/bg12/7f",
  "ff33g10/7g30/3g20/bfff7g20/3fbg18/7ff3g32/effff67fff5dffbf9g11/7g23/abg12/7fff7f7fff15",
  "g56/dfdffffb9fffffbbffffddfffbbbg14/9g18/bg10/bfbg13/7fff5dg16/7fffffdfffffffeffecg12/",
  "dffffff7ff7df7ff7fdfffffffffeg12/eeg16/57g28/7g11/bbg28/bg36/bg35/bg71/bg14/bfbfffdg23",
  "/bbf9ffffffffdffffffbbdffffbg27/bfffffffcdg14/bfffffdf9g10/ecdfffbg16/9f9bffffddffffff",
  "ffbg23/bff36ffff7ffbffbffffffffbffffffbg32/7ff77g15/baffffffffefffaefffffffff7g10/bf9f",
  "ffffffffbffffff7g12/9fffffbg15/bfbfffffdg34/7g13/9g10/1ffffbbfffffbbfffbfbfffa2bg15/bb",
  "bg15/eg12/eg143/3g12/efffbfffff2fbfffbfafffffffff33ffffb3fffff7fffeag12/ag117/bffbffff",
  "ffffbfbbffffffffcfbfffffffeg15/efffeff8g10/bbg28/eeffffffefeg27/efefffeffff7effffdffff",
  "ffffeg20/5fffff7eg39/bg29/bg30/dg24/"]

/-- Packed bitset 36 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask36 : Nat := sunMask% [
  "g16/d9ff9fb9fffffff7ff33ffff93ff9f99ffbbbfffff33ffbff9g12/77f31df7bf3bffffffffbg20/bg2",
  "8/8bffffc2f3ff33ffffa3fffffffbfff9fbff9bf7fff5ffff9bf6fffffbfffdfafffcg12/7fff13ffdfdd",
  "ffffd1g11/7ffffddffffff7bfffb77ffffffdff9fbffbbg10/93ffffbffbdg15/effefbfffffbefffebff",
  "f7ffeeaffa7g11/6fb2e7fef2f3ffaffbg12/76f2efffeeffffffffeeaefeeffeeeffffffeffffeg10/8ff",
  "fffff5fff57g18/7fffabffffffdfffd9dfffdb7fff15ffffdbffffbffffffedfffbdffffffffbffbfffff",
  "fff9f99ffffffffdfdffffb9bffff99ffffddfffbbbffbffbffffffff9fffffff9dfffffffffbbffffffff",
  "fbfbg13/7fff5dg13/6cf7efefeceefcf4feefecfffffff7ff6fcg12/67f6fcfffffffeeeffeeeefefeefe",
  "cg16/55fffffff7fff1ffffff7ff3b3d7ffdg11/b377f7ffdffbddfffbfffffffff7f71bfffbbfffffffdf",
  "fbfffffffffbffffdg18/bg11/bffffdg12/bg29/bffffdbffffdbg16/dfffbbfffffffbfffbfbbfbbg19/",
  "bffffffbff9ffffffdfdffffffbbdfbffbbfffffffbbg16/bbbffdfffddffbffbffffddffbffffbff9bfff",
  "fffdfffddfbfbffffbffdfbbbffdfff9bfffbddffffffdbbfbfffffffdffffdfffffffbbffb6ffff3efbfa",
  "bf3f77ffbaffbfbf3f3ffffffebbabbg36/e7e6ffffffffebffag21/bf9ff3f7d1ffbff3fbf7ffffffff73",
  "b7557bf733fffffffbffdbfbbfbff7f7dff7b7fbf7ffffdg20/bffffff51ffffe9fff66fffff53fffac3ff",
  "ffd9fffbf3fff263fffffffffbfffffbdbfffag11/2g12/edg115/afafag13/afffffbff3fffffffffeffe",
  "faf36ffaf22bfff6fafffffffbfbbffefb2ffaf63ffaeafffafffefaeaag117/bffbffffffefbfabffffff",
  "efcfbaffffefefcfeffffffffbffefffeff8fbdffffbffbbefffbg19/ebafaeg16/dffeffeff7f6c5cecff",
  "effffffcfcff4dff7f5fefeeff7effcdfdffdffffffe6f7f4feeedfc6g38/bg20/bffffdffbbffbfbfffbg",
  "21/dfffffffbffbfdbfffdffffff"]

/-- Packed bitset 37 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask37 : Nat := sunMask% [
  "g22/bffffffff7fff3ffff9bffffb9ffffbfffff3bg18/77ff1fffff3bg29/bg28/9ffffff3f3ff3bg13/b",
  "fff9fbffbbg10/bbg13/bfffdg12/7fff1bffffddffffd1g17/dg12/77fffffffff9fbffbbg11/7g35/bg1",
  "7/bg23/bfffffbg64/9fffffff7ffff7g18/7fffbbffffffdfffd9ffffdf7fff1ffffffbg12/dfffbdg22/",
  "dg17/9fffffb9ffffddffffbbfffffbg16/9dg22/bg17/7g17/7fffffdg11/dg12/dg12/77fffdg23/dg16",
  "/d7g25/7g14/bbf7ffffdffffdg16/bbg12/dg17/dg35/dg53/dg21/bbfffffffbfffbfbffbbg29/9g16/b",
  "fffffbg26/bffffdfffdffffffbffffddfffffffbff9bffffffdfffddfbfffffffffdfbffffdfff9fffffd",
  "dfffffffbg10/dffffdfffffffbfffb7ffff3fffffffbfffffbfffbfbfffbfffffffbffbbg76/9ff7ffd1f",
  "ffff3g12/77ff5f7fff3bg10/dfffffbff7ffdg48/9ffff7fffff73fffffbfffff9fffffbffff7bg16/dbg",
  "29/dg119/bg22/3g30/bg10/bfffff3fffff7g149/bg11/bg20/bfffffffffdfbfffffbffbfffffbg20/bg",
  "20/dffffffff7ffddg12/dffff5dffffdfffffff7ffffdg12/7fff5g46/bg20/bffffdfffbffbg27/dffff",
  "fffbg16/"]

/-- Packed bitset 38 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask38 : Nat := sunMask% [
  "g23/9g10/bbffff9bfffffdffffbfffffbbg22/9dg35/bg29/bfffffff7ff33g17/bffffbbf7fff5g23/dg",
  "12/7fff1fffffddfffffbg17/dffffff7fffff77g11/bffbbg47/bg17/bg17/7fffffbg70/9fffffff7fff",
  "f7g23/bg10/d9ffffdf7fff1g23/bg23/d9g16/9ffffffdffffddffffbbg22/9dg22/bg17/7g17/7fffffd",
  "g11/dg30/dg23/dg16/d7fffffff7fff1g13/7g14/bb77ffffdfffddg30/dg12/bffffdg18/bg16/dg53/d",
  "bg16/dfffbbfffffffbfffbfbffbbg46/bffbg29/bffffdfffdg11/ddfffffffbffbfffffffdfffddg13/b",
  "ffffffff9fffffddg18/dffffdg12/7ffff7fffffff7ff7g414/bg22/3g17/7fffff3g17/bfffff3g155/b",
  "g44/bg14/bg20/bffbg17/dg25/dffff5dffff5g12/dffffdg11/5g46/bg25/dfffbg30/dg24/"]

/-- Packed bitset 39 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask39 : Nat := sunMask% [
  "g16/dbff9fbffffffff7ffbfffff9fffdffdfffbbfffffbbffbg15/77f71ff7bf3g65/eaffffbbffffabg1",
  "6/bbfffff5ffffbffeg15/eg12/7fff1bg10/d3g17/dfffffffbfffbg16/bbg10/bg51/bfff7g20/3fbffb",
  "ffbg12/7ff7g48/8g11/7g23/abg17/b7fff15g56/dfdffffb9fffffb9ffffddfffbbbffbffbffffffffbg",
  "18/bg10/bfbg13/7fffdg17/7fffffdfffffffeffecfffffff7ff7fdg12/7ff7fdfffffffffeg12/eeg16/",
  "5g26/7g14/bb77g13/bg12/bffffbg11/bg126/bbfffffffbfffbfbbfbg27/bff9ffffffffdfffffffbdfb",
  "ffbg35/dg11/dfffbffffbff9g11/ddfbfbg18/9fffffddfffffffbbg27/7ffff3fffffbfbfffffbbfffff",
  "f3fffffffffbfabbg39/efffffffffbffag350/effffffff3fffffffffeffefefbfffef22bfff7faffffff",
  "fffbbfffff3ffeff7ffeeafffffffffeffag127/efbfabffffffffcfffffffffefffeffffffffbffefffef",
  "f8fffffffbffbbffffbg20/bbfaeg16/dfffffefffffc7ffdfffffffffefcff5fffffdfffeefffeg20/5ff",
  "efffeg39/bg29/bffbfffffbg21/dfffffffbg16/"]

/-- Packed bitset 40 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask40 : Nat := sunMask% [
  "g16/dbffffb9fffffff7ffbbffff9fffffddffffbfffffbbg18/77ff3dg70/eef7ffb3g22/9bf7fff5ffff",
  "fffefffffffffdfffffeg12/7fff1bg11/3g16/ddffffff7fffff77g14/bbg11/7g40/ebfffffffefffag1",
  "6/e7fefff3g18/7g18/efffeffffeeg34/7g23/ebg10/d9ffffff7fff3g23/bg41/9fffffddffffddffffb",
  "bg22/bdg22/bg35/7effffdfffff6fefffcg25/7g22/effffeeg16/5ffffffff7fff3g13/7ffdg11/bb77f",
  "fffffffddg160/bbg11/bffffbbg46/bg41/dg11/dg23/ddg29/dg36/7ffff3ffffbg12/bg16/bg413/3g1",
  "2/efefffffeff3g23/3ffefffffeg146/bbg11/bg46/bg23/bg17/dg11/dg13/effff5fffff5ffffeg24/5",
  "ffffffeg39/bg29/bg30/dg17/dffffff"]

/-- Packed bitset 41 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask41 : Nat := sunMask% [
  "ffffffffd7d5ffff37ffbf3fffffffffb73g21/bfbbffbg18/bffff9f3bfffffffffbfbffbbbg11/11ffff",
  "77g16/dfffffdfffffaag11/bffffd9g10/dg11/13fffff6fffffdffff88g16/3fffff9fffffffffdf1g11",
  "/aag11/ag16/33ffff1dffff5g137/44ffff7fffff9fffffffffaf3fffefbg15/afaaffbf99g10/5fffff1",
  "5ffffdbg11/bg38/dfdfffd39fffffbbg26/dbg17/3f7fff7ffffbf9dfffffffff7dfffffa7g15/6bffff7",
  "9ffffff2g16/89fffffffff793fff795fffffffff7f6fffffbfffeccg16/77ffffdg10/2g12/7g10/73bff",
  "fbbg10/bg12/9bfffbg11/abdffffffff9ffffffffeg14/8eg10/bffag14/affeg20/dfffffaffefffff9f",
  "ffff9ffffffffbfbbffffbg15/9bbfffdfffffbfbfffffffffbfbfffbbb9ffffffffdfffffffbdffffbbg2",
  "6/9fbfffffeg15/9e9fffdb9g18/bg15/bbbfffffdffffffffbbg12/cdfffffffff623ffff66ffff33ffff",
  "fffffbfffffbg35/777g15/3fefffffbfffaaafffffffff71fffffffffbf1fffffffffb7fffff7ffffbf7g",
  "11/bg17/bfffffdfffff5ffff7fffff7g16/c75fffff77ffff55ffffffffd75fffcfffffff77fffffffffe",
  "6g15/dffffff75fffdf57fff7f7fff7fdfffecg125/7g16/33g11/6efffffffff6aafffbfafffffffff3fb",
  "fffb3fffff7fffebfeg10/abg116/af22ffff2fffbfbbffffffffcf9fffffdfffff6fffffffffaf6affaf8",
  "8g10/b3ffff7fffdff7g16/ccffffffffa60fffffafffff3bffffffffab9fffe7dfffbg11/bf3fff8bag17",
  "/17ff9ff7ffbff7fff7g18/dg11/bg10/bfffffb9g22/b9dg17/dg17/dffffff"]

/-- Packed bitset 42 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask42 : Nat := sunMask% [
  "ffffffffd7f5ffffffffbfbg10/73g21/bfbbffbg18/bffff9f3bg14/bfbg11/31g22/dfffffdfffffbag1",
  "1/bg16/dg11/13fffff6g11/cg22/dfffffffffdf1g11/bbg11/bg16/33fffffdffff5g137/74g10/9g11/",
  "3fffefbg15/afabffbff9g10/5fffffbdffffdbg56/db9fffffbbg45/bg10/bf9dg40/dffffff7g17/dg10",
  "/dg18/7g10/ceg22/dg10/2g24/3bg15/bg12/bbfffbg12/bdffffffffbg53/bg29/bg14/dffffffffbfbg",
  "21/dbbfffdfffffbfbfffffffffbfffffbbf9g16/bdffffbbg26/9fbg21/dedfffdfbg18/bg16/bbfffffd",
  "g22/cdfffffffff6bbg11/bg15/bg65/ebg21/bfbg10/7fffff7ffffbg13/bg17/bg11/dffff7g22/c77g1",
  "1/ddffffffffd75g12/7g10/6g27/df57fff7f7fffffffffecg142/73g22/6fffffbfbfffffffff3fffffb",
  "bfffff7g135/ef22ffffffffbfbfffffffffdf9g21/af6affaffbg10/b3ffffffffdff7g57/7g46/dff7ff",
  "fff7g34/bg10/bfffffbbg22/bg19/dg24/"]

/-- Packed bitset 43 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask43 : Nat := sunMask% [
  "g16/3fffbfbg10/73g23/bbffbg18/bffff9f3bg14/bbbg35/dfffffdfffffeag11/bg28/13fffffefffff",
  "dfffffeg16/3g17/3g11/bbg11/bg16/33g10/5g143/7fffff9fffffffffef7fffeg19/abfffff9g10/7ff",
  "fff15ffffdbg50/dfdffffb9fffffbbg26/dg18/bg10/bfbg17/eg16/6ffffffdffffffeg28/dffff7g13/",
  "eg10/eeg16/7g16/2g12/7g11/3bg15/bg12/9bfffbg11/ag34/9g11/bffbg14/bg23/dg14/9g38/9bbfff",
  "dg26/dffffffffdfffffffbdffffbbg34/eg15/beffffdf9g42/dg22/eg18/7fffffbg52/7g29/ag21/bf9",
  "fffffffffb7fffff7g18/bg17/bfffffdfffffdffff7g30/77ffffddfffffffff75g22/e6g190/33g12/ef",
  "ffffffff6abfffbfafffffffffbfffffb3fffff7ffffbfeg10/bg129/bfbbffffffffcg13/eg11/eeffeff",
  "8g10/bbg28/eeg38/eg23/eg20/7ffdff7fffff7g34/bg10/bg29/bg19/dg17/dffffff"]

/-- Packed bitset 44 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask44 : Nat := sunMask% [
  "ffffffffdfd5ffffffffbg12/7g28/bg23/df7g10/bffffbfbg11/11g34/bag16/dg11/dg11/1ffffff6ff",
  "fffdffff8cg32/dg13/bag11/ag17/3fffffdffff5g137/57g10/dg17/bg15/afaaffbf9bg10/dg11/dbg1",
  "1/bg45/7g53/bf7fff7fffffffdg10/dg29/9ffffffag16/89g10/d3fffffdg11/7fffffbffffceg22/dg4",
  "1/bg41/bdffffffffdg23/deg28/affeg20/dg14/9fffff9g10/bg21/dbg10/bfbg18/dg17/dffffbbg28/",
  "bg22/efffffbbg18/bg15/bfbfffffdg22/ddg10/bbg11/bg82/bg21/bf5g10/7fffff7ffffbg13/bg29/5",
  "ffff7g22/cf7g11/55g23/7fffffffffe6g27/df57fff7f7fff7fdfffecg166/7fbfffbfbfffffffff3fbg",
  "148/bbffffffffbg11/dg23/efeaffafaag11/bffffffffdg79/7g27/dff7fffff7fff7g18/dg22/bfffff",
  "fdg22/b9dg17/dg17/dffffff"]

/-- Packed bitset 45 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask45 : Nat := sunMask% [
  "g20/bg12/7g24/bbffbg23/9f3bfffffffffbffffbbbg47/eag11/bfffff9g10/dg11/1ffffffefffffdff",
  "ff8eg46/bbg11/bg16/33g10/5g167/bg17/aefffff9g10/7ffffffdffffdbg11/bg45/7dfffffbg46/bf7",
  "fff7ffffbf9g41/dffffffeg28/dg18/eg10/ceg33/2g24/7g34/bg11/ag34/deg10/bffag14/bffeg20/d",
  "g14/9g39/bffffdfffffbfbg27/dfffffffbdffffbbg56/db9g18/bg23/dg22/cg24/bg77/bffffag21/bg",
  "12/7fffff7g18/bg17/bfffffdfffff5g292/7fbfffbfbfffffffffbfbg10/7g147/bg11/dfffffffdffff",
  "feg11/eafffff8g10/bbg28/ceg40/dg17/7g23/dfffdff7fffff7fff7g41/bffffffdg22/bfdg17/dg24/"]

/-- Packed bitset 46 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask46 : Nat := sunMask% [
  "g16/7bffbfbffffff7fff73g16/bbfffffbbffbbg17/71fff9f37ffffffffbff9ffbbbg35/dg11/eaffffb",
  "fffffabfffff9ffffb7ffffdffffff5ffff9ffffffdfffff9ffffaeg16/3bg10/d7ffff3g11/9dg11/bfff",
  "ffdfffb3fffff77g10/1ffffbfdffdg29/bffbffffffffbg29/bffbg11/7g20/bg29/bf9fffffcfffff7ff",
  "feg19/aafffff9ffbffbffff7fffff15ffffdffffffdffaffeffbfbg29/dfffdfdffff39fff9f99fff7dff",
  "fffffffbbfbg27/bf5ffdfffffbfbg34/67fffffdfffffeefffecg23/5ffff7g11/efffffefefffeeeg16/",
  "7g11/47fff2g12/4ffffecfffff2bg10/37fffff7g10/9ffffbfdfffffffffag19/eg14/8eg10/9ffefffe",
  "fffffffeffaffeg20/cg11/8ffcg22/bbg14/bbbfffdfffff9fbg18/dffffffffdfffffffbdffffbffffff",
  "fffbg37/cfffbfffffdb9g10/ecg15/bbbg11/9dfffffffffafdg10/eg18/2ffff99ffffcfffffdfffff9g",
  "11/9g23/7g18/dfffff8ffffaeg340/3bg15/33fffffffffeffefffbfffff62ffffbfeg10/7fffff3fffff",
  "3ffffag10/efbeg128/bfbbffffffffdfffffffdfffffcg11/eefffff8g10/dfffffbfffeg17/efeeg23/d",
  "ffffc7ffdfdfffefdfffcff5fff7fffffeefffeffffffff7g10/d5ffcfdffffff5ffcefdg28/bg10/bffff",
  "ffdg10/b9g10/bffffffbg12/dg24/"]

/-- Packed bitset 47 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask47 : Nat := sunMask% [
  "g20/bfbg10/7g17/bbfffffbbffbg23/9f3fffffffffbfffffbbbg47/eaffffbffffffbg16/dg11/9g12/d",
  "fffffeg16/3g29/bg12/bg28/1fffffffffdg29/bffbffffffffbg65/bg31/9g15/eg19/aag22/15ffffdf",
  "ffffffffaffeg38/dffffffb9fffffbbffffdg40/bg10/bfbg34/6ffffffdg10/ecg23/dffff7g11/effff",
  "fefeffffeeg16/7g41/bbg28/9ffffbg11/bg34/9g11/bg17/bg23/dg11/9g25/bg15/bbffffdg35/dffff",
  "fffbdffffbg51/bfffffdf9g10/ecg29/ddg41/7ffffbbg28/bg53/ag341/bg16/3g13/efffbfffff6bfff",
  "fbg18/3fffff3ffffag12/bg129/bfbbffffffffdfffffffdfffffeg11/eeg16/dfffffffffeg19/eeg23/",
  "dg23/7g14/eg20/5ffcg12/efdg28/bg28/bbg10/bg19/dg24/"]

/-- Packed bitset 48 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask48 : Nat := sunMask% [
  "g17/bg33/bbfffffbbg26/df3g16/bg48/eeg28/dffffff5ffff9g12/dg22/7bg11/7g16/ddg11/bg28/bf",
  "ffffffffdg32/bg142/eeg11/bg10/3g18/eg38/dffffffb9fffffddffffdg40/bg12/bg41/dfffffeffff",
  "ecg40/efffffefefffeeg17/7g11/57g16/dg11/bbg28/9ffffbg11/bg127/bg15/bg40/dfffffffbfffff",
  "bg47/dg23/dg16/bg13/dg41/bfffff9ffffdg23/9g53/ag342/bg15/bg10/effefffbfffffe3g23/3ffff",
  "f3ffffag10/efbg132/bffffffffdg49/bg53/dfffdg11/eff5fffffffffeeg24/5ffcfdg10/efdg46/dg1",
  "0/b9g30/dg24/"]

/-- Packed bitset 49 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask49 : Nat := sunMask% [
  "g16/7fffbg12/7g17/bbfffffbbffbg23/9f3g12/bffbbbg47/eag11/bfffff9g10/dg11/9g12/dffffag1",
  "7/7g29/bg12/bg16/77g10/7g185/aefffff9g10/7ffffff5ffffdg12/eg38/dfffffffdfffffbg46/bg10",
  "/bfbg41/dffffffeffffcg23/5g24/effffeg17/7g16/2g12/efffffdfffff6g18/7g10/9ffffbg11/ag19",
  "/eg14/8g11/bg17/bffeg20/dg14/cg38/bbffffdfffffbfbg27/dfffffffbdffffbg51/bfffffdb9g10/e",
  "cg30/dfffffffffbg12/eg24/9g16/9g11/9g48/8ffffag341/7g16/7g17/bfffff7fffffbg18/7fffff7f",
  "fffbg142/bffbffffffffdfffffffdfffffeg11/eefffff8g38/efeg41/dg41/d7ffdffffffff7g45/bfff",
  "fffdg10/b9g10/bg19/dg24/"]

/-- Packed bitset 50 in the quad geo1r11neg z certificate. -/
noncomputable def certificateQuadGeo1R11NegZMask50 : Nat := sunMask% [
  "g16/7g34/bbfffffbbfffbg22/df3g12/dfffbg48/eeg28/dg11/9g12/dffffag17/7g42/bg28/7fffffff",
  "ffdg32/bg142/eeg38/effeg38/dg19/dg40/bf7ffdfffffffbg41/dfffffefffffcg48/effffeg17/7g71",
  "/9ffffbg11/bg34/eg18/eg89/bg40/dfffffffbdffffbg58/b9g10/ecg30/dg41/efffff9g16/9g11/9g4",
  "8/cffffag383/3ffffbg18/3fffff3ffffbg12/bg132/bffffffffdg122/7g35/5ffdfdffffff7fffffdg4",
  "6/dg10/b9g10/bg19/dg24/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R11NegZMask0
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R11NegZMask1
private noncomputable def m5 : Nat := certificateQuadGeo1R11NegZMask2
private noncomputable def m6 : Nat := (sunMask% ["g2160/"])
private noncomputable def m7 : Nat := certificateQuadGeo1R11NegZMask3
private noncomputable def m8 : Nat := certificateQuadGeo1R11NegZMask4
private noncomputable def m9 : Nat := certificateQuadGeo1R11NegZMask5
private noncomputable def m10 : Nat := (sunMask% ["g2160/"])
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := certificateQuadGeo1R11NegZMask6
private noncomputable def m13 : Nat := (sunMask% ["g2160/"])
private noncomputable def m14 : Nat := (sunMask% ["g2160/"])
private noncomputable def m15 : Nat := certificateQuadGeo1R11NegZMask7
private noncomputable def m15c0 : Nat := certificateQuadGeo1R11NegZMask8
private noncomputable def m16 : Nat := certificateQuadGeo1R11NegZMask9
private noncomputable def m17 : Nat := certificateQuadGeo1R11NegZMask10
private noncomputable def m18 : Nat := certificateQuadGeo1R11NegZMask11
private noncomputable def m19 : Nat := certificateQuadGeo1R11NegZMask12
private noncomputable def m20 : Nat := certificateQuadGeo1R11NegZMask13
private noncomputable def m21 : Nat := certificateQuadGeo1R11NegZMask14
private noncomputable def m22 : Nat := certificateQuadGeo1R11NegZMask15
private noncomputable def m23 : Nat := certificateQuadGeo1R11NegZMask16
private noncomputable def m24 : Nat := certificateQuadGeo1R11NegZMask17
private noncomputable def m25 : Nat := certificateQuadGeo1R11NegZMask18
private noncomputable def m26 : Nat := certificateQuadGeo1R11NegZMask19
private noncomputable def m27 : Nat := certificateQuadGeo1R11NegZMask20
private noncomputable def m28 : Nat := certificateQuadGeo1R11NegZMask21
private noncomputable def m29 : Nat := certificateQuadGeo1R11NegZMask22
private noncomputable def m30 : Nat := certificateQuadGeo1R11NegZMask23
private noncomputable def m31 : Nat := certificateQuadGeo1R11NegZMask24
private noncomputable def m32 : Nat := certificateQuadGeo1R11NegZMask25
private noncomputable def m33 : Nat := certificateQuadGeo1R11NegZMask26
private noncomputable def m34 : Nat := certificateQuadGeo1R11NegZMask27
private noncomputable def m35 : Nat := certificateQuadGeo1R11NegZMask28
private noncomputable def m36 : Nat := certificateQuadGeo1R11NegZMask29
private noncomputable def m36c0 : Nat := certificateQuadGeo1R11NegZMask30
private noncomputable def m37 : Nat := certificateQuadGeo1R11NegZMask31
private noncomputable def m38 : Nat := certificateQuadGeo1R11NegZMask32
private noncomputable def m39 : Nat := certificateQuadGeo1R11NegZMask33
private noncomputable def m40 : Nat := certificateQuadGeo1R11NegZMask34
private noncomputable def m41 : Nat := certificateQuadGeo1R11NegZMask35
private noncomputable def m42 : Nat := certificateQuadGeo1R11NegZMask36
private noncomputable def m43 : Nat := certificateQuadGeo1R11NegZMask37
private noncomputable def m44 : Nat := certificateQuadGeo1R11NegZMask38
private noncomputable def m45 : Nat := certificateQuadGeo1R11NegZMask39
private noncomputable def m46 : Nat := certificateQuadGeo1R11NegZMask40
private noncomputable def m47 : Nat := certificateQuadGeo1R11NegZMask41
private noncomputable def m48 : Nat := certificateQuadGeo1R11NegZMask42
private noncomputable def m49 : Nat := certificateQuadGeo1R11NegZMask43
private noncomputable def m50 : Nat := certificateQuadGeo1R11NegZMask44
private noncomputable def m51 : Nat := certificateQuadGeo1R11NegZMask45
private noncomputable def m52 : Nat := certificateQuadGeo1R11NegZMask46
private noncomputable def m53 : Nat := certificateQuadGeo1R11NegZMask47
private noncomputable def m54 : Nat := certificateQuadGeo1R11NegZMask48
private noncomputable def m55 : Nat := certificateQuadGeo1R11NegZMask49
private noncomputable def m56 : Nat := certificateQuadGeo1R11NegZMask50

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [54013, 17182, 5533, 55382, 50289, 110157, 81631, 97307, 94629, 19420, 13720, 97336, 61021,
    55699, 33929, 32488, 187358, 134199, 33895, 71990, 81669, 90638, 25546, 71939, 77930, 31730,
    29787, 61068, 33821, 46294, 78124, 97562, 55443, 96842, 34485, 49373, 23560, 95264, 149431,
    115482, 440, 14184, 96763, 91578, 31831, 137073, 101449, 103727, 76658, 34631, 50376, 1027,
    23933, 85968, 96531, 5741, 1241, 1064, 55977, 6899, 200011, 127911, 158030, 71964, 97633,
    46488, 46307, 24376, 54563, 125403, 46650, 899, 184686, 72075, 65951, 62398, 161767, 14395,
    22029, 22438, 23569, 18837, 18949, 51157, 115493, 186158, 46656, 85842, 78138, 20054, 6590,
    84998, 640, 66076, 49482, 839, 80534, 124183, 115545, 108990, 92533, 81685, 96345, 61447,
    72585, 105854, 59765, 17981, 34460, 34758, 72210, 63326, 87323, 111616, 18065, 112153, 96959,
    92654, 7605, 129572, 14762, 17677, 124471, 39034, 96890, 101706, 96794, 67825, 96134, 98572,
    1425, 125908, 35106, 97983, 40170, 162919, 72762, 32897, 81976, 101792, 98185, 52850, 94732,
    111746, 78336, 31858, 159383, 115669, 94787, 81732, 67924, 70958, 63881, 159595, 41697, 63419,
    47028, 110807, 170591, 105857, 77085, 93065, 90601, 9574, 9597, 36095, 154302, 155794, 105696,
    51459, 87593, 214715, 142016, 79481, 150855, 8133, 14478, 3202, 96087, 48037, 55009, 97817,
    115728, 189579, 115841, 22684, 111700, 34797, 35907, 147851, 130576, 78409, 147924, 140344,
    115932, 24637, 56861, 115827, 96563, 51408, 136033, 131780, 35568, 64119, 92246, 95344, 97034,
    118177, 85671, 2208, 105950, 24709, 103334, 102390, 134484, 40879, 96101, 32544, 9621, 111876,
    174107, 61586, 24139, 41048, 36380, 73219, 78198, 164855, 9047, 109228, 110357, 148062, 32124,
    57100, 188116, 1971, 57390, 115913, 79530, 95849, 98837, 112070, 194292, 40935, 57277, 52582,
    53622, 41590, 41605, 103820, 71431, 110873, 115990, 87881, 119243, 116064, 219436, 97130,
    82825, 200987, 158523, 125342, 64584, 110908, 9901, 197238, 137844, 91818, 214728, 116219,
    213486, 219440, 94959, 187603, 94975, 151184, 174978, 213488, 151214, 99354, 116333, 99382,
    21879, 16080, 173630, 116438, 213716, 116456, 88348, 168358, 185076, 3838, 106633, 116522,
    88412, 116601, 128017, 153703, 91919, 157720, 48393, 43318, 57999, 116668, 106947, 154434,
    110749, 116709, 36863, 116729, 112670, 81747, 127144, 136679, 203357, 116771, 151714, 116844,
    116869, 116892, 10958, 205760, 132798, 178834, 213938, 93855, 99767, 145236, 175070, 116997,
    175085, 117016, 169664, 214615, 117049, 118379, 136750, 88861, 177663, 118388, 93952, 50086,
    117072, 128935, 109668, 117130, 60300, 104956, 185386, 104984, 37072, 96253, 117612, 117629,
    140227, 147504, 67528, 115196, 214130, 121133, 179153, 218951, 201254, 117664, 16786, 209619,
    126763, 125265, 157108, 164475, 117699, 117753, 81434, 45529, 120733, 152783, 161501, 108427,
    111376, 117792, 214815, 65720, 136414, 100917, 152890, 214834, 108531, 13281, 85515, 122605,
    213294, 213173, 117977, 117990, 108659, 157347, 110140, 201947, 195170, 84951]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [5496]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5496]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [49185, 21530, 19374, 17125, 56, 17082, 5651, 33781, 21553, 46175, 18791, 50837, 94611, 38761,
    17265, 13826, 17433, 5724, 111232, 76506, 21536, 19461, 130521, 13820, 141147, 822, 39021,
    34387, 924, 39464, 53226, 17465, 66027, 54534, 597, 22036, 17597, 46404, 103680, 187266,
    49345, 49500, 6388, 113780, 90479, 14341, 51064, 39491, 13983, 70727, 72031, 72324, 144453,
    95221, 62424, 25912, 207645, 17490, 72255, 91680, 46829, 14703, 52662, 140497, 178310, 14121,
    46726, 15508, 76757, 72314, 22727, 6663, 150258, 60888, 111915, 49777, 14459, 78951, 77264,
    53336, 19105, 98253, 159490, 154279, 119184, 72092, 13959, 34770, 165617, 130872, 171048,
    92592, 137159, 87379, 105631, 154545, 54729, 39988, 72518, 95694, 27047, 40308, 40321, 90109,
    82556, 56886, 96297, 118896, 8680, 110482, 85080, 141911, 119975, 111845, 118201, 69362,
    15932, 66532, 36602, 32260, 2320, 57012, 104758, 26491, 137460, 148033, 47421, 60711, 36413,
    110847, 60720, 51713, 121342, 3129, 146071, 51391, 105900, 137495, 61967, 98706, 81338, 41850,
    94874, 98257, 93094, 41265, 77094, 81711, 26834, 115896, 66485, 15353, 101628, 144523, 82338,
    118245, 119216, 51478, 15370, 47561, 26500, 171178, 64162, 66514, 30085, 41473, 97793, 60126,
    51962, 35674, 87497, 77158, 35707, 8231, 155923, 203857, 150984, 93206, 212328, 64609, 193318,
    189893, 174010, 99274, 123147, 69869, 71227, 219694, 158615, 221481, 83088, 156190, 192545,
    10448, 142402, 36708, 119340, 160088, 162734, 79669, 96743, 220001, 43751, 93936, 203217,
    83708, 220677, 79830, 60338, 59123, 108124, 152556, 203269, 25001, 78246, 161022, 111184,
    25072, 195137, 175436, 38665]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 5504, 17140, 25149, 38719, 25159, 49641, 144, 110463, 25437, 34750, 65885, 5752, 17642,
    61159, 90780, 34690, 86585, 49298, 39098, 164683, 39397, 6233, 95644, 119487, 54556, 55542,
    92671, 92208, 62766, 96931, 72111, 25224, 71540, 7183, 20240, 167972, 41190, 73372, 42133,
    17889, 27237, 32185, 82123, 94913, 16164, 88590, 74533, 165924]
private theorem eq5 : m4 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [5496]
private theorem eq6 : m4 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [5504, 49205, 52467, 93, 25401, 13551, 25149, 126846, 25437, 50344, 17445, 34750, 21906, 62766,
    76521, 61159, 145339, 135067, 19607, 23586, 17642, 140324, 101361, 92208, 13700, 34690, 19741,
    164683, 19590, 14527, 55542, 49543, 7235, 92671, 70804, 49298, 5752, 55459, 72111, 144957,
    144178, 54556, 14685, 77305, 79415, 40707, 80010, 78373, 161176, 20026, 41190, 73372, 53544,
    8724, 98299, 27237, 32189, 158312, 112091, 73648, 21125, 3713, 222635, 28443, 74533, 208963,
    144669, 84695, 223011, 108473, 199709]
private theorem eq7 : m4 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [17140, 25149, 93, 144, 65885, 110463, 31716, 17337, 61159, 84977, 21906, 62766, 34690, 145339,
    1594, 18061, 19607, 23586, 54077, 135067, 81841, 17642, 19741, 55459, 164683, 50947, 60457,
    168416, 140324, 7183, 131143, 7235, 149856, 33864, 49298, 72103, 105269, 68815, 77305, 80010,
    119433, 95766, 20026, 73372, 111276, 98299, 32185, 87623, 137352, 19016, 98332, 103866, 98533,
    3713, 219037, 222635, 19229, 106777, 153630, 139523, 28443, 4796, 37128, 38248, 23353, 110573,
    108473, 113610]
private theorem eq8 : m4 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [17140, 49185, 19374, 17125, 5651, 33781, 21567, 46175, 21906, 110463, 38761, 94611, 23727,
    21938, 17337, 81170, 39021, 155394, 822, 18061, 17397, 62424, 55459, 67587, 66027, 67782,
    54077, 18024, 34099, 420, 155448, 54534, 72118, 97481, 23539, 22036, 46404, 18897, 49714,
    34770, 5955, 105232, 113780, 81841, 597, 104630, 134850, 931, 95242, 39248, 103680, 60457,
    39696, 34117, 31760, 77264, 145890, 68689, 25912, 134946, 121767, 108928, 6663, 149864,
    104758, 19741, 77887, 19981, 103637, 92770, 97860, 49777, 66163, 105631, 97995, 109072,
    154279, 102441, 103701, 92592, 105269, 1380, 105610, 39988, 98645, 109194, 26491, 80010,
    110830, 56886, 101808, 41265, 148730, 92741, 101869, 131842, 118245, 111845, 118201, 15408,
    15932, 98460, 36602, 71080, 2320, 33864, 72324, 137159, 118159, 72666, 111788, 119433, 36413,
    155550, 110847, 95766, 195236, 118166, 146071, 2668, 112271, 148498, 93094, 8680, 24695,
    30055, 111276, 109312, 66485, 101628, 47539, 126104, 87623, 119216, 51895, 137352, 19016,
    64162, 98322, 113933, 73559, 56929, 98905, 110504, 103866, 68606, 2250, 51962, 174913, 73637,
    149618, 159286, 150984, 82694, 96460, 135384, 21124, 3470, 213831, 174010, 174621, 137916,
    197282, 69869, 163357, 88179, 220737, 219037, 217125, 172280, 136279, 19229, 36708, 191521,
    106938, 177585, 90276, 169527, 115020, 160088, 199753, 178773, 79671, 96743, 124834, 184699,
    148573, 94036, 160411, 174555, 199313, 79830, 59123, 108120, 196337, 71333, 108256, 110573,
    100908, 218793, 52409, 45553, 182876, 185944, 79968]
private theorem eq9 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 1, -4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [5496]
private theorem eq10 : m9 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5496]
private theorem eq11 : m9 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [56, 144, 17082, 93, 33252, 17265, 17451, 17433, 18791, 13820, 50837, 32514, 65885, 19607,
    84977, 261, 76506, 46185, 19461, 924, 39491, 72031, 130521, 5724, 111232, 76833, 18829, 29892,
    70727, 15508, 54232, 14703, 21536, 13983, 26562, 15091, 34690, 29860, 23586, 1594, 72314,
    14341, 150258, 7235, 97911, 154545, 98623, 144453, 40321, 96297, 105750, 118119, 98533,
    145339, 50947, 165617, 33235, 18890, 39187, 90479, 20486, 51064, 25831, 130872, 27047, 19105,
    77305, 51713, 105900, 137495, 82556, 118896, 110482, 98299, 141911, 119975, 82338, 26500,
    97793, 69362, 181022, 32260, 35674, 68187, 77158, 93195, 3713, 222635, 83088, 106777, 153630,
    165564, 103468, 4796, 112939, 37128, 210294, 152556, 79897, 203684, 157408]
private theorem eq12 : m9 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [5496]
private theorem eq13 : m9 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [5496]
private theorem eq14 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -1, -2) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [54013, 49185, 5533, 19374, 21906, 94611, 89, 17265, 76483, 21567, 97336, 94629, 141522, 5795,
    21536, 19467, 13820, 19607, 130763, 84977, 33903, 13826, 222, 76506, 34690, 924, 55443, 76848,
    18829, 77180, 822, 22438, 145339, 68689, 55459, 13983, 23586, 1594, 50947, 14527, 136990,
    6765, 97443, 113735, 14341, 421, 440, 33235, 155362, 200366, 22029, 46404, 97365, 103657,
    84996, 121767, 95242, 14319, 150174, 150258, 118107, 127773, 85842, 121739, 60493, 24378,
    39021, 23560, 105232, 103680, 95260, 22483, 67615, 80663, 22036, 72314, 31831, 103713, 46467,
    94640, 597, 105193, 134850, 91315, 95449, 96763, 95221, 19741, 25912, 131143, 7235, 105430,
    39975, 111746, 34846, 125854, 1766, 77264, 77036, 32772, 105478, 49373, 54077, 104667, 92583,
    7526, 105269, 137159, 155466, 174068, 56993, 101714, 7605, 105610, 154545, 95694, 1466, 98633,
    35734, 72618, 81976, 119183, 27047, 19105, 24307, 15017, 96890, 63135, 105286, 1425, 98576,
    34822, 162919, 176817, 98670, 105635, 105840, 26665, 32943, 105382, 76757, 51064, 1380,
    111700, 79270, 202471, 32079, 90089, 69132, 91679, 81305, 188116, 54783, 142011, 9587, 35501,
    103993, 36110, 154302, 53534, 105696, 162142, 63585, 150788, 15287, 41473, 73559, 57238, 9604,
    80726, 35630, 104740, 90109, 105654, 147845, 130590, 80010, 122925, 78409, 144974, 73219,
    7950, 95766, 60720, 105882, 163124, 79363, 95759, 105526, 119880, 2668, 105900, 2025, 98706,
    154279, 53489, 2734, 93094, 105999, 87132, 24695, 85062, 51469, 135589, 99134, 8724, 115896,
    105750, 105536, 95358, 98299, 118185, 85080, 141215, 144523, 85671, 82338, 103541, 92949,
    51924, 137352, 51939, 98332, 97793, 102390, 173889, 97817, 105772, 24765, 90237, 131646,
    181022, 105593, 161246, 60126, 30879, 66594, 41590, 73610, 87774, 60152, 98533, 105802, 98974,
    68187, 106037, 35707, 78485, 77530, 105516, 78390, 105871, 120098, 110830, 115796, 137495,
    105973, 124766, 9281, 2179, 18238, 17894, 188289, 8133, 77443, 119975, 8743, 73487, 79530,
    54994, 134484, 56929, 63743, 73071, 52582, 33319, 197057, 127963, 106063, 157590, 109447,
    106129, 106159, 181825, 97114, 213412, 94906, 212328, 91776, 3388, 82825, 106169, 183000,
    93289, 106218, 64609, 174010, 42609, 104095, 106262, 132179, 198180, 217751, 214196, 172203,
    71234, 64740, 3685, 3713, 210639, 112422, 192488, 210456, 104112, 222635, 116438, 222878,
    104577, 219865, 183562, 93510, 172299, 106650, 211144, 106668, 3881, 106681, 85999, 146518,
    80398, 114375, 78504, 106744, 106764, 106777, 106793, 36708, 16285, 210286, 203458, 36764,
    151451, 106895, 106908, 223156, 55622, 78518, 153630, 201506, 88471, 176712, 181495, 88562,
    163639, 43579, 28203, 193698, 119097, 93700, 91947, 201569, 90292, 138389, 203357, 157817,
    4274, 175029, 174699, 134626, 179642, 156373, 79669, 116869, 219221, 4446, 80429, 160193,
    198936, 107078, 198950, 139537, 83468, 28443, 116997, 220178, 104197, 83506, 88861, 112774,
    138525, 107132, 16409, 48557, 107177, 130360, 80621, 144269, 128968, 151870, 99993, 4796,
    107248, 44139, 151880, 100083, 74781, 80453, 193334, 37128, 79830, 140210, 113370, 38200,
    59090, 184621, 68288, 195636, 206561, 138950, 108019, 147504, 59112, 207336, 66797, 108086,
    217693, 66826, 108150, 168180, 164393, 108202, 200596, 108249, 108256, 139815, 52347, 203287,
    209619, 110573, 200920, 100843, 33567, 100908, 81434, 189633, 194135, 108393, 45553, 79897,
    108427]
private theorem eq15c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 1, -2) (1, 1, 0)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [108441, 188270, 139124, 162833, 25086, 108473, 113579, 213163, 108524, 105125, 108531, 147758,
    209030, 108563, 108588, 173960, 108597, 115225, 108652, 108659, 16963, 32443, 108688, 221797,
    104555, 162861, 157405, 157408, 108796, 59512]
private theorem eq15c450 : m15c0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 1, -2) (1, 1,
  0) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 1, -2) (1, 1, 0)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [32, 30718, 25149, 55382, 17125, 17082, 13551, 33781, 38761, 18791, 55699, 61031, 24163, 126846,
    46175, 17433, 92208, 46072, 76521, 5651, 110157, 50820, 77930, 19541, 46185, 71964, 141147,
    32488, 90514, 97307, 62850, 46292, 76833, 33577, 187358, 71939, 50837, 6899, 140324, 32514,
    153762, 65951, 17494, 66076, 34770, 135067, 49345, 29860, 50376, 90479, 101457, 46650, 72324,
    77867, 31716, 62398, 72031, 72255, 161767, 78138, 143706, 140497, 110175, 54643, 34460, 53226,
    17465, 6028, 6663, 53326, 108990, 57012, 125908, 39988, 14703, 18153, 59765, 1241, 62424,
    34485, 55977, 72208, 91578, 186158, 7183, 1673, 14685, 131329, 104758, 3034, 98253, 178310,
    52860, 40321, 94787, 81732, 63419, 110807, 115952, 82556, 41228, 35568, 80808, 92246, 115913,
    35674, 14121, 96531, 1316, 14554, 87323, 73135, 105631, 78336, 72799, 47826, 77305, 92677,
    81281, 137460, 148033, 47421, 35911, 67924, 41697, 82160, 53381, 77334, 9148, 51713, 22993,
    51391, 73733, 167972, 20026, 112271, 95820, 81338, 57150, 153826, 57390, 118896, 41305, 9270,
    47941, 32185, 158312, 111876, 27333, 32260, 77158, 8231, 82632, 87881, 97128, 223047, 219948,
    82957, 172171, 197326, 185004, 109459, 213675, 151338, 121291, 142432, 106938, 85274, 81747,
    4106, 4133, 127575, 90322, 193742, 77590, 220001, 161335, 175085, 74422, 83708, 60338, 144669,
    111091, 59123, 108172, 179153, 218951, 25001, 23353, 78246, 84695, 161022, 101158, 45931]
private theorem eq16 : m15 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [25401, 52467, 56, 5504, 17182, 50344, 5637, 17206, 81631, 19523, 49298, 62766, 29787, 71990,
    14184, 153149, 33929, 134226, 34100, 34387, 49500, 120866, 183469, 55436, 111232, 5772, 23569,
    145763, 39187, 61159, 899, 97633, 79135, 52546, 87379, 78951, 54729, 7047, 61447, 72630,
    159383, 40308, 79415, 161176, 36133, 131470, 27237, 3202, 73036, 24139, 118999, 154017, 93855,
    116941, 93862, 43751, 220677, 152764, 175436]
private theorem eq17 : m16 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 7, -8) (1, 1, 0) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 20 m17 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [25401, 56, 17182, 50344, 81631, 29787, 19420, 62766, 33252, 108902, 49500, 33929, 61021, 33821,
    23569, 155448, 39464, 61447, 111232, 49482, 25985, 35215, 109072, 899, 97633, 79135, 21649,
    20486, 111915, 97911, 87379, 98645, 159383, 72762, 206260, 23021, 155794, 137512, 96297,
    63684, 27237, 3202, 126104, 24139, 22231, 3838, 156190, 57933, 116941, 43751, 174555, 208963,
    220677, 140227, 65399, 157108, 111376, 204766, 223011, 118028]
private theorem eq18 : m16 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 5, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [17160, 25401, 52467, 25161, 5504, 5637, 50344, 136484, 17421, 33821, 17206, 153149, 14184,
    33252, 55676, 111232, 134226, 329, 145763, 49500, 131118, 183469, 55436, 49254, 14054, 71990,
    81812, 139268, 131249, 81274, 78373, 31257, 5772, 6745, 53091, 206489, 22740, 97909, 110320,
    7047, 72628, 24463, 109072, 159524, 80044, 47892, 27237, 41399, 26887, 73036, 109418, 71227,
    156190, 57933, 118999, 146594, 212924, 93855, 116941, 74432, 110018, 206922, 185939]
private theorem eq19 : m16 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, 7, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [17160, 38708, 25161, 25462, 50344, 136484, 5637, 55419, 17421, 33917, 134226, 33252, 162893,
    29787, 108902, 139268, 55676, 25705, 108860, 183469, 81820, 6745, 39464, 25985, 25273, 92698,
    8448, 31257, 5772, 17377, 53091, 931, 17986, 21649, 6709, 97909, 110320, 109072, 115744,
    161176, 159524, 80044, 63684, 118119, 27237, 41399, 158076, 69073, 109412, 93195, 197873,
    146594, 116941, 74432, 174555, 204766, 223011]
private theorem eq20 : m16 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, 5, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [55382, 30718, 17082, 18681, 25161, 38761, 13720, 22295, 33781, 19420, 29752, 103670, 55699,
    55419, 110157, 61021, 46175, 77930, 261, 183768, 18723, 46072, 31730, 50820, 62850, 29787,
    54563, 97481, 187358, 84969, 899, 34770, 108928, 113780, 78171, 108902, 103637, 62398, 91585,
    49714, 103763, 6899, 162893, 947, 50376, 97381, 65951, 6539, 77867, 33252, 67790, 21649,
    25954, 33917, 931, 66066, 6454, 81841, 25985, 186158, 108860, 92466, 81274, 40684, 32514,
    46292, 17986, 25823, 155448, 39464, 72324, 18949, 108990, 39988, 129572, 72762, 17677, 34485,
    25854, 14381, 20486, 46654, 6663, 640, 124183, 18966, 105631, 125908, 104758, 98645, 35215,
    111845, 92327, 33264, 17385, 97633, 62424, 55977, 96531, 78130, 87289, 14554, 87323, 158510,
    97911, 78953, 98623, 78336, 109194, 15121, 98253, 52860, 109072, 67924, 146059, 126104,
    115913, 64162, 174052, 64318, 15932, 103866, 145064, 189579, 35674, 54643, 1241, 34404, 76867,
    25831, 51256, 98572, 59778, 62714, 63419, 109100, 140344, 150603, 82244, 22993, 23021, 146071,
    51391, 115952, 112271, 81320, 82556, 35568, 92729, 110482, 66485, 73466, 118119, 27237, 41399,
    87623, 30072, 19016, 90690, 68606, 194292, 111876, 51972, 61586, 73637, 109412, 198839, 54153,
    87881, 93195, 150984, 214599, 125342, 82888, 132107, 3470, 158111, 109459, 211795, 213867,
    99545, 219037, 102741, 151338, 121291, 197873, 48393, 192604, 148634, 142492, 177587, 160088,
    184699, 156431, 104166, 99829, 185281, 214615, 118396, 86925, 109668, 103468, 134644, 168660,
    174555, 104984, 109717, 110016, 12619, 133791, 65249, 218951, 23353, 126763, 205492, 100965,
    113646]
private theorem eq21 : m15 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 1, -4) (1, 1, 0) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [32, 56, 17140, 25149, 17125, 17182, 5651, 33821, 110463, 17433, 33929, 46185, 71939, 17451,
    76833, 101457, 126846, 72255, 18791, 32488, 141147, 31716, 18024, 135067, 72031, 81631, 97311,
    110175, 34460, 23573, 79135, 161767, 149856, 14703, 59765, 40321, 81732, 56861, 1064, 49482,
    5955, 80534, 92592, 14685, 31862, 148033, 47421, 77334, 110807, 195236, 51713, 155794, 92246,
    131531, 111890, 71080, 77158, 161335, 83708, 144669, 140227, 25001, 65399]
private theorem eq22 : m21 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 3, -8) (1, 1, 0) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 20 m22 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [38708, 136484, 17182, 17125, 17140, 55437, 110463, 97359, 33929, 101331, 90638, 61868, 81170,
    77887, 21938, 29892, 46331, 97318, 31559, 61068, 47176, 32488, 71939, 6077, 97679, 39034,
    181613, 19710, 97311, 38884, 62793, 101449, 81669, 17451, 5741, 20054, 76658, 34460, 25222,
    6092, 113956, 96085, 96931, 49482, 67587, 39431, 102006, 26292, 31760, 67275, 101808, 150846,
    155394, 72208, 14395, 101413, 104630, 39928, 14656, 31858, 66280, 23677, 200132, 111788,
    77334, 51713, 155794, 131842, 95849, 98364, 98905, 98912, 158078, 48078, 40935, 111894, 83088,
    57866, 91917, 140227, 211531, 59200, 103251, 103275]
private theorem eq23 : m21 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 1, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [32, 17160, 38708, 52467, 18710, 25149, 17125, 17433, 136484, 46185, 25462, 97318, 5637, 78904,
    18791, 76521, 17421, 153762, 126846, 24163, 55676, 19541, 49345, 181613, 72031, 97311, 31716,
    25705, 135067, 140324, 141147, 81820, 25222, 72255, 161767, 110762, 8448, 159524, 41305, 5772,
    81632, 17465, 6028, 72208, 137064, 26292, 73135, 31862, 47421, 53381, 122702, 51713, 86777,
    80808, 63684, 198046, 91917, 146594]
private theorem eq24 : m21 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, 3, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [32, 17160, 38708, 52467, 18710, 136484, 55437, 17421, 55676, 25462, 97318, 24163, 78904, 97359,
    46359, 97311, 76521, 46331, 31559, 38884, 149165, 25705, 135067, 181613, 6092, 23775, 168884,
    21938, 19541, 81170, 81820, 25222, 137064, 92523, 73135, 8448, 67275, 150846, 9402, 33864,
    17451, 46392, 25506, 81632, 998, 884, 6028, 72208, 26292, 31858, 72799, 153928, 23677, 122702,
    85924, 129869, 159524, 80808, 48078, 73923, 198046, 91917, 74055, 146594, 143949, 191619]
private theorem eq25 : m21 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, 1, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32, 30718, 25149, 55382, 17160, 17125, 25161, 5504, 17082, 52467, 136484, 38708, 18710, 13551,
    17421, 18791, 126846, 25462, 103670, 55676, 33821, 24163, 46072, 46185, 50820, 33917, 19541,
    76521, 90779, 5637, 141147, 25472, 32514, 71964, 65951, 6745, 34404, 17986, 17433, 153714,
    72092, 135067, 72031, 31257, 71939, 21574, 1241, 49345, 164689, 81820, 72208, 25705, 90479,
    139268, 140324, 72324, 72628, 134226, 33252, 54643, 17465, 76867, 213655, 6665, 111549,
    209817, 22355, 97311, 5772, 17377, 53091, 25222, 101457, 72255, 39988, 2432, 1743, 110320,
    131249, 63218, 115913, 111876, 6028, 6476, 161105, 186158, 131118, 1316, 97909, 14685, 61415,
    150429, 73135, 191300, 3034, 63309, 167952, 72799, 24476, 77305, 81281, 183805, 94787, 79415,
    78373, 161176, 8448, 22993, 51391, 115952, 159524, 41305, 159620, 80044, 80808, 73440, 32189,
    97849, 15492, 82632, 82957, 121291, 57933, 146594, 197382, 85274, 160088, 208065, 220001,
    116941, 93862, 160248, 74432, 160391, 59019, 196593, 23353, 78246, 188037, 185939, 76309,
    186440, 157428, 213204]
private theorem eq26 : m15 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, 3, -4) (1, 1, 0) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [25401, 17105, 38761, 61031, 17206, 76833, 62398, 49500, 78138, 90655, 92677, 35674, 153149,
    46175, 50837, 329, 32802, 14137, 535, 22740, 161767, 72363, 73110, 63042, 109072, 81338,
    47892, 73036, 109418, 93855, 206922]
private theorem eq27 : m26 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, 7, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [18681, 38761, 17206, 55419, 76833, 110762, 97318, 108860, 78138, 261, 39683, 97686, 26292,
    92677, 35674, 46175, 49254, 50837, 25985, 125908, 63042, 109072, 82160, 81338, 109412, 97128,
    185004, 91917, 104158, 28659]
private theorem eq28 : m26 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, 5, -8) (1, 1, 0) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [18681, 17105, 5570, 5546, 17206, 23775, 39683, 68612, 78138, 97318, 46175, 17722, 97686, 535,
    17846, 115666, 92677, 153149, 49254, 14054, 50837, 329, 14137, 141515, 56171, 108860, 19873,
    90655, 73110, 73733, 131278, 8707, 110527, 109412, 28425, 28659, 29302]
private theorem eq29 : m26 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [18681, 5570, 80632, 55419, 23775, 97318, 81170, 68612, 261, 71990, 39683, 97686, 87163, 115666,
    14054, 25506, 14137, 206489, 56171, 108860, 7507, 90655, 26292, 125908, 131329, 8303, 8393,
    81338, 131278, 98752, 8908, 110527, 2995, 109412, 97130, 28659, 199988, 29302]
private theorem eq30 : m26 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32, 30718, 18681, 25161, 17160, 136484, 52467, 38708, 18710, 18791, 17421, 55676, 103670,
    25460, 24163, 55419, 71900, 78904, 29752, 33917, 110175, 81170, 97318, 802, 23775, 97311, 261,
    84969, 115482, 6059, 947, 162893, 31257, 76521, 5971, 135067, 181613, 68612, 25506, 38884,
    54596, 33252, 19541, 54643, 25705, 90479, 25273, 25954, 72092, 34404, 46331, 72324, 18945,
    6367, 39683, 81632, 96549, 17986, 72208, 6476, 6677, 6663, 108860, 111549, 68767, 153714,
    92327, 81820, 33264, 87163, 31716, 1114, 25222, 6454, 85096, 131118, 92466, 92523, 1347,
    78277, 26292, 159033, 97686, 17385, 998, 931, 23933, 6028, 175555, 6539, 50967, 1673, 101562,
    204215, 22899, 59892, 2432, 110320, 63309, 63042, 24476, 122702, 150603, 85924, 2539, 66380,
    115952, 81338, 159524, 137512, 9402, 32514, 39751, 34657, 76867, 67790, 25854, 884, 94678,
    137064, 39441, 87289, 97909, 61415, 73135, 165666, 125908, 32745, 31862, 72799, 56292, 32954,
    15233, 8448, 120091, 140344, 129869, 32661, 158212, 92729, 99110, 98752, 80808, 63684, 87623,
    159649, 98950, 15484, 97849, 137438, 73923, 2979, 9655, 109361, 109412, 71097, 183142, 198046,
    93195, 150984, 97130, 3340, 208512, 116159, 166408, 82957, 106343, 158111, 16138, 151338,
    208528, 91917, 197873, 169495, 132585, 148634, 146594, 43518, 216590, 208065, 77590, 99829,
    143949, 28659, 59019, 154894, 52289, 196276, 196593, 191619, 23353, 218209, 31212, 143437,
    76305, 186440, 65832]
private theorem eq31 : m15 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, 1, -4) (1, 1, 0) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [25149, 17082, 13551, 17125, 126846, 55382, 46175, 46072, 46185, 153762, 110157, 5637, 25472,
    17433, 134226, 90779, 65951, 50820, 183768, 71964, 66066, 39464, 24446, 49345, 139268, 140324,
    46650, 72255, 80240, 17677, 111876, 35674, 141147, 1241, 6745, 53091, 209817, 3034, 81289,
    183805, 109072, 115913, 121291, 160088, 104158, 160391, 59123, 179122, 121526]
private theorem eq32 : m31 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, 3, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22295, 46072, 17140, 5637, 19420, 21938, 134199, 81666, 65951, 110157, 46359, 55699, 52817,
    17451, 141669, 78171, 102022, 50820, 183768, 80204, 124183, 168884, 80240, 2649, 2756, 145064,
    61021, 14055, 46392, 6745, 54801, 1191, 963, 33584, 534, 46654, 104628, 39988, 96332, 17677,
    26674, 81289, 109072, 82244, 23021, 1921, 1940, 22383, 71080, 43307, 74055, 36859, 169609,
    160088, 160391, 193885, 133791, 25013]
private theorem eq33 : m31 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, 1, -8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [25149, 5570, 134135, 33821, 55382, 126846, 18779, 13551, 46072, 17140, 5637, 80632, 17433,
    25472, 21574, 90779, 71964, 141669, 66066, 6870, 49345, 65951, 140324, 209817, 313, 139268,
    111876, 2995, 134226, 46392, 6745, 1191, 33584, 7507, 18064, 92444, 96332, 8303, 26674,
    115666, 183805, 67924, 8513, 8908, 114981, 160391, 91294, 110603]
private theorem eq34 : m31 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [134830, 5570, 134135, 17140, 13551, 18779, 22295, 110157, 13890, 80632, 5637, 245, 141669, 534,
    51700, 1191, 139268, 62889, 7507, 68877, 14055, 313, 81666, 46392, 6745, 149165, 19844,
    135665, 3034, 26674, 145624, 183805, 130599, 20701, 82244, 66337, 2649, 8513, 23156, 201955]
private theorem eq35 : m31 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [136484, 19374, 25161, 61768, 18681, 55437, 79, 22295, 97311, 94629, 97318, 31559, 29752, 80632,
    97359, 61021, 110157, 81170, 183768, 31257, 13916, 33917, 25506, 76506, 84977, 33895, 17451,
    46392, 17385, 34404, 38884, 23586, 50947, 105232, 118973, 111480, 96060, 166020, 130840,
    76867, 46331, 162162, 46359, 115482, 104653, 101483, 78870, 15543, 802, 61298, 125296, 25831,
    6539, 50967, 39683, 14229, 62424, 96931, 1085, 25854, 49373, 97413, 25823, 97436, 81841,
    104628, 55956, 97647, 77180, 19741, 33577, 108883, 6454, 137064, 72324, 110336, 97616, 97580,
    796, 39489, 97451, 149165, 51064, 91585, 6663, 80715, 137073, 33264, 14381, 62958, 114801,
    39248, 181613, 76606, 24376, 39021, 60875, 14319, 110304, 6726, 6077, 1114, 95223, 17597,
    6388, 97686, 97679, 931, 76848, 1055, 168884, 78365, 131156, 40557, 50486, 97740, 97749,
    145812, 147911, 41021, 92523, 7526, 97706, 68877, 193407, 177280, 1801, 35127, 195809, 1509,
    35798, 63309, 72737, 98127, 51652, 14788, 102222, 111904, 7194, 49536, 114053, 57008, 97909,
    147828, 1427, 18966, 97983, 98607, 98038, 90510, 97718, 103956, 136129, 175469, 81274, 85040,
    98201, 98223, 77066, 40684, 153928, 15681, 66298, 140344, 51687, 27102, 165386, 20781, 98950,
    97849, 137438, 73637, 98572, 98623, 98633, 131227, 176817, 31373, 196641, 20194, 80780, 32079,
    31858, 63042, 98185, 98688, 98993, 162936, 183129, 114159, 115744, 139369, 115856, 195825,
    53156, 131831, 109100, 70968, 15775, 164855, 112013, 150603, 82244, 73683, 66225, 23021,
    159511, 2607, 114201, 98720, 35501, 73381, 2741, 159537, 30299, 42181, 51447, 8743, 30072,
    32538, 19016, 97801, 98364, 134484, 97817, 155086, 19166, 98912, 9612, 60126, 41588, 168343,
    111890, 61586, 21011, 68165, 93054, 35707, 204215, 97987, 114839, 98165, 113956, 77958, 35911,
    79414, 63406, 20701, 56799, 2539, 135689, 1921, 2649, 41179, 130006, 53489, 57152, 158193,
    15287, 105999, 161217, 98752, 63652, 80808, 150846, 8724, 126174, 98790, 118119, 71042, 50499,
    99155, 98332, 64217, 98345, 98380, 98837, 98873, 98419, 64318, 101650, 194292, 48078, 2965,
    86241, 98523, 98533, 41725, 140759, 79371, 98716, 99036, 99052, 96573, 53405, 141902, 8640,
    99108, 51469, 99120, 15408, 22076, 48084, 42264, 109412, 123042, 198042, 61604, 137679,
    142121, 93261, 219097, 196873, 211677, 116095, 217473, 97130, 9847, 183000, 21124, 99190,
    116163, 99222, 207731, 66689, 119282, 99274, 88097, 42609, 91812, 27748, 219454, 198234,
    99328, 106343, 3669, 99382, 64815, 142322, 99445, 99507, 10197, 99545, 219037, 88275, 222635,
    99573, 99644, 132398, 10226, 156173, 213885, 116499, 180447, 136279, 99695, 28017, 112550,
    153703, 151395, 23158, 91917, 197873, 57956, 192604, 216407, 16285, 213902, 219676, 174220,
    95037, 119012, 177587, 223156, 74055, 170621, 149758, 213912, 206742, 169505, 36859, 163608,
    36890, 43518, 129686, 163639, 48489, 169609, 213757, 115360, 201312, 145390, 213938, 160248,
    99763, 83468, 145236, 43851, 132926, 80441, 99829, 144269, 99961, 4685, 100025, 100074,
    158884, 74753, 100083, 87144, 100118, 80453, 91426, 100150, 37128, 100160, 100192, 91180,
    151957, 142782, 115088, 171362, 161993, 130669, 190184, 11628, 44212, 115392, 201628, 107350,
    138617, 138624, 113023, 81558, 197799, 182360, 95121, 148249, 212557, 139610, 223226, 202402,
    162027, 167388, 154835, 143993, 80998, 183632, 222566, 211409]
private theorem eq36c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -1, -2) (1, 1, 0)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [122122, 154508, 161658, 95154, 182393, 205864, 107621, 214011, 32355, 100217, 100236, 118512,
    100282, 100293, 218866, 96598, 100331, 200049, 100346, 33149, 188524, 107707, 33154, 100362,
    200789, 211451, 100400, 204172, 214091, 208878, 156802, 188609, 18545, 133583, 85735, 16640,
    58883, 109939, 139754, 75635, 181119, 189301, 113173, 95185, 100601, 30583, 100623, 113206,
    181122, 89530, 100719, 75729, 100734, 75819, 140960, 174299, 84290, 5444, 154894, 110016,
    65078, 182746, 195636, 204048, 214380, 108058, 202642, 193933, 108140, 70317, 111134, 84503,
    68348, 202027, 178038, 71335, 59200, 154226, 139804, 221697, 25013, 108249, 201955, 65371,
    194119, 76050, 218209, 31433, 117698, 124091, 23412, 100937, 100965, 206588, 147758, 167668,
    184392, 101091, 157372, 45826, 134098, 168960, 201947, 214183, 29640, 45925]
private theorem eq36c450 : m36c0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -1, -2) (1, 1,
  0) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -1, -2) (1, 1, 0)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [18710, 49185, 17140, 52467, 33864, 21938, 19420, 134190, 49233, 101331, 55699, 130721, 187358,
    76483, 78267, 38819, 61868, 261, 141522, 79088, 234, 5795, 136958, 80204, 67578, 34745, 38761,
    21906, 18874, 67790, 71964, 46292, 25222, 92327, 30102, 134850, 67587, 22036, 5955, 162893,
    103286, 101238, 145339, 103763, 155394, 103657, 195223, 17337, 23539, 23573, 113780, 39298,
    97504, 111489, 103670, 822, 55459, 1142, 90905, 29787, 17986, 130849, 22663, 33252, 46538,
    6059, 68689, 54077, 6092, 108928, 95242, 111558, 85842, 78130, 72538, 94678, 155448, 18949,
    19710, 49454, 31298, 87101, 77228, 34527, 101542, 96549, 62927, 38932, 77887, 17643, 46654,
    103713, 54711, 135746, 1376, 86077, 1822, 78390, 924, 14279, 46467, 149431, 39975, 90495,
    30149, 119729, 98048, 2495, 19105, 72666, 47028, 7950, 85924, 91750, 71631, 9538, 105524,
    93065, 101808, 66485, 140439, 103866, 35630, 104740, 30839, 51256, 137159, 7605, 26292, 7286,
    35093, 102083, 145412, 55555, 78324, 103840, 92410, 72594, 31760, 77036, 27047, 35865, 70803,
    111788, 105656, 36413, 146059, 178155, 105857, 105882, 159010, 115796, 68968, 103993, 2756,
    101825, 35568, 92729, 150831, 95344, 154402, 209042, 85671, 92949, 137352, 111845, 79558,
    145064, 111878, 139953, 53630, 104032, 22383, 87289, 105269, 14656, 125908, 90945, 17677,
    26665, 56292, 171975, 20240, 109072, 70956, 80010, 146071, 9597, 81320, 85155, 68572, 26770,
    149918, 92757, 101869, 73487, 82338, 69327, 73536, 101644, 63743, 71080, 106037, 184641,
    149618, 150984, 82694, 169170, 214264, 64507, 21849, 132113, 161919, 104095, 214196, 197762,
    104112, 102741, 155112, 103571, 169419, 57866, 50689, 114375, 36708, 106895, 116668, 203560,
    112704, 127549, 160088, 124834, 104166, 88948, 199336, 115379, 155138, 218583, 94183, 209585,
    157895, 212596, 204645, 94306, 157946, 83940, 77670, 190287, 78638, 133354, 102970, 194897,
    139719, 117407, 100445, 205399, 104326, 113112, 103082, 173089, 222851, 175994, 92165, 104447,
    75891, 104457, 38109, 193844, 113370, 45202, 156923, 204706, 207570, 38310, 121483, 214385,
    108150, 168180, 196337, 113529, 200920, 134709, 205492, 147741, 103219, 162861]
private theorem eq37 : m36 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -1, -4) (1, 1, 0) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [54013, 5533, 97336, 134199, 33725, 33781, 46175, 31730, 5646, 77867, 81669, 62850, 31831,
    62777, 34770, 111440, 21567, 13720, 31676, 59633, 39550, 50820, 34564, 46072, 71939, 22029,
    55443, 1594, 46404, 6899, 33235, 6765, 62396, 96763, 84998, 14395, 54244, 23560, 39034, 14527,
    20067, 39431, 640, 61903, 92583, 1371, 49777, 102006, 7235, 72762, 119183, 32772, 1940, 96085,
    36602, 222, 899, 24267, 125403, 141790, 92770, 39928, 63135, 56993, 154545, 162919, 90089,
    63419, 110847, 22993, 67275, 41265, 64119, 49904, 101945, 174052, 24765, 104697, 26962, 73610,
    174010, 27867, 71234, 215658, 210924, 64874, 217125, 104577, 80398, 43307, 48393, 210286,
    148634, 142492, 104887, 104984, 52289]
private theorem eq38 : m37 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -1, -8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [24151, 31242, 45996, 33648, 5533, 13854, 33781, 71939, 78904, 59633, 134998, 111440, 39742,
    81631, 46175, 55993, 25759, 62396, 39431, 39696, 23727, 46488, 54244, 34564, 149005, 102144,
    18140, 33737, 13720, 101530, 899, 130813, 54801, 6023, 125403, 101285, 640, 59621, 1747,
    72455, 26455, 17837, 72762, 113987, 30803, 24267, 143619, 2432, 86194, 164738, 104799, 120932,
    56491, 56670, 137179, 81960, 90089, 200132, 9046, 21778, 114169, 22993, 146002, 9190, 155615,
    104697, 8904, 143822, 26962, 48393, 57974, 179324, 104984, 205190, 187133, 214212, 91142,
    157911, 37606, 221281, 142973, 179427, 23270, 114578, 84808, 221246]
private theorem eq39 : m37 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -3, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [54013, 32, 38708, 30718, 5533, 17160, 24163, 93, 97336, 55676, 33781, 46175, 21567, 13720,
    62777, 54801, 50820, 31676, 113735, 25462, 23727, 129917, 62396, 78904, 46072, 77867, 1594,
    46404, 25705, 73135, 22029, 899, 6765, 6683, 84998, 101562, 63135, 14448, 102022, 32772,
    60152, 222, 14055, 84969, 141669, 55443, 18829, 963, 72208, 94640, 6367, 67615, 150258, 7235,
    154545, 2432, 1766, 72762, 26674, 90089, 15233, 130590, 91679, 110846, 22993, 67275, 159524,
    64119, 8904, 98974, 174010, 211144, 80398, 43307, 148634, 202836, 146594, 201534, 193698,
    10990, 143949, 193885, 52289, 104555]
private theorem eq40 : m37 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -1, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32, 31242, 32685, 5650, 33725, 89, 62777, 55676, 24163, 81631, 773, 76564, 14055, 111440,
    25462, 78904, 34564, 54801, 13683, 31676, 963, 149005, 165792, 32624, 14423, 13854, 222, 1594,
    39550, 25620, 119540, 54244, 141669, 130813, 884, 25705, 129917, 143619, 56993, 101507,
    105375, 105465, 41298, 33737, 998, 1180, 22438, 46488, 50934, 20067, 6761, 6683, 126936, 2431,
    102069, 162495, 47800, 102144, 105322, 101786, 32773, 72823, 143752, 113987, 66337, 67275,
    66394, 131718, 155615, 41794, 5646, 30803, 72208, 95660, 101562, 61785, 102006, 7235, 147998,
    76809, 96332, 2432, 1747, 1766, 131371, 1846, 72455, 56670, 98104, 111940, 137179, 183753,
    26421, 77023, 26674, 15233, 9015, 144974, 110846, 158406, 114169, 9190, 146093, 154275, 8904,
    26962, 139982, 211921, 163219, 114288, 102597, 217999, 10036, 22247, 156198, 151437, 57974,
    142492, 201534, 28156, 179324, 10990, 210429, 211353, 157911, 220645, 142973, 217580, 138661,
    102981, 193885, 121126, 127663, 31212]
private theorem eq41 : m37 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -3, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [31242, 17140, 96609, 13854, 50865, 19420, 55699, 101331, 33702, 76483, 5646, 61868, 49233,
    60437, 81631, 25188, 21938, 31676, 13683, 61063, 62777, 38819, 68521, 18751, 130721, 78904,
    19447, 234, 261, 350, 130514, 33864, 134998, 33737, 187358, 364, 136958, 71964, 30102, 18874,
    46488, 161575, 101238, 18938, 60687, 97504, 67578, 34745, 54366, 111440, 39298, 31646, 136919,
    773, 111489, 33252, 47176, 101395, 34155, 51156, 19902, 90905, 71899, 14939, 130813, 67790,
    101253, 111558, 54801, 68689, 30803, 62976, 120837, 24267, 118988, 14423, 87163, 31931,
    155394, 62927, 61215, 46305, 5955, 71507, 149431, 59621, 19045, 101530, 46536, 14279, 998,
    150052, 60492, 149005, 39550, 20067, 6890, 62686, 144847, 101269, 143619, 72538, 18140, 23539,
    101542, 23573, 50934, 6783, 14075, 97399, 46654, 65977, 101562, 92655, 63335, 98004, 79290,
    101757, 57313, 78154, 6063, 34564, 46465, 34552, 54077, 6023, 115502, 165633, 6215, 50473,
    7010, 101507, 102006, 2431, 1747, 86194, 72455, 56670, 78324, 26463, 101786, 72823, 159608,
    143752, 84968, 19816, 46450, 50376, 34527, 96549, 70726, 25759, 30835, 135746, 61785, 61974,
    81685, 26292, 186410, 102069, 96332, 102083, 2432, 103791, 56491, 90945, 98104, 183753,
    102144, 92410, 72594, 31760, 17837, 101792, 35865, 9046, 158406, 91750, 66313, 71631, 9190,
    154568, 146093, 41794, 66424, 101808, 149918, 64034, 102295, 159552, 150831, 30318, 95344,
    82338, 69071, 105778, 62448, 86286, 61320, 207105, 6092, 101673, 22684, 126936, 178434,
    170731, 102022, 80292, 39988, 8257, 147998, 111750, 34846, 81253, 137179, 171975, 49840,
    20244, 73185, 109080, 70956, 92698, 80010, 47028, 141984, 114169, 53474, 97011, 66337, 159010,
    146002, 110826, 146071, 115796, 155615, 81320, 26726, 164877, 103991, 68572, 26770, 2756,
    101825, 41298, 30282, 30063, 97237, 154402, 209042, 103543, 56923, 166152, 87825, 101945,
    103866, 145064, 68125, 68134, 143822, 180263, 61554, 187458, 41583, 26962, 102518, 104032,
    139982, 77496, 22383, 82365, 149618, 159286, 215625, 145372, 163219, 214264, 213815, 199117,
    159812, 161919, 198689, 158528, 214196, 205153, 156198, 50689, 211118, 106712, 140154, 57974,
    116668, 151456, 203192, 146738, 179324, 33626, 60312, 185402, 88948, 92088, 95082, 115379,
    210429, 11639, 94183, 209585, 214212, 211353, 182305, 109756, 113034, 113064, 157911, 212596,
    37606, 220645, 221281, 142973, 217580, 142989, 107572, 221525, 33117, 102947, 77670, 215047,
    102970, 102981, 194897, 117407, 173021, 164267, 206627, 173089, 222861, 23270, 193844, 113370,
    68278, 190379, 189389, 65120, 76016, 114576, 127663, 144692, 113529, 152603, 103142, 147741,
    103219, 175423, 164615, 220224]
private theorem eq42 : m36 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -3, -4) (1, 1, 0) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [24151, 45996, 33648, 49185, 103286, 23727, 113780, 5795, 162893, 87002, 39742, 38761, 50366,
    22036, 39696, 113765, 54244, 55977, 55993, 134850, 199053, 103670, 54648, 103763, 31717, 963,
    59633, 640, 111546, 145412, 104799, 120932, 81960, 24307, 113903, 95766, 105857, 114006,
    34697, 67587, 72210, 7286, 35093, 1455, 30149, 119729, 27370, 27047, 200132, 53464, 154198,
    7979, 8470, 178155, 21778, 105524, 93065, 137352, 47619, 104740, 27344, 221130, 10557, 223247,
    36714, 116729, 112704, 127144, 104982, 205190, 114474, 91142, 94306, 212931, 172999, 76000,
    207570, 178059, 199655, 221246]
private theorem eq43 : m42 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -5, -8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [24151, 45996, 33648, 31500, 25142, 55640, 19569, 33792, 49185, 5611, 38801, 103286, 103363,
    113780, 165792, 23727, 50366, 31596, 55993, 113765, 130984, 31717, 34343, 39185, 120851, 6205,
    103670, 13792, 963, 59633, 6367, 90037, 56611, 40574, 120932, 46975, 81960, 113903, 68895,
    66394, 34697, 26085, 1252, 72210, 199053, 111546, 7286, 1455, 126129, 32926, 47388, 90108,
    53464, 161857, 178155, 63930, 9085, 154703, 47619, 67474, 23112, 27344, 221130, 139444,
    127144, 114474, 168706, 212931, 167417, 175291, 103043, 140599, 120580, 178059, 199655]
private theorem eq44 : m42 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -7, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [25142, 31500, 5650, 32685, 13562, 49185, 52467, 141522, 33725, 78267, 31596, 55676, 103286,
    25561, 5795, 141669, 17986, 113780, 165792, 38761, 95284, 134314, 39742, 222, 13740, 963,
    55977, 76564, 55993, 162893, 17337, 134190, 1180, 15528, 25620, 14182, 130984, 195441, 29787,
    822, 145339, 25222, 25705, 95242, 94678, 119540, 188881, 24307, 78409, 105857, 145915, 66394,
    68968, 66485, 92327, 1252, 129917, 120851, 47757, 7286, 166519, 30149, 1846, 32888, 26421,
    67440, 26665, 27047, 32773, 26674, 15233, 105656, 122925, 178155, 93065, 154703, 157518,
    184890, 30085, 121416, 211921, 30483, 210632, 103571, 214496, 28156, 160266, 94306, 133463,
    205399, 139774, 207570, 121126, 170440, 178075, 175363, 167638]
private theorem eq45 : m42 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -5, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [45996, 33648, 32479, 25142, 31500, 32685, 33792, 19569, 30781, 13562, 141522, 31596, 55676,
    25561, 5795, 165792, 103363, 134314, 183412, 31717, 17986, 76564, 14182, 55993, 113734, 34697,
    33290, 66394, 153289, 23727, 134190, 54648, 1224, 5935, 15528, 56002, 25248, 199053, 94678,
    94664, 40574, 32773, 24307, 113903, 68895, 25890, 963, 1203, 25620, 468, 198862, 120851,
    181357, 47757, 166519, 56611, 120932, 67440, 26665, 26674, 105480, 85917, 53464, 161857,
    203761, 8470, 154703, 27344, 198544, 210632, 43118, 214496, 221130, 223247, 139444, 28156,
    176712, 112690, 203815, 127144, 196119, 194785, 168706, 140599, 139774, 207570, 170440,
    178075, 167638, 199655, 221246]
private theorem eq46 : m42 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -7, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [134830, 32, 17160, 18710, 30718, 17140, 52467, 19447, 33691, 46153, 55676, 78267, 24163,
    141522, 5795, 153714, 25460, 89, 23799, 222, 261, 103670, 78904, 14055, 33252, 195213, 76483,
    5706, 822, 1594, 136958, 68689, 25620, 135067, 124700, 92327, 72208, 162893, 141669, 87163,
    6059, 145339, 6092, 129917, 17643, 1180, 22438, 54596, 95660, 6677, 67615, 18874, 134850,
    54801, 1191, 25222, 17986, 25705, 6765, 492, 155448, 85842, 21906, 101530, 67790, 94678,
    85096, 14423, 924, 998, 884, 96549, 963, 33584, 54077, 95242, 1347, 1673, 59892, 162495,
    72538, 78324, 137108, 120091, 122702, 3082, 131718, 84969, 859, 46536, 135665, 2355, 174068,
    56993, 7235, 14448, 102022, 61415, 73135, 125908, 102069, 96332, 113948, 30149, 119729,
    145412, 155590, 86170, 105375, 105465, 32773, 26674, 193190, 202135, 110846, 105857, 18167,
    85924, 51700, 163124, 95759, 113987, 3103, 66337, 67275, 145915, 68968, 26726, 157518, 85671,
    78124, 81632, 46467, 1376, 127803, 131143, 97924, 14656, 26292, 76809, 166519, 2432, 3034,
    131371, 98048, 56670, 111940, 22473, 102144, 105322, 92410, 98670, 77023, 77036, 7799, 27047,
    56292, 24476, 154379, 90089, 15233, 109080, 105656, 122925, 78409, 144974, 146071, 115796,
    154279, 2064, 63579, 92729, 64118, 66485, 95358, 73487, 149618, 9663, 211921, 159704, 186548,
    199113, 211169, 132113, 102597, 159910, 42644, 10036, 214196, 158111, 179554, 106712, 146594,
    201534, 216590, 112704, 91947, 43799, 10990, 85321, 155308, 207508, 83748, 197465, 210429,
    155138, 157911, 107456, 176394, 220645, 4959, 107567, 220508, 86969, 129064, 33117, 123744,
    177162, 107686, 107722, 194897, 5306, 48840, 197107, 193844, 113370, 59090, 38220, 193885,
    52289, 108019, 108042, 204706, 207570, 121126, 168180, 220355, 100814, 31212]
private theorem eq47 : m36 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -1, -4) (1, 1, 0) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [38708, 13852, 49185, 21938, 17421, 79088, 19420, 49233, 81666, 78171, 130721, 110201, 113735,
    23775, 22029, 108928, 39298, 39441, 55699, 81820, 6028, 81904, 22483, 91750, 61868, 34690,
    18829, 5891, 5971, 46404, 92312, 6476, 94640, 150174, 62889, 76905, 72716, 104785, 55555,
    78390, 41809, 947, 55443, 46654, 92583, 155466, 154545, 130590, 80010, 91679, 8448, 9538,
    105526, 159010, 119880, 9587, 159524, 154302, 184890, 2756, 198119, 150984, 116159, 174010,
    80398, 43307, 3952, 88562, 193698, 139537, 172697, 118499, 217580, 94306, 157946, 175224,
    139650, 187042, 121483, 168228]
private theorem eq48 : m47 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -1, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [13562, 13854, 21938, 49233, 19420, 130721, 313, 76564, 13683, 67578, 79088, 111440, 62777,
    143619, 60437, 130813, 39298, 61868, 55699, 29816, 14279, 33290, 6476, 76946, 101542, 15528,
    5955, 198862, 56338, 2431, 86763, 54868, 72455, 98104, 67866, 101786, 35865, 78390, 91750,
    9190, 154703, 155615, 19816, 78154, 149431, 144847, 46654, 7286, 1747, 27370, 72418, 72594,
    171975, 15162, 9015, 80010, 114171, 71631, 143752, 119880, 81320, 103993, 63541, 68572,
    184890, 149918, 2756, 98283, 101865, 198119, 150984, 155998, 21849, 30483, 28156, 132847,
    89047, 204427, 172697, 94183, 209585, 142973, 139635, 217580, 94306, 83940, 102981, 117407,
    208979, 139774, 38310, 121483, 100827, 216155]
private theorem eq49 : m47 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -3, -8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 20 m49 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [38708, 198, 32488, 13852, 133, 313, 61159, 81666, 46119, 31651, 13683, 71900, 110201, 76552,
    120912, 17421, 245, 19541, 22029, 23775, 76946, 72092, 34657, 6028, 108928, 92312, 24286,
    68612, 84996, 150174, 101507, 32866, 13751, 29816, 34690, 18829, 1260, 5971, 6476, 94640,
    62889, 154545, 121640, 55555, 72455, 112184, 78390, 78154, 81820, 6745, 947, 55443, 31716,
    23933, 15528, 81904, 751, 111549, 92466, 7507, 92583, 76905, 72716, 96817, 7769, 47383, 34952,
    49847, 8393, 8448, 119880, 20793, 8513, 159620, 155895, 177359, 210320, 116159, 80398, 181495,
    88562, 93700, 139537, 156589, 204427, 118499, 175224, 136848, 65385, 216155, 183698]
private theorem eq50 : m47 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [13562, 25142, 38708, 198, 368, 21938, 13854, 17421, 133, 49233, 313, 76564, 67578, 81666,
    110201, 13683, 34500, 92312, 39298, 61868, 29816, 72092, 130813, 33290, 124987, 23775, 751,
    143619, 18779, 13751, 18829, 6160, 6476, 198862, 121640, 72455, 96817, 112184, 181730, 130721,
    81820, 1260, 101542, 23933, 149431, 62889, 7507, 35053, 2431, 147998, 76905, 86763, 72716,
    7769, 67440, 34952, 9015, 8393, 8448, 114171, 143752, 64003, 184890, 149918, 101865, 71194,
    28156, 132847, 204427, 122416, 142973, 175224, 102981, 164168, 100827, 216155]
private theorem eq51 : m47 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [134830, 32, 13562, 25142, 17140, 31500, 21938, 13854, 5650, 121, 22308, 19447, 33691, 55676,
    5631, 78267, 141522, 101331, 153714, 5795, 38781, 313, 89, 55783, 33737, 61868, 49233, 13683,
    350, 25460, 78904, 261, 67578, 222, 76564, 130721, 13740, 39298, 29816, 136958, 67790, 14182,
    111440, 165792, 773, 17337, 822, 25620, 120837, 124700, 162893, 141669, 31931, 71530, 149431,
    25248, 162236, 143619, 1224, 87163, 1180, 884, 25222, 17986, 84968, 18874, 130813, 6059,
    68689, 15528, 60687, 25705, 60437, 1191, 963, 5955, 95284, 94678, 85846, 65977, 998, 54801,
    46488, 33584, 47176, 129917, 144847, 6683, 17643, 198862, 120851, 50475, 76946, 78324, 57313,
    131718, 66485, 101530, 859, 46536, 33290, 18829, 23539, 30803, 6013, 6160, 2431, 86763,
    102069, 96332, 2432, 1747, 1766, 162495, 103791, 101757, 14732, 72455, 98104, 72418, 17837,
    32773, 26674, 193190, 137141, 105656, 68895, 78409, 161857, 114171, 143752, 68553, 66337,
    9190, 66394, 154703, 68968, 3148, 924, 30102, 81632, 50376, 1260, 96549, 34552, 1203, 135665,
    7010, 135746, 1376, 61785, 174068, 35053, 126924, 97924, 186410, 147998, 76809, 166519, 91617,
    190541, 32888, 56670, 90945, 111940, 102144, 188881, 67440, 26463, 31760, 66280, 7487, 124471,
    47383, 171975, 24307, 105380, 81289, 15233, 9015, 80010, 122925, 109027, 120091, 115932,
    105857, 18167, 69179, 110826, 93065, 91374, 155615, 122163, 41838, 157518, 184890, 149918,
    30055, 150831, 98283, 97237, 101865, 92931, 9655, 211921, 159704, 155998, 132113, 102597,
    151135, 159910, 71194, 137975, 151220, 30483, 163406, 179554, 110384, 172372, 28156, 176712,
    112690, 88605, 33626, 132847, 10990, 89047, 196119, 221820, 187130, 211353, 220645, 142973,
    217580, 107578, 33117, 123744, 140883, 177162, 102970, 102981, 194897, 117407, 70193, 193844,
    193885, 144060, 76016, 139774, 207570, 38310, 121126, 198447, 178075, 100827, 182844, 216155]
private theorem eq52 : m36 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -3, -4) (1, 1, 0) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [18710, 52467, 33792, 198, 24163, 19420, 38819, 33702, 5646, 76483, 195213, 62686, 113987,
    33725, 92327, 18938, 95242, 6761, 46654, 1347, 1830, 54868, 7929, 91750, 67275, 103991, 78455,
    2115, 55699, 134998, 33252, 78154, 78124, 34745, 207105, 94664, 81685, 131371, 47800, 137108,
    15162, 72823, 49840, 141984, 163124, 66313, 145915, 115796, 81320, 63579, 2756, 95344, 149618,
    163219, 114288, 106712, 85321, 212596, 48840, 113370, 220355, 127663, 144692]
private theorem eq53 : m52 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -5, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [23511, 33792, 198, 134135, 19420, 38819, 33702, 30781, 5646, 368, 103363, 25188, 96609, 31646,
    126869, 71899, 113734, 139262, 101253, 78154, 31717, 5935, 119508, 111558, 22482, 33252,
    39751, 46305, 62686, 113903, 91750, 115796, 2115, 154593, 134998, 68521, 92327, 61320, 34745,
    18938, 207105, 62976, 70726, 60492, 124987, 94664, 2374, 81685, 203503, 56611, 102083, 26357,
    105480, 15162, 35233, 72823, 141984, 103991, 163219, 159812, 69854, 106712, 221130, 74075,
    122416, 175884, 212596, 168706, 114576, 127663, 144692]
private theorem eq54 : m52 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -7, -8) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [18710, 52467, 198, 5706, 24163, 103670, 133, 46119, 368, 81666, 17160, 195213, 751, 126869,
    39751, 55699, 85096, 1830, 181730, 21906, 92327, 119508, 135227, 121640, 96817, 7929, 120098,
    95759, 67275, 18779, 33725, 154593, 33248, 34500, 145339, 124987, 23775, 62889, 1673, 54130,
    54635, 61415, 145412, 131371, 26357, 8393, 163124, 3082, 131436, 145915, 63579, 95358, 194390,
    127039, 106712, 74075, 85321, 197465, 122416, 175224, 48840, 52289, 220355]
private theorem eq55 : m52 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [23511, 18710, 52467, 33792, 198, 24163, 134135, 103670, 33702, 46119, 30781, 133, 368, 5646,
    103363, 134998, 81666, 195213, 113734, 126869, 71899, 31717, 62686, 119508, 22482, 39751,
    111558, 121640, 96817, 113903, 7929, 181730, 103991, 154593, 33248, 92327, 61320, 34745,
    18938, 62976, 124987, 203503, 102083, 145412, 131371, 1830, 26357, 15162, 35233, 141984,
    68934, 35526, 2115, 26830, 18233, 114288, 127039, 74075, 85321, 122416, 175884, 212596,
    168706, 11963, 175224, 127663, 144692]
private theorem eq56 : m52 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R11.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,3,-4) (1,1,0) R11.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,1,-4) (1,1,0) R11.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,7,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,5,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,7,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,5,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,3,-4) (1,1,0) R11.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,3,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,1,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,3,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,1,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,1,-4) (1,1,0) R11.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-1,-2) (1,1,0) R11.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,7,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,5,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,7,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,5,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,3,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,3,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,1,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,3,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,1,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,1,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,7,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,5,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,7,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,5,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,3,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,3,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,1,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,3,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,1,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,1,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-1,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-3,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-1,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-3,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-1,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-5,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-7,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-5,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-7,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-3,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-1,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-3,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-1,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-3,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-1,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-5,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-7,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-5,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-7,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-3,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 19 dirs17 dirs19 (5,3,3) (0,0,-1) (1,1,0) R11.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 19 dirs17 dirs19 (5,3,3) (0,0,-1) (1,1,0) R11.union 0 :=
  done0

end Sun273568.Quad.Geo1.R11.NegZ
