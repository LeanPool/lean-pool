/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R08Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R08.PosX
/-- Packed bitset 0 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask0 : Nat := sunMask% [
  "8f8c8f888ccfcfac8fabfeafcfccdf988d8fffffff8aac9fcdcccf8f9daf88cc8feeeeefaa8c8ff88cfffd",
  "9d9f988d8feeffefffffffff54df00145f6f367f2b773f09f41f00149f001c9faabebfffffff4fd7fff89c",
  "9f2ab63f31151fffffff06141f00351feefffff01fffaff62f80245fcf240fa3f62fffffffc0040f801f0f",
  "ceecffc18c4fffffff88f40fe6ef7ff0040f800cffc4040f90f52fe32f2ff00c0f2ff40f44455f6f262f23",
  "262f11f41f898c8ff11c0f8bacdf65cc4fff85bf11551f22a62fe98c8f4024fff4044f00250fe22f2ff42c",
  "0fffaebfffffffdfbfbfabaebf8daebfc8eebf9fbfbfefeeffdffebfafbfbf88aebfaaaebfb9bfbf8bbeff",
  "8caeff88efbffbbfbffceeg110/0f062f00074f4f260f23263f01f63f81065f223e2f8bae9f598e0f2ff7a",
  "f44464f33b73f66766f0006ff04160f00074fe22f3ff00e0fff0f4ff0ffffff3f5fffff6ff99fdff15f5ff",
  "01fcffbbfdff18f4fffcfeff00f4ff2af6ff00f4ff88ffff40f4fff0f4ff22f6ff00f4fff060fff266fffa",
  "e8ff32e2ff1069ffffffff01e0ffaae9ff3fe2fffa7aff0260ff2f62ff0260ff19ffff48f8fff87fff26f2",
  "ff88e0f1ff75f1f355fff7f1fbbbfbf11951fffffff119f1f9bfddf539d9f1f95bfffffff33b73fb1151f1",
  "315ffffffff11151ff33f3ff15d9g109/1f151f5f575fffb7bf333f3fb9fd9f11151f311d9fdffddffffff",
  "f1f9fbff9151f33b77ff9f55f1115ff15151fb337bff33f3ff11d1f2f262fffffffef2f2f3337ffabaebg1",
  "3/aaaebfffffff2fa7ef2f26ff22a62f22262g13/aeafaff33f3ff73f7f8f9eff00164g25/223e2f8abe9f",
  "49fe0f0f97af8f9f8fffffff20164f001fff44564f4457fffffffff89e8f0f3f0f02f44f4f3c1f23366f0f",
  "d41fffffff02fcff8fbc9ff39cff0ff5ffffffffe2b62faa9c8f8214ff06948f0f151fe23f2ff21c0f4f04",
  "8fc444cf4f24af6326af41049fca8cff623eafcbac9f41fc8f6f85af580e8fe2a6ef7115bf4084ff57159f",
  "5155dfe22faff10c8f2f540fffffff6f341f23362ffffffff03f0f2f1c0feefcdf61bc0f6fd5ef2f140f22",
  "fe2fffffff2015ffffffff20f50fe23f2ff01d0g109/1f951f8ac4cf4fa40faba62f0df41fffffff2abe2f",
  "8aac9f498c0f0f85ffffffff2aafef2ac40f1995ff1d951ff8850fefef6ff9ff1fefeeefffffffcffcdfff",
  "eeefcdccdfcccecfefdccfcefcdffdfcffcfcdeffdddffeeeeefeccccfffffffefeeeg14/dcccf"]

/-- Packed bitset 1 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask1 : Nat := sunMask% [
  "8f8c8f888ccfcfac8fabfeafcfccdf988d8fffffff8aac9fcdcccf8f9daf88cc8feeeeefaa8c8ff88cfffd",
  "9d9f988d8feeffefffffffff54df00145f6f367f23773f01f41f00149f001c9faabebfffffff4fd7fff89c",
  "9f2ab63f31151fffffff06141f00351feefffff01fffaff62f80245fcf240fa3f62fffffffc0040f801f0f",
  "ceecffc18c4fffffff88f40fe6ef7ff0040f800cffc4040f90f52fe32f2ff00c0f2ff40f44455f6f262f23",
  "262f11f41f898c8ff11c0f8bacdf65cc4fff85bf11551f22a62fe98c8f4024fff4044f00250fe22f2ff42c",
  "0fffaebfffffffdfbfbfabaebf8daebfc8eebf9fbfbfefeeffdffebfafbfbf88aebfaaaebfb9bfbf8bbeff",
  "8caeff88efbffbbfbffceeg110/0f062f00074f4f260f23263f01f63f01065f223e2f8bae9f518e0f2ff7a",
  "f44464f33b73f66766f0006ff04160f00074fe22f3ff00e0fff0f4ff0ffffff3f5fffff6ff99fdff15f5ff",
  "01fcffbbfdff18f4fffcfeff00f4ff2af6ff00f4ff88ffff40f4fff0f4ff22f6ff00f4fff060fff266fffa",
  "e8ff32e2ff1069ffffffff01e0ffaae9ff3fe2fffa7aff0260ff2f62ff0260ff19ffff48f8fff87fff26f2",
  "ff88e0f1ff75f1f355fff7f1fbbbfbf11951fffffff119f1f9bfddf539d9f1f95bfffffff33b73f31151f1",
  "315ffffffff11151ff33f3ff15d9g109/1f151f5f575f7fb7bf333f3fb9fd9f11151f311d9fdffddffffff",
  "f1f9fbff9151f33b77ff9f55f1115ff15151f3337bff33f3ff11d1f2f262fffffff6f2f2f3337ffabaebg1",
  "3/aaaebfffffff2fa7ef2f26ff22a62f22262g13/aeafaff33f3ff73f7f8f9eff00164g25/223e2f8abe9f",
  "49fe0f0f97af8f9f8fffffff20164f001fff44564f4457fffffffff89e8f0f3f0f02f44f4f3c1f23366f07",
  "d41fffffff02fcff8fbc9ff39cff0ff5ffffffff62b62faa9c8f0214ff06948f0f151fe23f2ff21c0f4f04",
  "8f4444cf4f24af6326af41049fca8cff623eafcbac9f41fc8f6f85af580e8f62a6ef7115bf4084ff57159f",
  "5155dfe22faff10c8f2f540fffffff6f341f23362ffffffff03f0f2f1c0feefcdf61bc0f6fd5ef2f140f22",
  "fe2fffffff2015ffffffff20f50fe23f2ff01d0g109/1f951f0ac4cf4fa40f2ba62f0df41fffffff2abe2f",
  "8aac9f498c0f0f85ffffffff2aafef2ac40f1995ff1d951ff8850fefef6ff9ff1fefeeefffffffcffcdfff",
  "eeefcdccdfcccecfefdccfcefcdffdfcffcfcdeffdddffeeeeefeccccfffffffefeeeg14/dcccf"]

/-- Packed bitset 2 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask2 : Nat := sunMask% [
  "g110/dddfffbdffffffffbfffbfffffff9f9d9fbfbfffbfffbfffffffffdfffffffffbfffffbfddfffffff",
  "fdfdfffffbg233/afbg13/abefbfbfafbfffffbg37/bfbfbfbbbfffeefffffeefbg121/7f66g14/7feffff",
  "fffffdddfdffe7effffffffddffdffff7g20/5d57ff5d5fffffffdg123/0fffffafffffafffffbfffff1g1",
  "0/bbg35/2ffffd9ffffd8g237/9f9dbfffffffffbffffbbfbfffffff9fddbfbbbg17/9g11/bffffffddf99",
  "9fffddffffffbfbg13/6f66eg37/bg23/aefeff7ff7g34/beffffb7g26/bb3fffffffffebfefffff7g14/e",
  "ffffffb7fff6e77g20/6f7faffef4ffff3effffffff6fd79fffffffbffeffbffd9fffbcfffff5ffffffffe",
  "bf6ffffbdcffb1efffe9fbfff5g15/4ffffffff5fffff6ff6ff6ff5ff7ffdffdfffefeffdffdff6fffffff",
  "f5ffffffffeef7ff7ff7ffcdffff5ff7g20/aff4afffffffffb4fffbb6bfffffffffbfbfbfbffffffdffff",
  "bcbg13/3afeg21/dffbg121/df9ddffaefffffffffebbfafffffbffffffffabffffffd9fcdfd9fff8g10/a",
  "ffffefcdaffbg11/ccf8g13/efeeeg10/effffffffefdfdfdddfdffffeffffffdfffffffffcdeg13/efedc",
  "fffffffefeg21/"]

/-- Packed bitset 3 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask3 : Nat := sunMask% [
  "g112/dfffbfffffffffbfffbg11/bfbfbfffffffbg19/bfffffffdfffffffffdfdfffffbg235/bg13/abef",
  "bfbfafbfffffbg39/bfbfbbbg11/efbg121/7g17/7fefffffffffdddfdfff7g40/ddg13/dg553/6fffeg61",
  "/ag77/bbg11/bg29/bffffff7g35/7g11/dfbfffffffbfffffbfffbfffbg15/efffffffbfefff9fffff9fb",
  "fff5g123/afffag15/bfbg13/bfbg11/bfbg13/3g27/bg121/dfffdffbefffffffffebbfafffffbfffffff",
  "fbbfffffff9fcfff9fffag17/cfag14/dff8g13/efffeg19/efdfdg17/dg37/efeg21/"]

/-- Packed bitset 4 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask4 : Nat := sunMask% [
  "g111/ddfffbfffffffffbfffbfffffffffbfbg21/dfffffffffbfffffffdfffffffffdfdfffffbg235/bg1",
  "3/abffbfffefffffffbg39/bfbfbbbg11/eg126/6g33/e7effffffffddffdffff7g21/d7ffffd5fffffffd",
  "g553/efffeg61/ag44/effffb7g26/bbg11/bfefffff7g21/bffffff7g28/ef6fffffeg11/7ffffffffbff",
  "eg11/cfffff5ffffffffebf6ffffffeffbffffffffbg127/effcafffffffffb4fffff6bfffffffffbfbfbg",
  "13/bcbg13/bafeg257/eg11/effffffffeg14/eg68/"]

/-- Packed bitset 5 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask5 : Nat := sunMask% [
  "afffbfcfbfcffffffffbffafcfdfff9fdf9fffffff8aff9fcddfcfcfbfaf88df8feeffffaadf8ffffffffd",
  "9f9ff89f8g15/5fff523fff6f7ffffbffbf8bffff427f9f223ffffaffbfffffffcffffffb9fbf2ebfffb35",
  "f9fffffff065fbff23g10/3ffffffffbff23fffff7feff3ffbffffffff27faffb3ffffefffff3bfeffffff",
  "ffaffaffefffff27fafffbffff63faff2ffafff3faff23feg113/bfffffffffbfbffbg10/c8ffbfbfbg15/",
  "efbfbfccffffafffffb9ffbfbfbg10/8ffbffffffffcg112/0f5fff4f3fef4fff8fffffff01ffff8fdfdf2",
  "23fff8bffff599f9fefffaf4e5fcfbfbfff6f7fefaf9g13/cfffbfbff0ff8g111/5fdfff3fffffffdfffbg",
  "17/3g17/bfffffffdfffffffff7fffffbfffff9fdfff9g11/9fdfffffffff3g10/bbfffff9g10/bbffffbf",
  "ffff7bfffffbg11/bffff15fffff9g10/99fffffbffff9dg113/dfdf5f7fdfffbfffffbfffbfffff1f5fdf",
  "3f3g15/dfbfffff1fdg13/bf9fff7f7fffff3fffff3fffffffff2fffbfffffffefffaff3ffffabg17/affb",
  "fffffffefffef2fffff2effff737fbg21/7fbff77g39/333g19/bg13/777fffbfbffff77g16/bbfbffffff",
  "ff2ffef4fbfbff7ffefffdfffffffffb2ffff8fffbff39fffdg11/eeffffbadfafff9fff06ffafff1fbfff",
  "3fffffffffcfdf9fccffcfffbfafffbfffdf9fffcadfffeabfffcbff9fc9ff8fefbfafd99fdfefbfffffff",
  "bfef9fffdf9f9ff9dfffffbfaff99f8f2f5fbfffffff6f3f9ff7bfaffffffff07fcf2f3fffffffff61bf8f",
  "ffffff2fff8f3eg10/bf9g10/0ff8fff7ffff01f8g109/dfdfffcaffefcffffffbbfbg13/aabfff8bffbfc",
  "f9fafcfbfffffffffafbfffeadfafffffffdfdffff8ffafffffeff9ffbfeg21/efcddfffffffffefffffcf",
  "ffdg14/ddfffeeg16/efffeg15/dfdf"]

/-- Packed bitset 6 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask6 : Nat := sunMask% [
  "g116/bg13/bg13/bfbfffffffbg19/bfbfffbfffdfffffffdfdfffffbg23/bg29/bg11/bg29/bfffffbg17",
  "/bg115/bg11/bffbg40/eg11/bbffbfbfbg13/bg121/6fffffff7g27/7f7fffcg17/4f5fcfffffff6f7fef",
  "ffdg13/cg459/bfffffbfffffffff3fffff3fbg17/bfffffdfdg13/bf9fff7fffffffbg15/6g18/bg40/6f",
  "ffffafffff7bg70/bb3g41/bg22/bg11/bffefffbfbfffffffffdfffffffffbfffffafffbffb9g15/effff",
  "ffbffefff9fffafffbfff1fbg121/afffbfffffffffbfbfffbfbfffffffff7fffbfbfffffffff6fbfbffff",
  "fff6fffef3g27/bffffffffbbfbg116/bg11/bbfbg13/bbbfff8fffbfcfffbfffbfffffffffafbfffebg10",
  "/dffffffdffag13/eg21/efefdg15/cg41/eg23/"]

/-- Packed bitset 7 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask7 : Nat := sunMask% [
  "g10/eg11/efffffffbg11/afffffffffefefffefeeffefeeffffaaffeg14/effeg20/affffeffffffbffbf",
  "8bfffffaffffaag23/bffbfaeffffbbff9fffffffcffffffeg20/bffeg14/bffffffffeg32/bffffffffef",
  "fbg14/effbg125/bg11/bffbg11/affffbg17/efffbfeeffffafffffbbffbfbg15/bg121/2g23/abffffaf",
  "ffffa2ffffaffffffbffffefffef6effefffffff6fffefbg15/effffffff3g544/afffbg14/3g26/bfffff",
  "ffefffefag11/73ffbg26/7g40/bbg20/bg19/bg24/bffbffffffff2ffef4fffbg25/8fffbff3ffffdg11/",
  "eefffffaffafffffff0fffbfffffbg121/afffbfffffffefff9ff7g11/2ffefbg12/1ff8fffffffafffafb",
  "eg23/6ffcffffffff2ffag116/affeffffffffbffbg13/eag16/cg18/ag10/dffffffcffag35/efeg41/ee",
  "g16/eg21/df"]

/-- Packed bitset 8 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask8 : Nat := sunMask% [
  "afffaffbafeg11/afffefffbfbfffffffffafffbfefefffefffafeeffefeeefffaaafaffbbfffffbfbffea",
  "fag17/dfffbfffffffffafffbf8fffffefbfffafbfffeg11/cfdfffffffbfafffffbfffbfffffffcfdffff",
  "fbg235/bg13/abefbfffeffffaefffbfbg15/efbfbfeeffffefffffbbbfbfabbfffaffffffeefbg121/1ff",
  "fefff3fffff2fff33afff57ffffbb3fffb23fff9fffff599fdfffffef767fefbfbfff7f7fefb99fff3f9ff",
  "ff6ffcg553/afffag19/abag19/bg13/2f3fffaeefff7bffbg15/afag21/bg27/bbg11/bg10/bfbg15/bbb",
  "g34/2ffcfff3f9fffffffffdfffffffffa2ffff8fff9ff39fffcg11/effffffabfafaa9fff8fffbfff1f9g",
  "121/afffafffffffffbf9ff3bfbffffffff2bfefaf3fffffffff61bf9fffffff2fffaf2eg23/6ffcg128/a",
  "efcffffffffbbfag13/eabfffcfff9fcb9f9g14/ebffffaeffffbg11/caf8g33/efffefcfffffffffeffff",
  "fffffdg19/eeg16/efeg21/"]

/-- Packed bitset 9 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask9 : Nat := sunMask% [
  "ffffaffbag13/efffffffbfbg21/efffag14/affaffbg11/eafag17/dfffbfffffffffbfffbfffffffffbg",
  "21/dfdfffffffffbfffffffffbg15/bg235/bg13/abffbfffefffffffffbfbg34/bffbfabbg11/eg160/eg",
  "610/efffeg61/afffffffffbg39/bg27/bbg41/bg35/ag28/bag16/eg18/affefbag14/bg121/afffaffff",
  "fffffbfffffffbfffffffffbfffbg13/bfbg13/3eg155/aeg10/bffag14/abg28/ebffffafffffbg11/ceg",
  "39/efdg81/"]

/-- Packed bitset 10 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask10 : Nat := sunMask% [
  "g10/eg11/efffffffbg11/ag11/efffefeeffefeeffffaaffeffbg11/effeg17/dg13/afffbf8fffffeg23",
  "/cfffffffffbfafffffbfffbfffffffcfdg241/bg13/abffbffffffffaffffbg21/bfeeffffefffffbbffb",
  "fbbg14/bg158/2g11/bffffffffeffeffeg11/effbg11/6ffeg553/afffbg19/abg20/bg13/af7fffeffff",
  "ffbffbg17/ag49/bbg11/bg28/bbg35/2ffefffffbfffffffffdg15/8fffbff7ffffdg18/affafaadfff8f",
  "ffffff5fbg121/afffbg11/9ff7g11/2ffefbf7g13/9fffffffafffafbeg26/dg128/affeffffffffbffbg",
  "13/eag29/efffffafffffbg11/cffag37/efdg39/eeg16/eg23/"]

/-- Packed bitset 11 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask11 : Nat := sunMask% [
  "ffffafffbfeg11/afffffffbg11/afffbfefffffefffag14/affaffbffffffbfbffebfag17/dfffbffffff",
  "fffbfffbg13/bfbg15/dg11/bg17/dfdfffffbg235/bg13/abffbg31/eg18/bffbfbbbg10/effbg121/7ff",
  "fffff7fffff7fff7g18/e7fffdfffff5ddfdg26/ddg13/dg553/afffag41/bg19/affffffbffbg67/bbg11",
  "/bg29/bg35/affefffbfbfffffffffdfffffffffbaffffafffbfff9g15/effffffaffeffb9fffafffbfff1",
  "fbg121/afffafffffffffbfbfffbfbg13/bfbg11/bfbg13/3eg155/ag11/bbfag14/abfffcfff9fcfff9g1",
  "4/ebffffafffffbg11/cff8g37/efdg19/dg37/eg23/"]

/-- Packed bitset 12 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask12 : Nat := sunMask% [
  "afffefffffeg11/eg31/efffefffffffeefffffaffeffbg14/eg17/dg17/bg31/cfdfffffffffaffffffff",
  "fbg251/bg14/bffbg13/bg21/bg14/bffbfabg14/bg140/bg17/ag41/bg568/afffag19/abg40/effffffb",
  "ffbg67/bbg40/bbg35/affeg15/dg23/dfffeg18/affefbadg11/7fbg121/afffag14/bg16/bg29/2eg26/",
  "eg128/affeffffffffbffag14/ag29/efffffafffffbg52/efdg39/eeg40/"]

/-- Packed bitset 13 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask13 : Nat := sunMask% [
  "fffffffffbeaf7fbeffaffeef6ffeefbfbfb72fbea23fbebf7ffeeeafbea6effeee2fbfe22fbeaaafbea3f",
  "fbfb22ffebefffee32fbfa00fd10f0f98065fb02f8fdaf88fb8ce2fb6a40f9cf42f950f1f908c8f9c899f9",
  "9d00f9f011f911ccfdce0ffb0000fd108bffc810f904g108/0fffffffff104fff12ffffb30fff34efff7e6",
  "fff764fff55ffff5cffff9f0fff102ffff20fff108fff9a0fff10ffff108fff981fff1022f332f2f32273f",
  "333f2f7a6ffffffa2f36af3f37326f722f3f32aeafbafaaf3222ff3f222f323bbfbbbffffff26f722bbffb",
  "f7ff76602f158faf98f43f312ffffff02ff04b3f3fbffffff03f100f3f108caf98f0ff10002f3f022f10f9",
  "bffdb0ff30006f58fcbff8813f10000f154fff175fffffff1fdf700f364aafbee60f14f00f164f9f9dce8f",
  "dcd4cf544ffffff2ff366a8f9ce0ffff400f54cbbffff90f14411f551f8f10f59f313fff5e24ff304e2f37",
  "a44f14f62f322f9f988c8f9886bf32201f1f844f54588f98a1ff30800f5088bff881ff110g109/5fd55f4f",
  "544fffffff4ffe64cf764f7f77f6ef76f44f544fffdeeccffcc6ff55f44f5f46ff544ccfdde4ff744cefde",
  "ccfffcc54f544fff998fff900cffb8ffffdaa0ffb04affb6a4ff960fffffffffb2acffb880ff9084ffff60",
  "ff9088ff98f2ffb02fffdf28fff891fff22f4f55cf4fd5fc5f766f4f5e644ff46e6f77f44f546g10/4deef",
  "fee4ef544c4f5f4ffffffccfdce4ff76544f544cfffccffffffa2f133f4f54661f302f0f5f2a8fb8ea2f36",
  "a70f14ffffffff1f10aeaf98aa8f10364f5f6ffffffa8ffba6fff4f2ff502fbff9b74f546fffffffbfbbb7",
  "ff3fff3f7b3fbf337b3f37f73f37333fb33f3f37ffffbbb3bf333ffffff7ff7f7bbfbbb7ff333g13/bfbbb",
  "fffffff8f10549f30ef9f5b7f8f304bbf37fffffff0fff0cf9f14cc8f98cffffff08f5f4f8f10488fb8f0f",
  "f70408f50f8bff8cg114/80f11ff0ff0ccff3f6f0f5ff80f3fff2f36ef0f147fffffff1f34cc8f99caaf32",
  "682f1f4ffffff8bf98e8ff304f0f5448bff8c90f12613f131f1f12041f32ff9f5a289fbace3f36a41f160a",
  "3f3f2f1f1a8c9f9a84df5e401f1f225fb208bf9ba4ff32045f5758bffa8d5f564fffffff8f988fffffff8f",
  "dbaffffffaafbeaeafbeafffffffbff88ccfdfc88f988fffffff8f9f888f98adfffdcbaffaacfffccfffff",
  "f00f914f2fbf661fb0ff0fda688fb8ca2fb6eg24/08f91400fff4f2ff26ffffff2ffb2611fdf5ffffff11f",
  "915"]

/-- Packed bitset 14 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask14 : Nat := sunMask% [
  "fffffffffbeaf7fbeff2ffeef6ffeefbfbfb72fbea23fbebf7ffeeeafbea6effee62fbfe22fbeaaafbea3f",
  "fbfb22ffebefffee32fbfa00fd10f0f98065fb02f8fdaf88fb8ce2fb6a40f9cf42f950f1f908c8f9c899f9",
  "9d00f9f011f911ccfdce0ffb0000fd108bffc810f904g108/0fffffffff104fff12ffffb30fff34efff7e6",
  "fff764fff55ffff5cffff9f0fff102ffff20fff108fff9a0fff10ffff108fff981fff1022f332f2f32273f",
  "333f2f7a6ffffffa2f36a73f37326f722f3f32aeafbaf2af3222ff3f222f323bbfbbbffffff26f722bbffb",
  "f7ff76602f158faf98f43f312ffffff02ff04b3f3fbffffff03f100f3f108caf98f0ff10002f3f022f10f9",
  "bffdb0ff30006f58fcbff8813f10000f154fff175fffffff1fdf700f364aafbee60f14f00f164f9f9dce8f",
  "dcd4cf544ffffff2ff366a8f9ce0ffff400f54cbbffff10f14411f551f0f10f51f313fff5e24ff304e2f37",
  "a44f14f62f322f9f988c8f9886bf32201f1f844f54588f98a1ff30800f5088bff881ff110g109/5fd55f4f",
  "544fffffff4ffe64cf764f7f77f6ef76f44f544fffdeeccffcc6ff55f44f5f46ff544ccfdde4ff744cefde",
  "ccfffcc54f544fff998fff900cffb8ffffdaa0ffb04affb6a4ff960fffffffffb2acffb880ff9084ffff60",
  "ff9088ff98f2ffb02fffdf28fff891fff22f4f55cf4fd5f45f766f4f5e644ff46e6f77f44f546g10/4deef",
  "fee4ef54444f5f4ffffffccfdce4ff76544f544cfffccffffff22f133f4f54661f302f0f5f2a8fb8ea2f36",
  "a70f14ffffffff1f10aeaf98a28f10364f5f6ffffffa8ffba6fff4f2ff502fbff9b74f546fffffffbfbbb7",
  "7f3fff3f7b3fbf337b3f37f73f37333fb33f3f37ffffbbb3bf333ffffff7ff7f7bbfbbb7ff333g13/bfbbb",
  "fffffff8f10549f30ef9f5b7f8f304bbf37fffffff0fff0cf9f14cc8f98cffffff08f5f4f8f10488fb8f0f",
  "f70408f50f8bff8cg114/80f11ff0ff0ccff3f6f0f5ff80f3fff2f36ef0f147fffffff1f34cc8f99caaf32",
  "682f1f4ffffff8bf98e8ff304f0f5448bff8c90f12613f131f1f12041f32ff1f5a289fbace3f36a41f1602",
  "3f3f2f1f1a8c9f9a84df5e401f1f225fb208bf9ba4ff32045f5758bffa855f564fffffff8f988fffffff8f",
  "dbaffffffaafbeaeafbeafffffffbff88ccfdfc88f988fffffff8f9f888f98adfffdcbaffaacfffccfffff",
  "f00f914f2fbf661fb0ff0fda688fb8ca2fb6eg24/08f91400fff4f2ff26ffffff2ffb2611fdf5ffffff11f",
  "915"]

/-- Packed bitset 15 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask15 : Nat := sunMask% [
  "g10/effffffffbffeefefffeg11/baffffbffffffeaffebeeffeeeafffebbfffffbg10/bfffebfffffffaf",
  "ffffffffcf4ffbf65ff76ffffbf8efffcf6ffffd5ffffeefffcfffff8ccfffafdffbd6efff69dffbdfefff",
  "effffff9fff3ffffffffcfff6g216/efffbafaffaffbfffbfbffaffffffffaffeffffffbfefffeg10/afaa",
  "ffaaeffffebbffbfbbfffbffffffbfffaag10/eeg113/effff7ffffffff3fff7fafffefbfffff2fffffbff",
  "fefffffffaffeffeffeg11/effag15/efffffff3fff7g540/afff3bffffffe3ff66ffffffabfffef3ff6g1",
  "9/efffaeaffffbeg11/bffffeffffff3fff2ag37/bffffffff7ffbfff3g17/bg18/bbg23/bfffbfffffffa",
  "ffaf49ff6efffffffafffcg12/8fffbeffff6ecfffeeg13/8ffafb8g10/9fff3g121/8fff3fffffffcffff",
  "6f3ffff8afffff2ff6ffffff7g10/6cffffffafffaeaafff6fffffffbg14/64fffffff2ffeg116/affag23",
  "/efeafffag18/edffeffffffff8fffcbafffbg10/aag17/effffffeg11/eeg40/eefffefefffeg30/"]

/-- Packed bitset 16 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask16 : Nat := sunMask% [
  "g10/eg11/effeg28/efffefefffefeag26/eg37/ag29/eg11/eg261/bffaffbffffffffbffbg35/bfafffb",
  "feg11/bbg14/bg131/7ffffffff3fff7g34/efffffeg14/ag568/afffbg19/ag29/efffafafffffeg11/bg",
  "66/bfff7g36/bbg35/affag14/eg28/eg23/b8g14/bg121/afffbg12/7fbg21/7g18/afffbfaefff7g22/e",
  "dg127/affag25/eag22/efffeg14/bg52/eeg40/eeg40/"]

/-- Packed bitset 17 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask17 : Nat := sunMask% [
  "g10/effffffffbg34/eaffefefffefeefffeg18/bfffeg18/dfdffff75ff77ffffffbffffdf7g21/dfdg10",
  "/7ffff7g22/7g233/beffffaffbfffffbffaffffffffaffeffffffffeg14/afafffafeg23/bfffaeg10/ee",
  "g113/effff7ffffffff7fffffefffeg25/effeg20/eg15/efffffff7fff7g540/ag12/3ff6fffffffaffff",
  "ef3ff6g19/efffaeafffffeg11/bffffeffffff3fff2g47/7ffbfff7g61/bg11/affafffffeefffffffeff",
  "feg22/eeffffeeg18/bcg136/afffbg12/6ffffffaefffffaffeffffff7g10/eeffffffafffbfeffff6fff",
  "ffffbg14/e4fffffffaffeg116/affag23/eg25/efffeg14/ag40/eg11/eeg40/eg41/"]

/-- Packed bitset 18 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask18 : Nat := sunMask% [
  "g10/eg11/effeg16/ag11/eaffefeeffefeeffffbbfffffbg14/eg25/efffffffffbf8g39/bfefffffbfff",
  "bg13/9fffbg233/bg14/bffbffffffffag11/eg14/bfaaffbfefffffbbffbfbbg10/bfffbg131/7fffffff",
  "f3g17/2fffffbg11/affeffeffeg11/effag23/3fff7g540/afffbg19/abg28/efffefafffffeg11/bg11/",
  "3fffag50/bfff7g36/bbg23/bg11/affefffff6ffffffffefffdg12/8fffbfffff6fdg18/affafbeg14/7g",
  "121/8fffbfffffffdffffff7g11/2ffeffffff7g10/efffffffafffafaafff7g22/e5fffffff2g119/affe",
  "g23/efeag22/efffeffffffffafffdfbg14/ag25/eg11/eeg40/eeg40/"]

/-- Packed bitset 19 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask19 : Nat := sunMask% [
  "g10/eg14/efffeg11/bg12/eaffefefffefeafffeg23/bg36/bg299/effffaffffaffffffffbffag20/eff",
  "feg10/bfafffafeg23/bfffaag125/effff7ffffffff7fff7g23/efffffffeffefffffeg14/eg15/eg552/",
  "affffbg18/affffeg24/efffafafffffeg11/bffffeffffff3ffffbg49/bfff7g73/affafffffeefffffff",
  "eg21/efffffeffffeg19/bcg136/ag18/bffffaeg34/afffbfaeg26/eg128/bffbg53/eg14/ag33/eg18/e",
  "eg40/eg41/"]

/-- Packed bitset 20 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask20 : Nat := sunMask% [
  "g10/effffffffbffeefefffeg12/23ffefffffeeefffff6effeffefffe33fffffaffff3fffff2fffeg14/1",
  "ffbcf0fff565ff66fbffaf88fffce2ffff40fffff2ff77f1ff2ffffffff9ffbdfafff6b1ff35fefffe0fff",
  "2fffff3fffffeeg223/3ff3efaffef73ff37f3ffaeffffffa2ff6ff3fff7f6ff67ffffffefffafaaff27ff",
  "ffff22ff27bbg10/2fff26ffffff7fff668ffffcffffefcfffbeffffffeffffcbg11/8fffadffffbdcfffe",
  "f8fffadfffffeafffafbfffff8fffbc8fffafffffac9fffac85fffcfffff5fffffff3ffff88fffcafffefe",
  "2ffff81ff6df9fffdefffefceff65ffffffefffe6b8fffecfffff8ffffcffffff90ffe5g217/5ff7dffff7",
  "7fffffff7fffefcfffcfffffffefffff4ff75fffffefffffefffffffefff6ffff74g17/cfffffcfdfffdff",
  "fffcffff75g11/efffffcg22/7ffffffefffffdfffffeffff7g11/76fffff6g10/76fffffcffffffdffffe",
  "fffffeeffffeeg10/6g12/effffe4ffff5fffff6g11/e6ffff76ffff6fffffeffffffa3ffbff7fff7f3ffa",
  "6f3fffeaafffee2ffeg14/3ffffefffeeabffa7g13/afffe6fffef2fffafffffbff7fff7fffffffbg17/bf",
  "ffff3ff7f73fff7g16/bg13/7ffff7bbffffffff77g13/bffbffffffff8ffe549ff2efffffff8fffcg12/0",
  "fff3df9ff6cdfffaefffffffefff6f8ff2fbcffff0fff240fff2ffffffdg114/8fffbfffffffcffff6f7ff",
  "ff8efffff2ffeffffff7fffffff1ffeedfffbfaeffa7fffff6ffffffbbg14/e4fffffc90ffaf33ff3ff3ff",
  "6763ff2ffbffaeabfffee3ff6ff7fff6a3fff7ffffaefffffeffffeffbfff667ff76fbfffe6fff266ffff7",
  "ffffaef7ff66fffffff8ffeffffffffbffbfffffffafffefeag11/bffafcfffffcdffedfffffff8ffffb8f",
  "fffdffffdg10/edg28/efccfffcg30/ddfffdfefffeg12/efffeeg12/dffffd"]

/-- Packed bitset 21 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask21 : Nat := sunMask% [
  "g10/effffffffbffeffeg16/afffffffffefefffffeeffeffeffffbbfffffag14/eg20/8ffffeffffffbff",
  "bf8afffffaffffeafffffag17/9ffbffeffffb9ffbfffffffcfffffffffbg233/bg11/bffbffbffffffffa",
  "g11/eg14/bfaaffbfffffffbbffbfbbg10/bfffbg13/bfffffffffeg31/bg15/efbfffeg11/eg13/bfffeg",
  "13/ag23/aag10/e2ffffaffffffbffffefffefeeff6fffffffefffefbag10/bg12/3g544/afffbg14/3fff",
  "fabg28/efffefag29/3fffaffffffff7g41/bg20/bg19/bbffffffff7g14/bg11/affef4fff2ffffffffeg",
  "16/8fffbffbff6fdg18/affafbeffff8fffaf9fff3g121/8fffbfffffffcffffff7g11/2ffeg14/1ffefff",
  "ffffafffag13/bbg14/effffffff0ffeg116/affeffffffffbffbg11/eg19/cfffffcdffeffffffffag10/",
  "dg45/efeeg41/eg16/efffeg19/"]

/-- Packed bitset 22 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask22 : Nat := sunMask% [
  "g10/eg41/efefffffeeffeffefffefbg20/eg18/df9g17/dfffdf3g29/9ffbdfffff7f1ff35g16/3g342/e",
  "g11/eg11/eg41/eg17/eg17/efffffeg19/efffeffffeg23/effeff7g14/efffeg11/efffffff7fff7g239",
  "/efcfffeg13/cfffffffffefffffefffffffefff6ffff77g17/efffffffdg220/eg12/3ffeffffffeeefff",
  "ef2ffeg19/efffeeebg17/afffeffffff7fffaffffffff7g11/bg23/3fffffbfff7g16/bg44/bg11/affef",
  "f9ffeefffffffefffeg17/dffffeeffffeeg13/9ffbffcffffefffeeffffeg121/efffbfffffffeffff6ff",
  "fffffefffffaffeffffff7g10/eeffffffefffbffffff6fffffffbg14/e4fffffffaffeg116/9g46/effff",
  "fedg11/9fffffag52/eefffcg41/eg12/eg23/"]

/-- Packed bitset 23 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask23 : Nat := sunMask% [
  "g10/eag25/effeaffffefffffffeaffebfeffeeeefffeg18/bfffebffffffbbg11/df9f977ff7ffffdffbf",
  "fbfdg12/77ff77fffffffdfffbffffff75fdf5g22/7fffffff75fff5g435/7fefff777g11/7fefffefeffe",
  "ffffffff6f766fffffffeffeffef7f7g13/eg15/efffffff7fff7g223/6f7e6g11/6eefffeg13/6f7e7fff",
  "ffeefffeefff77f66fff6g11/eg10/eeffffff77fffffffffafffff0g12/effffeg11/4g11/afffffeffff",
  "f87ffff6g30/7ffff2g108/affffbf7f77673f76ffffff2affffefff76fffffeg13/ebffaefbf7a3eg11/a",
  "g11/3fff23g19/bfbbbfffffffff7b3fffbffffff7ffbff7777ff77fffbfffffffffbf73bg37/bfffbffff",
  "fffaf1affff3eefffffffefffefff7g12/eefff1feeff9eeg18/acfbffffffff7fffeg121/bff1fff9ffad",
  "fff3fefff5fffefbfffef76ff9fd67fffffffffbfcfffffffff73eeffbf4ffffffebf9g13/5ffffffbfffe",
  "6fff5fff1fffff9fffffff5ffbffbfff7f7fff5fdfff7f7fffff9fff9f9fffdfdff73g10/bbfdg21/5fdff",
  "fffffff9f9b9g19/eg29/dfdg14/bafbg29/dfefffbfeebfbfffffdffeefffcg31/bffffeffffdg30/b9fd",
  "fd"]

/-- Packed bitset 24 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask24 : Nat := sunMask% [
  "g10/eg30/bffffefffffffeaffefffffeeeefffeg23/bg21/9ff77ff7ffffdffbffbfdg36/7ffffdg22/7f",
  "ffffff7ffff5g437/efff77g12/7g22/eefffffffeffeffffff7g13/eg15/efffffff7fff7g657/bg17/bf",
  "ffffffffbg13/bg63/bf3affff3eefffffffeg20/eefff1fefff9eg19/aefbg134/bff9g11/3fffff5fffe",
  "fbg11/dg11/bg12/bfeg11/ebf9g24/eg116/bffbg68/ag31/dfefffbffeffbfffffdffeeg40/eg40/d"]

/-- Packed bitset 25 in the quad geo1r08pos x certificate. -/
noncomputable def certificateQuadGeo1R08PosXMask25 : Nat := sunMask% [
  "g10/eg26/effeaffffefffffffeaffebffffeeeefffeg22/ebg19/dg21/dg12/77ff77fffffffdfffbffff",
  "ff7ffff7g22/7g450/effff7g14/efffeffffeg11/effffffffeffeffffff7g13/eg15/efffffff7fff7g5",
  "40/effffbf7ff7ff3ff6ffffffaeffffeffff6fffffeg13/ebffaeffffa3g24/7fff2g20/bffbg23/7ffbf",
  "f77g61/bfffbfffffffaffafffffeefffffffefffeg28/eeg19/cg14/eg138/efffffffefffffeffefffff",
  "e7g11/dg10/befffff6fffffffbg15/5g10/e6g115/9ffbg68/ag40/eg11/eeg40/eg40/d"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R08PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R08PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R08PosXMask2
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R08PosXMask3
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := certificateQuadGeo1R08PosXMask4
private noncomputable def m7 : Nat := certificateQuadGeo1R08PosXMask5
private noncomputable def m8 : Nat := certificateQuadGeo1R08PosXMask6
private noncomputable def m9 : Nat := (sunMask% ["g2160/"])
private noncomputable def m10 : Nat := (sunMask% ["g2160/"])
private noncomputable def m11 : Nat := certificateQuadGeo1R08PosXMask7
private noncomputable def m12 : Nat := (sunMask% ["g2160/"])
private noncomputable def m13 : Nat := certificateQuadGeo1R08PosXMask8
private noncomputable def m14 : Nat := certificateQuadGeo1R08PosXMask9
private noncomputable def m15 : Nat := certificateQuadGeo1R08PosXMask10
private noncomputable def m16 : Nat := certificateQuadGeo1R08PosXMask11
private noncomputable def m17 : Nat := certificateQuadGeo1R08PosXMask12
private noncomputable def m18 : Nat := (sunMask% ["g2160/"])
private noncomputable def m19 : Nat := (sunMask% ["g2160/"])
private noncomputable def m20 : Nat := certificateQuadGeo1R08PosXMask13
private noncomputable def m20c0 : Nat := certificateQuadGeo1R08PosXMask14
private noncomputable def m21 : Nat := certificateQuadGeo1R08PosXMask15
private noncomputable def m22 : Nat := certificateQuadGeo1R08PosXMask16
private noncomputable def m23 : Nat := certificateQuadGeo1R08PosXMask17
private noncomputable def m24 : Nat := certificateQuadGeo1R08PosXMask18
private noncomputable def m25 : Nat := certificateQuadGeo1R08PosXMask19
private noncomputable def m26 : Nat := (sunMask% ["g2160/"])
private noncomputable def m27 : Nat := certificateQuadGeo1R08PosXMask20
private noncomputable def m28 : Nat := certificateQuadGeo1R08PosXMask21
private noncomputable def m29 : Nat := (sunMask% ["g2160/"])
private noncomputable def m30 : Nat := (sunMask% ["g2160/"])
private noncomputable def m31 : Nat := certificateQuadGeo1R08PosXMask22
private noncomputable def m32 : Nat := certificateQuadGeo1R08PosXMask23
private noncomputable def m33 : Nat := certificateQuadGeo1R08PosXMask24
private noncomputable def m34 : Nat := (sunMask% ["g2160/"])
private noncomputable def m35 : Nat := certificateQuadGeo1R08PosXMask25
private noncomputable def m36 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 22420, 38723, 33674, 21957, 31543, 97313, 5664, 80631, 38790, 38809, 38739, 38774, 17201,
    31514, 76429, 68660, 61044, 32483, 124667, 130521, 5724, 187374, 61156, 38870, 1239, 39110,
    19950, 33534, 47703, 38940, 38953, 50418, 49326, 26070, 38998, 35039, 39834, 39215, 6956,
    6981, 155373, 139249, 404, 39264, 39622, 50980, 50993, 39477, 38985, 173522, 17583, 79143,
    6524, 39513, 23982, 134862, 34511, 59865, 39056, 196811, 33595, 1268, 38972, 6027, 54593,
    62836, 39462, 14220, 113845, 39098, 39126, 22039, 108939, 39397, 39187, 39772, 22608, 34131,
    19974, 39795, 34622, 85847, 1284, 49380, 191265, 103737, 39785, 39849, 39609, 34627, 134283,
    168989, 38917, 39087, 148455, 21624, 130900, 39821, 6325, 19815, 49655, 39146, 25861, 18837,
    51022, 40026, 39872, 96770, 39893, 40426, 95490, 141799, 40467, 34793, 56431, 90576, 7787,
    40266, 77048, 35222, 20614, 98222, 56327, 24308, 78007, 61383, 60581, 40342, 56541, 40373,
    1636, 40037, 92556, 7260, 90914, 87350, 79255, 8333, 79330, 40607, 40188, 109000, 40623,
    56648, 78295, 40207, 40223, 41001, 34955, 7878, 112030, 24629, 69189, 40761, 40778, 41392,
    40800, 173602, 40841, 41977, 102360, 41493, 174884, 41562, 40906, 154637, 26970, 175975,
    42067, 67707, 40412, 60599, 96797, 39957, 57002, 145998, 51575, 40147, 154347, 176692, 126970,
    47325, 40520, 131245, 41635, 40556, 91512, 35768, 1841, 169010, 135310, 124232, 7444, 40656,
    201361, 130573, 91751, 1902, 105688, 92875, 41190, 41203, 42160, 129956, 197922, 41897, 41935,
    3191, 150857, 141291, 41418, 40826, 3204, 51863, 79501, 40848, 41962, 139418, 69334, 66558,
    188940, 191972, 42227, 42048, 60164, 41619, 56588, 134430, 41039, 40243, 51745, 41760, 41157,
    56821, 81330, 96353, 53496, 42133, 41248, 32794, 124761, 71420, 164891, 41916, 2872, 41945,
    8124, 41356, 126171, 41379, 41424, 87714, 41520, 91768, 127440, 82466, 8894, 134530, 145085,
    36282, 71436, 103929, 40131, 121645, 42112, 9214, 162279, 32173, 41289, 42207, 41372, 51921,
    69570, 129623, 135387, 57610, 128195, 198878, 202510, 57701, 219847, 209898, 64578, 110908,
    119281, 203046, 172069, 168605, 190632, 175629, 219387, 42723, 154013, 183886, 157691, 221942,
    186466, 218507, 99394, 120279, 42895, 146402, 42911, 42956, 42998, 43013, 109547, 204637,
    48258, 99624, 43097, 204839, 60259, 217115, 30532, 175021, 88373, 43194, 208545, 43206,
    145524, 205604, 43273, 3928, 112644, 43494, 191540, 151630, 109604, 201559, 209795, 33040,
    43674, 129888, 142636, 43717, 204392, 52135, 43747, 43775, 43823, 170877, 43862, 99826, 43897,
    43914, 88858, 178906, 203230, 157867, 43980, 171335, 43989, 44031, 185357, 44057, 44099,
    44118, 44128, 119108, 156522, 44159, 74762, 158922, 48606, 37184, 219921, 95124, 196567,
    44412, 44421, 44432, 44457, 44479, 176369, 218976, 75168, 177778, 44572, 177806, 44595,
    107556, 78607, 148855, 44649, 44659, 218871, 100334, 48807, 44719, 185650, 44748, 139721,
    100392, 44771, 189277, 85394, 44794, 79764, 218941, 214069, 107793, 44927, 44944, 44975,
    171906, 30584, 113213, 45018, 176590, 84301, 75844, 111081, 45228, 167585, 45257, 120632,
    45301, 121985, 200605, 59219, 211159, 45333, 133834, 45353, 199937, 133899, 52344, 84615,
    139021, 45459, 189480, 16852, 173351, 152744, 129392, 108385, 12969, 211582, 45609, 29478,
    221715, 50797, 205500, 221893, 45696, 152922, 45715, 84820]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [175393, 110125, 149418, 184377, 199617, 38592, 32461, 45860, 45887, 29661, 45951, 185953,
    161089, 101175, 45961]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [17155, 158135, 17125, 5563, 46012, 17096, 17107, 25401, 49205, 49184, 49238, 46275, 32606,
    110173, 33916, 49641, 46218, 50806, 46202, 50853, 46068, 81771, 46241, 19424, 54185, 111236,
    329, 139293, 22569, 33852, 17296, 22101, 51036, 21547, 50821, 134221, 33863, 54049, 51046,
    23823, 50447, 25181, 157455, 18854, 1071, 54213, 185982, 147810, 529, 195794, 51114, 25906,
    49362, 15511, 31603, 49401, 136989, 71813, 49500, 6340, 25584, 25605, 1089, 31711, 87275,
    161550, 55821, 51093, 25945, 46636, 97602, 40090, 34537, 47690, 76872, 47171, 30116, 14064,
    85830, 32645, 178414, 158046, 19903, 72282, 68797, 54835, 20144, 174401, 98120, 103800,
    131758, 18211, 15323, 47520, 51494, 82098, 24821, 47167, 38896, 50921, 67586, 62920, 14374,
    6399, 22460, 49744, 51556, 47722, 91651, 178437, 168887, 129538, 109197, 91332, 56243, 15074,
    148670, 81986, 49865, 47887, 150627, 51829, 73434, 20887, 51478, 41461, 49941, 73844, 131607,
    115327, 188161, 73084, 55094, 164685, 46481, 86993, 54702, 51257, 47263, 49775, 49804, 150418,
    59907, 125479, 86060, 51612, 125013, 124523, 87008, 14763, 102207, 115651, 115677, 41233,
    101595, 51436, 67292, 54933, 51440, 22870, 140418, 141940, 90194, 103348, 153315, 67355,
    20986, 91720, 55065, 159828, 69771, 193095, 55177, 136237, 93408, 122712, 219699, 208478,
    53850, 48363, 194558, 52111, 151563, 212962, 151634, 144399, 55317, 144597, 148548, 74348,
    206776, 212011, 88960, 80936, 50186, 219080, 123683, 183450, 174251, 52233, 52240, 160687,
    44681, 5218, 78643, 48841, 75499, 29021, 124911, 172977, 173043, 139745, 29102, 221166, 12302,
    100651, 180778, 78074, 129290, 52318, 157080, 65416, 23705, 89844, 220349, 182903, 54493,
    52460, 89983, 118084]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [5490]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [45992, 50291, 18699, 49168, 17186, 19600, 134152, 34405, 17422, 95266, 46837, 932, 31072,
    49679, 46419, 46656, 85880, 111216, 13899, 200354, 110194, 2162, 120985, 47673, 46726, 39034,
    46364, 24211, 57205, 137412, 174926, 93038, 209965, 48751, 90432, 48867, 45130]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [5490]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [55384, 49168, 50291, 18699, 17237, 50365, 161533, 19382, 19600, 21913, 932, 180216, 31072,
    52484, 17350, 134152, 95266, 13750, 23934, 25779, 34905, 189732, 120985, 221, 127882, 46364,
    23990, 196631, 113799, 101364, 125955, 91535, 98242, 128485, 22201, 47673, 127481, 121023,
    53075, 156329, 208435, 177009, 211428, 48867, 45130]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [45996, 17165, 46012, 25401, 46047, 31324, 46175, 46090, 5729, 46218, 46070, 46051, 13899,
    38837, 76536, 33852, 23962, 180216, 144093, 50308, 21547, 34405, 17422, 157455, 81771, 19412,
    46371, 758, 46255, 46447, 95266, 487, 46419, 137053, 200354, 46501, 22592, 34010, 46229,
    13634, 108952, 110194, 32653, 18045, 46734, 932, 59646, 39034, 51093, 46364, 24248, 46656,
    46307, 114799, 54642, 34339, 46320, 46837, 46920, 41461, 67355, 47673, 25584, 5821, 38885,
    31072, 53229, 68797, 30132, 35056, 135291, 40529, 125013, 47491, 47510, 47520, 2861, 69304,
    47619, 47130, 102507, 2306, 36323, 47167, 46495, 76872, 91639, 47232, 92807, 150418, 59907,
    46870, 20146, 56243, 97760, 79348, 24007, 162900, 131250, 47866, 47887, 145912, 122942, 2162,
    64097, 87593, 135188, 26882, 47579, 57205, 139943, 115327, 20986, 174926, 93038, 14151, 47690,
    18014, 61131, 174824, 124187, 14985, 92503, 47193, 51257, 135666, 47722, 96271, 47263, 109172,
    155556, 40503, 86060, 32020, 124523, 25301, 46959, 180251, 148670, 29915, 125980, 3067,
    114189, 153288, 1971, 112267, 61967, 2846, 47929, 20887, 141921, 69027, 47561, 47977, 47992,
    137544, 47593, 18305, 137412, 114321, 158791, 82868, 151258, 183960, 3806, 48363, 192574,
    142377, 193622, 109560, 134616, 168626, 112667, 167045, 62577, 195278, 146786, 151758, 83566,
    44035, 161373, 58522, 48698, 146998, 48751, 28815, 183450, 184599, 85378, 117338, 48841, 5323,
    214354, 75608, 48867, 176568, 100651, 45130, 48931, 205455, 221439, 152837, 49008, 59364,
    152990, 49142, 54493, 101147]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [49168, 17125, 17186, 49205, 5563, 49238, 18699, 21615, 32606, 50361, 111236, 49184, 22101,
    110462, 110173, 49743, 19432, 17949, 19600, 49219, 24121, 49641, 49679, 134221, 47171, 185982,
    49500, 72282, 54185, 51036, 25906, 125638, 25945, 22569, 801, 1071, 62920, 49362, 131064,
    6399, 22450, 120846, 50387, 85830, 49408, 6340, 19903, 49564, 174401, 46938, 98120, 102207,
    49612, 73434, 49941, 25605, 34537, 147810, 54049, 49690, 154542, 49401, 188869, 46650, 49744,
    51556, 168887, 141808, 109197, 87022, 14763, 15074, 36008, 73340, 78991, 73844, 82098, 188161,
    159828, 42503, 132827, 209965, 80936, 50186, 219080, 5180, 100407, 23705, 220349, 182942,
    118084]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [5498]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [5498]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [33648, 49168, 76446, 50326, 50291, 32606, 5563, 22569, 610, 39570, 49743, 17949, 134221, 13629,
    19432, 18699, 121238, 25945, 81895, 56104, 50361, 34460, 5840, 35023, 49184, 801, 56042,
    25906, 14374, 34682, 50387, 50339, 31725, 34734, 54049, 66093, 60546, 6399, 136989, 50447,
    50448, 174401, 175752, 98120, 49612, 113917, 150177, 51036, 50374, 34766, 80530, 49690,
    196795, 6572, 113752, 49401, 19999, 168887, 102034, 145419, 49903, 90684, 59837, 49963,
    188161, 154715, 50632, 77517, 186253, 53850, 115265, 151504, 209965, 80936, 50735, 142962,
    141422, 67193, 217016, 22404]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [5490]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [45992, 17165, 49168, 158135, 18699, 46012, 50291, 5563, 17096, 25401, 49184, 76446, 22101,
    46218, 13899, 46068, 19600, 19432, 111232, 32606, 50361, 33852, 53189, 17422, 21547, 17296,
    51106, 180216, 22569, 50447, 134221, 46241, 121238, 54049, 51036, 932, 95266, 81895, 34537,
    15511, 46419, 81771, 18854, 31072, 52842, 66093, 14374, 25945, 34010, 46229, 59632, 22460,
    124984, 50387, 24252, 136989, 196631, 19903, 68797, 46920, 47520, 67353, 47673, 1089, 49690,
    87275, 125638, 51093, 49401, 46364, 31344, 30132, 92807, 174401, 56243, 175752, 49612, 24821,
    47167, 53229, 60686, 6399, 188869, 32653, 51556, 63105, 168887, 40090, 53253, 53452, 34905,
    98120, 63354, 47883, 64097, 51444, 144508, 2861, 120985, 188161, 91720, 174926, 55065, 53644,
    47690, 46481, 18014, 47722, 40448, 59907, 141808, 32020, 125013, 124523, 14763, 15074, 180251,
    53578, 47929, 22870, 140418, 30335, 120002, 47579, 137544, 50522, 137412, 49963, 115842,
    154715, 77517, 22382, 159828, 66678, 132242, 126367, 122712, 208478, 219176, 53850, 194558,
    53075, 156329, 151563, 176719, 167045, 202375, 62581, 132805, 209965, 209536, 205813, 177009,
    80936, 50735, 142962, 52240, 44681, 33138, 53980, 48843, 141422, 12302, 100651, 194955, 45130,
    89844, 220349, 67193, 70580, 54493, 118084, 22404]
private theorem eq13 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (4, 1, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [17107, 49238, 19382, 49164, 49205, 17237, 50326, 34734, 49641, 134152, 33863, 32517, 17350,
    25906, 54185, 139293, 154929, 185982, 195794, 54092, 1076, 188760, 60742, 25605, 54038, 23934,
    49362, 85830, 49500, 49744, 87429, 46938, 87008, 73084, 54502, 92353, 1071, 34682, 113799,
    101364, 6340, 157455, 86993, 67724, 143681, 139352, 102207, 112238, 128485, 41461, 90684,
    82098, 136237, 93408, 54281, 199249, 48363, 129050, 50186, 174251, 220622, 211428, 48867]
private theorem eq14 : m13 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, 3, 7) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [23513, 46047, 154929, 50326, 39570, 34734, 54092, 35023, 5840, 108952, 46656, 56104, 49941,
    46734, 46320, 60546, 137053, 49744, 33697, 50339, 92353, 38885, 54038, 56042, 34766, 200354,
    524, 61131, 113799, 51257, 63128, 56272, 202476, 113917, 90684, 47619, 102507, 93038, 114321,
    48363, 192574, 195987, 126448, 115265, 33473, 173057, 48867, 143223, 152837, 217016]
private theorem eq15 : m13 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, 1, 5) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [17107, 49238, 46047, 49205, 49641, 134152, 25906, 185982, 195794, 46656, 54185, 25584, 487,
    110194, 49500, 6340, 34405, 46734, 25605, 1076, 62920, 47171, 49362, 85830, 49744, 46938,
    73434, 49941, 115327, 73084, 54502, 1071, 39034, 31711, 78164, 200354, 113799, 51257, 109197,
    103800, 102207, 148670, 2162, 87593, 41461, 57205, 103348, 102507, 82098, 42503, 48363,
    192574, 50186, 219080, 160687, 48867, 152833]
private theorem eq16 : m13 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, 3, 5) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [23513, 17107, 46047, 154929, 19382, 49164, 49205, 5534, 50326, 13792, 34734, 134152, 185982,
    39570, 46051, 188760, 195794, 54092, 35023, 49362, 49500, 46656, 60742, 119512, 112238, 73084,
    92353, 1071, 54038, 78164, 33582, 113799, 6340, 67724, 56272, 102207, 113917, 49941, 102507,
    199249, 50186, 58577, 143223, 152833]
private theorem eq17 : m13 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, 1, 7) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 20 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [5490]
private theorem eq18 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (2, -1, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [5498]
private theorem eq19 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (2, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20c0 : List Nat :=
  [33648, 49168, 18699, 158135, 13601, 46218, 134221, 76446, 55644, 55663, 46241, 60443, 17422,
    46229, 13899, 50361, 55733, 55744, 21547, 13629, 46051, 19432, 121238, 55776, 38878, 46447,
    39110, 17535, 33534, 56042, 53229, 101544, 34766, 35023, 67006, 34682, 95266, 166504, 136916,
    150126, 39570, 39696, 56005, 55945, 183316, 111553, 55957, 34272, 81895, 67789, 21991, 34010,
    56125, 171043, 34198, 168456, 14151, 50374, 5840, 76872, 34339, 46307, 66093, 56177, 49690,
    55845, 34016, 34302, 34184, 801, 54642, 51022, 47690, 108952, 127220, 140091, 55499, 161550,
    50387, 191265, 61131, 125766, 56083, 31072, 39397, 61933, 55821, 55904, 56141, 131117, 46734,
    34435, 17561, 17985, 18014, 55884, 55997, 55824, 55903, 155332, 55802, 47167, 60546, 144913,
    56108, 39126, 56195, 26158, 145998, 102034, 39989, 56239, 1455, 56431, 56432, 162484, 1479,
    47315, 40978, 56243, 56271, 72433, 7444, 131250, 68849, 56335, 40362, 87324, 51257, 60599,
    135666, 96797, 63148, 56367, 168846, 92807, 47779, 135790, 40512, 26206, 62132, 40529, 119734,
    56272, 175752, 49576, 154360, 56314, 29915, 63354, 171993, 183796, 63403, 73252, 7972, 82253,
    47059, 56815, 153809, 60616, 41449, 120002, 102479, 82466, 67355, 15460, 36233, 188161, 47673,
    8235, 174824, 56541, 56556, 67707, 96780, 97209, 56989, 56588, 57002, 26259, 56373, 76788,
    34793, 56412, 57029, 41635, 7368, 40623, 169010, 72401, 41001, 20614, 52643, 124464, 51655,
    148670, 122874, 36355, 63421, 56720, 67954, 56746, 59975, 115773, 115927, 18166, 120112,
    105873, 47450, 41731, 79430, 49612, 57114, 1963, 212983, 98740, 150800, 47093, 47579, 137544,
    41520, 180132, 102507, 183810, 183778, 49963, 36323, 168887, 149858, 1841, 15699, 125315,
    81736, 140388, 120059, 36425, 195240, 36445, 72920, 67971, 51745, 113917, 56821, 8529, 56869,
    189759, 57145, 131441, 122952, 102264, 163026, 166653, 49903, 56924, 137371, 124280, 26970,
    60164, 56972, 77517, 3306, 40959, 46809, 21768, 40299, 85906, 63912, 82260, 125423, 36122,
    26781, 57369, 47644, 111405, 202955, 127962, 48102, 215311, 135367, 127978, 221622, 222235,
    57481, 206200, 217293, 57509, 218277, 146146, 57523, 187533, 57573, 57599, 219589, 214263,
    209069, 163260, 94897, 95396, 146235, 190544, 57635, 57674, 163288, 114321, 22228, 42514,
    181244, 10166, 149184, 169371, 64857, 57772, 57836, 122409, 138145, 115265, 33367, 180471,
    48378, 57932, 196033, 36614, 165509, 135900, 142408, 216414, 209261, 207230, 36742, 151504,
    190061, 86856, 3949, 36841, 169563, 176719, 88561, 58032, 151630, 167001, 126568, 167045,
    166221, 144399, 43641, 127574, 217548, 88658, 58121, 58165, 58185, 169694, 141316, 58217,
    220270, 205813, 43989, 202873, 210765, 58287, 86080, 99992, 179748, 176903, 125707, 205832,
    169880, 214537, 171346, 58325, 58357, 156578, 129001, 142883, 58438, 37391, 44291, 58467,
    159182, 37411, 44394, 50735, 58531, 168726, 58591, 62305, 37599, 142962, 154507, 37675, 58634,
    28833, 89208, 176654, 58661, 37820, 120524, 58755, 58796, 147296, 58828, 212500, 173773,
    58848, 58869, 16679, 58901, 16702, 161671, 123905, 177146, 86671, 50766, 216036, 58947,
    194955, 201702, 182685, 187100, 45130, 201717, 12367, 59052, 59071, 193841, 216951, 155259,
    213607, 160839, 38297, 160855, 49002, 201789, 208636, 45278, 59184, 144784, 59219, 192905,
    65359, 67154, 195031, 38484, 76136, 214989, 134034, 59366, 191719, 180946, 147762]
private theorem eq20c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (2, -1, 1) (0, 1, 1)
  c20c0 = m20c0 := by decide +kernel
private noncomputable def c20c450 : List Nat :=
  [49070, 170516, 175488, 68475, 186068, 162690, 76306, 59414, 59427, 217016, 59446, 101122,
    59472, 161089, 22404]
private theorem eq20c450 : m20c0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (2, -1, 1) (0, 1, 1)
  c20c450 = m20 := by decide +kernel
private theorem eq20 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (2, -1, 1) (0, 1, 1) (c20c0
  ++ c20c450) = m20 := (fastChain eq20c0 eq20c450)
private noncomputable def c21 : List Nat :=
  [45996, 46012, 22420, 33674, 38723, 17165, 5563, 50291, 49164, 5581, 49188, 38790, 154929,
    80631, 31514, 13792, 33812, 5724, 60692, 50326, 76429, 180216, 38774, 33697, 78260, 32483,
    130979, 33852, 134189, 113799, 38809, 5664, 187374, 1093, 92353, 38885, 35039, 39622, 52842,
    153252, 196795, 50339, 95230, 34734, 59865, 1284, 15511, 173522, 175517, 17201, 46481, 108939,
    49401, 46364, 53212, 119512, 196631, 19903, 59708, 50585, 63860, 174884, 42077, 54053, 6027,
    90468, 24270, 53281, 19747, 24252, 136989, 50448, 40037, 95490, 125013, 40207, 105688, 41505,
    49655, 54038, 38953, 76561, 46345, 144135, 63105, 63128, 111656, 49564, 79255, 53253, 32032,
    41039, 15074, 59781, 82148, 41689, 122920, 47428, 27379, 41493, 60093, 112072, 93126, 60105,
    22039, 59632, 39087, 47193, 47722, 30132, 59875, 40090, 59907, 26612, 124523, 180251, 19108,
    40698, 67931, 105661, 161171, 140343, 47561, 69334, 118790, 69347, 127440, 50522, 40906,
    188940, 42235, 115842, 96387, 184728, 149300, 211928, 131930, 129623, 128195, 43046, 48258,
    60259, 195987, 53075, 114409, 43337, 219241, 44057, 74592, 174224, 80936, 37311, 182300,
    109767, 187888, 124539, 207547, 139999, 12302, 44982, 188793, 81128, 144685, 126710, 211159,
    188004, 129338, 199937, 60389, 67193, 129513, 62356, 185953]
private theorem eq21 : m20 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (4, -1, 3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [50285, 21531, 13575, 22101, 5534, 17096, 32673, 19382, 32606, 46068, 14374, 13660, 6246, 39834,
    124667, 60668, 34232, 31983, 62906, 49326, 56164, 61361, 112238, 22460, 60742, 126193, 51036,
    39758, 60686, 65926, 60496, 50447, 61237, 1636, 26306, 139352, 41760, 32980, 41619, 212327,
    219845, 194527, 48412, 172949]
private theorem eq22 : m21 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, -1, 7) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 18 20 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [21531, 49646, 13575, 32673, 49245, 13660, 18938, 6246, 31983, 56164, 103373, 31341, 46415,
    62810, 61365, 61237, 150177, 34635, 51172, 31776, 62906, 23934, 60492, 23822, 161803, 79316,
    186695, 15911, 126193, 136846, 32980, 39758, 80530, 6135, 46586, 60496, 50447, 40124, 40147,
    26306, 109000, 70892, 35338, 162989, 54426, 36241, 60533, 153377, 41619, 54146, 212327,
    223052, 192574, 48412, 37663, 172915, 48867]
private theorem eq23 : m21 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, -3, 5) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [50285, 13575, 22101, 32606, 39834, 14374, 34232, 49326, 1268, 39772, 56164, 18837, 32980,
    34635, 31725, 39146, 61228, 79316, 53189, 81771, 51036, 932, 50426, 26070, 60686, 131064,
    39187, 46586, 50447, 1636, 143681, 109000, 53452, 41760, 47619, 3272, 93038, 41619, 194527,
    192574, 60981, 48412, 43980, 218976, 172915, 44944, 48867, 141422, 117476, 117644]
private theorem eq24 : m21 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, -1, 5) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [21531, 49646, 5534, 17096, 32677, 13928, 32606, 14374, 49245, 13660, 33793, 155358, 23743,
    18938, 103373, 60857, 22101, 6246, 34232, 31983, 31776, 60668, 112238, 51172, 62906, 47171,
    60686, 23822, 61365, 161803, 63341, 80312, 79316, 126197, 136846, 51036, 39758, 47703, 94679,
    23644, 50447, 61237, 33408, 67724, 26306, 139352, 202476, 161841, 60742, 54426, 36241, 3272,
    60915, 69459, 116053, 116114, 212327, 192574, 37289, 91988, 203597, 172915, 172949]
private theorem eq25 : m21 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, -3, 7) (0, 1, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [5498]
private theorem eq26 : m20 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (4, -3, 1) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [45996, 46012, 17165, 5581, 13575, 134744, 153575, 55703, 90780, 80631, 13806, 124667, 31514,
    38837, 76536, 180216, 13634, 33852, 19481, 55760, 32483, 150177, 38774, 94679, 50339, 92128,
    96539, 606, 5678, 1239, 35039, 46415, 196795, 61228, 148337, 177188, 173522, 46586, 17201,
    23962, 62810, 46345, 39772, 34217, 34635, 38885, 46495, 80530, 46364, 53281, 24248, 56164,
    33595, 108871, 39098, 31725, 196811, 59708, 35857, 174884, 36241, 42067, 31341, 932, 34460,
    38953, 1284, 60581, 30132, 50585, 125013, 162900, 66147, 63860, 141975, 112187, 41689, 90156,
    66558, 61551, 93038, 96587, 41619, 49655, 38972, 59646, 54127, 92503, 95490, 47232, 96959,
    109172, 40467, 35056, 40575, 40207, 79348, 59747, 180251, 59781, 35338, 63881, 162989, 36410,
    70987, 27383, 61939, 62028, 98331, 15911, 93126, 47619, 42235, 102518, 153377, 34511, 22039,
    39087, 39187, 47193, 47722, 21745, 154306, 61997, 40147, 87350, 59907, 95533, 46870, 40556,
    166611, 40607, 32020, 109000, 97760, 56663, 145010, 124523, 77853, 161151, 35232, 40707,
    105661, 150908, 61462, 51694, 47075, 35449, 57100, 115954, 1971, 112267, 47561, 137412, 35625,
    188940, 104733, 62176, 86260, 203850, 115990, 131928, 82694, 42370, 157602, 64475, 42439,
    187582, 132071, 193474, 43046, 172245, 48258, 194530, 192574, 142377, 62207, 184039, 112567,
    48412, 163588, 219241, 83566, 177715, 48592, 133078, 162026, 218976, 203609, 172915, 200198,
    44905, 75608, 107879, 48867, 103493, 12347, 85452, 38230, 196602, 113459, 196346, 188000,
    199937, 139136, 38559, 49142, 181307]
private theorem eq27 : m20 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (4, -1, 1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private noncomputable def c28 : List Nat :=
  [20, 22420, 38790, 32606, 5563, 50326, 50291, 134189, 39834, 679, 78915, 17289, 38809, 130521,
    5724, 38723, 187374, 175517, 39622, 18837, 76429, 5821, 1268, 49326, 49188, 113845, 34734,
    47703, 18938, 50418, 108939, 81771, 1093, 59865, 46320, 14374, 39146, 49401, 144135, 113799,
    50448, 40037, 49564, 174401, 105688, 41760, 34405, 134862, 92353, 26070, 39034, 6027, 46419,
    52824, 62396, 136989, 125798, 135122, 41039, 40266, 41493, 69334, 157564, 69347, 127440, 3272,
    134530, 120144, 129623, 128195, 195987, 43980, 44057, 80936, 207547, 44944, 79788, 167585,
    67193, 129513]
private theorem eq28 : m27 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, -1, 3) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [5490]
private theorem eq29 : m27 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, -3, 1) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [5490]
private theorem eq30 : m27 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, -1, 1) (0, 1, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22420, 13540, 31242, 32673, 50291, 49646, 38723, 76551, 50326, 76429, 60692, 49188, 154929,
    121222, 31065, 679, 5724, 17289, 33812, 55435, 53368, 49245, 5959, 38809, 23934, 6246, 19847,
    61361, 103373, 92353, 18938, 175517, 24270, 134189, 113845, 39758, 62906, 60492, 108939,
    23822, 115476, 144135, 524, 22006, 119514, 196631, 61237, 50448, 161803, 49564, 26306, 98120,
    186695, 105688, 32980, 51172, 1093, 59679, 153252, 6027, 50934, 76561, 136989, 67019, 63331,
    59875, 40090, 79316, 32036, 41039, 19108, 70892, 130583, 35461, 27176, 54426, 41493, 61584,
    92257, 149663, 212327, 223052, 142420, 114409, 165923, 74592, 187888, 37663, 60819, 67193,
    129513]
private theorem eq31 : m27 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, -3, 3) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [46002, 33674, 13540, 50291, 17165, 49164, 21531, 5581, 32677, 49188, 49646, 21934, 50326,
    31065, 19489, 49245, 85630, 80631, 77931, 13792, 49297, 50339, 5664, 5716, 103373, 60692,
    134237, 60857, 134189, 78260, 180216, 154929, 92353, 32483, 50817, 38809, 23743, 1093, 115518,
    85831, 113799, 30777, 94679, 95230, 39758, 561, 6246, 59679, 101253, 31983, 130987, 52842,
    18938, 62906, 49401, 81915, 136989, 14420, 61365, 61237, 31341, 51172, 54053, 175517, 6135,
    53281, 19747, 19974, 103737, 139912, 34175, 15074, 71552, 23934, 38972, 153252, 22039, 23822,
    46337, 13990, 125396, 196631, 19847, 15542, 54125, 50448, 49564, 40124, 50585, 72667, 82051,
    63860, 71846, 125051, 56526, 54426, 41505, 49655, 34734, 61215, 60492, 25217, 72509, 144135,
    119512, 61184, 95490, 40090, 186410, 40147, 79316, 32036, 110642, 124523, 178164, 41039,
    23939, 70892, 79416, 61462, 186695, 73278, 56797, 27383, 2731, 15911, 41493, 126193, 90238,
    36241, 61584, 32980, 24079, 34777, 59632, 23644, 47722, 30132, 63341, 59875, 26306, 24555,
    61424, 124214, 109000, 103944, 56663, 164846, 59747, 77853, 180251, 150378, 135336, 82148,
    67931, 135856, 161171, 24024, 68977, 8629, 9254, 189732, 98331, 112072, 60105, 64323, 98507,
    60533, 42067, 109421, 60915, 165466, 54146, 149300, 211928, 131928, 204539, 165827, 212327,
    223052, 120190, 193474, 43046, 204578, 206338, 10274, 106604, 32311, 19225, 189030, 171765,
    22530, 53075, 128022, 142420, 114409, 43337, 43630, 36972, 193724, 219241, 99878, 168657,
    58263, 74592, 37289, 182300, 164994, 91988, 187888, 32571, 184207, 96509, 172915, 207547,
    139999, 44982, 70185, 60345, 148904, 178023, 126710, 67151, 196362, 84615, 162641, 141032,
    67193, 164609, 67402]
private theorem eq32 : m20 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (4, -3, 3) (0, 1, 1) c32 =
  m32 := by decide +kernel
private noncomputable def c33 : List Nat :=
  [31500, 22420, 5563, 38723, 13928, 76425, 61769, 5534, 33812, 5597, 38885, 33852, 1284, 155358,
    5680, 13660, 35039, 23758, 47171, 71515, 111656, 47428, 54933, 50905, 171934, 72066, 24252,
    19903, 50447, 33408, 125955, 98242, 145895, 161841, 174884, 110509, 116053, 48258, 192574,
    121117, 12302, 37959, 165122, 144685, 60389]
private theorem eq33 : m32 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, -5, 7) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat := [5498]
private theorem eq34 : m32 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, -7, 5) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [45996, 5563, 38723, 22420, 31242, 33812, 13660, 150177, 38774, 35039, 35857, 38885, 1284, 5959,
    196795, 56164, 47388, 150004, 31514, 62810, 46586, 35338, 47428, 174884, 34635, 80530, 24252,
    167851, 47561, 93126, 47619, 153377, 132071, 48258, 18420, 192574, 129513]
private theorem eq35 : m32 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, -5, 5) (0, 1, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat := [5498]
private theorem eq36 : m32 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (8, -7, 7) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,7,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,5,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,7,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,5,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (4,0,4) (4,3,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,3,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,1,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,3,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,1,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (4,0,4) (4,1,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 17 19 dirs17 dirs19 (4,0,4) (4,3,1) (0,1,1) R08.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done14 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,3,7) (0,1,1) R08.union m13 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,1,5) (0,1,1) R08.union m13 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,3,5) (0,1,1) R08.union m13 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,1,7) (0,1,1) R08.union m13 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done13 : Certified 17 19 dirs17 dirs19 (4,0,4) (4,1,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done1 : Certified 17 19 dirs17 dirs19 (4,0,4) (2,1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done13
private theorem done18 : Certified 17 19 dirs17 dirs19 (4,0,4) (2,-1,-1) (0,1,1) R08.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (4,0,4) (2,1,-1) (0,1,1) R08.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done22 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,-1,7) (0,1,1) R08.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,-3,5) (0,1,1) R08.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,-1,5) (0,1,1) R08.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,-3,7) (0,1,1) R08.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 19 dirs17 dirs19 (4,0,4) (4,-1,3) (0,1,1) R08.union m20 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done26 : Certified 17 19 dirs17 dirs19 (4,0,4) (4,-3,1) (0,1,1) R08.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done28 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,-1,3) (0,1,1) R08.union m27 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,-3,1) (0,1,1) R08.union m27 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,-1,1) (0,1,1) R08.union m27 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,-3,3) (0,1,1) R08.union m27 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done27 : Certified 17 19 dirs17 dirs19 (4,0,4) (4,-1,1) (0,1,1) R08.union m20 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done30 done31
private theorem done33 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,-5,7) (0,1,1) R08.union m32 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,-7,5) (0,1,1) R08.union m32 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,-5,5) (0,1,1) R08.union m32 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (4,0,4) (8,-7,7) (0,1,1) R08.union m32 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done32 : Certified 17 19 dirs17 dirs19 (4,0,4) (4,-3,3) (0,1,1) R08.union m20 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq32 done33 done34
    done35 done36
private theorem done20 : Certified 17 19 dirs17 dirs19 (4,0,4) (2,-1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done26
    done27 done32
private theorem done0 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,0,0) (0,1,1) R08.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done20

theorem complete : Certified 17 19 dirs17 dirs19 (4,0,4) (1,0,0) (0,1,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo1.R08.PosX
