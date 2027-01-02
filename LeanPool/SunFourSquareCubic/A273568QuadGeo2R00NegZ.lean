/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R00Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R00.NegZ
/-- Packed bitset 0 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask0 : Nat := sunMask% [
  "6e63ff6e6627feeaebeeefabffffff6e6f23fffbbb7f7737ffffffee7b23ffffff6f7aa36ffa23efeafb6e",
  "6263fef2237f7333g12/ef6237ffeafb6f7f23ffffff6f6f23ffffff7f7333ffffffef732fffffff6f7e67",
  "7ff3f3effafb6f6263ffffff7f7333fffffff66afff66af7feeaeff66f2bfffffff67f27fffbbbfffb33g1",
  "9/77e27f7fa27ffeefbf66e63f7fb33f77f33g12/767227fefaeb6f7f23ffffff667f2377f3337f733g19/",
  "777f776ff623effaffeefaebe7f22f777333fffffff662ff77f33ffeeaeb6e6f2bffffffeeefaf77733b7f",
  "f3fbffffffe6f32fffffff677a2b67f22befeffb66e26bf7f33bf7733bfffffff662fff7733ffffffff66f",
  "23fffffff66f23f77333ff733bfffffff67323fffffffffaabfffaabffeafffe6a73f6f623ff7b33ffffff",
  "66faffeefffffefafb66fff3g12/77fbf37ffbf3fffffff6fbf3ffffffeffafb67faf7fffeff66faf7e6fa",
  "f377g10/766ffffeefafffeffb767fe7ffffff766faf777fb37f7fb3fffffff67fb3ffffff777fa3f7ffa3",
  "ffeffb776ff7f6ffa3777fb3ffffff7f62ff6ff62fffeaeb6f6f73ffffffef6f337ff33f7f7333ffffffef",
  "7763ffffff6f7a236ff223efeafb6f6263eff3237f7b33ffffff6eeg11/ebff6eef73ffffff6eef337ffbf",
  "37fff33ffffffeefb33ffffff7ffb3bffffffefebfbffffffeefb337ffb33ffffff66e2ff66e227ffeaebf",
  "6ef23ffffff66ef2f7ff3737ff333ffffffe6f323ffffff67fe2367f667effafb66e3f3fff22377f333fff",
  "fffeeeafffffffffefaebe66f23ffffff666f2377733f7f7333ffffffe67723ffffff677aa3fffbbbfffbf",
  "b666263e6f2337773b3ffffff6666ff666af7feeaeb66ef23g10/bb7f7333g24/efffeff7f677efeafbe66",
  "263e6f2237773b3g12/6f7aa7feebeb66ff67ffffff6e6fa3777b7g13/e67b23ffffffeffeffe7fa63efea",
  "fb666a63e7ff2b7f7b3fffffff6f66ff6f6777feeeff6eef77ffffff66ff77777777g12/e67777ffffffff",
  "feff77f777efeeffffffffe6f77f7f777ffffffffeeeffeeefafffffffffefefffffffefefafffffbfffff",
  "bffffffffeg10/effeaffffeaffffffffeeeefeefeeg13/666fffe66227feebeb777f33fffffff6ef23fff",
  "fff7f733fffffffe67363ffffff677a23ffffffffeafb6662f3ffffff777333ffffffe672ffe772f7fefaf",
  "be67f23fffffff77f33f7733bfffbbbffffffe6732bfffffff77a23f7f623effafbe67263f6f223f77f33f",
  "fffff6f67ff666337feefef666f23ffffff6f6f23f7733ffffbbbffffffeefbabffffff677b2367f32befe",
  "bfbffffffeef323f77333g114/6e6aff676afffeeaff666fffffffff667fff777fff7f7fffffffffe67fff",
  "ffffff677eff67faffefeaff6f6affe6feff7f7bg14/7f7bf7fffffbffffbbffffff777fbf7773f37f7777",
  "fffffff77333ffffff77ff7777f333fffbfbf77f7ff7fbf3777f77ffffff6e76ff66622ffeeaeb666f2bff",
  "ffff666f2b77f33b7f733bffffffe67b2bffffff677afb67faabffffff7f737ff6f22f77733bg12/67622f",
  "fefaeb666f2fffffffeeefab777f3b7f73fbffffffe6732bffffff677a2bfff22ffffbfbf6626beef22bff",
  "fbbbffffff"]

/-- Packed bitset 1 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask1 : Nat := sunMask% [
  "7g21/bbg17/b7fff77fffffffffb7fffffff7fffff7ffb73fffbffffff77fffbbbg32/7ff3g18/7f77g10/",
  "73ffffffff6f7fffffffffeffaff6f73f3ffffffff73f3fffffff77g10/eeaffff6f6g24/7g19/77f7ffff",
  "b77ffeeffffffeff7ff3bff7ff3g19/efafbg57/efbfffffffefbfbeffag15/7g11/efefb7ffffbg13/7ff",
  "ff7ff7g11/7ffffffff6fffff6ff6fbefffff77f7fff7f7fffff7fbg26/7f77g13/77773ff77g11/bfbg15",
  "/afbfffafffffffbfefebbffff33g19/efefb6ffff3g12/7ffff3fffff7g11/3ffffffeffffffffeffffff",
  "ff66fffff7g144/7f77g12/7ff77f7ff77fffffffff777bffffff7f7ffffffbebfffeg12/3f7ffb73fffff",
  "f7g14/bffffff73g17/bg28/7g22/b3g13/66g13/bffffff33g12/7ff77f7ff777g10/7bg15/777fffbg46",
  "/7ff7g12/7777ff7ff7f7g11/7g24/77fffff7ffff7f77g224/7f6g11/eeffefeg18/7f7g33/7f7ffeefff",
  "fffffeff7ffff77fffffffffeg64/efffeg19/eeg29/eg67/effeeg22/eg14/bffffff3g16/7g17/37bg10",
  "/7ffff7ffeffag11/7g36/bg70/bfffffbg266/7f7ff7ffffffff7ff7fffffff7g18/7fffffffff7f7ff7f",
  "fffff7e7g10/eefff7f6f6g22/77g11/7g17/efffffffff7ffff7f77g49/777f7f7f77g11/3g17/e7ffffb",
  "ffffffffeef67g13/"]

/-- Packed bitset 2 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask2 : Nat := sunMask% [
  "g22/bg19/7g23/7fffff7g101/eg11/efffffeg24/7g13/bffffefeg44/7g12/eg102/efffffffffefffff",
  "ffeg167/7g29/eg17/eg32/7g56/efffffffffeg187/7g41/bg23/bg92/66g13/bg20/7ff7ff7ff7g386/7",
  "f6g15/efeg59/efffffffffefffffff7g10/eg88/eg101/eeg22/eg56/7g17/7ffeg14/7g36/bg70/bffff",
  "fbg266/7g13/7g10/7g18/7fffffffff7f7fffffffff7f7g15/7f7g24/7g40/7ffffff7g56/7ff7g47/7g1",
  "4/"]

/-- Packed bitset 3 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask3 : Nat := sunMask% [
  "7g65/7fffff7g101/6f7fffffffffeffeffeg24/77g10/eefffffefeg44/77f7fffff7fffefffffffeff7f",
  "f7ffffff7g127/efeg21/7g19/7ffffffff6ffffffffeffeg12/7f7g37/7g51/efffffeg39/effff7ffff7",
  "g12/7g22/7ffffffeffffffffeffffffffeg167/7fff7g15/7f7g17/effffeg12/7f7fff7g116/eg129/7g",
  "12/7777g19/7g31/7ffff7g336/eg68/eg118/eg26/eg38/7g17/77g11/7ffff7fffffeg11/7g394/7g10/",
  "7g28/7ffff7ffffff7f7g55/7g85/777f7g16/7g17/e7g17/7g13/"]

/-- Packed bitset 4 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask4 : Nat := sunMask% [
  "g42/7ffff7g18/7fffff7g55/7g21/7g23/6f7fffffffffefffffeg13/7g10/77g10/eeaffff6f6g24/7g1",
  "9/77f7ffffb7fffeg17/7ff7g19/efbg74/effag27/efeff7g18/7g19/7ffffffff6fffffeffeffeg12/7f",
  "7fffff7g45/77777fff7g11/bg17/ag15/effbffffff7g19/efeff6ffff7g17/7fffff7g11/7ffffffefff",
  "fffffeffffffffeg154/7g12/7g20/7g38/7ffbffffffff7g14/bffffff77g46/7g22/b3g13/eeg13/bg52",
  "5/eg68/eg19/eeg29/eg94/eg14/bg41/37g11/7ffff7ffeg14/7g36/bg70/bfffffbg266/7g13/7ff7fff",
  "ffff7g28/7f7ff7ffffff7f7g15/7f7f7g22/77g11/7g32/7f7g50/777f7f7ff7g11/3g35/77g13/"]

/-- Packed bitset 5 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask5 : Nat := sunMask% [
  "g138/efeg12/bg11/bffffffffeg11/efffffefeg22/77bfffffffffeeaefff6f2g22/b77g19/77f2ff7fb",
  "7fffeg17/7ff7g21/effeg11/eg44/eg14/effeg159/7777ffff37fffffffff733g16/aefffffffffeffff",
  "effag26/efeff7ffff7g13/7fff7fffff7g11/7g13/7fefffffffffeg133/7g19/7g21/bg11/7f7g27/7f7",
  "g18/6g14/bffefef77ffffffefefff7fffff7fff77g22/3g28/bffffffff66f7g10/eaeg13/efefff7ff7f",
  "f7ff777fffffffff33fffffff6fff2f6ff66fffffffe6e7f7fffffffffbg239/bff7g11/efffff7f7g17/7",
  "bffffffffefffffe7faffefefff7f7g21/eg12/eeeffefefffffffffefffff7ff7f7g30/7fffffffefffff",
  "ffffeeffff7f7g10/eg28/eg35/efffeg14/effffeeg29/eg52/efffeg13/eeg22/eg14/eg29/bg11/33g1",
  "1/7ffff76feg14/eag35/bg14/7f77ffffbg11/bg14/77f37g16/bbffffbg116/7f7bg10/eaff6f6ffffff",
  "fffefffff7f7fff7g13/7fffffffff6f7fff6ffeffffefffffffffeefeff7f7bg44/7ffff77fff7fffffff",
  "ff7f77g25/77f7fffffff7f7ff7ffffff6e7g10/eefff6f6fefffffffefefff7fffff7ff7g26/efffeffff",
  "fff7f7ffffeffeg28/bffff7f2fffffffefefff777f7f7g13/73g27/e676ffefaag13/"]

/-- Packed bitset 6 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask6 : Nat := sunMask% [
  "g165/bffffffffeg11/efffffeg24/7g13/bffffefeg44/7ffbfffffffffeg57/eg44/eg185/7g29/eg50/",
  "7g56/efffffffffeg187/7g65/bg92/66g28/efffff7ff7ff7ff7g404/efeg18/7g40/eg17/7g10/eg28/e",
  "g54/eg88/efffeg13/eeg22/eg56/7g17/7ffeg51/bg76/bg116/7f7g12/bff6g11/efffff7f7g17/7ffff",
  "fffff7f7fff6ffeffffeg15/7f7bg44/7fffff7g13/7g29/7fffffffff7f7fffffffff7e7g15/7f6g24/7g",
  "40/7g51/eg11/7g43/7g21/"]

/-- Packed bitset 7 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask7 : Nat := sunMask% [
  "g153/bg11/bffffffffeg17/eg24/7g13/bffffef6g22/bg21/7ff3ff7ff7g24/7g24/eg56/eg197/7g17/",
  "eeg49/7ffff7g13/7fff7g17/7g13/7feg163/7g21/bg62/eg14/bffefeg11/eg37/bg37/76f7g35/7g17/",
  "3bg26/6eff7fffffffffbg239/bg57/7g52/eg17/7ffff7g54/7g12/eg28/eg35/efffeg14/eg107/eg79/",
  "73g11/7ffff77g53/bg14/7f77ffffbg11/bg15/7f77g22/bg116/7ffbg11/bff6g11/efffff7fffff7g23",
  "/7fffff6g23/7ffbg49/7g16/77g25/7g15/7ffffff6eg16/efefffffffffefefff7g35/eg143/"]

/-- Packed bitset 8 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask8 : Nat := sunMask% [
  "g174/eg17/eg24/7g13/bffffef6g24/7g19/7ff3ffffb7g24/7g24/eg11/eg222/7f77ffff7g11/bbg16/",
  "ag50/7ffff7g13/7fff7fffff7g11/7g15/efffffffffeg153/7g63/7g20/7g14/bffffff7g19/7fff77g2",
  "2/3g28/bffffffffeeg13/bg14/efeg25/bg40/bg441/eg28/eg35/efffeg122/eg22/eg56/33g11/7ffff",
  "7g54/bg76/bg116/7g29/efffff7g35/6g23/7g47/7ffff77g16/7g36/7ffff7ffffff7eg16/7fefeg22/7",
  "g30/efffffff7g53/efffff77ff7g16/3g27/ee76g19/"]

/-- Packed bitset 9 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask9 : Nat := sunMask% [
  "g138/efeg12/bg11/bffffffffeg17/eg24/7fbg11/bffffef6g22/bg21/7ff3ffffbg25/7g24/eg236/7f",
  "ffff3g11/33g16/ag50/7ffff7g13/7fff7g17/7g15/efffffffffeg133/7g19/7g21/bg13/7g27/7g35/b",
  "g54/bg37/66f7g28/effffff7ff7ff7g12/bg40/bg441/eg28/eg35/efffeg122/eg67/bg11/33g11/7fff",
  "f7g77/bg29/bg23/bg116/7g17/6fefffffffffefffff7fffff7g29/6g23/7g47/7ffff77g15/77g25/7g1",
  "0/7ffff7ffffff6eg16/6feg21/7ff7g26/eg11/7g131/"]

/-- Packed bitset 10 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask10 : Nat := sunMask% [
  "6efffffffff7fffffbefeffbg17/bg17/3ffffff7fffff7fffffefeffffffffbfefffbg18/efffbg47/bff",
  "fffff6fff7f7fffffefffffeg11/7fff3ffffffff6effff6fff7ffffffffefeg47/7fffff3fffeeffffffe",
  "bf7ff3bfffff3g13/effbffefeffffffbg53/bfffffffefffffeffeffffffbg13/77fffffefefbfffffbg1",
  "2/77fffbg13/7f7ffffffff6ffffffffefbefffffeffbfff7f7fbfffbfbfffffff7effff7g12/efb3g13/7",
  "f773g15/bfbg15/ebbffeafffffffbf6ff3bffff33g12/eefffffefafb7ffff3g12/7ffff3g24/efffff6f",
  "feffffffffeffbg20/76effffeffffffefff7ffff7g12/77fff3g17/bffffff7g56/aebfffffbg12/7ff77",
  "g16/77bg12/effffbeffaffefffefeff73f7ffbfbffffff7g14/bff7ffff3g17/3g15/b3bg10/7g23/3bff",
  "ff7fffffffeeeg13/efffffabg34/bg22/bg12/bbfffbbbg21/bfbfffffbg12/77g17/7g25/bfffffffff7",
  "ffff7ffbfbg331/effffeeffbg11/eg47/eg19/eefeg21/6ffe7feffeg49/6fff6g10/eg14/7fff77fffff",
  "fefffffeffff7fffafbg39/33g11/7ffffe3bfffeg11/63g23/bg11/bg71/bffffbg230/7ffff7g43/7fff",
  "7ffffff7g10/bfffbg13/bfffff7ffffff7effff7efffffefbebffefeg32/7fb3bg12/7ffefbg37/7ffbg2",
  "5/77ff7bg15/3fbffffffefffeffff63ffffbffffffffeef67g13/"]

/-- Packed bitset 11 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask11 : Nat := sunMask% [
  "6g17/efeg51/7g18/eg82/6fffff7fffffefffffeg24/7g18/efeg47/7fffff7fffeg10/7ff7ffffff7g12",
  "1/7fffffefeg41/7g17/effefffffeffffff7f7g34/eff7g13/7f777g33/efffffefffffffffeg23/effff",
  "feffff7ffff7g12/7g29/efffff6ffeffffffffeg23/7ffffffeg10/7ffff7g12/77fff7g24/7g56/eeg19",
  "/7fff7g17/7g22/eg12/7f7g11/7g17/7ffff7g84/eeg14/eg127/77g53/7ffff7g336/efffffeg14/eg47",
  "/eg19/eeg23/eg73/eg26/eg10/7g45/77g11/7g10/eg11/77g445/7g57/7g56/7g28/77ff7g16/7g17/67",
  "g13/eeff7g13/"]

/-- Packed bitset 12 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask12 : Nat := sunMask% [
  "g118/bg47/bfffffff6fff7f7fffffefffffeg15/3ffffffff7fffff6fff7ffffffffefeg47/7fffff7fff",
  "eefffffffff7ff3bfffff3g13/efffffefeg68/efffffeffeg21/7fffffefefbfffffbg13/7g19/7ffffff",
  "ff6ffffffffefbefffffeffffff7f7fffffffbg26/efb3g13/7f773g17/bg15/efbfffefffffffbfeffbbf",
  "fff33g23/b7ffff3g12/7ffff3g24/efffff6ffeffffffffeg146/aeg19/7ff77g17/7bg21/eg12/3f7ffb",
  "fbffffff7g14/bff7ffff3g17/bg15/bbbg34/bbg12/eeg14/eg41/bg22/bg459/efffffeffbg11/eg47/e",
  "g19/eeg23/effeffeg52/efffeg10/eg26/eg10/7fffag41/33g11/7g10/eg11/63g35/bg76/bg283/7g17",
  "/bg23/7ffffff7efffffefffffeffefffefeg35/7g56/7ffbg25/77ff7g16/3g17/67ffffbffffffffeeff",
  "7g13/"]

/-- Packed bitset 13 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask13 : Nat := sunMask% [
  "eg58/7g114/6fff7f7fffffeg30/6eg67/7g30/7g13/efffffeg76/eg23/77fffffefeg20/7g38/effeg31",
  "/eg34/7f7g35/efffffeg33/eg28/7g29/efffff6ffeg32/7feg11/eg21/77fff7g24/7g56/eeg19/7fff7",
  "g17/7g13/efffffeffeffffffffefffff7g11/7g40/7g66/eeg142/7g59/7g336/effffeeg62/eg19/eg24",
  "/6g58/6fff6g10/eg14/7ffff7ffffffefffffeffffffffeg41/7g12/7ffffefffffeg458/7fffff7g51/7",
  "g13/7g42/7g28/77ff7g16/7g17/6g14/eg17/"]

/-- Packed bitset 14 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask14 : Nat := sunMask% [
  "g166/bfffffff6fff7f7g23/7fff3ffffffff6fffffeg62/7fffff7g17/7bfffff3g13/effbffeg76/efff",
  "ffffffbg14/7fffffefeg25/bg13/7f7ffffffff6ffffffffefbg15/7fbfffbg15/7g29/7f7fbg33/ebbg1",
  "3/eff3bffffbbg21/bfbg18/7g29/efffff6ffeg155/aeg19/7ff7g19/bg12/effffbg12/eff73f7g11/7g",
  "14/bg25/3g15/bbbg34/bbg12/eg57/bg35/bbffffbbg439/effffeeffbg59/eg19/eeg23/effe7feffeg5",
  "3/eg25/7fff77ffffffefffffeffff7fffag41/33g11/7fffff3g16/73g23/bg83/bffffbg332/7effff7e",
  "fffffefbebg37/7ff3bg12/7ffefbg37/7ffbg25/77fffbg15/7fbffffffefffeffff63g13/eeff7g13/"]

/-- Packed bitset 15 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask15 : Nat := sunMask% [
  "g118/3fffffff6fff3fffffff6feg21/efffbfffffff6fff7f7g11/6g11/7fff3ffffffff6fffff6fff7fe",
  "eaeff6ef2bfffffffefff7fffbfbg25/7ff3ffffb3g24/3g12/76f227fefaef6fff3fffffff7efff377fb7",
  "3g25/7ff7f6ff73bffffffeefffbeffaef77f733g13/7f37ffeeeeb7eef6bffffffeeeffff7ff7bg13/7f7",
  "7fffffff67ffef7ff27bffffff66f26ffffffbf7f77ffffffff6fffff7g11/6fff3fffffffefff3f7f373g",
  "13/6f333g10/bffffabbffffffffeb7bfefffffffb33fffffff6g15/b66fff3g12/77fff3g24/efffff6ff",
  "effffffff66fef7eefffbg126/6ff67ffffaefffff77ffffffefffff7ff37g13/effffbg10/3f6ff77ffff",
  "fff6ff26feffbef7fff77ffffff7g14/bff7fff7fffffff7ffff7fffbf3g15/b33ffffff7fff3g22/bfbff",
  "fb3fffffffeeffffeeeaafffefeg14/eeg21/eeffbg13/effeffffffffeeeffffffaebfffbbbg114/77fff",
  "f77fbf7g11/3g12/7ff377g33/77ffffffff7f373fffbfb77f3b3g223/effffeeffafffffffffefeffffff",
  "fefeg22/eg14/efffffbg13/eefeeg20/ef667feffef7ffff7fffffffefff7g18/e7f7f7g24/76f7f7ffff",
  "ff77f777ffffffe6ffffe7f2f7fefafbg36/e6f33bfffffff7ff7ffff63ffffffff6fa6ffefeebf7ff3fff",
  "ffffeffffffeebbffeefeffeefafffffffefeffffffbg26/efffafefffbg13/eefbfffffbg116/6effffef",
  "efffffefffffefffffffff7fffff77g16/e6g16/6g11/efefffeeffff7g34/bffffff7fffff77fff3g13/7",
  "fff3fffffff7ffff7ffffbfffffff7g10/77fff7ffffff6effff6eef2ffefaeb66ef7fffffff7ffffbg18/",
  "e6ff3bffffffefffff6ffabbffffff7fff7ffefaff77f3g14/67e22ffeffef77ff3fffffffeeeffb77ff7b",
  "g12/eff33bfffffff7g17/6e26beefaeg13/"]

/-- Packed bitset 16 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask16 : Nat := sunMask% [
  "g118/bfffffff7fffbg35/bfffffff6fff7f7g11/eg11/7fffbffffffff7fffffefffffeeaefffefeg44/7",
  "ff3ffffb7g24/3g13/efffffefeffeg65/efffffeffeg27/efefbfffffbffffffeffffff7fffbg13/7f7ff",
  "ffffff6ffffffffafbfffffffffbfffffffbfff7g31/bg11/3f7f773g15/bbbg10/bffffafbg11/bg10/b3",
  "g23/b6ffff3g12/7ffff3g24/effffffffeffffffffeg146/aeffffff7g16/7g18/bg10/bg17/effffbg14",
  "/7g14/bg14/7ffff7fffff3g28/3g22/bfffffbbfffffffeeg12/efeg15/eg25/bg40/bbg440/efffffeff",
  "bg11/efffffffeg39/eg19/eeg23/effeffeg94/eg14/afbg39/33bg10/7ffff77g16/eg24/bg11/bg70/b",
  "fffffbg130/eg57/eg18/eg39/bffffff7g10/bg13/7fff7fffffff7fffffffffbg23/7ffffff7efffffef",
  "feffeffef7fefffffffff7g24/7ff7g32/eg26/bfffffff7fffbfffffffefefff77ff7g16/3g29/befeefe",
  "g14/"]

/-- Packed bitset 17 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask17 : Nat := sunMask% [
  "g138/efeg33/eg17/eg24/7fffffefffffeeaeffeef6g12/7fffbfbg25/7ff7ffffbg47/effeg71/eg30/e",
  "eefb7eeffbffffffefeffff7fffbg13/7g10/6fffff7ffafbfffffffffafffffffbg31/eg17/7f3g15/7f3",
  "3g16/ag10/ef7g10/bg25/b7efff3g13/7fff3g33/efffffffffefefffffffbg136/efffff7g16/b7g18/b",
  "g10/3g16/26fffffeg13/7g14/bffffff7fffffff7ffff7fffbf3g28/3g28/bffffffffeeg12/efeg15/eg",
  "21/efffbg13/effeg18/effffbg441/efffffeffag19/eg39/eg19/eeg23/efeeffeg40/eg30/eg31/efff",
  "ffafbg39/33g11/7ffff7g18/ebg21/bbg28/bg59/bg116/7g29/7fffff77g16/e6g16/6g11/efffffeeff",
  "ff7g41/7fffff77fff3g13/7fff7g36/7ffff7ffffff6efffffeefaffeffff6fefffffffff7ffffbg18/e6",
  "fffbg12/effafbffffff7ffffffeg24/eabg11/7fffffffefeffb77ff7bg12/eff3fbg25/ee26g19/"]

/-- Packed bitset 18 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask18 : Nat := sunMask% [
  "g138/6feg25/bfffffff6fff7f7g23/7fffbffffffff6fffff6fff7feeaeg14/efff7g34/7g30/3g13/eff",
  "affefeeg14/eg40/eg20/effffffbg14/7fffffefefbg12/eefffff7fffbg13/7f7ffffffff6ffffffffef",
  "bg17/bfff7g15/7g27/3f7fffbg16/bbg15/efbg13/effffffff33g23/bg18/7ffff3g24/efffff6ffeg19",
  "/bg135/aeg13/efffff7g22/bg12/6ff7g14/efffff7ffff7ffffff7g14/bg14/7g10/3g15/bg37/bfffbb",
  "fffffffeg15/eg15/eg25/bg36/bffffbbg439/effffeeffbg19/eg39/eg19/eeg23/effe7feffeg14/eff",
  "f7g60/7ff777ffffffefffffeffff7fefafbg39/33g11/7g20/efeg113/bg116/eeg70/eg18/eg46/7g10/",
  "bg13/7fff7g17/bg23/7ffffff7effff7effaffefaebg12/7ffffbg19/7ff3bg15/efbg13/efeg21/7ffbg",
  "19/eeeffbf7fffbg15/7fbg30/eefeg14/"]

/-- Packed bitset 19 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask19 : Nat := sunMask% [
  "g138/6feg21/eg11/6fff7f7g23/7g12/6fffff6fff7feeeeg14/efff7g34/7g50/efeeg13/7efff77ffff",
  "7g28/7f6ff7g18/eg43/eeeffff7g17/7g10/6fffff7ffeg63/efffff7g17/6f77g16/eg68/7ffff7g24/e",
  "fffff6ffeg14/eg233/7g29/7ffff7fffff7g24/7fff7g37/eg13/efeg15/eg21/eg17/effeg18/eg121/7",
  "7fffff7fff7g24/7ffff7g33/7g20/77f7f7g223/efffffeg22/efeg37/eg19/eeffeg20/ef667feffeg14",
  "/efff7g18/e7f7g38/77f7f7ffffffe7fffff7f6f7fefeg38/e6f77g11/7g20/effeff7g23/eeg15/efeg3",
  "3/eg23/eeg124/6g29/7g23/e6g16/6g18/effff7g41/7fffff7ffff7g13/7fff7g12/7g23/77fff7fffff",
  "f7efffffeef6ffefeeg38/6ff7g16/eg15/effff77f7g15/7e66ffeffeg13/eeeffff7g16/eff7g50/"]

/-- Packed bitset 20 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask20 : Nat := sunMask% [
  "g114/04a800ffffff08a84cffffff26aa2272bf221ff88f66eeef84a881ffaff201a90000aaf0ffffff22a",
  "bf2ffffff02b90088f888f5f20ff0a400f0a808f2aa66fffffff4bf00ffb000fff18fffffffffa021fffff",
  "2f1a004f0a8f0g13/affaaffffffffbd994ff64c4fcf446fdc4f4fcd4fffffff5fcff44fd4445ff4cf6fee",
  "6fcfcf656feff64fe64f4fc4fcffffffcfefcccfcfccffffffcfccccffffff9599f384aaf0848844ffffff",
  "848a00849f009ff99faeaaafc4f815afaff285ac808488f0fffffffff9008c9f89949f009c888c22f22a89",
  "88890188008888ccffffff4492091090f00ff0cf26a22f8680112faff203f01022a2f2ffffff88af88ffff",
  "ff0090008888c8f0f2ff36f22f30f88d10ffc4g12/10f2441ff08f76f6fff4f0053ffff699f04414f8f4ff",
  "ffffd8f98f9cff8effffffdcf8ccbaffaa9f8f88fffffff88fccffffff9caf8f989f889fff8fbaffaf9c9f",
  "89ffaffb9dafa8d89ff8ffffff988ff8988f8898ff88b88fa8f2f62af2f2f2f2fa22fffe76fffffff6f22f",
  "fff22afff2aff2fa2ffefa2ffffffafbfaaag13/2ff2afeffaff2f222fafaeac9fafc8988b888f8f8ccccf",
  "cffffffbeaabaf8b8b88ff8bg13/afaffa89a8b8afaafeg12/88ffb8c898b88888b822f22a22a2222faf62",
  "919b57ffffff34820280f4020ff08ff2a22f848083afaffaffffff08a0f2ffffff008162c98f8e00918fff",
  "988ag108/26fa3a01880166ee66f18844ffffff0f8af08098100ff88f33bb7f8f8a012faff2c9a8a8f488f",
  "2ffffff008900888ff8009840888888eaffafafa22ff3bb7fa2aa6fffffffafa22fa2b22fbfffbfa2a22fa",
  "6a22fafbfffaba22fe6eeffffffffafa72faaffafb3b33faafaafa9ff8800ff4084ff0088ffccfffffff4f",
  "fc04fff008fff8f66ff6facff892ffffa09ff0000fff0ffffff00ff00afffaa00ff00f8ffc880f289f8988",
  "9ffaaa38088c5ffffffc4cec5ffffff8ff08fa2a3afffffffafaff3afa2afb184f9ffffff919199888f89g",
  "12/50f289089000009f00049844ffffff04960088d8880ff08f22b22f8490412fbff3fffffff0b4f0fffff",
  "f80990f899f88009200889f98f0f608c084f0808c00a2ae66ffffff8f8600fffffffffc8fa2af2f84f401e",
  "faff681a44082c4f8ffffff8085008c8f88f2b622g13/08000048800188844ffffff0c82000090000ff08f",
  "33a22f8480036faff601a0004080f0g12/888faaf1d95188888a0ff208ffffff008800018947g12/22b2f2",
  "ffffff2fa22f8480012feff201af208082f0ffffff15f911888f8800920299999f00f2080f802f0f880000",
  "88c4ffffff0482400290002fffaf22e22f8480012faff223af2244f4f4ffffff408102a88fc800902f8888",
  "880ff328ffffff8aa9a800a966ffffff14a32000b1204ff1ef23a32fc6e567g12/22a3f2ffffff00a1308f",
  "effc01b120a8f9a844fffc0f80f000aaf400a8f4ffffff26a2f20093f00ff0ff2fe2ff8484f12faff201af",
  "f08a88f8ffffff1081f0988ff80490ff8888fa00fff800a02000a82020b864ffffff8caaea11b1310ff8af",
  "a2b22f8fb0212faff281a02020a0f0ffffff00a122ffffff0fb06088a8b8"]

/-- Packed bitset 21 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask21 : Nat := sunMask% [
  "g114/00a800ffffff00a844ffffff26aa2232bf221ff88f66ee6f84a801ffaff201a90000aaf0ffffff22a",
  "bf2ffffff02b90088f888f1f20ff0a000f0a800f2aa66fffffff4bf00ffb000fff18fffffffffa021fffff",
  "2f1a004f0a0f0g13/affaaffffffffb9994ff64c4fcf446fdc4f4fcd4fffffff5fcff44fd4445ff4cf6fe6",
  "6fcfcf656feff64fe64f4fc4f4ffffffcfefcccfcfccffffffcfccccffffff9599f384aaf0848844ffffff",
  "848a00849f009ff99faeaaaf84f815afaff285a8008488f0fffffffff9008c9f89949f009c888c22f22a89",
  "88890188008888ccffffff0492011090f00ff08f22a22f8680112faff203f01022a2f2ffffff88af88ffff",
  "ff0090008888c8f0f2ff32f22f30f80510ff44g12/10f2041ff08f76f6fff4f0053ffff611f00410f0f4ff",
  "ffff98f98f98ff8effffff98f8ccbaffaa9f8f88fffffff88fccffffff9caf8f989f889fff8fbaffaf9c9f",
  "89ffaffb99afa8989ff8ffffff988ff8988f8898ff88b88fa8f2f22af2f2f2f2fa22fffa76fffffff6f22f",
  "fff222fff2aff2f22ff6f22ffffffafbfaaag13/2ff22faffaff2f222fafaea89fabc8988b888f8f8ccccf",
  "cffffffbeaabaf8b8b88ff8bg13/afaffa89a8b8afaafeg12/88ffb88898b88888b822f22a22a2222faf22",
  "119b57ffffff34820200f0020ff08ff2a22f8480032faff2ffffff00a0f2ffffff008122898f8e00910fff",
  "988ag108/22fa3a01880166ee66f18844ffffff0f8af00098100ff88f33bb3f8f8a012faff289a8a8f088f",
  "2ffffff008900888ff8009800888888aaffafafa22fb3bb3fa2aa6fffffffafa22fa2b22fbfffbfa2a22fa",
  "6a22fafbfffa3a22fe6e6ffffffffafa32faaffafb3b33faafaafa9ff8800ff0000ff0088ffccfffffff4f",
  "f000fff008fff8f66ff6facff892ffff201ff0000fff0ffffff00ff00afffaa00ff00f8ffc880f289f8988",
  "9ffaaa38088c5ffffffc4c6c5ffffff8ff08fa2a3afffffffafaff3afa2afb180f1ffffff919191888f89g",
  "12/10f209009000009f00009844ffffff0492008898880ff08f22b22f8490012fbff3fffffff0b0f0fffff",
  "f00910f899f88009200889f98f0f6088084f0808c00a2ae66ffffff8f8600fffffffffc8fa2af2f84f401a",
  "faff681a4008284f0ffffff808500888f88f2b622g13/08000008800108844ffffff0482000090000ff08f",
  "33a22f8480032faff601a0000080f0g12/888faaf1911188888a0ff208ffffff008800018947g12/22b2f2",
  "ffffff2fa22f8480012faff201af200082f0ffffff11f111888f8800920299999f00f2080f802f0f880000",
  "8844ffffff0482000290002fffaf22a22f8480012faff223af2244f4f4ffffff008102a88f8800902f8888",
  "880ff328ffffff8aa9a800a966ffffff14a32000b1200ff1af23a32fc6e567g12/22a3f2ffffff00a1308f",
  "affc01b120a8f9a844fffc0f80f000aaf400a8f4ffffff26a2f20093f00ff0ff2fa2ff8480f12faff201af",
  "f08a88f8ffffff1081f0988ff80090ff8888fa00fff800a02000a82020b864ffffff8caaaa11b1310ff0af",
  "22b22f8fb0212faff201a02020a0f0ffffff00a122ffffff0fb06088a8b8"]

/-- Packed bitset 22 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask22 : Nat := sunMask% [
  "g117/bbfffffffeffaeeffffffafefbaffffffbffbefffefffffffbfffffffefffefffeafaffffffeffffe",
  "ffffffbffffbbffbbbf7f7fff7f7fffeeaeff6ea66g11/afffbbbfff3ag10/777fffffff7ff3ffffbfbg28",
  "/bfeff6efffff77effeefefff6g17/77fff7ffffff6fffff77ffffffefff7ffff6feffffffeffffeg12/eg",
  "14/bffefeafbffeaeeffffffafeffbfffffbffffffafebeg13/afffeffffafag11/eg11/bbfeafef3f2g11",
  "/baffaeaeg11/bffbf3fffff7eff6e3fff7f3g15/3e2g21/bfbfffffffff2f6ffffffffbffeaf72ffe6g13",
  "/7f7f7bfffbffffffff7f7b7ffffffbffffff7fefefffffffeg17/efffeg111/6bffff3ffffffbffffef6g",
  "15/bbffffbbffffbbg36/ag17/eebfbfffbfbbffbfbffefeffeffffffbfeffafffbfbbfffbg20/bffbg31/",
  "abffba76f6aff7f377g18/7fefbffff7f77ff7fffffffff7f3bg26/6eff6fffffffffbfffffaaag108/6ff",
  "efff7fff7eeeefff7eef6ffffff6feffeffffff7fffff7g17/effffff7eefeg18/77ffffefeefeg15/bffe",
  "6eaffffffffafffffb7fbffbfffffeefffff7g10/effffff7g10/bg18/efeffaffffff3fff7eefffbeefff",
  "eg11/e7ffff3ag11/bffffbfffffffbffff63fffbg18/3ffffffafffabafaaffbfbbfffffffeeg10/eg11/",
  "efffffeafbag13/efffeffbfffbffffffbffffbg27/b37aeffbbg16/baffffff2ffbef66fb2fbffbf3g24/",
  "b6g10/37fbf3aefffafff6affff7f7fffeeg17/bag10/efffff2ffff73bg10/7ffff7g13/afffffffff7f3",
  "g13/3f33ffffffffbfb7fffffff3fffbff3f33fbffbbf33f33ffffbffffffff33ff3ff3f3g21/3fbg116/3",
  "bf3bfffffbfafebff63ebffffffffefffff33f33f2fffbf62e33fb7ff3fffffff33ff3f67g22/33fbfffff",
  "fffbfffbfffffffbbffbbg12/bfffbfb3fff3fffffff7ff7ff7fff7g25/7fff7fffffff7fff7fbffbb66ff",
  "fffff3f7aaefffefeffeffffff2feffe7ffff32ffbff2fe3ffb7fff3ffffffabffffeffafaffffff37fff7",
  "ffffff7ff7g116/"]

/-- Packed bitset 23 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask23 : Nat := sunMask% [
  "g129/bg20/bffbffffeg15/eg17/eg38/bfffffb6g22/bag20/7g58/eg243/efffe7fffff7g62/bfffff7b",
  "fff7g18/bg16/7g159/7g19/7g21/bfffffbg56/eg12/bfbffeg23/bfffbg23/bg37/7ff7g35/7g17/3bg2",
  "6/7eff7fffffffffbg239/bfffffbg15/7ffffbg30/7g10/bg41/eg17/7ffff7ag24/bffff67g22/7g60/b",
  "ffbg13/efffeg49/bg29/7ffbeffffb2fbffbf7g36/7ffbf7g52/efffff6ffff73g11/7ffff7g51/bfbg15",
  "/7f77ffffffff3f33ffffbffffffff73ff3ff7f7g23/bg119/3ffffffffbffbff6bfbg14/77f77f2fffbff",
  "3e33fbg11/73ff3f67g22/7ffbg20/bbg23/7fff7fffffff7ff7ffffff7g25/7fff7g11/7ffffff6g17/eg",
  "17/7g35/eg16/7g126/"]

/-- Packed bitset 24 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask24 : Nat := sunMask% [
  "g126/effbfeg26/eg15/efffffffefffffffffeffffeg32/ebeffffb6eg21/bag20/7g56/efffffeg29/eg",
  "36/eg30/efebfffffbeg25/efebeg13/eg57/eg29/efffe7g23/7g44/bfffeffbffe7g18/bfffbg277/eg1",
  "2/bfbfffffffeg22/bg23/bg122/7eff6g126/eg11/eg53/eg149/bg11/efffffeffffeg18/bg29/67g83/",
  "bfbbg17/eg49/bfffbbg24/bffbef7ffb2g71/eg29/efffff2g17/7ffff7g13/ag11/3g25/bfbg27/3f73g",
  "14/3ff3ff7f7g23/bg128/afffffebfbg20/bfffbff3ff3g14/3ff3fe7g25/bffffffffbg11/bfffbbg34/",
  "7g36/7g11/7ffffffeg11/efeg33/efeg21/eg143/"]

/-- Packed bitset 25 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask25 : Nat := sunMask% [
  "g129/bffffffffafeffbffffffbffbefffeg15/eg10/bffffffeg11/bffffbfffffff7g12/eaefffeb6g12",
  "/bfffffffffbeg20/7ff7ffffbg47/effeg56/effffffffeg146/beffffbg17/7ffffffefffe7fffff3g17",
  "/ag33/7feffffffffbffeff7ffff7g13/7fff7g13/7fff7ffffffbffffff7g145/6g17/ef7g21/bbfffffb",
  "g36/bg18/eg14/bffefefffffffffbfeffbffffffbfffbg23/bg37/77f6g28/effffff7g15/7f3bg26/7ef",
  "f7fffffffffbg116/6ffeg17/ef7g42/effffff7feg20/77g229/eg26/eg21/bg13/efffeg49/bffffbg17",
  "/bffffffefffefffffafbffff7g24/b7g10/37fff3g21/eg30/efffff2ffff73g11/7ffff7g13/bg39/bg2",
  "9/bbg13/bfffbffffbg23/bg116/7ffbffffffffbffbff6ffbffffffffeg11/affffff7ffffbg17/67g22/",
  "3ffbg38/bffffff7fff7fffffff7ff7ff7fff7g25/7fff7fffffff7fff7ffffffeg13/eg15/efeffffffff",
  "feg29/effeg140/"]

/-- Packed bitset 26 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask26 : Nat := sunMask% [
  "g126/effbeeffffffafffbeffffffbffbffffeg15/efffffffeffeg18/bffffbfffffffff7g10/ebeff7fb",
  "6eg11/afffffffffbeg20/7g160/efebfbffffeeffffffbffffbg12/afebeg13/ag10/eg33/3g11/baffbf",
  "bg12/bg11/efffe3g68/bfffbf73fff6g42/bg257/effbfffffffffbfbfffffffeffffffbg11/bfffbg23/",
  "bg122/7fff7g126/eg18/7fff6ffffffeffffeg30/effffff7fffeg19/7g230/ag44/bffag17/eg71/baff",
  "ffffbfffefffffag58/7bg11/eg29/efffff2g22/7g13/bfffffffff7f3g25/bfbg26/33f73g13/b3ff3g2",
  "8/bg119/7ffffffffafffffeffbffffffffeg11/bfffbfe3ffbg13/b3ff3fe7g22/b3fbg20/bfffbbg16/b",
  "g17/7g36/7g11/7ffffffeg11/abeg15/affffeg12/affbg14/abffffeffffeg138/"]

/-- Packed bitset 27 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask27 : Nat := sunMask% [
  "g117/bfdffffffebfbeeg26/efffffada9ffaffacdfdecefeffcffffffffbffbg11/e8bfda8ffff7ff5f77",
  "dffe9eff7fb6eg15/bf9g14/af6bfffffaf5bffffffffeg26/bdf97fff7dffdf75ffdfff7fff7g15/dffdg",
  "14/df75ffffffdffffffff7g13/dg14/dffdfffffffffbffefebf9g20/9fb9ffffffafabbfffffbfefeffe",
  "efbffadffffcg20/9ffadf8ffc3fffaffffbbfbfc9affffbg14/bfbbg16/a73g13/7ff7g10/bg33/bffdad",
  "f3ffe6g12/dffffdffffff77f7fffff72fbffffedffdeefdfffdfffffffdfdg14/dffdfeg216/effffcf9d",
  "bbdf9f9f9fffffeg15/9f9g27/9bfeffffeg20/dffcg15/777g37/7f7fffff7g16/effeffffff77fff7g16",
  "/eeg108/affffafffff7effffff7fbg14/9ff9ffffffffbffbfffffff3fffffac9f9f8f5fdfeg19/3fbffb",
  "bg112/bffffcf3fff7fdfff9fbfffeg17/9ffffff77fffffffffbbffffafffff075fffeffffff35g11/3ff",
  "fffbfff8ffffadfbfbbdfffffff3fff7g25/3ffag12/7fffbaff5f5fffffffff5f1fdg25/9bf35ffffedg3",
  "0/7ffb2fff9df53fbg21/ddfdg14/9bdffcffff2bffd7f5ffdfedg32/bf2ffff73ffffff6ffbfffffd7g11",
  "/7f5ffffffffb7fag13/7df75ffffff7bff6g25/33b73fff976ffffffff1bd31f7effeg19/bffff8bfdbg1",
  "4/befab7ffff7g12/bbbffbg14/efefffffffebbffbe7efffffffff37fff3fffffff3bff3bbbfbfffff7ef",
  "fffffafffbfe3fbf7g12/dbfffbffffffa3ff3ffff5f3effff7f3ff32c7fdfeg19/3f3ffffffffafff29ff",
  "ffffafefa9g23/bffffffefff6fffefe7g24/9fbff1ffffffffbff1ffffefeffffcffbbfda9fffdg19/bbf",
  "fbffffffaffbffff9ff9efffffe9bff9effdfcfffffffdf9f9ffffffffdg117/"]

/-- Packed bitset 28 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask28 : Nat := sunMask% [
  "g126/effbeeg26/eg15/effffeffeg47/ebeffffbeeg204/efeg33/afag53/efffbg11/bffbbffffbg64/b",
  "g33/bfffeffbffeg47/eg253/eg12/bfbfffffffeg46/bg143/eg109/eg11/eg53/eg149/bg16/bfffffeg",
  "47/bg25/bfffffffffeffffag44/bffbg17/eg88/bag59/ag11/eg35/ag48/bg25/bg29/bbfbg17/bbg25/",
  "bg23/bfffbg48/effffbefeg14/bg30/afffbfebfbg26/afffbg17/bfeg24/bfbffffffffafffafffffffa",
  "fefabg30/efffeg36/bg16/efeg11/eg35/eg23/eg143/"]

/-- Packed bitset 29 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask29 : Nat := sunMask% [
  "g119/dg10/eeg38/affaffffeeg14/bg28/dg57/bg39/dfdg120/efeffbg30/ag11/efeffefffffag29/bd",
  "fcffebfffffffffbfbg73/bg37/efffffeg43/dfffeg31/dg221/effffcf9dfbffffdf9fffffeg46/bg30/",
  "dg222/affffbffffffeg35/bg17/cffdf9g144/bffffcfffffffdfff9fffffeg36/bffffafffff9g25/bff",
  "fffffffcffffbdfbffbdg37/bffeg36/dg25/dfffdfffffdg42/bfbg41/dffffffffbfffffdfffffdg71/d",
  "g11/bg14/dffdg57/dfdg30/dffdg15/beg51/effffbg17/bg30/afffbfeg29/ag11/efffffffffbeg36/a",
  "fffbbffffffafefa9g30/efffeg31/dffff9g11/bffffefeffffcffbfffadfffdg30/ag11/efffffeffff9",
  "g17/9g126/"]

/-- Packed bitset 30 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask30 : Nat := sunMask% [
  "g126/efffeeg26/eg15/effffeffeg11/bffbg12/bfffbbg14/efefffffeeg80/bffbg120/efeffbg30/af",
  "ag15/effffag29/bffaffeffffbg11/bg69/bg37/efffffeeg46/eeg35/eg216/effffefbffbffbfffbfff",
  "ffeg46/bfeg109/eg141/effffag42/bg17/effffag30/bbg224/affbffbg38/bffeg17/eg45/bfbfffffe",
  "g85/bffffeffffbbg44/bg50/bg25/bffeg25/bfbg20/bg49/bffeg49/efffffefeg22/bffffbbffbg13/a",
  "fffffeg29/ag21/bg49/afefabg30/efffeg33/bffbg16/efeffffeffbfffabg34/ag17/effffbg17/bg12",
  "6/"]

/-- Packed bitset 31 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask31 : Nat := sunMask% [
  "g119/dffffffefffeeg38/bffaeffffefffffdffffffffbffbg16/b8fffffffdffffffedefffffeeg41/bg",
  "38/bdf9fffffdffdffdffdg105/efeffbg30/ag22/adg28/bdf8ffeffffbfffffbfbfdg71/bg36/dedffff",
  "eeg41/edffffefffffdfffffffffdg14/dffffeg216/effffcfddfbffffdf9fffffeg46/bg30/dg227/bg5",
  "9/bfffff9fdfdg21/bfffffbg125/dfffffffffeg36/bffffafffffafdg23/bfffffbfff8ffffedfbffbdg",
  "37/bg20/bffdfdg11/dfdg25/dfffffffffdg42/bfbg40/bdffdfffffbffdffdffdffdg56/dg14/dg11/bg",
  "14/dffdg10/eg48/9g25/bffffdbfdbg14/befeg86/bffbg13/afffbfeg29/ag11/efffffffffbeg48/afe",
  "fa9g30/eg40/bg11/bffffefeffffcffbfffadfffdg30/ag11/efffffeffff9g15/df9g126/"]

/-- Packed bitset 32 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask32 : Nat := sunMask% [
  "g117/bffffffff2ffb6fffffff2fef2bffff3bbffbff6feeffeffbbfffffff6fffff3feffbffffff3ffbfb",
  "ffffff3ffbbbaffaabf7f26ff2e6f7f6ea6ff2fb67fffffff6fff3fff2f3fffbeg10/373fffffff3ff6ff2",
  "ebfbg40/776ffe6f6fff7fffffff7ffff76ff677ffffef6ffe6fefff77ffffffefff6f6ff7g14/efffefff",
  "ffffeffeeg10/bffe6eef3aefa67ffffffaeef6fa6ff73ffffffaeeaefe6fb7fffffffafffefb6fafbffff",
  "fffffb73feffebf7fff7bffbfff3f26fffffffffee2ffbfafffffffff6ff2ff2f3fffffbfff6e6aff6f33f",
  "fffffff3ffbffaeag12/bg22/6ffffffff3fffbf3ffff7g12/7ff677ffffff7ff6ffffffbfffffffbfffff",
  "3g15/bfbg126/7f67ffbf3fff3ff2bffff7g11/bffff23ffffbaff7ff2ffffbfffffffffbffag14/7ff3bf",
  "fffeg13/ebfaffffeeffbbfbfbeffeffffffffbfefbffbfafbbffbbg19/abffbg19/ebfffbfbfbbbabfbbb",
  "6ef2ebf6e2276fef6g14/6ef2be6f677affbbff6f22fa6f3bg13/2ee2ffffffff77f7f7efefef37f3bffff",
  "aag109/66fefff3faf7fffffffffaf7g12/affaffbffbff3ffbg14/ebfffff6feg14/aaffff33fbf3bbfbf",
  "bg216/e2f6effaffafffffffe6feefffffffe7efefffffffafffafafefag13/efffefb3f7ffffffffbfffb",
  "faaefeg20/ef62f26ff2337ff7ffffffffeff33ffffffafffefeefeafa7f7f3g15/6fbffffffb7ffffafff",
  "efffffffaeffbbf2f6fbf3e6f7f2ee23g14/efeg11/aff2ef2ff6f73ffffffff3ff6ff6e6fffffffff7f73",
  "ffeffebf3f7b3g13/aeabfeeeeefbafaeffffffffeefafaafabfffffffbbfbbg13/abffag19/aaefeffffb",
  "ffffffff7ff2effffffff2faf72ffbeg13/a2f2f7fffffffff2afeefff7ffffff23ffag13/37fbb7eaffef",
  "73f3b7bbfbbf6af36fffffff2ffbff2ffbffffffff66ff6fffffffafffaf62f3afa6ff3g13/66f7g11/bbf",
  "eeffef33f3bfaffbg20/bbg10/37ff3ff3fff3ffffff33ff3ff7ff77g12/73fffbg18/77fff7fbffbb66ff",
  "ffffeff722faf7g12/26eff37ff3f3ffffff6ff6ffa6fff3ffffffafffffaafafbffffff37fff3feefff37",
  "f3fffefafbfffffff3f22f76fe6f7bfb7fffffffeeefeb73ff3bffffffe2f22feff3fbffffffe3g16/77f3",
  "fbffffff7ffffbfaebbb"]

/-- Packed bitset 33 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask33 : Nat := sunMask% [
  "g117/bffffffffeffbffffffffaffffbg22/bfffffffeg10/bffffffbffbfbffffffbffffbfffffff7fbff",
  "ffeefffeeaeff6fb6g12/7fffbfbg25/7ff7ffffbg47/eg106/eefbfffa6fffffffag10/bg12/efff7ffff",
  "fffafffeffffafbfffffffffbfbg19/7f2g17/bg17/3g15/7f33g16/ag35/6ffffffffbfffff7ffff7g15/",
  "7f7g24/bg152/6g35/bg30/bg18/bg33/bg14/bffffffffbfbg28/bg37/7ef6fffeeaag24/bfff7f7g13/7",
  "f3bg13/7ff6fffffffff7f7f7fffffffffbg116/77g21/7g49/7g22/77fff7g223/efefffeffag10/effff",
  "ffffeg35/efffeg44/efeafbefffb7g16/3g18/affff7g24/b7g25/6fffffefffffeeg40/73g11/7g16/7g",
  "27/eeefffffffffefaeg13/bffbg26/bfffbg28/bg116/7g11/bg41/ag17/67g22/3g41/3ffffff7fff3g1",
  "3/7fff7g36/77fff7fffffffeg10/beg16/bg23/bffffbffffffafffffeffafbffffffbg14/bg116/"]

/-- Packed bitset 34 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask34 : Nat := sunMask% [
  "g117/bffffffffefffefffffffafffebg14/efffffffbfffffffefffffffeffbffffffbffbfbffffffbfff",
  "fbaffabbf7f7fff7f7ffffeaeff7fb6g12/bfff3fbfffbeg10/77g16/bfbg40/77fffeef7g11/7ffff77ff",
  "7f7ffffef7fff6fffff77g10/7ffff7g41/bffefeefbg12/bfffeffffff3ffffffafefffefff7fffffffaf",
  "fffffffafbg11/7g12/bffbfff3f2eg11/effbfag12/affbf3g15/7f33g61/bfffff3ffff7g24/7ff7ffff",
  "ffbfffffffbg257/ebfafffffffffbfbfbfffeffffffffbffffffffbfbbfffbg23/bg31/abffbb7ff6eff7",
  "f777g22/effff7f7g13/7g16/7fe7fffffffff7f7g128/effefff3fff7fffffffffaf7g15/bfffffbg20/e",
  "ffffff7feg21/7fffffbfbfbg217/bfeeffbffbg10/eg12/eg11/efffffeg17/effbg43/73fafffebg16/b",
  "bffffffbfffefefffefag29/b7g16/affffbg16/eg17/eg11/efffff6fffff3g42/3g25/bfeeg11/affbff",
  "bfffffffbg18/bg148/eff3ffffffffaffbffaffbffffffffeg11/bfffbfe7ffffag17/e7g22/b7fbg42/b",
  "ffffff3g10/7ffffff7g41/7g18/abg34/efffffbffffbffffffafffffeffafbffffffbffffbffffffbg11",
  "9/"]

/-- Packed bitset 35 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask35 : Nat := sunMask% [
  "g126/efff6fffffffefff6g19/eg11/eg42/7fe6ffeeff7f6eeeff6ff6ffffffff6fff7g37/7g49/eff7ff",
  "f7fffffff7ffff77ff7f7g28/7f7ff7g51/eff6fffffffeeff6ff7g17/7ff7fffffffefffeff7feg12/7g2",
  "0/7f67g10/eg15/6ff7ff7f7g15/6f77ffffffff7fffffffeg44/7fffff7ffff7g48/7g359/effeefffeee",
  "g23/eg19/eg17/eg21/eg121/77fffff7g15/7g72/77fff7g222/eefeeffeg14/eg11/eg35/eg19/eeffeg",
  "20/ef66f76ffef7g12/efff7g18/e7f7g17/6fffffffff7ffffefffeg14/6fffff7fff7f6ffeg38/6ff7ff",
  "ffffff7ff6ff7g11/7ff7ffeffeff7g23/eeeeffeffeg11/eg31/efffeg19/eeffeg13/7ff7fffffffff6f",
  "fff6g18/7f7g14/eeg10/67g16/7fffffeeffff77f7ffffffff6fffefffffff7g17/76ffeg19/eg17/67g1",
  "6/eeffef7g41/77fffff7fff7g13/7fff7g12/77g22/77fff7ffffff76ffffffefff76feg39/6g19/effff",
  "ffff77fffffeffff77f7g15/7f66f7effef7fff7g13/77g16/eff7g26/77g22/"]

/-- Packed bitset 36 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask36 : Nat := sunMask% [
  "g117/df9ffffffbg11/bfbffbg18/dfbdb9ffbffbbffffbffbff9ffffffbfbffbg11/99ffdb9fdfffffdbd",
  "ffffbdg15/dbff9fffdfdg14/bdf9fffffbffffffffbffbg26/bdf9ffffffffdffdffdg15/dffffdfffffd",
  "g12/dfdffdffffffdfffffdfdg14/dffdffdg20/bffbbfbffbg12/bfbffbbfbfffffffffbfbg15/bffffbf",
  "fbffbg20/bffbbfbffffbffbbfbffb9bf9fb9bbg10/dfbfb99b9g15/9fffb9g24/dfbff9g30/bffdbdbg17",
  "/dffffdg16/bfbfffff9fffffdffffdffffffdffdffbg11/dg10/bffdff9fffffffbg16/9bdg15/bffffbf",
  "ffffbbffffbddfffdffffffb9dff9bddff9fbfffbbbfff9g109/dfffdfdddfdbffdf9g20/bdbdg18/bfbff",
  "b9g23/bdfffdffdffddddffdg221/bf9fdf9g18/bffffbfffdffffffffbg10/9fffffbdffff9fdfdg14/b9",
  "fffffbfffd99fdfdg217/9fffff9bfbfffbffffbg29/bbg11/bfffffffbff9bdfffffffff9bdfff9bg16/d",
  "fffdf99dbfffdffdg12/bdbff9bbddbfffffffffbfffbd9dfdbfbffbffffffffbdf9ffffffb9bdffbb9ff9",
  "ffffffb9dff9fbffbbffdffdfb9fb9g17/dg19/dffbg14/bdg10/ddffdfdfff9fbbffbg24/bbg11/dbfb9g",
  "12/bfbfffbd9dbbg11/9g18/b9dfffffdfff99fdbfffffbfffffffffdfbfbbg16/bbg10/bfffffdfdfffff",
  "ffffbfffbfdfdfffffffff9ffffffbdffffbffff9bffbffdffbfffffffbffffbbg11/ddg16/bfffff9ffff",
  "bffffffbfffbbddfdffffffffddfdfbg30/bffdb9g14/bfbffffdbdffffffffbfffdffdg26/9ffdf9fffff",
  "dffbffbfffffffdfffdff9dfbfbfffdg20/bg16/d9df9g11/9g13/99df9fddffdff9ffffbfffbfbfffff9f",
  "dbffbbfbffbg11/dbffffbffbffffffffbbfffffbfffffbfffffffbfffbdfffffffff9bdg10/bffff9bdbf"]

/-- Packed bitset 37 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask37 : Nat := sunMask% [
  "g119/dg18/bffffbg26/bffbffffffffbff9ffffffbfbffbg11/bdffdb9fdfffffdfffffffdg15/dbff9ff",
  "fdfdg23/bg11/bg26/bdf9ffffffffdffdffdg15/dffffdfffffdg24/dg22/dg26/bffffffffbg12/bfbff",
  "bffbg11/bg15/bffffbfffffbg20/bfffffbfffffffbffbffbfffdfbffbg12/bfbffbbg47/bg33/bffdbdb",
  "g17/dffffdg18/bfffff9g17/dffdg14/dg222/dfffdfddffdfffdf9g21/dfdg56/dffddddffdg221/bg24",
  "/bffffbfffdg25/bdffff9g25/bfffffbg227/bffbg62/9fdfffffffffdfdg27/dbfbffffffdg13/dbg27/",
  "bfbffbg18/bdbdg16/dff9ffffbbffdffdffdffdg80/bffbg24/bbg11/dbff9g90/bg17/bbg28/bfffbg13",
  "/bg12/bfffffbffbg13/bfffffbg47/bfffbfdffdg44/bfffb9g16/bfffffbg43/9ffff9ffffffffbffbff",
  "fffffdfffdffbffffbfffdg20/bg32/9g13/dbdf9ffffffff9ffffbfffbg108/"]

/-- Packed bitset 38 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask38 : Nat := sunMask% [
  "g119/dg18/bffffbg26/bffbg11/dffffffbfbffbg16/b9fdfffffdffffffbdg15/dbff9g29/bg38/bffdf",
  "fffffffdffdffdg20/dg86/bffbg12/bfbffbg14/bg15/bffffbg29/bffbg13/bfffdg17/bfbg51/bg36/d",
  "fdg48/dfffffdffffdfffffffffdg14/dg10/bffdffdg53/bffffffddfffdffffffbdg11/bfffbfbfff9g1",
  "15/ddffffffdf9g311/bg29/bg29/bfffff9fdfdg21/bfffff9fffdg217/dfffffbbfbg38/bg12/bffffff",
  "fbffdfdfffffffffdbdg27/dfffffffffdg13/dg43/dfdfffffffdfdg15/9fffdfffffbffdffdffdffdg56",
  "/dg14/dfffffffbfffbg37/dbff9g14/bg51/d9ffbg67/bg17/bg12/bfffffbffbg13/bg17/dg35/bfffbb",
  "dffdffffffffdffdfbg30/bfffb9g16/bg49/9g24/dfffdffbffffffffdg53/9g13/dbdf9g17/bg108/"]

/-- Packed bitset 39 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask39 : Nat := sunMask% [
  "g138/bg43/bfffffffffbg17/bfffbffdfffffdbdffffbdg15/dbff9fffdfdg32/bg29/bg14/dg18/dffff",
  "dfffffdg30/dg16/dfffffdg20/bfffffbffbg12/bfbfffbfbg27/bffffbg26/bfffffbffffbfffffbffbd",
  "ff9fbg15/bfbffb9g47/bg33/bffdbdbg17/dffffdg42/dffdg14/dg616/9g25/bfffdf9fffdg217/dffff",
  "fbbfbfffbffffbg65/9bffff9bg22/9fdbffffffdg12/bdfffdbbffbg34/dfdffffffb9fdg14/b9fffdfbf",
  "ffffffffdfb9fb9g67/dfffffffff9fbbffbg24/bbg11/dbfbdg55/9dg29/dfffbbg16/bbg28/bfffbg13/",
  "9ffffffbfffffbffff9bffbg13/bfffffbg11/ddg40/dffdffffffffddfdg52/bfbffffdbdg42/9g16/bff",
  "fffffdffffffbffffbfffdg20/bg32/bg13/9bdf9fddffdff9ffffbfffbfbfffff9fdbffbbfbffbg11/dbf",
  "fffbffbffffffffbbg34/9bg16/9ffbf"]

/-- Packed bitset 40 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask40 : Nat := sunMask% [
  "g138/bfbg33/bg17/bg21/bffdfffffdg23/dfff9g71/dffffffffdffdg18/dffffdg36/dfdg14/dg48/bf",
  "bffbbfbg27/bffffbg26/bffbffbffffbfffffbffbg19/dfbfbfbbbg45/dfbg137/dg57/bfffffdg11/bfd",
  "g10/bfffbfbfff9g146/bfbg25/bg264/9fffdg59/9fffdg21/bfffff9fffdg217/dfffff9bfbg59/bfffb",
  "g10/dbg22/dfffffdg23/dfffffbffbg34/dfffffffffdfdg15/9fffdfbffffffdffdg62/dg10/ddffdfff",
  "ffffbbffbg37/dbffbg66/d9ffbg37/bbg28/bfffbg31/dbffbg31/ddg34/bffffbdffdffffffffddfdg60",
  "/bg43/9ffdg21/dffffffbg62/9g13/dddfdffffffff9ffffbfffbfbfffffbffbg20/dfffffbg32/bg14/d",
  "bg11/bffff9ffbf"]

/-- Packed bitset 41 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask41 : Nat := sunMask% [
  "e6fff6f7f5f7f6cdfeffffffefcdfeeecdfee6f5f6ffffffe6e7feffdff7ffdff7fec5ffeec5feg12/eecd",
  "fef6c5ffeeeff666ff5f77fffff6cfdfffffffefcfdfeecfdg13/66cffff7df5fffff7f6eef5f7fdf5g13/",
  "eeffff76cf5f66ef5ff6ff46fefccef6c4ceffffffffdccefecccef6c4f6fffffff6c4f6g10/57ffd55fff",
  "d55g15/ccdef6c46ff7ce56f6ff46eefccf76f4cfffffffefdfcfeedcce77f5f7ffffff67d4f6f7d7577fd",
  "ff76ed44f6ed45eg13/edccefedccf66d647ffffffe6e44eg12/effcceeecccf66c4feffffff6fc4fef7d7",
  "5f7fff5f6fc46feeeefeg12/eeccce7ef44f77d75ff6ff56f6ef56g14/ccdfffdddff6e4fefffffff6d4f6",
  "f7f757ffdf77fee45ffee47eg13/eccfefeccdff6c676ffffff7fec467ff4ceffffffefccceffffff6fc4f",
  "6ffffff6fc4feffdf577fdf5fefcfcf6fe67eg12/efccceffffff6fc64667ffc667e46677c4deffffffefe",
  "ceeffdddf67c4f6ffffff77d5f7f7d7577fdf576fc45f6fc55eg12/efcccef7c44f67c64677ff57ffffff7",
  "6c4eeffffffefccceeefcce66c4f6ffffff76c4f6f7d75fffdfdfffdddf6ec55eg12/eecdce76cc4f66c64",
  "666ff4766e44776c4cfffffffefcccfefcecf66f4f7fffffff6c4f7ffd7577fdf5f6ee66f6ec47g13/eecc",
  "cfffc44f66cfc767fff7ffffff77ccdfffffffefccffefcfdf67ccf7ffffff67cef7ffffd77fdfd7ffffff",
  "efdcdg13/efccdf77ccdfffffffefff466ff46f7fc6eeffffffefccceeffccf7fccf6ffffff6fcef6ffd75",
  "77fdf576fc44f6fc45eg12/efccde7fc4cf6fc646f7ff7777f5f7f7g13/dfffffdff7ff5f7fffffffff7f7",
  "g15/57f7ff57g19/77f77ff7f7776fff666feee676eeeeg12/eeeeee66eeffffffff67eef7f7ff777fff77",
  "eeeeefffff7g13/effeee76feeg13/6fe55e76c4deg12/eefede67c5f6ffffff66e6fff7d7d77fdf577ec6",
  "5f7fff7g13/effcde7ed4ff66c65666ff6666ef56g18/efccceffddffffffff66c4f7f7d7577fdf57feee6",
  "f7ff7g14/eecdce76c44f76c646ffffff6ef44676d4ceffffffefdfceeedcfe77d5f7ffffff66f4f6f7d75",
  "fffdfdffff44f6ed45eg14/dddf77d44ff6d64667ff6e66f44676d4deffffffefdcceeedccf66d4f6fffff",
  "f66d4f6f7d757ffffff6ed55f6edf5eg12/eedccef6f44feffeceffffffefefdefeccceffffffefeeeeeec",
  "fceeefdfeffffffffddffffdfffffdfdfeecccfeeeeg14/eeeefefecfdffefefe67ff566eff5676fffefff",
  "fffeffffeeefffe66fffeffffff66fff6f7ff577fff576eff5f6eff7eg12/efffde76ff7f6fff56g108/6f",
  "ffe666ecc677d5dfffffffffdddffefcce6fc4f6ffffff66c4f6f7f7f77fdfd76ed4cf6ec4deg13/eccce7",
  "7c4cfffffff76ff4e7eef4e76d4ceffffffffdddffedccefeccfeffffff76c4fef7df5f7fdf5ffec46ffec",
  "45eg13/eccfef6c44f76c64e66fff676e44676c6ceffffffeffccefffffff6c4f7ffffffeeccfef7d7d7ff",
  "df57ffffff6ec45eg12/eeccceffffff66cf46"]

/-- Packed bitset 42 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask42 : Nat := sunMask% [
  "e6fff7f7ffffffdg15/eecg15/efeffffffff7g12/eg41/77g22/efcg15/efcffff7df5fffffff6fff7f7g",
  "29/7fffdffefff7feffffffdfdg14/eceeg15/cdf7g10/57ffdd7g21/ccfff6dcffffdfffffffffeefffff",
  "effeg13/eedg17/dffff7df7f7fffffffdf7f6g19/dfdffedfef7fffdffffffff7fdg41/dfff7ff7g10/dg",
  "23/dff7fff7f7ffffff6fff7f6eg42/7f7g10/77fffcfffffeg16/cffffedcffffd7ffffffff7ffdfffffd",
  "g44/7fffffefffff6ffeg14/effcffffffff7fffff67ffffffefffffcg17/dg15/7fdff7ffdfff7ffff7ef",
  "ffffeg24/7dfffffdg16/eg16/eeg18/dfffffdfdfffffdg25/efdfdffeg10/77fff7fffffffffdg34/d5f",
  "ffff7ffffffdg27/dddfffddffffffffeg13/dcdg15/cg15/efcfffffffdg16/eg17/effffdcg22/deeg13",
  "/effeeg15/dfffffd75f7fff5f7fdg21/efdfdf7ffcef7ff7fff7ffff77fdg41/7g23/7g20/77ff7g338/e",
  "fdffffdfcg13/eedeg30/dffffc6f7ff7g20/77fe6fffffffe7ffffe7fffffedcdg34/7f7f7d7dfffffffe",
  "fdf7g43/efeffffeeg49/dfffdfffeg19/efffffdg234/dg41/dg42/dffffdffffffff7fffff7feffffffc",
  "cg39/df5fffff7fffdc7ffffeg23/c6g14/6e7g45/7f7ffffff7fffffff6ff6g14/efeeg14/"]

/-- Packed bitset 43 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask43 : Nat := sunMask% [
  "effff7g24/eeeg26/7g12/eg42/7g22/eg35/6fff7f7g40/7g25/effeg29/7fffff7g43/eeg22/eg24/7ff",
  "7f7fffffffff7g44/7g47/7g40/7g12/6fff7g69/eg16/eg75/7fffffefffff6ffeg32/7g13/eg123/eg59",
  "/eg17/77g106/eg31/eg90/eg14/effeg23/77f7fff7f7g23/efffff7g12/7ffff77g67/7g20/7g342/eff",
  "ffffffeg13/eefeg36/6g25/7g11/efffffeffffffffeg50/eg473/7fffff7fffffffffeg41/7fffff7fff",
  "ff7ffffeg39/6g56/7fffffff6ff6g14/efeg15/"]

/-- Packed bitset 44 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask44 : Nat := sunMask% [
  "g138/eg25/dfdfffffff6fff7f7g42/eg23/edfeg33/dd7g21/ddfff7dcg15/efffffeffeg15/dg22/7ff7",
  "fffffffffdf7f6g21/dfffdfeg14/7fdg45/7g37/dff7g12/6fffff7g61/efffffeg16/cfffffdeg23/dg5",
  "0/efffff6ffeg14/effcg230/7g14/dg76/ddffffddffffffffeg13/dddg15/cg25/dg39/ddg22/dg15/ef",
  "ffeg22/75fffffff7fdg21/efffff7ffceffffffff7ffff77fdg65/7g20/77g341/efdffffdfeg13/eedg3",
  "6/c6f7ff7g20/77feffffffffe7ffffe7fffffedcg39/7d7dfffffffefdf7g370/dg84/dffffdffffffff7",
  "fffff7feffffffccg41/5g10/cfffffeg23/ceg14/7e7g45/7f7g17/7g14/efeeg14/"]

/-- Packed bitset 45 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask45 : Nat := sunMask% [
  "effffff7g22/eeeg15/efeg21/eg42/7g22/eg17/efeffff7g10/6fff7f7g29/7g36/eeeeg15/eff7g10/7",
  "fffff7g26/7g17/effffffffeg38/7ff7f7fffffffff7g26/effef7g114/eg49/7f7g11/7fffefffffeg16",
  "/effffefeg68/7fffffefffff6g29/7fffff6g47/7ffff7g12/eg30/7g40/eeg58/effffffeg10/77g55/7",
  "g50/eg47/efeg72/eg14/effeg23/77fffff7g25/effffffffefffffffff7fffff7g43/7g23/7g20/77g34",
  "1/effffffffeg13/eefeg35/e6g25/77feffffffffeg14/eg524/7fffffffeffffffeeg47/7g10/eg23/ee",
  "g14/7g56/7g43/"]

/-- Packed bitset 46 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask46 : Nat := sunMask% [
  "g138/efcg15/efcfffffdfffffffff6fff7f7g29/7g19/dg16/eceeg15/cdf7g10/7fffdf7g21/ccfff7dd",
  "ffffdg10/effffffffeg14/eg18/dffff7df7f7fffffffdf7f6g19/dffffeffef7g12/7g47/7ff7g37/7ff",
  "f7f7ffffffefffff6eg42/7f7g10/77fffefffffeg16/cffffedcg17/dfffffdg44/7fffffefffff6ffeg1",
  "7/cffffffff7g221/77g13/dg41/7ffffffdg43/eg13/dddg15/dg15/efcfffffffdg39/ddg22/deg14/ef",
  "feeg22/75fffff7g25/efdfdffffcfffffffff7fffff7fdg41/7g23/7g20/77g341/efdffffffcg13/eefe",
  "g30/dffffe6g25/77feffffffffe7fffff7fffffffeg35/7f7f7f7g64/eg53/dg23/eg282/dg42/dg13/7f",
  "ffffffeffffffccg41/5fffff7g10/eg23/c6g14/7f7g45/7ffffffff7fffffff7ff7g32/"]

/-- Packed bitset 47 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask47 : Nat := sunMask% [
  "g109/6g28/eecg15/66cfffffdfffffffff6fff7f7g23/77dfff66ef7ff6fffffefffff6cccg14/ececff7",
  "cg10/6cg17/dd5ffffdg16/ccdff7ffffffded7fffffffefecffefeeg14/edeff77fff7ffffffe7d6f7f7d",
  "777ffffffefde4f6ef7g15/efeefffdfff66f64fffffffe6e44g19/eecedfe7cfffffffff6ffcfff7f75ff",
  "fffff6fdceffefeg14/eeccef7ff75f77dffff6fffff6eg23/dfdff7eg10/6d4f7f7f757fffffffffcdffe",
  "fcg16/cg24/cff7ffdg20/6ffff7ffffff6ffcg14/efffff6ffeg14/effcffffffff6g221/77ffff77f557",
  "77fdg21/7fff7g15/7f7ffffff7fff7g21/dddfffd75f77fff7eg13/ccdg15/cfdfefefffffffffeffefff",
  "fffdg13/effcg17/cdfffdfdg13/6ffe6f7fdg15/effecf7g13/eefffff75fffffff6ffeeffffcg14/efee",
  "ff7ff7df6ff64ff7ffff77f5fff7g22/7ffff7fffffffff7f7g15/dfffff7g20/77f77g223/eeffffeeefd",
  "g19/efeecg15/cg18/eeg19/eecdcfffdfdffececfffffff6ef4477fdccg13/eedeff77dff7ffffffeefcf",
  "ff7f7g15/eg22/77f75ff6d64767ffff67f4f776dcg20/efdfffffffff66fef7f7d75fffffff6fdd5f7g17",
  "/eeffcff7ff5feffeg15/ecg15/eecfffeg13/dg15/efdffffeg16/eeeg10/effff67ffff7ffff776g16/e",
  "effffeg16/7fffff7ffffff6g23/efffff77ffff7ffff7g108/7ffffff7fdd7g22/df7ffff7fffffff7f5f",
  "7f7f7f7ffffff7ffdff7ff5g18/df77ffdfffffff76ffff7eef4f76dccg38/7df5g10/c6ffefeg15/efcff",
  "f7d77ff6f65ffffffff7e66f7eefeg20/7efffffffffefeffff7f7g32/eeeeefffffffe6efef"]

/-- Packed bitset 48 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask48 : Nat := sunMask% [
  "g138/efcg23/dfffffffff6fff7f7g25/dg16/effffffddg15/edfffffcg29/df7g21/ccfff7g17/efffff",
  "effeg14/edfff77g17/7df7fffffffffdf7f6g21/efffdg16/7f5g27/7g17/7f77fffffff7g26/dffffff7",
  "ffffffff6fffff6eg28/7eg16/7f757g15/eg16/cg30/dg20/6ffff7g24/efffff6ffeg14/effdg230/7g1",
  "4/dg25/7g15/7g34/ddffffdfffffffffeg15/dg15/cfffeg21/dg34/ddfffdg23/dg15/efffff7g20/75f",
  "ffffff6fffeg19/efefff7g12/7ffff77fdg26/7g38/7g20/77g341/efdffffdfeg14/edfff77dff7g54/7",
  "7ff7fffffffe7ffffe7f5fffedcg20/efdg16/7d75fffffffffdf7g26/7ff7g20/eeg17/dfffeg31/dg23/",
  "eg15/77g64/7g30/7g212/dg13/7fffff7feffffffccg38/7df5g16/eg21/7ff7g14/7e7g27/7eg16/7f7g",
  "32/efeeeg13/"]

/-- Packed bitset 49 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask49 : Nat := sunMask% [
  "g138/efeg33/6fff7f7g23/7g24/6feeg14/efffff7g32/7g50/eg17/effff77fff7g24/efff7f6g65/efe",
  "fffe7eg16/7f77fffffff6fffeffffeg23/7fffffffff6fffff6eg28/7eg16/7f777g15/eg44/7g23/6fff",
  "f7g24/efffff6ffeg14/eg233/7g11/7g28/7g15/7f7ffffff7fff7g28/7ffffffffeg31/efffefeg33/ef",
  "feg141/7fffff7g28/7ffff7g33/7g20/77f7g224/eefffffeeg21/efeg37/eg19/eeefeg20/ef6677fffe",
  "g14/effff77fff7g13/7f7g50/e7fffff7f6f7f6feg39/7f77g11/7g19/eeffeff7g23/eeg15/efefffeg2",
  "9/eg23/eeeg15/6g11/76g22/eg29/6g23/effffff7g154/7ffff7g13/7fff7g12/7g23/77g10/7efffffe",
  "ef6f76feeg38/7ff7g16/eg15/efffff7f7g15/7e66f7effeg20/7eg16/7f7g32/eeefeg13/"]

/-- Packed bitset 50 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask50 : Nat := sunMask% [
  "g138/efcg15/6fcfffffdg13/7f7g29/7g19/dddg14/eceefffcg11/dg17/df5ffffdg16/cdg10/dg16/ef",
  "feg14/edfff7g13/dffff7df7fffffffffdf5f6g21/efffdfffffffdffffffff7g40/7ffffff7ff7g37/7f",
  "ff7f7ffffffefffff7g43/7f7f7f757fffffffffedffefcg16/cg24/dfffffdg32/effdg14/efffff6ffeg",
  "14/effdffffffff7g221/77g13/dg25/7g15/7f7g33/ddg13/eg31/cfffefeg19/dg16/cg17/ddfffffdg2",
  "1/dg18/eg16/effffff75g16/dg24/dffff7fff7fffff7fdg26/7g14/7g23/7g20/77g343/dffffffcg13/",
  "eefeff7ffff7ffffffeffdg44/77ff7ffff7dfe7fffff7f7fffefeg20/eg11/effff7f7f7g39/7g23/eeg1",
  "7/dfffeg13/dg17/dffffeg18/eg74/7ffffff7g30/7g127/dg41/dg42/dfffffdfffffff7g13/dccg39/d",
  "f5g10/eeffffeg24/7g14/7f7g45/7g52/"]

/-- Packed bitset 51 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask51 : Nat := sunMask% [
  "g139/ecg15/e7cfffffdg13/7g27/dffff7ff7g14/efccg14/effcg14/7g20/5g23/dg10/ef7g13/eg17/e",
  "dfff7ffff7ffffffe7dff7f7df77ffffffefdf5f6g25/dfffffff5g49/7fffffffff7g37/7g12/efffff7g",
  "24/dfdfffeg10/7f6f7f7f757g10/dffefeg68/7ffff7g30/7g29/7g221/77g10/7ffdg25/7g15/7f7ffff",
  "ff7fff7g23/dffff7ffffffffeg31/cfdfefeg12/effffffdg16/cg18/dg27/dg18/edg16/efffff7g17/c",
  "g23/7fffff64ff7fffff7f5g26/7g38/7g20/77g343/d577fdfcg13/eedeff7fdff7fffffffffeg51/7f64",
  "767fffff7f5f776dg21/efdfffffffff6ffff7f7g10/7fdf5g26/7ffffeg18/eeg15/eecfffeg53/efeg15",
  "/eg11/76g16/eeffffeg29/6g23/efffff77ffff7g122/ddg23/dg59/dg23/7ffffccg39/df5g11/effffe",
  "g22/d7g15/7f77f7g42/7g47/7ffff"]

/-- Packed bitset 52 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask52 : Nat := sunMask% [
  "g122/cg11/efffefcg15/6fcffff7df7g11/7f7g24/effff66g18/dfdg11/eefeceeeg14/eefeg10/5fffd",
  "f5g21/ccfff7dd7fffdffffeg14/efffffffefffeffeg16/efdffff7df7f7fffff6fdf6f6g19/dfeffeffe",
  "feeffeg56/7df5fffffffffdf7g25/7fff5ff7dfdffefffeg20/eg24/6f6f7ff57ffff77ffeedffefefeg1",
  "4/cffefedcfffff7g18/ceffffffefffeeg20/cffeffffff7fff5fffffff6ffffeg14/cfceffffff6fcfce",
  "eg14/edfffffffefeeffffdg17/ddg12/dfefcedfeg25/dddfffeeg16/efffffffffefefefeeffeeg14/ef",
  "feg36/efffeefeffffeeffff66g12/deffffffffefeeefeffeeg15/ccffffffdfffffdfffeeeg37/eg31/d",
  "g17/ceffffffdg16/eg23/cdg21/deeeffffffeffeefeffeeg15/eefeg10/7fffd7dfeffffeg12/efcedff",
  "ffcfffffffff7g70/7ff7g20/77g10/effff6g26/efeg13/7ffff7ffff77ffff77ffefeg23/ee7fffeg239",
  "/cfffffffefffeeeefefeg28/dffffe7g25/77fe6fffffffe7fffefffffffffeg11/eeg19/eff6f6f7fff7",
  "fffffffff7g27/efeeffffffeg14/effeffffffefeffeg43/eg16/efeffeg11/eg267/dg42/dfffffdffff",
  "fff7g13/decg17/eg16/cffffffdf7fff5fffffeffffeg24/eg62/7ffffffff7g37/77ffff"]

/-- Packed bitset 53 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask53 : Nat := sunMask% [
  "g122/eg15/eg17/efeffff7g14/7f7g29/7g55/eg13/7fffff7g53/eg14/eg23/7ff7f7fffffffff7f6g24",
  "/effeg116/efffeg45/7f7f7fff7fffff7fffefffefefeg14/effffefefffff7g62/7fff7fffffff6ffffe",
  "g24/7fffffeg65/efffffeg49/eg15/eeffeeg14/eg39/effffffeg11/7g229/efeg12/effeg30/7ffff7g",
  "20/effefffffefffffffff7g73/7g372/eg13/eefefeg33/e7g28/effffffffeffffefffffffffeg109/eg",
  "55/eg16/efeg339/7g14/eeg17/eg29/7fffffeffffeg24/eg71/7g43/"]

/-- Packed bitset 54 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask54 : Nat := sunMask% [
  "g122/eg11/efffffeg15/6feffff7ff7g11/7f7g29/7g21/dg11/effeeeeeg34/5g21/effff7fdg24/eg14",
  "/eg16/effffff7ff7f7fffff7fff7f6g21/effeffeg62/7ffdg37/7fff5ffffffffefffeg20/eg24/6f6f7",
  "ff57fffff7fffedffefefeg14/effeg36/eg28/effffff7g11/6ffffeg17/effffff7g29/efeg39/efffff",
  "eg143/77g56/dg49/eg49/eeffffffdg16/eg23/cdg23/eg13/eg19/eg39/efffdg14/7g73/7g20/77g350",
  "/cfffffffefffefeefefeg63/eefffffffeffffefffffffffeg11/eeg19/effefeg43/effeg21/effeffff",
  "ffeg48/eg16/efeffeg279/dg42/dfffffdfffffff7g14/ecg41/df7fffffffffeffffeg24/eg62/7g52/"]

/-- Packed bitset 55 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask55 : Nat := sunMask% [
  "g156/eg21/7g32/7g32/eg41/7g29/7g185/7g29/7ff7fffffeg49/7f7ffffdffffff7fffffffeg94/7g11",
  "/7g29/7g29/eg26/dg14/efffffeg143/66g22/efffefefffeg23/dg107/dg65/eg77/dg14/7g94/7g11/e",
  "ffff6g42/7ffff7g11/7g29/e7g251/efffeg71/efffffffeffffeg22/eg19/effffeg46/effffffeg17/e",
  "ffffffeg48/eg16/effffeg11/eg267/dg42/dfffffdfffffff7g15/eg43/7fffffffffeg29/eg109/77ff",
  "ff"]

/-- Packed bitset 56 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask56 : Nat := sunMask% [
  "g122/eg11/effffeeg15/efeffff7ff7ffffffffeff7g32/7g19/ccefffffffffecffefeeeg33/75g26/7f",
  "5fffffff7g144/7g11/7fffffffff7g11/7g25/7fff7ffffffffeffdeg20/eedg22/4f6f7f757fffff7fef",
  "edffef4feg14/effeg28/dg11/dfffffff7ffff7g18/7g11/7g29/7ffff7g216/66ffeg10/ccfffffffefe",
  "eefefffef7ffff7g15/757ffffff6ff66f6ff4g18/dfffffff76efe76g23/efeeffefffff7ffff7ffffff7",
  "feef7ffffdg16/cg18/dg17/efffffffffefeg11/dg21/eg53/efeff7g34/7g35/7ff7g20/77fffff7ffff",
  "7g29/efefef7g11/7ffff7f7ff77fffff7eg23/effffe77g26/deg12/effffe7g11/efffffffffdf7ffff7",
  "7eff5f7g29/effffeg124/ceffffffefffffeefefe7ffff7fffffffff4feffffdg38/7f55ff7f6e667fffe",
  "g18/efffefefffff7ffff7ffffff6ff7f6f7fff7ffffff7ff7g27/7f7ffeffffeg14/eefeffffffeffeffe",
  "feg57/efeffefffffffefefeefffdeg11/effffffefffffeffffe7g11/6ffff6ffff57fffff76fff7f6fff",
  "feg12/efffde77ff7g131/dg11/dffefeeg16/dg14/eefecg23/dffffddfffffff7g14/ccg11/dg29/7f7f",
  "fffffff6effffeg23/57g62/7g16/7ff7g26/77ffff"]

/-- Packed bitset 57 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask57 : Nat := sunMask% [
  "g122/eg11/effffeeg15/efeg19/7g32/7g19/ddg11/effefeeg35/5g181/7g11/7g60/eg24/eg24/6f7ff",
  "ffdg10/edffefcg16/eg87/7g29/7g221/77g13/dg20/7ffff7g16/dg35/dg13/eg23/efeeg23/effffffd",
  "g16/cg18/dg63/eg55/eff7g34/7g35/7ff7g372/cg13/eefeff7g66/7f6e7e7g26/eg19/eff7f7g15/7g3",
  "2/eg19/efffffffffefffffefeg57/efeg15/eg29/efffff7g29/6g23/eg176/dg42/dg13/7g14/ccg53/e",
  "ffffeg135/7ffff"]

/-- Packed bitset 58 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask58 : Nat := sunMask% [
  "g122/eg16/eeg15/efeg19/7g32/7g19/ccg11/cfffffeg35/5g193/7g60/effdg23/dg22/6f7ffffdg11/",
  "dffefcg16/eg31/dg11/dfffffff7ffff7g30/7g29/7g221/66ffeg10/dffffffffefffefffffeffffff7g",
  "52/dg71/dg16/dg36/efffffffffeg13/dg21/eg55/eff7g34/7g35/7ff7g464/67g22/efffeg19/6ffff7",
  "g12/7g35/eg19/eeffffffffefffffefeg57/efeg10/effffeg23/efffffefffff7g11/6ffff7g12/6g23/",
  "eg153/dg41/dg23/dg28/ccg11/dg41/effffeg135/7ffff"]

/-- Packed bitset 59 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask59 : Nat := sunMask% [
  "g156/eg21/7g32/7g32/eg41/7g181/7g33/7g38/eg49/7f7ffffdffffff7fffffffefdg48/dg43/7g11/7",
  "g29/7g221/66g22/efffefefffef7g129/dg65/eg92/7g34/7g66/7g38/eg13/7ffff7g11/7g29/eg252/e",
  "g11/7g70/ee7fffeg22/eg19/effff6g53/eg17/effffffefffffeg59/effffeg11/eeffffeg11/eg12/ef",
  "fffe7g11/6fffffffffdffffff76fff7feffffeg12/efffdeg171/dg42/dg13/7g15/eg43/7fffffffffeg",
  "109/7ff7g26/77ffff"]

/-- Packed bitset 60 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask60 : Nat := sunMask% [
  "g122/eg16/eeg15/efeg16/eff7g53/eg52/77g193/7g21/7g38/eg26/dg22/6f7ffffdffffffffefefffe",
  "fcg16/eg31/dg11/dg43/7g29/7g221/e6ffeg10/dcg17/eg59/dffffffff6eff77g40/7ffffff7ffff7ff",
  "ffdg16/dg60/dg21/eg58/7g34/7g35/7ff7g27/7g34/efeg15/7g41/eg75/dffffffffeg256/67g28/eff",
  "fff7ffff7ffffff7ffff7g12/7g55/eeg16/eg59/eg10/effffefffdg19/efffffefffff7g11/6ffffffff",
  "fdfffffff6fffffeg17/efffdg137/dg11/dffefeeg16/dg15/efeeg23/dg28/ceg52/eeffffeg135/7fff",
  "f"]

/-- Packed bitset 61 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask61 : Nat := sunMask% [
  "d555ff9f11f19391f9d5f5ff9ff1ff9111f993f1f5fffffff133f1g12/b11ff99b15f5ffdff5d115f19111",
  "ff9111f1911ff1f0ff4fc6f44ff2a00fe6ff6f8ff10f80224g13/8023ffc0b11fffffff822f1f99220fcf6",
  "fffb3331fffffff9371ffb1f19f44544f19911116880146f4450ff30f800f09229049ffffff11331108001",
  "1ffffff444f450c080f4f4ff5111311000009ffffff1111f5ffffff9acf9932a81f57f5559ff99f1200f91",
  "20051ffffff122211120f55ffffff120f111a01355f4ff59331119200f91391f9ff009f2f326f2f22f33fa",
  "6f36ff677aff32f2f222baf2ff3ffffff2ff2b36ff23bffffff2f3f232ff2676f6ff73f3333ffffff3f33f",
  "33f33f7faf04ff00025ff8405fffffffff18fff000df200fdfffffff46655f01015fffffff00f15f82005f",
  "f4fffff99bdfffffff555g14/02001512811566f7778ff11fe444fd464455ffffff013215g12/000f55080",
  "095ff4ff511111f04009dffffff444fd5g216/44544f44444512c101f4f4450ff10f10402fc24041ffffff",
  "98ead94f46f5ffffff014f05ffffff5f5ff5ff511900f1893971f1004681393f5f191d11g12/1ffd1ff11d",
  "1dd75d55ffffff333f33111f1fffffff5f7f55191d155f5ff5111d11311d19111dfffffffff4546ff44f4f",
  "f7f45ff4f45ffff54fff544ff6f44fffffffff6e7ff4445g14/d555fff5ffff5575ff4444ff7f5fff454ff",
  "10914ff19119ffffff54f5c51ff10fffffff32a373ffffff10a311ffc555ffffffd89f215ff5455fcff5g1",
  "2/1191f19899895911ff0002ff5391ff66f6ff1ff1ff2f00fff203ffffffff1133ff1200ffffffff000fff",
  "0900ff4f5ffff113ff0000ff5f55ff0000ff75f5ff5ff44556f44554f445dffdff54f44d5ff445ffffff54",
  "f655fcfeddffffff76ff775df4455ffffd55f55fdcfccd55f5ff5ff4e5465c5f0880111f8051ccfedd0ff1",
  "1f1008190f0f51fffffff82211666677fffffff24f113915154f4ff5111111000219111ff1000091001fff",
  "0004051f840d54f44d0ff51f888c8d135755ffffff40261d000415ffffff400f051804054f4ff5111d150f",
  "060dffffff004485223fff0f0f01128f214fff470fff0f000fc9464f45ffffff002f15002f55ffffff151f",
  "11080ff54f4ff5115f1102ff09911ff1800f810f14cfffffff36e6a74cf4c52ff78f00048d8204c5ffffff",
  "006695151595ffffff444fc5g12/51159f08048d1f3ff7000c8500104f0ff40112800144f4474ff5ff0400",
  "09020241ffffff0023110f0011ffffff222f2f4c44f54f4ff511111100f4095113f12040810f104fffffff",
  "1280014ff445ffffff444f4dg12/08e291000011ffffff100f410804f54f4ff799f9990040491111f18a88",
  "9ffffffff0000112c001ccf4450ff10f000009030041ffffff812211020011ffffff200f010800056f6ff5",
  "115111f88a9b1155f1fffffff0106f300f2112802f54f4f5fff13fffffff1f0061ffffff546675100031ff",
  "ffff141f231802257f6ff5fffffff4446d1311f11000a1a0914f01000912820944f44d0ff10f11111b0200",
  "69ffffff0222190000f9fffffff00f2dffffff4fcffd1119f90000491911f910f099"]

/-- Packed bitset 62 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask62 : Nat := sunMask% [
  "d555ff9f11f19391f1d5f5ff9ff1ff9111f993f1f1fffffff133f1g12/b11ff19b11f5ff5ff59111f19111",
  "ff9111f1911ff1f0ff4fc6f44ff2a00fe6ff6f8ff10f80220g13/8023ff80311fffffff822f1f99220fcf6",
  "fffb3331fffffff9331ffb1f19f44544f11111112800146f4450ff30f000f09221041ffffff11331100001",
  "1ffffff444f4508000f4f4ff5111311000009ffffff1111f5ffffff9a8f9932a01f57f5559ff99f1200f91",
  "20051ffffff122211120f15ffffff120f111a01355f4ff51331111200f91311f1ff009f2f326f2f22f33fa",
  "2f36ff6772ff32f2f222b2f2ff3ffffff2ff2332ff233ffffff2f3f232ff2276f6ff73f3333ffffff3f33f",
  "33f33f7f2f04ff00025ff8005fffffffff10fff000df200f5fffffff46655f01015fffffff00f15f82005f",
  "f4fffff99bdfffffff555g14/02001512811566f7770ff11f6444fd464455ffffff013215g12/000f15080",
  "015ff4ff511111f00001dffffff444fd5g216/44544f44444512c101f4f4450ff10f10402f024041ffffff",
  "98ea994f46f5ffffff014f05ffffff5f5ff5ff511100f1093171f1004281313f5f111d11g12/1ffd1ff11d",
  "19575d55ffffff333f33111f1fffffff5f7f55191d155f5ff5111d11311d19111dfffffffff4546ff44f4f",
  "f7f45ff4f45ffff54fff544ff6f44fffffffff667ff4445g14/d555fff5ffff5575ff4444ff7f5fff454ff",
  "10914ff19111ffffff54f5451ff10fffffff32a373ffffff10a311ffc555ffffff109f215ff5455fcff5g1",
  "2/1191f19899891111ff0002ff1391ff66f6ff1ff1ff2f00fff203ffffffff1133ff1200ffffffff000fff",
  "0900ff4f5ffff113ff0000ff5f55ff0000ff75f5ff5ff44556f44554f445dffdff54f44d5ff445ffffff54",
  "f655fcfeddffffff76ff775df4455ffff555f55fdcfccd55f5ff5ff4e546545f0000111f8011ccfedd0ff1",
  "1f1000190f0f51fffffff02211666677fffffff20f113911154f4ff5111111000219111ff1000091001fff",
  "0004051f840554f4450ff51f888c8d131755ffffff002615000415ffffff000f051804054f4ff51115150f",
  "060dffffff000485223fff0f0f01128f214fff470fff0f000f09464f45ffffff002f15002f15ffffff111f",
  "11080ff54f4ff5111f1102ff09111ff1000f810f14cfffffff32a6a744f4c52ff78f00048d0204c5ffffff",
  "002695111595ffffff444fc5g12/11159f00048d1f3ff700048500104f0ff00112800144f4474ff5ff0000",
  "09020241ffffff0023110f0011ffffff222f2f4c44f54f4ff511111100f0091113f12000810f104fffffff",
  "1280014ff445ffffff444f4dg12/002211000011ffffff100f010800f54f4ff799f9990000091111f18a88",
  "9ffffffff0000112800144f4450ff10f000009030041ffffff012211020011ffffff200f010800056f6ff5",
  "111111f88a9b1111f1fffffff0106f300f2112802f54f4f5fff13fffffff1f0061ffffff546675100031ff",
  "ffff101f231802257f6ff5fffffff4446d1311f11000a120114f01000912820944f44d0ff10f11111b0200",
  "69ffffff0222190000f9fffffff00f2dffffff4f4ffd1111f90000091111f910f099"]

/-- Packed bitset 63 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask63 : Nat := sunMask% [
  "g112/6g10/dffefff6fffffffefee6g13/cfefffcffdffffffffcfffffdg23/dffffffffdfffcf64ffffff",
  "ff6fccff6f567ffffdff4ffcff6f4fffffffffdff5ffff477fffffff5ff57fcfdg29/dg12/df76fedf57f7",
  "57ffffff56ceff57f6f7ffffff57e65f76cf77ffffffd6df5f5ff7ffffffffdfffdffeeffff7d7ffffcedf",
  "ffffffffeeff7feeff6ff67ffff7ff6fee6fefefffffffff6ffeff6ff67fffffff6fffef7ff6ffffffff7f",
  "f77fffffff7ff7fffffffffef64ff4ef67ffcecg10/7dfffcf4ff6cg10/4e6dff6f657fffffff4dfd7fcf6",
  "g42/df7ffddf6fff77dfffdfffdcff4fd4f7ffffff4ff6dg13/cfdff76g11/5fd55fcfdddfffffffcfdfdg",
  "217/67d74ff6e44756fdcff6f44f5ffddf76ee6ff6d4f7g12/6ff6f7ffffff47ff47g15/55fcefdcf7ff7f",
  "7eeefef7dff5fffff77g12/dffddffddf5fdffdf7ffffff7fff7fdddfdg13/5dfdffffffff5ddddffddddf",
  "7ddg10/efe6ffdffcfffffdffef4fffff5dffffc4ffffdg11/efffcd4g15/df5g23/7fffedcff74f76ff5f",
  "5ffffffff5ff5f75ff5ffffffff7ef7f7ffffff76f77g13/dcffef7ff7g20/55f7f7dffdg218/66ff7ffce",
  "f5fffffffcfffdfdfffdf5fff5g15/ef5g14/6ff7f7dg10/dddfdfcccfdf55g17/cf44f7fdfcf74f44ffff",
  "fffecdcff77d7f7ffffffedfedfe6f67g13/7cg11/5ddd7efdfffffffffeedfcf66ffffffeff756cfff6ff",
  "f6fffffffefcfcf46cff7g12/44ef5fffffff55df5f5g12/7df5fceffcff7fff7cecg16/eeeffccfcfffff",
  "ffffccfffcefcffffffffddg16/ecdg16/dddffeeeg15/65f6cfffffff56fcff64f5cf5ff5ffffffff66f6",
  "ffffffff4fffdf4fffdfffffff66ffeg13/5fffdfccfdcf77f7fffffddfeff74fffffff77effffff54ffff",
  "fff54ef4g13/4ff7dff4ef5g13/4cf5ffffffffddfddfecedcf75f7ffceeddffffffff5fd57ffffffddfdd",
  "fffffff55fd5ff7f5f7ffffffd5f75f77f777g12/5df5g18/df55f7f7fffffff4df6ffcef67f6fceff4f4f",
  "7fff5g11/7f7g13/4c477fffffff6ff67fcf6g15/ccdeff7d7fffefceffffffff7f46f5ecfef77f57f5ff7",
  "fffffffff7ccffffffffcefeff46c4g10/df6g13/57ddffffffff5ff7ffdeffff"]

/-- Packed bitset 64 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask64 : Nat := sunMask% [
  "g156/efefffeg11/eg42/efe6ffffffff6feeg14/effeff6feg18/7g11/7ffeg47/efeg15/effff77f6fff",
  "ffffff7f6g15/eff7f7ff7g29/eg32/efefefefefffffffffeffeffffff7fffffffefffeffffeg33/ef67f",
  "f7eff7g25/6eg10/6f6fff6f777fffffffeg52/7g23/7ff6ffffffff7ff6g20/7g251/7ff77ffff7777g26",
  "/7g26/7g32/7g224/77f77ff7g31/7g11/7g23/7g20/77f7g224/eefffffeg42/eg39/eeeg22/ef66f7fff",
  "eg13/eeg16/effeffe7f7g44/eeffffe6fffffffff7f6g40/e6ff7g11/7g19/eeffeff7ffffeeg17/eeg16",
  "/eefffeeg28/eeg22/eeeg15/6ff7ffffffff7g23/e6f7g14/eg11/6eg22/efffff77f7ffffffffefffeff",
  "fffff77g17/effeg13/6ffffff6g16/6eg16/eeffef77ffffeg44/7fffffffff7f7fff7f777g12/7ff7g20",
  "/77f7fffffffff6fffffeeffff6feg39/6f7fffffffffefffffef6g15/efffff7f7fffefefffffffff7f66",
  "f7effeg20/7efffffffffefffffe6f7g12/6g25/7ff7fffeffff"]

/-- Packed bitset 65 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask65 : Nat := sunMask% [
  "g112/6g27/efeg13/efefffdg17/dg36/eff4ffffffffefccg17/cg17/dg17/5g49/7ffeg16/dfff5g14/6",
  "5fffdf77ffffffffdf5f5ff7g28/dfdg59/7g50/effdfffff77g20/dfdfffeg10/6f6dff7f757g10/dffef",
  "eg42/dffffdg20/5fdfffffffff7fffdg15/dfff7g17/dfdfffffffffdfdfdg217/e7ff6ff7f557fefdcg1",
  "5/efefffdg27/efff6g23/dffffffffeefeg33/dfdfdg21/dg16/dg36/6g29/dg40/dg28/dffff7ff7ff7f",
  "5g26/7g15/7g19/7ff7g248/eeg48/eg16/eg22/eeeg124/7g10/dfdg21/dg17/d7g10/7fdf5f5g21/dfff",
  "ffffdg18/eeg16/ecfffcg53/eeeg15/eg11/5g41/dg11/6eg22/cg132/7ff77g18/dfffdg14/7f75g19/d",
  "ffdg18/dg17/6fffff7ffffceg40/77g16/eg30/effffffff7f57f5feg23/cfffffffffefffffd7dg45/de",
  "ffff"]

/-- Packed bitset 66 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask66 : Nat := sunMask% [
  "g123/dffefffeg25/cfefffdg17/dg36/cf74ffffffffefccg14/dffcffff5fffffffffdff5ffff7g60/df",
  "7ffeff5ffff7ffffffffcfffdff7g14/7fdf77ffffffffdf5f5g11/dfffdg15/eg11/eeffffeeffeff6fff",
  "ff7ffefefefefefffffffffeffffffff77g11/effffeg33/effeffeffeffffeeg10/7dfffdfcfffdg10/ef",
  "6dffff757ffffffffdfdg47/dffffdfffffff7g12/5fd7ffffffff7ff7g16/dff77g11/5fdd5fdfdffffff",
  "fffdfdfdg217/eff76ffeeeeffeg18/efeffff7g26/efffe7g31/effef7dff5g19/dffdffffdfdfdg15/7f",
  "fddfdg16/dffffffff5dddg129/df77ffdfdg11/7fffff7g11/7g12/7g14/dfffffff7g248/7fff7ffceg1",
  "9/dfffffdg15/ef5g14/eff7f7g12/ddfdffeg136/dfdfff7g35/5dg10/7fdf5f5g17/dg11/dfdg17/efff",
  "fffeg10/cffffffdg52/eg15/7fffcfffffff5fffff7effffdffdffffffff7g11/5fffdf5fffdfffffff7e",
  "g22/deffdg139/dg12/dfdfffff5fffffffffdf77g20/dg49/cfffff6fffff7g11/7g17/7g34/cg24/cef5",
  "fffff7ff7ffdff7g10/ddg14/5fd7g26/5fdg15/deffff"]

/-- Packed bitset 67 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask67 : Nat := sunMask% [
  "ffdfffff9ffbdfdg15/9dfffbg13/dg16/bbbfffdfdfffffdfffdd9ffffddfffdb9ffbd99ffbg15/dg14/b",
  "fbg15/dfffffdfbdbfffffffbfbfff9fffffdfffffbg11/dfffffbfffbffdddfffd9dff9f9dg14/9dfff9b",
  "f9dfdffffffddffffdf9df9g42/bf9ffdffffffffdffdffffffdffffdffffffdffffddfdffdg12/dfdffdf",
  "fffffffdffddfdfffffffffdffffdffdffdg20/bffbbfbffbg14/bfffbfbg20/bffffffbffffbbg25/bffb",
  "ffbffffbfffffbffbdff9fbdg14/bfbffb9ffdg16/bdffffffffdffdffffffffdfffff9fbdg26/9fbfbf9d",
  "bdg18/dfdffdffffffdg19/9ffddfdfffffdffd9f9dbfff9fffffffffdfdffdg325/bbffffbbfbbg20/bdb",
  "dg18/df9fbg13/9fffffdfdffdbbbffbffbffbdbbg118/9fffff9fdfdfffffffdfffdg25/dfffffffffdff",
  "fffff9ffbdfffdfffffffdg13/9fffdf9ffbdg218/dffff99fbfff9fffdg15/bfdfdg28/bffbfbf9fffffd",
  "fff99bfbffdbfffd9g11/dfffff9fdbffffffdfdfffdfffffffdfdfffbfffdfffffffdfffffdfdfdg10/bd",
  "fffdfffffffdf9fdbdfffffdfffffff9ffbdfbbfffffdfb9fb9fb9g17/dg19/dbg17/9g10/ddffffffff9f",
  "bbffbf99fb9g12/bfffbffffffdffffffffbdbffffdfdg12/df9dbg33/dffdffbfff9f9fbffbfdffffffff",
  "9fdfffdg17/bbg10/dfffffdfdfffffffffbbffbfdfddg26/bbdfbffffdffffffffbffffbdg11/ddg16/dd",
  "fffffffdfbffffffbffffbdffdffffffff9dfdfffdfffffdfffb9g17/dbddb9dffffdg13/b9dfdffffffdd",
  "g24/9fffffffff99fdbffffffbd9fffbfffffffdddffffbffbfbfdg22/bg16/d9df9fffffffdfffbg19/dd",
  "ffdfb9ffffbbffbfbbffff9fdb9dbbfb9fffffdffffffddfdbbdb9ffdg14/bffbffffffff9fbdffffffdfd",
  "ffdd99ffbffffffdd9ff9d9ffbd"]

/-- Packed bitset 68 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask68 : Nat := sunMask% [
  "g138/bfbg15/dfffffdfbdbg25/bg17/bfffbffdfffffdbdg21/dfff9fffdfdg15/df9g47/dg11/dg18/df",
  "fffddffffdg14/dffdg12/dfdg14/dfffffdg20/bg23/bfffbfbg27/bg31/bfffffbffffbfffffbffbdg20",
  "/bfbffb9ffdg16/bdg11/dg17/dg54/dg34/dg12/dffdg14/dg546/bfffffdfdfdg37/dfffffffffdg37/9",
  "fffdf9fffdg290/9g10/9bffffdbg16/dfffff9fdbffffffffdfffdfffffffdfdfffbfffdfffffffdfffff",
  "dfdfdg25/9fdg15/9fffdfbfffffffffdg23/dg19/dbg17/dg10/ddffffffff9fbbffbf99fbdg32/bdbfff",
  "fdfdg50/dfffffffff9g41/bbg10/dfffffdg11/bfffbg31/bbffbg31/ddg16/ddfffffffffbg12/dffdff",
  "ffffff9dfdfffdfffffdffff9g42/bbdfdffffffddg47/9fffbfffffffdffffffbg46/d9df9g31/ddffdff",
  "9ffffbg11/9fdbg19/ddfdffdbbg17/bg11/bfbg13/d9bg15/d9ffbf"]

/-- Packed bitset 69 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask69 : Nat := sunMask% [
  "g11/bg54/bfffffdg12/d9ffffddfffffffffdffffbg109/dfffffdfdg20/ddfffdbffdfdg60/bffffdg30",
  "/dffffddfdffdg30/dfdg14/dffdffdg20/bffbg24/bfbg27/bffffbg32/bffffbfffffbg29/b9g47/bg57",
  "/dffffdg30/dg14/dg14/dg362/dfdg36/dg144/bfffff9fdfdg59/dfffdg27/bfffdg223/9bg61/bfff9g",
  "10/9bffffdg17/dfffffdfdg21/dfffffbg37/dfffffffff9fdfffffffdfffffffbfffdfbfffffffffdg62",
  "/9g10/ddffffffff9fffffffbbfbbg33/dg68/9fffbg37/bbg28/bfffbfdfdg27/bbffbg31/ddg40/dffdf",
  "fffffffbdfdg57/bdffdg42/b9fdg21/dffffffbffbg59/bg19/ddffdfffffffbbffbfbfffffbg23/dfdff",
  "fbg32/bg14/9bg16/bffbf"]

/-- Packed bitset 70 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask70 : Nat := sunMask% [
  "g138/bfbg15/dfffffdfbdbg13/9fffffdfffffbg17/bfffbffffdfffdfdg21/dfffdfffdfdfffffffdfff",
  "ffffdfbg47/dg11/dg11/dg11/ddfdffdg14/dg11/dfffdfdg14/dfffffdg20/bffbg20/bfffbfbg20/bg1",
  "2/bg31/bffffbfffffbg24/bfbffb9ffdg16/bfffffffffdg11/dfffff9fbdg26/bg27/dfdg29/9ffdffff",
  "ffffdffdbf9dbfffdfffffffffdfdffdg325/bbffffbbffbg20/bfbg21/9fbg25/bbbffbffbffbg127/dfd",
  "g57/9ffbg32/bffbg219/dg31/bfdfdg33/bf9fffffdffffdfffffdg125/bbffffffffdg23/dg19/dbg17/",
  "9g10/ddffffffff9fffffffb9fbdg33/dfffffdg14/df9dg34/dffdffffff9f9g51/dfffffdg11/bfffbfd",
  "ffdg62/ddg16/dg23/dffdfffffffffdfdfffdg10/dg42/b9ffdffffffddg60/ddffffbffbg44/bffbg32/",
  "dffdg19/bfdfdg25/bfffdg14/bg21/dfdffdff9ffbg12/dbffbd"]

/-- Packed bitset 71 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask71 : Nat := sunMask% [
  "ffdfffffbffbg54/bbbg11/dffffd9ffffddfffffffffdbg60/bfbfffffffbfbfffbg11/bg21/bg10/dg29",
  "/dfdg17/bg47/dg23/dg12/dfdffdg14/dffdg12/dfdg14/dffdg23/bffbg26/bg20/bg49/bfffffbg29/b",
  "9ffdg16/bdg20/dfffffbffdg26/bg27/dfdg29/bg11/dffdff9dg14/dfdffdg331/bfffbg44/9fbg158/b",
  "fffffdfdfdfffffffdg47/bffbffffdfffffffdg19/bffbdg218/dg35/dg28/bffbfff9fffffdffff9bfff",
  "fdg125/bbffffffffdg44/bg17/9g11/dg16/b9fbdg39/dg14/df9dg44/9g41/bg17/dg11/bfffbfdfddg2",
  "6/bfdfbg73/dg12/dfdfffdg10/dg28/dg13/b9ffdg42/b9fdg22/dfffffbffbg44/bffbg11/bg19/ddg11",
  "/bg10/bg29/bg18/bg11/bfbg14/9bg16/bffbf"]

/-- Packed bitset 72 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask72 : Nat := sunMask% [
  "g109/4ff6ffffffffeedefffffffdffdfffeefeg13/e467ffdff57ffffffffe7f7fdg12/77g16/7fffffcf",
  "f4ffffffffeffcff6ffc7fff7effdffcffffdfffffffff5f757fff5dffffffffcff47g19/dffdg23/dffff",
  "fff5ff7d7ffffffffdfff5fdff7ffffffff77577fdf57ffffffff5f5f5ff7ffffffffdf7f57ffdg11/7fff",
  "7ff76fffeeffffeefffff6ffffffefffeeg14/7ff6ff7ff77fffffffff7f6f7ffeffffffff7g17/7f7ffff",
  "effeffeffefffeeeg10/5cfffdddfff5g10/66657f7f757ffffffffdfdffefcg11/dg29/ddffffdfffffff",
  "7dff7dfffffff5f5df7ffffff7f775g15/5f577ff7ffffffffdfdddfdfdfffffffff7f7g219/e6f56ffeee",
  "cffefdcfffffffefffefffefefeffdf7g44/555fffffdffffffff66ff77dffdffdfddg13/dffdffffdfdfd",
  "f5ff7ffffff7f7ff7fdffdg14/dfdffffffff5d5dg23/d6fffffcg10/ddffffddffffddg15/6f7ffffdg28",
  "/7g17/5fffd5f55ffdfddfffffff75f5df7g11/7g11/77g17/ddfff7ff7g26/dfdfff5ffffffcefffdfdff",
  "fffffff5fffffefcfffff7fffffffff777fff77dfffffffff6cdffffdg11/55fffcg30/effff77ffffdfff",
  "ffdeffdf5g11/76ff57ffffdffffffffeffff7g12/7ff7g13/dfffff6fff7ffeefffffffffefffffeg11/6",
  "f7ff7fffffffe6f7777ff77fffffffe7f777g11/7f7f77eeg124/66ffffffefcfdecfff4fffc74fffdfefc",
  "fff4f7ff7ffffff7f7ff755fff7ffffff7f5f5f5dg16/efffefffffffceefffdffdfffffffffeeffffefef",
  "fffffffdccfffdffdg14/ddddg27/dddfffeeg10/eefffcdfdcffffdffdefcff64fcc74ffdffccfccf7g11",
  "/6cffd75fffd7ffffff6effffccfcg14/ccffdg128/cfccfffffdfccfccfdffddffcfccfcffdfffffffffd",
  "fedg14/cffcfccfcg15/cffdg16/56fffefefffdceffff4fffff7g10/5dg17/77g11/effffeg16/cfeffff",
  "fffff5g11/ecdfdfcfdf66f4df4ff7dfffffffff5dg14/57ddg26/575fffcecfdfffffffd6ffff"]

/-- Packed bitset 73 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask73 : Nat := sunMask% [
  "g109/eff7ffffffffeeg16/eeg15/efefffdfff7ffffffffeffffdg51/cfffffe7fff7ffffffeg17/dffff",
  "7dg11/5g193/7fffffffff7g11/7g31/7ffffffeg25/7dfffffffffdg12/6d7fff757g10/dffefeg55/7df",
  "f7dfffffff5fdff7g10/dg15/dfff7g17/dfdfffffffff7g221/eeff6ffffffffefdcg17/effffff7g52/d",
  "ffffffffeeff77g23/dffdffffffffdfdff7ffffff7ffff7ffffdg16/dg36/6g16/dfffffddg21/ef7g51/",
  "dfffffff7g16/dg14/7g35/7ff7g248/6fff7g45/ef7g14/eff7f7g17/eeg124/7g23/7g11/7ffff7g17/7",
  "ffffff7fff7g50/eeffffefefffffffffeefffdg54/eeg10/eefffefffdfffffffdffffffeffff5g11/7g1",
  "1/6fffdfdfffdfffffff6eg22/cfffdg142/ddg29/dg17/dfdffdg18/dg28/ceffff4fffff7g30/7g11/ef",
  "fffeg28/dg15/dfeffffff5ff7ff7g10/dg15/dfdg33/cecfffffffffdeffff"]

/-- Packed bitset 74 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask74 : Nat := sunMask% [
  "g156/ec6fffdffdg14/dg39/cg17/c7fff7g11/dfffffffffdffdffff5dg67/5ff7d7g12/dfdg11/77ff7f",
  "dfd7ffffffff7fff5g147/eg22/7dfffffffff5g10/e76dffff7d7g13/eg57/7dfffdfffffff5f7dffffff",
  "ff7f77dg15/7ff77g17/dfdg334/eefff7fffdg19/dffdffffffffdg13/7ffffdffdg16/dg143/5g15/df5",
  "g53/7g248/7g35/7f7g10/e6g16/e7fff7g18/eg124/7g17/5fffdg13/5f7g15/5dfff7ffffff7f7fff5dg",
  "55/eg17/dg14/dfddg34/eg11/efffffffeg13/7cfdffdffdffffffff7g11/7fffdf5g11/7effffdcfcg14",
  "/dcffdg139/ccfceg26/dffdg19/dcfcg18/dg16/deg16/4fffff7g29/7g12/eg21/cfefffffffffdg24/5",
  "ffdff7g10/5dg68/"]

/-- Packed bitset 75 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask75 : Nat := sunMask% [
  "g122/efffffffffdg23/edefffdg69/efffffe7fff7g236/7g86/5dg22/6dfffffdg14/eg57/7dfffdg23/",
  "dg19/7g29/7g221/efffeg10/dcg17/eg59/dffffffffeeff77g23/dffdg20/7ffffffdffdg16/dg36/eg1",
  "7/dfffffdg21/eg76/dfdg50/7ff7g56/5fffffefeg15/7g17/6efffffdg16/eg41/dffffffeg20/dfffff",
  "dffffffffeg34/dg221/6g29/eg17/7g17/7g37/eg17/effffefefffffffffeeg21/ddg36/eg10/eefffff",
  "ffcfffffffdffffffcfcc74ffdffeefeeg13/6dffdfdfffdfffffff6effffecfcg14/efffdg137/dffcfcc",
  "ffffffffefeeg14/dffdg14/effefecfcg18/dg28/ceffff6fffff7g42/effffeg44/dfefdffff4dfeff7d",
  "g25/dg35/efefdg13/"]

/-- Packed bitset 76 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask76 : Nat := sunMask% [
  "g132/dffdg21/de7ffdff7g72/e7fff7g29/7g12/eg55/7ff7d7g27/7df7fffd7g12/7g56/7g29/7fffff7",
  "g46/7g30/5dg21/76dffff7d7g13/eg57/7g24/7f7fdg18/77g29/7f7g322/e6ff77g26/dg22/7ffffdffd",
  "g16/dg159/dfddg52/7g32/dg23/dg23/7f7fff7g11/6eg148/7g53/7g17/7g143/7g17/7ffff7g30/7fff",
  "f7ffffff7g41/dg20/eg32/dfddg34/eg11/eg22/cfcffdffdg20/7dffdf5g11/7efffffcfcg18/dg140/c",
  "fceg26/dffdg14/effeffcfcg18/dg34/4fffff7g29/7g12/effffeg16/cg11/5g21/eff4dfdff7dg25/df",
  "ddg50/"]

/-- Packed bitset 77 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask77 : Nat := sunMask% [
  "g123/4efeeffefffffffbfbg16/c67ffdfb5bffffffffbbfffbf77bfdf7fffbf7fbg14/bffbfcff5fffffd",
  "dffffce5g12/dfffddg16/dfdff593ffffffefffeg36/dg10/dffffdff5ffdd5ffffffff9df9g18/7f9fd7",
  "ffffffbf3fff7f5ffd7f7ff7bf3ff1ff5ff9g12/efbeffffaefbffaefbg14/bffbg12/effefffffffbg10/",
  "efbg13/bffbg14/bffffffefffabeefffd6f5g14/9fdg14/e76dffff797ffffffff7ffffafffdff5fffff9",
  "fbdg26/bfdfff95b5fffff7g24/7d77dg13/7f3ff73b37bfff5ff51d15bfff7g11/dffdg224/eeefffffef",
  "feffeg45/7ff7g14/77g14/eeefff7f3ffff9bddbg20/9f9g15/7ffff99f9fffffff7f7ffffffd9g15/3ff",
  "bg122/b5fffdbddffffffffcf5g27/ceg16/affaffff5dfffeg22/abf8fdf3ffffcefffffdfffeeg12/9g1",
  "6/d7ffffb9fffffffffea7fffff0fffdf5ffffd1ffffcg10/cag112/5f5fffffefffffcfffdfffdfffffff",
  "9fff9g14/effdf7g12/a7fbf391f9fff5fffddfffffcffdg121/7f3fffffbfddff9ff95fffdffffffffddf",
  "fdg18/59bfffffffff7f3fbf799ffd7g16/bfffffffb9f9f5f94g10/e7f77ff6g10/dg21/5f95f7g27/7ff",
  "ff8ffdffffff9f8ffdff7eg10/cfaf5cfcffffffffbddg15/7cefdf5ffdffffffff3e7fbffc4cff7feg10/",
  "cffcg28/7f7g12/dddffdg12/efeffffdd5f7ffffff7efff77ddffdffffffddfdfdfccffdffffffcecg10/",
  "eaefbfff6e9ccfcedg24/edf6g15/e7ff7f88cbdffffff1dfdbffdg18/d4ffffafebfffceffff4fdg32/b7",
  "fbg10/ebfffffdff6g11/5fedffffffffafeffffffff9acfdffafb9eff4dg33/b7g20/cffffd9d3ffbg12/",
  "bbffbf"]

/-- Packed bitset 78 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask78 : Nat := sunMask% [
  "g158/77fffff7g16/77g10/7g24/dg53/dg49/dg18/5ffff5g30/7fdff7g12/7f5g11/7ff5ffdg173/77ff",
  "fff7f7g26/dffdg41/7g24/7f77g19/77f7fffffffffdfddg16/dffdg287/7g36/7f7ffffdfdg40/7ffffd",
  "dfffffffff7ffffffffdg143/5fffdfdfffffffffdf7g53/7g248/7f5g15/dg53/7f5fffffffffddg130/7",
  "f7ffffffffdffffff5g35/5dg16/7fdg29/dg21/7ff7g32/5fd5f7g27/7g16/dffdg18/5g29/7fffff5g20",
  "/dg87/df7ffffffff7ffff77g11/ddfdfffdg34/dffffdg25/df7g22/dg35/ddg19/dg68/dg24/dfdg45/7",
  "g26/df7g21/"]

/-- Packed bitset 79 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask79 : Nat := sunMask% [
  "g158/77ffffb7bfffffffffbfffbf7fffff7fffbf7g19/bffffdfffffdg44/dffffbg47/dg18/5g35/7fdf",
  "f7ffffffbfffffff5fffffffffbf7ff1ffdg17/bfffffbffbg47/bg55/bg42/77fffff7b7g20/dfffff9fb",
  "dg26/bg39/7f77g16/bfff7f7fffff5ffdff1dg16/dffdg324/7f3ffffbfdfbg38/7fffff9fbg16/dg16/b",
  "g125/b7fffdbdfffffffffdg47/bffbffffdg28/bfbg51/7ffffbg11/bffffff5fffdf5ffffd1ffffdg126",
  "/dg64/bffbfff9fffffdffffdfffffdg124/7f3ffffffffdffffff5g35/5bbg15/7f9fff7g25/9fbg19/7g",
  "35/5f95f7g27/7ffffdg11/dg21/5g29/7fffff5ffdg16/7dff7g84/df7f7g25/dfdg28/bffbg39/7g22/9",
  "fffffffffbdfdbffdg18/dfffffbffbg44/bffbg11/bg20/dg11/bg10/bg48/bg21/dffffdfdbffbg18/"]

/-- Packed bitset 80 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask80 : Nat := sunMask% [
  "g157/df7ffdff7g17/7g32/dg51/dfdffddg48/dg18/5ffff5g30/7ffff7g29/7g176/77dffff7d7g71/7g",
  "24/7f77dg18/77f7g336/7g20/7g49/7ffffdffdg16/dg143/5g15/dfdg53/7g32/dg49/7fffffdg17/dg1",
  "1/7ffffdg124/7g53/7g17/7g143/7g17/7g35/7g11/7g41/5ff5g14/7ff7g32/5fd5f7g27/7g16/dg21/5",
  "ffdg26/7dffdf5ffdffffffff7ffffffffdg15/dffdg68/ddfffffffff7ffff77fdg29/dg22/dfdfdg25/d",
  "g24/ddg15/dg19/5g17/5g35/7g34/dg36/5dg85/"]

/-- Packed bitset 81 in the quad geo2r00neg z certificate. -/
noncomputable def certificateQuadGeo2R00NegZMask81 : Nat := sunMask% [
  "g159/7fffff7g14/bff7ffffffffbg23/dffffffffdg44/dg52/dg18/5g35/7fdff7g14/5fff7f7ff7bf7f",
  "f3ffdg130/bg72/dfffffbfbg27/bg41/77g22/77ffff5ff5g23/dg324/7f3ffff9fdfbg38/7fffff9fbg1",
  "6/dg16/bg125/bdfffdbdfffffffffdf7g82/bfffdf3g47/7ffffb9g17/9fffdf5fffff3ffffdg124/5fdg",
  "15/dg35/7g17/3f9fbg139/7f3ffffffffdffffff5g35/5bbg15/7f9fff7g25/9fff5fddg14/7ff7g32/5f",
  "95f7g27/7ffffdfffffffffbf9g21/5g29/7fffff5ffdg16/7dff7g84/dfff7g12/7fdg29/dg11/bffbg62",
  "/bfbfffffffbfffbg21/dfffffbg47/bg35/dg11/bg10/bbg47/bg21/dffffdfffffbg18/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R00NegZMask0
private noncomputable def m2 : Nat := certificateQuadGeo2R00NegZMask1
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R00NegZMask2
private noncomputable def m5 : Nat := certificateQuadGeo2R00NegZMask3
private noncomputable def m6 : Nat := certificateQuadGeo2R00NegZMask4
private noncomputable def m7 : Nat := certificateQuadGeo2R00NegZMask5
private noncomputable def m8 : Nat := certificateQuadGeo2R00NegZMask6
private noncomputable def m9 : Nat := certificateQuadGeo2R00NegZMask7
private noncomputable def m10 : Nat := certificateQuadGeo2R00NegZMask8
private noncomputable def m11 : Nat := certificateQuadGeo2R00NegZMask9
private noncomputable def m12 : Nat := certificateQuadGeo2R00NegZMask10
private noncomputable def m13 : Nat := certificateQuadGeo2R00NegZMask11
private noncomputable def m14 : Nat := certificateQuadGeo2R00NegZMask12
private noncomputable def m15 : Nat := certificateQuadGeo2R00NegZMask13
private noncomputable def m16 : Nat := certificateQuadGeo2R00NegZMask14
private noncomputable def m17 : Nat := certificateQuadGeo2R00NegZMask15
private noncomputable def m18 : Nat := certificateQuadGeo2R00NegZMask16
private noncomputable def m19 : Nat := certificateQuadGeo2R00NegZMask17
private noncomputable def m20 : Nat := certificateQuadGeo2R00NegZMask18
private noncomputable def m21 : Nat := certificateQuadGeo2R00NegZMask19
private noncomputable def m22 : Nat := certificateQuadGeo2R00NegZMask20
private noncomputable def m22c0 : Nat := certificateQuadGeo2R00NegZMask21
private noncomputable def m23 : Nat := certificateQuadGeo2R00NegZMask22
private noncomputable def m24 : Nat := certificateQuadGeo2R00NegZMask23
private noncomputable def m25 : Nat := certificateQuadGeo2R00NegZMask24
private noncomputable def m26 : Nat := certificateQuadGeo2R00NegZMask25
private noncomputable def m27 : Nat := certificateQuadGeo2R00NegZMask26
private noncomputable def m28 : Nat := certificateQuadGeo2R00NegZMask27
private noncomputable def m29 : Nat := certificateQuadGeo2R00NegZMask28
private noncomputable def m30 : Nat := certificateQuadGeo2R00NegZMask29
private noncomputable def m31 : Nat := certificateQuadGeo2R00NegZMask30
private noncomputable def m32 : Nat := certificateQuadGeo2R00NegZMask31
private noncomputable def m33 : Nat := certificateQuadGeo2R00NegZMask32
private noncomputable def m34 : Nat := certificateQuadGeo2R00NegZMask33
private noncomputable def m35 : Nat := certificateQuadGeo2R00NegZMask34
private noncomputable def m36 : Nat := certificateQuadGeo2R00NegZMask35
private noncomputable def m37 : Nat := (sunMask% ["g2592/"])
private noncomputable def m38 : Nat := certificateQuadGeo2R00NegZMask36
private noncomputable def m39 : Nat := certificateQuadGeo2R00NegZMask37
private noncomputable def m40 : Nat := certificateQuadGeo2R00NegZMask38
private noncomputable def m41 : Nat := certificateQuadGeo2R00NegZMask39
private noncomputable def m42 : Nat := certificateQuadGeo2R00NegZMask40
private noncomputable def m43 : Nat := certificateQuadGeo2R00NegZMask41
private noncomputable def m44 : Nat := certificateQuadGeo2R00NegZMask42
private noncomputable def m45 : Nat := certificateQuadGeo2R00NegZMask43
private noncomputable def m46 : Nat := certificateQuadGeo2R00NegZMask44
private noncomputable def m47 : Nat := certificateQuadGeo2R00NegZMask45
private noncomputable def m48 : Nat := certificateQuadGeo2R00NegZMask46
private noncomputable def m49 : Nat := certificateQuadGeo2R00NegZMask47
private noncomputable def m50 : Nat := certificateQuadGeo2R00NegZMask48
private noncomputable def m51 : Nat := certificateQuadGeo2R00NegZMask49
private noncomputable def m52 : Nat := certificateQuadGeo2R00NegZMask50
private noncomputable def m53 : Nat := certificateQuadGeo2R00NegZMask51
private noncomputable def m54 : Nat := certificateQuadGeo2R00NegZMask52
private noncomputable def m55 : Nat := certificateQuadGeo2R00NegZMask53
private noncomputable def m56 : Nat := certificateQuadGeo2R00NegZMask54
private noncomputable def m57 : Nat := (sunMask% ["g2592/"])
private noncomputable def m58 : Nat := certificateQuadGeo2R00NegZMask55
private noncomputable def m59 : Nat := certificateQuadGeo2R00NegZMask56
private noncomputable def m60 : Nat := certificateQuadGeo2R00NegZMask57
private noncomputable def m61 : Nat := certificateQuadGeo2R00NegZMask58
private noncomputable def m62 : Nat := certificateQuadGeo2R00NegZMask59
private noncomputable def m63 : Nat := certificateQuadGeo2R00NegZMask60
private noncomputable def m64 : Nat := certificateQuadGeo2R00NegZMask61
private noncomputable def m64c0 : Nat := certificateQuadGeo2R00NegZMask62
private noncomputable def m65 : Nat := certificateQuadGeo2R00NegZMask63
private noncomputable def m66 : Nat := certificateQuadGeo2R00NegZMask64
private noncomputable def m67 : Nat := (sunMask% ["g2592/"])
private noncomputable def m68 : Nat := certificateQuadGeo2R00NegZMask65
private noncomputable def m69 : Nat := certificateQuadGeo2R00NegZMask66
private noncomputable def m70 : Nat := certificateQuadGeo2R00NegZMask67
private noncomputable def m71 : Nat := certificateQuadGeo2R00NegZMask68
private noncomputable def m72 : Nat := certificateQuadGeo2R00NegZMask69
private noncomputable def m73 : Nat := certificateQuadGeo2R00NegZMask70
private noncomputable def m74 : Nat := certificateQuadGeo2R00NegZMask71
private noncomputable def m75 : Nat := certificateQuadGeo2R00NegZMask72
private noncomputable def m76 : Nat := certificateQuadGeo2R00NegZMask73
private noncomputable def m77 : Nat := certificateQuadGeo2R00NegZMask74
private noncomputable def m78 : Nat := certificateQuadGeo2R00NegZMask75
private noncomputable def m79 : Nat := certificateQuadGeo2R00NegZMask76
private noncomputable def m80 : Nat := certificateQuadGeo2R00NegZMask77
private noncomputable def m81 : Nat := certificateQuadGeo2R00NegZMask78
private noncomputable def m82 : Nat := certificateQuadGeo2R00NegZMask79
private noncomputable def m83 : Nat := certificateQuadGeo2R00NegZMask80
private noncomputable def m84 : Nat := certificateQuadGeo2R00NegZMask81

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [30834, 22224, 22286, 39794, 23978, 64942, 30868, 41973, 40409, 30857, 22562, 22791, 31249,
    24063, 23986, 22470, 31234, 256, 40421, 24081, 22588, 41996, 38497, 42008, 68990, 64018,
    41112, 41053, 31267, 38544, 31458, 42047, 17040, 7560, 147502, 81394, 25227, 147518, 40240,
    29364, 24224, 29404, 78177, 657, 42023, 39855, 40256, 22361, 107666, 31340, 84457, 84631,
    50459, 18155, 40541, 17712, 7761, 31508, 50546, 38634, 65361, 84443, 68041, 147531, 40559,
    38895, 17648, 30959, 40295, 38573, 1064, 41021, 29912, 42071, 24177, 29592, 86469, 87412,
    24543, 28105, 30901, 8079, 147547, 25727, 147553, 84522, 31520, 38906, 77134, 25303, 28008,
    8219, 46008, 30928, 60021, 38655, 40635, 147581, 42611, 34786, 19231, 31572, 61051, 38682,
    18633, 23428, 40075, 147587, 40660, 7235, 117706, 81576, 127759, 8524, 39932, 69469, 8934,
    39030, 34828, 147602, 40676, 84560, 23445, 66669, 41101, 8464, 147624, 85846, 65203, 31557,
    78365, 38930, 66353, 66781, 60944, 19702, 147641, 38770, 24401, 8545, 24428, 84579, 147653,
    10143, 147670, 147684, 147699, 40005, 34664, 147717, 147730, 79976, 79997, 11818, 66821,
    73578, 82173, 30046, 81795, 77277, 84887, 112495, 81812, 106774, 80961, 147750, 54410, 84973,
    147768, 66459, 66927, 10095, 147790, 10119, 86738, 11915, 41289, 147803, 3365, 10264, 39164,
    92983, 147821, 11556, 65579, 147836, 26311, 66598, 79503, 107384, 35207, 42062, 23608, 39267,
    147853, 10825, 147862, 79783, 147872, 2296, 66804, 52494, 64447, 9228, 87799, 66843, 69292,
    147897, 20149, 11000, 147918, 147924, 3093, 64481, 11887, 147942, 35504, 29721, 147959, 23523,
    40127, 68668, 67029, 54058, 85069, 147980, 100532, 41321, 60602, 90788, 11658, 9575, 41557,
    11687, 38856, 122367, 40167, 41576, 39964, 147987, 148001, 38879, 77539, 148029, 148044,
    148056, 82843, 148073, 148089, 106855, 148101, 12540, 40702, 148121, 148143, 12700, 148152,
    148174, 12799, 39403, 39412, 39430, 69822, 118019, 148189, 83154, 148199, 148214, 20640,
    148236, 148253, 41616, 148260, 148282, 148290, 148310, 148330, 148344, 13342, 148357, 91177,
    148369, 13411, 88840, 148389, 148410, 85347, 148425, 148437, 148458, 14638, 148473, 131918,
    148482, 64821, 148505, 148521, 70014, 148534, 144276, 147179, 148557, 75610, 148571, 148580,
    148595, 148609, 14974, 148634, 148653, 148657, 21521, 101455, 41707, 42144, 148685, 148698,
    104612, 148716, 43212, 148722, 39488, 21538, 148736, 41712, 148767, 148776, 148796, 148800,
    87010, 15684, 83633, 85426, 148825, 88998, 148842, 77807, 148856, 148870, 76193, 76217,
    148883, 89043, 58038, 41817, 39564, 148909, 148926, 148939, 16095, 39577, 148952, 39584,
    148966, 89178, 148986, 31665, 39672, 38119, 149006, 149016, 39685, 149031, 149042, 149069,
    149078, 58585, 149089, 21972, 149104, 76595, 16639, 89443, 106353, 149126, 149142, 133886,
    149160, 140210, 40397, 149177, 41955, 149196, 16752, 149215, 105802]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [16823, 6817, 75, 22341, 22398, 39784, 33960, 17129, 6955, 64992, 40780, 17416, 25123, 31229,
    7020, 38538, 44407, 30921, 40284, 6914, 31416, 459, 17194, 564, 30891, 34014, 1778, 119677,
    39873, 40508, 338, 41132, 40905, 84323, 40335, 40449, 96077, 34297, 34240, 22809, 40943,
    34284, 72675, 31436, 38599, 1252, 40445, 323, 81313, 7075, 41334, 41137, 90878, 149224, 948,
    149232, 40967, 17971, 41246, 39995, 833, 113035, 51466, 29558, 40517, 18185, 38705, 40316,
    81471, 7988, 25200, 22862, 34334, 40614, 98759, 9236, 45482, 41264, 40644, 40870, 22847, 1204,
    706, 42084, 34486, 34503, 24560, 18109, 38917, 1707, 118333, 105936, 39009, 8922, 29657,
    149261, 22737, 41228, 24293, 17852, 9038, 117693, 18970, 81759, 29932, 41194, 84529, 8727,
    60931, 99466, 34682, 96159, 40039, 38833, 23074, 35034, 10937, 85712, 20084, 9976, 84952,
    35754, 41426, 3769, 41302, 40582, 10751, 40599, 28940, 1020, 41004, 149270, 38749, 9045,
    19619, 41213, 149290, 149310, 85688, 149313, 41262, 34742, 2257, 38791, 149338, 19720, 149359,
    34755, 24665, 88063, 129632, 81186, 30017, 149370, 149382, 29832, 9942, 149399, 77321, 149422,
    11026, 98794, 3159, 3213, 84980, 41471, 41480, 35495, 41495, 149425, 74333, 39092, 149450,
    39112, 39131, 19420, 43830, 30149, 149465, 11592, 30214, 18751, 82541, 4030, 82574, 29747,
    82104, 39245, 41599, 2601, 20420, 41607, 10792, 85130, 2668, 39302, 47238, 42130, 149475,
    39338, 12624, 12662, 36068, 13360, 149497, 27289, 149516, 13564, 149535, 149549, 149559,
    101887, 149571, 149594, 81039, 149604, 149624, 149636, 5777, 149657, 112763, 41692, 149669,
    98093, 149682, 30659, 149703, 149718, 83662, 85446, 149738, 149746, 37889, 37910, 149761,
    41866, 41885, 39707, 38256, 42160, 84169, 84191, 31176, 40212, 149787, 16773]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [6790]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [28, 33951, 22369, 25034, 17066, 16923, 16985, 16934, 34268, 6898, 39899, 40232, 17602, 31304,
    78729, 484, 34564, 40482, 17670, 8637, 17282, 24072, 34539, 8368, 1418, 40018, 23376, 17300,
    33984, 19581, 68406, 7784, 19596, 23186, 25440, 1292, 7546, 39912, 19255, 20259, 12077,
    149793, 41834, 39610, 39764, 149812]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [70275, 25019, 63796, 149833, 78317, 39837, 39899, 72742, 42191, 8637, 63824, 17300, 84374,
    76992, 84351, 149849, 78668, 386, 79745, 7825, 73098, 26572, 70772, 149867, 80709, 18406,
    149883, 9686, 9297, 149901, 53609, 73558, 86640, 82189, 42260, 85039, 43552, 65306, 64601,
    84798, 83012, 149911, 76760]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [16877, 63796, 25034, 78317, 149835, 16923, 33984, 39899, 78729, 78668, 40482, 149849, 24073,
    484, 7953, 1292, 1418, 25097, 68406, 149932, 23186, 50809, 7824, 70772, 19255, 80709, 38617,
    19596, 25440, 18406, 120564, 149940, 149867, 9876, 88079, 89955, 85001, 64601, 130642, 149959,
    149911, 39610, 76760, 39764, 149812]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [16877, 16823, 25034, 25055, 22369, 75, 22398, 38482, 70608, 33960, 17129, 17066, 6955, 235,
    16923, 25097, 31229, 40284, 24021, 6912, 33984, 40232, 484, 7020, 29578, 40943, 38523, 17194,
    120564, 39868, 34297, 34240, 34014, 29499, 50809, 22809, 7075, 25883, 41137, 96077, 31416,
    30921, 31436, 1292, 17670, 29558, 459, 40335, 68406, 38578, 23186, 25440, 34334, 40482,
    149975, 31304, 17263, 323, 38599, 19581, 18910, 40316, 24560, 40472, 29466, 22737, 18185,
    18203, 38617, 7181, 1200, 25200, 22862, 34486, 24192, 41382, 84529, 9236, 23376, 38833, 29657,
    19880, 25364, 7953, 1020, 25897, 19596, 18000, 22764, 29512, 86218, 38917, 18974, 29932,
    149992, 1525, 8922, 24665, 19255, 23074, 3213, 150012, 3899, 140386, 41228, 28930, 7628,
    17971, 29695, 18481, 26409, 77159, 150025, 149310, 8727, 24612, 38791, 34682, 1770, 150039,
    9876, 66862, 88079, 20084, 118498, 150052, 30069, 150067, 40085, 3769, 85001, 23488, 10284,
    24716, 39112, 31053, 30149, 122024, 26879, 30214, 31077, 24788, 122174, 39245, 10751, 24822,
    150093, 149475, 150101, 39342, 12662, 150122, 150132, 150149, 150174, 36614, 131021, 30302,
    13360, 150190, 5853, 149657, 15062, 112763, 150203, 150219, 6223, 31628, 40349, 33216, 83662,
    150235, 27783, 149793, 37889, 67821, 37965, 39610, 149761, 150253, 150265, 150284, 39715,
    22102, 84191, 31180, 39764, 149787]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [33951, 22268, 16985, 28, 22341, 39873, 40508, 64992, 40449, 7784, 25123, 40614, 17602, 6898,
    17300, 34539, 34564, 1252, 34284, 150294, 8637, 247, 7160, 38722, 40445, 40018, 40644, 41426,
    40582, 19432, 40599, 17282, 41334, 18238, 41004, 81471, 25917, 706, 42084, 17852, 8368, 41213,
    51653, 40039, 149359, 34910, 4030, 10673, 2601, 10792, 39285, 12860, 83113, 27226, 150311,
    13564, 150335, 39707, 38256, 150349, 40212]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [6837, 23967, 22268, 16985, 17300, 25007, 7784, 25381, 6898, 180, 7192, 17282, 31289, 22978,
    8249, 29429, 8637, 44453, 247, 7160, 28631, 38722, 8368, 25157, 25195, 28059, 25917, 706,
    108821, 17852, 19128, 38821, 40039, 9302, 35034, 150353, 86664, 150372, 10217, 34910, 19432,
    31062, 10673, 2577, 2601, 10792, 39285, 108209, 150390, 12856, 149919, 27230, 69876, 150404,
    13564, 39511, 150428, 58123, 16180, 30821]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [23967, 22268, 16985, 78317, 22341, 63796, 64992, 39873, 40508, 25007, 44478, 40614, 40449,
    25381, 1252, 59824, 149232, 81759, 25123, 1306, 28631, 38722, 40445, 40644, 3159, 78729,
    95889, 41004, 69012, 81471, 42084, 17852, 41213, 51653, 40039, 149359, 150355, 84980, 40582,
    10792, 85130, 130642, 12860, 83113, 149919, 149669, 149718, 57753, 149742, 58123, 39707,
    150349]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [6837, 23967, 22268, 16985, 22341, 63796, 17300, 70604, 64992, 40449, 40508, 25381, 25007,
    44478, 7784, 31289, 44453, 1306, 28631, 40949, 40445, 51653, 40582, 25157, 22428, 95889,
    41004, 81471, 25917, 9051, 41213, 19128, 150355, 11154, 91035, 70493, 130642, 12856, 149919,
    150404, 150428, 58123, 150439, 30821]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [6817, 23967, 25019, 75, 22341, 149835, 39784, 63796, 33960, 78317, 280, 64992, 6955, 31229,
    25123, 30921, 40284, 44407, 6914, 78668, 38538, 31416, 24073, 30891, 72828, 564, 64984, 78729,
    17194, 150457, 81313, 40508, 149849, 40943, 150469, 84323, 308, 63816, 150495, 40905, 72675,
    72742, 31436, 90878, 31825, 50809, 44371, 76992, 84361, 40445, 80709, 81471, 41246, 1252,
    23186, 22764, 40614, 51466, 338, 38705, 40335, 65841, 81444, 84808, 22862, 84351, 117540,
    34503, 18109, 8384, 149232, 78421, 84480, 40644, 41228, 18018, 60035, 41132, 40449, 69113,
    59713, 60156, 79745, 84529, 150507, 19129, 41264, 22737, 41004, 7224, 18406, 42084, 24574,
    87660, 134434, 19619, 84657, 84545, 60931, 150512, 38791, 73819, 40039, 149359, 73209, 77084,
    70772, 34811, 81616, 8948, 92591, 11102, 84952, 3213, 82347, 85001, 39302, 127993, 84771,
    28940, 95889, 18306, 1020, 84511, 78637, 25200, 706, 69141, 18970, 81759, 29932, 41213, 19662,
    149883, 150531, 150546, 19720, 38833, 149867, 9297, 35034, 61072, 88063, 150355, 149370,
    84718, 9942, 53717, 65503, 150372, 46972, 118525, 41471, 35495, 41302, 41495, 40582, 149425,
    150565, 41538, 149465, 150580, 122174, 82547, 82104, 43552, 39245, 41599, 65306, 20420, 3629,
    64601, 85130, 47238, 82140, 85885, 82862, 82873, 12624, 36068, 130642, 150604, 150613, 88656,
    91142, 85911, 149911, 150628, 27289, 150643, 150664, 80380, 150682, 150694, 150712, 150725,
    104424, 149624, 150736, 150765, 150779, 149657, 150791, 150805, 150829, 114888, 150842, 85399,
    85446, 150863, 85474, 150873, 150880, 133972, 84191, 76760, 59018]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [70275, 39899, 17129, 25068, 63824, 50355, 84407, 847, 84470, 34240, 734, 73098, 459, 17139,
    41137, 34334, 38755, 8727, 26572, 39009, 42260, 82079, 62053, 386, 40870, 1778, 73114, 81495,
    38749, 149940, 149290, 85688, 24665, 84692, 8987, 85712, 82189, 3159, 24716, 82574, 2668,
    39338, 12662, 83012, 85332, 83470, 83662, 150899]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [25055, 22398, 25034, 17129, 25068, 7020, 96077, 847, 73078, 25181, 34014, 25440, 34240, 1707,
    38599, 41137, 113035, 29558, 73001, 948, 150922, 39009, 42260, 22809, 1778, 86344, 25471,
    81495, 34334, 34486, 149940, 8727, 38956, 34742, 150938, 24665, 81186, 10939, 77321, 77339,
    3159, 150958, 3769, 24716, 82574, 41607, 2668, 150101, 39338, 12662, 101887, 149594, 81039,
    5777, 83662, 58123]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [70275, 77891, 70608, 63729, 50355, 39899, 44277, 16941, 70604, 84407, 34240, 59761, 44387, 374,
    43444, 65932, 41137, 73114, 84470, 78350, 73098, 38755, 150922, 62053, 44329, 40870, 76897,
    81495, 51242, 96101, 38749, 81730, 26572, 23101, 82189, 84905, 79653, 42260, 20409, 82079,
    39342, 85299, 85332, 110331, 150973]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [77891, 25007, 25055, 22398, 63729, 25034, 50355, 73078, 44305, 25181, 150990, 374, 59900,
    150922, 108947, 47294, 26572, 79585, 51621, 82185, 42260, 23171, 34334, 51242, 151002, 151013,
    114920, 38749, 81730, 38956, 45822, 10939, 77313, 77339, 151038, 52793, 151044, 46270, 67058,
    79487, 2668, 39342, 110331, 56665, 151070, 111503, 77783, 150899, 151079, 151099]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [23967, 25055, 25034, 25019, 22341, 25007, 22398, 63796, 78317, 70608, 235, 63879, 64992, 25123,
    31229, 30921, 31408, 40508, 78729, 34270, 150495, 72675, 44478, 50677, 25181, 22809, 25883,
    23186, 50809, 40445, 151108, 81471, 51466, 65026, 68462, 29558, 68406, 28631, 19596, 25440,
    7824, 149232, 484, 95889, 41004, 65841, 22764, 24560, 151125, 41228, 1306, 25381, 42084,
    69113, 59713, 51653, 108947, 150938, 35390, 52912, 28930, 7953, 87678, 86344, 25471, 18406,
    19619, 151143, 150922, 81734, 29969, 150546, 73819, 149359, 26039, 29657, 81762, 61072,
    151164, 150355, 151171, 149399, 61654, 84952, 66468, 52257, 118525, 53795, 66957, 149429,
    106067, 151189, 96844, 150586, 113947, 74127, 141139, 39302, 90704, 78637, 25200, 18970,
    41213, 38956, 2251, 24612, 8903, 151207, 32214, 149867, 107218, 129632, 149370, 10939, 66862,
    149422, 77339, 26628, 89955, 115701, 89977, 151038, 151218, 85001, 40582, 86760, 98223, 62004,
    151237, 30190, 151253, 151275, 121596, 112575, 122174, 151289, 41607, 64601, 85130, 2668,
    91035, 24822, 12084, 71358, 82140, 82630, 79144, 116037, 54894, 70493, 151306, 151325, 12611,
    151342, 151359, 36064, 130642, 151363, 12860, 90381, 88656, 103573, 150132, 151377, 150149,
    149919, 13403, 55667, 150404, 27289, 5063, 56665, 75445, 151392, 151412, 81039, 149624, 5853,
    101436, 151424, 112763, 151452, 149669, 111503, 114888, 150842, 151458, 149718, 57753, 144899,
    111831, 58123, 151479, 150873, 151079, 76760, 58922, 151489, 151099, 151509]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [75, 65812, 149835, 6955, 6914, 33960, 31304, 7020, 17129, 280, 40284, 44407, 17194, 40232,
    80686, 38523, 149849, 25068, 90878, 72742, 40316, 40943, 96077, 564, 31791, 150457, 308,
    40614, 113035, 40644, 31436, 338, 38599, 38722, 81444, 34486, 151533, 34014, 22737, 18185,
    40335, 38617, 22862, 34334, 38917, 81759, 84529, 1525, 40039, 70772, 3213, 10751, 38705,
    64269, 40449, 41137, 38578, 59824, 69141, 149310, 8727, 60931, 38791, 19720, 24665, 38833,
    109100, 107281, 9876, 88063, 82212, 35495, 18747, 151543, 150101, 82862, 82873, 39342, 12662,
    151560, 122763, 150190, 149549, 149559, 149657, 150805, 85446, 39610, 150880, 84191, 149787,
    59018]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [75, 65812, 6955, 6914, 17129, 31304, 65800, 17263, 25097, 70604, 17194, 40232, 17066, 44407,
    38523, 81446, 25068, 40316, 7505, 17670, 27955, 18185, 40335, 40949, 96098, 34014, 25364,
    40449, 149975, 1412, 23376, 31436, 22737, 22428, 23164, 23176, 22862, 34334, 28204, 84529,
    1525, 3213, 26794, 150012, 151570, 151543, 95983, 19581, 64269, 68815, 38617, 41137, 7181,
    38578, 25897, 34578, 59900, 38917, 18481, 149310, 151598, 8727, 38791, 40039, 24665, 107281,
    129919, 77300, 118498, 66890, 11154, 150067, 35495, 115605, 18747, 35606, 71222, 10751, 39263,
    140386, 149475, 150101, 82862, 12662, 151608, 151621, 131021, 150190, 151640, 150682, 150731,
    151655, 151677, 39610, 150253, 84191, 39764, 149787]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [63729, 77891, 75, 6955, 280, 33960, 6914, 70604, 80686, 72828, 44407, 90878, 564, 31436, 81444,
    40905, 84361, 31825, 44371, 70707, 150469, 40614, 40644, 44305, 308, 18185, 73078, 151681,
    84480, 151533, 338, 38705, 84808, 34334, 127348, 34503, 151002, 73001, 84529, 70772, 3213,
    151044, 84771, 64056, 22737, 65966, 120721, 151013, 114920, 8384, 38917, 81759, 77159, 38791,
    19720, 38833, 88063, 69522, 11102, 114514, 12070, 77442, 141118, 82862, 82873, 39342, 91142,
    151703, 151560, 150682, 151719, 85399, 77783, 57826, 85446, 150880, 58866, 84191]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [70275, 63729, 77891, 22331, 25068, 44407, 70926, 31791, 31825, 70604, 44305, 17263, 70707,
    24293, 81446, 40614, 96098, 151740, 64075, 76923, 151002, 151598, 64056, 27955, 40316, 112371,
    86489, 34334, 127348, 151044, 23164, 64269, 50540, 34578, 61293, 81495, 65966, 18004, 24665,
    151759, 3212, 24794, 18792, 151762, 12070, 77442, 82875, 151703, 151560, 88931, 151788]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [25007, 23978, 25034, 25055, 23967, 68968, 22487, 28885, 70608, 31304, 44453, 70604, 29364,
    29391, 59489, 17300, 40861, 28906, 28394, 65800, 6973, 22445, 25181, 16945, 17040, 25199,
    7160, 40232, 41053, 29466, 28059, 22361, 25364, 484, 25430, 107666, 7181, 28631, 25381, 34578,
    19596, 84617, 98146, 25200, 86344, 25933, 28930, 38906, 18004, 18402, 25725, 50780, 25484,
    40949, 151806, 23164, 25883, 106619, 31289, 25568, 25533, 7747, 31340, 29404, 7428, 40942,
    90682, 34073, 40256, 40316, 34019, 69034, 17662, 64075, 64269, 38573, 50909, 29440, 34341,
    17670, 24293, 29429, 25303, 66645, 34354, 8368, 40295, 151819, 25562, 29526, 84826, 24574,
    60238, 106393, 66156, 32006, 17698, 84393, 18093, 34306, 8357, 96098, 8236, 38617, 22945,
    25600, 25741, 7459, 25344, 25751, 149290, 147581, 29964, 113851, 151828, 35285, 26479, 26039,
    51637, 117676, 29780, 9641, 81505, 149992, 28761, 137847, 28914, 26442, 26000, 2873, 2926,
    113610, 151852, 151865, 38791, 25666, 106666, 23376, 8922, 151886, 34818, 26050, 151889, 9039,
    19677, 129582, 98237, 151907, 35279, 151931, 10909, 106649, 64411, 151941, 26535, 8903, 66800,
    46008, 24665, 61055, 91351, 23074, 109100, 9800, 107218, 25819, 25826, 109254, 11154, 53763,
    26767, 10129, 71270, 19357, 30093, 29721, 107375, 109497, 30237, 26921, 106807, 112575, 42102,
    151955, 35678, 23600, 39285, 12080, 71358, 151968, 127743, 99333, 52029, 92106, 151993, 25803,
    19880, 152007, 107281, 26134, 151171, 106772, 149401, 26628, 107067, 152025, 3093, 115701,
    107783, 152036, 11221, 54426, 152050, 106427, 11267, 24686, 67006, 149425, 53923, 9518, 31389,
    11939, 152078, 107328, 98223, 35857, 67029, 26879, 20395, 149465, 30199, 151570, 150586,
    152081, 35624, 24460, 106794, 35652, 70464, 107610, 53310, 152096, 152123, 66598, 10645,
    26944, 64578, 41557, 151543, 26331, 29038, 67094, 85130, 9607, 108209, 29763, 66329, 109081,
    152135, 129632, 30021, 19993, 86664, 9449, 78977, 80961, 25865, 92420, 35494, 28979, 30103,
    10236, 96816, 106067, 10284, 10295, 107792, 152159, 69620, 92904, 66118, 99648, 26260, 18663,
    11414, 26846, 71594, 30163, 11529, 102561, 26903, 23121, 102952, 77113, 38879, 99761, 43877,
    152169, 8932, 23428, 2407, 66957, 32726, 152185, 85155, 103211, 152204, 152216, 152233,
    152252, 152271, 106824, 152274, 152300, 152309, 12460, 152325, 152346, 88466, 148073, 152365,
    152374, 152385, 12728, 152406, 55167, 152418, 152436, 152455, 71875, 152469, 36226, 36263,
    152483, 152510, 36277, 90381, 39430, 150122, 152527, 103573, 152528, 36362, 152552, 152560,
    152591, 152593, 152613, 152633, 152653, 152656, 55578, 152682, 152699, 152705, 36589, 127035,
    152733, 152743, 152760, 148369, 106890, 36655, 152771, 152795, 152815, 79228, 152816, 69876,
    150404, 106911, 149516, 98368, 67306, 152834, 152860, 113518, 113523, 152879, 152883, 152905,
    71988, 110491, 152918, 152931, 152947, 152961, 93570, 152988, 103795, 153002, 153023, 153027,
    153051, 153071, 153081, 153100, 13892, 153119, 48215, 27415, 48262, 153132, 153137, 153157,
    32833, 153172, 93902, 153194, 44084, 153209, 30399, 153227, 5493, 153243, 29043, 153259,
    153272, 153294, 153310, 153312, 78475, 153335, 30447, 107135, 107684, 153351, 111133, 153372,
    69970, 153389, 67518, 153398, 153417, 106465, 153435, 149535, 151640, 153441, 64827, 111288,
    94263, 148505, 151655, 153464, 153473, 153497, 153519, 107517, 132120]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [149624, 112977, 153533, 14882, 5853, 5878, 148563, 153542, 153554, 101405, 111417, 153581,
    153596, 37430, 153610, 14989, 15033, 153624, 153646, 114866, 123654, 153658, 153671, 111503,
    15155, 153686, 153703, 27589, 40349, 37545, 153715, 153743, 123804, 153750, 153762, 104810,
    153778, 153797, 153813, 153828, 153850, 153859, 153883, 153897, 153906, 57404, 153922, 153937,
    106523, 153955, 153968, 153989, 154012, 65722, 154018, 154045, 154060, 21677, 154077, 49202,
    154093, 154109, 154123, 154136, 98666, 21707, 154158, 154170, 30631, 154188, 154196, 113008,
    154214, 27723, 15674, 154232, 154248, 154260, 27754, 154283, 111765, 154296, 154315, 154328,
    154348, 154364, 144899, 150428, 83764, 154372, 105275, 105288, 15975, 154385, 16030, 27783,
    154415, 154419, 16136, 16156, 27805, 58123, 154442, 95434, 67811, 83891, 150284, 154460,
    30777, 84017, 154467, 63698, 154494, 154498, 151079, 27899, 67903, 124646, 84193, 22126,
    154520, 154532, 30821, 154558, 154567]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [30834, 30868, 6837, 30857, 22268, 22286, 25118, 22398, 33960, 23986, 31249, 31204, 22791, 6914,
    24081, 256, 17066, 25157, 30921, 42047, 31229, 29578, 17186, 38523, 25097, 31267, 17263, 6929,
    25068, 323, 22809, 38544, 22588, 22428, 247, 31458, 7784, 65973, 25225, 7726, 22470, 7123,
    34053, 7560, 7231, 7503, 141237, 24224, 72713, 78222, 7736, 17712, 24515, 22764, 154584, 8249,
    22864, 96021, 77933, 29558, 8301, 8431, 34431, 26374, 7761, 68462, 7075, 66266, 7235, 50809,
    8139, 59819, 28008, 154606, 29182, 18910, 31508, 23186, 25440, 8305, 29512, 25635, 31520,
    22737, 25253, 25897, 17999, 1064, 7210, 25707, 25917, 25471, 108821, 38655, 29711, 154617,
    8458, 18203, 23176, 81495, 29695, 22978, 40635, 60798, 29932, 38930, 19128, 154633, 8542,
    32122, 9236, 38682, 154655, 39030, 9302, 10077, 147987, 39277, 149932, 24543, 29912, 41382,
    9051, 1525, 8727, 154660, 150499, 19149, 24612, 24401, 38821, 8869, 154679, 73798, 23345,
    1774, 23370, 26574, 29657, 18633, 25683, 9876, 10939, 66862, 154703, 31317, 150372, 10095,
    30069, 147684, 26202, 40085, 35504, 11298, 11343, 26786, 150012, 92487, 31077, 71222, 10599,
    93024, 11673, 10753, 11786, 9588, 2686, 50546, 18974, 26409, 71381, 9660, 34700, 29969, 99431,
    19702, 8572, 106549, 65104, 19255, 19912, 9870, 98289, 28973, 154708, 81795, 73600, 112495,
    81812, 70397, 20149, 77339, 11000, 147918, 26655, 26668, 11826, 150052, 89977, 151038, 26711,
    154734, 11854, 147790, 154747, 154763, 26739, 136661, 11898, 93252, 39046, 128806, 30127,
    19370, 154776, 29000, 26275, 11461, 122024, 3524, 20368, 99695, 26884, 24756, 109157, 12030,
    87461, 74109, 107384, 28268, 11687, 29739, 2577, 10751, 20420, 82118, 39263, 2668, 24822,
    154794, 91043, 74526, 154802, 4173, 30278, 150390, 35985, 150101, 147038, 154819, 12662,
    154847, 12829, 12856, 39420, 12984, 110215, 85909, 149919, 13403, 88830, 27230, 13451, 27250,
    23688, 27289, 85347, 148458, 154851, 154867, 154888, 139516, 30548, 30568, 154900, 5988, 6031,
    154922, 15062, 39488, 154940, 21538, 31628, 29072, 154959, 29093, 154975, 27663, 15532,
    154978, 155003, 15562, 27709, 30644, 83633, 155014, 155034, 155041, 155057, 155076, 21742,
    16117, 16180, 39610, 151479, 149069, 16566, 30790, 16639, 150439, 133886, 22102, 31176, 39764,
    95759]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [6817, 22224, 16823, 16853, 16877, 22249, 64942, 24021, 16985, 16911, 17282, 75, 22369, 7020,
    6953, 31234, 6992, 34240, 6906, 22667, 31436, 41112, 459, 29413, 31451, 7513, 38895, 31348,
    42023, 7599, 29592, 180, 42008, 34014, 18185, 64275, 7192, 95853, 18155, 30901, 8351, 31475,
    150039, 8611, 10028, 136116, 10792, 1200, 17587, 1292, 18396, 34334, 8007, 18481, 149310,
    18572, 9228, 23394, 39932, 8637, 20084, 11184, 10217, 9560, 10673, 40167, 29747, 24491, 26998,
    31592, 12467, 148389, 13564, 37395, 31138, 155091, 49510, 148842, 21972]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [6817, 22224, 16823, 6813, 16853, 24021, 22249, 31189, 6906, 25128, 22341, 22331, 25141, 7016,
    31234, 6992, 95812, 16890, 17282, 22667, 17092, 7397, 7378, 155118, 8125, 6953, 17276, 31362,
    7599, 7513, 459, 22542, 22830, 31348, 7057, 27955, 7092, 18380, 137714, 28092, 8007, 8351,
    31475, 7897, 99235, 10028, 23108, 17228, 1292, 17748, 22779, 29629, 25328, 25244, 8089, 8684,
    18481, 18572, 29985, 19766, 23394, 26170, 11184, 3874, 9560, 29012, 26991, 4118, 12467, 30318,
    13564, 14619, 15004, 30587, 155128, 6635, 21756]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [22224, 16823, 41973, 22369, 64942, 22249, 24021, 63796, 22341, 25141, 64992, 7016, 6955, 31234,
    16911, 64018, 95812, 235, 41112, 78177, 7098, 34334, 42023, 7505, 72983, 34014, 27955, 1306,
    38895, 31348, 112371, 31451, 29592, 31475, 149310, 42008, 50459, 90704, 18380, 78637, 42071,
    59900, 18155, 24177, 150039, 155140, 3300, 3899, 51102, 95889, 41004, 64275, 17587, 33763,
    28204, 30901, 18481, 51746, 9228, 39932, 81762, 20084, 10032, 52257, 52819, 23108, 52861,
    62004, 147980, 40789, 24491, 109523, 93081, 91035, 12467, 148089, 155159, 155168, 148389,
    148482, 150682, 155187, 155201, 31138, 148842]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [22224, 16823, 6813, 16853, 24021, 22249, 31189, 63796, 6906, 22341, 22331, 28432, 25141, 6992,
    95812, 22667, 17088, 28404, 22830, 115131, 8125, 6953, 22542, 17748, 7895, 50729, 31348, 8007,
    28531, 19766, 155140, 17228, 27955, 7098, 51102, 50540, 18380, 60021, 51253, 59900, 72983,
    18155, 31475, 51746, 69522, 23108, 155224, 113947, 93081, 50459, 33763, 31362, 22779, 25244,
    8351, 8684, 18572, 99369, 23394, 39932, 155243, 51891, 26170, 10028, 10034, 114532, 134750,
    52257, 3874, 53049, 9560, 10673, 109521, 54325, 91035, 26991, 155254, 70816, 77627, 155270,
    56665, 94316, 104524, 30587, 155285, 150239]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [6817, 6837, 22268, 16853, 22249, 25019, 6857, 22398, 22341, 22331, 22315, 6906, 31189, 17228,
    25118, 22791, 16890, 28404, 23986, 135884, 25097, 17263, 25068, 160, 22667, 6992, 28432,
    25141, 17066, 27955, 7098, 25128, 25157, 155303, 22809, 17186, 17024, 22680, 7123, 22542,
    6929, 323, 22428, 22737, 18881, 25711, 17088, 22728, 78222, 7736, 7503, 7296, 22830, 26374,
    102183, 25225, 7726, 18910, 25550, 1064, 7599, 50809, 66266, 155313, 25897, 17777, 7231, 7852,
    7560, 534, 17541, 25253, 7797, 28479, 25316, 59900, 7761, 33747, 883, 7210, 22764, 7267,
    22517, 22864, 147518, 8139, 18303, 29558, 8125, 25405, 17748, 554, 17402, 747, 28698, 25244,
    19040, 24401, 51102, 23176, 24543, 18380, 23186, 7233, 7260, 25471, 113306, 22779, 84523,
    8007, 17862, 28719, 18140, 17925, 26388, 8305, 2228, 28531, 25687, 98297, 9385, 8269, 25440,
    25917, 7333, 102109, 28665, 28685, 25328, 102148, 25635, 8249, 7895, 77019, 25973, 28749,
    25998, 25775, 8835, 64235, 19128, 18572, 60965, 25649, 155333, 8542, 106633, 19766, 9870,
    155358, 25850, 68392, 26819, 10633, 8351, 71072, 41212, 78389, 9671, 1988, 113839, 155375,
    155377, 8807, 9155, 25785, 150499, 52075, 155392, 73798, 1774, 9236, 155415, 23394, 24428,
    9274, 68492, 26070, 10937, 9395, 154708, 73600, 26619, 102756, 11000, 26668, 106694, 26170,
    136116, 89977, 10056, 9474, 23108, 26213, 109369, 3874, 29000, 26279, 10437, 26294, 9560,
    24756, 12030, 23583, 10599, 2577, 20420, 10753, 155425, 2668, 26364, 9588, 22978, 8149, 8684,
    26409, 155447, 155465, 8727, 26431, 1920, 155485, 115186, 32414, 26481, 26509, 99369, 52127,
    155243, 51571, 9835, 19963, 130180, 9892, 66862, 155498, 26159, 26655, 109117, 26701, 10028,
    26711, 10095, 102818, 147790, 26739, 52257, 52797, 92444, 52819, 39046, 71524, 11298, 19370,
    26786, 64518, 20329, 61875, 53049, 11454, 26859, 102881, 28585, 20360, 52344, 26931, 28268,
    10673, 10751, 93048, 26991, 4118, 26998, 155254, 103161, 12250, 103272, 12381, 4153, 155512,
    28786, 27180, 155526, 12888, 13403, 27230, 27250, 116477, 106913, 13700, 13740, 27343, 137056,
    79330, 21118, 21253, 155536, 14199, 72066, 126242, 28876, 37288, 106958, 27440, 155565, 23731,
    97084, 155581, 14442, 14470, 5741, 107702, 104283, 155187, 14838, 155598, 15214, 112787,
    107538, 107002, 104785, 15346, 155128, 23826, 21641, 154959, 27623, 155612, 100676, 6535,
    27663, 154978, 155622, 15562, 27709, 33910, 29111, 155645, 155650, 155034, 76325, 95327,
    16117, 155675, 27835, 105615, 16566, 16581, 16661, 27912, 112289]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [30834, 2, 6813, 22215, 22286, 6875, 16823, 31204, 7397, 7016, 22588, 17276, 16965, 6983, 31249,
    6912, 28174, 25081, 22967, 29629, 8458, 31229, 31267, 477, 17967, 950, 19149, 247, 7075,
    31458, 7784, 87425, 68462, 8406, 18481, 9686, 38930, 24612, 23345, 9845, 10032, 26202, 134617,
    23145, 27010, 12211, 12467, 13379, 88830, 27244, 27510, 15004, 27610, 29093]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [2, 6813, 22215, 27927, 28376, 6875, 22651, 25081, 6983, 28422, 28452, 17105, 16965, 17240,
    28546, 7282, 28480, 247, 22714, 7882, 28174, 28509, 17181, 28521, 22967, 87425, 23220, 3025,
    477, 7075, 28573, 17967, 60088, 155690, 28731, 8458, 107051, 9845, 28598, 22616, 28645, 17881,
    25510, 105826, 9686, 1525, 8718, 26461, 9183, 9743, 9744, 24612, 26522, 32285, 52676, 11184,
    32573, 26202, 20368, 26313, 12211, 103375, 28774, 28811, 27244, 13584, 28845, 28860, 14037,
    14651, 104321, 94371, 27610]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [30834, 2, 28376, 6813, 22286, 22215, 63796, 7397, 16965, 28480, 25081, 60021, 31249, 6983,
    67986, 29182, 28452, 28174, 28509, 31267, 28731, 8458, 31458, 42047, 28573, 22967, 154606,
    68428, 50540, 33763, 81495, 31451, 38930, 9744, 24612, 23345, 106719, 10034, 136661, 134617,
    155224, 107105, 28774, 110285, 88830, 94483, 155710]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [2, 6803, 22215, 28376, 72369, 25081, 6983, 59281, 28422, 16965, 60021, 28480, 28452, 31229,
    22714, 7282, 67986, 102113, 31249, 28174, 28509, 29151, 18045, 22967, 87425, 60088, 28573,
    68428, 29185, 28645, 31451, 155690, 28731, 59910, 91886, 33735, 70863, 107051, 3025, 84927,
    53695, 70707, 31458, 22616, 17967, 155719, 51164, 17885, 25510, 32027, 105826, 102332, 26114,
    113404, 32285, 52676, 79742, 106719, 31317, 10034, 32573, 107105, 28598, 26313, 71336, 29011,
    103095, 106846, 103375, 27244, 28845, 155731, 114749, 155755, 28860, 106153, 104321, 94483,
    98516, 27610]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [30834, 64942, 30868, 22341, 63796, 22286, 22398, 31249, 28404, 64992, 256, 24081, 42047, 31229,
    25068, 7123, 70707, 31458, 30921, 95812, 22809, 22428, 31267, 17263, 81394, 65973, 22667,
    7560, 25227, 155771, 112371, 50677, 68406, 24123, 34270, 22864, 29182, 22826, 22764, 147502,
    1064, 18380, 7708, 31791, 68462, 29558, 50459, 1306, 34209, 50809, 51150, 59900, 29711, 95983,
    68815, 50540, 23186, 33763, 7260, 51253, 155778, 18155, 65361, 102150, 66266, 26374, 41004,
    90704, 81495, 41021, 42071, 31451, 108823, 28008, 29695, 72983, 154606, 7824, 27955, 51102,
    31508, 50546, 31348, 25440, 51466, 7098, 7953, 69012, 78637, 7235, 25471, 1801, 151125,
    127759, 38930, 149359, 32214, 155140, 40660, 70626, 50729, 60021, 71072, 78389, 81734, 154660,
    69453, 29969, 155333, 150546, 147730, 107755, 155799, 35390, 10034, 136661, 52912, 122093,
    31073, 87461, 113947, 126978, 39267, 26364, 149932, 18974, 79781, 155810, 66353, 24612,
    155829, 51746, 23345, 64447, 102286, 32033, 39932, 29657, 98944, 155853, 151759, 151164,
    68392, 66862, 73600, 81812, 147897, 149422, 3051, 113914, 147750, 3212, 151038, 134750, 10095,
    154763, 73889, 147684, 52797, 52813, 53795, 3300, 35504, 52861, 3365, 150012, 155867, 35579,
    12030, 23583, 121596, 74109, 155880, 53387, 93048, 93081, 91035, 9660, 108865, 151598, 38956,
    24401, 24428, 19912, 80930, 101656, 73578, 112495, 80956, 77300, 11000, 113404, 147918, 79001,
    54410, 89977, 26711, 114532, 73857, 147790, 11182, 52257, 93252, 52819, 146564, 26213, 147959,
    155901, 107811, 29000, 26275, 53049, 107357, 155224, 18747, 28268, 11687, 109521, 155908,
    4275, 155934, 82843, 151306, 148103, 55040, 155944, 155960, 147038, 130642, 151363, 12755,
    155971, 155182, 155985, 156013, 83013, 151608, 12829, 12888, 83154, 88656, 151377, 36460,
    64690, 148310, 148344, 85909, 67258, 13403, 88830, 23688, 83522, 90826, 156021, 156036, 56665,
    156051, 151412, 30568, 6096, 155201, 156078, 150842, 107900, 156095, 156096, 40730, 156118,
    156141, 139735, 57507, 156151, 154975, 27655, 154978, 111705, 155003, 156173, 27709, 156190,
    88998, 76164, 156193, 156210, 155285, 156225, 156252, 30704, 37860, 148952, 156256, 156282,
    156297, 156313, 149126, 156325, 133886, 156336, 58922, 16722]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [39794, 41973, 30857, 6837, 22224, 22268, 25019, 22791, 235, 65812, 23986, 25141, 38523, 6955,
    17186, 25157, 31234, 63879, 40508, 17066, 44478, 25253, 31204, 115131, 78177, 7726, 96021,
    22470, 25097, 42008, 38895, 24224, 42023, 25711, 156358, 155114, 68041, 23176, 7761, 72675,
    22978, 9236, 22588, 64018, 34014, 7075, 38544, 25897, 81471, 25917, 59819, 8431, 30901, 77019,
    155447, 1525, 19128, 106633, 81762, 151044, 26794, 40789, 141139, 41112, 95889, 24543, 42084,
    69113, 154617, 25635, 26409, 51653, 8727, 66781, 1774, 151207, 9228, 39030, 20149, 77339,
    151218, 26739, 86738, 128806, 115605, 20368, 147980, 109157, 151275, 10751, 2668, 9588,
    150390, 150101, 155159, 154847, 156383, 71952, 151621, 148268, 13301, 156384, 55667, 148389,
    27289, 156406, 85347, 148458, 148486, 155187, 139516, 148534, 15062, 39488, 154940, 31628,
    156417, 139807, 148842, 155034, 39610, 16566, 16639, 150439, 22102, 39764, 95759]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22249, 30857, 6837, 22331, 22268, 25141, 17228, 22791, 25118, 17186, 23986, 22542, 17066,
    17088, 50521, 34053, 115131, 25157, 28480, 155118, 22470, 154584, 8125, 22978, 18303, 156441,
    25244, 25097, 38523, 25253, 71111, 32070, 24515, 25550, 7231, 25711, 42023, 96021, 156358,
    8139, 8249, 78222, 7736, 7761, 25897, 61289, 33696, 77933, 84523, 28731, 8305, 7895, 28749,
    9744, 19128, 9236, 84491, 8619, 28573, 81471, 24543, 25917, 86489, 31362, 8727, 64235, 99431,
    154633, 99235, 99369, 149901, 106719, 136116, 26786, 54287, 10753, 22588, 22737, 18910, 23176,
    7210, 26409, 155447, 147641, 8542, 32122, 8572, 1774, 23370, 155243, 51891, 98289, 26655,
    26170, 154747, 26739, 11898, 74267, 40582, 128806, 23108, 66200, 20329, 20368, 26884, 9560,
    40789, 107105, 93024, 10751, 20420, 11786, 2668, 54325, 24822, 26991, 9588, 156452, 106846,
    30278, 28786, 154819, 156477, 154847, 156485, 156384, 27250, 155270, 156406, 155187, 30548,
    156510, 15062, 154940, 21538, 112787, 154959, 43357, 156524, 57692, 83671, 156542, 155034,
    156559, 21742, 16117, 16566, 16639, 150439, 22102]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [70275, 39794, 78317, 23986, 22224, 22331, 25019, 63879, 50521, 40508, 115131, 24224, 78177,
    22470, 87635, 84443, 59751, 44305, 42008, 67986, 76923, 40614, 155114, 40421, 38497, 479,
    151002, 68041, 30901, 44478, 32070, 44985, 61293, 86489, 42084, 117539, 156573, 8619, 38634,
    38895, 81471, 25917, 22860, 156591, 156604, 84522, 149232, 117706, 151143, 151740, 40789,
    141139, 41220, 87678, 156614, 81762, 46948, 151218, 86760, 96844, 20368, 147980, 156634,
    12000, 74058, 65579, 151275, 151762, 122367, 74127, 64601, 82875, 156477, 148268, 55667,
    156645, 148389, 27289, 88931, 87116, 148842, 111780, 156669, 151788, 156672, 156699]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [31747,70275,2]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [31747, 2, 28376, 6857, 63796, 22315, 25019, 17228, 22341, 70665, 22331, 22680, 63853, 102090,
    25081, 7098, 102079, 27955, 16890, 25068, 67986, 22428, 22667, 50459, 22542, 70707, 17088,
    107175, 25157, 16965, 28480, 25097, 31458, 34270, 31229, 66266, 102183, 25711, 28479, 22517,
    7316, 98922, 7736, 50540, 86489, 156719, 59900, 32027, 64984, 26374, 113306, 96021, 17402,
    155690, 28731, 59910, 7123, 68428, 106534, 31451, 50521, 22826, 51102, 25897, 534, 554, 8170,
    68462, 8305, 28531, 22728, 51340, 112371, 98966, 17885, 99000, 156721, 53524, 59980, 18212,
    71111, 25405, 18045, 60021, 28719, 51376, 9082, 25775, 64235, 69453, 52075, 51746, 52127,
    107755, 106722, 23176, 28621, 60269, 7644, 24543, 61289, 7260, 156741, 107051, 113839, 8803,
    51527, 26481, 19128, 113377, 60965, 155333, 156754, 102385, 105898, 9870, 101656, 10937,
    25850, 68392, 81812, 11002, 113404, 52676, 26819, 107811, 54043, 10437, 41321, 35579, 54287,
    81108, 93048, 54325, 93081, 93095, 7967, 8269, 32070, 33747, 70329, 18380, 7210, 23186, 42071,
    42436, 9088, 156776, 92224, 156788, 107251, 66353, 73798, 99369, 9835, 26070, 115493, 130180,
    69489, 73600, 77287, 79742, 26655, 106719, 10034, 3212, 92731, 52797, 11898, 93252, 52819,
    35504, 155901, 107322, 64518, 113446, 3996, 156808, 102881, 28585, 107357, 52344, 155224,
    54152, 40789, 107105, 31073, 78500, 74105, 102614, 12052, 102634, 155425, 102999, 26364,
    116477, 28845, 13740, 141529, 156828, 114749, 156845, 156856, 156864, 156882, 156896, 21158,
    104023, 104064, 104082, 104125, 99995, 155581, 14442, 37343, 156915, 5737, 104283, 156942,
    149539, 155187, 156957, 156974, 156991, 156510, 80567, 156998, 98516, 107538, 100063, 68524,
    27611, 104785, 33093, 104869, 157011, 23826, 63350, 27623, 107912, 156141, 100676, 27633,
    156151, 97235, 27663]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [6803, 22268, 6837, 22398, 17263, 22737, 42047, 29182, 7296, 160, 17186, 1064, 102113, 28087,
    18910, 7761, 25225, 17541, 25998, 22809, 883, 22864, 8149, 31267, 22764, 7333, 157035, 100735,
    154606, 65397, 65230, 32414, 24401, 1774, 19969, 47373, 10753, 7852, 26388, 26429, 1920, 9155,
    8835, 34971, 32102, 23326, 24612, 8542, 23345, 19766, 98297, 151164, 147790, 73889, 26275,
    20329, 26859, 87957, 20360, 122093, 23583, 10633, 20420, 2668, 39277, 9588, 93557, 155536,
    14199, 157040, 56665, 104524, 157063, 6405, 15346, 43357, 27709]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [6803, 22268, 22215, 6845, 6906, 28422, 17263, 107662, 6983, 102113, 7296, 160, 25225, 28087,
    28509, 31241, 65828, 18881, 22864, 8149, 1774, 105823, 59281, 42047, 22616, 883, 7333, 100735,
    72883, 22809, 31990, 22764, 59799, 105826, 32400, 24401, 3025, 66818, 19309, 19969, 10753,
    17024, 79615, 7233, 107091, 1920, 9182, 2228, 8542, 98297, 26114, 47373, 26159, 32285, 106694,
    32573, 109431, 87957, 26294, 10633, 71336, 32345, 9588, 93557, 21253, 99962, 27440, 107487,
    104524, 94483, 6405, 107018, 15346, 27709]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [6803, 22398, 59389, 22286, 63816, 107662, 63993, 59281, 42047, 29182, 22588, 65784, 78637,
    31241, 65828, 25227, 28087, 72883, 59147, 31267, 157035, 65866, 66065, 32414, 50482, 65943,
    68406, 1306, 7333, 119812, 68993, 51460, 65230, 19912, 66818, 24123, 90712, 1291, 22764,
    26429, 65397, 113339, 9182, 32102, 24612, 24401, 8542, 71207, 53548, 80930, 151164, 96503,
    19969, 109232, 147897, 86545, 35390, 73889, 66942, 66211, 43699, 92868, 66234, 26279, 109431,
    157080, 107838, 113486, 122093, 151762, 74984, 157102, 93557, 157116, 157132, 157143, 14088,
    157160, 62732, 56665, 94700, 157169, 157063, 6405, 155612, 57547, 43357, 27709]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [6803, 50274, 22268, 102056, 22286, 40762, 59389, 28422, 63816, 29134, 102113, 22588, 65784,
    107662, 7296, 59172, 65828, 25225, 22864, 31241, 70976, 105823, 59281, 31873, 50482, 79615,
    50953, 68406, 24123, 38585, 91798, 72883, 66065, 92073, 107735, 3025, 66818, 19309, 64025,
    17965, 90712, 119812, 46432, 9182, 53548, 98297, 53640, 47373, 53674, 66942, 66211, 26279,
    3905, 26294, 71632, 151762, 71336, 107840, 93557, 157198, 107487, 62807, 104493, 104524,
    94700, 107556, 128312]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [70275, 63729, 25007, 25019, 77891, 70293, 79444, 42312, 23967, 39784, 63907, 33958, 70608,
    38483, 64974, 63879, 78276, 44305, 25123, 64992, 6973, 25181, 76848, 30921, 29391, 22723,
    78729, 78668, 70626, 76897, 70707, 42033, 17054, 50809, 156591, 150495, 65866, 87635, 16945,
    22501, 526, 78177, 44560, 79462, 40445, 31825, 40256, 63816, 113619, 28573, 81446, 84808,
    7098, 60106, 59777, 41228, 41136, 25381, 7235, 76923, 157210, 84522, 24560, 28008, 78350,
    77134, 70350, 40614, 59761, 28940, 44985, 22764, 69401, 18406, 65056, 69113, 38910, 81653,
    81476, 51134, 42084, 151002, 31528, 22862, 28097, 84443, 149232, 38895, 24539, 51242, 68041,
    65910, 1801, 70321, 18004, 76942, 79858, 18970, 40005, 60798, 19619, 78389, 157218, 78026,
    60376, 64357, 76955, 19194, 151740, 50546, 29932, 41213, 78405, 73309, 157235, 77159, 51671,
    84545, 64388, 97579, 128942, 87769, 51629, 65213, 81730, 77203, 19041, 157256, 61399, 65216,
    18515, 26000, 26460, 51536, 26572, 70772, 91351, 24418, 78716, 51569, 152169, 40572, 152050,
    151044, 52926, 147959, 151189, 73161, 157267, 157284, 31572, 77277, 101158, 78856, 54378,
    89955, 157306, 46948, 52793, 157319, 11899, 43664, 90972, 52878, 157343, 26234, 26782, 157353,
    52934, 26820, 54507, 42713, 42732, 85733, 113463, 87954, 39164, 108126, 91014, 85100, 69647,
    35131, 54085, 157372, 157389, 24794, 26311, 66598, 42110, 113065, 73702, 79487, 64601, 157404,
    77442, 31592, 157409, 42438, 157431, 45689, 9743, 26485, 23326, 52029, 28973, 64466, 78062,
    89900, 10987, 26628, 157447, 69224, 73889, 147670, 47060, 23488, 54462, 82006, 29885, 26842,
    61876, 54041, 156808, 157471, 151237, 157485, 102565, 78872, 18747, 54187, 87461, 52374,
    78118, 77113, 122174, 12052, 12070, 157490, 3629, 26329, 157504, 39326, 154795, 157526, 77492,
    157545, 157567, 70816, 77513, 74518, 157571, 157594, 157615, 79144, 77549, 157628, 54894,
    77560, 148089, 77601, 148103, 82875, 39342, 148121, 36064, 36088, 157639, 157650, 82962,
    12791, 157665, 157693, 55317, 83027, 157707, 83095, 157720, 85891, 88656, 62357, 157729,
    152528, 13048, 148236, 157751, 114704, 157767, 83234, 36450, 55550, 143087, 151703, 157785,
    122723, 31612, 157800, 55617, 157821, 79218, 157838, 110331, 79258, 118078, 62592, 110533,
    157853, 80157, 157868, 157883, 79537, 79297, 62627, 157889, 77697, 157907, 157934, 157945,
    157964, 36939, 157979, 56111, 157984, 158012, 158018, 158032, 156890, 158053, 158075, 56223,
    158084, 23700, 158099, 143823, 158120, 131525, 137146, 30399, 158135, 158152, 157160, 88931,
    149718, 30687, 158172, 101538, 77765, 77783, 158183, 63505, 158206, 78495, 148856, 57901,
    158217, 158239, 58046, 77866, 158252, 39554, 158269, 148952, 114118, 158280, 85482, 158297,
    148964, 58189, 79425, 149069, 151788, 158307, 158331, 158341, 150873, 158363, 151079, 58863,
    158372, 58866, 84169, 158384, 85608, 158404, 151099, 90642, 158424]
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 1, -2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [22208, 64942, 23978, 44138, 63796, 158442, 30857, 22341, 22793, 40508, 44329, 24081, 50346,
    70604, 31234, 42008, 78205, 374, 50355, 41053, 76891, 70697, 64984, 70314, 34237, 44533,
    41112, 24073, 40987, 158456, 85824, 78317, 158472, 90674, 158484, 25294, 44277, 22361, 34055,
    78584, 34018, 147518, 16941, 24224, 84351, 7560, 338, 38705, 90904, 29404, 43444, 64275,
    45125, 78815, 87678, 41021, 8363, 40295, 44371, 78222, 76992, 25200, 84457, 84629, 25727,
    90878, 147553, 51425, 60156, 73078, 96101, 84529, 78421, 40644, 78749, 18880, 18018, 40541,
    60035, 42416, 18109, 17680, 29592, 78817, 158506, 60872, 84480, 7056, 42409, 78637, 42071,
    81421, 65375, 30901, 38749, 73290, 31557, 51653, 84657, 158513, 18994, 158542, 34648, 35258,
    2070, 77046, 34786, 145555, 81616, 84560, 84952, 41471, 85001, 31388, 88122, 114606, 32359,
    127976, 82130, 118288, 38573, 7459, 44973, 84606, 41004, 65841, 29636, 44755, 77008, 51968,
    150922, 73483, 156738, 151907, 61465, 8607, 39932, 61051, 84862, 69469, 158554, 78963, 73846,
    11102, 3191, 150372, 152032, 2407, 79014, 11268, 24702, 3357, 150565, 96844, 158562, 158587,
    82414, 19393, 85039, 53079, 155224, 158597, 88025, 122367, 88274, 39964, 23608, 62053, 24491,
    80801, 77436, 79086, 3655, 91035, 84781, 91372, 158622, 82835, 85255, 91142, 148344, 158625,
    36633, 88814, 143141, 13451, 158646, 158660, 158680, 158700, 153051, 93705, 158713, 158721,
    158748, 158762, 158777, 158786, 43085, 110905, 158804, 153243, 158825, 158839, 83633, 85399,
    158852, 76197, 144899, 57969, 150973, 89151, 89176, 91334, 158870, 158885, 67928]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [30834, 39794, 31249, 22224, 6914, 77946, 308, 31436, 31229, 81334, 72801, 17648, 44407, 386,
    80709, 7761, 25405, 34539, 81495, 34475, 40559, 77090, 149867, 20420, 280, 78551, 38544,
    84470, 117540, 8219, 66669, 8732, 77084, 84579, 79653, 42260, 82424, 82044, 62024, 87486,
    150604, 85938, 77807, 91301, 105802]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [39794, 22286, 22398, 25055, 22224, 22331, 6914, 34503, 22588, 256, 158911, 44407, 17885, 66669,
    42192, 8516, 102354, 3711, 149867, 79653, 82040, 38578, 72911, 158916, 106393, 8219, 147547,
    26429, 1999, 77084, 84579, 147653, 2399, 158943, 10264, 53994, 39104, 39130, 26931, 42062,
    46349, 39430, 158946, 148310, 148410, 103854, 14088, 158975, 77807, 105802]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [30834, 59304, 77946, 25069, 22369, 6914, 81334, 44782, 81495, 72801, 34475, 44751, 59330,
    17178, 7760, 72911, 77136, 66669, 77090, 23094, 79653, 87486, 20420, 78551, 44387, 45603,
    34539, 84470, 81685, 26408, 51706, 158981, 77084, 91449, 159003, 65469, 19350, 82044, 91457,
    88271, 46349, 88655, 158946, 77803, 57943, 83765, 91301, 89535]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [22398, 25055, 22331, 59304, 25069, 50397, 119836, 34503, 44782, 22588, 72671, 22945, 72801,
    45290, 41334, 7760, 44885, 34376, 69095, 107194, 77136, 149867, 79653, 64056, 45603, 86489,
    84470, 65966, 72911, 73063, 26408, 26429, 159019, 9143, 158981, 23094, 65469, 47448, 19350,
    159039, 43971, 53994, 39112, 39130, 88271, 2582, 46349, 12506, 88655, 48096, 93870, 43774,
    159051, 77803, 57943, 159060]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [64942, 22398, 22331, 23978, 63796, 22286, 25055, 22341, 40508, 31249, 44346, 24081, 22470,
    31234, 70604, 42008, 70689, 78317, 41112, 28479, 34018, 147518, 479, 7428, 22588, 64056,
    66266, 64275, 7560, 29404, 159077, 87678, 69095, 28719, 8363, 24131, 68406, 28631, 22945,
    61293, 147553, 50977, 33589, 118288, 78637, 25200, 41021, 65361, 155140, 40541, 24123, 31508,
    17680, 29592, 30901, 102354, 159019, 8948, 10129, 73951, 51088, 38563, 81471, 86489, 65966,
    42071, 69160, 1552, 158542, 66310, 35258, 151907, 34786, 149867, 156614, 84583, 11042, 26668,
    114514, 152036, 118525, 147684, 20231, 85001, 26213, 9488, 96844, 155901, 158562, 87939,
    19393, 157078, 159090, 106794, 158603, 35678, 126978, 32359, 41004, 65841, 84609, 25751,
    150922, 26429, 45626, 65397, 51718, 159110, 39932, 61051, 119230, 20037, 147924, 84952, 89977,
    2407, 93252, 86738, 159123, 86760, 158943, 158587, 141985, 107811, 53994, 39130, 159151,
    67029, 26879, 69679, 159162, 122093, 159172, 108158, 155880, 122367, 2582, 23608, 65591,
    54565, 85130, 91035, 46349, 84781, 32383, 88311, 103286, 159190, 12506, 130642, 159203, 12888,
    148199, 148310, 148344, 36633, 13403, 159216, 148410, 159236, 99802, 159261, 159265, 114781,
    159284, 153051, 103854, 93705, 158713, 48156, 36996, 14088, 43774, 159301, 159313, 57677,
    83633, 87116, 111780, 159343, 159358, 57826, 76193, 156210, 144899, 95268, 41817, 16095,
    31164, 159371, 159388, 159397, 156260, 156672, 158878, 58922, 67928, 16722, 159413, 50262]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [22224, 39794, 44138, 50346, 44329, 22793, 50355, 31229, 43407, 34237, 374, 44533, 84351, 16941,
    84629, 90904, 24224, 78584, 338, 31458, 158484, 40295, 78421, 44277, 256, 60184, 34503,
    159424, 159452, 84529, 44371, 76992, 84457, 72911, 141237, 34376, 73078, 147547, 31557, 84480,
    147653, 31388, 82130, 7056, 22809, 25471, 158916, 106393, 51425, 137776, 77008, 61465, 77046,
    77236, 84862, 39030, 41471, 106067, 82414, 30163, 11687, 39267, 126943, 12611, 85255, 39430,
    91142, 158625, 88814, 13411, 153243, 159462, 85399, 77807, 89151, 89176, 149142, 159481]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [30834, 22224, 39794, 25034, 25069, 374, 70926, 24224, 31791, 31229, 256, 366, 31458, 18212,
    84631, 117539, 40295, 147581, 22826, 38634, 147547, 151759, 67986, 22809, 98146, 25917, 86344,
    72911, 141237, 147653, 23164, 64269, 7181, 19596, 33763, 25471, 84470, 60021, 26408, 151598,
    31389, 65579, 60681, 151955, 11687, 39267, 83154, 148253, 89178, 149142, 159481]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [44138, 25109, 158442, 50346, 50355, 22793, 70665, 59304, 50397, 44329, 78205, 374, 40987,
    33609, 43407, 76874, 158472, 25069, 34055, 84351, 25917, 70926, 44533, 119836, 25294, 158456,
    44277, 107194, 40295, 78421, 16941, 44371, 41334, 43491, 84629, 73063, 159452, 7056, 72671,
    78222, 60184, 22840, 72911, 25727, 31557, 2070, 77236, 84862, 84480, 42660, 31388, 53438,
    18880, 23164, 76992, 23171, 7760, 17777, 29636, 77008, 26408, 102477, 18994, 61465, 77046,
    154655, 23094, 73846, 82414, 52981, 107328, 88133, 60602, 159494, 77595, 85255, 158625, 88814,
    159514, 13451, 158660, 158680, 159532, 159542, 77807, 57943, 159060, 89151, 89176, 140202,
    159481, 159567]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [44138, 25109, 50346, 50355, 59304, 70665, 25097, 366, 65800, 31229, 40987, 33609, 59259, 374,
    76874, 84631, 25069, 25917, 50736, 59751, 67986, 78222, 60184, 17348, 117539, 72671, 25253,
    18880, 159574, 8449, 45461, 16941, 7056, 63853, 64269, 38585, 72911, 25727, 781, 84480, 42660,
    66907, 159597, 31388, 159603, 159494, 29182, 61276, 23164, 108814, 23171, 50540, 7760, 66280,
    22840, 33763, 17885, 26408, 2070, 77046, 77236, 60496, 154655, 151759, 23094, 73847, 92756,
    97667, 159618, 53923, 26811, 128990, 107328, 39141, 60602, 32183, 28599, 53438, 125379, 77486,
    77595, 159644, 88814, 159514, 77669, 159660, 159673, 159686, 158810, 153243, 57943, 159705,
    159060, 159714, 89151, 159732, 145324, 159567]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16822, 22208, 44138, 63796, 25055, 30857, 22793, 59304, 50346, 24081, 59497, 40861, 31234,
    70604, 50397, 76891, 374, 42008, 78205, 50355, 70697, 17178, 40987, 44533, 70314, 72671,
    45603, 34160, 98940, 78317, 44371, 78749, 90674, 78584, 78222, 18880, 72801, 119836, 72856,
    64056, 34018, 72877, 25294, 16941, 41334, 45125, 29404, 50434, 44354, 85824, 38599, 7760,
    84351, 159753, 78614, 147553, 44885, 59986, 78815, 78010, 69095, 8363, 107194, 44768, 78324,
    76992, 60184, 51109, 65841, 87678, 25917, 72911, 25727, 115046, 40295, 1403, 8661, 78817,
    78421, 78551, 38622, 45173, 65361, 60156, 73063, 73078, 44755, 30901, 51643, 77136, 114337,
    69160, 159772, 45290, 101708, 77236, 7056, 40541, 18212, 25245, 77008, 64195, 73483, 91931,
    18994, 73179, 2070, 98206, 52159, 97564, 78795, 61051, 84862, 69469, 84480, 23094, 47448,
    3191, 2407, 74267, 85001, 79027, 53992, 53049, 61941, 91457, 78374, 53438, 38573, 44973,
    78637, 73266, 26408, 18528, 78847, 9143, 158542, 61465, 159787, 77046, 52164, 77084, 150039,
    34786, 39932, 91449, 159003, 154655, 159792, 77253, 69508, 81063, 61117, 77321, 159819, 77338,
    79001, 73846, 11102, 35788, 152032, 79014, 119755, 19350, 90981, 31388, 158587, 69616, 82414,
    141985, 43971, 39112, 159151, 54003, 157078, 53079, 159831, 69369, 54121, 155224, 26903,
    60606, 88252, 88025, 3538, 47631, 88271, 2582, 46312, 62053, 77436, 79086, 32359, 3655, 91035,
    46349, 53481, 79099, 159840, 79116, 74592, 74663, 85255, 159859, 159883, 159891, 120460,
    69794, 88655, 148199, 159910, 77642, 74833, 79521, 88814, 88840, 159514, 55636, 78165, 70505,
    99802, 79293, 158680, 159284, 48096, 158713, 159925, 93870, 157198, 159532, 159542, 159938,
    159957, 43774, 159051, 77803, 57943, 76197, 57969, 79555, 159714, 58929, 159976, 67928,
    159997, 59069]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [30834, 23978, 22341, 158440, 40508, 77916, 77946, 25278, 34055, 51500, 22369, 59429, 90887,
    38705, 90878, 158472, 44387, 41053, 34475, 42416, 50976, 66669, 31557, 150922, 43444, 42071,
    51968, 160012, 52519, 158554, 84718, 79653, 35079, 11416, 82044, 90081, 23608, 24491, 80801,
    90751, 36633, 83765, 158870]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [59132, 22341, 22331, 40508, 158442, 28394, 72641, 77946, 41112, 41053, 78291, 158472, 33589,
    64984, 51088, 25565, 45467, 65800, 28631, 64275, 160029, 7560, 50977, 31557, 60822, 43444,
    22840, 22945, 61293, 42071, 137669, 150922, 158981, 84952, 86738, 52981, 82446, 23608, 77595,
    36633, 77669, 160037, 144899, 160054, 158870]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [6791]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [44109, 16862, 63824, 22331, 59259, 28394, 59192, 31431, 28477, 50323, 77946, 33609, 59667,
    70665, 33589, 41112, 73141, 78291, 59751, 51500, 22403, 64985, 73114, 51409, 8449, 45467,
    78035, 59429, 72641, 61276, 28631, 18233, 64275, 22945, 25565, 61293, 25419, 77961, 60822,
    61746, 11692, 79131, 160064, 77595, 77669, 160037]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [59132, 16822, 22331, 22398, 63824, 44138, 25055, 23987, 31249, 22793, 59304, 59259, 50346,
    44346, 28394, 65800, 70604, 78205, 64948, 50353, 72641, 33609, 33589, 50397, 25195, 25294,
    76874, 40987, 137669, 72856, 77933, 72801, 72671, 7560, 69034, 50434, 64056, 66266, 7760,
    119836, 70697, 42008, 16941, 25565, 69095, 59751, 17178, 78222, 23171, 28631, 64275, 22945,
    72911, 78291, 159574, 70665, 44354, 366, 60751, 61276, 41334, 25917, 28665, 65361, 7056,
    28059, 60184, 60202, 50540, 22840, 65841, 45169, 25727, 65073, 73063, 8449, 8661, 69160,
    77008, 61385, 78935, 84480, 25253, 51088, 66280, 44973, 61293, 41021, 60017, 69049, 89707,
    51643, 26408, 64195, 60822, 77236, 61055, 69469, 151993, 42660, 159597, 47578, 31388, 125379,
    40541, 38563, 59986, 18045, 69214, 149270, 65397, 45323, 73179, 77046, 24664, 60496, 160088,
    154655, 39030, 23094, 65469, 66862, 138425, 70396, 69508, 77321, 47448, 84952, 78100, 64481,
    52813, 97667, 159618, 69604, 160101, 52981, 61941, 82446, 26879, 26903, 65573, 70468, 122367,
    53438, 77436, 65591, 159840, 74592, 67126, 160064, 74716, 77595, 27100, 160122, 71889, 88655,
    159644, 160136, 160157, 77650, 62455, 88814, 159514, 77669, 70509, 99802, 55831, 158680,
    153002, 160170, 48078, 78252, 70845, 48156, 160187, 77807, 57943, 160204, 159060, 159714,
    159397, 156260, 145324, 160223, 76727, 159567, 70255, 58929]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [64942, 63773, 59192, 40508, 63796, 22341, 24081, 34160, 78317, 22286, 479, 40295, 18880, 31508,
    17777, 45125, 147553, 84862, 31234, 68406, 24123, 43491, 29404, 78421, 19350, 41112, 118288,
    87678, 29477, 78637, 25245, 30901, 158542, 2070, 39932, 8948, 2407, 90981, 158562, 91035,
    53481, 12506, 159887, 12888, 148199, 77642, 160236, 159284, 57677, 88984, 144899, 158878]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [33540, 64942, 63773, 59192, 63796, 22341, 59429, 31229, 24081, 18880, 78317, 31508, 22286, 479,
    18233, 70648, 436, 68406, 24123, 29404, 17348, 8948, 2407, 65828, 63853, 118288, 40316, 87678,
    78637, 60873, 52170, 39932, 53923, 158562, 85130, 12506, 156013, 160246, 69876, 57673, 144899,
    31164, 158878, 159413]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [16862, 63773, 59192, 44109, 63796, 34160, 24081, 78317, 18880, 18233, 31234, 59667, 40295,
    50323, 59429, 45125, 73141, 73114, 72877, 51500, 160263, 44294, 50521, 43491, 29404, 78421,
    78035, 61097, 2407, 79027, 78374, 22403, 38599, 7791, 40316, 87678, 78637, 51409, 25245,
    44755, 30901, 158542, 2070, 39932, 8948, 73423, 53344, 47631, 46312, 77460, 53481, 77642,
    74833, 78165, 160236, 160286, 57677, 88984, 67899, 160294, 59069]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [33540, 64942, 63773, 59192, 59429, 22286, 18233, 31508, 50323, 44229, 50569, 22403, 70648,
    51272, 25316, 64163, 51500, 44294, 436, 50521, 68406, 43491, 51409, 65828, 29466, 29578,
    40316, 25245, 102148, 44755, 51975, 73483, 60873, 2070, 77060, 61097, 73423, 52760, 150565,
    158560, 90105, 70439, 53344, 41600, 46312, 77460, 53481, 99072, 54965, 12506, 156013, 69876,
    77718, 57673, 160311, 158878, 67903, 30821, 159413, 59069]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [22286, 25019, 22331, 22398, 64942, 29353, 28422, 31249, 28404, 70665, 31229, 436, 22501, 68990,
    17408, 59429, 40780, 22700, 22588, 25097, 41996, 16923, 22667, 40240, 42033, 29582, 50521,
    33609, 78668, 29466, 63816, 28059, 25253, 33589, 113619, 65943, 68406, 50540, 31508, 65841,
    112371, 61293, 90712, 33763, 7260, 86489, 38563, 24539, 60021, 22860, 42067, 17348, 17373,
    156719, 7613, 66266, 64269, 29185, 70648, 113306, 28573, 66012, 26370, 50677, 40445, 78177,
    84331, 72712, 25295, 25917, 29499, 72674, 59775, 22826, 28940, 23164, 68993, 7708, 72916,
    59751, 18212, 25316, 40614, 155114, 51409, 72979, 26388, 65910, 69063, 1291, 59699, 90696,
    25741, 71063, 18303, 114920, 65375, 84427, 51261, 117539, 51460, 72883, 60172, 22840, 25440,
    66156, 66065, 18306, 65873, 66310, 69453, 66798, 73780, 155829, 105898, 32214, 159003, 151740,
    51643, 8449, 73299, 160335, 66291, 156776, 113339, 66099, 77046, 68472, 66763, 66353, 120950,
    68611, 46543, 46584, 107755, 160349, 69269, 99453, 8916, 151993, 87712, 52552, 1801, 18974,
    85846, 26408, 52409, 64195, 102477, 160356, 51718, 66742, 26481, 61500, 141935, 156762,
    114476, 150546, 73806, 53548, 23370, 107768, 52158, 160368, 69548, 3164, 69224, 67006, 11314,
    53923, 52912, 32311, 66211, 66234, 107811, 102903, 113486, 67048, 102952, 69692, 108158,
    102614, 151762, 79495, 74127, 64593, 54561, 77460, 32383, 149992, 66170, 160390, 61385,
    113899, 100772, 9228, 160401, 134350, 119230, 107281, 66862, 74224, 26628, 53714, 113914,
    65519, 3212, 26719, 11154, 152032, 26767, 54418, 160431, 93252, 47060, 160440, 149429, 113654,
    53940, 11947, 147699, 107328, 26279, 67029, 157080, 159090, 113461, 114202, 69654, 159603,
    155224, 39210, 152081, 160458, 10543, 31073, 113675, 74085, 113947, 65293, 158603, 152096,
    74105, 26311, 53332, 159494, 12052, 67073, 23587, 41578, 91035, 26967, 26991, 52390, 99072,
    69250, 102488, 26024, 66405, 25687, 118465, 115513, 113633, 155358, 30021, 66847, 53607,
    60566, 69522, 32507, 115381, 73847, 114514, 114561, 52749, 69558, 68642, 52813, 11238, 43664,
    66200, 69620, 141985, 160470, 61816, 90105, 52344, 41520, 100528, 54152, 12000, 30214, 109497,
    38856, 81108, 97952, 39326, 147624, 51669, 64357, 26668, 40582, 71687, 152274, 160494, 67126,
    54905, 12460, 54925, 88466, 27090, 160507, 116187, 12506, 160525, 130642, 160528, 109913,
    55110, 109946, 160549, 156013, 83013, 55215, 67194, 55243, 67211, 160570, 160585, 160601,
    160613, 160637, 160649, 160666, 160681, 103540, 69832, 160701, 88688, 160157, 152591, 160707,
    20755, 160722, 148310, 67258, 20831, 126183, 88816, 27230, 160742, 160767, 156645, 69876,
    160777, 160786, 74984, 139069, 157102, 110491, 152931, 160807, 106115, 160831, 160838, 139223,
    153019, 160854, 160871, 55938, 103854, 67332, 78252, 56019, 153100, 158713, 143513, 108624,
    160880, 160904, 107868, 160926, 48156, 48215, 160939, 56076, 160957, 157132, 75207, 103944,
    160963, 118108, 160983, 156882, 56184, 161001, 157198, 159673, 153194, 116758, 104041, 23706,
    161008, 159686, 157160, 161033, 161042, 161060, 161077, 153259, 161092, 161107, 161123,
    161146, 161160, 153312, 114058, 161171, 14381, 161185, 161202, 161220, 161245, 161261, 62732,
    161276, 161283, 24907, 161306, 161324, 153372, 161340, 5635, 69974, 161355, 62762, 161375,
    119291, 153417, 161389, 161397, 106465, 161415, 153435, 107487, 81301, 161432, 150682, 68754,
    48772]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [161450, 70014, 56837, 153533, 67574, 161470, 5878, 72144, 161477, 161492, 161517, 156496, 5959,
    111426, 161533, 117235, 161536, 150203, 153662, 161554, 156078, 150842, 161576, 155710,
    107538, 161597, 100063, 161603, 27611, 111521, 161618, 153762, 157063, 104810, 33093, 161640,
    161650, 153850, 161679, 156095, 161689, 70078, 161702, 153937, 40730, 156118, 113710, 113717,
    105036, 154093, 154136, 156151, 27663, 161724, 30627, 113008, 161732, 33250, 76086, 15699,
    156190, 160187, 77783, 87116, 76164, 161746, 161775, 111780, 161783, 161792, 57929, 155285,
    161814, 161827, 15966, 161847, 161860, 156669, 154419, 27805, 158280, 83891, 161883, 161892,
    161916, 161928, 91234, 105562, 161944, 161961, 161981, 161997, 162014, 114137, 76491, 162025,
    149089, 162033, 162060, 162068, 162088, 162096, 154494, 162113, 16667, 156699, 162138, 156336,
    76716, 162153, 162166, 162188, 141178, 158384, 99230, 41965, 30821, 162193, 159413, 162222,
    162234, 162242, 76846, 114155, 159997]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [70275, 23967, 70293, 63796, 22341, 25007, 25055, 70608, 28885, 24081, 44305, 64992, 17054,
    70604, 25069, 50482, 70707, 31458, 42008, 117525, 64056, 63853, 70626, 366, 87635, 25492,
    28906, 65866, 50809, 155690, 98146, 7428, 1306, 28631, 28479, 7265, 64075, 68815, 41021,
    156591, 60269, 44985, 70926, 50909, 69095, 28719, 7098, 24123, 7560, 72832, 17885, 69182,
    8111, 29182, 108814, 7181, 34578, 64275, 25933, 108823, 24560, 60106, 162259, 8228, 7751,
    25883, 84609, 78637, 84470, 22764, 18406, 554, 50977, 34358, 162287, 68041, 102150, 69214,
    67986, 7967, 25381, 22945, 30965, 7235, 8363, 50459, 51088, 41004, 50546, 29477, 65966, 25751,
    78389, 151125, 77203, 158542, 46008, 128942, 155140, 31267, 7480, 18004, 162294, 1552, 29964,
    162309, 157267, 151907, 156788, 113610, 32033, 40660, 84583, 10129, 73951, 52819, 146564,
    106794, 70464, 90788, 121596, 66621, 77442, 141139, 160029, 71072, 69160, 41213, 108865,
    162332, 151598, 42436, 65397, 162339, 26000, 9696, 8803, 151828, 23326, 108943, 61055, 11042,
    31317, 159597, 46948, 10108, 73889, 157319, 106427, 47098, 35504, 162362, 52878, 145679,
    31389, 158943, 10268, 151189, 10284, 155901, 159151, 85733, 156808, 35089, 28585, 26879,
    156634, 74058, 35628, 23150, 122093, 54559, 10666, 151289, 93048, 85130, 93081, 65213, 26429,
    65216, 98944, 19869, 151759, 107218, 151164, 9385, 26130, 9976, 113404, 115701, 10034, 66468,
    136661, 147670, 11899, 41480, 53919, 9488, 157343, 35536, 97605, 9510, 86760, 43699, 118729,
    61801, 54041, 43741, 39141, 108126, 35131, 107357, 157471, 149465, 60602, 12070, 68205,
    162373, 102976, 74629, 148089, 151363, 162397, 152436, 155168, 69745, 162400, 36277, 83095,
    152527, 162424, 157767, 162443, 162456, 150145, 162468, 143087, 152705, 13403, 55667, 47921,
    153051, 153071, 162480, 69929, 14088, 162501, 162514, 159301, 99965, 153294, 78475, 162529,
    162556, 123302, 153351, 14466, 162572, 67484, 162586, 162595, 104216, 67510, 162622, 153398,
    57692, 83633, 88931, 57753, 162633, 137343, 162649, 156210, 144899, 150428, 83764, 162658,
    162672, 156239, 57986, 159705, 159371, 162703, 85482, 49954, 148966, 16273, 23907, 76605,
    156672, 150873, 151079, 91332, 27899, 84207, 58922, 89587, 87595, 64921, 162708]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [30834, 77891, 40508, 38483, 63729, 25034, 23978, 22470, 7160, 78317, 91578, 31825, 40256,
    63879, 81394, 84522, 17670, 30921, 256, 27955, 38634, 40295, 151819, 76848, 78276, 44478,
    42084, 28008, 147547, 479, 71111, 19596, 1064, 86344, 156604, 96098, 30901, 51514, 40316,
    87678, 77134, 76923, 25725, 147502, 147553, 84443, 156573, 147581, 97579, 156614, 78500,
    126978, 40533, 81471, 151143, 61617, 89977, 118525, 159123, 3365, 87939, 155867, 157485,
    35579, 23121, 159162, 24794, 151955, 122174, 35678, 23608, 152300, 157707, 90381, 83154,
    103573, 148253, 151377, 152682, 162732, 89178, 158349, 158404, 67928, 16722, 154532]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [31747,30834,2]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [77891, 79444, 39784, 33540, 63729, 63773, 23978, 33958, 44346, 25109, 38483, 28452, 76874,
    50346, 40979, 65828, 25123, 59259, 22470, 78317, 479, 25364, 70581, 50927, 91578, 40256,
    119812, 63879, 30921, 65800, 77134, 79462, 31825, 66142, 162743, 28008, 151819, 41136, 38585,
    34018, 64163, 8661, 25181, 50434, 22723, 72671, 76897, 66280, 40316, 87678, 42084, 18286,
    17770, 60873, 108600, 38842, 162758, 42660, 147653, 66907, 87939, 78500, 126978, 78729,
    118288, 38910, 66034, 162776, 29592, 30901, 77159, 26460, 45327, 159110, 52029, 24664, 8948,
    23094, 61617, 89955, 134759, 92756, 159123, 67010, 39130, 61876, 157485, 159162, 102596,
    53438, 40805, 46349, 77595, 162795, 157707, 55495, 55550, 160246, 62455, 116382, 77669, 55831,
    77697, 162813, 70845, 158075, 158103, 122973, 158135, 162818, 162832, 123374, 156542, 162862,
    162870, 160311, 159060, 158349, 33489, 159732, 58804, 158404, 67928, 16722, 162881, 162903,
    90642]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [63752, 39784, 33540, 25034, 63773, 28452, 59389, 33958, 65823, 40979, 38483, 31919, 59259,
    59281, 7160, 91578, 72740, 65828, 68305, 151823, 63879, 162921, 51164, 17853, 60238, 162936,
    64163, 65800, 76874, 25364, 71111, 32070, 66142, 42414, 65330, 66031, 162743, 79462, 119812,
    51272, 24346, 50953, 40335, 66280, 41136, 19592, 39868, 72449, 51030, 8170, 51376, 84442,
    8661, 51514, 84538, 52433, 60873, 68492, 31340, 40316, 87678, 38910, 86344, 25587, 160012,
    91878, 23034, 91992, 101042, 162952, 23094, 66899, 113422, 146853, 11758, 2608, 25181, 7056,
    60751, 38585, 17739, 162970, 8738, 157256, 45327, 71179, 51565, 2143, 64411, 24664, 162758,
    61576, 61617, 35754, 54411, 25865, 64245, 2407, 134759, 66942, 40107, 67010, 162986, 99632,
    52361, 32325, 114224, 78500, 99521, 62053, 53438, 40805, 65591, 29038, 11780, 54331, 46349,
    62287, 54852, 163006, 162795, 12829, 163021, 88630, 156383, 55495, 55550, 160246, 62455,
    55831, 62627, 162813, 98434, 153151, 69941, 162818, 163038, 80284, 163042, 162732, 162862,
    163060, 114111, 163077, 70199, 68563, 163095, 67939, 162881, 162903]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [2, 31747, 6857, 28376, 22341, 40762, 23978, 59389, 63796, 31304, 25034, 63993, 22428, 105819,
    65784, 50459, 67986, 107662, 59147, 25069, 27955, 63853, 28906, 7098, 31919, 31458, 59281,
    106534, 59172, 65828, 68305, 65800, 70707, 28479, 70604, 25883, 66142, 91798, 34270, 34180,
    29413, 91739, 50953, 7181, 86344, 151806, 17402, 17885, 24073, 7751, 119812, 106619, 8170,
    17911, 32027, 155771, 50482, 28621, 554, 107175, 7160, 64075, 7967, 66280, 44503, 31451,
    28719, 51376, 28731, 68354, 64025, 8269, 108775, 98146, 100969, 59900, 10853, 163104, 17965,
    24293, 7628, 65932, 32070, 18004, 68462, 8305, 9082, 29964, 23034, 8803, 9182, 113610, 107251,
    52075, 8862, 68428, 38585, 19592, 38910, 18380, 50893, 25933, 60873, 19028, 107232, 113851,
    92224, 151923, 156788, 113322, 150532, 8582, 51746, 106686, 66800, 107218, 66818, 11002,
    52676, 118729, 52975, 66251, 53992, 54043, 85733, 28585, 107357, 10437, 74058, 78872, 11758,
    93048, 11780, 92518, 93081, 43877, 51340, 51102, 30936, 22914, 71111, 64275, 17739, 60269,
    18406, 26000, 91992, 35271, 79781, 52049, 151865, 155333, 102385, 106722, 151164, 102523,
    23463, 107303, 68392, 47373, 109232, 147897, 113404, 9449, 54411, 115701, 10034, 73889, 66942,
    113422, 52819, 109002, 31389, 10268, 92868, 66567, 53018, 30128, 142325, 35089, 39174, 42399,
    11529, 149465, 40789, 35624, 70464, 114224, 78500, 106807, 41557, 108171, 163120, 66621,
    109510, 67306, 28845, 113518, 113523, 71988, 107840, 163148, 42902, 156878, 153151, 163167,
    157143, 110805, 159522, 163183, 110826, 162818, 110964, 163186, 67446, 64803, 21447, 107881,
    99973, 162556, 67456, 67518, 111170, 153398, 111190, 62807, 163212, 148563, 156977, 163225,
    163233, 68524, 94700, 57149, 128312, 163261, 106268, 111555, 111569, 107580, 155612, 113786,
    57547, 163266, 49304, 33198]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [50274, 25055, 17228, 25007, 102079, 22361, 22680, 17088, 17054, 68815, 25181, 25081, 41004,
    25157, 25128, 65866, 7414, 34306, 16890, 70626, 163290, 25227, 25600, 71455, 7123, 25430,
    24123, 28631, 29440, 50644, 96021, 8357, 24415, 26819, 61801, 1306, 25562, 84617, 41021,
    65397, 65216, 2143, 32102, 10909, 38956, 24612, 106666, 52127, 71207, 25819, 115493, 80930,
    25826, 26134, 102758, 149401, 26655, 73951, 35504, 155901, 96854, 43699, 11360, 85040, 156808,
    102881, 107375, 99695, 121596, 151955, 116477, 163296, 47860, 152918, 14088, 155581, 14442,
    67484, 80284, 56665, 148505, 163325, 153581, 156998, 37545, 153743, 107556, 21677]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [50274, 6803, 63773, 95833, 25007, 22315, 17228, 22487, 22361, 68783, 100384, 25181, 25081,
    102079, 50593, 25157, 16965, 65864, 7265, 25128, 31873, 102094, 17088, 70976, 7123, 7736,
    42238, 23176, 1306, 28631, 102183, 34306, 25600, 112472, 102214, 46432, 26819, 19388, 22728,
    59980, 84617, 96021, 10909, 52127, 3025, 25826, 47344, 26134, 66439, 26655, 99640, 11401,
    3996, 11483, 32657, 151955, 32345, 116477, 141529, 93557, 110749, 107996, 21158, 93902,
    149535, 107556, 104785]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [50274, 63773, 33540, 25055, 366, 7056, 17054, 68815, 50593, 44193, 40979, 44985, 100384, 7414,
    60751, 41136, 59588, 65864, 66351, 64056, 44818, 7265, 51316, 70626, 41021, 113742, 50644,
    163290, 162287, 65216, 45327, 24612, 24415, 71455, 11360, 3996, 2608, 51005, 66645, 65397,
    9696, 2143, 61479, 38956, 45761, 73530, 52098, 51778, 71207, 64447, 61576, 26130, 61609,
    81796, 66874, 35504, 157343, 155901, 99640, 23150, 121596, 53320, 62053, 40805, 77452, 46349,
    47860, 152918, 55779, 110749, 14088, 67484, 80284, 56790, 163329, 107556, 163345]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [50274, 63773, 6822, 33548, 50331, 22487, 366, 102079, 50374, 100384, 50593, 44193, 65864, 7414,
    68332, 25157, 25128, 40448, 7265, 51316, 45327, 102094, 17088, 63945, 17054, 44818, 113742,
    50644, 34306, 64056, 71047, 41021, 17750, 113043, 65216, 46432, 71441, 26819, 19388, 11360,
    2608, 59233, 42238, 50544, 45669, 2143, 113346, 45761, 52127, 81796, 102758, 66439, 113431,
    71532, 66531, 99640, 66590, 3996, 71308, 53320, 71336, 32345, 40805, 113995, 47860, 55779,
    114018, 110749, 93902, 67484, 62868, 107556, 107899, 67665]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [70275, 70293, 33540, 39784, 63773, 25007, 65823, 25055, 22793, 38483, 70608, 70581, 33958,
    50355, 64992, 44305, 59259, 65828, 42008, 17054, 70604, 25195, 40979, 76874, 65800, 70626,
    366, 28432, 25069, 64056, 44354, 76897, 25181, 63853, 44294, 70707, 18233, 65864, 50927,
    25492, 63879, 50482, 50809, 72740, 42414, 34072, 127348, 50766, 31825, 59777, 50953, 40335,
    65330, 41021, 162921, 51272, 39868, 7265, 119812, 72974, 69095, 51372, 18286, 7751, 41136,
    28719, 50434, 25883, 50546, 7560, 162287, 68041, 24346, 17770, 60751, 68815, 25381, 64275,
    22945, 66034, 28097, 69049, 51376, 7056, 25364, 66280, 66138, 40316, 17739, 44985, 60014,
    65966, 162776, 69182, 102148, 76942, 23387, 60202, 38585, 84470, 69214, 64163, 8661, 51975,
    77159, 149310, 76955, 77203, 60873, 71179, 2143, 162952, 19194, 19231, 69469, 52908, 157490,
    77452, 38910, 160029, 69401, 66671, 69160, 60376, 60860, 158498, 162309, 65397, 65216, 45327,
    9696, 35271, 163366, 9716, 77060, 64411, 78935, 52170, 42660, 23094, 78100, 66899, 159597,
    53742, 53747, 73889, 100486, 3300, 52878, 69604, 150565, 151189, 66507, 66114, 52981, 53994,
    163390, 26879, 53254, 32183, 70468, 99521, 54248, 2608, 40805, 54331, 46399, 7235, 60822,
    1552, 91878, 61399, 113860, 24209, 51565, 24664, 61055, 19869, 73373, 32468, 9385, 26130,
    61617, 46821, 138425, 53652, 54411, 115701, 61163, 69582, 77399, 134759, 163401, 66942, 54435,
    66957, 146564, 67010, 162986, 162362, 157343, 163423, 54495, 9510, 86760, 160101, 158943,
    52975, 99632, 61801, 68668, 39130, 61876, 54041, 31052, 85733, 87954, 35089, 108126, 163429,
    157471, 107838, 65541, 32325, 35628, 90788, 54559, 102596, 113065, 69242, 12070, 68205, 41600,
    62053, 53438, 65591, 46349, 88039, 77486, 62287, 54852, 77595, 159190, 54965, 163440, 162795,
    163456, 163477, 69781, 88656, 163495, 148236, 55495, 55550, 160246, 69847, 143087, 62455,
    116382, 77669, 70505, 55831, 163515, 62627, 77697, 162813, 70845, 48277, 69929, 69941, 163525,
    48350, 163538, 158075, 122973, 163561, 163570, 68721, 68740, 163038, 56571, 67484, 162586,
    162595, 67518, 162622, 56621, 57673, 57692, 77773, 137343, 163042, 57943, 162862, 49852,
    160311, 70199, 159060, 76432, 148987, 85522, 163587, 38127, 58617, 105654, 91332, 158878,
    67903, 84207, 58922, 67928, 64921, 67939, 59018, 90642]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [63729, 16822, 79444, 63824, 23967, 63752, 64948, 22341, 63796, 24081, 28452, 50393, 50346,
    25123, 59166, 22723, 117525, 44346, 78729, 40256, 50459, 72911, 50736, 79462, 34358, 67986,
    72671, 24123, 98146, 30965, 77134, 554, 69113, 70722, 154655, 30921, 7098, 41004, 60269,
    84609, 18406, 65056, 60106, 17885, 149270, 151125, 31317, 47578, 118288, 7967, 34578, 59650,
    23186, 78637, 42084, 781, 41213, 8803, 52029, 60496, 20037, 10034, 64245, 10108, 52817, 9488,
    87939, 61941, 157485, 78500, 65306, 93048, 85130, 102978, 157707, 162480, 158099, 162818,
    153243, 70531, 156225, 162870, 148952, 58146, 158404]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [63729, 16822, 50284, 33940, 64948, 63752, 70564, 22341, 50331, 63796, 25034, 28452, 6929, 6993,
    117525, 28906, 59281, 28885, 64079, 91578, 51164, 50344, 31919, 59797, 51030, 30965, 7480,
    51222, 151125, 68354, 61479, 59389, 67986, 50459, 7967, 7181, 60269, 18004, 70722, 34358,
    60106, 17885, 8228, 8803, 64245, 30163, 149465, 106794, 93048, 7098, 34578, 64042, 25587,
    17853, 51358, 162970, 41213, 64339, 8738, 60413, 91992, 51853, 9976, 47491, 52819, 52845,
    40107, 9488, 145679, 97605, 52361, 53344, 29038, 11780, 85130, 102976, 160126, 152436, 69914,
    110749, 14088, 116845, 39642, 163607, 31665, 163095]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [22208, 63729, 16822, 33940, 59132, 63752, 23967, 64948, 59192, 59166, 22403, 44138, 63824,
    50344, 50397, 25123, 6993, 72801, 50331, 28906, 16941, 17178, 78729, 50744, 7316, 554, 30965,
    77134, 79462, 50798, 69113, 44229, 30921, 72671, 60184, 50569, 23186, 42084, 51358, 70722,
    60106, 118444, 149270, 51506, 52845, 146853, 53481, 25565, 59650, 45169, 60333, 72911, 51222,
    41213, 64339, 51500, 60413, 52029, 60496, 154655, 52760, 53889, 61941, 52361, 53344, 78118,
    3538, 65306, 67111, 10825, 157707, 4775, 163618, 62357, 75234, 70531, 58146, 158404, 59069]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [22208, 63729, 16822, 50284, 33940, 64948, 63752, 70564, 50331, 31241, 63796, 25034, 28452,
    50393, 25123, 6993, 117525, 59147, 22403, 28906, 59285, 50708, 50627, 51164, 151823, 50344,
    59405, 50744, 50798, 25587, 17178, 31919, 64079, 30965, 67986, 50453, 22736, 60269, 120611,
    7421, 51358, 70722, 51032, 51222, 101042, 64245, 52845, 59389, 25565, 59797, 64042, 17853,
    24248, 65889, 69132, 64339, 60413, 69424, 61479, 60496, 51853, 47491, 40107, 53889, 52361,
    29038, 47655, 68677, 62269, 69914, 56093, 56234, 163641, 48634, 58146, 70271, 59069]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [22208, 33540, 63773, 33940, 63752, 23978, 28376, 25055, 63796, 25034, 40762, 50331, 70564,
    59389, 33958, 65823, 59147, 28885, 38483, 137421, 65800, 366, 25069, 44193, 28906, 6993, 6929,
    28452, 59259, 67986, 50459, 31241, 65828, 163654, 64056, 40979, 59233, 63993, 50482, 31919,
    28432, 44354, 63853, 7056, 40448, 66142, 59281, 64025, 50953, 40335, 50593, 50766, 7751,
    64079, 91798, 65864, 50927, 60751, 44985, 66031, 7560, 50798, 25883, 163664, 66280, 42414,
    59824, 51005, 59588, 44503, 50809, 25364, 50964, 34270, 17885, 29429, 22914, 44818, 41136,
    17739, 41021, 150495, 7265, 34180, 22866, 51164, 60238, 69095, 24346, 65932, 59797, 31451,
    17853, 44698, 8283, 32027, 65216, 60945, 7967, 38585, 50544, 64275, 60269, 38910, 25933,
    65966, 64042, 106619, 66645, 51376, 68462, 60141, 59924, 84442, 51222, 31847, 45669, 68354,
    99640, 66118, 29000, 51340, 40316, 22945, 108796, 50644, 66034, 108821, 51272, 51030, 65889,
    23020, 40472, 60413, 60873, 23034, 19028, 66080, 2143, 156788, 108600, 61479, 66351, 8862,
    51778, 66388, 38842, 68492, 66818, 152159, 52975, 66251, 28585, 53320, 51358, 8661, 18955,
    65213, 163686, 64339, 28749, 9082, 158498, 163697, 45327, 35271, 45813, 52098, 51750, 163712,
    163742, 106686, 66184, 32033, 39933, 52534, 40660, 9385, 26134, 66439, 52676, 52227, 47491,
    102840, 64245, 66468, 66957, 113431, 40107, 52889, 86760, 146853, 66567, 52290, 53992, 54041,
    11450, 109429, 35089, 163429, 52361, 65541, 53254, 23150, 54559, 163120, 2608, 41600, 62053,
    66621, 40805, 46349, 51316, 64163, 8466, 162970, 66716, 91992, 9182, 38958, 45761, 163756,
    91907, 71455, 66800, 24664, 51853, 163768, 162758, 23094, 23463, 61576, 61609, 68392, 109232,
    66874, 26623, 9976, 20146, 9449, 109117, 10034, 66899, 61163, 53747, 77399, 32565, 66942,
    92444, 52845, 66972, 67010, 9488, 109395, 52878, 157343, 9510, 10268, 53018, 53029, 61850,
    142325, 66590, 26879, 163787, 67058, 53344, 68205, 53438, 29038, 47655, 93081, 67111, 114654,
    163802, 54852, 67162, 162795, 36180, 72567, 163820, 68694, 163827, 110110, 13156, 55495,
    55572, 67289, 103632, 113979, 113523, 107840, 55779, 55983, 98434, 163855, 113751, 110826,
    162818, 56407, 163641, 67446, 62712, 163038, 64803, 48390, 99973, 155581, 56571, 67484,
    163863, 162595, 67518, 62868, 56790, 163329, 63087, 41651, 114064, 94700, 67630, 57149, 57157,
    147201, 123939, 33107, 68541, 75897, 113775, 67665, 155612, 119661, 64850, 163884, 57511,
    57547, 49308, 67741, 57753, 163895, 49832, 68563, 163913, 58315, 112136, 163607, 112169,
    58492, 67903, 58922, 67939]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [70275, 31747, 6857, 50284, 25007, 6822, 22341, 50708, 59172, 68305, 65784, 18004, 70608, 50374,
    27955, 68815, 68332, 25141, 33631, 70626, 8170, 23387, 70707, 17054, 31340, 64134, 162287,
    7181, 28621, 34578, 84470, 554, 77203, 52433, 65397, 9696, 134376, 113422, 52819, 146564,
    149465, 114224, 152879, 114018, 68551, 105772, 84207]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [31747, 50274, 6822, 6857, 33552, 65784, 50374, 17088, 22487, 59172, 18004, 68305, 25141, 64011,
    70604, 50579, 27955, 100384, 70608, 68332, 33631, 68798, 7628, 64134, 18169, 90720, 31340,
    28621, 554, 25568, 68436, 8170, 17911, 155771, 46432, 72486, 99439, 113322, 31710, 91006,
    11502, 70707, 31458, 63945, 59982, 163926, 17402, 65991, 113043, 59900, 8125, 102253, 113422,
    52819, 3300, 71532, 66531, 107357, 71308, 10437, 42399, 35607, 114224, 66600, 32345, 68674,
    67307, 114018, 110805, 93920, 113128, 68509, 163946, 68524, 163954, 106268, 114111, 111902,
    112070, 67917]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [70275, 31747, 50284, 6822, 25007, 50314, 16822, 70581, 50708, 50393, 25181, 59405, 59172,
    50374, 70608, 50353, 33631, 65784, 64134, 69132, 23387, 70604, 44476, 70626, 59982, 44887,
    60860, 44294, 50434, 70707, 18233, 28719, 51447, 90720, 77203, 65397, 9696, 60496, 52519,
    134376, 52817, 66507, 52996, 23576, 67307, 56093, 67415, 68740, 58146, 67859, 58354, 67917,
    58898, 84207]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [31747, 50284, 6822, 67958, 6857, 50314, 63978, 65784, 50374, 22487, 25141, 59312, 59172, 59417,
    68371, 68305, 50579, 64011, 44294, 51051, 68332, 33631, 460, 64134, 68344, 64325, 90720,
    46432, 50434, 44476, 59982, 31340, 8170, 18169, 155771, 113322, 23387, 52996, 35607, 63945,
    68436, 65991, 113043, 59896, 52433, 66731, 65397, 66780, 52126, 52494, 52519, 42660, 51887,
    61617, 71532, 53889, 66507, 71308, 10437, 66600, 67307, 56202, 93920, 110850, 68509, 56948,
    68524, 57105, 111902, 68551, 68586, 58354, 67917]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R00.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (0,1,3) (7,7,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (0,1,3) (7,5,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (0,1,3) (5,7,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (0,1,3) (5,5,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,3,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (0,1,3) (7,3,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (0,1,3) (7,1,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (0,1,3) (5,3,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (0,1,3) (5,1,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,1,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,7,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,5,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,7,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,5,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,3,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,3,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,1,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,3,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,1,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,1,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (0,1,3) (7,-1,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (0,1,3) (7,-3,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (0,1,3) (5,-1,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (0,1,3) (5,-3,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,-1,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (0,1,3) (7,-5,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (0,1,3) (7,-7,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (0,1,3) (5,-5,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (0,1,3) (5,-7,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,-3,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,-1,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,-3,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-1,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-3,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-1,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,-5,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,-7,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-5,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-7,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-3,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,7,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,5,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,7,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,5,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,3,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,3,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,1,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,3,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,1,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,1,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (0,1,3) (-5,7,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (0,1,3) (-5,5,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (0,1,3) (-7,7,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (0,1,3) (-7,5,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,3,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (0,1,3) (-5,3,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (0,1,3) (-5,1,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (0,1,3) (-7,3,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (0,1,3) (-7,1,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,1,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-1,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-3,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,-1,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,-3,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-1,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-5,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-7,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,-5,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,-7,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-3,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (0,1,3) (-5,-1,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (0,1,3) (-5,-3,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (0,1,3) (-7,-1,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (0,1,3) (-7,-3,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,-1,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (0,1,3) (-5,-5,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (0,1,3) (-5,-7,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (0,1,3) (-7,-5,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (0,1,3) (-7,-7,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,-3,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (0,1,3) (0,0,-1) (1,1,0) R00.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (0,1,3) (0,0,-1) (1,1,0) R00.union 0 :=
  done0

end Sun273568.Quad.Geo2.R00.NegZ
