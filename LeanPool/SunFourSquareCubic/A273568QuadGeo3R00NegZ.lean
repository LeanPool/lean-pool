/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R00Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R00.NegZ
/-- Packed bitset 0 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask0 : Nat := sunMask% [
  "f672ffff6237fefafbf66fb3fffffff66f37ff7333ff773ffffffff77f33fffffff7fa73fff233ffeafff6",
  "6273f6f2b3f773b7ffffff6662ff666f2g20/6ff2bf7f33ffffbbbfffffff77f3bffffffeffeab77fffbef",
  "eafbffffffe6f22b7773bbffffff666aff777337feeaeb666ff3ffffff666f23f77333g12/eefffbffffff",
  "f77f2367f223effafb666263f6f223g12/66f2ff667227fefaeb677f2fffffff66ff237773337f733bffff",
  "fff6f32bffffff677eef67f667effbfb667af3e6f2ff7773b3fffffff777ff666727feeeeb777f77ffffff",
  "e66f237777337f7ff3ffffffe67763ffffffeffeaf77f623efeefb66766bf7f6237f7733ffffff6f6fff6f",
  "6f27ffffeb6f6fb3ffffff6f6f237f7fbf7f7f33ffffffef7f23ffffff6ffff36fff23fffffb6f6f63efff",
  "23ff7f33ffffff7ff2ff7ff227feffebfeffbbffffff77ff3377f33f7ff333fffffff6f32g22/afff6f263",
  "f7f2a377f737g114/6762ff67662fffeafb676f2bfffffff77f2bf7733f7f7f3bffffffef732bffffff677",
  "a2be7f22befeaff67726be7f32f777f3bfffffffffbff77733ffffffff77f33g12/777f337f733bfffffff",
  "77333ffffff77fb3b77f337fffbfb777373f7f333fffbbbffffff6763ff6f632fffefef7f6f2bffffff67e",
  "f2bff73ff7f73fbg18/677b2b6fff2befebfb6763fbeffbfb77733bg223/663ffeeebaffeebef666f27fff",
  "fff766f27g10/bfffffffe77367ffffffe77f27ffffffefebff666f67f6f32f777337ffffff6662ffff777",
  "7feeaeb666f67ffffffe66f737773737f7373fffffff67363ffffff7f7bf3effaebeffefb6f6263f7f373g",
  "229/eebfff6f3affffffff66fabfffffff77fbbf773bbff73bbg21/babf7f3abfffffff773fbfffffff7f3",
  "bbfffffff662ffff622ffefafbf6g11/77f3bfffbbbff7b3bfffffff6f32bfffffff77a2bfff6abfffffff",
  "6626ff6f62bfffbbffffffff7f3fff7f337fffffbf7ff77fffffff7ff37f7f3b3fffbf3fffffff7ff33fff",
  "ffff7ff77f7f37ffffbfbf7fff3f7f333f7ff33g114/66ffff66ff6fffffff66ffafffffffe6ff2ff7ff3f",
  "7g11/e6ffafffffff67ff2f67ff2fffffff66ff6ff6ff2f77ff3g115/7ff3ff666227fffffff66f23fffff",
  "f666f677ff3377f7333ffffffe6772bg12/67f223efeafb7773f3e6ff637f7333g114/6672fffffffffefe",
  "fb667ff3ffffffe67ff3fffbfb7f73f3fffffff673f3ffffff6f7af36ffaf3effafb6672f3f7f3f37777f3",
  "ffffffeeeaff666227feeaef6e6f23ffffff676f2b7773337f7333ffffffe673f3ffffff677a236ff223ef",
  "eafbeeeeefe6f223777337ffffffffeaffefeaafffeeefffffbbffffffffefabfffffffffbbbffffffefff",
  "abffffffeffaabeffeabeffafbefeaebg18/7fe2ff7f6227ffffff7f6f2fffffff7f6f2fff73337f733bff",
  "fffffffb23g16/abffebfbff62f3fffa33g12/e6e2ff66622ffffaeb666f2bffffff676f2b77733b7f733g",
  "19/6ffafbe7f22fefeafb66626be6f22bg12/"]

/-- Packed bitset 1 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask1 : Nat := sunMask% [
  "g145/7f7g26/efffeffffffbeffag18/bbfffffff66g10/eeffbfffff7g13/77f77g17/bfffffff77f7fff",
  "ff73fffffffefffbffffbbg12/eg14/affef7f2g15/7f73ff77g20/ef7feg15/7bf3effffffff7f7ffffff",
  "f77g17/7f7g14/7f77g16/7fbg15/67bffeffff6777bf7ff3fff773bffffffef6g14/b7f7fbbg14/7fff7f",
  "7ff7ffffffff7ffbg29/befffbbff7fb7ffffff7g12/effffffffbg13/77ffff7ff777fffffffff37g22/a",
  "fffefbfbfff6ff7ff7g116/eg14/bfbg41/bffffffefffefeffbfbffffffeffffbeffbbfffffbbg28/33g1",
  "2/7f7f737f7f7g28/bffffffff7f7373fff77ffffbbbfffffff7g43/7g21/7ff6fffff7bfffbg11/bfbfff",
  "77g224/6g13/bg41/bfffffffff7ff7g14/6ff6fffffff7fff37fffffff7g15/bff7f77g13/7f777fff77g",
  "10/773g17/bffffffff737ff7f37bg230/eg19/abg17/bg28/eg18/bg10/bbg81/6effffffffe7f6ffef6g",
  "230/67g16/efffag47/ef6g11/e7ff6ff6g144/efa7g35/bg18/efeffff7f3f3e6fffbfff7f7g114/eg14/",
  "efbeffffbg20/77g10/7bf3ffffff6fffff6ffaf3effeff6f73f3fffbff7f77f3g19/effffffefag15/777",
  "7fff777g40/efffffff7ff737g90/efffeg37/7f6fag15/7f777fff7g12/7g16/ebffffffff7g36/bg22/7",
  "7g35/36fffffffff776bfffbbbg12/"]

/-- Packed bitset 2 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask2 : Nat := sunMask% [
  "g145/7f7g26/efffeg39/eg35/7g29/7g16/eg37/bffef7g45/eg19/7g12/7g65/7g17/6g23/7g10/7g53/",
  "7g41/7g31/bg34/bg158/eg14/bg50/efffffeg11/efffffeffbg192/eg22/bg231/6g55/bg27/6g23/7g1",
  "8/7g16/7g48/7g239/eg19/ag47/eg112/6effffffffe7ffffff6g466/efeg55/efeffff7f7g11/7g116/e",
  "g17/eg26/7g20/6fffff6ffeffefffff6ff7fffffbff7ff7g104/7ff7g92/eg41/7g23/7g80/bg22/7g37/",
  "eg16/bg14/"]

/-- Packed bitset 3 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask3 : Nat := sunMask% [
  "g145/7f7g26/efffefffffffeffeg27/7g35/77f7g26/77f7fffff7g99/7g32/7g43/7f7g17/7g17/6g15/",
  "7g16/ef6g15/7g19/7g17/7g64/eg202/eg65/efffefeg11/eg59/7f7g70/7g392/7g25/7fff7ffffffff7",
  "g21/7g35/7g31/7g254/eg47/eg361/6g17/eg51/ef6g15/eff7g144/efe7g54/efeg191/7fffffffff6ff",
  "fff6ffff7g43/effffffefeg15/77f7g59/7g90/eg41/7g127/7g37/7g31/"]

/-- Packed bitset 4 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask4 : Nat := sunMask% [
  "g145/7f7g26/efffeg39/7g11/eg22/77f77g25/7ff7fffff7g17/bg28/bffff7g24/7g22/7g30/7f7g43/",
  "7f7g17/7g17/6ffffeg10/7ffffff77g10/7g15/7f7fbg24/7ffffffff7g41/7fffffffff7g21/bg13/77g",
  "19/37g34/7ff7g119/eg14/bg50/efffefeffbffffffffefffffeffbbg49/7f7f777fff7g52/bfffffffff",
  "7g43/7g21/7ffeg22/bfffff7g225/6g13/bg41/bfffffffff7ff7g30/7fffffff7g18/7f77g22/7g11/77",
  "g31/7f37g251/ag161/eg11/effeg232/6g17/eg51/eg17/eff6g144/efa7g54/efefffffffffe6fffffff",
  "7f7g129/eg29/7g11/bffffffff6fffff6ffaffeg14/bff7ffff7g19/effffffefeg15/7777g46/eg10/7f",
  "7g90/efffeg37/7fffbg17/77ffff7g12/7g86/77g35/36g11/effffbbg13/"]

/-- Packed bitset 5 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask5 : Nat := sunMask% [
  "g145/7f7g16/7f3fffffffefffeff7ffffffeg12/bbg13/7f7bfffffffffeeaff7f6ff7ffffffffefffff7",
  "777g33/bfffffffffeeffffefebg13/effbg11/aefef7fffffffffeg26/37fffffffef7fffeff66fffffff",
  "ef7ff7efffffff77f7g19/eeeg16/effff7f7g16/77g15/7f67fffeffff6777ffffebfff77ffffffff7f7g",
  "19/bg23/77ffffffff7f3g13/7fff7fffffff7fff77ffffffff7ff7ffffff7ff3g18/bg19/7ff377ffffff",
  "fff33g37/7ff7f7g114/effbg11/ag41/bbfffffffefffbfeffaffefffffefffffeffbbg122/7f7g12/eff",
  "fffafffffffeg11/7ff7g21/7ffefeg20/bff7ff7g225/6f3g12/ef7fffbg34/bg30/e7fefbfffff3f7fff",
  "ffff67g10/effeg19/777f77g16/77g12/efffefefffff6f6f6g257/ag47/bfffffeg32/6f7g66/effff6e",
  "ffffffff6776ffefeg449/3g16/efeg16/7g17/7g20/efeffffff7ffeeffeffffbg116/6ff3g11/effeg11",
  "/eg14/3f7g11/7ffffff6fffff6ffaffefffff6ff7f7fffbff7ff7f7ffffffeefbfffffffffeeeefefefag",
  "15/7777fff377g24/6ff66fffffffefefefeefaaf7ff3f7g20/eeefffffbfffffffffeg12/bg12/bg19/ef",
  "ffffefffeg19/7g21/bg17/777g16/7g34/bg14/7f7g11/beg20/7777ffff37g26/7f3efffffffffefefff",
  "fbg14/"]

/-- Packed bitset 6 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask6 : Nat := sunMask% [
  "g145/7f7g16/7fffffffffefffefffffffffeg29/7g17/7g17/7g46/eg37/bffef7fffffffffeg35/eg19/",
  "7g12/7g47/7g17/7g17/6ffffeg17/77g173/bg158/eg14/bg41/bffffffffefffffeffeffefffffeg201/",
  "eg254/6g20/bg34/bg52/7g33/777g45/7f7g259/ag47/bg38/eg73/6effffffffe7g510/7g20/efeg18/b",
  "g116/eg17/eg26/7g26/6ffeffffffff6g11/7ff7g53/7g50/7ff3g86/efffffeg65/7g80/bg22/77g35/7",
  "eg31/"]

/-- Packed bitset 7 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask7 : Nat := sunMask% [
  "g145/7f7g18/3fffffffefffeg40/bg11/bfffffff7g61/eg25/bg11/bg73/7fffffffff7f7g45/7g17/7g",
  "17/67g142/3g41/3g11/33g42/7g114/eg14/bg41/bbfffffffeg17/eg132/7g40/7ff7g21/7ffefeg23/7",
  "ff7g225/6f3g18/bg34/bg41/3fffffffffeg34/77ff77g30/efffefffffff6feg346/6f7g66/effff6eff",
  "ffffff6g457/3g35/7g176/7ffbg14/eg11/eg28/7g12/6ffeffffffff6ffff7ffffff7g164/bg12/bg49/",
  "7g21/bg18/77g16/7g51/7g11/bg23/77ffff7g29/7eg31/"]

/-- Packed bitset 8 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask8 : Nat := sunMask% [
  "g145/7f7g26/efffeg57/eff7g16/77g43/eeg36/bg42/7g30/7fffffffff7f7g38/effff7f7g17/7g17/6",
  "7ffffffff6f77g10/7g30/bg24/7g10/bg13/7g28/7ffffff7g21/bg19/7fff77g10/3g37/7g119/eg14/b",
  "g41/bbfffffffefffffeffaffffffffeg132/7g43/7g21/7ffeg28/7g225/6g55/bg43/7fffffff7g56/77",
  "g24/7fff7g257/ag47/bg38/eg73/6effffffffeff6g538/7g11/bg163/7g11/7ffffff6fffff6ffafffff",
  "fff6ff7f7ffffff7ffff7ffffffeeg16/efefag16/777fff777g36/efefefffffff7ff3f7g28/bffffffff",
  "feg25/bg29/eg41/bg17/777g16/7g63/bg23/7g35/3efffffffffefeg19/"]

/-- Packed bitset 9 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask9 : Nat := sunMask% [
  "g145/7f7g18/3fffffffefffeg37/7ffbg11/bff7ffff7g15/7f7g33/bfffffffffeg25/bg11/bg42/7g16",
  "/6g13/7fffffffff7f7g45/7g17/7g17/6fffffffff6f7g11/7g116/7g41/7g15/3g37/7ffff7g129/bg50",
  "/eg17/eg132/7g65/7ffeg254/6f3g14/7g38/bg41/3fffffffffeg82/6feg346/6f7g71/6fffffffff6f7",
  "g455/bg35/7g47/7g131/3g14/eg40/7g12/effaffffffffeffff7g171/bg12/bg49/7g39/777g16/7g49/",
  "7f7g11/bg21/7f77ffff3g29/3g32/"]

/-- Packed bitset 10 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask10 : Nat := sunMask% [
  "g15/bg92/6fffff66g29/7f7g26/efffef7ffffbeffag27/7fffff7ffbfffffffffeg16/7ff7g18/bg10/e",
  "fffff7g12/bf7ffbbg12/7fffffffffbffffbfb7g17/7ffffbg16/7bffffff7g20/bfbffffff7ffff7g13/",
  "6fff7g11/7g13/7f7g15/7f7f3g15/6fbffeffffffffbf7fffffffff3ffffff6fefff6fffa7fffffb7fffb",
  "g35/b3g29/befffbbffffb3ffffff7fffffffffa7feffefffffbbg12/77f7g15/7f33g22/bfffffbfbf7f7",
  "bb7g119/efefffffffbffffag41/bbfffffffefffefeffebfffffffefffefefffbg19/7fffbg30/bg28/7f",
  "fff7fffffbg17/bbbfffffff7g74/bbg247/6efffefffafffebeg38/7f377g10/7g13/eg11/7fff3ffffff",
  "ff6effffffff7feeaeb6fefe7g17/bg15/7f3g15/efbffffffeffbfbf7f7fbg229/efffffeffag11/abg17",
  "/bg28/effffffbfffffffffbfbg10/bbg16/effefffbg23/bg28/7g20/eg26/bffffffbg40/33g10/7ffff",
  "f7ffffbfffffffbffff3bffffbbg114/6ffffffeffefffffff6g51/efffff3g11/eff6ff3g121/7g19/efa",
  "7g17/7g13/7ffbbg15/6bbg11/be6fffbfffbf3g129/efffffffbg42/6fffff6ffefbeffeg11/7fffffffb",
  "ffffffffeg10/efeffffefa3g15/773g38/eg10/7ff3bfffb37ffffffffefffffffeg55/eg17/efffeg30/",
  "7ffffff7fffbg16/773g15/b33g16/bbg17/bg14/eg34/7f77g34/77g11/eg19/"]

/-- Packed bitset 11 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask11 : Nat := sunMask% [
  "g108/7ffffff6g29/7f7g26/efffefffffffeffeg27/7fffff7g29/7ff7g29/efffff7g31/7g17/7g17/7g",
  "21/7fffffff7g29/7ffff7g43/7f7g17/7g17/6g15/7g16/efefffffffe7ffffff7g40/7g30/eg27/effef",
  "feg199/eg71/eg11/efffefeg92/7g33/7g380/77g10/7g25/7fff7ffffffff7fffffffff7g11/7g33/7f7",
  "g31/7f7g240/eg11/eg98/eg77/eg232/6ffffffeffefffffff6g51/eg17/eff6g144/efeg259/6fffff6f",
  "ffffeg42/effffffefeg16/7f7g38/eg20/7g16/eg73/eg34/7ffffff7g20/7f7g17/7g50/eg34/7g38/7g",
  "31/"]

/-- Packed bitset 12 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask12 : Nat := sunMask% [
  "g108/7ffffff6g29/7f7g26/efffeffffffbeffag27/7fffff7ffbfffffffffeg16/7ff7g18/bg10/effff",
  "f7g12/bffffbbg12/7fffffffffbffffbff7g22/bg16/7bffffff7g20/bfbffffff7ffff7g13/6g29/7f7g",
  "17/7g17/6ffffeg10/7g16/6fffffffffa7fffffb7fffbg35/bbg29/befffbbffffbbg222/efffffffffbf",
  "fffag41/bbfffffffefffefeffeffffffffefffffefffbg23/bg30/bg28/7g10/bg17/bbbfffffff7g75/b",
  "g247/6ffffffffaffffbeg40/377g10/7g13/eg15/bffffffff7fffffffff7fffffbfffff7g33/7f3g17/b",
  "fffffffffbfff7f7fbg250/abg17/bg28/effffffbg11/bg10/bbg97/eg232/6fffffffffefffffff6g51/",
  "eg17/eff7g144/efa7g65/be6fffbfffff7g129/efffffffbg42/6fffff6ffeffeffeg19/bg19/effffffe",
  "fag16/777g49/7ff3bffff37g16/eg73/efffeg30/7ffffff7fffbg16/777g16/37g17/bg17/bg49/7f7g3",
  "5/77g11/eg19/"]

/-- Packed bitset 13 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask13 : Nat := sunMask% [
  "g108/6fffff66g29/7f7g26/eg11/effeg27/7fffff7g62/eg37/7g35/7g29/7g29/7ffff7g43/7f7g17/7",
  "f7g15/7g32/efeg56/7g30/eg233/efeg69/eg17/eg92/7g33/7g380/77g10/7g25/7fff7ffffffff7g55/",
  "7f7g265/efffffeg266/7g11/7g145/6g69/eg549/eg20/7g153/7g70/eg34/7f7g68/"]

/-- Packed bitset 14 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask14 : Nat := sunMask% [
  "g15/bg92/6fffff66g29/7f7g26/efffff7g36/7fffff7ffbg59/efffff7g17/bbg12/7g14/bfbg23/bg16",
  "/7bffffff7g29/7ffff7g13/6g29/7f7g15/7f7f7g15/6g32/efffffefffa7g47/7g30/efffbfffffbffff",
  "fff7fffffffffa7ffffeg19/7g20/3bg34/7ff7g119/efffffffffbffffag41/bbg13/effebg13/efffbg5",
  "4/bg33/7g23/bbbfffffff7g74/bbg247/6ffffffffafffebeg38/7f377g10/7g29/bffffffff6ffffffff",
  "f7fefaebg23/bg15/7f3g15/efbg15/7fbg229/effffffffag30/bg35/bg43/efffbg73/eg232/6g69/eg2",
  "3/3g352/eg59/efbg23/bg100/3bffff37g16/eg108/7g27/7f7g17/7g16/bbg17/bg51/7g68/"]

/-- Packed bitset 15 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask15 : Nat := sunMask% [
  "fffffffffe77fffefbg22/73g16/73g10/7ffffeg12/7bfffefbfffff7ffffff66ffff66eg22/efffbf7f7",
  "g15/7ff3fffffffefffef7ffffbg30/66ffff77f337feeaeb66eff7ffffff6eeff3f7f373g30/6ff23bfff",
  "ffffeeaebfffffbg12/7ffffffffbbffffafb7g16/3fffffbg16/3bffffff7fffff7ff67fffffff7ffbf3f",
  "fffff7ff7f7g13/6e73ffeeeeff7ff7ffffffffeeffff7f7g15/ef7g12/bffff63ffffffff6f67g10/73g3",
  "31/efffffffffbffffafbg21/bg14/effbbfffffffefffafeffabbffffffeffaebeffbeg19/77f77ffffff",
  "ff7ff77g12/77ff77g13/7f777ffffff77ff7g13/77f777g19/7ffffffffafffffefffffbbg43/7ffeffff",
  "fbbfffffff7g239/6ffffefebaffeebef77ff3fffffff7ffff7g18/e7f377fffffff7ff3g13/6fef67fffb",
  "fff7ffb7fffffff6fffffff777fefaebg21/bfbg13/6f373ffffff7ffffffffafbffffff6fe263fffbfbg2",
  "29/efffff7f3fffffffff6eg16/7f3g35/3fffffffff7f3fffffffff7f3fffffffff6ffffffe2affffffff",
  "6g35/6f33bg10/3ffff6bbfffffff6ea6ffefefffffbbg223/6fffff66ff6fffffff66g10/eeg23/6ffbff",
  "fffff77ff2fffffbfffffff77ff6ffeffeg130/37ffffffff6ef2bffffffefefffffff7g46/3fbeefffbff",
  "f33bg115/6g11/efefffffffbg15/bfbg13/6f7f7ffffff6fffff6ffafbffffff66f2f3fffbfb77fff3fff",
  "fffeeffffe6f227fefaffeeef2fffffff6ffffb77f377g42/efeeefeeffeb77f737g12/effaafffeeeffff",
  "fbbffffffffeffbg22/bbg27/aeg25/7ff337g10/bg16/777g15/b33g16/bbfffffffff7f7fffbfbg13/7g",
  "28/6fefff77f37bg30/effbbfffffffeeebebeefbfbg12/"]

/-- Packed bitset 16 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask16 : Nat := sunMask% [
  "g108/7ffffffeg27/bf7f7g26/efffeffffffbg31/7g12/efefffeff7g11/7f7ff77g34/7g12/bfffffbg1",
  "2/7fffffffffbffffbff7g16/3fffffbg16/7bffffff7g20/bfbffffff7ff7f7g13/efffffeeeg16/effff",
  "7f7g17/7g17/6g23/7g332/efffffffffbffffag50/efffbfeffaffffffffefffffeffbg50/7fff77g28/7",
  "g38/7ffffffffeg11/bg44/7ffeffffffbg247/6ffffffffaffefbeg13/7ffff7g19/7f377fffffff7ff3g",
  "29/bffffffff6g11/effebg37/7ff73g15/afbffffffeffbfffffbfbg337/eg68/7g20/eg468/efaffffff",
  "fefeg54/bfbeefffbfffbfbg137/bg17/bg17/7ffffff7fffff7ffbg17/bff7ffff3ffffffeeg11/efaffe",
  "fefag16/777g42/efffefeffffb7ff7b7g16/efffefeg15/eg55/eg29/bg11/bg17/77g17/7g17/bg17/bg",
  "49/7f7g48/eg19/"]

/-- Packed bitset 17 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask17 : Nat := sunMask% [
  "g40/7g17/7g11/7g37/6ffffffeeg26/bf7f7g15/7ff3fffffffefffeg37/7g13/eaef7eeff7ffffff7fef",
  "f7f7f773g33/bfbffffffffeaeffffffbg21/bbffffag19/3fffffbg16/7bg15/6g23/7f7g13/efffffeee",
  "eg20/7f7g15/ef7g17/6fffffffff7f77g10/7g342/bffffafbg48/efffbg13/effafbeg126/7ffffffffe",
  "fffffeffffffbg43/7ffeffffffbg247/6fffffffbeffefbef7g35/e7f3g26/efffeg20/6g14/ebg37/6ff",
  "f3ffffff7g10/bffffff6fefeg244/bfffffffffeeg16/7f3g47/3g11/3fffffffff6g17/eg50/7ffff6ff",
  "fffffff6ee6ffeg457/bfffffffffeefffffffffefefffffff7g46/3ffeeg147/bg15/bfbg17/7g15/bg11",
  "/3f3g11/bg123/aafffeeeffffffbffffffffeffbg22/bg28/aeg29/bg29/77g17/7g35/bg13/7g30/efff",
  "fff37bg33/bfffffffffeebebfefffbg12/"]

/-- Packed bitset 18 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask18 : Nat := sunMask% [
  "g108/66ffff66g23/efffbf7g28/efffef7ffffbg30/77ffff77ffbfffeeeg20/7fffbg30/7ff6g19/bg12",
  "/7fffffffffbffffbfbg17/3fffffbg16/7bffffff7fffff7ff7g20/7ff7f7g13/6fffffeeeg15/eeffff7",
  "g19/7g17/6g356/efffffffffbffffafbg39/bbfffffffefffefeffefbg12/eg87/7g38/7ffffffffag59/",
  "effffffbg247/6ffffffffaffeebeg13/7ffff7g19/7f377g10/7g29/bffffffff6fffffffff7fefaebg23",
  "/bg13/7f7f3g15/efbg17/bg229/eg107/eg56/7bg10/7g20/eg232/6g29/eg39/eg175/efeg57/eefffff",
  "ff3g171/7g45/3g21/ag25/7g49/efffbfff7b7g16/efffeeg16/eg86/7g29/7g16/77g17/bg17/bg103/e",
  "g16/"]

/-- Packed bitset 19 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask19 : Nat := sunMask% [
  "fffffffffe7ffffeg42/7g11/7ffffeg32/66fffff6g23/efffff7g17/7ff7fffffffefffeg37/77fffff7",
  "f777feeeeg13/6eeff7f7fff7g30/6ff6g32/7g34/7g22/7g13/7ff7g20/7ff7f7g453/eg50/eg23/eg24/",
  "7f77g25/77fff7g13/7f777ffffff7fff7g38/7ffffffffeg59/eg254/6ffffffefeffeefeg37/e7f7f7g3",
  "7/7g11/6fffffff7f7fefeeg38/6f7f7ffffff7ffffffffeg255/7f7g27/7g59/7f7g557/77g19/efeg292",
  "/efffff6f6e7g18/6fffff7ffff7g48/eeffef77fff7g15/eefffeeg16/eg84/77g30/7g16/77g49/7g34/",
  "7g53/eeg16/"]

/-- Packed bitset 20 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask20 : Nat := sunMask% [
  "f1f2f8f1f0f0ffbaf1f1bdfffffffff7f2f0f1b0fffff0fff7bffff5b0f1ffbff6f1b1f0ffb0f0fffffff1",
  "b9f0f9bff8f1b1f0f9baf866f6fe66e6f666fe66g12/e6e66666f6f6fff6ef66e66fe6e6676feff6efeeee",
  "g24/66f6eeffffff04f20944f4472f880f0088f7ffffff46c7478090010ff08faaaaafffffff3faff3ffff",
  "ffa889f9ffffff808105888f8908f00fcccccd0ff2080f88202faa2f0f8874ffffff1f82402fbf22g12/9f",
  "80012faff28fec8c0f85f0ffffff4fe54c8f8f980f92808f8888f1f31ff0801ffaaaaff1884ffffffff482",
  "0ff0d00ffff0cffaaaaff4a00fffbffff9b8cff490fffffffff4810fffbf9ffedccff8888g109/02ff0f26",
  "bf22ffffff089f44ffffff049f00g12/33bf3f849f012fbff211bf11009ff4ffffff009f00889f8a44df44",
  "8f9fa8g108/10ff1802801000f81010885ffffffff492100092104ff4df26af3f849011ffaff623b2b222a",
  "2f2ffffff008110888f98009810ac8a98g108/00ff8800ff8032ffaf15fff5ffffff04ff8f88ff880fff8f",
  "66ffef84g10/45ffce8ffff0ffffff88fff888ff8f0fff8088ffa86ff64f6ff76f5fff5fcffc4fffffff6f",
  "ff6fcffc4f6fffef6fff6fcffdcf6fffff4ffc4f4ff4ffffffff4ffd4fcfffcf5ff44feffccffff208f080",
  "f0f0881ff1f9f5fffffffc8a00f2f2f2fffaaff2a22ff58001ffaff2f9a888f080f1ffffffff9111f8cf88",
  "f0f000f8f88822f2aa889a888098800198dcg12/00f081g12/849085afbff2ffffff0092f0ffffff2fb3e2",
  "989f8c009084cfdccc00f2c8009480048880g12/c4c6cfffffff1fff9faaaaff8488813fbff309a0808888",
  "f8ffffff018180888f8f049080888889ffffff2ff4440ff840fff844g12/0ffff0fff8ff2ffa7f8ff8452f",
  "fff20ff0400ff1f0ffffff0ff56f8fffc84ff4458ff8c86ff2082fc0006f88103f8846ffffff3ff3512f9f",
  "102ff08f3fa22faf88032fbff2afa8f82f82f0ffffff6fc544af9fc82f9010af888844f20840f248ffffff",
  "608a45ffffff4482044093805ff28f6fb22fffffff6fafff5fbb3162aff2ffffff40c308ffffffc29300d8",
  "9a8af4f67ef4c4c4fffffff4dcf4fffffff4c646f4d444fffffff6e66ff4c665fffff6f5f444f6e6f6ffff",
  "fff4c544fccfccf5d444feeeeef9f37999d9d91599d115df55ffffff1593f155d5551ff9ff3fb37f9d9151",
  "3fbffb15b1511191f5ffffff33b3f3999fd9f1b1519f99d96fff3a3fff22fffff22fff6effffff2fff2fff",
  "ff22afffaf2fff2fafff23ffffff3ffff2ag11/2fffa6affffaafffaaafffaag108/99fbffccfdfc88f8fe",
  "88f8fcffffffddfffd88fffcaffaffaafaff8cf8fdfffffe89f8fc88f8fcffffffbafbfe99fffd8cf8fc8c",
  "f8fc89fa88119159ffffff008cfcffffff448f080890f80ff08f32a22fffffffafaffb03a10846cffcffff",
  "ff0f8108888fc80f9f08d9bd99ffff08ff9f0fffaa22ffcc44ffffffffb200ffd544fff4cfffa2ffffc445",
  "ffaff2ffa010ff80f2ffffffff8300ff8f88ff9f04ffa8cg217/1ff71f4ff0002faa224ff845ffffff1fa2",
  "000ff4000ff28f2fa22f8f8803ffafffcfe4440f80ffffffff1f91008f8f880ff0008f88f810f209128001",
  "988889d88acdg12/5dd5f51ff08f36af2f9488057ffff7f5a00132a2f3ffffff95a101988f991092f198c8",
  "8990f20f10800010882011a844ffffff1482001092081ff08f33b3ff9cf8893ffff399a8889080f0ffffff",
  "10c1909a8ff998bac89f89a8"]

/-- Packed bitset 21 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask21 : Nat := sunMask% [
  "f1f2f8f1b0f0ffb8f1f1b9fffffffff5b2f0f1b0fffff0fff3bffff5b0f1ffbff2f1b1f0ffb0f0fffffff1",
  "b1f0f9bff8f1b1f0f9baf866f6fe66e6f666fe66g12/66e66666f6f6fff6ef66e66fe6e6676feff6efeeee",
  "g24/66f666ffffff00f20944f4470f880f0088f7ffffff44c7470090010ff08faaaaafffffff3faff3ffff",
  "ff8889f9ffffff008101888f8900f00fcccccd0ff2080f80202faa2f0f8874ffffff1f82002fbf22g12/9f",
  "80012faff28fa8880f81f0ffffff4fc5448f8f980f92008f8888f1f31ff0801ffaaaaff1884ffffffff482",
  "0ff0900ffff08ffaaaaff4800fffbffff9b88ff090fffffffff0810fff9f9ffcdccff8888g109/00ff0f22",
  "bf22ffffff009f44ffffff049f00g12/33bf3f849f012fbff211bf11009ff0ffffff009f00889f8a44df44",
  "8f9fa8g108/10ff1800801000f81010885ffffffff492100090104ff4df22af3f849011ffaff223b23222a",
  "2f2ffffff008110888f98009010888a98g108/00ff8800ff8032ffaf11fff5ffffff04ff8f88ff880fff8f",
  "66ffef84g10/45ffc60ffff0ffffff88fff888ff8f0fff8088ffa84ff64f6ff76f5fff5f4ffc4fffffff6f",
  "ff6f4ff44f6fffef6fff6fcffdcf6fffff4ff44f4ff4ffffffff4ff54fcfffcf5ff44fcffccffff208f080",
  "f0f0881ff1f9f5fffffff48200f2f2f2fff2aff2a22ff58001ffaff2f9a888f080f1ffffffff9111f88f88",
  "f0f000f8f88822f2aa8898880098800198d4g12/00f081g12/8490812fbff2ffffff0092f0ffffff2fb3a2",
  "989f88009080cfdccc00f288009080008880g12/44c6cfffffff1fff9faaaaff8480813fbff301a0808888",
  "f8ffffff018180888f8f009080888889ffffff0ff0400ff840fff844g12/0ffff0fff0ff2ff27f8ff0412f",
  "fff20ff0400ff1f0ffffff0ff16f8fffc84ff4458ff8c82ff2082f80002f88103f8846ffffff3f93112f9f",
  "102ff08f3fa22faf80032fbff2afa8f82f82f0ffffff6fc544af9f882f9010af888840f20840f200ffffff",
  "408a45ffffff4482004093005ff28f6fb22fffffff6fafff5fb33162aff2ffffff408300ffffff409300d8",
  "9a8af4f67ef4c444fffffff4dcf4fffffff4c646f4d444fffffff6e66ff4c665fffff6f5f444f6e6f6ffff",
  "fff4c544fccfccf5d444feeeeef1f3799999d9119951119f55ffffff1593f155d5551ff1ff3fb37f959151",
  "3fbff311b1511191f1ffffff33b373999fd9f191519f99d92fff3a3fff22fffff22fff66ffffff2fff2fff",
  "ff222fffaf2fff2fafff23ffffff3ffff22g11/2fff22affffaafffaaafffaag108/99fbffccfdfc88f8fe",
  "88f8fcffffffddfffd88fffcaffaffaafaff8cf8fdfffffe89f8fc88f8fcffffffbafbfe99fffd88f8fc88",
  "f8fc89fa88119119ffffff0088fcffffff048f080090f80ff08f32a22fffffffafaffb01a10844cffcffff",
  "ff0f8108888f880f9f08999999ffff08ff9f0fffaa22ffcc44ffffffff9200ffd544fff4cfffa2ffffc445",
  "ffaff2ffa010ff80f2ffffffff8300ff8f88ff9f00ff888g217/1ff31f0ff0002faa220ff845ffffff1f82",
  "000ff0000ff28f2fa22f8f8003ffafff4fe4440f80ffffffff1f91008f8f880ff0008f88f810f209108001",
  "9888899888cdg12/55d5f51ff08f32af2f9480017ffff7f1a00132a2f3ffffff118101988f991092f19888",
  "8910f20f108000108820118844ffffff1482001090001ff08f33b3ff9cf8893ffff399a8881080f0ffffff",
  "108110988ff9989a889f89a8"]

/-- Packed bitset 22 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask22 : Nat := sunMask% [
  "g59/bg17/bg11/bg17/bg108/2ffafffff7ffaffaff6ffef7g12/bff3f3ffffffeg23/effbfbffffffag17",
  "/effeffaff2affffb37fffaafefeaf6ffffffbffffabfffbbg12/bff333ffffffefffffffe7faffffffefe",
  "ffefffffffff7f7fffffff3f7bff3fffffbeeag15/efbffff77fffffeffaefeffff73ffffffffbffeff7f6",
  "fffffffff6g17/aeeeg109/3fffbff7ff77g18/3fffbbg12/33ff3fbfff3fffffff33ff3g18/3ffffff77f",
  "ff7bg113/baffbffbffbffefabbfefag12/bbffffbfefffffaeffffbffbbfffffffeg17/eefffaffffffff",
  "fbfbfefafbg108/67ffefffffffbfffeff7fff7g12/bfffff2g23/67ffefeg23/3ffff3afffebffffeffff",
  "77g10/e7g29/6g22/7g23/7ffffffeffffaaffbf3f7fffabg18/afbfff3fffbaffeff2ffffbbbg10/affbf",
  "2g13/3g11/3fafaaaf2f3affbfbffeeffef73fbg14/77f7g17/bbg25/eg12/3f3ffeffffffafffffbfff7f",
  "ffffbg12/efeg15/aaefffbffffbffffff6fffffebeffaffffff2feff6g14/effbg108/7ff3bg10/bbb7ff",
  "b7fffffff3ffffbbfffbb7ff7fffff3fffffbfbffffffbfffff7ff3fbg18/3ff3f3fffbbbf7f3aff3f37ff",
  "ffffffaeb67ffffffffefbef3f3b7fff3affff32g17/3ff3effeffffffffeg10/3f3fffefbaef6f6fff7f7",
  "fffffffff6fefeffffffffeffeg13/eefeff7f77g11/efffe6fefffffff6fffeg13/eeeeeg432/bbfbbff3",
  "f3g29/3ffbff3ffb2ef3g13/a3ff2g13/bffffbffffffbffffbg10/efffff7ffffefffffe66g11/effff77",
  "fff7effff7fffff777g15/efeg11/6g11/7fffeeg217/7ffffffffb37ffeaab6fff67ffffffffefbafffff",
  "f2ffbafafebefbfff33g10/7g18/ag12/affffe33ffbffbff37fffffffbg16/7ffff73fffff37ffffb7fff",
  "7fffffff7fffffffffbffffffb7fffbg12/bbffbbb7f3bff7f33fbffbab7fef6fffffffffefbfbffbbb3ff",
  "3afbffbg14/bffffff7f3feffffffbfeffbffffffbffbfbbfffaa"]

/-- Packed bitset 23 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask23 : Nat := sunMask% [
  "g216/6ffbffffffffbffbff6ffff7g60/ag26/bg17/bg53/7g10/eg12/7f7g45/7ffffffefffeffffff7g1",
  "2/effff7g140/7g48/3ff3fbfff3fffffff73ff3g160/bfffffbg20/eg23/eg17/eg14/bg128/bg29/2g24",
  "/7ffefeg23/7g230/3g17/bg14/77f7g17/bg41/3g57/beg21/eg288/7g73/7g48/eg17/effff7ffffffff",
  "f7g457/bg35/7fffffffff3ef3g13/e3ff3g361/7g17/6fff67g18/2ffbafffebffbffff7g10/7g148/7g1",
  "1/bg29/7ag26/7f7g32/"]

/-- Packed bitset 24 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask24 : Nat := sunMask% [
  "g89/bg126/2g11/affbff6ffff7g60/ag23/bg17/effbfeg42/efffffffe7ffffffffefeg14/7g20/efag2",
  "9/efffefeg22/7g140/bg47/73ff3g14/3ff3g160/bbffffbg44/eg32/bg158/bg24/7ffffeg87/eg70/bg",
  "29/bafffff2g17/ag18/3g11/3g18/effffffffbg77/bg25/bg30/ebeg15/efffffefeg141/7g15/bffffb",
  "7g28/3g20/7ff7g54/6g23/afffff2g17/bg60/eg28/eg17/effff7g513/3ef3g13/e3ff3g18/bg11/bg28",
  "/67g27/7g37/7g11/7g222/7g17/6fff6g47/7g161/af7fff6g23/bg61/"]

/-- Packed bitset 25 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask25 : Nat := sunMask% [
  "g59/bg29/bg126/6ffaffffffffbffaff6ffef7g15/7f7g30/effbfbffffffag26/bg11/bffffebfffffff",
  "fbffffbg21/37bg15/7fbg21/7f7g20/eeeg22/7ffffffefffefeffff7g12/eff7f6g371/afbfffag13/bf",
  "fffffeg23/eg22/bg127/7g10/bfffeg25/ag24/7ffefeg23/3ffffbg223/7f3g12/ef7g17/77f7g17/bg3",
  "9/7f3g25/bg14/eg17/effffffffbffffffefffffeffffbffffff2feff7g254/eg16/7g35/7g23/7g11/7f",
  "6g48/eff7f77g11/effff6fffffffff7g457/bg35/7fffffffff7ef3g31/bffffbffffffbffffbg330/7g1",
  "3/eaeb6fff77g11/bffffffeffbafffebefffff33g29/bg18/7g40/7bg16/7g24/bg24/7f3ffffffffbfff",
  "ebg14/efffffffffbffbag26/7f3ffffffffbffffbg18/"]

/-- Packed bitset 26 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask26 : Nat := sunMask% [
  "g89/bg126/7ffbffffffffafffff6ffff7g48/eg11/bg26/bg17/bf6g11/eg38/e7feg21/7f7g442/bg10/",
  "bbbfffbg12/bbg12/bg17/eg149/7g18/7fff7g18/bg23/e7ffefeg23/3ffff3g10/eg47/eg46/7g11/bbg",
  "10/bbg18/efffffffffbafffff2g17/ag18/7g11/7fffffffffbefffffffeffffff3g77/3fbg25/bg12/eg",
  "17/abeg15/efffffefeffeg138/7ff3bg10/bbf7ffb7fffffff3g20/3g14/bfffff7ff7g20/3ff3g11/bg6",
  "9/7g23/bf3g551/bbg37/bfffffbfef3g13/afff3g25/bg335/7g14/bbb6ffff7g11/efffffffffbag42/b",
  "g18/7fffbg37/bfffff3g35/bffffbg22/bfffffffbfffbf7fff6g11/bg11/afbg35/bg11/bg11/"]

/-- Packed bitset 27 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask27 : Nat := sunMask% [
  "g38/bg17/bffbffbffffbfffbg14/bffbfffffffbbffbfbfffbg119/7affbff6ffff7g36/7ffff7ffffffe",
  "g11/bffbg11/3ffefffffaffffeff9b37ffffffeffbfeg32/c567bffff3cffdbedfc5feffffffdffdg10/d",
  "7f7g226/3ff7ff77ffffff7fff77g24/3fff3fffff31fffffff1bf75ffdfffffffff3fbff5g12/bfffb9g1",
  "13/efbffbfbffbbbfbfbg14/bfffbbg23/eeffffeg25/bfbfag114/6fffedfdg10/77fff7g12/9ffff9g24",
  "/c5ffefcg28/1cfffe9ffff6ffff77g11/7g13/dffdffffffff7ffffffffdeg13/5g14/dg18/effffffff9",
  "f3fff9fbbg24/bg25/df9a8fdfdg11/1f1fffffffff3f0fbffaaffffefffffffeffffff3fbg14/9bf9g17/",
  "deg13/45g10/3ffbfffffffff3fbffeffdffeffffffbbff7afeffbg30/abafffffaffbffbff3effffeg32/",
  "effbg108/6fff2effd3ffefefb9fffb6g13/bf9fbdffffff3fa3ffffcffbbfbffbefbbf86ff7fcg20/b3f8",
  "fffff87fff28f1f37dg10/6g13/dbfbbdffffffffbf2fffffff7fefffffbb3d77fffeg19/b93f9ffbfag12",
  "2/dddfdf7g46/ddfdffddddfdfffffff7g16/dfddfdg228/bffffffffbg14/9g11/bffbg14/effbfffffdf",
  "fffffffbffbg11/bffcg41/bb99ffffffff33e33fffffffafaffbe3bb3ag15/1f9ffffffff9ff8dffdfdff",
  "ff3dff9f3fffefbfffff77g27/7fffff775ffefffffbfb5ffcg12/7f5g11/7ffag219/7fff7ffff33ffffb",
  "ff6ffbeg13/9ffdg16/ddffffffffdffdffffc5g11/3g14/9fdfffbfffbdff9fbfb9dffffbg16/dfdffdff",
  "ffffbfbfffffdffdfffffffdfffbg12/9dbff9g12/dffffdbfff2ff5bf3fbdcfaf7fff6g13/bfbfbffffff",
  "fbfbfffffffef7fffffddffbfddcfffffffff9dg12/bfffdfffff"]

/-- Packed bitset 28 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask28 : Nat := sunMask% [
  "g86/bffbg138/affbffeg53/eg29/efffffag17/effbfeg42/effffeg256/bg43/bfffbg178/bbbfbg46/e",
  "g32/bfbg114/efffeg67/eg29/efffefffffeg101/eg14/bfbg55/bg17/bg11/bffffeeffffefffffffeff",
  "ffffffbg75/bfbffefffffeg16/bg30/abag15/effffeg32/eg115/bg11/bffffbg28/bbg47/bg12/ag17/",
  "eg27/bfag17/bg26/bfbffffffeg591/ebbg13/efffbbg17/bg11/bg345/bffefffeg85/bg18/bg28/bfbg",
  "20/bg14/bffbg18/bfffbfffffffbfffbfffffeg47/bfffeg33/"]

/-- Packed bitset 29 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask29 : Nat := sunMask% [
  "g62/bg23/bffbfffffffbfffbg126/afffffeg89/bfffffff9fbg55/dffdg14/dg243/bg43/bg383/efffe",
  "dfdg94/dfffedffffeg101/effffffff9fffff9g75/9g11/9ffffeeffffefffffffeg95/effffffbbfffef",
  "fffbg30/ebg12/bffbeg37/eg111/efffafffffffefefbfffffeg43/eg45/e8f9g14/eg29/efffffffffef",
  "fffffffdg29/9g216/dfddfdg228/bg89/dg75/bbg17/9g11/9dffdfdfffffdffdfffffeg56/dg17/dg14/",
  "eg229/bg11/eg43/dffdg34/dfffbfffffffbfbfb9dg33/bg37/bg15/dfffffbfffbfffffffbfefafffffe",
  "g85/"]

/-- Packed bitset 30 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask30 : Nat := sunMask% [
  "g86/bffbg11/bfffffbg120/afffffeg53/eg35/effffeffbfbfffffffeffffeg42/effffeffeg472/bffb",
  "fffffbbfbg46/effffeg144/efffeg65/efeg28/befffebffffeg101/eg17/bg53/bg35/aeffffefffffff",
  "effffffbg77/bffffeg12/bbffffffffbg30/abag15/effffeg32/eg111/efffag11/bfffffeg27/bg15/e",
  "g48/bg42/bg647/eg15/efffbg51/eg59/eg29/eg229/bfffffffeg97/bfbfbffffffbg28/bfbg35/bffbg",
  "22/bfffbfbfbfffbfffffeg25/bfbg57/"]

/-- Packed bitset 31 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask31 : Nat := sunMask% [
  "g62/bg23/bffbfffffffbfffbfbfffbg224/9fbg55/dfffbfdfddffffffffdffdg284/bg37/bg19/bbg115",
  "/bffbfffffbbg48/eg149/efffedfdg93/9dffff9ffffeg67/dg33/effffffff9fffff9g59/dfdg13/9g11",
  "/9ffffeaffffefffffffeg59/ddg41/bbfffeffffbg30/ebg12/bffbeg37/eg111/efffafffffffefefbbf",
  "fffeg25/bg11/bffffbeffff8fffffdg23/9fffffafffffff9g96/bg177/dffffffdddfdg24/dfddfdg384",
  "/afbfffffffbeg15/dfdg11/ddffffdffffffff9fffffeg56/dffdg14/dg14/ag229/bg11/eg43/dffffff",
  "fddg28/dg11/9fbfbfdg33/bg22/bg12/dfbff9g12/dffffdffffafffbfbfbfefafffffeg25/bg59/"]

/-- Packed bitset 32 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask32 : Nat := sunMask% [
  "fbf6fbfbf3fffffafbg19/bfeg17/7fbg15/2g13/bfbfffbfbfffffbfafb66f7fff6e7f766fe67g13/6ef6",
  "776f6f7fffffff7f7ffe6f77fffffffefffeg37/6ff27bfff6672fee2f6ffaf7ffffff6fef67aff233ffff",
  "ffafeaag19/afebfbfffffffffbbfffefeb7ff3bfefeeef7ff27fffea37ffffff3ffaf7ffffff3fff73bff",
  "fbbg15/33bffffffbfffbf3fe7fbffffff7fff7fffefff7ff7f7ffeabbg433/3ff7bf3ff37f3fa33b7faff",
  "fffffff7fffbf7fa3befffffag17/a3ffbfbbfbfbfffffff7fb33abfffff7fff7affabg109/73fffbfaffe",
  "fffffff3ffff7ffffffaeffffbfffffafffffeeffefeeg10/67ffefaffffbg12/bfffff3ffff3aaffeb6ff",
  "66ffff76f7fff7feffe7fffffff7fffffeffeffffffffefff6feg11/6fffff7ff7ffffffff7fff7fefffef",
  "7ff7ffeffeeffffa7fffe2ffffee7ffffbg10/efa7fffffffffbafffea2ffff337g10/affffbg11/3b7ffe",
  "feffff3b7fffeeff2fbeffafbafa2ffaf33g16/33fbbg13/a7fbbg13/2bg10/3fffffbaffeff3fbbfefffe",
  "ff6fffffafff72efff3g12/eeefffffffffbfffffaaefffb6fff3ffffff2fffffaafffbffffff7ffff3bee",
  "g10/eeg13/77ffff73fffa77g17/3fffbffffff7ffffbf7g15/bfbfffffffff77ffffffbfffff7fffaff6f",
  "f26ffff22f6ffabf3ffa6fffffff3fff7fefffffefffef3ff23feffbffffffffafffff2ff2ffffffff7ff7",
  "7fafffef3ff3bfeffaffeefafff3f2ffffffff66fefffffffff7ffff73f3fffffbffeffag14/7fffff62ef",
  "ffffffff77f3fffffffff3f3fffafag222/7fffff27ffffff2fff6fffffff2fff3fffff37afffafbfffag1",
  "3/3fffffag15/bfafffffbfffbfafffag220/aeffff37fffffffaffeffffffff6fef2f2ff2ffffffff3fe2",
  "2g13/2fff2f6fefffffffff3ff3ffbfffff3fffbfffffbg328/77ffff227afea23effff7ffffffffef2bff",
  "ffffeffbafbff37fbfff33g24/bffbbbafefebfff7f7bfffff7ffb7bfff33fbffbfbfffbg17/7f7fffbbf3",
  "fffffbffb77g12/bg11/bff333bffffb3ff3f3bffbbbf3ff7ff2ef2f33ff3f33ff6fffffff36ef2f3aff3f",
  "bfffaf33ffffbfffbg13/bag10/bfffbfbaefffbbffffbfffbf"]

/-- Packed bitset 33 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask33 : Nat := sunMask% [
  "g17/bg41/bg29/bg25/eeffffefeg21/7f7g15/7ff7fffffffefffeg37/6ffafffffeffbfeeff6ffef7g11",
  "/7bff3f3g30/effbfbfffffffffbg23/2fffffbbg10/af7ffffffbffff3bffffbg15/33bg15/7g23/7f7g4",
  "48/bffffafbfffbg13/bg30/eg20/bfbg126/77ffffffffeg12/7ffffffefffffbg29/67ffefeffffbg18/",
  "3ffff3g223/6fbfffefbfffeffef77g34/e7fbg39/7fbfffffffffeg15/bg36/befffbffffff6g10/bffff",
  "ff7ffff7g237/bfffffbfffffffff6g17/7f3g33/7g13/3fffffffff7f3g551/bfffffbg20/efffffbff3g",
  "26/afffag16/3ffffffffbg344/aafffeeefeg39/bg28/bfbg18/7fffffffffbg30/7g17/7g29/7g19/7ff",
  "fffeefag25/3g47/bg23/"]

/-- Packed bitset 34 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask34 : Nat := sunMask% [
  "g59/bg29/bg17/bg108/7ffbfffffff7afeeff6ffef7g11/7bff3f3ffffffffeg21/efebfbfffffffffbff",
  "ffffff7ff3ffefeefffffbfffffbbfffffffbffbffffffffbfffffbfffbg16/33g15/e7g23/7ffffeg436/",
  "bfffffbffbffffafbfffag13/bffffbfffffffag17/eg22/bg15/abg109/77g16/3ffff7ffffffafffffbf",
  "ffffbg23/e7ffefeg23/3ffff3afffebfff6effff77g11/7g76/7ffffffeg10/3fffffeg18/ag10/baffff",
  "f6ffff33g11/bffffbg11/3g17/eeff3ffefffffffebffff33g16/77g16/e7g28/bg12/3ffffeg12/bfff7",
  "fffffbg12/eg17/abefffbffffbffffffeg37/eg111/6ff3effff7fffffbff3ffa6fffffff3g15/ef3ff7f",
  "feffbffffffffafffff6ff2g20/3ff3fffffafffffbfff3f3g27/3f3g33/3g11/7f3fffffffffbf3fffbg2",
  "30/77ffffffbg11/2g11/bfffeg19/bfffffeg23/bfffffafffeg220/bg26/efffefbff3ffffffffbfe77g",
  "13/bfff2g16/3ffffffffbg338/7fffff337fffafbeffff7g21/bafffffffbfff33g27/bfbg12/bfffff7f",
  "ffffffff3fbg28/7ffffff3fffffbffff7g24/bffff3g12/bffffbf7fffff7ff3fbfffff7fff6g11/afbff",
  "fbfffffafbg35/bg11/bfffffbfffbf"]

/-- Packed bitset 35 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask35 : Nat := sunMask% [
  "g108/66fffff6efff76feg15/6ff6ff7f7g15/7ff7fffffffefffeg37/7ff77ffff6677feeef6ffff7ffff",
  "ff6ffff7fff7f7g30/eg38/e7g13/7g15/7g23/7g13/7g11/7g11/7g458/eg50/eg23/eg126/7fffffeffe",
  "g20/eg35/7ffeg254/6ffefffffeff6ffef77g34/e7g16/eg11/7ffffffeffeff7g11/6fffffffff77g42/",
  "6fff7ffffff6g17/7ffff7g28/77g10/77g17/7g17/7g27/77g12/7g115/efffff7f7fffffffff6g11/7ff",
  "fff7g35/7g11/7f7fffffffff7f7g228/7fffffefffffff6fff6fffffff6fff7ffffff7g24/7g23/eg236/",
  "efffff7g20/effffffff7g47/7g353/eefffeeffeg15/eg73/7ffffffff77g28/7f7g17/7g27/777g126/"]

/-- Packed bitset 36 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask36 : Nat := sunMask% [
  "f9fffdf9g27/dffbg16/dbffdffbffffffffdffbg10/9bffdf9fffdfbbffdfbg228/9dbfffffffbg11/9fb",
  "fffbfbfbg15/ddbfffffff9fffbfdfddffffffffdffdffffbfffff9fffffdg436/9ffb9fbfdb9fffdb9g13",
  "/dfff99bffbdffffffbg24/bfffbg12/b9fffbfffffdg119/df9g10/bg11/9fffff9ffffdg24/dg17/ddff",
  "fdbg10/999fffbg36/dffdg17/dffffffffdfffffdg43/ddffffffbg17/bg21/ddbg11/bfffddg10/ddg18",
  "/bffbffbffdffbfbbffffbbg16/bbg16/ddg16/d9g10/bfffffbbfffffbg17/bbffbbffffbg30/bbbg11/b",
  "ffbg19/bbfffffbg26/dfffdf9g39/dfdfffffbfffff9fffdf9fffffffffdg13/dfffdf9ffffbdffffffff",
  "ddb9bg11/bffff9bfdffdffffffbffffffffdfbbffffbbffff9ffdg15/bfdffffffff9fffdf9fdfffff9g2",
  "2/ddbfffdbg12/bg22/bbfffffffffd9g12/bffffbbg112/9fffbf9ddf9ffbffbbg16/9g12/bfffffddddf",
  "dffbfff9ffff9f99dfdffffffbbffffb99ff9fbfff99f9df9g328/bdg24/dfffbdbf9dg10/bfffffffffbf",
  "bfffbfffbddfdg12/dfdffbffdff9ffddfbfbdffffbfff9fbfffbfbg15/bfbdffdffdg14/dffdffbffffff",
  "fbdff9dg13/dff9fffff9ffdffbg223/bffffdb9ffffbbg12/dffffdg18/9fdfbbffffffdfffffffddffff",
  "ffff9fdff9bfdff9fffff99fddf9ffffbfff9fbfbfdffdg18/dfdffdffffffbfbfff9fdffdg10/b9ffbfff",
  "ffffff9fbff9bf9ff9ff9ff99fdff9g108/"]

/-- Packed bitset 37 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask37 : Nat := sunMask% [
  "fdg36/bg23/bg11/bg10/dbg10/bbffffbg228/9fbfffffffbg11/9fbfffbfbfbg25/9fffbfdffdfffffff",
  "fdffdg453/dfffdfbffbdfffdbbg13/dfff99fffbdg59/dg119/dfdg10/bg11/9fffff9ffffdg24/dg34/9",
  "ddfffbg36/dg29/dfffffdg51/bg17/bg35/bffffdg11/dg18/bg14/bffffbbg16/bbg34/d9g10/bg12/bg",
  "17/bbfffbg36/bbg11/bg157/bg11/bg13/bfffffbg23/bfffffbg42/dfffff9g23/dbffffbg12/bg22/bb",
  "g10/dg12/bffffbbg582/dg10/bg11/bfffffffbdg15/dfdffffffff9ffddffffdffffbfffbfbg59/bfffb",
  "dg28/bg223/bfffffbfffffbbg48/dffffffffdg13/9g12/dfdffdffffbfff9fbfbg23/dfdffdffffffffb",
  "g20/dffbfffffffff9fbff9g11/9dffffdg108/"]

/-- Packed bitset 38 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask38 : Nat := sunMask% [
  "fdg60/bg34/bfffffbg228/9fbg19/9fbg33/9fffbfdfddffffffffdffdg457/9fbffbdfffdbbg13/dfff9",
  "g65/dg119/df9g22/9g35/dg34/9d9fffbg66/dfffffdg51/bg17/bg35/bffffdg11/dg18/bg73/ddg23/b",
  "g17/bbfffbg36/bbg11/bg169/bg13/bffffbg24/bffffbbffffbg29/bfffffbfffffff9g22/dfbg17/bg3",
  "3/ddg17/bbg116/bg11/bg17/9g26/bfffdffffbfdddfdg19/bffffdfdffdg440/9fffffbg17/bffdg35/d",
  "ffdg14/dg14/bg229/bffffffbg48/dfffffffddg13/9g12/dfdff9ffffffff9fbfbg37/bg19/bbg12/9fb",
  "ffbg11/bdg113/"]

/-- Packed bitset 39 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask39 : Nat := sunMask% [
  "f9fffff9g27/dffbg32/dffbg10/dfffff9fffdfbbffdfbg228/bdbg19/9fbfffffbfbg25/bfffbfdffdff",
  "ffffffdffdg16/dg444/dbdfffdbbg17/d9fffbdg59/dg121/9g22/dfffffdffffdg59/9d9fffbg36/dg35",
  "/dg105/bg38/bfffffdffffbbffffbbg16/bg35/dg24/bg17/bbfffbg36/bbg35/bg38/bg53/bfffdg11/d",
  "g36/bg13/bg35/bg48/9g24/bffffbg12/bg34/9g17/bbg577/bg15/bg19/bfdg19/bfffff9fffdfbfbfff",
  "ffffffbfbfffbfbg15/bfbg35/bfffbg17/bfffffbg234/dbdffffbbg57/dffffffff9ffff9ffdff9fffff",
  "d9fdffdffffffffbfbfbffffdg20/dffdffffffffbg19/b9g12/9fbff9ff9fffffbff99ffff9g108/"]

/-- Packed bitset 40 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask40 : Nat := sunMask% [
  "f9fffff9g27/dffbg32/dffbg22/bbffffbg228/9fbg19/9fbfffffbg27/bfffbfffddg22/dg451/bg25/b",
  "fffbg182/9g22/bfffffbg48/dfffdg11/9f9g76/dg43/dg61/bfffdg11/dg19/bffbg34/bbg34/dg24/bg",
  "17/bbg170/bfffdg11/dg19/bg30/bg35/bg48/9g22/dfbffffbg36/bfffffffffddg17/bbg112/bfffffb",
  "g27/bg35/9ffbdg21/bffffdfbff9g440/9g62/dff9g14/dffffffff9fffffbg229/bg63/ddg10/dff9g11",
  "/bdfdffdffffffffdg61/bbg12/9fbffbffffffffbffbdfdg111/"]

/-- Packed bitset 41 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask41 : Nat := sunMask% [
  "f6ff4effec46feccfefffffffffceeffcccef6ecf6fffffff6cdf6f7df5fffff57ffcc4ffece5g14/eedce",
  "f6cd4ff6ce4666ff4666f4f6fedcfeffffffffdddffefccff6d4g20/7fdf57eedfff7fd57g13/eeddce76d",
  "44g11/dfeefccefeccceffffffefdcceeeccfeg13/eccfeffffffffdfdfeeeccfeedcdg15/dddffecccfee",
  "cece6eff466ef4667fd4ceffffffefdcfefefccefed4feffffff6ed4f6ffdf577fff577ed44f6ed45eg12/",
  "eedcfe7ef4cf6ed64eg108/efff4fefe44ff6f4cfffffffefcccfeefccfeeccfffffffff7ddfff7d7fffff",
  "f5g25/eeeceffec54ff6c64f6ffff66fe4f67fc4feffffffefccfeeffdfe6fc4f6ffffff6fcdf6ffd7ffff",
  "dfff6fc4ff6fcg17/ccfe7fc4ff6fc6f6feffee66e4e676c6eeffffffefcffeeeccee76c4f6ffffffeeeef",
  "ef7d7777fdf77eec46f7ff57g13/efcceefec46f66d66e66ff4f66e44ef6d4cfffffffefdcceeeccce66c4",
  "ffffffff6ef4fef7d75f7fdfdf6ee66f6ef77eg12/eecdce76ff4f66cf5e66ff56eeecce77dg16/eccce66",
  "c4f6ffffff66cff6f7d7577fdf5f6ec44ffec4feg19/6c44f66c646f7ffd7f6f5cg15/ddcefeddcefeddfe",
  "fffffff6d5f6g13/ed5cfffd5dg14/eddcffffffffedfceg216/66ff46ffeeeef6c6ceffffffefceceeece",
  "ce76cef6ffffff66e6f6f7d7577fdf7f7fd75fefcfdeg19/ececf6fc646f6ffc677f5d77ee6cefffffffff",
  "dffffffffe6e4f6ffffff66e4f6f7f7d77fffd7ffffff7ee4feg12/eeeccef6f4cf66e6f6g216/6effc66f",
  "f4c6g12/efdfceffffce6ed4f7ffffffefd4f6fff7f77fdfd76fd4ff6ed4deg12/eedcce7fdfdf6edfc666",
  "ff4efffffff6cfceffffffefcfceffdfdf76cffeffffff66cffef7df7f7fdf5f6fcf5f6fcf5eg12/eecfee",
  "fecfcf66cf4eg108/efffcf66e44676d4eeffffffefccceefeccf66e6f6fffffff6c4f6ffffff7fdf576ec",
  "44g19/efccce76c6ffeecfceg108/66ffff66f6ff76f5ffffffffeffffffefcff76f4ffffffff66f5g14/6",
  "ef4ff6ef4g14/eefcfff6f4ff66f6g111/effcffeeccffeccg10/cfdffecdcffeecfffffffffeeeffffdff",
  "fffdfdffefecffeeeg15/eccfffecccffecffff6ff46fff446f6d4cfffffffffdcdeffdddffedcfeffffff",
  "f6fffff7df5fffffffffd56ffed45eg15/ddff6d46ff6f64676ff4766f446g12/effcceeedcce6ed4f6fff",
  "fff66d4f6ffd75f7fdf577ef44f6fdf5g19/76d44f66d646efff47efe446ffc4dfffffffefdcceffccceef",
  "f4f6ffffffeff4f6ffffffffdfd7ffd5g28/cc5fffcf46ffff577ff5577fd5g10/dddfffffffffd5f7ffff",
  "ffffddfffff7777fdf5f7fd57f7fd55g25/7fd75777ff5766e44676cfceffffffefccceeeccce6ed4f6fff",
  "fff67c4f6f7f7577fdf576fc44f6ec45eg12/eeecce76c44f77f777"]

/-- Packed bitset 42 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask42 : Nat := sunMask% [
  "g58/dg49/6fffff66g23/effeg25/7fff5fefdfff7ff7g38/effdg22/dg31/dfffffeffffeg16/dddg13/7",
  "ffff7fffdfffffddg41/5fffffff7ffd7f7ff7g20/7ffdff7ff7g110/efffffffe5fffefccg13/eeffeg15",
  "/ddfff7f7ffffffdg25/effffffeddefffdfdf6ffff76fe5ffffcdg32/effdffffdg35/cdff7fddffffdg1",
  "0/6effffecfeg14/effeg15/eg14/7ffdf6g21/cffffeffffffdfffeffffffffdffffdeg14/efdg15/efff",
  "ffffdfdg13/eg17/efeg11/dfdffefffffefdffffdg16/efeg19/7g15/efffff7g21/eddffffdffff7ffff",
  "f7f5g22/dg17/d5g16/dffffff7g16/ddg10/dfdg218/6fff7ffefffffcfeg15/dg15/6fe7f7f7d757ffff",
  "ffffdf7g26/edfef7fdfdff6fff77ff5fffeeecg40/7d7g15/eg14/effcffffffff7g222/eg66/ddg88/df",
  "ffffff7f7fff7f6fdf7f6g19/dfffffffeg115/eg12/eddg16/eg17/e5f7g14/dd6g21/cfdf76dfffffdg1",
  "11/6ffffff7f7g38/6g20/cfffff7g21/6fcfffff7g119/dffffccg40/dfffffffdffffefffffeg16/ddff",
  "ffdcffffdg12/7g22/dg22/7dg18/eg21/7g15/7g25/efeeg34/eeg34/7g10/efffffccdg15/ceeg13/eff",
  "dg16/ddg28/dg14/7fff7g62/7g29/7ff7fffffff7g26/ceeg15/c5f7f7ff7ffffff7g26/ecdffedcfffff",
  "fff"]

/-- Packed bitset 43 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask43 : Nat := sunMask% [
  "g108/6fffff66g23/effeg25/7fff7fffffff7g105/eg37/7ffff7g60/7g29/7g227/7ffff7ffffffffeg8",
  "1/7g25/efeg14/effeg35/eg37/eg29/eg41/eg17/efeg16/efffffeg67/7g33/7fffff7g317/eg12/efeg",
  "105/eeg59/eg14/effeg231/eg538/6g74/7g155/eg59/eg145/7g25/effeg107/eg246/7g26/eg15/"]

/-- Packed bitset 44 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask44 : Nat := sunMask% [
  "g58/dg49/6fffff66g23/effeg31/efffff7g67/dg37/eg21/dddg13/7ffffffffdfffffddg41/5fffffff",
  "7ffd7g25/7ffdg116/efffffffe5fffffdcg13/eg26/7g32/efffffffffefffffff7fffff7fe5ffffeg78/",
  "dff7ffdg15/6fffffeefeg14/effeg35/6g37/eg13/deg16/dg23/dfdg13/eg17/efeg16/efffffefdg59/",
  "efffff7g22/ddfffffffff7fffffff5g22/dg35/dg256/6ffffffefffffcfeg15/dg22/7d75fffffffffdf",
  "7g27/dfeffffffff6fffffff5fffeeecg40/7d7g15/eg17/dg231/eg66/ddg96/7fffffffffdf7g21/dg33",
  "9/6g74/7g23/cg279/7dg40/7g44/eg81/efffffeg17/efeg33/ddg28/dg18/7g190/ecffffdcffffffff"]

/-- Packed bitset 45 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask45 : Nat := sunMask% [
  "g108/effffff6g23/effeg25/7fff7fffffff7ff7g102/eg37/7g65/7g29/7fffff7ff7g119/7g45/7f7g5",
  "0/7ffff7ffe7ffffeg33/eg47/7g27/eg14/effeg35/6g26/eg10/eg14/eg14/eg17/eg23/eg17/efeg16/",
  "efffffeg23/efeg35/efffff7g41/7g41/7g273/effffffefffffefeg33/eg46/effeg21/eeg59/eg14/ef",
  "feg231/eg166/7fffff6fffff6g194/7f7g162/6ffffff7f7g38/6g26/7g21/6fffffff7g273/7g41/7g15",
  "/7g25/eg37/eg46/efffffeg17/efeg13/eg68/7g92/7g37/efeg16/7f7f7fffffffff7g26/eg15/"]

/-- Packed bitset 46 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask46 : Nat := sunMask% [
  "g108/effffff6g23/effeg25/7fff5fffdfff7ff7g41/dg22/dg31/dg10/eg16/dddg13/7ffffffffdffff",
  "fddg41/5fffffff7fff7f7ff7g20/7ffdff7g221/6fffffffe5ffffddg32/effdffffdg35/ddff7fddffff",
  "dg10/6ffffffffeg14/effeg30/7ffff6g26/eg10/effffffffdffffdeg16/dg15/efffffffffdg13/eg17",
  "/efeg11/dfdffefffffefdffffdg16/efeg19/7g15/efffff7g22/ddffffdg35/dg17/d5g16/dffffff7g1",
  "6/ddg10/dg220/effffffefffffcfeg33/efffffdg11/dg28/edfefffffdff6fffffff5ffffeecg40/7dg1",
  "6/eg17/dffffffff7g222/eg66/dg89/dfffffff7f7fff7f6fff7f6g19/dg173/e5f7g38/efff76dfffffd",
  "g111/6ffffffff7g38/6g26/7g21/efffffff7g315/7g41/effeg34/eeg34/7g10/efffffecg16/eeeg13/",
  "effdg16/dg29/dg18/7g92/7ff7g34/eeeg16/5f7f7g36/ecfffedcffffffff"]

/-- Packed bitset 47 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask47 : Nat := sunMask% [
  "ffffffffee7fffceg16/ceg22/df7g11/7ffffeg16/efffffdf7fffdeff66ffff66fff7fefcg15/effeff7",
  "dg27/efdfff7ff7g38/eefeeffeeeeg13/eeeeg15/eeeg20/eefeg26/eeeeef7ffffffffdff7ffddg17/dg",
  "21/df5fffffff7fdd5f7ff5g20/7ff7df7fd75g332/6fce7f7ffeg14/effeff7fff7fffffffefefff7f777",
  "fffffffffc6ffffdg17/ceffffffff6fe6feffffffffddfffdcg16/dfffffcfffffffffefffffffdf5ffff",
  "fffeffe6feg17/efefefffffffefcfdf66ffffeeeccg20/ececf67cff7ffffff66eff7f7d757ffffff6fdc",
  "4g27/dffff7d757f7fffffeffcg20/effcg14/6fff7g16/cg20/effcffffffffeffcg218/6ffffffeeeff6",
  "cecg15/dfdg20/7d75fffffffffdf5feg25/dfdf6fc647f6ffff7ff5d77eeecg19/efefffffffffeefcfff",
  "7f7d7g13/efcg15/eedffffffdf6fe6f7g217/efffffff5g40/ddfffff7g10/ddfffef7g27/efffff6g11/",
  "6efeg15/dfdg15/dffff7ff7fffffff6fdf5f6g17/eecfffffdfdf66cf4g118/ecg22/eff7ffff7fffffff",
  "6d4f7g38/dccf77dfffffdfcg109/6fffff66f6fff6fdg20/77g10/66g19/dffeef4g21/7f7ffeef6g219/",
  "6fffffff547f6dccg32/6g18/dd6ffffcg17/ddff7ff7ff6f657feg28/eedecf6ffff7g24/7ffddg25/77d",
  "fdf77d7d7ffffffefeccfffccdg15/eeeg16/dg16/ddg28/dfdfffefefffffff7ff55fffddg22/dff7ffff",
  "ffffddfffff777g45/75f77ffff76e44g19/eeeecf6fdfffffffff77f4f7f7ff5g31/eeecef77d7ff7ff77",
  "7"]

/-- Packed bitset 48 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask48 : Nat := sunMask% [
  "g108/66ffff66g23/efffff7dg27/efdfff7ff7g107/eg32/7ffffffffdfffffddg39/df5fffffff7fdf7f",
  "7ff7g20/7g342/6ffffffffeg14/efffff7fff7g13/7ff77g10/6g37/effffffffdffffdeg16/dfffffcg1",
  "7/dfdfffffffefffefeg17/efefeg13/eeffffeefdg21/edg24/777ffffffefff6g27/dg10/7g323/6ffff",
  "ffeffffecfeg15/dg22/7d75fffffffffdf7g27/dg10/6fffffff5fffeeecg19/efeg16/7f7d7g15/eg17/",
  "dg231/efffffff5g58/dffffff7g45/eg78/cg159/7ffff7g52/cf77g118/6g35/7g38/7g249/7g12/deg5",
  "9/eg21/7g107/7g18/efffffeeg16/eg35/dg29/dg18/7g31/7g16/77g80/eg25/5g33/edeff7dffffffff",
  "f"]

/-- Packed bitset 49 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask49 : Nat := sunMask% [
  "fffffffffe7ffffeg42/7g11/7ffffeg32/66fffff6fffffefeg15/efffff7g34/7ff7g39/efeeffeeeeg1",
  "3/eeeg39/effeg90/7g13/7g23/7g443/eg14/eg22/eg27/efffeg19/efefeg13/eefffffeeeeg20/eefff",
  "67eff7g13/7f777ffffff6fff6g44/effeg20/eg59/effeg230/6ffffffefeff6efeg38/7f77g11/7feg36",
  "/6fffffff7f77eefeg38/7f7f7g31/eg233/efffffff7g65/7g257/eeg25/7ffff7g607/eg28/eg65/77g1",
  "9/eefffeeg16/eg84/77g30/7g16/77g49/7fffff6e76g19/efefff6g53/eeefff77f7ffffffff"]

/-- Packed bitset 50 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask50 : Nat := sunMask% [
  "g108/effffff7g23/effefffdg29/dfff7ff7g62/efeeg41/eg32/7ffffffffdg48/5fffffff7fff5f7ffd",
  "g20/7fffdf7g336/7ffffffffeg14/effeffffff7g13/7ff77g10/6g23/eg13/effffffffdffffdeg16/df",
  "ffffcfffffffffefffffffffdg13/eg17/efefefffffffffdfdffeg29/eeeffffeg11/eff7fff7f7ffffff",
  "fffeg28/dfffffdg328/6g11/eceg39/7d7g10/df5g27/dfdf7fffdff6fffffff5fffeeecg19/efeg16/7f",
  "7dg14/efcg17/dg231/efffffff7g41/dg16/dffffef7g46/eg17/dg17/dg15/efffdfeg17/efcfffffffd",
  "g151/7ffff7fffffffff5f7g38/dfdf77dfffffdfdg434/7g73/eg21/7g41/effeg70/7g11/dffffeg17/e",
  "eg17/dg16/dg29/dg18/7g31/7g15/7f7g45/7ff77g30/eeeg13/7ff5f7f7ff5g31/efedef7fdfff7ff7ff"]

/-- Packed bitset 51 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask51 : Nat := sunMask% [
  "g15/eg17/eg41/eg32/6ffffff7fff7fefcg15/effefffdg33/7ff7g149/dg46/df5g13/7ffdg20/7fffff",
  "7fdf5g332/7fffff7ffeg14/effeg20/7f777g10/6g23/effffffffefeeg10/ddfffdeg16/dfffffcg19/5",
  "g11/6g21/efeg13/eg30/eceefefeff7ffffffe7eff7fff757ffffffffdfdg27/dffffff757g10/dg20/ef",
  "fcg14/7fff7g40/cg11/cg218/6g11/6cg41/d7g10/dfffeg29/6ff7f7f6fffffff7df7effcg31/effffff",
  "7f7dg43/7ff7g219/efffffff7g40/dffffff7g10/dffffef7g46/eg17/dfdg15/dg19/dg21/dg11/cfcg1",
  "19/dg22/eff7ffff7fffffff7fff7g42/77ffffffffcg434/6g47/7g20/6ffffeg21/7fffff6f677feg30/",
  "decffffff7g28/dg26/7dffff7d7d7fffffffffdffffeg17/eeg64/dg18/55ffffdg22/dff7ffffffffdff",
  "ffff777g45/75g109/"]

/-- Packed bitset 52 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask52 : Nat := sunMask% [
  "g139/effeg25/7fff5fffdfff7ff7g16/ddg38/effefeefcefeg14/ccg18/dg21/dddffffeefefcece7g13",
  "/dg41/dfdfffffff7fdfdf7ff7g16/ddff7ffddf7fdg111/eg14/ecfffffffefeeefeeg19/dfff7fffffff",
  "f5g25/efffefffff6ff7dfdf7ffff6ffffffffdffeffffffefeffefffffeg12/efddfeffdg35/edfe7fddf",
  "fffdffffefffeffffffffdfeg14/efeeg16/efeg11/7ffde6g21/dceefefcfff6deee7g27/eeffcefeg12/",
  "7ff4feffff5g13/7ff7feg14/efef7fffffffcfdef6fff6ffffffffdg16/eeefeg14/effff7dff7fffffff",
  "fcefffefefeg20/ddfff7dffffffff7g26/dg17/d5g23/7g16/ddg10/dg220/eg12/ceeg10/eeffeeeeg15",
  "/eefeffdg11/dg28/edecffffecef6g14/dg41/dg14/efeg14/efecfffffffff6f6g219/eg26/eg35/dfff",
  "defffef6g17/eefffdfdfffffff7g13/cfdeg10/eeg18/7fdfffffdf7f7fff7f6fcf5f6g17/efcfeeffffd",
  "f6fcfceg122/dg35/e5f7ffffff7ffff7g26/efef76dffffecfcg109/6eg46/7ff5g14/6ffffffff7g21/6",
  "ffff7ef6g287/76g26/7ff6ff7f6feg34/eeg22/dg10/6cg27/dddfffd6eeg14/efffffffffeffeffffeef",
  "eg12/eff5f6g14/d7g37/eg102/7ff7g28/eeefffeeeeg15/5f7f7g34/efeceg10/7ff"]

/-- Packed bitset 53 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask53 : Nat := sunMask% [
  "g139/effeg25/7fff7fffffff7ff7g62/effffeg72/7g65/7fffff7ff7g26/7g168/7g52/7ffff6g11/eg1",
  "7/eg12/eg75/eg14/effeg35/6g26/eg87/eg14/eg16/eg29/efefeg33/efffefefeg81/7g23/7g249/eg1",
  "2/eg35/eg46/eg85/eg14/effeg231/eg123/eg48/6fefff6g193/e7f7ffffff7ffff7g150/6g47/7g17/6",
  "ffffffff7g21/efffffff7g361/eg33/eg86/eg161/7g37/efeeg15/7f7f7g36/eg15/"]

/-- Packed bitset 54 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask54 : Nat := sunMask% [
  "g139/effeg37/7ff7g56/effeffefeefeg58/dg13/7g57/dfffffff7fffdf7ff7g20/7ffddf7g113/eg14/",
  "ecg13/eeg19/dg38/efffffffffeg12/eg11/effffffffeg21/effdfeg41/eg28/eg14/effeg30/7ffff6g",
  "23/eefeg38/eg24/effffdg18/eg14/efeg18/eg25/eeefeg23/7fffffffffefffefeg23/dg59/5g273/eg",
  "12/eeg11/eg22/eefeg43/efecffffffff6g14/dg41/dg14/efeg16/eg232/eg26/eg44/ef7g18/efffffd",
  "g23/dg11/eg29/7f7fffff6fff5f6g17/efefffffffdg165/e5f7ffffff7ffff7g26/efef76g118/6g47/7",
  "g26/7g21/6fffffff7g287/7g27/7fffffff7g36/eeg33/6cg28/ddffff7g16/eg12/effffeeg14/effdg1",
  "58/7ff7g34/eeeeg15/7f7f7g36/efeg10/7ff"]

/-- Packed bitset 55 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask55 : Nat := sunMask% [
  "g139/effeg37/7ff7g140/7g57/dfffffff7fffff7g23/7fffdf7g129/dg34/dg61/eg11/eg77/eg28/eg5",
  "3/6g23/eg61/7ffffeffffdg13/7g21/eg12/efffff7g29/eg41/eg25/7fffffffff7g45/5g23/7g249/eg",
  "29/eg21/eg53/ef6g14/dg86/6g295/7g24/dfffffff7g27/eg19/7g11/7fffff6fff7f6g17/efffefffff",
  "df6fffeg160/7f7ffffff7ffff7g28/effffffffeffeg502/76g29/6ff7fffeg35/eg22/dg10/7g30/dg31",
  "/eg23/eg161/7g95/efffeg13/"]

/-- Packed bitset 56 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask56 : Nat := sunMask% [
  "g123/cfeg13/effeg30/7feffff7ff7g23/ddg115/7fffdg10/ddg41/5f7fffff7fff5f7ffdg20/7ffddf7",
  "g113/efffcg10/ccfffffffefeecg22/dg38/efefeg13/effffefffffffffcfeffffffffeeg23/dg14/eff",
  "eg22/effeffffffefeeg18/eeg13/effeffffff7g13/7ff77fffff7fefe6g23/eefffd7ff6feee7fffdg10",
  "/ecg19/7g11/7ffffefff75fffffff7ff66f7ffffeg14/efee7fffff7feffeefffdeg26/eeeefffff7ffff",
  "ffefeff6f7ff57g10/dg26/7fd7ff7fff7g51/5g17/7fffffdg249/6fffeffffffffeeg14/eeeefeg19/7f",
  "7ff7fffff7ff7g32/6ff6f6f6ffcg11/dg31/effdfffff7g34/efcff7ffdfffe7g219/effeg19/efffefff",
  "ffff7g14/5fffff7ffffffff7ffffffef7g14/efffefffffdfffffff6fffcfffffffffeg11/efcfffffff7",
  "g11/7fffffffff7f7fffff6fff5f6g17/efefefffffdf6fefeg113/cg11/eg17/eg16/7f7ffffff7ffff7g",
  "28/df77f7ffffffeg434/6ffeg64/76ffff7g21/7ff7ff6f6eefeffeg22/ecffefeeeg21/7dffffffffef7",
  "cg29/dffff7f7eg13/efffffffffefffffffeeg17/dg47/dg23/dg12/dg12/7fffffffffdfffff7777g41/",
  "7ff7ff77ffdg21/eecfffeeeeg12/7ff5f7f7f777ffffff6ff66g19/efefcf77f55f7ff7f7"]

/-- Packed bitset 57 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask57 : Nat := sunMask% [
  "g139/effeg37/7ff7g140/7g14/ddg41/dfffffff7fff5f7g29/7g113/eg14/cffffffffefeeg23/dg38/e",
  "g32/dg10/eg24/dg14/eg25/eg31/eg14/effeffffff7g27/e6g23/effffffff6feeg16/eg42/dg33/efef",
  "ffffffffeg35/eeg16/eff7g49/7fff7g51/5g23/dg249/eg12/eeg86/effefff6g14/dg75/eg232/eg26/",
  "eg44/ef7g18/eg27/eg11/eg39/6fff5f6g17/efefffffffff6fefeg203/dg11/eg434/7g67/76g32/7f6g",
  "36/eg23/dg10/7cg34/7f7g14/efffffffffefffffffeeg17/dg71/dg25/7fffffffffdg53/7ff77g24/ee",
  "efffeeeg13/7ff5f7g36/efefcfffffff7ff7f7"]

/-- Packed bitset 58 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask58 : Nat := sunMask% [
  "g123/cg15/effeg37/7ff7g198/dg13/7g29/7g113/eg14/cffffffffeg65/efeg139/eg17/eg35/6g23/e",
  "ffffffff6ffefffffdg10/eg42/dg11/6g21/efefffffffffefffefffdg27/efeg13/efefffffffdg11/dg",
  "32/7g329/7g100/6ffff7f6ffcg11/dg31/eg45/cg230/eg71/ef7g36/cfffffffffeg33/7g17/7fff5g31",
  "/7feg115/dg29/eg71/eg434/6ffeg65/6g32/6ffeffeffeg23/cffefeeg23/dg11/cg37/eg13/efffffff",
  "ffefffffffeeg89/dg12/dg187/"]

/-- Packed bitset 59 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask59 : Nat := sunMask% [
  "g125/eg13/effeg30/7ffffff7ff7g140/7g15/dg41/df7fffff7fff7f7g29/7g129/dg215/eg17/eg30/7",
  "ffff6g23/eeg48/7g11/7ffffeffffdg13/7g21/eg12/efffffeg29/eg17/eg49/7g55/5g23/dg253/eg24",
  "/eefffeg66/effffef6g14/dg34/dg347/7g32/7g27/eg19/7g17/6fff7g19/efffefffffff6g129/eg43/",
  "7ffff7g28/dg446/7g67/76g32/7fffeg34/eeg22/dg10/7eg61/eg143/7g41/7g33/eg61/efffcg13/"]

/-- Packed bitset 60 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask60 : Nat := sunMask% [
  "g123/cg15/effeg37/7ff7g140/7g14/ddg41/dg13/7g29/7g117/cg10/ccg11/cg63/eg139/eg17/eg34/",
  "e6g41/dg53/dg33/efefffffffffefffffffdg45/efffffffdg44/7g329/7g28/eeeeg32/7ff7g32/6ffff",
  "7f6ffcg11/dg34/dg42/cg230/eg22/efffeg37/7ffffffef7g14/efffeg13/efffdfffffffffeg21/7g11",
  "/7g17/6fff7g19/eg11/6feg115/cg29/eg506/6ffeg64/76ffff7g27/6ffffffffeg23/effffeeg23/dg1",
  "0/7eg37/eg13/efffffffffefffffffeg18/dg71/dg12/dg187/"]

/-- Packed bitset 61 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask61 : Nat := sunMask% [
  "f81f4ff80f0ffa8f0dfefffdffff0ff8ff0dfe0f4ffffffff8ffbdff8f5dffffffff0f0df80f8dff6ffdf9",
  "1f5df80f8df91ffdf80f9d667f6f666f6776e66766f667fff76f666f6f766667g12/66667g13/7f77776f6",
  "ff7ffffff66776g121/8018ff04080112880946fcf52ffb2f000849f20849ffffff80fa1100081fffffff4",
  "44f454c4d4dff6ff55319510008191119f1000881g108/04f0ff4644fd1280f9ccfcfdg12/0200f9ffffff",
  "0122f9g12/002ff98888fd4f4ffd1f15f92222fb1151f90000f9g109/8f8cff0f801f2f005f5f555fff30f",
  "f0f00bf2f041fffffff8f211f5f555fffffff2ff09f9f31dfffffdf1f111f7f33bfff9fdf2f0810f104f0f",
  "04119f8001g12/4f44fd8f0241ffffff0f2e114ff455ffffff0f0fa11f31374f4ff51f11110f01491f19f1",
  "2f32a702904f22e22fffffff55f5550ff10f10800926e2e3ffffff00ef114ff011ffffff519f91ffffffcf",
  "cff533b33301f00f1191f110a08122104f20124fffffff6ff44daff14f2001c9222041ffffff60a251g12/",
  "644ff5af8cdd6ffff5b151593400c9ffffff2010c36f104f4f00035fc011cff4454ff10f4f08f9cf8acfff",
  "ffffcf62116f0811ffffff4f0f415f1f154f4ffd5f11114f08095f13f96f22a3ffffff4f222f1fa21f4ffe",
  "5fffff1f0f0g17/221f0f021fffffff0f0f8f0f020f4f4fff1f131f2fa22f1f13ff0ff6af00134f0001291",
  "2811155ff558ff9ffffffff32f363g12/020111ffffff111f11090105cfcffd11911102010911f1f108018",
  "144554f11115912a109g12/00810g13/083b19100119ffffff000f49ffffff5f4ffd3f333b0021099131f9",
  "4f47cdff104ff00f01fa8001f4f445fff55ff44f4ff30051fffffff8af9ff0f811fffffff08f01f91115ff",
  "4ff5f1111ff0000ff111f3ff88896ff26f6ff6ef3ff3bf6ff6ff6ff7ff3ff23f6ff6ffffffff3ff23faffa",
  "ffffffff2fff2f2ff23f6fffff7ff33faff22f3ff3ff2ff2bf0011ff0001ff12ffff66f7ff0ff1ff1111ff",
  "02f1ffffffff8aafffc4f5ffffffff1f0fff2a73ffffffff1115ff0f01ff11f1ff111g113/10fffff0f9ff",
  "a223ffff45fff32fff22abff004dffffffff2233ff4455ffffffff4f01ff0805ff4ff5fff315ff20f9ff11",
  "f1ff00c119115f889a89ffffffc4f4450ff10f011f092210f1ffffff003f31g12/263ff30c10855fdff5b9",
  "99bd0f10f91113f10f108199ffdf333fbf13bf1f55ff5f5fff5f113fffbbbfffffffff113f1f117f1fffff",
  "ff113f1f193f1fff7fff133f1f133f1f99bfffd57fdg109/6f5cffcf44ff5fc4ff4ff4ff5ff5ffff44ff4f",
  "f4ffffffff4f76ffff4fffffffff5fffffcf4fffffffff5f55ff5f55ff5f5fff4f65fff99ecf999b9b9b8a",
  "89cffecd8fff9faaaaab8a8fc9ffffff8aaafb8a8b99ffffff88af898a8a8dcfdffd9f9b99f88a8d999bf9",
  "cccfcdf27e6ff22323f2a663f6f667fffffff2222bf26263fffffff22f3bg13/66f67fa222fff6ffff7777",
  "7fa222bf333f3f222a390f04f80000193911fccffcd8ff10f801049820041ffffff882215800411ffffff9",
  "00f01991115cfcfff9f159191135d959ff180098380904f84800192a011c6f4f58ff10fabafabg12/b1b35",
  "1919111ffffffc4cf45fa8005efefff919113808f499199f19a80858ff8ef2f000f1fc0114ff4450ff14f0",
  "f002f8f0045ffffff2fa21f4f4455ffffff0fff013f2227fffff51f1f110f000f1f11f18f0089g108/"]

/-- Packed bitset 62 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask62 : Nat := sunMask% [
  "f81f4ff80f0ffa8f0dfcfffdffff0ff8ff0dfa0f4ffffffff8ff3dff0f1dffffffff0f0df80f0dff6ffdf9",
  "1f1df80f0df91ffdf80f9d667f6f666f6776e66766f667fff76f666f6f766667g12/66667g13/7f77776f6",
  "ff7ffffff66776g121/0018ff00080112880144fcf52ffb2f000809f20841ffffff00fa1100081fffffff4",
  "44f454c4d45ff6ff51319110008191119f1000881g108/00f0ff4444fd1280f9ccfcfdg12/0200f9ffffff",
  "0122f9g12/002ff98888fd4f4ffd1f11f92222fb1111f90000f9g109/8f8cff0f001f2f001f5f555fff30f",
  "f0f00bf2f041fffffff0f211f5f555fffffff0ff01f9f315fffffdf1f111f3f33bfff9f9f2f0810f104f0f",
  "00111f8001g12/4f44fd0f0241ffffff0f22114ff455ffffff0f0f211f31374f4ff51f11110f01091f11f1",
  "2f32a300904f22a22fffffff55f5550ff10f10800922a263ffffff00af110ff011ffffff119f11ffffff4f",
  "cff533b33301f00f1191f110a08120104f20124fffffff6ff4452ff14f200149222041ffffff202251g12/",
  "644ff5af88dd6ffff5311151300049ffffff2010c34f104f4f00035f80114ff4454ff10f4f00f9cf8acbff",
  "ffff4f22114f0011ffffff4f0f015f1f154f4ff55f11114f00095f13f16f22a3ffffff0f222f1fa21f4ff6",
  "5fffff1f0f0g17/221f0f021fffffff0f0f0f0f020f4f4fff1f131f2f222f1f13ff0ff2af00134f0001211",
  "2811155ff558ff9ffffffff32f363g12/000111ffffff111f11090105cfcffd11111102010911f1f100018",
  "144554f11111912a109g12/00010g13/003319100119ffffff000f09ffffff5f4ffd3f333b0021091131f9",
  "4f47cdff104ff00f01f28001f4f445fff55ff44f4ff30051fffffff8af9ff0f011fffffff00f01f91115ff",
  "4ff5f1111ff0000ff111f3ff88892ff26f6ff66f3ff33f6ff6ff6ff7ff3ff23f6ff6ffffffff3ff23faffa",
  "ffffffff2fff2f2ff23f6fffff3ff33f2ff22f3ff3ff2ff2bf0011ff0001ff12ffff66f7ff0ff1ff1111ff",
  "02f1ffffffff88afff44f5ffffffff1f0fff2a33ffffffff1111ff0f01ff11f1ff111g113/10fffff0f1ff",
  "a223ffff45fff32fff222bff0041ffffffff2233ff4455ffffffff0f01ff0005ff4ff5fff311ff20f9ff11",
  "f1ff008111115f889a89ffffff44f4450ff10f011f090210f1ffffff003f31g12/223ff30810055f5ff599",
  "99b90f10f91113f10f108199ffdf333f3f13bf1f55ff5f5fff5f113fffbbbfffffffff113f1f113f1fffff",
  "ff113f1f193f1fff7fff133f1f133f1f99bfff557fdg109/4f54ff4f44ff5fc4ff4ff4ff5ff5ffff44ff4f",
  "f4ffffffff4f76ffff4fffffffff5fffff4f4fffffffff5f55ff5f55ff5f5fff4f65fff99acf999b9b9b8a",
  "89cffecd8fff9faaaaab8a8fc9ffffff88aafb888b99ffffff88af89888a8dcfdffd9f9b99f88a89999bf9",
  "cccfcdf2326ff22323f2a223f6f667fffffff2222bf22263fffffff22f33g13/66f67fa2227ff6ffff7777",
  "7f2222bf333f3f222a390f04f80000193911fccffcd8ff10f801009820041ffffff802211800011ffffff9",
  "00f01991115cf4fff9f1111911319911ff180018380904f80800192a011c4f4f58ff10fabafabg12/91b31",
  "1919111ffffffc4cf45fa8005efeff7919113808f099191f19280818ff8ef0f000f1f80114ff4450ff10f0",
  "f002f0f0041ffffff0f221f4f4455ffffff0fff013f2227fffff51f1f110f000f1f11f10f0081g108/"]

/-- Packed bitset 63 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask63 : Nat := sunMask% [
  "fddf6ffdffcfffdfeg14/dff7g21/df5g11/4g14/ddf5ffdfffffddfffffdfff66ffeff6efe776feeffeff",
  "efffffffe6ef6ff6e6f7g12/66e67g13/7ff7g141/cdefffcecffffffff5fffff7ffffffedc5ffedffffff",
  "fffdeff5ffccc5fffffffdddfdf5cfdffffffff5ffd5ffeefff5dfffffeccdg433/effe4fffec57ffdccg1",
  "3/dfddffcfceffffffffcfef5g13/cfdfe7dffdg10/dd57efefeffffff7effeff6fde4fffe66fffffff5ff",
  "557ffffff5fcc4f6fe6f7ffffff6fef5f4ff477ffffff5fdfd7g12/7ff777effdcfffd7f7fffddf77ff5ff",
  "cff4fffffff7fff5fffffdfecffcffeg10/66ff7g13/64fff7eg12/5ff5ffcffcfffffffeeffcf6ff64fff",
  "f44f7fffdfcffc4f7ff7ff7fffffcffeffffffffcff65f6ffd5fffffff4fff4f5g11/7fff5fcffdcf5ff7f",
  "feffeefffffffffeeffffefdffffeffffffdfffcg17/ee5fffceg10/dfdg17/5fffefffffdffffffeeff6f",
  "ffff5efffd6cfff55fff7dg11/77fff7g12/47cfffffffff55dfff4g12/7fff7ffffffd7fff7efcffff4f7",
  "dff5f5df5efddg13/ccfddg13/ccffff54f5ffffffff4dg16/7ff7fffcfddfd5f7ffcffffffffe5fffff47",
  "ffeccffff457fff5dfffffffffe5f7g10/dffffe77g10/dffff5g11/77fffedcffff7f7ffedcf6ff66ffff",
  "6ef7fffff7ff6ffffffff7fff7feg11/7ffe7feffeffffffffefffef6g11/7ff77fefffef7ff7ffeffeffe",
  "cdffff5f7ff77ffff77f7ff5fffffdfffff57g10/cfeg15/5fdfff6ef7ffffffff55d7ffcfcfffdg230/75",
  "ffffecfffffffcff447ffffff4fff4f6ff4f7ffffff5fff7g13/6ffff74ff4g11/dffcffdffdfffffcfffc",
  "g220/effffe4ffffffffdff5ff5ff5ffffecff4ffcffffffff4ff6g14/5fffffcg11/5ff5ffdffdff5ffff",
  "ffffdg219/cfefff4f4f7dffdffccffffdff5ffc5fcffc6f4f7ffffffccf6ffccfcffffffffd5g16/dffdf",
  "fddffffd5fff7dffdffefdedffffccfdfeedfcffffffffddfffefeg17/dfdfdfdfffffffdg17/dfdddfcfc",
  "fcfdfdfffdfcccffffeefffe44fdfccffdffecf7ff5dfffffffffd4f7ffffff7fefff5fc457g24/dffffff",
  "fefef5fd7f7dfdddg109/"]

/-- Packed bitset 64 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask64 : Nat := sunMask% [
  "g108/66fffff6fff7fefeg15/effeff6f6g14/e6ff7g13/7ff7g198/7g13/7g23/7g446/e7g10/eg23/eff",
  "ffffffeg17/eg23/eg11/efffffeffeefffe66g21/efef6fefffffffff6fefffeff777ffffff7g42/7ffff",
  "feffeg20/efffffeg11/6g17/eg23/effeffffffffeffeg117/eeffffeg17/eg17/eeg40/eg12/eeff6fff",
  "fffeffff6eg39/eg17/6g29/efeffff6f7fffff7ff7eg34/eefffff6f7ffffffff7g24/efffff7f7ffeg22",
  "2/efffff7f7g27/7g35/ef7g252/7fffffeg23/ef7g69/eg220/efffff7g22/efff6ffeffffffff6ff6g20",
  "/eg23/7g335/effffffffeefffeg17/efeg69/eeeg10/77g28/7ffffffff7fffffffff77g156/"]

/-- Packed bitset 65 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask65 : Nat := sunMask% [
  "g14/dg41/dg47/dg10/7fff7fefeg15/effeg20/7ff7g13/7ff7g149/dg28/dg13/dfffdf5g13/7g31/dfd",
  "g437/4ffffddfffdccg13/dfdfffdfcg11/ef5g17/eg21/efeg13/6fff5fffff7g19/dfcfcfffeffffffff",
  "f6fef7fdfff77ffffff7fdfdg35/dfffffdfffffdg20/effcg14/6g17/eg23/effcg11/cg218/7g10/d7dg",
  "41/dg11/dfff6g29/efeffff6ffdff7ffdf7effdg31/eefffff7f7g33/effdg229/eefffffff7g20/dffff",
  "f7g13/eg15/7fdfff6ef7g14/cfcg235/dfffffdg19/dfffcf7g35/5ff5g14/dg15/cg542/efffff7f5f7g",
  "18/cg71/dfffffeffffffffdffffeg17/eg71/eg12/55ffffdg32/7ffffffff777g44/dfdg109/"]

/-- Packed bitset 66 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask66 : Nat := sunMask% [
  "g14/dg71/dg17/dg220/dfffffdfdffffffff5g14/dffffdg13/5fffdf5g13/7g14/d5g15/dg439/dffffd",
  "dffffccg13/dffdffdg11/dfffdg17/e7g17/7ffffeg13/efffdfffeg14/7ffffffdfcfcfffefffffffff6",
  "fef7f5fff77ffffff7fdfd7g12/7fff77efffcg11/dfffffdffcffcg20/cffcg32/cg17/dfffffdffcffff",
  "ffffeffcf6ff7cfffffef7fffdfcfffeffff7ffffffffcg11/cff65fffffdfffffff6fff4f5g15/5fcfffc",
  "g128/defffdfdfff5dfff7g12/7g19/dg15/7g16/7g19/cf7ffffffff7eg16/eeg16/ccffff7dg28/7ffff",
  "ffcg10/dg15/cffffccffff6fffff5dg10/5g18/7g11/dffffdg11/77g17/cffff76ffffeeg40/eg35/7ff",
  "ffffeg13/eeg22/dfffffdfffff5g11/cfeg15/7fffff7ef7ffffffff5fd7ffcfcg235/dg13/dffee7ffff",
  "ffdfffcf7ff7g32/dff4g14/dg15/cg225/eeg14/dff7ffffffff4g11/dg17/7fffffdg11/5ff7ffdg234/",
  "efffffefcffffffffdffffffff5ffdffdfffff5ffffffffeff6ffdg29/dffdffdg11/dfffffeffffffffcf",
  "fdfefffcg13/eg21/dg29/dfdg15/dfcfffffffefffeccfdfccg11/5dg19/7fefffffdf5g25/dg19/dfdg1",
  "09/"]

/-- Packed bitset 67 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask67 : Nat := sunMask% [
  "f9bffff9fffffbbffdg17/dffbg32/dffbffffffffdfdfffffdbffdf9bffff9bffdg217/99dfffd9dbffff",
  "fffdg11/9dbdfffb9g17/9dbffffffffddg23/bfffd9dg450/db9fffdbbg12/dffdfd9ffffdffffffdg17/",
  "bfffbb9ffdg13/bfffff9fffffdbfffbg110/bfffff9g15/dffffffbdffffbbfffdg25/dfffdg13/dfffdf",
  "ffffdffffffb9ffffffbdg10/dfbfdg11/dfbffbdf9fffffffffdfffffff9dbbg11/bdf9fffdfdfffff9fb",
  "fff9fffdffffbg14/bfffffbfbg39/9fbfffffffff9fbfff9fffffdfffff9fbfffbg13/bffffffffddffdf",
  "fffffddfffdg30/dfdg23/dffdg17/dfdfffdfdfdfffbfdffbbg16/ddg16/ddffffddg10/b9g23/dffffdd",
  "ffffdg15/bbfffdbbg21/dg17/dg12/bbfffdg11/dg18/bbg16/bg13/bfffbg31/bfffffbg37/bffff9g22",
  "/9fbfff9g11/dg23/bg11/99dfffff9fffdfffffbbbg114/dfffffdf9ffbffbg14/bffbffbdfdg15/dfdg1",
  "0/b9ffbdfffffffdfffffdffbff9fffff9ffbfffffbdg19/dffffffdfffb9bfbdg26/bffffbdfbdffdffff",
  "dbfbdfdffbff9ffbffdffbfbg326/9dffff99fbbbbbfbbdg19/9fffffffffdfffffffdffdfffffff9bfb99",
  "f9ffffffffd9f9fb9fd9fffd99ff9ddg223/dfffffdf99fbffbdffffdffffffbfbffbg18/dfbffbg11/dff",
  "9dffffffff9f9ffbff9ff9df9ff99f9ffdfffdffff9dbf9fddfbg18/bfbg17/ddg12/bbbg11/9f9fbbff9f",
  "ffdf9ffb9f9ffbg108/"]

/-- Packed bitset 68 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask68 : Nat := sunMask% [
  "f9fffff9g27/dffbg32/dffbg10/dfffffdbffdf9bffffbg228/bdbg19/9fbdffffbg17/ddbg33/bg456/d",
  "bdg21/dfd9ffffdg24/bfffbfdffdg13/bg12/bfffbg116/9g15/dfffffffdfffffffffdg43/dfffdg13/9",
  "g40/dg20/dg14/dg91/dg13/bfffdg31/bffffffffdfffdfffffffdfffdg30/dg52/dfdfffffbg22/dg17/",
  "ddffffddg10/bg24/dg91/dg62/bg35/bg48/9g22/bfbfffbg47/b9dfffff9g132/dfdg27/dfdg15/dfdg1",
  "1/dfffdg19/dfffffdg29/dg15/dg26/bffffffffdffffffffbffdfdfffff9fffffdg663/dfdg11/dfffff",
  "fffbffbg18/dfbg17/9dffffffff9f9fffff9ffdfffff99f9ffdffffffffbdbg45/ddg12/bg13/9fbffbff",
  "bfffff9ffb9f9g111/"]

/-- Packed bitset 69 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask69 : Nat := sunMask% [
  "f9fffff9g27/dffbg32/dffbg10/dfffffdfffdg237/dg20/dffdg515/df9g23/d9ffffdg28/bbdffdg19/",
  "bg127/9g23/dffffbffffdg29/dg13/dfffdg12/bbg40/dg35/dg105/bfffdg11/dg19/bffffffffdfffdg",
  "97/dg28/ddg34/bg24/dg27/bg59/bfffdg11/dg19/bg66/bg48/9g22/dfffffdg48/9ffffff9g10/bbg12",
  "2/9g59/9ffbg14/dfffff9ffffffffbg436/dfffffdg30/dg31/bdff9fffffffffbf9ffdfdg243/bg62/dd",
  "ffffffffbffffbffdffdffffff9fdffdfffffffffdg60/bbg12/bfbffbffdg11/9ffbg108/"]

/-- Packed bitset 70 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask70 : Nat := sunMask% [
  "fbg33/dg35/dg11/dfdfffffdfffdfffffffbfffdg217/bbffffdbdg20/9fbdfffb9g17/ddbg33/bg456/d",
  "f9g18/dffdfd9ffffdffffffdg17/bfffbf9ffdg26/bfffbg110/bfffff9g15/dfffffffdfffffbfffdg25",
  "/dfffdg13/dfffdfffffdfffffffbfffffffdg26/dfffffdg20/dg14/dfffffdg144/dfffdfffffffdfffd",
  "g30/dg28/dg54/ddg16/ddfffffdg10/b9g23/dg10/dg44/dg17/dg12/bffffdg11/dg18/bg31/bg35/bff",
  "fffbg37/bffffbg22/9fbfff9g11/dg23/bg11/bbdfffff9g126/dfffffdfdg58/bdfffdg13/dg41/dg10/",
  "bg39/bdfffffffdbfbfffffbff9ffffffffbfbg652/dfffffdf9g11/dffffffbfbffbg18/dg16/dffbffff",
  "fffffbfbfffff9fffffffff9f9ffdfffdfffffdg46/ddg12/bfbg11/bfbffbg14/9g111/"]

/-- Packed bitset 71 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask71 : Nat := sunMask% [
  "fbg81/dfdfffffdg234/9ffffdbdg27/b9g17/ddbg33/bg456/df9g24/9ffffdg24/bfffbb9ffdg26/bfff",
  "bg116/9g15/dg12/bffffdg43/dfffdg12/bbg40/dfdg18/dg14/dfdfffdfdfffffdfffffdg130/dfffdff",
  "fffffdfffdg30/dg28/dg90/bbg23/dg55/dg17/dg12/bffffdg11/dg18/bg67/bfffffbg37/bffff9g28/",
  "9g35/bg11/b9dfffff9g134/9g26/bffdg17/dg11/bffbg14/dg14/bg437/dg35/9g17/dg10/bbfbbbfdff",
  "ffffffdbfbffbfdg241/df9g11/dg30/dg19/ddffffffffbfffffffdfffffffff9fdffdfffffffffdg46/d",
  "g13/bbbg11/bf9ffbg14/9g111/"]

/-- Packed bitset 72 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask72 : Nat := sunMask% [
  "g14/dg53/dg17/dg17/dg219/d5fdfffdfdffdffddf57ffff7ffffffffdffffddfffffffff7ff5ff7dd5g1",
  "3/7g12/7df5fffdfdfffffff775g111/cffdfffeeeffdffcffccfcg14/cfddg32/ccfcffffffffdfffffee",
  "eg11/cg112/cfdeffcfffffffceff5f7f7fff7fffffeeffffdf7g13/df577fffffffeff6ffdf7fffffffff",
  "5f777g13/6ffff5ff54fffecdfdfcccg13/dfddffdf5fffffffff7f6f57fff55fffffffff5fe77g19/efef",
  "ffffff7f7ff74fff5fffffefffffff7g11/dfcfcg13/6fef7f5fff5fffffff7fdfdg13/7fff7g13/5fffff",
  "fef5cffcfecg10/4cffff5cffcedcfff7df7fffffff5e6d7g13/c7ff7fffcfffffffff775dffcffcg12/7e",
  "ffdcfffffffffdfdfffffcfefffefdfddffcfdfffffffffeffedfffdddfffffffefdfcfdg13/dddfcfcfcg",
  "122/5fffffdefffdfdfff55fff7g12/7ffff7g14/dfffffffff7d5ff76g13/dff7g12/4f6ff7f4f5cffdff",
  "dffffddg13/eeffeg13/ecffdf77f7g26/7ffffffcffcfffffff7ffffffff55ffdefcfffdddff7f4fffff5",
  "dffdcfffff5g18/d5ffffffffdff4ffff5fffffffff5555fffcg11/cffffff7fffffeeg10/6g29/e7g17/e",
  "g16/7ffffffeg13/6ef7g20/4fffffdg18/eefffdff7ffffffff7fffff6ef7ffffffff5fd7ffcfcg126/7f",
  "ffffeffffeeefffffeffff7efffeeffff7g11/667fffff7fffffffff7f7g16/77fffeg11/6fffddfddffcf",
  "fcfffffffd4fcf7dfffcfffffcg37/5cf4g14/dfdfffffffffdfdg436/6ff6ffeffeffefeeff7f7f7g14/7",
  "ff7fffffff67f7g15/7f67fff7fffffffff77777g13/67fffdefdcffefccfffffffdfffdfcff5cfdfdddff",
  "ffdf7ffffffeff6f7dfd5dffffffffe7fcfdg11/df55ffdfdfdfffffffdfdff7ccfdfffdecffdeefffceff",
  "ffcfffffefeg16/dg18/dffffeg10/ddddg14/dedfffefffffffecdfdfccff5ff7d74ff5dfffffffff5df7",
  "ffffff6fe6ffffd557g15/effffffff5f7g17/5g111/"]

/-- Packed bitset 73 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask73 : Nat := sunMask% [
  "g14/dg89/dg243/7g13/dg13/5fffdf5g13/7g31/dg343/effff7f7fff7ffffffeg22/777fffffffeff6ff",
  "ff7g36/dfffffffffdecg19/dfdg13/d7ffffdfffffffffdfeg21/efeg13/6fff5g27/efeg13/6fef7fdff",
  "f5fffffff7fdfdg31/5g36/eg21/7g13/eg23/eg246/dffffffff7g17/7g14/dfffffffff7fdfff7g29/4f",
  "eff7feffcg11/dg13/eeffeg13/effffffff7g33/effcg230/eg22/5g29/dff7ffffffff7ffffffef7g14/",
  "cfdg235/dg14/efcf7g10/eg55/dfdfffffffffdfdg436/eff6ffffffffefeeffff7g48/6ffff7g27/efff",
  "ffeffcg19/dff5dg12/7g12/dfd7fffffffffeffcg31/dfdfffeg13/efffffffffdfffffffeg69/dfffffe",
  "g13/ccfffff7d77ff5dfffffffffdfffffffff6feeffffd757g44/dg111/"]

/-- Packed bitset 74 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask74 : Nat := sunMask% [
  "g104/dg222/dg14/dg19/ddg12/dfffdddg13/7g471/dg33/7g11/6fdg15/7fe7g20/efeg13/efffdg43/6",
  "fefff5g11/7g35/dfffffffffdg62/eg23/dffcg13/effdcg17/cg13/cg11/effedffffddfffffffefffef",
  "dg17/cfffcg139/5dfff7g12/7g19/dfffffffff7f7ff77g38/7dg44/cffff7g36/cffdg16/ddg16/4ffff",
  "f5dfffffffff7g18/ddg16/5g16/eg11/effffff7g17/7g72/eg13/eg23/dg24/eeg15/7fffff7ef7g14/c",
  "fcg234/ddg13/dffcf7dg47/5ffcg14/dg560/dg14/dffffffff5g11/dffffffffeff6ffdffdg32/dg11/d",
  "fffffeffdg14/cfffffdg77/dfdfffeg26/5dfffffffff7fffffffff6fefffffdddg45/dg111/"]

/-- Packed bitset 75 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask75 : Nat := sunMask% [
  "g348/7g27/dfffffdg13/7g21/dfffffff7g113/eg11/dffcfffcfcg50/ecfcg156/effffff7fff7ffffff",
  "eg35/effff7g36/dg47/dg17/eg21/efeg12/76fffdg43/6fefffdfffdg43/5g36/eg311/dfff7g42/7g45",
  "/cg11/dg13/eeffeg17/dg41/cg253/4g29/dg11/7ffffffef7g14/eg237/dg14/cfcf7g10/eg37/7cfcg4",
  "68/eg16/7g48/effff7g27/effffffffeg22/5eg29/dffffffffeffeg145/eg11/dfefffffffd74ff5dg19",
  "/6fe6g23/eg140/"]

/-- Packed bitset 76 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask76 : Nat := sunMask% [
  "g104/dg271/dffffddg13/7g21/dg121/dg17/ecfcg51/cfcg161/7f7fff7g29/5f7g10/eg37/dg47/7f7f",
  "dg17/e77g19/efffffffff7ffff74g47/6fefff5fffdg43/5g26/4fffff5g23/6g23/dg32/eg21/cg28/ed",
  "ffffdffffffffefffeg163/7dfff7g32/dfffffffff7ffff77g87/df7g39/dg34/4fffff5dg29/dg16/5g1",
  "6/cg11/cg24/7g110/dg41/7ffffffeg164/eg27/e6g40/eg11/eg22/cfcf7g48/7cfcg16/dg11/dg456/7",
  "g28/7g19/effff7g59/dg20/eff6fffff5g158/eg47/6ff6g23/eg140/"]

/-- Packed bitset 77 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask77 : Nat := sunMask% [
  "g14/dffdg17/dg37/ddffffffffdfddffffddffdffffffffdffdg218/7ffffdfdg20/dfddg15/dffdfdfdd",
  "dg13/7f7fffff7g10/d5fdg124/cfffeeeffff8cffcffcg26/efeeg19/bf8aefdffffffdf9dg14/cfaffdg",
  "216/5f7fffffecd9ffe6a3g30/7f7fdg13/bf7fa33f7dbfdfcg11/efebffffffbfffbfffffffffeg39/6fe",
  "fff5fffdfffffff7g11/efefff7fffffffffcfffffffdfffdfef14fff8becg10/4fdffffffbdbddg16/6g1",
  "4/ee7fffffbcddeffff7fff5fdfd9fc9g12/6f74ffffffcbffdff3cfffc5ffffffdfbdf9g15/6df7f9df7f",
  "fffff6f3fef7f1fdddfdffdff1fffff1fcdg120/7ffffffdeffdffdff55dfff5g30/5fdff7g12/7f7fffff",
  "cffdffdff7g21/7g11/7bg13/9dff9g14/cffdf7g11/2ag16/7fffbffcffdfffffffcfffdffffffff9ffcg",
  "21/dg22/9fddffffffffbffbffb159ffffffffd55ffff0fcfffffffff8f8ffff6fffffeeffff7bfeg11/bf",
  "ffbg16/eg14/ag20/7g18/bf6fb7fffbg22/9f9g15/eeeg15/3fffff3af7ffffffff3f97ffff8g125/bcff",
  "fffcf9ffaeefffffeg27/eefffffdf7g11/3ffadfdfffff7fffff5ffeg11/afeg19/ccfcc7ffffffddff99",
  "g36/7c5cdd5fdff5bfbfbfff1ff9ffffffff9f8g19/dfffdfffffff9g21/dfdg15/bf7fffdfffffff3ffff",
  "fffffdfffffffdfffdg266/efffffbbfbbffffffbbbfbbbbffbfffffffbfbfbbg13/eg112/dff4fffafcfd",
  "fff7ffdffffdffffffdffdfdg12/eff6ffdbf5f3ffffffbbfff3bbfdffefffffbg10/dffffff9bffffdfbd",
  "fffffdf9ffbffbdffffdffffffbfbffbg13/dffffd9fffbg13/bdfffffffffbfbg15/9b9ffdeffefffffcc",
  "fffffbbg12/9fffbg13/6ff7dfffffdg11/a3bfffbfffffff9ffffbg16/cg109/"]

/-- Packed bitset 78 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask78 : Nat := sunMask% [
  "g86/dfffffdg11/dffdg223/dfdg39/dffffffddg14/7f7g465/7f7ffffffdfdg36/7f7g20/77f7g81/7ff",
  "fff5g11/7g48/dg15/dg84/7ff5g19/dg27/7fffffdg14/7g150/dfffdffffff5dfff5g32/dg15/7f7g14/",
  "7g21/7g45/dffff7g29/7ffffffdg73/dg17/dg10/75g23/7g83/7g20/7ff7g62/7ffffffff7ffffffff7f",
  "d7ffffdg182/7g11/7g17/7g41/7g48/7ffdg575/dfffffdfdffffffdffffdg27/7ffdffdg59/dfdffffff",
  "dffffdg25/dffffdg49/dffdfffffffffdg38/7g167/"]

/-- Packed bitset 79 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask79 : Nat := sunMask% [
  "g83/dfddffffddg11/dffdg223/dfdg46/ddg14/7g161/dg67/ddg19/dg225/df9g54/bfffbbbffdg26/bf",
  "ffbg116/9g81/dg18/7ff5g14/dg32/7ff7fddf7ffffffffbfff7f1fffdfdfffff5fffff9g130/dfffdfff",
  "fff7dg34/7fdg15/7fffffffdffdfffff7g21/7g50/7g11/bbg47/9g47/9g11/bffbg15/57ffff9g11/9ff",
  "ffff7g62/bg20/7g20/7fb7fffbg76/bf9fffff9g134/9g47/7g11/bffbg14/5g14/bg77/7dff5ffffdbfb",
  "fffffbg11/bfbg392/bbfbbbg11/bfbfbbg129/5fffffdfdffffffdg32/7ffdff5f7g57/df9ffffffdg35/",
  "dffffbg14/dfffffffffbfbg15/bf9ffdfffffffffdg41/7g18/bbbg16/bg126/"]

/-- Packed bitset 80 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask80 : Nat := sunMask% [
  "g104/dffdg265/dffffffdddg13/7g19/dfdg124/dg14/dffdg302/5g47/7f7fdg19/7f7g81/7fffff5fff",
  "dfffffff7g17/7g26/5g17/5fdg27/7g23/dg11/7fffdffdg16/dg18/ddg28/dffffdg36/dg121/7g17/5d",
  "fff5g32/dg15/7f7g14/7g21/7g48/df7g29/7ffffffdffdg68/dffdg15/dg11/77ffffdg11/dffffff7g8",
  "3/7g20/7ff7g62/7g17/7ff7g257/dd7g48/7fddg16/dg11/dg543/dffdg47/7ffdffdg13/7fffdg32/dg1",
  "7/dffffdg25/dg24/dg29/dffdg48/7ff7ffffffdg157/"]

/-- Packed bitset 81 in the quad geo3r00neg z certificate. -/
noncomputable def certificateQuadGeo3R00NegZMask81 : Nat := sunMask% [
  "g83/dfffffffddg11/dffdg435/dg14/dg305/dffffffffdf9g60/bfffbg25/bg53/7fffff5g55/17fff9g",
  "13/7g29/7g22/bffffffff7ffffffff9g15/7ff5g47/7ff7ffdf7g12/7g143/7ffffffdfffdffffff7dg34",
  "/7fdg15/7fffffffdffdfffff7g21/7g50/7g60/9g47/9g30/77ffff9g11/9ffffff7g83/7g20/7fb7fffb",
  "g76/bfb7g130/bffffffffbg47/7g14/bg14/7g14/bg77/ddffffffffbfbfbfff9g11/9g57/dg29/bg323/",
  "bfbfbbg126/dffdg47/7ffdff5f7g48/dffffffffdfdffffffdg35/d9fffbg24/bg22/dfffffffffdg41/7",
  "g20/bfffbg12/bg126/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R00NegZMask0
private noncomputable def m2 : Nat := certificateQuadGeo3R00NegZMask1
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R00NegZMask2
private noncomputable def m5 : Nat := certificateQuadGeo3R00NegZMask3
private noncomputable def m6 : Nat := certificateQuadGeo3R00NegZMask4
private noncomputable def m7 : Nat := certificateQuadGeo3R00NegZMask5
private noncomputable def m8 : Nat := certificateQuadGeo3R00NegZMask6
private noncomputable def m9 : Nat := certificateQuadGeo3R00NegZMask7
private noncomputable def m10 : Nat := certificateQuadGeo3R00NegZMask8
private noncomputable def m11 : Nat := certificateQuadGeo3R00NegZMask9
private noncomputable def m12 : Nat := certificateQuadGeo3R00NegZMask10
private noncomputable def m13 : Nat := certificateQuadGeo3R00NegZMask11
private noncomputable def m14 : Nat := certificateQuadGeo3R00NegZMask12
private noncomputable def m15 : Nat := certificateQuadGeo3R00NegZMask13
private noncomputable def m16 : Nat := certificateQuadGeo3R00NegZMask14
private noncomputable def m17 : Nat := certificateQuadGeo3R00NegZMask15
private noncomputable def m18 : Nat := certificateQuadGeo3R00NegZMask16
private noncomputable def m19 : Nat := certificateQuadGeo3R00NegZMask17
private noncomputable def m20 : Nat := certificateQuadGeo3R00NegZMask18
private noncomputable def m21 : Nat := certificateQuadGeo3R00NegZMask19
private noncomputable def m22 : Nat := certificateQuadGeo3R00NegZMask20
private noncomputable def m22c0 : Nat := certificateQuadGeo3R00NegZMask21
private noncomputable def m23 : Nat := certificateQuadGeo3R00NegZMask22
private noncomputable def m24 : Nat := certificateQuadGeo3R00NegZMask23
private noncomputable def m25 : Nat := certificateQuadGeo3R00NegZMask24
private noncomputable def m26 : Nat := certificateQuadGeo3R00NegZMask25
private noncomputable def m27 : Nat := certificateQuadGeo3R00NegZMask26
private noncomputable def m28 : Nat := certificateQuadGeo3R00NegZMask27
private noncomputable def m29 : Nat := certificateQuadGeo3R00NegZMask28
private noncomputable def m30 : Nat := certificateQuadGeo3R00NegZMask29
private noncomputable def m31 : Nat := certificateQuadGeo3R00NegZMask30
private noncomputable def m32 : Nat := certificateQuadGeo3R00NegZMask31
private noncomputable def m33 : Nat := certificateQuadGeo3R00NegZMask32
private noncomputable def m34 : Nat := certificateQuadGeo3R00NegZMask33
private noncomputable def m35 : Nat := certificateQuadGeo3R00NegZMask34
private noncomputable def m36 : Nat := certificateQuadGeo3R00NegZMask35
private noncomputable def m37 : Nat := (sunMask% ["g3240/"])
private noncomputable def m38 : Nat := certificateQuadGeo3R00NegZMask36
private noncomputable def m39 : Nat := certificateQuadGeo3R00NegZMask37
private noncomputable def m40 : Nat := certificateQuadGeo3R00NegZMask38
private noncomputable def m41 : Nat := certificateQuadGeo3R00NegZMask39
private noncomputable def m42 : Nat := certificateQuadGeo3R00NegZMask40
private noncomputable def m43 : Nat := certificateQuadGeo3R00NegZMask41
private noncomputable def m44 : Nat := certificateQuadGeo3R00NegZMask42
private noncomputable def m45 : Nat := certificateQuadGeo3R00NegZMask43
private noncomputable def m46 : Nat := certificateQuadGeo3R00NegZMask44
private noncomputable def m47 : Nat := certificateQuadGeo3R00NegZMask45
private noncomputable def m48 : Nat := certificateQuadGeo3R00NegZMask46
private noncomputable def m49 : Nat := certificateQuadGeo3R00NegZMask47
private noncomputable def m50 : Nat := certificateQuadGeo3R00NegZMask48
private noncomputable def m51 : Nat := certificateQuadGeo3R00NegZMask49
private noncomputable def m52 : Nat := certificateQuadGeo3R00NegZMask50
private noncomputable def m53 : Nat := certificateQuadGeo3R00NegZMask51
private noncomputable def m54 : Nat := certificateQuadGeo3R00NegZMask52
private noncomputable def m55 : Nat := certificateQuadGeo3R00NegZMask53
private noncomputable def m56 : Nat := certificateQuadGeo3R00NegZMask54
private noncomputable def m57 : Nat := (sunMask% ["g3240/"])
private noncomputable def m58 : Nat := certificateQuadGeo3R00NegZMask55
private noncomputable def m59 : Nat := certificateQuadGeo3R00NegZMask56
private noncomputable def m60 : Nat := certificateQuadGeo3R00NegZMask57
private noncomputable def m61 : Nat := certificateQuadGeo3R00NegZMask58
private noncomputable def m62 : Nat := certificateQuadGeo3R00NegZMask59
private noncomputable def m63 : Nat := certificateQuadGeo3R00NegZMask60
private noncomputable def m64 : Nat := certificateQuadGeo3R00NegZMask61
private noncomputable def m64c0 : Nat := certificateQuadGeo3R00NegZMask62
private noncomputable def m65 : Nat := certificateQuadGeo3R00NegZMask63
private noncomputable def m66 : Nat := certificateQuadGeo3R00NegZMask64
private noncomputable def m67 : Nat := (sunMask% ["g3240/"])
private noncomputable def m68 : Nat := certificateQuadGeo3R00NegZMask65
private noncomputable def m69 : Nat := certificateQuadGeo3R00NegZMask66
private noncomputable def m70 : Nat := certificateQuadGeo3R00NegZMask67
private noncomputable def m71 : Nat := certificateQuadGeo3R00NegZMask68
private noncomputable def m72 : Nat := certificateQuadGeo3R00NegZMask69
private noncomputable def m73 : Nat := certificateQuadGeo3R00NegZMask70
private noncomputable def m74 : Nat := certificateQuadGeo3R00NegZMask71
private noncomputable def m75 : Nat := certificateQuadGeo3R00NegZMask72
private noncomputable def m76 : Nat := certificateQuadGeo3R00NegZMask73
private noncomputable def m77 : Nat := certificateQuadGeo3R00NegZMask74
private noncomputable def m78 : Nat := certificateQuadGeo3R00NegZMask75
private noncomputable def m79 : Nat := certificateQuadGeo3R00NegZMask76
private noncomputable def m80 : Nat := certificateQuadGeo3R00NegZMask77
private noncomputable def m81 : Nat := certificateQuadGeo3R00NegZMask78
private noncomputable def m82 : Nat := certificateQuadGeo3R00NegZMask79
private noncomputable def m83 : Nat := certificateQuadGeo3R00NegZMask80
private noncomputable def m84 : Nat := certificateQuadGeo3R00NegZMask81

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [35090, 25248, 25278, 47074, 27258, 75790, 35108, 49429, 47945, 35860, 35156, 8170, 47094,
    20191, 62, 35175, 27265, 25762, 25575, 35585, 27327, 27330, 93278, 35522, 176, 47957, 25499,
    8284, 25804, 49452, 45713, 49464, 49548, 20803, 36385, 70049, 49487, 8561, 32686, 45769,
    28715, 529, 49511, 8680, 181806, 33428, 181822, 47279, 47696, 47584, 95890, 27504, 33468,
    92785, 435, 35214, 47222, 181836, 33596, 47712, 47414, 46188, 47424, 27720, 28801, 28827,
    60322, 95943, 45758, 48486, 35625, 49554, 48062, 100607, 181846, 9831, 35665, 33666, 181863,
    21354, 181878, 100377, 80495, 45806, 48733, 32782, 9515, 74817, 1452, 47345, 104494, 48084,
    47738, 9344, 59740, 76988, 48077, 9731, 20897, 45820, 45969, 46211, 76864, 101760, 45840,
    181891, 48573, 25745, 33769, 181910, 100634, 29048, 29619, 181920, 47675, 10717, 45921, 46246,
    181941, 46031, 100651, 47771, 49607, 33743, 34064, 181957, 147006, 46113, 100562, 29410,
    27400, 35948, 46010, 40397, 181982, 181994, 60892, 60551, 182006, 136251, 182030, 26594,
    182044, 72077, 92878, 41677, 48899, 182058, 54938, 30385, 182068, 48145, 101731, 107935,
    85596, 61209, 109435, 129142, 40168, 182091, 182109, 123126, 100768, 108912, 34126, 12028,
    96407, 80683, 182119, 182134, 78041, 13806, 96450, 100896, 2628, 101791, 13232, 182147,
    182166, 26799, 47791, 129452, 48643, 93707, 3959, 182176, 48685, 63316, 46350, 182207, 4030,
    40769, 182220, 46412, 30559, 47687, 103517, 97640, 182225, 97662, 152645, 41610, 182252,
    22128, 182262, 95333, 93600, 180448, 34105, 182276, 86418, 117121, 105095, 86577, 13269,
    55084, 46321, 182297, 51183, 47803, 34328, 13952, 79918, 13477, 41447, 40907, 182314, 12489,
    100991, 182322, 49038, 76315, 46443, 30586, 13567, 93775, 49050, 33945, 35739, 36035, 61807,
    91718, 41056, 96861, 62855, 46165, 27633, 49115, 182347, 49129, 182362, 135503, 182380,
    182397, 64579, 182409, 46537, 182422, 182442, 182463, 182469, 47827, 109516, 182495, 182508,
    182523, 182542, 148250, 109233, 182546, 182566, 182582, 182607, 182617, 182629, 182654,
    133077, 160075, 46612, 92645, 78494, 101195, 182657, 182679, 182693, 33118, 182705, 182724,
    182743, 170781, 182761, 182776, 182795, 182807, 182830, 164816, 182837, 181319, 168619,
    182863, 134117, 75721, 95053, 182877, 182893, 182898, 182919, 47846, 182942, 114279, 182948,
    89561, 182971, 57565, 16983, 182983, 182998, 47871, 183018, 47884, 183037, 183041, 183071,
    183078, 101891, 175091, 183103, 101287, 183109, 183124, 18150, 183141, 183158, 92220, 90545,
    183170, 183189, 68844, 127382, 183212, 99242, 183222, 106850, 18567, 183239, 183256, 183277,
    183293, 101366, 44976, 46843, 183306, 27154, 183319, 36098, 34972, 48265, 183340, 101490,
    99661, 99697, 25030, 35456, 183348, 47564, 101980, 183371, 183391, 183404, 183422, 45362,
    183438, 183449, 183457, 127970, 19742, 183487, 49406, 49788, 35057, 183495, 45509, 183514,
    183525, 183547, 47572, 45572, 183564, 183573, 183597, 183613, 79148, 20050, 183626]
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [20103, 8113, 28355, 35557, 33440, 28337, 39176, 47612, 35549, 35145, 295, 319, 45740, 144173,
    85155, 35131, 116029, 39353, 27469, 48040, 47169, 564, 25504, 25410, 25613, 27368, 108766,
    8461, 48361, 39340, 39360, 183640, 48447, 100243, 1135, 395, 47327, 10062, 9245, 490, 20506,
    9494, 35852, 183648, 47307, 60259, 47407, 93055, 47287, 48506, 96195, 1639, 183678, 39514,
    21440, 33630, 95924, 47257, 21103, 47981, 48461, 75073, 100291, 47997, 35193, 25949, 39746,
    71060, 39843, 95264, 1608, 45789, 48110, 9483, 22425, 10580, 167185, 48019, 501, 100401,
    39586, 26051, 48466, 1497, 842, 848, 48543, 27527, 28916, 39736, 48742, 95532, 47754, 2194,
    2216, 46078, 96114, 100559, 41263, 47484, 22483, 46134, 33545, 21106, 27565, 27668, 92805,
    46204, 8983, 1476, 48524, 21539, 48577, 901, 1224, 10301, 183695, 48611, 23129, 22412, 10192,
    40221, 48860, 172042, 96946, 97129, 100862, 2551, 2707, 48660, 49632, 12824, 35256, 20978,
    39688, 39809, 1205, 33614, 46256, 109553, 49589, 46274, 32928, 26159, 2282, 2395, 123914,
    10511, 23138, 10246, 10772, 131612, 11910, 104709, 97019, 12009, 105005, 102087, 183697,
    12057, 124662, 71556, 183722, 97163, 48922, 41680, 4895, 12160, 97233, 34272, 48947, 183728,
    49616, 40652, 183749, 23538, 47518, 37596, 40811, 49007, 96641, 5047, 124952, 152487, 40942,
    46418, 183769, 12734, 48689, 46495, 14016, 23691, 183788, 183802, 30786, 41926, 49674, 14601,
    42181, 98620, 49177, 183811, 47541, 33058, 15166, 183825, 183849, 183864, 183875, 183894,
    183911, 183931, 183944, 95453, 49709, 49192, 49205, 183954, 48209, 98974, 183981, 183993,
    95610, 99337, 127547, 49729, 45078, 119707, 153759, 49322, 45250, 45278, 108715, 49358, 49372,
    19286, 19379, 49767, 184013, 99990, 45566, 100100, 100202, 58926]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [8086]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [28, 39167, 25429, 20215, 28329, 20718, 20329, 20283, 20342, 466, 8650, 39324, 47110, 20429,
    8483, 145252, 28975, 27752, 8210, 48335, 8296, 3106, 9898, 39718, 21495, 39203, 20634, 48002,
    1471, 122610, 21127, 986, 27587, 9341, 9286, 1773, 46037, 47462, 40145, 29570, 33722, 48824,
    10665, 47363, 33758, 184028, 4333, 41518, 12785, 13603, 4493, 30818, 42612, 24914, 35488]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [81875, 184041, 28299, 47165, 48382, 25585, 100271, 184057, 70278, 49807, 93068, 48335, 95832,
    94173, 20718, 466, 47207, 100311, 28941, 38791, 95801, 36369, 95817, 96050, 95962, 91198,
    9898, 96024, 100499, 184074, 75900, 75849, 85302, 100278, 95260, 48551, 70875, 184082, 100434,
    80531, 85556, 1930, 74918, 86307, 138423, 97147, 76286, 184105, 152443, 96835, 4733, 98018,
    184124, 98938, 99028, 184134, 101917, 101965, 35488, 74380, 101643]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [20157, 184043, 28329, 25585, 20283, 145252, 184057, 70278, 94173, 48002, 35635, 184074, 48335,
    8296, 141216, 47363, 33758, 20634, 20429, 59369, 70875, 59882, 28941, 39718, 29308, 76286,
    122610, 75002, 75849, 184082, 1147, 1668, 27740, 80531, 32482, 74918, 100499, 47462, 147520,
    93137, 21957, 48139, 78096, 51010, 4333, 96835, 41518, 12785, 77785, 132047, 4733, 184153,
    184124, 42612, 98938, 99028, 78971]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [20103, 20157, 45682, 82224, 20215, 25429, 35557, 33440, 28337, 27301, 155, 39176, 20283, 47612,
    28329, 35549, 20718, 8296, 25504, 39353, 27469, 25410, 27368, 116029, 145252, 8461, 25613,
    490, 32754, 48447, 47196, 33515, 48002, 39360, 1135, 319, 48506, 9494, 45707, 32787, 39514,
    35852, 48335, 20634, 32722, 20429, 21127, 25690, 82968, 10582, 8468, 59369, 8983, 1639, 9341,
    842, 21440, 501, 25949, 48461, 27587, 848, 36588, 47997, 35193, 91391, 33722, 22425, 10185,
    33758, 48019, 35145, 33545, 26051, 21258, 986, 45789, 33653, 28916, 95924, 29128, 28941,
    39718, 46078, 10192, 184171, 29308, 122610, 39746, 35256, 46204, 123887, 39786, 45954, 92480,
    1664, 21539, 21495, 94198, 29481, 2216, 41263, 128342, 22491, 131638, 41309, 41680, 46135,
    26964, 12824, 4547, 71663, 11632, 21106, 27565, 92805, 46274, 32482, 40458, 47754, 145790,
    30082, 46037, 47653, 40145, 39948, 29570, 3560, 40221, 172042, 96946, 184181, 93137, 48914,
    4895, 41364, 34272, 76302, 103384, 184192, 5047, 46418, 12568, 183769, 12726, 48689, 41518,
    12785, 46495, 23691, 132047, 183788, 13737, 184220, 30786, 30818, 51242, 35781, 5557, 32621,
    46589, 15126, 42612, 34720, 184229, 184242, 27091, 49709, 44101, 17004, 36049, 38278, 183981,
    34893, 184258, 184284, 45078, 184301, 38601, 184318, 45250, 19286, 19379, 28265, 45566, 25212]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [25308, 28, 39167, 20329, 28355, 39203, 20199, 295, 47110, 47169, 8210, 28485, 167, 8483, 39340,
    47287, 20506, 9756, 28975, 27752, 45740, 48040, 395, 9245, 39843, 1471, 26356, 48110, 37485,
    2707, 22895, 47981, 27668, 76006, 21395, 9152, 49589, 1773, 11153, 48824, 10665, 47484, 48860,
    184028, 23538, 49007, 46398, 40329, 49674, 42169, 42603, 184333, 45278, 94348, 19955, 100202]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [20164, 25308, 27247, 20329, 20199, 28287, 28485, 93339, 8210, 167, 76727, 8483, 47287, 20506,
    39843, 47625, 9130, 9756, 27752, 25653, 395, 35577, 9967, 26356, 184344, 22895, 51797, 9680,
    94595, 21395, 9152, 9606, 29492, 11153, 26648, 136969, 21957, 29391, 36010, 46398, 40329,
    11575, 42169, 176588, 66091, 34761, 184353, 47935, 81736, 18987, 94348, 19955]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [25308, 20329, 27247, 28355, 28287, 295, 9245, 93339, 32443, 48040, 47169, 47287, 100291,
    184074, 45740, 20506, 395, 47981, 26356, 183678, 48110, 96114, 47484, 104755, 37485, 2707,
    3997, 4733, 27668, 94595, 76006, 107604, 74918, 11153, 131612, 21957, 78113, 23538, 184153,
    49674, 184370, 98974, 99337, 58561, 100202, 58926]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [20164, 25308, 27247, 20329, 20199, 28287, 28485, 82204, 32443, 48405, 93339, 81957, 48040,
    35903, 28470, 47981, 9967, 47625, 9756, 25653, 76727, 35577, 59684, 26356, 184344, 3997,
    51797, 94595, 76006, 11153, 35992, 3838, 37485, 21957, 29391, 36010, 46398, 40327, 131770,
    83877, 22895, 4733, 49674, 42169, 184370, 125554, 184353, 44956, 94348]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [8113, 27247, 28299, 184043, 28355, 200, 39176, 47612, 33440, 25585, 35145, 28337, 35549, 70278,
    75900, 184384, 85155, 564, 100233, 35131, 75849, 85148, 25504, 45740, 27368, 184415, 228,
    183648, 94173, 108766, 100243, 35852, 48361, 85302, 100271, 47981, 184425, 184057, 32758, 395,
    48447, 184437, 36465, 59369, 10062, 118592, 96195, 48335, 48040, 183678, 85424, 28916, 59247,
    25613, 47407, 70875, 9245, 93055, 48461, 82859, 9821, 95924, 184074, 27469, 60010, 60479,
    101692, 71060, 48466, 75073, 1608, 96050, 45789, 100389, 100401, 184082, 21106, 47287, 46204,
    9175, 141216, 48524, 36490, 100311, 100291, 3244, 47754, 23131, 184455, 184476, 21238, 26051,
    48506, 92805, 1476, 1639, 95264, 100434, 80531, 33614, 48543, 59882, 184491, 93068, 28941,
    48110, 96275, 10297, 183695, 102053, 48621, 184500, 61420, 61433, 96319, 100559, 22491,
    109444, 48860, 102087, 97129, 72057, 184513, 76286, 103310, 144537, 97286, 3997, 184530,
    96835, 100705, 96875, 75002, 96916, 71663, 76840, 35256, 27740, 9483, 46260, 46274, 74918,
    100499, 94618, 122500, 48754, 2288, 123914, 10511, 39948, 121725, 184547, 10246, 102074,
    86307, 131612, 11910, 95502, 104709, 100788, 86886, 184568, 97147, 184590, 97163, 184594,
    82639, 48922, 63776, 97233, 34272, 122610, 86569, 22604, 2707, 86962, 183728, 107849, 82307,
    63300, 183749, 23538, 47518, 152487, 72223, 41498, 97588, 12734, 184611, 184628, 146564,
    14016, 4733, 184645, 164161, 183802, 49674, 98172, 14605, 98582, 184670, 184687, 65771,
    184124, 183811, 88004, 15152, 98902, 184695, 183911, 183931, 161243, 184706, 184242, 184733,
    184737, 184763, 184782, 183954, 101202, 99028, 101917, 184796, 183993, 18318, 101928, 184803,
    102266, 101965, 90670, 49733, 157417, 184819, 101568, 101624, 101643, 178859, 100151, 184838,
    100202]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [81875, 295, 48382, 95801, 47122, 35557, 28380, 95832, 33630, 91198, 95817, 39360, 48551, 92452,
    29116, 48577, 85556, 9898, 420, 466, 47327, 1135, 1497, 95962, 1205, 38791, 96024, 47257,
    107621, 22412, 183697, 100862, 184854, 2551, 54918, 49632, 48689, 46495, 14900, 184878, 33058,
    98938, 99337, 99497, 58926]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [69942, 35557, 291, 28445, 28380, 116029, 174836, 33630, 39360, 1135, 95817, 94595, 21539,
    59856, 48742, 183697, 100862, 138938, 8461, 39746, 27571, 1205, 131065, 135314, 21440, 35193,
    47257, 94198, 107621, 129849, 2395, 23138, 22412, 167185, 33758, 96946, 13082, 105005, 124662,
    183722, 2551, 37596, 48689, 12785, 46495, 184878, 183849, 183894, 184884, 98938, 183981,
    90532, 99337]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [81875, 92291, 82224, 48382, 74513, 51689, 291, 95801, 47122, 79839, 51637, 82204, 20349, 95832,
    1460, 51877, 39360, 92452, 91485, 48577, 85556, 9281, 96823, 95817, 420, 59264, 108884, 48551,
    93355, 1497, 59856, 28645, 91196, 38791, 96024, 102033, 94198, 108859, 54918, 3829, 102104,
    12270, 61691, 87083, 46495, 87689, 184903, 98938, 101354, 99337, 99497, 101600]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [92291, 74513, 58971, 35557, 28287, 28445, 184926, 51665, 79839, 9449, 28430, 59264, 1460,
    75348, 95817, 93355, 92454, 91485, 59856, 9281, 169524, 2216, 2551, 184942, 108884, 39869,
    27575, 85552, 38791, 184959, 94198, 129849, 23138, 33758, 108859, 184974, 54918, 86496, 63218,
    130622, 87689, 32621, 184878, 184984, 185007, 184884, 98938, 90532, 153759, 185011, 101600,
    185037]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [27247, 28299, 28287, 20199, 69942, 82224, 35557, 155, 28355, 33440, 38855, 35549, 35145, 25613,
    32722, 48040, 184415, 185044, 85155, 28445, 35228, 32758, 39326, 36490, 48335, 1135, 28470,
    59301, 9245, 1639, 76727, 32787, 93339, 47981, 48461, 94595, 21440, 60479, 10062, 48506,
    79269, 36588, 35193, 25410, 59369, 92480, 75073, 28916, 28941, 185063, 3244, 10582, 184074,
    115889, 100401, 26051, 25690, 76006, 27740, 21539, 85422, 29481, 102053, 33722, 33758, 109444,
    60010, 1147, 39871, 45789, 109553, 47754, 22491, 103310, 59772, 27571, 95513, 46260, 94198,
    10297, 185077, 74918, 32928, 94618, 184500, 46045, 129849, 26219, 185097, 128342, 183697,
    37403, 76286, 122610, 2707, 144537, 46135, 3997, 23538, 26964, 96835, 75002, 4733, 71649,
    33545, 82461, 49589, 35684, 29492, 96361, 122500, 61420, 30082, 185117, 61473, 10511, 185135,
    53089, 29308, 95502, 136775, 63104, 185150, 185167, 185183, 71147, 184181, 131638, 185185,
    71556, 48922, 4895, 34272, 86567, 21957, 97278, 47518, 108994, 152487, 12509, 77717, 46418,
    12568, 27914, 108036, 12785, 63570, 83877, 185211, 185222, 49674, 84056, 35781, 32621, 98620,
    184878, 65771, 184370, 184124, 15152, 133054, 170090, 183894, 184229, 184733, 184884, 44101,
    185240, 185260, 90532, 185278, 185286, 184258, 185298, 58561, 185315, 185341, 49884, 108556,
    100202]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [76644, 184043, 25429, 200, 47612, 123736, 319, 45740, 184384, 118592, 70278, 395, 183648,
    184425, 27368, 48447, 39176, 27469, 564, 228, 184057, 28380, 94173, 116029, 85302, 47287,
    96195, 35852, 45707, 25504, 28337, 490, 48466, 82859, 9341, 85424, 135314, 8468, 36367,
    184082, 46204, 59684, 183678, 59882, 9483, 107621, 41680, 78096, 37596, 4645, 25585, 8453,
    108766, 47407, 35256, 52725, 141216, 25968, 39809, 95924, 48110, 107604, 3258, 61433, 2395,
    123914, 123933, 185357, 3543, 29588, 86307, 11910, 96946, 13082, 96416, 124662, 184570,
    184594, 183728, 5047, 183769, 184530, 48689, 100705, 12824, 46495, 14016, 183788, 184645,
    164161, 184153, 184670, 184683, 183849, 183931, 185374, 184242, 99337, 184284, 45078]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [20164, 76644, 25429, 20217, 319, 20718, 123736, 82204, 76664, 27368, 8881, 9494, 28329, 48405,
    60259, 95121, 25653, 490, 8468, 46204, 82968, 29128, 81957, 45707, 28380, 25504, 8453, 59684,
    100622, 9341, 131049, 35852, 9680, 21127, 93068, 173804, 60760, 30067, 83057, 29588, 10185,
    96946, 41680, 185378, 29391, 30474, 41518, 100705, 25949, 35903, 82426, 1664, 123933, 3543,
    11910, 185400, 172042, 29315, 13082, 103162, 124662, 13189, 3887, 40327, 185419, 12714, 48689,
    51242, 185431, 185447, 125554, 31245, 89058, 183849, 34720, 184242, 16939, 185459, 185483,
    184353, 99198, 45078, 185493, 185009, 185511]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [74513, 92291, 200, 82204, 100233, 118592, 39176, 51665, 75849, 564, 154500, 123736, 94173,
    85148, 184437, 27469, 70278, 27368, 82859, 228, 183648, 48361, 36465, 96195, 35852, 25504,
    79839, 108766, 48466, 59856, 59882, 82968, 9821, 100311, 75348, 100389, 25585, 184384, 28337,
    95121, 48110, 185357, 100559, 108859, 184570, 96916, 35256, 52725, 25968, 100622, 91196,
    93068, 107604, 169524, 61433, 121725, 26648, 48860, 86307, 11910, 13082, 100788, 62088, 96416,
    63776, 63218, 63300, 97588, 185535, 184530, 184611, 14016, 130622, 185547, 98902, 183911,
    185552, 184242, 183954, 185009, 101568, 101624, 185579, 100151]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [81875, 74513, 92291, 32248, 25429, 25351, 32230, 28380, 51665, 154500, 118592, 36465, 52725,
    82204, 25585, 36367, 82426, 9341, 93068, 29128, 131145, 60760, 102770, 100499, 82766, 93355,
    9680, 59684, 25968, 33614, 91196, 10665, 86307, 62156, 124391, 29391, 30474, 48689, 185547,
    66067, 125554, 185009, 101568]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [28287, 27258, 27247, 20164, 25351, 25429, 20217, 27273, 20199, 80360, 25367, 32661, 82224,
    51797, 82204, 33428, 25491, 319, 27386, 184942, 70201, 185599, 32698, 32314, 8237, 20257,
    76664, 25389, 28445, 28837, 31703, 32751, 32754, 26034, 28470, 32443, 32722, 35663, 25838,
    8542, 26018, 104140, 25603, 32686, 70402, 118177, 20352, 50809, 25410, 185612, 32717, 25555,
    50736, 59133, 21127, 25690, 94595, 74817, 39871, 35903, 82461, 82426, 32787, 45983, 25759,
    35577, 80378, 48446, 59357, 28860, 28544, 27587, 21555, 59340, 108586, 39267, 48405, 8612,
    39497, 33520, 25872, 47696, 9515, 70696, 100381, 33468, 25964, 9195, 9341, 26134, 129307,
    21539, 185620, 110401, 185636, 29447, 185662, 185669, 32893, 123816, 26336, 84868, 986, 82898,
    9763, 39879, 28941, 47222, 27720, 9680, 185682, 60055, 36588, 93068, 29128, 35636, 92391,
    100349, 31805, 185704, 3244, 130336, 22996, 129962, 63062, 129849, 29588, 8992, 91391, 32482,
    185725, 86150, 29172, 75276, 75283, 129882, 135411, 11072, 26517, 168111, 11122, 22376, 71327,
    30067, 175430, 26589, 174924, 40133, 123933, 30172, 10653, 33743, 185734, 185749, 93026,
    185768, 29492, 26159, 34001, 26164, 10326, 26003, 26529, 91551, 32828, 77973, 26544, 30092,
    40513, 136596, 29048, 10187, 26684, 35699, 10665, 107595, 30212, 128340, 185781, 181891,
    35992, 128431, 55840, 34144, 71145, 29754, 30293, 53787, 124680, 62277, 23473, 29391, 185796,
    41761, 185810, 13382, 12536, 32980, 12568, 30584, 12744, 132009, 37776, 41610, 139078, 83394,
    46260, 124222, 29166, 185834, 40433, 91264, 100651, 77077, 29536, 10425, 120695, 35928, 34018,
    129411, 118296, 26648, 30202, 29619, 29064, 10679, 10242, 23318, 103129, 185400, 95502, 82499,
    11965, 29706, 185850, 172478, 185858, 158242, 37402, 185878, 124662, 13189, 12071, 29351,
    2470, 131638, 13802, 62223, 29361, 185889, 30341, 131829, 185910, 185378, 30389, 182070,
    185924, 12270, 30474, 111588, 111059, 37580, 131510, 47518, 40723, 13439, 36010, 129022,
    185943, 185956, 111761, 12509, 30555, 91683, 130008, 26964, 12584, 13553, 33947, 11532,
    185981, 4430, 129468, 22086, 41558, 2997, 185997, 12978, 60854, 33706, 33799, 123947, 77246,
    129161, 186004, 186019, 36920, 86463, 77294, 186037, 32056, 3807, 136969, 34272, 72085,
    186058, 103310, 13301, 23516, 79415, 40747, 78148, 40796, 48160, 40300, 32535, 33914, 186067,
    118788, 37656, 13524, 92774, 83818, 27921, 32426, 46500, 41617, 29647, 157999, 101791, 37485,
    13929, 186084, 186099, 186126, 30693, 186134, 186159, 186171, 30749, 30781, 186176, 186206,
    186214, 186225, 186254, 182370, 186265, 166833, 186283, 186288, 14342, 186307, 33028, 30902,
    30922, 84058, 186324, 34505, 186350, 132395, 14591, 104296, 186361, 51242, 186372, 186391,
    186405, 186418, 157032, 105964, 14668, 132592, 186433, 132648, 125311, 35781, 14784, 42263,
    186455, 186474, 186492, 186496, 106133, 30957, 42326, 109516, 125333, 65407, 14868, 186520,
    186539, 65508, 186547, 91912, 81400, 186571, 42569, 65793, 186589, 132881, 184370, 27022,
    144783, 24112, 176545, 34588, 31024, 91952, 160075, 186606, 133126, 186618, 179573, 5984,
    125554, 186634, 186650, 31067, 31079, 137027, 186656, 186675, 186697, 186716, 186733, 186740,
    186757, 186780, 186789, 186803, 125741, 186818, 186843, 92925, 186858, 93184, 186864, 43118,
    125880, 137633, 186892, 186909, 186924, 186942, 129746, 27984, 33103, 50429, 186957]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [186962, 136871, 186982, 187004, 187015, 130090, 15918, 187032, 43463, 120921, 187044, 187066,
    187078, 187090, 187115, 187131, 187140, 187165, 187178, 187192, 187214, 187217, 187245, 73672,
    121868, 78635, 120999, 128589, 121037, 187260, 133828, 187273, 187284, 80117, 187297, 16481,
    187312, 67533, 31245, 187337, 187349, 187361, 187390, 187400, 183849, 84504, 187421, 126680,
    187430, 187449, 16687, 134125, 187456, 38192, 34720, 67899, 187472, 129574, 184733, 187498,
    187515, 187520, 134271, 187537, 187565, 187579, 187589, 119511, 126887, 183041, 187607,
    187621, 187637, 187654, 187678, 187692, 187708, 187717, 128719, 187742, 68210, 187746, 130225,
    187764, 187788, 187803, 17417, 49219, 187822, 187837, 44528, 49279, 127076, 34826, 31304,
    187842, 31315, 44689, 48253, 187859, 127156, 187873, 187900, 187916, 187920, 187949, 31399,
    121270, 187955, 33140, 187976, 80170, 187993, 31455, 188013, 106717, 188028, 188035, 134862,
    92220, 90545, 18361, 188058, 127390, 188072, 34925, 188087, 185298, 188104, 188116, 45003,
    78899, 27148, 183306, 188130, 188153, 78923, 188175, 121325, 27154, 188182, 34949, 18935,
    99547, 188199, 150203, 74351, 188221, 188231, 28255, 108499, 188253, 188259, 92252, 49788,
    119751, 35057, 50730, 28265, 25152, 135238, 119768, 153923, 183551, 183569, 183613, 39151,
    128180, 20050]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [35090, 35108, 25308, 20191, 35557, 25467, 8170, 28318, 35156, 25278, 35585, 27330, 39176,
    33440, 28485, 35904, 176, 35145, 35549, 25575, 167, 48335, 25804, 28339, 28329, 28380, 45707,
    20634, 29090, 20394, 25653, 28510, 490, 20718, 45769, 8364, 28713, 173653, 188280, 92381,
    115989, 32327, 76773, 59369, 85321, 33596, 10011, 27504, 8862, 21216, 21440, 35193, 25504,
    35228, 39477, 8680, 35625, 9967, 35940, 26356, 9756, 9606, 29140, 9494, 48733, 29410, 25949,
    26051, 1664, 9556, 9876, 28801, 8783, 32782, 1452, 45954, 109974, 79269, 33545, 25664, 21354,
    1135, 46188, 48573, 45789, 48077, 28765, 20897, 21187, 35970, 47712, 27571, 26092, 76988,
    33653, 35665, 33769, 46031, 188294, 47754, 11153, 10465, 188306, 29570, 45902, 188325, 26231,
    11281, 147006, 71663, 47424, 21258, 9375, 94198, 35310, 141476, 23040, 26594, 10131, 3560,
    22393, 47771, 33722, 34053, 46311, 49607, 10192, 45887, 184344, 41259, 40567, 27845, 33758,
    108912, 185183, 48899, 129375, 29779, 41694, 188342, 29813, 3887, 30456, 11467, 33868, 33878,
    96541, 188359, 23560, 30567, 131770, 188373, 97662, 29938, 116703, 27633, 4594, 188394, 93832,
    175615, 30642, 32589, 188410, 188418, 22142, 9116, 75197, 168907, 80591, 29481, 32928, 40529,
    10511, 3543, 29033, 10580, 188444, 54606, 11327, 129923, 29664, 13119, 185148, 105005, 86418,
    13139, 129430, 30318, 13208, 117062, 188456, 35714, 13861, 41364, 188477, 13240, 188483,
    122610, 93500, 124349, 46321, 22628, 13340, 13411, 12426, 35267, 40907, 188511, 12552, 47687,
    121796, 40983, 46443, 36035, 34373, 158740, 188516, 12714, 33956, 12785, 11575, 12901, 182362,
    188530, 34416, 30818, 188552, 30880, 5289, 188567, 188581, 47827, 188601, 32621, 188615,
    188625, 188650, 30987, 176588, 188661, 160997, 33118, 188674, 170781, 182803, 182837, 134083,
    188692, 188711, 119427, 16877, 188723, 188738, 183071, 188764, 188771, 188793, 17488, 17563,
    188811, 36076, 34845, 188830, 46745, 36094, 156031, 188837, 188850, 188870, 188894, 36098,
    18967, 34972, 185493, 162829, 185315, 188898, 188914, 19742, 183487, 94348, 185511, 25212]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [25248, 20103, 20157, 47094, 62, 8113, 35860, 8148, 25289, 20133, 27301, 35522, 75790, 8256,
    20255, 20329, 501, 76727, 27368, 39843, 35175, 35852, 8483, 49511, 35883, 9315, 8218, 49464,
    93339, 10023, 25547, 8889, 46204, 59684, 35256, 8983, 9130, 1639, 28827, 33666, 26635, 166758,
    4895, 4547, 11632, 25819, 33477, 8847, 45806, 9225, 27668, 1166, 9093, 9396, 22425, 29308,
    26734, 182134, 111510, 33829, 26990, 13571, 12824, 5088, 42169, 24106, 182877, 34761, 35380,
    36049, 184258, 19955]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [25248, 20103, 8109, 8113, 20133, 27301, 25289, 8148, 35522, 28360, 35509, 8218, 8256, 115780,
    20234, 501, 8741, 31820, 9315, 31903, 8483, 1323, 26430, 32865, 20542, 70155, 9309, 8940,
    10023, 25547, 31757, 8866, 8889, 25931, 9093, 25819, 35602, 168690, 8847, 28686, 27668, 25968,
    32813, 33666, 22973, 29842, 11632, 8414, 1028, 9225, 70753, 8983, 9396, 28826, 80217, 35684,
    77435, 1773, 137796, 22425, 26219, 10221, 29658, 29315, 105104, 30401, 34312, 13349, 12408,
    26990, 13571, 12824, 5134, 5234, 30970, 24106, 31055, 188939, 31222, 35380, 46816, 18770,
    19955, 35838]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [25248, 20103, 47094, 62, 69942, 35860, 49429, 25289, 75790, 27301, 35522, 20255, 76727, 501,
    35175, 115780, 35883, 47414, 49487, 49511, 155, 49464, 1639, 93339, 8881, 45806, 59684,
    188954, 25819, 92785, 25931, 8983, 188966, 28827, 33666, 94618, 29308, 4895, 11632, 9225,
    29424, 59772, 1166, 85422, 49589, 60551, 182044, 26734, 172042, 63104, 182134, 48922, 26820,
    4091, 46398, 40327, 12824, 118635, 4547, 49651, 5088, 182347, 49129, 41588, 188980, 42169,
    89058, 182877, 184242, 7590, 101287, 184258]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [25248, 20103, 8109, 32248, 69942, 32230, 27301, 35860, 32260, 20133, 8218, 8256, 35509, 76727,
    115780, 25289, 31889, 35883, 8940, 31757, 8414, 49487, 189005, 138139, 25547, 74595, 35602,
    9315, 9093, 93339, 189022, 25931, 25968, 189026, 80217, 189053, 94618, 119104, 3506, 37515,
    30498, 70753, 59772, 9396, 77435, 91242, 104176, 100499, 26219, 182044, 26734, 48922, 30401,
    29872, 189061, 26843, 26990, 26271, 188980, 185547, 30942, 30970, 31055, 44037, 189083, 7590,
    189093, 17720, 137904, 189104, 189135, 18644, 18770, 189141, 19955]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [8113, 25308, 20133, 8137, 25289, 20191, 28299, 32248, 32230, 8170, 8218, 25339, 25467, 35509,
    20234, 28380, 32260, 8314, 8384, 33440, 28329, 28318, 27330, 25575, 165420, 189163, 8334,
    31757, 8342, 8256, 25653, 28360, 20542, 28485, 31889, 25547, 28339, 490, 189175, 20634, 28450,
    48335, 33545, 25916, 21216, 8461, 165710, 20718, 28713, 32327, 28510, 20821, 8862, 9217, 8940,
    28581, 650, 27693, 32898, 29090, 8680, 32367, 136218, 123773, 8847, 59369, 1135, 10011, 8784,
    8901, 25701, 189185, 25931, 9315, 25871, 32813, 129600, 31950, 25506, 9027, 630, 25949,
    165488, 9093, 28618, 21440, 76898, 9945, 48733, 32782, 26356, 9375, 28691, 9756, 924, 26122,
    77012, 136582, 9606, 9494, 29074, 181822, 1028, 70753, 26076, 9168, 9130, 26092, 28886, 28742,
    28788, 116086, 9994, 32451, 28642, 80217, 129828, 188294, 11153, 110904, 29570, 8783, 9551,
    82952, 25968, 28869, 28765, 20924, 28826, 29140, 26438, 151837, 10351, 189209, 47754, 23040,
    32515, 29262, 189222, 10131, 137796, 10155, 11997, 166758, 63800, 29813, 37515, 12393, 121796,
    11575, 26271, 136285, 22128, 29410, 9967, 59684, 9018, 9396, 91201, 22195, 94198, 129338,
    10921, 10940, 11681, 29516, 1779, 33641, 11092, 29033, 3560, 30132, 22397, 33722, 10580,
    188325, 29658, 30248, 30258, 105005, 189241, 36989, 189256, 29779, 29834, 29842, 2681, 29872,
    30498, 13914, 30519, 26897, 4271, 63452, 111701, 21608, 124808, 32995, 29917, 26990, 29929,
    29938, 13654, 23669, 22108, 30642, 26289, 28729, 9116, 102712, 189268, 29483, 10898, 21758,
    189285, 13038, 30111, 28977, 189305, 189318, 50854, 10511, 3543, 10555, 11240, 26219, 11840,
    189339, 184344, 26751, 29664, 13119, 32863, 129430, 62146, 30314, 29341, 13210, 129375, 48922,
    41694, 41702, 124710, 91648, 30401, 30456, 26799, 129452, 30482, 22628, 96541, 13340, 26843,
    129382, 13945, 26871, 26888, 13473, 165546, 83771, 30567, 12552, 34373, 111925, 22839, 12809,
    30604, 29961, 30616, 14033, 13716, 23696, 5134, 13775, 158880, 30813, 30818, 30880, 30942,
    30970, 30987, 31011, 31055, 189347, 15304, 189360, 129514, 189378, 189393, 31088, 15633,
    130077, 15756, 27084, 6522, 32174, 189408, 189424, 157137, 16017, 16055, 189450, 32654,
    189471, 140576, 31222, 16516, 33129, 134056, 189472, 189492, 189508, 16645, 16662, 126761,
    189529, 44037, 189548, 183057, 130209, 126913, 44303, 189555, 189583, 189591, 161643, 189613,
    17142, 31287, 188764, 188771, 17488, 189628, 24777, 34845, 129255, 136565, 189634, 31439,
    189655, 31529, 189135, 127635, 188894, 18770, 31592, 189665, 189141, 25080, 189686, 19742,
    19841, 189696, 120234, 31647, 19955, 33177, 45670]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [35090, 2, 25239, 20103, 25278, 8187, 8109, 35904, 35156, 167, 8247, 20309, 25623, 25804, 35549,
    35585, 28393, 8364, 8414, 9556, 74595, 1166, 48573, 28903, 32508, 22973, 91242, 32589, 35214,
    35228, 8741, 21354, 26051, 35625, 9381, 9730, 10023, 32928, 26594, 32837, 22529, 11465, 33013,
    13571, 4594, 188410, 30728, 32621, 188939, 33118, 128648, 126866, 188793]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [2, 25239, 32216, 31655, 8109, 8187, 77, 8414, 28393, 8247, 25530, 31693, 25584, 8364, 25623,
    51874, 31718, 167, 20309, 32341, 86208, 32384, 32379, 31864, 32294, 32281, 30009, 1534, 21522,
    129684, 28903, 31956, 22973, 129702, 29272, 11888, 79606, 31905, 1166, 109976, 21462, 32475,
    32508, 32928, 129713, 189712, 26594, 22529, 11429, 32550, 33013, 12753, 32103, 26277, 4545,
    29980, 32575, 4594, 4677, 30728, 32596, 32621, 32627, 128648, 24610]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [35090, 2, 32216, 25239, 25278, 8109, 69942, 8412, 76735, 8364, 35156, 8247, 74595, 25623,
    189022, 35585, 20309, 108573, 35228, 35883, 189026, 189005, 84778, 32508, 91242, 94618, 32589,
    8741, 32384, 26051, 35625, 59772, 168457, 189730, 32928, 72613, 71357, 26594, 22529, 4205,
    129731, 32550, 172631, 12753, 4545, 29980, 4594, 188410, 71663, 30728, 189758, 188980, 189772,
    189784, 128648]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [2, 25239, 32216, 8099, 84753, 31693, 8247, 25530, 28393, 76735, 35156, 74595, 25584, 69960,
    20309, 35585, 35549, 31881, 25623, 189026, 86208, 32294, 189799, 35883, 9381, 32379, 28903,
    31864, 32341, 32384, 123745, 21522, 31956, 94618, 172631, 4545, 79606, 189005, 9042, 109976,
    79648, 21462, 32508, 2021, 110635, 72613, 189712, 48810, 22529, 75463, 120731, 124330, 189820,
    119919, 189833, 129731, 158107, 32550, 12753, 62916, 78269, 32105, 29980, 188410, 71663,
    32596, 125207, 125497, 122716, 43495, 128648]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [35090, 75790, 35108, 69942, 32248, 35557, 35860, 32230, 35156, 25278, 35585, 32260, 28380,
    48335, 31889, 108573, 35549, 76727, 176, 79854, 29090, 115780, 8412, 189005, 20718, 35145,
    32327, 31757, 49487, 74595, 25653, 8732, 59684, 59301, 76773, 28715, 35883, 35948, 47736,
    189845, 9093, 189022, 48426, 460, 95890, 39326, 36367, 108792, 95121, 39377, 8680, 59369,
    25968, 48077, 93339, 189869, 25547, 25664, 26051, 783, 9606, 131049, 80217, 33545, 181806,
    32782, 91326, 8982, 1452, 85422, 189885, 94618, 59772, 21161, 39663, 137223, 39921, 47754,
    22195, 131145, 124153, 60551, 91242, 189053, 72613, 10464, 46078, 34053, 10582, 33758, 182044,
    25949, 91201, 168369, 75197, 60760, 94198, 168907, 3215, 131162, 22988, 32928, 85829, 2227,
    129866, 189899, 189909, 30132, 33722, 189929, 49607, 189937, 23189, 27845, 54606, 189256,
    117121, 29789, 63800, 188342, 13861, 87232, 92607, 86962, 189963, 188359, 13372, 12340, 12785,
    175584, 182362, 188410, 71649, 22128, 50130, 29481, 102061, 82489, 71357, 189972, 26219,
    10163, 166672, 188444, 120027, 93600, 63104, 185167, 142554, 62156, 48922, 13240, 2650, 76302,
    122610, 91648, 30448, 97278, 93707, 97302, 46321, 33897, 83244, 40907, 129731, 47687, 35739,
    63504, 34373, 61805, 22839, 29938, 117434, 118635, 63570, 182347, 63679, 77777, 49129, 93832,
    41994, 189995, 139418, 125234, 188980, 30880, 190004, 190025, 190044, 190063, 159528, 189772,
    23998, 190065, 182542, 184878, 190092, 133054, 133077, 190098, 190124, 190130, 92645, 15336,
    188661, 190156, 190171, 33118, 89058, 182807, 182839, 16647, 67854, 188711, 190176, 190201,
    190219, 7590, 114506, 189093, 183071, 190224, 190249, 190268, 188811, 36076, 188816, 190286,
    44730, 79791, 156031, 137904, 190301, 101287, 190310, 99089, 190326, 31465, 18320, 38481,
    190345, 99292, 190354, 190368, 189135, 190388, 134892, 44976, 18770, 150060, 190412, 69224,
    18967, 190416, 190446, 190462, 190471, 185009, 190495, 19742, 183487, 128151, 190499, 190524,
    190531, 69865]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [47074, 25248, 47094, 25308, 62, 49429, 76644, 8170, 35175, 25575, 28299, 20191, 155, 33440,
    490, 27330, 28510, 45769, 115989, 45707, 93278, 28485, 138139, 8862, 35193, 9494, 25804,
    35522, 92785, 47345, 39514, 49464, 49511, 48733, 1639, 25504, 28339, 27504, 85155, 21354,
    76988, 21440, 188966, 9876, 28329, 35625, 46188, 47424, 26356, 48573, 80495, 181994, 96361,
    184500, 83057, 11153, 26594, 182091, 184344, 124349, 188394, 175615, 190550, 45806, 1135,
    92480, 27740, 20897, 190567, 181910, 46031, 136251, 23040, 119104, 40529, 10511, 180928,
    103162, 86418, 41694, 13291, 63316, 13340, 12714, 48689, 26271, 83877, 49651, 32589, 188674,
    182877, 34972, 185493, 94348, 185511, 47572, 25212]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [25308, 25467, 25289, 20191, 33440, 28318, 25575, 28510, 490, 82270, 20394, 28485, 115989,
    80408, 45769, 92381, 10011, 27330, 116042, 35193, 138139, 38752, 188280, 9494, 25804, 79606,
    35228, 39477, 35602, 49511, 28329, 95176, 48733, 32384, 25931, 70662, 35625, 9967, 8940,
    26356, 28581, 76988, 188954, 11153, 188306, 45707, 190550, 29410, 9547, 1135, 46188, 26076,
    28618, 28765, 84941, 189730, 46031, 100499, 190586, 26594, 189318, 119104, 77521, 190601,
    184344, 188325, 40607, 11467, 116703, 188394, 175615, 30642, 32589, 47424, 21142, 21258,
    26092, 9116, 32508, 190614, 188294, 23040, 10131, 129142, 23097, 10511, 3543, 22397, 35970,
    131480, 109452, 26734, 13119, 86418, 189241, 13208, 41694, 29813, 41364, 124349, 63819,
    124912, 29872, 13340, 26858, 158740, 26990, 29929, 11575, 26271, 190637, 13737, 188552, 73266,
    42042, 185547, 190654, 14716, 30934, 30970, 94811, 31055, 188674, 130844, 114296, 188771,
    34845, 127147, 17720, 190671, 189104, 190672, 31592, 34972, 189141, 94348, 185511]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [81875, 47094, 47074, 35175, 69925, 62, 25248, 33440, 93278, 48040, 27330, 45769, 82270, 47957,
    120416, 35193, 28299, 138139, 92785, 45713, 49464, 80408, 80495, 59852, 104435, 111243, 51665,
    27504, 190703, 47345, 92480, 76988, 124586, 96361, 100499, 131576, 54669, 55039, 60010, 1135,
    70662, 47424, 46246, 109553, 167169, 190704, 181910, 190735, 109452, 96460, 41694, 13285,
    63316, 107935, 63348, 12714, 47821, 185211, 185547, 190745, 65775, 94811, 18268, 68993,
    134963, 47572, 135283]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [36307,81875,2]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [36307, 2, 8137, 32216, 69925, 69942, 69960, 35156, 32248, 25339, 8314, 28299, 8170, 32230,
    95176, 33545, 80408, 79854, 108573, 20234, 28380, 49487, 8461, 74595, 25653, 189005, 28329,
    35549, 60258, 79648, 189026, 32367, 8804, 39326, 115989, 9994, 32451, 28485, 35883, 136582,
    20309, 650, 32384, 70753, 59684, 28393, 490, 136218, 35948, 9606, 25547, 76735, 32327, 82270,
    129126, 630, 9945, 109976, 79606, 25701, 129815, 9168, 28581, 86208, 72613, 9547, 70662,
    47438, 9093, 10921, 190586, 61416, 11153, 75360, 61461, 119104, 190767, 25968, 9116, 11666,
    30062, 94618, 23040, 189318, 30132, 22397, 86382, 93105, 55868, 13119, 62146, 30314, 75463,
    13945, 26871, 21608, 79719, 26271, 182347, 8940, 26356, 38893, 28618, 21758, 60952, 50197,
    136245, 28991, 94666, 63104, 124277, 30274, 129989, 189256, 41694, 63800, 2650, 124710, 92607,
    91648, 30401, 37515, 111545, 189820, 189833, 29872, 46321, 22628, 12340, 50251, 13443, 72839,
    124495, 111701, 83771, 111127, 129731, 32550, 34373, 22839, 29929, 117434, 13603, 62868, 4492,
    136285, 62916, 78269, 30604, 29961, 23669, 22108, 190769, 29980, 13737, 30642, 4689, 188410,
    190799, 112809, 190813, 143953, 190830, 122716, 31088, 125889, 125904, 130077, 6514, 32174,
    190838, 190848, 189424, 130711, 50478, 38025, 67036, 129210, 126209, 126357, 32654, 189457,
    190876, 78646, 140576, 190882, 128622, 126555, 188674, 89058, 190902, 189508, 130844, 126913,
    7715, 161643, 190917, 190928, 190949, 129772, 190249, 24777, 36076, 34845, 127147, 79791,
    156031, 190961]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35557, 25308, 8099, 20191, 8412, 190987, 91167, 32898, 8784, 31815, 59164, 25664, 122031,
    123745, 25949, 191007, 92442, 10016, 460, 8901, 28713, 29410, 9967, 28886, 9018, 25871, 26116,
    120087, 188294, 71357, 40121, 137796, 152431, 11575, 20821, 21216, 9315, 1135, 20924, 116413,
    129828, 47754, 129142, 3543, 189241, 93500, 30456, 129382, 107995, 111925, 93832, 5134, 56265,
    191012, 191025, 126027, 191054, 188661, 44037, 44285, 44303, 189591, 188771, 190671]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [25308, 8099, 25239, 58971, 20191, 8218, 75867, 8247, 32294, 35529, 28869, 31815, 60395, 32898,
    31881, 8784, 25664, 122031, 123745, 59164, 25949, 20924, 76740, 28713, 29410, 28886, 9018,
    80253, 129896, 191061, 29570, 26751, 11575, 8901, 21216, 9315, 11681, 116413, 71836, 129828,
    48755, 181525, 29842, 129382, 23574, 107995, 124808, 48717, 129514, 191012, 15756, 191074,
    126349, 191102, 114883]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [35557, 8099, 75867, 25278, 49490, 35529, 95121, 69979, 79682, 91167, 8412, 190987, 25804,
    76826, 130372, 31815, 47243, 76680, 28715, 25949, 85606, 191007, 92442, 76740, 8901, 80385,
    120443, 10016, 129896, 48755, 86365, 152431, 59164, 77107, 71836, 136657, 85829, 39921, 47754,
    2227, 129866, 189909, 93600, 188483, 124349, 129382, 51183, 131716, 107995, 47687, 81156,
    49129, 87179, 5134, 117472, 191012, 191025, 191119, 126027, 191054, 113601, 188661, 190156,
    191123, 7625, 78742, 89958, 191151, 114883, 142796]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25308, 8099, 58930, 58971, 123720, 8412, 48298, 70156, 25278, 32294, 35529, 76680, 49490, 8784,
    130372, 79682, 76740, 25664, 123745, 60395, 25804, 31881, 28713, 130391, 77382, 70020, 60376,
    59745, 28886, 85606, 80253, 129896, 121724, 26751, 11575, 75867, 77107, 21216, 9315, 37191,
    130405, 116413, 71836, 129828, 47755, 48755, 129866, 129918, 119043, 63090, 117014, 188483,
    51183, 131716, 124808, 81164, 87179, 117472, 126027, 130152, 126349, 136429, 188661, 130204,
    114883]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [81875, 74513, 28287, 28299, 92291, 81893, 94132, 49896, 27247, 58971, 25429, 35557, 47094,
    20191, 62, 35175, 32240, 74691, 39174, 82224, 45683, 75822, 48335, 92980, 51665, 28355, 27450,
    59053, 28445, 8237, 91136, 35145, 94173, 70402, 82784, 20352, 25838, 59264, 79839, 48040,
    51952, 94150, 76826, 59369, 190703, 25477, 184415, 686, 92785, 20257, 104435, 47981, 36465,
    47696, 28450, 81951, 92391, 80445, 191165, 92535, 92801, 76121, 91485, 25745, 104486, 76864,
    76890, 9731, 91167, 31703, 26051, 93055, 35256, 100622, 82272, 80531, 181846, 60230, 181863,
    70875, 33614, 185063, 108792, 60010, 45820, 47327, 47407, 92480, 52765, 25968, 95951, 93077,
    92827, 9281, 9133, 60322, 93068, 28941, 70512, 48733, 91312, 48466, 28801, 91201, 109553,
    181906, 93404, 47424, 77410, 10297, 60892, 92746, 191169, 80632, 181895, 108859, 91296, 46010,
    1982, 94198, 146719, 191188, 80833, 32928, 100499, 30183, 191204, 91454, 100586, 39587, 31801,
    82461, 189053, 191231, 75283, 129882, 86252, 47771, 190735, 191239, 10717, 10246, 191259,
    93120, 109538, 103310, 22604, 47791, 93714, 191275, 87276, 46144, 191285, 4091, 39869, 191306,
    191324, 85721, 135943, 11272, 102074, 91597, 191341, 30318, 136829, 93458, 75502, 92878,
    184513, 48922, 54918, 86496, 55039, 191358, 93500, 13285, 91679, 30456, 63823, 104787, 191367,
    109470, 54053, 63329, 191378, 108961, 122135, 108977, 191398, 191415, 33914, 104838, 62621,
    81135, 100977, 92774, 97628, 105433, 182224, 100703, 146564, 190637, 87179, 71649, 191431,
    95502, 32863, 63108, 92858, 80889, 63745, 191451, 62088, 108926, 191459, 86426, 86886, 91648,
    191480, 144672, 97302, 63300, 40672, 3997, 50996, 48993, 81080, 165537, 40899, 191493, 49038,
    46443, 82330, 30584, 93775, 49050, 27914, 33947, 63518, 46455, 86673, 11534, 82514, 76064,
    12774, 51044, 104956, 32426, 93832, 185211, 188410, 130622, 93160, 191517, 101075, 191525,
    73127, 82049, 105612, 105648, 109613, 92637, 191546, 189758, 87585, 191564, 109063, 49674,
    191574, 75651, 82531, 185547, 81309, 132375, 191588, 14589, 46541, 42112, 191603, 105931,
    191629, 191638, 191657, 191676, 98243, 64950, 191687, 191703, 157042, 109682, 191716, 191732,
    65319, 191749, 191774, 98582, 191783, 87859, 191805, 191823, 132803, 191832, 191840, 191871,
    184878, 65775, 93951, 94301, 88004, 81408, 191878, 31053, 191901, 88085, 191908, 191932,
    190124, 191947, 191956, 191978, 92645, 66067, 191995, 186789, 112934, 92903, 192015, 66454,
    192022, 192042, 6172, 42840, 192060, 92925, 92942, 192075, 192087, 192096, 186878, 125924,
    50396, 27080, 192115, 192140, 192156, 192166, 189408, 192181, 192192, 192214, 192228, 80095,
    192249, 148572, 192264, 192278, 192302, 167574, 167594, 157137, 192308, 192330, 192342,
    192367, 92962, 192372, 101917, 192398, 92216, 192407, 192427, 192446, 192461, 192472, 18850,
    192492, 192506, 192525, 190471, 185011, 101568, 190495, 156267, 192542, 192551, 192568,
    192580, 31647, 178842, 92277, 47572, 192607, 128180, 100202]
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 1, -2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [25232, 75790, 27258, 192618, 35522, 51689, 25577, 92701, 25585, 33440, 49464, 25504, 82204,
    20647, 27469, 192625, 108744, 51973, 39266, 81914, 27368, 39245, 28337, 91181, 75849, 181822,
    51637, 192641, 49548, 108578, 100271, 20349, 108766, 39479, 33468, 93304, 192664, 192680,
    51850, 8439, 27504, 192692, 28526, 8680, 60479, 115889, 96050, 93278, 45769, 192719, 77013,
    39633, 8542, 49500, 32782, 21354, 59772, 48062, 27740, 36490, 104469, 60220, 185083, 75900,
    9515, 10062, 100349, 21525, 96195, 52857, 26336, 46211, 91196, 107604, 192723, 96176, 92454,
    70675, 93373, 116049, 59750, 91501, 82859, 100434, 108598, 72394, 192742, 92843, 54669,
    192765, 93355, 47716, 49554, 70775, 52886, 50913, 52741, 76988, 48077, 48543, 192778, 33666,
    80495, 100291, 48110, 9483, 104622, 100462, 71786, 102053, 48621, 192789, 10925, 11048, 29048,
    104226, 192814, 109444, 48860, 116584, 100887, 55084, 22584, 105160, 182176, 27887, 107935,
    109478, 184611, 100994, 100704, 26283, 101034, 102197, 22142, 35625, 28729, 48461, 59882,
    192818, 60551, 109435, 11667, 120661, 50203, 53281, 85661, 61006, 131227, 116412, 91557,
    91571, 26231, 100562, 163846, 192833, 53794, 72077, 41315, 35714, 103224, 72755, 92607,
    185924, 13269, 105130, 192863, 192867, 105146, 192889, 93707, 36174, 40664, 111059, 105216,
    81009, 13905, 62455, 51183, 96564, 40834, 124477, 96613, 41447, 22798, 48191, 105397, 87083,
    184530, 192901, 63969, 152645, 55708, 41855, 159064, 94276, 192914, 109641, 109387, 109660,
    109171, 192941, 192952, 109516, 106213, 65407, 109233, 192962, 109257, 109274, 160106, 98902,
    184903, 101195, 192986, 193007, 193011, 193027, 193052, 193056, 193075, 193098, 177226,
    193110, 193126, 101287, 68908, 193140, 180016, 193163, 46843, 106941, 193182, 193199, 19738,
    193213, 193218, 69681, 45509, 100151]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [35090, 47074, 35585, 8303, 25248, 200, 51762, 92323, 100216, 32686, 35549, 228, 35852, 95817,
    52725, 420, 85185, 47285, 46188, 39813, 9344, 93424, 96806, 51877, 95832, 8561, 93382, 100725,
    48506, 52776, 45789, 84822, 9556, 104521, 9457, 100634, 49607, 96144, 11402, 62223, 3959,
    97337, 55332, 41498, 91742, 105880, 105944, 109147, 106075, 108305, 45048, 184838]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [47074, 25248, 8170, 35860, 25278, 25804, 193247, 176, 32686, 26376, 76719, 8561, 52725, 26517,
    95832, 47287, 48506, 46188, 9344, 9457, 53161, 147461, 54022, 185599, 100725, 76006, 85596,
    39809, 193262, 84822, 72403, 80591, 100634, 129896, 49607, 3959, 40769, 13395, 193279, 135503,
    172686, 42101, 106075, 182546, 108305, 190092, 193285, 193310, 193321, 79804, 45048, 183487]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [35090, 8303, 51766, 92323, 100216, 35860, 28381, 95817, 80479, 45791, 95832, 85185, 93382,
    47285, 77133, 60139, 39813, 93424, 51877, 51891, 45806, 52478, 52776, 84822, 104521, 92424,
    52564, 104507, 71741, 102884, 94225, 193335, 96511, 3959, 54022, 193344, 93504, 91742, 105880,
    105944, 106075, 6015, 68789, 183487, 80195]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [20199, 35860, 51762, 25804, 28381, 144412, 80479, 156693, 85185, 52478, 95832, 71074, 50130,
    9457, 93575, 96511, 112347, 193344, 59164, 85507, 76002, 81928, 92424, 120040, 128227, 71025,
    52564, 72403, 71741, 166608, 80591, 129896, 53370, 49607, 102884, 83677, 193371, 54022,
    105251, 63403, 131959, 97436, 93504, 62864, 91742, 42101, 105944, 106075, 193388, 193285,
    193399, 193416, 183487]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [75790, 27258, 25278, 69942, 20199, 35585, 35860, 51706, 35522, 25585, 8342, 82204, 49464,
    49500, 25443, 45769, 193429, 181822, 39266, 25804, 35229, 8439, 32367, 82859, 93278, 52478,
    76727, 8612, 59772, 52886, 28470, 25954, 48426, 33468, 27740, 50130, 71025, 60479, 10062,
    93355, 82941, 81928, 31828, 74595, 8680, 26336, 47345, 181878, 76988, 77013, 60695, 185083,
    54669, 118592, 96176, 1147, 49554, 48461, 71074, 27575, 39663, 80571, 80591, 102053, 29064,
    109444, 9515, 25690, 85598, 91196, 71786, 92843, 101760, 107935, 9245, 76002, 74890, 137223,
    185768, 192789, 50203, 129896, 29244, 51208, 91557, 49607, 29048, 26231, 184068, 46113,
    116584, 91462, 53794, 72755, 55084, 27887, 111059, 193344, 83770, 30565, 100994, 26283, 55708,
    22128, 80408, 35948, 1744, 77197, 10925, 120661, 26003, 193454, 61006, 193468, 11072, 94212,
    82293, 23189, 104696, 163846, 100819, 29764, 62156, 105071, 71556, 92607, 124391, 21957,
    193472, 93707, 40662, 81009, 56014, 129382, 51183, 13473, 193492, 193518, 21610, 188511,
    186126, 91683, 62665, 76315, 102453, 13587, 62864, 37748, 182362, 5168, 42101, 193535, 186391,
    193539, 193555, 193581, 193586, 193612, 94413, 103741, 101195, 88404, 193285, 193625, 193636,
    193052, 193399, 82388, 79804, 193655, 46843, 38585, 107197, 19738, 183487, 193667, 193213,
    69681, 128175, 150747]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [25248, 47074, 51689, 35549, 108744, 115889, 25577, 176, 27368, 173653, 51973, 130969, 49548,
    39245, 192692, 75900, 20647, 75849, 36490, 51637, 192641, 27504, 93304, 96050, 20349, 28337,
    32686, 100271, 46211, 108598, 60220, 9457, 9483, 36665, 107604, 26517, 25504, 192625, 33440,
    50736, 48543, 100462, 100634, 193692, 192891, 102197, 35625, 74817, 1460, 100607, 45789,
    48077, 75161, 48621, 147461, 11048, 116412, 100389, 13269, 13905, 13395, 62455, 40834, 96613,
    63403, 102113, 12489, 193710, 105397, 184530, 184611, 63969, 135503, 109233, 182544, 109257,
    193722, 98902, 193011, 193027, 193729, 193110, 183306, 100151]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [35090, 25248, 47074, 27273, 35156, 32230, 25351, 28381, 176, 173653, 115889, 27504, 1460,
    35549, 33440, 82766, 35899, 77145, 48077, 59852, 118296, 10665, 107587, 100562, 36367, 48506,
    60113, 74817, 9093, 45789, 80495, 60760, 131638, 77294, 78059, 40834, 12509, 93504, 109233,
    182544, 183306, 20050, 135283]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [28309, 192618, 35156, 51689, 92701, 51742, 130969, 91181, 192625, 20647, 115889, 51850, 192641,
    192664, 75849, 28526, 25577, 75900, 51973, 51637, 192680, 28381, 49548, 39479, 144412, 92454,
    96050, 20349, 91130, 25504, 28337, 51915, 46211, 36490, 128227, 39633, 59852, 59173, 82766,
    192723, 192719, 91501, 9093, 59882, 9483, 102884, 83677, 30401, 87329, 55620, 33440, 59156,
    100271, 32782, 35625, 74817, 116049, 1460, 104469, 48543, 85552, 11048, 193692, 131212, 53370,
    131227, 36838, 77477, 100389, 54651, 55894, 192833, 192867, 192891, 105251, 62455, 40834,
    63403, 131959, 102113, 193752, 184611, 93504, 100704, 29945, 63969, 91742, 188397, 193773,
    87799, 105944, 193027, 193098, 193791, 193416, 193140, 193800, 180016, 193178, 193199]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [69925, 28309, 35156, 69960, 51742, 70335, 130969, 35549, 28329, 75849, 59424, 59895, 76664,
    20564, 9762, 51915, 50736, 74644, 59173, 91501, 77145, 35236, 36665, 91130, 28381, 28337,
    59156, 9093, 100607, 123816, 59852, 20349, 70662, 60113, 48077, 60536, 77906, 36752, 77477,
    154941, 10665, 77294, 78059, 193811, 87329, 105251, 87103, 100704, 74812, 52929, 35899, 82430,
    131212, 36838, 86006, 193834, 55438, 151627, 77298, 62455, 193849, 63403, 63428, 131959,
    107995, 62795, 93504, 87799, 105903, 193856, 193876, 182544, 193894, 193914, 193922, 81521,
    193027, 66778, 78540, 43507, 193416, 95611, 193942, 193958, 135283]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [20102, 25232, 35522, 35860, 25585, 25504, 25577, 92701, 82204, 49464, 51742, 51766, 91181,
    39266, 120012, 81914, 144412, 85208, 75900, 45769, 51973, 39248, 28337, 74595, 49500, 75849,
    100271, 59164, 85185, 93304, 85229, 108578, 28526, 193977, 52478, 51850, 45806, 60479, 59772,
    51915, 70171, 59895, 20349, 192641, 92474, 9762, 32782, 93355, 92454, 48062, 52886, 192719,
    96050, 39515, 104469, 80479, 92424, 70590, 71025, 33468, 26336, 27740, 93004, 100434, 81928,
    74812, 85507, 21525, 52857, 50913, 85570, 48543, 59882, 91196, 60693, 71720, 166608, 93026,
    51924, 29411, 96176, 49554, 46211, 52776, 85481, 77013, 9649, 52235, 48110, 75974, 104547,
    91391, 100462, 71778, 92557, 86814, 53161, 53171, 93575, 51197, 92843, 91463, 80408, 47716,
    76101, 70675, 75996, 93373, 71074, 52741, 59638, 91501, 52537, 93424, 52260, 72392, 71741,
    60481, 85708, 48621, 29052, 192814, 48850, 94225, 53794, 93477, 96511, 105160, 54022, 151627,
    105251, 29945, 35625, 33971, 85449, 80495, 52564, 85552, 72403, 60821, 60551, 53275, 61006,
    53370, 131227, 94212, 101760, 91553, 91571, 74974, 46113, 86346, 93614, 163846, 55894, 132057,
    100832, 86463, 93634, 192833, 86493, 94241, 83677, 72755, 92607, 185924, 105146, 193371,
    21957, 93707, 105216, 81009, 62385, 87329, 56014, 62455, 96564, 124477, 131959, 62584, 193344,
    97436, 109478, 102154, 62632, 91683, 48191, 193752, 93504, 63969, 91742, 188397, 73082, 93867,
    93901, 64295, 101114, 93919, 87523, 87551, 64386, 23798, 94272, 172686, 143898, 87799, 51243,
    132522, 105944, 106031, 192952, 193388, 193996, 106391, 106501, 88111, 101195, 6015, 93977,
    94316, 93988, 193011, 93200, 194000, 51116, 193098, 194025, 193399, 187090, 194041, 193110,
    193416, 90404, 68904, 193163, 46843, 78899, 90727, 107197, 94120, 193218, 80195, 69695, 92676]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [35090, 192616, 27258, 92364, 8303, 33440, 108766, 192680, 20647, 28670, 48077, 93278, 51891,
    49548, 95817, 70335, 92406, 76988, 84822, 108598, 100216, 95832, 82768, 96195, 60139, 45791,
    104521, 104507, 185083, 100562, 27469, 27368, 108775, 39479, 192723, 93382, 21354, 50893,
    39813, 33666, 100291, 53659, 26231, 194056, 172490, 105130, 27887, 40834, 111158, 100994,
    55708, 82097, 109660, 106075, 194071, 109516, 106213, 23965, 109274, 106883, 193213]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [69916, 192618, 76664, 33440, 32314, 168677, 192680, 20647, 49548, 93011, 82242, 185083, 93278,
    48377, 116049, 80591, 92514, 70267, 70124, 8680, 21354, 85463, 76988, 9483, 77197, 27887,
    111059, 26283, 27368, 192723, 25690, 48461, 52933, 33666, 169505, 92567, 29603, 26231, 100562,
    95347, 54780, 71556, 93146, 30401, 48128, 100994, 87103, 62864, 29992, 124862, 55708, 30858,
    106075, 106213, 193800, 193213, 91061]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [8087]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [51549, 20142, 35156, 69958, 76664, 70335, 70040, 32314, 35847, 51891, 32365, 28539, 92311,
    70124, 59186, 168677, 77038, 76153, 59011, 93278, 48377, 36595, 85463, 60139, 70998, 85106,
    70267, 93011, 52734, 111059, 70662, 76018, 52347, 9351, 59852, 80571, 93545, 60760, 80591,
    92514, 77459, 92567, 85728, 29236, 41276, 54780, 194093, 87103, 63538, 55484, 62864, 82097,
    73283, 78883, 91061]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [20102, 69916, 27331, 35585, 69958, 35156, 35860, 25585, 25504, 75796, 51706, 25577, 32314,
    92701, 82204, 76664, 70335, 48377, 28337, 85208, 75900, 74595, 75849, 168677, 144412, 59164,
    49500, 51915, 8435, 93011, 80378, 28526, 92381, 85185, 52478, 51742, 93355, 59895, 91130,
    25954, 39515, 20349, 93278, 70267, 70124, 25443, 70662, 1147, 36665, 60695, 59173, 8680,
    52886, 59638, 71025, 52235, 59852, 51924, 74812, 76018, 27740, 93004, 82941, 81928, 9649,
    80571, 71720, 60536, 93026, 80591, 46078, 49464, 80408, 49554, 70827, 52347, 85463, 104469,
    76988, 77145, 77013, 91196, 80548, 91391, 60481, 185834, 77197, 111059, 35625, 85507, 71074,
    52929, 1339, 91331, 47345, 131118, 91501, 70998, 137223, 71786, 86814, 53161, 49607, 29064,
    91462, 124391, 86956, 87329, 30565, 29945, 55538, 61841, 22142, 47716, 70675, 75996, 85708,
    92843, 26003, 146015, 85661, 77459, 85728, 92756, 29236, 54377, 29603, 91571, 86267, 194097,
    55894, 107833, 48128, 93699, 27903, 81009, 87029, 56014, 151627, 105251, 193492, 91683, 62665,
    48183, 193752, 93504, 87103, 62864, 91742, 63656, 188397, 73082, 124862, 186159, 64295, 87523,
    64386, 193773, 194124, 87799, 84072, 81324, 193539, 193388, 76376, 73469, 88111, 88404, 42706,
    94316, 66525, 82560, 84327, 81521, 193636, 193027, 82388, 58084, 79804, 95611, 194141, 78883,
    78899, 92252, 69735, 91061]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [74557, 70040, 75790, 35522, 25278, 51766, 59772, 48426, 79674, 45769, 39248, 92454, 100434,
    185083, 91181, 70171, 51850, 33468, 75061, 192719, 48543, 104547, 92557, 53794, 55084, 30508,
    96546, 55708, 76101, 27575, 50130, 61248, 26231, 100389, 71556, 72755, 30368, 124477, 5168,
    105944, 106031, 101195, 6015, 193800, 46843, 193667]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [69925, 74557, 75790, 70040, 69942, 25278, 76740, 35549, 79674, 20564, 48426, 35236, 45769,
    82430, 76727, 33468, 49534, 92712, 60317, 28470, 74644, 82216, 75061, 9093, 194153, 55084,
    340, 27575, 50130, 82489, 61248, 91615, 86006, 77294, 71556, 37515, 30508, 55343, 124555,
    72350, 37748, 55708, 87565, 193856, 49693, 90312, 46843, 193667, 135283]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [74557, 51549, 20142, 70040, 35522, 85106, 69942, 51766, 92311, 39248, 59011, 51654, 76740,
    59186, 85229, 92454, 70171, 77038, 76153, 60317, 91181, 45769, 51850, 59772, 75061, 52734,
    85570, 48543, 53794, 30508, 72350, 33468, 76101, 70930, 59713, 27575, 93545, 60760, 92557,
    48621, 61248, 94212, 41276, 93614, 91615, 86008, 72755, 194093, 87551, 49693, 65970, 101195,
    194172, 90312, 46843, 91050]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [69925, 74557, 75790, 70040, 69942, 25278, 76740, 48426, 59011, 51654, 28470, 59186, 92454,
    70171, 59739, 92712, 85570, 76153, 60317, 74644, 51850, 82216, 49534, 75061, 194153, 72350,
    340, 60113, 70930, 59713, 50130, 60055, 75161, 61248, 23189, 91615, 86008, 77294, 71556,
    37515, 129800, 61814, 92894, 34505, 64602, 193856, 49693, 65970, 81496, 90312, 163085, 20074]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [25278, 28299, 75790, 69925, 35156, 32230, 69942, 32248, 69960, 33417, 32294, 35585, 32260,
    35549, 340, 25477, 51742, 75867, 185599, 27442, 20552, 184942, 49452, 20283, 25547, 47584,
    25788, 25804, 28329, 76932, 48486, 79854, 8435, 26035, 76727, 79674, 82270, 25443, 49487,
    59247, 108573, 25555, 49490, 79839, 120416, 20803, 70049, 74595, 95176, 189005, 460, 26018,
    95121, 8412, 70662, 1147, 91326, 47438, 25954, 35948, 35899, 82430, 50130, 25968, 85598,
    82216, 33515, 8732, 28527, 33297, 20733, 71090, 76018, 59301, 20564, 85154, 100251, 8669,
    80385, 85320, 74753, 92785, 60010, 21161, 108796, 47981, 32797, 28618, 74871, 59852, 136218,
    71074, 194181, 116112, 77382, 189845, 190767, 131049, 194196, 79964, 38869, 52347, 75073,
    76988, 85606, 60258, 36531, 92391, 76121, 60113, 48077, 82941, 9606, 194211, 77145, 82245,
    47222, 101692, 27404, 136299, 13015, 129896, 77477, 136657, 72613, 189929, 54669, 59617,
    77853, 60748, 1982, 194231, 21758, 77906, 71817, 75276, 158151, 85796, 131212, 156909, 77221,
    136251, 26589, 26594, 75348, 181694, 130562, 61473, 61507, 46078, 29603, 40583, 188444, 49986,
    75197, 60760, 10297, 60538, 189268, 137221, 77877, 102778, 181906, 82489, 75233, 26013,
    130405, 86208, 74933, 61079, 30082, 75360, 46302, 79901, 30132, 194244, 23189, 185097, 48019,
    74974, 38832, 77294, 72720, 188483, 87232, 194261, 63239, 2730, 117257, 12340, 129022, 4993,
    77707, 21608, 81105, 78228, 62665, 62713, 80005, 33945, 62825, 124824, 112679, 87179, 83937,
    32475, 131145, 75161, 77410, 60547, 29481, 60934, 60952, 131302, 80867, 82441, 129106, 28996,
    77521, 37283, 91557, 77279, 131599, 45873, 86272, 184171, 100586, 128431, 138576, 194277,
    194294, 62156, 30314, 62223, 78059, 86530, 124103, 92607, 122117, 122610, 83693, 63262, 37515,
    63819, 124391, 53959, 12270, 29872, 183749, 46148, 193811, 191287, 194311, 124756, 78148,
    194320, 51183, 193849, 107944, 72839, 62540, 77675, 36018, 194343, 63428, 131959, 175555,
    83771, 152431, 186067, 194363, 62646, 77334, 62681, 30565, 46418, 136361, 30586, 63504,
    194380, 61805, 55519, 41127, 87111, 136285, 194396, 54180, 63027, 83129, 189730, 194405,
    135864, 29215, 129866, 80603, 80614, 10743, 86365, 93105, 85981, 11350, 118741, 80683, 185858,
    83609, 30341, 2650, 32070, 72813, 29391, 189963, 22628, 129800, 81009, 55390, 194420, 51385,
    107935, 63348, 40942, 37675, 63493, 47687, 76336, 49115, 41157, 77406, 87200, 194437, 185167,
    194450, 63800, 30508, 109470, 175374, 194469, 87610, 186265, 75645, 30786, 103642, 64518,
    75651, 81268, 194487, 142604, 194499, 185547, 190654, 30922, 194520, 194534, 64648, 132383,
    194555, 46541, 42112, 186361, 194566, 81356, 193555, 33051, 194584, 194601, 194620, 30942,
    194637, 194642, 98492, 125391, 169882, 23998, 194668, 103682, 194678, 76366, 194700, 194706,
    94301, 143942, 46589, 125399, 73393, 81408, 94811, 76376, 133077, 31038, 191904, 190124,
    172850, 191982, 143705, 66067, 194727, 190799, 194740, 194756, 194781, 194799, 194804, 136862,
    194829, 15587, 194835, 136368, 125726, 194849, 194876, 194880, 194900, 133318, 194922, 192096,
    125846, 194934, 84353, 125932, 194945, 66542, 194968, 81521, 191025, 136871, 15834, 193052,
    194987, 195002, 15916, 78540, 195009, 195024, 66816, 195055, 195065, 195072, 195096, 195108,
    133593, 193416, 195132, 38025, 195143, 94002, 195167, 195178, 67032, 195189, 195213, 88705]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [94062, 195228, 88720, 93228, 195235, 78578, 133749, 81579, 78617, 195250, 126357, 195264,
    195293, 78646, 195308, 195313, 195341, 133847, 195346, 80117, 188661, 190171, 133896, 195369,
    89046, 67535, 126555, 195381, 183875, 195402, 195418, 195431, 136691, 195453, 195468, 195487,
    119936, 195501, 80142, 76497, 195517, 188711, 195523, 129574, 195548, 95084, 195558, 195571,
    182948, 195586, 134284, 195610, 48193, 195627, 47884, 183057, 134377, 89871, 195643, 195659,
    78742, 78762, 195669, 195693, 195708, 195714, 195736, 129762, 195745, 195764, 195789, 195801,
    190268, 195819, 195824, 195855, 195868, 24777, 121197, 31354, 121942, 136924, 127196, 195885,
    195896, 120165, 195909, 33140, 82388, 134814, 127321, 195933, 195937, 90342, 195963, 195974,
    68657, 134820, 90471, 101917, 18268, 99156, 18318, 68757, 127370, 68846, 195999, 196005,
    185286, 104409, 95611, 188072, 68941, 99373, 196019, 175129, 190388, 127585, 190672, 167104,
    192451, 188104, 196047, 196058, 78923, 78935, 196066, 80181, 69207, 196081, 38587, 81736,
    196101, 184318, 196119, 79028, 79052, 79068, 196138, 196144, 196175, 196183, 196193, 196218,
    19397, 196233, 46937, 35049, 196250, 196258, 91016, 193667, 75759, 128048, 196284, 19824,
    74465, 118094, 165380, 128151, 196299, 178842, 196319, 47041, 81869, 39137, 163104, 58897,
    135283]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [81875, 27247, 81893, 20199, 27273, 35860, 35557, 25351, 25429, 28287, 82224, 32661, 28381,
    93278, 79296, 104140, 82204, 28470, 51665, 32751, 36451, 141157, 59133, 185612, 70335, 49464,
    79606, 79244, 25838, 74644, 25410, 59357, 9093, 76826, 650, 28596, 8612, 82461, 185620, 92825,
    59684, 93339, 196335, 32717, 82766, 32367, 104435, 100377, 50736, 8680, 59369, 85232, 74817,
    196348, 93068, 48426, 32698, 9025, 49554, 33208, 123816, 60055, 52222, 80408, 190703, 47407,
    59639, 52765, 45983, 39663, 50203, 196364, 9245, 70696, 85422, 85632, 92843, 128342, 80820,
    60695, 91391, 80591, 189053, 22996, 10385, 118296, 119000, 71922, 45867, 10246, 182044, 74812,
    80571, 185704, 94198, 3215, 190704, 76196, 29492, 53138, 40036, 196372, 196394, 123947, 77973,
    45840, 49607, 26684, 166672, 10665, 72685, 120027, 54606, 146266, 46113, 41315, 63181, 188342,
    186058, 62277, 144672, 189833, 77580, 41761, 47518, 188359, 63892, 13929, 158449, 62864,
    182347, 185211, 71649, 22128, 94595, 168369, 74890, 32498, 131162, 185725, 21852, 196405,
    29064, 109452, 35992, 36957, 136994, 86426, 105071, 78033, 48922, 105095, 80696, 91648, 93707,
    46321, 111059, 27903, 40747, 63337, 48993, 13473, 123467, 186126, 12509, 92774, 82330, 13553,
    11532, 72278, 81156, 13587, 117434, 12819, 118635, 49129, 93832, 29984, 13758, 188410, 87585,
    125181, 64467, 196429, 169805, 14425, 64614, 14528, 196440, 186405, 196462, 196465, 196483,
    105997, 106144, 196503, 196519, 98582, 65409, 78440, 196529, 196559, 182542, 182544, 182566,
    196575, 184878, 65775, 190098, 196589, 190130, 133126, 15336, 196593, 140043, 196612, 56455,
    196634, 196648, 186878, 196657, 186982, 15871, 80095, 187044, 196685, 187066, 43507, 192310,
    192342, 66934, 187165, 196696, 82589, 196714, 88875, 32654, 196735, 189457, 196748, 129217,
    174430, 196765, 196781, 196798, 162489, 196805, 78945, 115291, 134963, 196826, 90811, 196837,
    196856, 74351, 196864, 190495, 183487, 185037, 190499, 47572, 183613, 190531, 128175, 128180,
    69865]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [35090, 35175, 92291, 47094, 20164, 20191, 74513, 25585, 48335, 45769, 45683, 48040, 35663,
    92980, 118177, 81928, 27258, 109914, 47696, 91136, 35145, 33545, 9341, 33614, 95890, 124586,
    176, 181806, 36465, 47345, 92480, 28941, 124169, 3244, 111243, 104696, 100562, 4030, 9515,
    52478, 21127, 25745, 181982, 102061, 30183, 101760, 180928, 189937, 181895, 13285, 103310,
    13301, 104797, 63316, 87343, 62795, 182362, 4716, 125234, 14688, 30957, 92645, 125554, 183306,
    196888, 19742, 50730]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [36307,35090,2]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [92291, 74513, 35175, 74557, 20191, 94132, 28309, 58971, 47094, 39174, 27258, 62, 51706, 25585,
    51915, 45683, 36639, 48040, 130372, 91130, 48335, 76740, 59471, 109914, 81928, 59895, 28355,
    28445, 47696, 92480, 39515, 35145, 94150, 45820, 52886, 25506, 28337, 39266, 36465, 70875,
    71025, 196903, 60245, 28941, 76664, 35256, 93404, 75061, 91485, 25745, 33614, 194153, 192789,
    75283, 61248, 36752, 191306, 191259, 104696, 131676, 183787, 158494, 196919, 47327, 52478,
    48461, 47345, 70512, 167169, 72561, 129882, 61006, 135361, 86192, 196934, 181895, 91454,
    63213, 13285, 63322, 87343, 40899, 107995, 62795, 93504, 74990, 37748, 79740, 30642, 81309,
    193876, 49693, 193894, 73469, 92645, 192140, 196947]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [74557, 25466, 74536, 62, 25585, 76655, 39174, 51915, 35663, 36639, 70091, 76740, 130372, 33545,
    48040, 47196, 60426, 45683, 81928, 120443, 196969, 84801, 109914, 59895, 28445, 32327, 35229,
    94150, 85300, 28563, 76664, 50809, 45820, 74794, 79633, 35256, 21127, 49534, 75061, 59613,
    76756, 28941, 196987, 61248, 196995, 91130, 196919, 59994, 39587, 52478, 38893, 91485, 9195,
    76924, 197016, 86126, 197028, 194153, 197051, 75283, 135361, 197063, 29536, 186019, 39004,
    91454, 100562, 61626, 141438, 49651, 79740, 183787, 158494, 59709, 74861, 70827, 70711, 25745,
    82467, 124009, 102061, 75231, 197079, 72561, 72584, 61006, 135943, 60610, 36838, 71836, 10173,
    197095, 112241, 13802, 29361, 29819, 63213, 63289, 87029, 26852, 87343, 131676, 13470, 197112,
    40899, 175749, 37711, 61814, 74990, 77752, 63656, 182252, 78345, 81309, 197121, 186433,
    197140, 49693, 193894, 139897, 130077, 196947, 197154, 81564, 133786, 197182, 67369, 31447,
    78859, 69021, 183306, 188175, 90763, 197193, 24931, 50730, 79150]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [2, 36307, 32216, 8137, 20164, 20217, 20199, 25429, 27273, 48298, 59067, 27258, 58971, 25351,
    50809, 80408, 33545, 32751, 104140, 69979, 28381, 25838, 59164, 74644, 25410, 185612, 82204,
    76664, 32401, 9763, 197203, 32367, 130372, 39326, 33477, 60395, 79682, 76740, 650, 130391,
    70020, 79633, 35883, 21216, 9093, 76680, 51915, 129307, 82461, 60055, 32698, 35663, 79606,
    28478, 129815, 52039, 60376, 120633, 32327, 129126, 39396, 59745, 76756, 22996, 40513, 59994,
    21127, 59684, 25759, 10921, 197051, 61248, 135361, 26529, 11092, 61416, 185662, 74817, 59709,
    77935, 50203, 72561, 197063, 71836, 77973, 48755, 75430, 63736, 71145, 48160, 40831, 13470,
    5021, 12499, 30555, 26918, 32550, 74990, 188410, 75061, 26076, 59613, 9195, 77070, 129876,
    10425, 94612, 71327, 23318, 129918, 63090, 94666, 136994, 111430, 138612, 37402, 189256,
    197229, 120552, 29361, 72085, 91648, 62277, 189833, 46321, 78096, 47518, 124935, 40747, 87343,
    13929, 36010, 50251, 78211, 131716, 13473, 130516, 79719, 72278, 81156, 63538, 12789, 55485,
    77752, 118635, 77768, 71613, 73028, 197232, 78269, 129468, 12853, 30604, 49651, 55584, 182347,
    63656, 77805, 117472, 56194, 137037, 197252, 197265, 176666, 191012, 130077, 130090, 196947,
    43507, 197287, 197301, 196696, 81564, 82589, 73672, 133786, 32654, 197312, 174430, 135622,
    197329, 197345, 197367, 84504, 95039, 130844, 134128, 134145, 79535, 57395, 140920, 187678,
    197388, 119536, 197407, 78769, 122925, 17421, 136539, 134608, 127156, 188816, 79791, 197421,
    136735, 115009, 197427, 31399]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [35860, 58930, 27386, 28287, 25603, 28360, 50736, 20234, 32451, 45758, 59133, 197450, 28445,
    8822, 28715, 115989, 92442, 28393, 76826, 74812, 197470, 39879, 47243, 28485, 33520, 59540,
    60433, 116042, 11666, 129849, 172478, 40796, 29074, 8461, 53138, 85632, 92843, 130336, 40036,
    196372, 123947, 22397, 95502, 136775, 124277, 103162, 185810, 131676, 48993, 92774, 34373,
    37151, 93832, 41610, 56152, 31079, 187044, 196685, 197474, 43607, 197502, 133794, 118829,
    133914, 197519, 197534, 187472, 126913, 190917, 127200]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [74557, 58930, 8099, 8170, 115817, 59133, 25339, 20493, 28287, 25367, 28360, 28393, 25603,
    59473, 115989, 32451, 28485, 9025, 121664, 9994, 28445, 79320, 76824, 136582, 29447, 20309,
    9945, 9168, 76967, 33260, 39879, 116413, 129849, 22702, 61814, 27386, 29074, 59810, 70753,
    11666, 92842, 136229, 123947, 83542, 136596, 121724, 22397, 95502, 124277, 185810, 131938,
    13443, 124495, 136343, 112441, 34381, 41610, 136397, 187044, 133794, 133914, 126913, 136553,
    134668, 130268]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [35860, 74557, 58930, 62, 59133, 197450, 45758, 79939, 8822, 59473, 8461, 9025, 136654, 121664,
    74812, 60433, 197470, 47243, 32717, 76824, 59540, 39587, 49534, 76967, 9019, 74750, 9589,
    197079, 21852, 85784, 110661, 110518, 172478, 61814, 70420, 59810, 70753, 52478, 70493, 92843,
    136229, 135943, 36838, 121724, 136775, 103162, 78041, 48685, 197112, 112612, 37151, 49129,
    88188, 88222, 197542, 88628, 187044, 197154, 197182, 133914, 197519, 187472, 190917, 7800]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [74557, 58930, 8118, 8170, 62, 59019, 27386, 59030, 25367, 28360, 76948, 8822, 9994, 79939,
    79320, 9025, 136654, 121664, 59473, 8461, 74812, 70493, 28485, 76824, 39587, 76967, 9019,
    33260, 197556, 77459, 129849, 22702, 61814, 59540, 59810, 70753, 11666, 136229, 61952, 121724,
    22397, 136775, 72695, 103162, 77587, 168404, 112441, 93532, 197583, 133794, 67837, 136715,
    190917, 197587, 134668]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [81875, 81893, 74557, 62, 35860, 25466, 58971, 76655, 25429, 28287, 82224, 45683, 25577, 25585,
    76740, 32865, 51665, 49464, 82204, 39174, 51654, 93278, 28445, 25506, 76664, 28381, 91130,
    70267, 36451, 70091, 51915, 70335, 36639, 74644, 48040, 59117, 76824, 196969, 47196, 154500,
    130372, 79606, 8680, 39496, 28596, 80445, 60426, 59471, 36465, 70753, 81928, 71025, 28337,
    35229, 85300, 59369, 35256, 49534, 75061, 82453, 77157, 59895, 60055, 60317, 74812, 39587,
    45820, 49554, 52929, 76864, 60245, 28645, 59518, 47407, 91331, 52765, 120631, 31828, 80408,
    9025, 70875, 52478, 93404, 91485, 70722, 76924, 91196, 93068, 70512, 82467, 92801, 74861,
    76002, 82272, 28941, 80548, 146719, 61232, 197028, 74918, 91263, 92843, 197079, 61248, 77459,
    196995, 10384, 80632, 91454, 22142, 70827, 25745, 59966, 80820, 80571, 91526, 46010, 60481,
    94198, 80591, 86134, 76196, 86810, 194153, 91278, 72561, 75283, 60610, 54377, 71832, 49607,
    116501, 82015, 61626, 78041, 188342, 104780, 80717, 80727, 72825, 136814, 93714, 77570,
    188359, 26852, 87343, 55438, 193518, 100977, 26966, 197604, 124555, 100703, 76064, 12819,
    141438, 49651, 79740, 197619, 182347, 49129, 183787, 158494, 55667, 71663, 59709, 60693, 3215,
    185725, 61006, 86192, 36838, 36776, 26684, 29064, 33758, 146266, 46113, 62059, 81970, 185150,
    86426, 72085, 63213, 91648, 12226, 63289, 197641, 143159, 82307, 48685, 111059, 185810, 87029,
    197660, 63337, 63892, 131676, 136258, 61662, 13470, 4241, 50290, 136839, 97436, 40899, 188509,
    30559, 92774, 124789, 62729, 86646, 49050, 80789, 62795, 175749, 197669, 82514, 81156, 61814,
    62864, 41572, 185211, 197695, 82531, 64614, 81309, 197703, 188580, 197715, 193876, 197731,
    193586, 176476, 197747, 184878, 65775, 49693, 193894, 73469, 197762, 197779, 186878, 125954,
    66716, 186982, 143970, 197797, 196947, 80095, 187044, 177060, 148572, 192308, 192338, 197816,
    197154, 197837, 67057, 81564, 82589, 196714, 67226, 82607, 92152, 189471, 174430, 92962,
    188836, 197846, 197864, 79804, 58440, 78883, 78945, 197193, 81761, 197875, 197894, 197904,
    197931, 79114, 163085]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [74513, 20102, 35175, 20191, 20199, 35557, 94132, 74536, 27247, 75796, 28355, 69998, 51924,
    28470, 47094, 141157, 650, 92535, 25838, 94150, 35145, 51706, 52886, 48426, 59424, 47327,
    9093, 196987, 74714, 74794, 47696, 59638, 80531, 76890, 196903, 77197, 50203, 56014, 61841,
    33192, 77361, 9245, 52527, 39663, 189053, 75231, 94212, 10246, 91615, 86006, 54938, 75509,
    93707, 151627, 13473, 191415, 29945, 117434, 55538, 87157, 93832, 30642, 56081, 188410,
    193539, 98582, 56455, 192140, 193027, 43507, 90312, 196805]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [74513, 20102, 58940, 27273, 20199, 25351, 75796, 35557, 32661, 39156, 59019, 8257, 82180,
    28470, 141157, 74536, 79296, 650, 59613, 79244, 59135, 25838, 185612, 109914, 32698, 25410,
    28563, 59810, 59684, 196335, 48426, 74794, 74817, 33208, 197203, 50203, 135361, 54323, 182044,
    37475, 36010, 21216, 9245, 59941, 74890, 189053, 75231, 45867, 29658, 108609, 100562, 29361,
    75530, 197940, 93707, 78096, 37711, 74990, 64467, 196462, 64869, 197121, 197140, 65970,
    196612, 56455, 197962, 88628, 129217, 67369, 31455, 78859, 183306, 196805, 79150]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [74513, 20102, 69916, 20191, 35175, 25232, 35557, 58949, 74536, 39156, 75796, 28355, 27247,
    8257, 69998, 70040, 51924, 28470, 75849, 85570, 47094, 20349, 59186, 94150, 650, 59810, 59019,
    35145, 60438, 48426, 32698, 59432, 91501, 9093, 35625, 52886, 59739, 59638, 80531, 76890,
    75178, 180471, 56014, 55538, 61841, 74714, 8804, 59454, 33192, 47327, 76101, 59684, 52527,
    59941, 71720, 75231, 77197, 138679, 80756, 191415, 63522, 37711, 29945, 56081, 193539, 65970,
    82149, 81496, 82560, 192140, 90312, 74491]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [74513, 20102, 58940, 25232, 39156, 75796, 74536, 58949, 28355, 35529, 82180, 59019, 8257,
    141157, 69979, 51924, 8829, 59492, 59810, 79310, 59186, 52634, 75103, 35904, 70191, 20490,
    59836, 59613, 60438, 32698, 79244, 59411, 59432, 74794, 59684, 74714, 145219, 59454, 28563,
    21215, 76101, 74817, 80531, 79868, 72668, 77587, 61841, 59135, 33192, 21216, 52389, 59638,
    33208, 76891, 59941, 71720, 60508, 74890, 77435, 110661, 82293, 29658, 41276, 62041, 63188,
    80985, 78096, 97345, 77298, 63522, 37711, 29945, 37151, 91793, 64467, 65970, 82351, 82149,
    78551, 197978, 78859, 58611, 74491, 79150]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [25232, 74557, 39156, 32216, 74536, 62, 27258, 27273, 25351, 58971, 59019, 48298, 25466, 82180,
    69979, 28381, 32661, 59067, 25585, 59089, 76664, 76655, 39174, 45683, 168029, 197994, 59087,
    79244, 38855, 8257, 74644, 35529, 70191, 76740, 79296, 32698, 25506, 51915, 198006, 70267,
    435, 93278, 80408, 36557, 70753, 59164, 168079, 70335, 76824, 79606, 36639, 70420, 59471,
    33184, 59613, 76756, 35883, 9148, 79939, 36451, 8680, 130988, 59454, 39326, 129307, 59369,
    52478, 60426, 74794, 198016, 59540, 59473, 39396, 59810, 74750, 79359, 79868, 137041, 28339,
    25666, 52039, 74812, 59684, 168337, 9195, 28771, 71025, 45820, 47407, 60376, 75061, 59895,
    60055, 130391, 9595, 28917, 60317, 76802, 59966, 52285, 77107, 184415, 21216, 52389, 74861,
    59745, 59739, 38893, 76967, 76855, 33208, 9555, 60395, 79682, 144439, 36725, 136229, 197079,
    61248, 77459, 110617, 59518, 59998, 74817, 36649, 76948, 76891, 77157, 70493, 76924, 60522,
    92843, 198040, 77215, 79698, 72561, 60610, 198055, 110661, 61070, 152156, 75399, 26760, 26852,
    180471, 13929, 36010, 62572, 124789, 61814, 74990, 129468, 71649, 39587, 49534, 9093, 9019,
    59941, 80571, 60693, 77435, 197028, 77897, 36776, 54377, 71836, 77973, 61952, 61405, 61416,
    77501, 53010, 61461, 80504, 71922, 45840, 136763, 49607, 78006, 29680, 71145, 138612, 54862,
    13181, 29361, 63787, 37475, 189833, 77570, 77587, 77627, 54088, 78195, 197112, 97436, 83260,
    112441, 80018, 37711, 77740, 12819, 77752, 71613, 73028, 63607, 49651, 75008, 76840, 59709,
    60682, 61161, 61873, 198074, 74890, 194153, 77950, 77056, 61006, 95223, 198088, 197063, 36838,
    61379, 71327, 198100, 63087, 107545, 29066, 185781, 75430, 63736, 75449, 136775, 180459,
    63104, 37402, 136829, 75502, 78041, 75530, 72085, 104780, 63213, 78067, 63291, 93707, 136814,
    46321, 78096, 87287, 124935, 87343, 22702, 13470, 4241, 79918, 136839, 12499, 30555, 77324,
    62729, 26966, 72278, 81156, 112612, 22856, 77768, 78249, 78269, 63637, 63984, 37151, 73057,
    63726, 132258, 197695, 64467, 78345, 78360, 196462, 198118, 78430, 198128, 197140, 73321,
    198151, 65775, 198161, 65888, 65970, 125515, 78494, 88151, 80072, 88222, 135520, 117472,
    197542, 198190, 198194, 66375, 78502, 176666, 198220, 198237, 186864, 133480, 198248, 88628,
    78551, 66837, 80104, 198257, 126105, 198277, 197301, 66932, 66983, 197154, 197837, 67057,
    81564, 198301, 73672, 113494, 130164, 198307, 197329, 182705, 67600, 164816, 67670, 130844,
    67808, 75725, 67837, 79535, 57403, 198321, 136715, 198339, 198352, 78769, 198379, 188830,
    79791, 115009, 31455, 78859, 45036, 78883, 78945, 178369, 79114, 198386, 69753, 79122, 79150]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [81875, 36307, 8137, 8118, 28287, 58940, 20199, 59133, 28478, 59117, 25429, 59030, 25410, 74630,
    196335, 82224, 70020, 104140, 35229, 650, 197203, 185612, 38747, 50203, 10173, 45867, 79740,
    79633, 59492, 9245, 49554, 35256, 22996, 21852, 75283, 166552, 186019, 46113, 11948, 136994,
    4224, 79719, 152550, 62880, 55536, 182347, 77805, 55667, 22142, 136889, 196765, 196805, 45209,
    183391, 198409]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [36307, 8118, 8137, 58930, 38704, 79196, 59030, 74619, 76680, 28478, 25429, 25410, 33441, 20217,
    70020, 82224, 82204, 79320, 74630, 197203, 40513, 25367, 650, 198422, 76998, 36698, 59972,
    79289, 79633, 121664, 79620, 71059, 38917, 50203, 152550, 55536, 32327, 185612, 59651, 120633,
    32401, 71047, 22996, 198433, 11771, 53460, 131322, 10173, 136994, 189256, 137022, 197229,
    124411, 4224, 26918, 121786, 79719, 175402, 62880, 79480, 12853, 30604, 182347, 77805, 22142,
    136889, 89078, 122925, 134902, 79813, 128968]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [81875, 36307, 8118, 20102, 28287, 59002, 58940, 32865, 25429, 59030, 70020, 51654, 74630,
    82204, 28445, 82224, 76680, 59117, 59135, 28645, 25410, 93404, 52527, 76998, 72668, 10173,
    45867, 79740, 81951, 35229, 59492, 70875, 49554, 35256, 60438, 60323, 59972, 75283, 79876,
    46113, 61624, 4224, 63522, 80036, 182347, 55667, 133299, 136889, 197978, 80095, 197816, 79804,
    45209]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [36307, 8118, 8137, 79158, 58940, 59002, 51564, 59135, 76680, 59030, 74619, 79196, 59117, 33441,
    74630, 419, 79207, 70020, 51654, 79620, 40513, 79633, 36698, 79289, 25367, 79592, 52815,
    71059, 77816, 76998, 137061, 38917, 11113, 137079, 72668, 62481, 32327, 79328, 52527, 120633,
    71047, 198433, 75283, 137088, 30202, 10173, 46113, 4224, 61732, 79719, 80036, 62880, 74996,
    79478, 55536, 55604, 79758, 77805, 55667, 37875, 136889, 79762, 79804, 45209, 79813]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R00.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,7,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,5,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,7,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,5,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,3,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,3,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,1,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,3,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,1,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,1,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,7,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,5,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,7,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,5,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,3,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,3,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,1,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,3,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,1,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,1,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,-1,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,-3,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,-1,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,-3,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-1,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,-5,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,-7,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,-5,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,-7,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-3,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-1,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-3,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-1,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-3,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-1,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-5,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-7,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-5,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-7,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-3,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,7,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,5,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,7,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,5,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,3,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,3,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,1,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,3,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,1,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,1,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,7,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,5,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,7,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,5,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,3,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,3,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,1,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,3,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,1,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,1,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-1,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-3,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-1,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-3,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-1,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-5,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-7,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-5,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-7,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-3,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,-1,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,-3,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,-1,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,-3,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-1,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,-5,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,-7,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,-5,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,-7,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-3,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (0,1,3) (0,0,-1) (1,1,0) R00.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (0,1,3) (0,0,-1) (1,1,0) R00.union 0 :=
  done0

end Sun273568.Quad.Geo3.R00.NegZ
