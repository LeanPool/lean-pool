/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R00Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R00.NegZ
/-- Packed bitset 0 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask0 : Nat := sunMask% [
  "ffffff7ff333eeff637f7f33fe63f3ee626b6eea236fe2276ee3236e62636f622bfe72236e72237f7bb3ef",
  "eaab6ff2f3ffffffff73b36f626b6e6323ffffff6f6323eff6676f7723ff66f3ef62636feff36f63277f6a",
  "23ff62f37f733fff722fffffff7f73f3efeaab7ff3f3ffffff7f73f36fe26b6f6f23fffffff66e23f6fa63",
  "ff7b23f66afff66a63f6fa23f6fa27f66a23f66a67f77b33f67f2bfffbbbffffffffeaabf6faf3fffffff7",
  "7b3ff67a6bf66b33ffffff6f7ff3ffffff7773f3feffffeefaebe6fb237773376e72637f7373677323f772",
  "23f6f2237773b3effafb77fff3ffffff7f7777ffffff667363fffffff6662bg13/eeafbff7f7b6fef2b666",
  "22f66666f66636fe762fbf6722b66722ffff3bbefeaef66fbfbffffff77737b6e626b66633bfffffffefaa",
  "bf6f663f77323f773f3f66f63f6e223f6623ff66323f76263f76ff3f6f2f3f6722ffffbbbfffaabf6f2f3f",
  "ffffff77f33feeafbg12/66faf3e6faf367fbf3ffffffe6faf3e6faf366faff6efaf3eefaff67fff3f6faf",
  "f66fff377fbffeffaff6efaf3ffffff77fbf366fefb66fbf3ffffff766fa3f6ffe3777fa3f66ffbf76fe37",
  "fffa3776fe7766fa3766fe7776fa3feffa3767fa3777fb3ffefabf6fff3fffffff7ffb3766feb766ff3fff",
  "fff6f6aa3eff363ffffffff62f3ef62736fe263ff666f6ff3237f73736f6aa3ff7af36f72237f77f7ffeaa",
  "bfffaffffffff7f73336f626bg12/6eeb33g13/eefffeeeb737ffbb3ffffff7ffb337eff7b6feb33fffb33",
  "6efb337ffbfbffffff6efffbffffff7ffb336eeb7b6eeb33g15/373g12/e6f66766e667fffffff6f22366e",
  "6677fe223f6f2236ef23377f7b3efeaafe6f6f7g15/bfb66eb23ffffff666f23e6f26f67f323f762f3e672",
  "63eeeaeb666f6f666f23777373e762a3f67263667a237773b3efeaaf66f2fbffffff777333666a6bee6323",
  "ffffff777337f6f2636773a3f662f3e66f636ee32366622766666777737bf766a3ff7333e6f2237773b3ef",
  "eaab66f2f7ffffff777333ffffff6ef767g12/e6fa6f677b23f67bf3eeebef66ee677f6a37eeeaab666af3",
  "676a23f67a23667f23777bb3ffffbbe6faf3ffffff777f77666a6bff6ba3ffffff666e77e6f677e7777ff6",
  "66f7ffffff77f777676eff666f77666677f7e677f7777f7777777777f7efeeff66f6f7ffffff77777f6f66",
  "7f66f77g13/eefeefefffaffeeeffeeefeffeeeffeeeebfeeeeafeeefefefeeaffffeafeefeffffffbffff",
  "fbffefeg12/bfeeeeefffffbfffffffeeeaabe6f26f6f73f3f663f3e66a63e6efa366622766623366e2636",
  "76f23fffffff7723377fbb3efeaab66f6f7ffffff777333fffbfbg12/e67223ffffffeffbafffffffe67a6",
  "3ffffffe67627e67223e77267fffffff67f23f6f2a3f773b3effaabe6f2f3fffffff77b3be6f26fe6f333f",
  "fffff666323eefbeb6777ffffe3f3fffffff6ef236e6327ffffffeeebebfffffff67323667f237773b3efe",
  "fabg12/77733366636f6663g128/666afff6faff677ffffe6affe6faff66eaff6f6aff666aff667eff676a",
  "fff7ffff777bff77fbffefefff66faffffffff777fff676aff666bffffffff777333f7f373777333f773f3",
  "fffffff7f333f7733777f333fffbfb777333ffffff7f7b33fffffffffbbb77f3f3ffffff77733377737f77",
  "f333ffffff67622bffffff6773fbff63fbef6f6be6e22f6fe2ff6662fb66e2fb67622bf676fff672fb7773",
  "bbefeafbfeg12/733b666a6bf6636bffffff66622bffffff6f732ff66affe672fb76e22b6662af66622bf6",
  "7a6b67622bf6723b6e726f7773bbffffff66f2fbffffff777bbb6662fbffffff"]

/-- Packed bitset 1 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask1 : Nat := sunMask% [
  "ffffff7ff333eeff637f7f33fe63f3ee626b6ee2236f62276e63236e62636f622bfe72236e72237f73b3ef",
  "eaab6ff2f3ffffffff73b36f626b6e6323ffffff6f6323eff6676f7723ff66f3ef62636feff36f63277f62",
  "23ff62f37f733fff722fffffff7f73f3efeaab7ff3f3ffffff7f73f36f626b6f6f23fffffff66e23f6fa63",
  "f77b23f66afff66a63f6fa23f6fa27f66a23f66a67f77b33f67f2bfffbbbffffffffeaabf6faf3fffffff7",
  "7b3ff67a6bf66b33ffffff6f7ff3ffffff7773f3feffffeefaeb66f3237773376672637f7373677323f772",
  "23f6f2237773b3effafb77fff3ffffff7f7777ffffff667363fffffff6662bg13/eeafbff7f7b6fef2b666",
  "22f66666f66636f6762fbf6722b66722ff7f3bbefeaef66f3fbffffff77737b66626b66633bfffffffefaa",
  "bf6f663f77323f773f3f66f63f6e223f6623ff66323f76263f76ff3f6f2f3f6722ffffbbbfffaabf6f2f3f",
  "ffffff77f33feeafbg12/66faf3e6faf367fbf3ffffffe6faf366faf366faff66faf3eefaff67fff3f6faf",
  "f66fff377fbffeffaff66faf3ffffff77fbf366fefb66fbf3ffffff766fa3f6ffe3777fa3f66ffbf76fe37",
  "fffa3776fe7766fa3766fe7776fa3f67fa3767fa3777fb3ffefab76fff3ffffff777fb3766feb766ff3fff",
  "fff6f6223eff363ffffffff62f3ef62736fe263ff666f6ff3237f73736f62a3ff72f36f72237f77f7ffeaa",
  "bfffaffffffff7f73336f626bg12/6eeb33g13/eefffeeeb737ffbb3ffffff7ffb337eff7b6feb33fffb33",
  "6efb337ffbfbffffff6efffbffffff7ffb336eeb7b6eeb33g15/373g12/e6f66766e667fffffff6f22366e",
  "6677fe223f6f22366f23377f7b3efeaaf66f6f7g15/bfb66e323ffffff666f23e6f26f67f323f762f3e672",
  "63eeeaeb666f6f666f237773736762a3f672636672237773b3efeaaf66f2fbffffff77733366626b666323",
  "ffffff777337f6f2636773a3f662f3e66f6366e32366622766666777737bf766a3ff73336672237773b3ef",
  "eaab66f2f7ffffff777333ffffff66f767g12/e6fa6f677b23f67bf3eeebef66ee677f6a37eeeaab666af3",
  "676a23f67a23667f23777bb3ffffbb66faf3ffffff777f77666a6bff6ba3ffffff666677e6f67767777ff6",
  "66f7ffffff77f7776766ff666f77666677f76677f7777f7777777777f7efeeff66f6f7ffffff77777f6f66",
  "7f66f77g13/eefeefefffaffeeeffeeefeffeeeffeeeebfeeeeafeeefefefeeaffffeafeefeffffffbffff",
  "fbffefeg12/bfeeeeefffffbfffffffeeeaabe6f26f6773f3f663f3e6626366efa36662276662336662636",
  "76f23fffffff7723377f3b3efeaab66f6f7ffffff777333fffbfbg12/e67223ffffffeffbafffffffe6726",
  "3ffffffe67627e67223e77267fffffff67f23f672a3f773b3effaabe6f2f3fffffff7733be6726fe67333f",
  "fffff666323eefbeb6777ffff63f3fffffff6ef23666327ffffffeeebebfffffff67323667f237773b3efe",
  "fabg12/77733366636f6663g128/666afff6faff677ffff66affe6faff66eaff6f6aff666aff667eff676a",
  "fff7ffff777bff777bffefefff66faffffffff777fff676aff666bffffffff777333f7f373777333f773f3",
  "fffffff7f333f77337777333fffbfb777333ffffff7f7333fffffffffbbb77f3f3ffffff77733377737f77",
  "f333ffffff67622bffffff6773fbff63fbef6f6b66e22f6f62ff6662fb6662fb67622bf676fff672fb7773",
  "bbefeafb76g11/7733b66626bf6636bffffff66622bffffff67732ff662ffe672fb76e22b6662af66622bf",
  "6726b67622bf6723b66726f7773bbffffff66f2fbffffff7773bb6662fbffffff"]

/-- Packed bitset 2 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask2 : Nat := sunMask% [
  "fffffffffbfffffffb7fff33fffff7ffff7fffffff7ffb37fffffffffbff7ffbffffffb7g10/b3ffffbg18",
  "/77ffbfbg14/6fffffffff7ffff7g18/6f6ff7fffffffffaf77f73ffff7g11/7bf3effbfffff3g10/7ffb7",
  "ff3fbg13/e6efff7ff7fff7bf3f67effff7ff7fffffff7fff7g13/7fbf7f67feg16/aaffffbfbffffffff7",
  "bfffefb6bg51/bg14/eg22/bg11/bg66/77g13/7fff7f6fff6fffbfffffffff7ffeffefff7fffbg13/eg17",
  "/efafffff67bff7b33fffffff77f77fffffff7723g10/27fff7ff7fefff3fffffffffbbbfffafffffffbff",
  "ffffff7ffffefbg15/efeffe7fffb7ffff7fffffff7fff7ffffff67feg11/effeffffff6g16/effeg19/b7",
  "6feg137/beffff76fffffffff76ffff777g19/7ffbf7fffaag15/7ff7fffaag15/73ffff76eg61/7fff7g1",
  "1/b7fffffffffbfbg11/bg12/7fff7g38/7f777g24/7ff32ff6ffabfffffff7f7f7fffbaff7f7g17/bfbg1",
  "4/7ffff7f7g17/7f7ffffff77g10/7ff7f7f77ff7f77ff7g36/77g270/7ffffff6f7g12/efeeg11/6f7ffe",
  "6ffff7g15/effeff7ff7f7ffffffff77ff7f66g20/effeefffffbffefeg14/eefebg11/eg11/bg11/bffff",
  "fbg56/eg16/eefeffffffffeffeefeg80/bbg11/77ffffffeffe37ffffffefff77g10/b3fffffffff7f7ef",
  "fafffff3f3fffffffffbfbfff27g64/bg12/bg40/bg265/b7f7fffff7ff7g13/7g16/77fff7g24/77fff7g",
  "11/3777g17/777fffffff7fffffff7fffffff7fffffff7fe7ffffffff7ff7ff7f7f6ff67g17/eg17/77ff7",
  "6ff6g16/26fffffff7ffb3ff67efff77g10/eeag11/e6ffffbfff67fbffffffff773bfffffff77f7g10/7b",
  "ff7666ffffffff"]

/-- Packed bitset 3 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask3 : Nat := sunMask% [
  "g18/7fffbg19/7fffbg13/7g47/7g19/eg33/eg41/eg42/eeeg11/bg21/7g17/7fbfff7g19/aaffffbg86/",
  "eg186/efefffff6ffff7g10/77g10/7f7g41/eg21/eg17/efeffffffff7g12/7g10/77feg21/7g19/eg20/",
  "76feg137/bfffff7g47/ag23/ag17/bfffff6g89/bg69/7g28/7ff3aff7g13/7ffffffag453/eeffff7g15",
  "/effeff7ff7g14/7f66g20/effeffffffbg19/eefebg41/bg73/eeg16/eg101/eg38/7ffeffeg410/7f7g2",
  "2/7g16/77g46/77g28/7g41/7f7fffff7g39/7g20/2ffffffff7ffbbffffffff77g30/bg16/73bfffffff7",
  "7f7g11/bff766fffffffff"]

/-- Packed bitset 4 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask4 : Nat := sunMask% [
  "g29/7g17/7g12/7g10/7g11/7g23/77g19/6g51/7f77ffff7g15/eg19/7fff7ff7g15/e6fffffff7ffffff",
  "ff6fffffffff7g25/7fff7g22/eg15/7fffffff6g190/6fff7g13/7ffeffeg21/eg17/efefffff67g26/7f",
  "f7g15/7ff7g21/eg21/eg41/7fff7fffffff7g23/7g16/effeg20/7g141/efffff6fffffffff7effff7f7g",
  "28/eeg22/eeg21/7g193/eg23/eg46/7g17/7f7fffffff7g18/7ff7f77g39/77g395/efeg14/eeg118/eeg",
  "110/77g10/77g23/7fffffffff7f7fffeg24/7g393/7ff7g13/7g16/77fff7g41/7f77g35/7g33/7f7ffff",
  "f7g35/77ff7fff7g16/66g14/67efff77g34/77g35/7ffff6e7ffffffff"]

/-- Packed bitset 5 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask5 : Nat := sunMask% [
  "g18/7ffff7g23/7g12/7g47/7g19/efffffffff7g23/ef6g15/7f7fffff7g11/7fffeg42/e6eg10/7ff7ff",
  "ffffff7ff7fffffff7fff7g13/7fbf7g21/aaffffbg17/b7g52/bg14/eg102/7g19/6fff7g13/7ffeffeg2",
  "1/eg17/efafffff67fff7f77fffffff77f77fffffff7fb3g15/7ff7fefff7g15/eg21/efbg20/efffff7ff",
  "ff7fffffff7fff7ffffffe7g16/effffff6g16/effeg20/76g139/bfffff7g17/7g29/ag23/ag17/bfffff",
  "6g78/b7fffffffffbg26/7fff7g70/baffeffag17/ag22/bg500/effeefffffbg19/eeffbg23/bg17/bg73",
  "/eeg16/eg81/bg12/7ffffffeffff7g22/b7fffffffff7fffffafffffbg11/bfffff37g77/bg307/7f7g22",
  "/7g16/77fff7g42/777g27/7g15/7g25/7f7ffff77g39/77ff7g16/26fffffff7fff3ffffffff77g11/ebg",
  "21/67fbg19/77f7g11/bff76efffffffff"]

/-- Packed bitset 6 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask6 : Nat := sunMask% [
  "g128/ebffeffeg14/eg11/efebg35/bg23/bfffffbg15/66ef7ffffffff7b37ffffffff6f77fffffff6faf",
  "7g13/77bf7f67f6ffffbbg26/77f7g11/7g61/eg53/eg132/efaeffff66ff77b3ffffffff66f6ffffffff6",
  "623g20/efffffff2g27/7ff7ffeebg15/6fefffffeff77fff7fffffff6fff7ffffff77feg14/77fff7f7g4",
  "0/76feff7g134/bfffff7g17/7g29/af7fffffffffaf7g27/3fffff6g68/7fff77ffff376ffb377ffbg26/",
  "7feb7f6feg33/e6f767g24/7ff227f6ff2ffff2377ff7g29/bff6fff6g253/effeg14/efefffffffff7f6e",
  "g14/67fffff6ffffefffff7ffbg26/766affff6g15/effefffff7g20/6f7g17/e6ffff7g33/7f7fffff66f",
  "f6g17/effeeg13/eeffefffffffeefebg13/effeafffffbffffeg33/efeg15/efeeg19/eeg10/eefeeg13/",
  "efffeg64/77g10/bbfffffffeffff7ffffffeffff7g22/27fff3a7fff7bg23/7ffff27fffff7ffffffff7f",
  "77fffffff77g22/7ff77g20/7ff3f7fff3g28/bff77f3g136/6fffffffff7f7fffffffffeeg28/7f6affff",
  "ffff7ffbg26/7fffff7f6aff6f6g10/77ff7ffff7f777f7g20/7ff3g13/77ff77ffffff7fff37g24/77ff7",
  "777ff7f7g13/77efffffff7777g12/eg25/ef77eff67g35/77ff7fffffffefeffffffff6f27fffffff7ff3",
  "3ffffffff77g10/773g14/efeafffeffbf6ffe6f7f73bg20/77bff766fffffffff"]

/-- Packed bitset 7 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask7 : Nat := sunMask% [
  "g128/ebffeffeg14/eg50/bg45/eeeg11/bg10/eg10/7g17/7fbfff6ffeffffbbg103/eg53/eg132/efeff",
  "fff6fff77g10/67g10/777g21/efffffff6g33/eg17/6fefffffeff77g11/6g10/77g23/7g40/76feg137/",
  "bfffff7g47/ag11/eg29/bfffff6g83/bbg73/e6ffeg25/7ff3aff6ffeffff3bffff7g419/7g40/eeffff7",
  "g42/6ffeg17/effeg14/eeffeg92/eg22/eeg28/efffeg77/bfffffffeg44/7bg34/6g113/bg142/6g21/e",
  "g41/7ffbg32/7f6fffff7g21/7f7g22/7g16/77g10/7g35/77g72/7fffff7g47/eg10/7f2ffffffff7ff3b",
  "ffffffff77g30/bfffefffffffeefff73bg22/bff766fffffffff"]

/-- Packed bitset 8 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask8 : Nat := sunMask% [
  "g128/ebffeffeg29/bg35/bg59/bg10/ef77fffffff7fbf7g13/7fbf7f7ff7ffffbbg41/7g115/eg132/ef",
  "efffffe6ff7ff7ffffffff6ff6g32/efffffffeg33/eg17/6fefffffeg15/6fff7ffffff77g23/7g40/76f",
  "eg137/bg53/af7fffffffffaf7g27/bfffff6g80/effbbg33/efffffeg34/6ff67g24/7ff327f6ff6ffffb",
  "bf7ff7g339/7fffff7g13/bg27/7g22/eg29/7g71/eg17/effeeg13/eeg31/eeg62/efeg20/eeg32/eg64/",
  "7g12/bfffffffeffff7g11/7g22/77fff7f7g33/67g25/7g27/7g20/7ff7f7fff3g28/bff77f7g136/efff",
  "ffffff7g11/eg41/7ffbg32/7feg16/7ffffffff7ff7ff7g20/7g17/7ff77g10/77g31/7ff7g16/7g106/e",
  "g123/"]

/-- Packed bitset 9 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask9 : Nat := sunMask% [
  "g128/efffeg29/efeg82/eeeg13/7g11/7fffffff7fff7g13/7fbf7fffffffffbbg41/7g61/eg53/eg132/",
  "efafffff67fffff3ffffffff7ff7ffffffff6fa3g20/efffffffag33/efbg15/efeffffffff7ffff7fffff",
  "ff7fff7ffffff77feg14/77fff7f7g40/76feff7g134/bfffff7g17/7g29/af7fffffffffeg29/bfffff6g",
  "68/7fff77ffff377ffb3ffffbg26/7fff7f7g68/baffeffaffffbbg34/bffefffeg493/effeeg25/eefebg",
  "13/effeafffffbffffeg86/eefeeg95/bg12/7ffffffeffff7g22/37fff3fffff7g29/27fffff7g71/bfff",
  "ffbg28/bfffffbg136/efffffffff7g43/efffffffff7g35/7fffff6feg21/7g24/7g16/77fff7ffffff7g",
  "35/77ffff7g23/7g48/6g40/7fffffffefeffffffffef27fffffff7fff3ffffffff7g13/bg17/bfffeffbf",
  "6ffe6ffff3g23/bff76efffffffff"]

/-- Packed bitset 10 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask10 : Nat := sunMask% [
  "g128/efffeffeg29/bg35/bg60/37ffffffffef77g11/7g13/7fbf7fffffffffbbg26/7ff7g11/7g61/eg5",
  "3/eg132/efafffff67fffff3ffffffff6ef7g40/eg33/eeg16/6g23/6fff7ffffff77g16/77fff7g42/76f",
  "eg137/bfffff7g47/af7fffffffffef7g27/3fffff6g83/bbg73/e6ff67g24/7ff22fffff6ffff237fff7g",
  "32/6fff6g493/effeeg13/eeg31/eag44/efeg15/efeg20/eeg32/eg64/7g25/7g11/7g22/67fff3f7g28/",
  "7ffff67g83/bg28/bg142/efffffffff7g11/eg41/7g29/7fffff7fffff6feg19/7fffff7g20/7g16/77ff",
  "77g36/77ffff77ff7f7g14/7g53/7eg40/7ff7fffffffefeg121/"]

/-- Packed bitset 11 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask11 : Nat := sunMask% [
  "g17/b7ffff3fffff7fffffbffffffefeff7ffefffffffff6feffffffff7g11/3ffeffbg17/76feffbg14/e",
  "g13/bg29/3fffffff7fff3fffff3g13/efffbg13/7fffff7fff7g14/eeebff7ff77ffffb3f6fefff7fbf3g",
  "13/7ea2ffffffff7fb37g20/eaabg15/bbffffb7g32/eg20/bffeg10/efffbffffebg11/bfeffeg57/efff",
  "ffffffbffffffe6fbfffefeg11/afff7f2g11/3fbeffeg14/7ffffb6ef2g15/efabff7f673ffff33g11/bf",
  "ffffff6fb3g14/7eff7fff3f3g15/efbg16/b3feeag25/37ffff3g11/3fffffffffbfffefafbffffff6fff",
  "f7fefag14/eg17/7ffbf36ffffbg13/efffff7ffff7ffff3f6effff7fff3ffffffffeffff6effbffffff77",
  "eff7feg11/7fff7ffeffbg17/bf6effbg15/aeffff7g11/6fffff77bg27/aag22/afbg15/3bbfff2ebg15/",
  "bbg22/b7bg15/bbbg15/b37fffffffffbfbg18/7ffbf37fff7g22/bfbg31/efbabfffffffffbaffeffabg1",
  "2/efebbg22/bfbg19/7f3ff7g14/3fbfffffff7fffff7fffbfffffff7fffff7f7g11/bfbfffbg20/77fffb",
  "g381/eefffffbffefeg14/eeffbg13/effeaffffeag11/bfffffbg17/bfeefeg21/7f66f7ffff7f7f7f7f7",
  "fff7ffffffe6ff67f6fe7ffffffff7ff7g14/7fff7g58/bg10/b73g10/37ffff3bg16/33fffffffff7f7ff",
  "fabbg16/bbfff37g76/bbg35/bg266/7fbf37ffff3f7fff7g13/7fff7f7g10/77fbf7g21/bfbg12/7ffbf3",
  "f7g28/7fffffffefffffff7bffffffffeffff6e6ffffffff7feafff6f6g11/bbbffeafbg15/3fb7eea6bg1",
  "3/ee22fffffff7fff3ff6eefff7fffbffffffeeebag13/67e22ff6fe3g31/7ffbbf66e3fbffffff"]

/-- Packed bitset 12 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask12 : Nat := sunMask% [
  "g29/7g17/7g12/6feffffffff7g11/7g23/77feg17/eg51/7g23/eg17/7fffff7g18/eeffff7ff7fffffff",
  "f6g35/7ff77g22/eg23/7g169/e6g19/efff7f7g11/7ffeffeg14/7ffffffeg17/efefffff6g27/7ff7g14",
  "/7eff7g21/eg21/eeg44/7g24/6ffff7feg16/eg17/7fffff7g24/7g11/6fffff7g35/eg11/7fff7g25/6g",
  "19/eeg16/effffff7g28/eeg22/eg103/7g36/7g75/effeffeg62/7f7g17/7fffffffff7g64/77g395/efe",
  "g14/eeg118/eeg110/77g10/77g23/7fffffffff7f7fffeg23/77g547/7g47/7fff7g16/66g14/6fefff7g",
  "11/eeg22/6g34/7ffffff6e7ffffffff"]

/-- Packed bitset 13 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask13 : Nat := sunMask% [
  "g128/eg13/bg37/7fff3g19/efffbg13/7g24/eeeffffff7ffffff3f6fefffffff7g25/7fbf7g21/aabg15",
  "/bg74/eg102/6g19/efffff7g11/7ffeffeg14/7ffffb7eg17/efefffff67fffff33g19/7ff3g14/7eff7f",
  "ff7f3g15/efbg19/eeg26/b7ffff3g11/7g24/6ffff7g18/eg17/7ffffb7ffffbg135/beffff7g11/6ffff",
  "f77g28/aag22/afbg15/7fbfff6eg77/b7fffffffffbfbg24/7g74/bafffffabg12/effbbg22/bfbg501/e",
  "effffffffefeg15/effbg13/effeafffffbg17/bg74/eg98/bg11/77g10/37g22/b3fffffffff7f7fffafb",
  "g17/bfff37g76/bbg306/b7ffff3fffff7g13/7g16/77fff7g23/bg12/7ffff3f7g28/7g15/7g25/7feg23",
  "/eg18/7ff7eff6g16/26fffffff7fff3ff6fefff7g11/eebg24/bg34/bff76efffffffff"]

/-- Packed bitset 14 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask14 : Nat := sunMask% [
  "g29/7g17/7g23/7g11/7g23/7ffeg17/eg75/eg17/7g24/eeffff7ff77fffffff6fffff7fff7g52/eg23/7",
  "g32/eg119/eg17/6g40/eg17/7ffffffefeg15/efefff7fef7g25/7g63/7feeeg25/7g17/7g48/eg17/7ff",
  "fff7g24/7g12/effff7fff7ffffffffefffffeg28/7fff7ffeg22/7eg18/eeg16/effffff7g192/77g146/",
  "7g17/7g74/7g396/efeg15/eg89/7f66ffffffff7f7f7f7fff7fffffff6ff77g31/7fff7g70/77g10/77g2",
  "3/7fffffffff7f7g27/77g595/7fff7g14/ef66g14/6fefff7g11/eefeg55/7ffffff6e7ffffffff"]

/-- Packed bitset 15 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask15 : Nat := sunMask% [
  "g128/eg61/7g13/efffbg13/7g24/eeeffffff77fffffff6fefff7fbf3g14/eaeg34/aebg55/eg20/bg35/",
  "bg62/eg17/6g25/7g11/3ffeffeg14/7ffffbeef2g15/efefffffe77g25/6ff3g22/7f7g15/efbg16/b3fe",
  "eeg25/3g17/3g13/efafbg30/eg17/7ffbff6ffffbg135/aeffff7g11/6fffff77bg69/7fbfff3fbg57/bb",
  "bg27/bfbg18/7ffbf37g28/bg34/bg31/efefbg24/bg501/eeffffffffefeg15/effbg41/bg19/eefeg23/",
  "66ffffffff7f7f7f7fff7fffffff6ff77f6g29/7fff7g69/b73g10/37ffffbbg16/77fffffffff7f7fffab",
  "bg16/bbfff37g113/bg270/bg71/bg17/bg38/eg22/eeeg29/bbbfffafbg15/bfb7eea6bg13/ef66g14/6e",
  "efff7fffbfffffffeefag23/7g31/7fffbf66efffffffff"]

/-- Packed bitset 16 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask16 : Nat := sunMask% [
  "g126/7fefbfefff7f7fff3fffefffffef7fffffff6fef3fffff3fffffff7fff3g13/7fffffefffbg13/7g2",
  "4/eee2ffffb7fffff23f6fafff6eaf3fffffffefeaffeea6ffffffff7fbf7fffffffffbbbfffffffffaag1",
  "6/b3ffffffff6fb3bg30/eefaebffffff77fb37fff37fffffff67f327fffafbf6fe67f7f3f3fffefbg12/7",
  "ff777ffffffeefbebg25/eeafbg12/66fafffee66fffffffffeafffffaeb66f26ffff7ffefeaeg13/7ffff",
  "beeef6b66e37ffffffffefabffff677ffff3ff7f7f7f6ef7ffffffff6ea3g14/7eff7fff2f3f6fa3g10/eb",
  "bg16/3ffeeafbg12/7efeffeffffb6ffff3ffffffe6fef3fffffff7feg15/7fff7fffeg14/eg17/7ffff36",
  "6fefb66g133/aafeff7g11/2f3fff373fffffffffe6ffff32fffffffeffaa7fffaff6ffe677ff7f7fffaab",
  "g12/7ff373fff26bg15/bg41/b33ffffff7ffb37ffff337ffb337ffbfbg18/7ffb337ffb7f7ffbfbg15/bf",
  "bg12/eefeeg14/efaabfffffffffaaffffeabeefabbffffffefeabg22/bfbeeffabg126/7ff33fffffff7f",
  "fff3f7f7f3f7ff73fffffff7fb37fff777fffffff7f7f7fff333f7f33f77f3f3ffffbbg12/7ffb33ffffff",
  "7ff77g253/effeefeffffffefeffeeefefffffffeeeebffeeeafffffffefeeafffffbffefeg12/bg19/eee",
  "eeg19/efff7f6ffff7f7f7f7e6g10/6efe67feff77fffffff7ff7g13/77fff7g67/7fa63ffffffefff27fe",
  "f2f3g16/23f6f2f3fff7f7effaabg16/3be6f26fe6f33fffffffffebaffffbefefffffffebg14/eeefeg22",
  "/bafeeffafffffffffefag16/bbfeeebffefebg128/7eefffffffff6fffffffefffe6g28/6fefffffffff7",
  "7g10/efeg15/7fffff67ffff66eg20/37ffff3f7fff7g13/7fff7fffff7ffffff77fff7ffffff7ffff7g11",
  "/bg12/7ffff377ffff77fffbg18/6fffffffe3fbffef6bg13/ee2fbffffffffe23ffffffff6f2ff77f3fbe",
  "feafbg15/33f66ea6bf6ef6bffffff7ef23fffffff6fff2ff6eaffe6f2fbffffffeeeaag13/efeaeffff23",
  "b6ff66f77f3fbg21/bbf66effbffffff"]

/-- Packed bitset 17 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask17 : Nat := sunMask% [
  "g128/eg13/bg21/ef7g13/7fff3g37/7g24/eeeffffff7fffffb3g11/7g25/7fbf7fffffffffbbg29/7g73",
  "/eg102/7fbg17/afffffffbfffbfffff7g20/7ffffbeg18/efafffff67fffffbffffffff7ff7ffffffff6e",
  "a3g14/7eff7fffff3fffag30/7ffeeag15/efeffeffffb7ffff3g11/7fffffffffeg19/7g36/7ffffb6ffe",
  "g137/beffff7g17/77g28/ag11/eeg28/373fff6g78/33fffbbffffbfbg18/7ffff77fff7g70/bafffffaf",
  "ffffbg34/bfbg498/effeeg26/efebg13/effeafffffbffffeg87/efeeg107/77g10/b7g22/33fffbfffff",
  "7g24/7beff27g77/bfffffbg28/bg142/eg53/eg45/eg28/b7ffffbg19/7fff7g12/77fff7g36/7ffff377",
  "g28/7g15/7g27/e77g40/77f7fff7g14/ef27fffffff7fffbffffffff7g13/bg14/efeaffffff3feffeeg2",
  "8/bff66efffffffff"]

/-- Packed bitset 18 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask18 : Nat := sunMask% [
  "g128/efffeg29/efeg83/eeeg11/77ffffffffeef7fffffffefeg29/bfbg28/7g11/7g31/effeg80/eg47/",
  "77fbg25/b6efag26/7fffffefeffb6feg12/abffff67fffff3ffffffff6ef7ffffffffeefbg26/efag30/7",
  "ffeebg25/bg17/7fffffff7feg62/76feff7g134/baffff7g17/77g41/77g27/37ffff6g17/bg60/33ffff",
  "ff7ffbfbg18/7fff7f7ffb7f7g75/affffabbg33/bfbefffeg493/effeeg13/efffefffffffeefebg23/bf",
  "feg34/eefeg38/eeg10/eefeeg106/e67g10/a7g22/23fff3f3fff7g24/7ffff27g77/bfffffbg28/bffff",
  "fbg146/7g11/e6g40/7g29/7fffff67ffff6g22/bg25/7fff7g54/7fffff77ffff7g86/bfbg21/3ff6feaf",
  "bffefeg10/2ffffffff7fff3ffffffff7g13/bbg23/bb6fff6g28/bff66efffffffff"]

/-- Packed bitset 19 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask19 : Nat := sunMask% [
  "g130/bg41/3g25/7g23/7g25/eeffffff7ffffffff6feg22/ea6g53/7g59/bg98/efeg15/6fffffff7g50/",
  "7ffffbfeg19/ebffff677g25/6ff3g22/7f3g34/3ffeeeg20/effffbg84/7ffff3effffbg135/aefeff7g1",
  "1/6f7g48/7ff7f7g18/7ff373fffaebg15/bg41/bbbg16/b3fffffffffbfbg18/7ffbb3g29/bg52/abg41/",
  "bg498/effeeffffffffefeg15/effbg23/bg37/eefeg20/efff7ffffffff7f7f7g13/eff77ffff7g25/77f",
  "ff7g82/37fffffbg16/33fffffffff7f7g22/3bfffbg356/eg28/3fffffff7fff7g17/7g59/3g38/eg23/e",
  "afbg51/b7ffeeaebg15/6g15/7eeg15/eefbg61/eeefffffffff"]

/-- Packed bitset 20 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask20 : Nat := sunMask% [
  "g132/efff7g35/7g25/7g49/ee6fffff7g98/6ff7g52/77g16/efffefeeff7f7f7g30/eeffeg70/eg40/ef",
  "fff6eg12/efffff67g56/efeg33/eeg15/7ffeg59/eg38/effeff6g315/77g42/7g74/eeffffeg38/efffe",
  "g127/7ff77g40/77g17/7fffffff77f7f7g30/7fff7g253/effeeg58/eg32/eeeeeg19/eg177/67fefffff",
  "ff7f7g24/eefeefeeg12/eg237/7g101/efffff66g21/7g96/7g56/7g26/77f7g28/eeeff6ef6fffffff7f",
  "f6g110/"]

/-- Packed bitset 21 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask21 : Nat := sunMask% [
  "g127/2aa88cfec4410b805ffffff10a806ffffff00b8005ffd75ffffff00af12ffffff44ec4431a8c8g18/",
  "20f84f40a8g15/2a22affb048f0f004fffffff0a014fffffff0a8a0ffb1f1fffffff0a240f0a800ffa822f",
  "1f0f0g19/5f15g25/dfd555g12/6fc444ffffff4fcc54ffd575ffffff4fe64fcfccfcffffff7fc4d4g18/4",
  "ff44fffe45dg12/848a888f8cf0848804ffffffa6afa6ffffff848f00dfdf75ffffff84aa00fefaaa84880",
  "0g24/85f8cfc58f10g12/009288cfa8cc308c04fffffff0800cffffff128f005fd131g12/009f80008800f",
  "f80c0g18/00f84ff88112g12/10f20c9ff8fdbffaaeffffff14f004ffffff10f804g12/10f30410f804f8f",
  "004g24/dcfccf54f4f4g12/9d9fd99fafc9988fdcfffffff88f8dffffff9c9f88ff9fb9ffffffd9bf9f988",
  "fa8988f88bbaffag18/baffefdfcf98g13/afbaafff366f2f2fffffffff2f22eg15/333fffffff2f2f2fff",
  "b3ff2f223f3fae2g19/3f37ffaf2b2g12/888bb88f88f8g24/889ab8g12/8faab8cfcdfc8888b8b988f8g1",
  "8/88f8ffc8a8b8g12/028a0affffff44cf57ffffff009006g12/7ff333ffffff0fb22200880b8f82023180",
  "c2g18/00f04f40c012g132/44cf5dffaafa00a804ffffff2faa26ffffff80f8205fd931ffffff00ae00119",
  "91f00880af5ccc4g18/00f84g20/2a2ffffa26faaa22fffffffa2a22fffffffafae3fffb33fffffffa2a32",
  "fe2aa2fa2afafb3a2eg19/a2f26fe2a23g13/20ff098fff4044ff44fffffff0fff4ffffff00ff00ffff31f",
  "fffff88ff8c00ff00ffffff39ffe1g18/0cff4fcfff98g18/8f80c3g12/cf8185ffffff808c81dff1b1fff",
  "fffc0a28180c881c080f5bf80d1g18/caf8cfc08291g12/049209ffffff0f9004ffffff00908dffffffa89",
  "988g12/44f644ffffff009000g24/56f44f409010g12/80a608ffcf44f88cf4ffffff958406ffffff848f8",
  "0ffb733ffffffd0a640808c008085f0ff94c0g18/80ff4fc0841g13/0183088f804f008016g18/0889007f",
  "f373ffffff22f222f08800318f2f3190f2g18/88f8cf4080f0g12/2aa32a8f8f48448004ffffff008004ff",
  "ffff0188005f9139ffffff11b3110088f000800f3180cg25/5fd115g12/44c64cffffff22a226ffffff018",
  "006g12/7fb33fffffff10a22044cc440080103181c0g18/04f05f408211g12/44f7ec8fa160f1a12cfffff",
  "ff2a924ffffff00a9205ff131ffffff00a32062ab62ccefeeg24/00f96f40a930g12/0082f88f8ff080b4f",
  "4ffffff0080f5g12/7fb9f1fffffff0a2f0449ff2ffffff3180f1g18/19f1ff4fa0f0g18/cfe46440a02ff",
  "fffff00a024ffffff00a820g12/aaaafa88a8a800a06f71b0e8g18/a0fa6g13/"]

/-- Packed bitset 22 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask22 : Nat := sunMask% [
  "g127/2aa08cfec4410b805ffffff10a806ffffff00b8005ffd75ffffff00af12ffffff44ec4431a8c8g18/",
  "20f84f40a8g15/2a22affb040f0f004fffffff0a014fffffff0a820ffb1f1fffffff0a240f0a800ffa022f",
  "1f0f0g19/5f15g25/dfd555g12/6fc444ffffff4fcc54ffd575ffffff4fe64fcfccfcffffff7fc4d4g18/4",
  "ff44fffe45dg12/848a088f8cf0848804ffffffa6af26ffffff848f00dfdf75ffffff84aa00fefaaa84880",
  "0g24/85f84fc58f10g12/009208cfa8cc308404fffffff08004ffffff128f005fd131g12/009f00008000f",
  "f80c0g18/00f04ff08112g12/10f20c9ff8fdbffaaeffffff14f004ffffff10f804g12/10f30410f804f0f",
  "004g24/dcfccf54f4f4g12/9d9fd99fafc9988fdcfffffff88f8dffffff9c9f88ff9fb9ffffffd9bf9f988",
  "fa8988f88bbaffag18/baffefdfcf98g13/afbaafff366f2f2fffffffff2f22eg15/333fffffff2f2f2fff",
  "b3ff2f223f3f2e2g19/3f37ff2f232g12/888bb88f88f8g24/889ab8g12/8faab8cfcdfc8888b8b988f8g1",
  "8/88f8ffc8a8b8g12/02820affffff44cf57ffffff009006g12/7ff333ffffff0fb22200880b0f82023180",
  "c2g18/00f04f40c012g132/44cf5dffaafa00a804ffffff2faa26ffffff00f8205fd931ffffff00ae00119",
  "91f00880a75ccc4g18/00f84g20/2a2ffffa26fa2a22fffffffa2a22fffffffafae3fffb33fffffffa2a32",
  "fe2aa2fa2af2fb3a2eg19/a2f26fe2a23g13/20ff098fff4044ff44fffffff0fff4ffffff00ff00ffff31f",
  "fffff88ff8c00ff00ffffff31ffe1g18/04ff4fcfff98g18/8f80c3g12/cf8185ffffff808c81dff1b1fff",
  "fffc0a28180c881c080f5bf80d1g18/caf8cfc08291g12/049209ffffff0f9004ffffff00900dffffffa89",
  "988g12/44f644ffffff009000g24/56f44f409010g12/80a608ffcf44f084f4ffffff958406ffffff848f0",
  "0ffb733ffffffd0a640808c008085f0ff94c0g18/80ff4fc0841g13/0183088f804f008016g18/0089007f",
  "f373ffffff22f222f08800318f2f3190f2g18/88f8cf4080f0g12/22a32a8f8f40448004ffffff008004ff",
  "ffff0188005f9139ffffff11b3110088f000800f3180cg25/5fd115g12/44c64cffffff22a226ffffff018",
  "006g12/7fb33fffffff10a22044cc440080103181c0g18/04f05f408211g12/44f76c8fa160f1a124fffff",
  "ff2a124ffffff00a9205ff131ffffff00a32062ab62ccefeeg24/00f16f40a130g12/0082f88f8ff000b4f",
  "4ffffff0080f5g12/7fb1f1fffffff0a2f0449ff2ffffff3180f1g18/11f1ff4fa0f0g18/cfe46440a02ff",
  "fffff00a024ffffff00a820g12/aaaafa88a8a800a06f71b0e8g18/20f26g13/"]

/-- Packed bitset 23 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask23 : Nat := sunMask% [
  "g128/efaaeffeeebffbbfffffffffefeg10/bfbg12/efefbg13/bffbg20/effaefefeeg23/e6ffff33ffff",
  "ffff6ef77fffffff7fbf3fff3f7fffffff7f3f3f7ff7ffffaabfffffbg19/7f7g30/7g13/efff67g10/77f",
  "ff777ffffffeff76feffffeg54/efefeag30/bg28/aeffeeg25/affeg21/affaffffeeff3ff3ffffffff6e",
  "f6ffffffffbg23/2fffff2feg33/eeg15/76ff6ebffeffbfffbffffffff6ff67ffffff33ff77g12/33ffb7",
  "33ff77faff6eg25/effef76f6feg136/bafffffffff3g29/3bg10/2f3fffffffffafbg27/3fffff6feg12/",
  "ebeffaaffffag24/bbfbfbg12/afefffefeffeg30/bbfbffffeffeg54/7ff733ffffff7ff223f6ff6ffff2",
  "327ff3fbg24/7fff7g133/77fffffffefef7fff7g11/7fffffff7fff77ffff7ffffffefeeff7ffffff6fef",
  "eg24/effeg29/effbffbffffffffeeeg18/bffffffffa7ebfff6efffe6fffffffbg20/e6feffe6g16/66ff",
  "ffaffffaf7fff7fffffff6fff7ffffff33fffbfffff7ffffffabffff22fffaffffffbbfffbg18/2effffeg",
  "23/affeebg12/eg11/bbfffbfffbbbfffffffbfaafbaffebeeffffbffbfbg18/eafbffeffeg14/66ff6fff",
  "ffffbffbf7ffffffe6ffefffffffbffbfbg12/6fff67fffffff6faf2g24/76fe6ff6fe7eg16/2ag23/7g11",
  "/3g22/6afff7f2fffffbg22/6ffff67g19/bfffff33f73g19/7fff7f7ff37bg16/7b73ff3f3bf3fbg18/bb",
  "fbff77f7g134/6fefffffffff33ff3fffffffefff7g37/73f33f3bf3g20/67ff7f67e77g14/7ffffbffffb",
  "f3ff3g20/3fff3g13/7ff77g37/3ff7ff7ff7g13/6feffaffffffbbg28/7ffbf3fffffff7f2f366fff6fff",
  "fff7bf3fbg19/bf3ff7feefeg126/"]

/-- Packed bitset 24 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask24 : Nat := sunMask% [
  "g128/efffefffffbg26/bg32/bffbg20/effbg36/7fffffffffef77fffffff7fbf7g13/7fbf7f7ff7ffffb",
  "bg109/eg189/eg15/ef6g75/eg15/77ffffbfffffbg12/7fff7ffffff33fff7g12/bbffff33fffffbg34/7",
  "7g151/3g41/bf7fffffffffbg29/bfffff7g68/afeg47/eg69/7ff327f7ff6ffffbff7ff7g26/7fff7g265",
  "/bffbg38/b7fbfff7fffff7fffffffbg27/7g22/effffff7g22/33g16/bbffff23g10/bbg22/eg29/eg17/",
  "eg11/bbg20/efbbg10/bg23/ebg22/7g11/bffbf7g18/bffbg14/7fff67fffffffffbf7g77/7g11/7g22/6",
  "ffff7f7g28/eg31/73ff3g23/7g23/7f73ff3g26/bfbff77f7g134/6fefffffffff33ff3fffffffeg41/73",
  "f33g25/efffff77e77g14/7g11/3ff7g20/3g17/7ff77g37/bfffff7ff7g13/6g56/7f7f7fff7ffffff7ff",
  "7g158/"]

/-- Packed bitset 25 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask25 : Nat := sunMask% [
  "g128/effbeffffebffbg10/eg12/bfbg12/eg17/bffbg20/effbffefeg30/77g11/7ffffffff7fbfbg19/7",
  "ffffffffeg26/7f7g48/eg91/efefeg31/bg29/efffeg53/efffffeg15/ef6g75/eg15/7fffefbg18/7ff7",
  "7ffffff33fff7g12/bbffbf33fff7fbg32/ef77g256/effffbaffffag42/ag41/bffbfffffffeg66/7ff76",
  "7g42/7fff7g229/eg143/6fffffeffffef7fff7fffffff7fff7ffffff33fffbg12/bbffff23fffbffffffb",
  "bfffbg24/eg54/bg20/effbg35/bg22/7fff6fffffffbffbg12/efffffffbffbfbg12/7fff67fffffffffb",
  "g26/7fff6ffffffeg16/2bg23/7g11/3g27/7fffffffbg22/6g32/3ff3g23/7g25/73ff3ffbfbfbg19/bfb",
  "ff77g136/eg11/b3ff3fffffffefff7g38/3f33ffbg22/e7ff7fe7ff7g54/bg58/7fffff7g13/eg233/"]

/-- Packed bitset 26 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask26 : Nat := sunMask% [
  "g128/efebeffeefbg15/eg10/bg32/bffbg20/effag36/7ffffffff7ff77fffffffffbg29/bfbg25/7g46/",
  "eg29/eg189/affffeefffff3fffffffffef6g40/eg34/eg15/7fffffbfffffbg12/7fff7fffffff7fff7g1",
  "2/37fff7g42/77feg138/bg52/af3fffffffffafbg27/3fffff6g14/efeffbg48/afeg47/eg69/7ff223ff",
  "ff6ffff2337ff7fbg162/7g16/7g11/7fffffff7fff7g12/effefffffffff7feg26/effeg266/effeg14/e",
  "g32/eag13/bg23/efffffeffeg14/efffefffffffbg11/eg11/bg17/7fff67fffffff7fef3g24/77ff6ff7",
  "fe7g17/3bg23/7g11/7g22/6bfff7f3fffffbg22/7ffff67g78/bffffbg25/bffbg140/6g11/3g11/eg41/",
  "77fbg26/67ffff67g22/bffffbffff7g20/7g17/7ff77g40/7ff7ff7g13/eg56/eg176/"]

/-- Packed bitset 27 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask27 : Nat := sunMask% [
  "g128/efaaefffeebfffbfffffffffefeg25/eg17/bffbg20/effbffefeg25/7ffff77ffffffff7ff7g16/3",
  "g23/beffffffbg19/7f7g140/efefeg60/befffeg25/bg27/afffffeffbg12/ef6g38/bg36/eg15/7fff7e",
  "ffffffbfffbffffffff7ff77g24/3bffb73ffff7ffff7g31/77f7feg252/effffag48/ag41/bffbg62/7ff",
  "7f7ffffff7ff767fffffffff77g31/7fff7g146/7fff7g11/7g17/7g19/7g28/eg309/bffffffffbffag38",
  "/bg22/7fff6fffffffbg15/eg67/7fff6fffff7eg16/7bg23/7g39/7fffffffbg22/7ffff7g27/3f73g25/",
  "7ff77g19/73ff3fbbfbfbg18/bbfbff77f7g134/eg11/b3ff7fffffffefff7g38/3f33ffbg22/e7ff7fe7f",
  "77g29/bg41/77g40/7fffff7g13/effffaffffffbbg31/bfbfffffffffbfbg13/bfbfbg19/bfbg134/"]

/-- Packed bitset 28 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask28 : Nat := sunMask% [
  "g128/afaacffdec99fffdffffffbbafaeg24/eg11/efffefb9a9edg18/e9f9ffefeg24/dfff5f77dffffff",
  "f7ff7eg31/7effdffffeffdfff9g48/dffffdg16/77g14/df7g58/77g13/ef8faf8f8ff8fffffdffffffaf",
  "afaeg12/dfdfffffffffbffffbfffffbefffeg25/9g23/df9fafdfadef3g13/af2g31/df9fff7fbfbfff89",
  "eg27/e77g13/5fffaffffdfdbfffbfffffffb7ff26g24/1ff7f513fff5fbff2g25/ddffef77f7feg252/cf",
  "cff88fcdf8g42/9g19/edfdg18/9ff9g20/7fef6g37/7ffff7ffffff7ff7e7ffeffffff77fffefeg22/76f",
  "7fe77eg132/dffffdffffff91fbf5ffffffbffffeg17/3fffffff9fff1d7ffffe3fffffdfffdg18/81f9g1",
  "51/cf5fff5fffffff3fff6g24/b9ffff33fffbffffffb9fff9g19/dg31/dg19/7g16/bffffffff9fbe7f3f",
  "ff5g31/bfffffff7g14/5fff6dffffff9ffbg12/eg37/7fbb3g25/5ffd6f7ffffeg14/bf79g20/bff6g27/",
  "769ff9ffffff7ffffbfe9g22/6ffff7g20/af8dfff3f737g24/7fff77g18/73bf2ffbbffbg18/abffefeff",
  "ffeg12/6fafag19/abffag17/bbffffff3ffff323fff363bfafbbafeg25/7g17/cfff7effffffb3f337fff",
  "fffafff36g30/cffff7f3f33ffbfffbg18/e7fd7feff77g29/bdffffffffag27/cfff65efeff7efffeg25/",
  "8fffefffff7g13/ef8ff9ef8ff8b9fffdg29/bfffffff9fbf9ffdg10/b89fbg18/b9f9ffffeffeg126/"]

/-- Packed bitset 29 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask29 : Nat := sunMask% [
  "g128/afaaefffeebg11/bfefaeg24/eg17/bfbbg20/effbffefeg44/eg40/effffffbg162/efafefag59/e",
  "fffeg61/bg13/bfbg33/bfffffbfffffbbg48/efffffffbfffbfffffffbfffag25/bfffffbbfffffbg32/e",
  "g259/effffaaffffag42/bg41/bffbg22/efeg57/eg41/effeg198/eg29/eg154/eg17/eg24/bbffffbbff",
  "fbffffffbbfffbg88/bg14/bg70/bffbg12/eg39/bbg30/effffffeg17/bg23/eg47/bg22/eg32/bffbg50",
  "/bbfbffbbffbg42/efag21/abg21/bffffffbffffbabfffbfbbfffbbbg45/eg11/bbfbbfffffffafffbg38",
  "/bfbbffbg22/efffffeg33/bfffffffffeg33/efefffffffeg25/efffeg19/efeg231/"]

/-- Packed bitset 30 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask30 : Nat := sunMask% [
  "g128/afaafffdecg14/afaeg44/ededg21/dffffeg24/dg55/dg11/bg162/ef8faf8g17/afafaeg12/dfdg",
  "20/bg54/dfdfffdg19/bfbg33/9g11/9g45/dfffeg23/eg25/dg45/eg259/cfdff88ffdf8g42/9g20/dfdg",
  "46/eg57/eg13/eg23/efffeffeg187/9fff9dg12/dfffdg18/affdg151/eg13/bfffeg24/b9ffffbbfffbf",
  "fffffb9fff9g51/dg36/bg14/bfffdg82/eg70/deffffffeg17/bg53/bg17/dg51/dg86/efffeg19/efag2",
  "2/bg28/bffffbabfffbffffffbbag45/cffffeg22/bg31/cg16/bg18/effdffeg43/bg33/efeg33/afffeg",
  "19/ef8g44/bfffffffdfff9ffdg11/8dfbg18/bg137/"]

/-- Packed bitset 31 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask31 : Nat := sunMask% [
  "g128/afaaefffeebg11/bfefaeg24/eg17/bfbg21/efffffefeg44/eg47/bg162/efafefbffffbg53/bg30",
  "/bg25/bfbg21/bfbg95/eg23/eeg70/effffffeg252/effffaaffffag42/bg41/bg27/eg53/efffeg37/ef",
  "ffeffeg145/bg15/eg17/bfffffffbg40/ag309/bffffffffbffeg38/bg26/efffffffbg15/eg71/efffff",
  "feg17/bg53/bffbg11/bg58/bffbg56/bbffbg18/abffeg19/efafag20/bffag17/bfffffffbfffffag11/",
  "bbbg45/eg15/bfffffffafffbg67/efffffeg33/bfffffffffag33/efeg33/efffeg19/efaffbffffffbbg",
  "33/bg11/bg13/bbffbg18/bbg136/"]

/-- Packed bitset 32 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask32 : Nat := sunMask% [
  "g128/afaacffdecg12/bfefaeg24/eg17/bfbffdg24/efeg24/dg19/eg43/dfff9g53/dg110/8fef8f8g56",
  "/bg54/df9fbfdfbg17/bfbg33/bg11/9g45/dfffeffffdfdg16/eeg24/dffffdg47/eg252/dfdff88fcdf8",
  "g42/9g19/edfdg46/eg53/efffeg11/efeg27/effeg179/bfffffff9g17/dfffdg173/cg13/bfffeg30/bb",
  "fffbffffffb9fff9g88/bg18/dg161/eg14/bff9g53/9ff9g11/bffdg115/bbffbg44/efag20/bffag25/b",
  "fffffbbg10/bbeg45/dffffeg22/bg31/cg16/bg24/eg43/ag33/efeg59/8ff9ef9ff8g35/bfffffffdfff",
  "9ffdg11/8dfbg26/effeg126/"]

/-- Packed bitset 33 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask33 : Nat := sunMask% [
  "g129/bbbeffe6f3fff3fffffffbfef2g13/7fff7fffffff3fff3bffffff6fee6f3g23/2ffaff6ffeg16/ee",
  "ebfff27bffff67fffffff3f677g15/3g22/eaeffbf3f3g19/7f3g44/effeeg16/77fffffff7ff77feffeg1",
  "3/7g18/7ffeg20/afeeebg40/77g15/aebe6ee6g26/7ffffe7ef7g16/aaffffeefffff2ffffffff3e22g35",
  "/eff2ea3g26/2fa6ffee7g14/3fff3fffffffbfffbfffffffbfff37g24/3fff373ffeb7fff677g27/eff7f",
  "f6g137/babfff767g13/3f22g16/33ffffffff7f7f7fffbbff3fb37fffff7g19/3f37ffff6g14/bffbfbg4",
  "8/bffbbbefefffffffffbbfbfbg18/abfaffefeeg56/7ff3b3ffffff3ff333afeaabefe2373ff3f3g162/6",
  "g11/2ffff7ffffffaffff7g12/7ffff3fffffff3fff73ffbfff2fafffffff7g18/22fag266/affeeg13/ef",
  "e7eg16/7bffffffff3f7bfafeeafe2eeffbff7g20/eaffffe6e6g14/6ff62bffffff2fff27ffffffbffeeg",
  "25/77f777ffffff66f6f7g24/76f66ff6fe7g15/e6fbffff67g13/7f6f7g15/7f3fffffffbf773ffeea3f2",
  "e7f7fff7f3g19/6ff7ff6f67g13/afebag11/bg45/eaaffbefafbbfbg20/aafaefeeeeg14/2fffafffffff",
  "efffa7ffffffbff2a7g12/7ff3bfffffff37f3f7ffffff62f2ef3bf3g26/7ff7g14/6ff7ffffffff2fff6f",
  "ffffffa3f32g25/3ff3ffffffff72ff3fbbfbg20/27ff7f67ff7g19/bffff3ffff3g29/b3ffffff37ff737",
  "ffff3g34/7f77ff7g13/2fe2fbffffffaffff7ffffffafe2f7g12/7ffbf3fffffffff3f36ffff7ffffff3b",
  "f3f3g18/3bf3ff6feeg20/eff66f7fff3fffffffe3e22g26/bfbfbffffff66ff6f7bf3fbg18/e2fa6g13/"]

/-- Packed bitset 34 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask34 : Nat := sunMask% [
  "g130/bfeffeffbfffbfffffffffeg45/bg26/bg29/e7fffff77fffffff7ff77g15/bg23/bg27/7g49/eg13",
  "8/7g18/beffe6g31/efef7g16/abffffeffffff3ffffffff7ef7g38/6fag27/7ff7ffee7g14/7g11/bg16/",
  "7g72/7ff6g137/bbffff7g17/7g17/3bg22/bb7g27/3fffff6g17/bg92/bffbg65/7b3g16/affff2377ff7",
  "fbg162/7g11/7ffff7g11/7g12/7ffff7g19/7g28/7g269/affeg14/eg21/bg17/bfeeffffbg29/eefeg26",
  "/bg15/eg38/7fef7g24/77ff7ff6fe7g16/7g23/ef7g15/7f3g16/abfff7f7fffffbg22/7ffff67g16/bbg",
  "59/afffffafbffbg20/bffbffeeeg135/6g11/3g11/eg41/77ffffbg23/77ffff67g22/bffffbffff7g83/",
  "7f77ff7g13/effaffffffffbg13/eeg17/bfbg27/bfbg21/bffefeeg128/"]

/-- Packed bitset 35 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask35 : Nat := sunMask% [
  "g130/bbeffeefbg15/eg43/bg23/effaffeffeg23/67fffff7ffffffff7ff7g48/bg19/7f7g48/eg17/7ff",
  "fffff7ff7g62/efefeg41/77g17/bg36/efef7g17/affffeeg14/7ff6g68/bffffffe7g14/7fff3fffffff",
  "bfffbg11/77g24/3fffb7bg38/eff7ff6g259/bg48/bfffffefeg33/bffbg62/7ffff7ffffff7ff777ffeg",
  "194/7g11/7g17/7fffffffbfff7g36/e7fbg269/eg36/bffffffffbffbg38/bfffffffeg14/6fff6ffffff",
  "fbg14/eeg67/77f66ff7fe7g18/bg23/7g76/7g29/bg55/bbg22/abfeeg139/eg15/7fffffffeff77g43/b",
  "ffbg20/e7ff7fe7ff7g29/bg48/bg34/7fffff7g15/effbg41/bfffffffffbfbeg12/bfbfbg18/bbfbffff",
  "eeg128/"]

/-- Packed bitset 36 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask36 : Nat := sunMask% [
  "g132/efff6g15/ef6g17/7g83/7fffff67fffffff7ff77g117/eg17/77g16/eg13/7g88/7g16/eefe6fe6g",
  "33/eg18/efffffeg15/7ef7g38/6fe7g32/eeg15/7g28/7g33/eg485/eg170/7g11/7ffff7g11/7g12/7ff",
  "ff7g29/7g288/effeg14/efeg39/effeg33/eeg27/6ffff7g10/eg37/7ff7f7g31/eg26/67g13/7fff7g17",
  "/7g16/eff6fff7fffff7g25/eg18/efeg57/eeefffffeg31/eeg16/7g11/eg29/7ff7g20/66f7ff7ff7g44",
  "/7g11/6g11/e7ffeg37/76g34/eg28/7g35/7g74/e6g38/7g29/7ff7g28/eg27/7fff7fffffffefe6g86/"]

/-- Packed bitset 37 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask37 : Nat := sunMask% [
  "g128/bfbbdffdfd9ffffdffffff9fffbg25/9ffffbg12/bfbff9g18/bffdffdffdg16/bffbfffdfbfdfffd",
  "fffffffffdfdg14/bg28/dfff9g48/dffffdg17/dg14/dg77/bfffbfbg56/bg54/df9fb9dffffdbb9g13/b",
  "dg35/9ffffffff9g22/bffffffdg15/dfffbdfffdfdbfffbfffffff9fffbdg24/9fffbdbg41/dffdfdg12/",
  "dfdff99fffff99dg29/dffdffffffdfffffbfdff9ffffffbbfffbg18/bbffffdfdffdg132/dfffb99f9df9",
  "g42/bfffbbffddfdg36/dffdfdg252/dffffdffffff99fffdg29/bfffffff9fffdbffdfffffffffdfdfdg1",
  "8/bbfdg268/bg37/bffffffff9ffbffffdg33/bfdg32/bf9ffdfffffffffdfdg69/dffffddfdg14/bff9g4",
  "1/bfffffff9fff9ff9g11/9ffdg42/dfffbffffffffbffbg37/bbfffbg13/bbffbg18/bbg26/bg23/bg13/",
  "dfdfbfffffffbfffbg13/bbdg27/dfdg15/dg26/dbg17/bg16/dffffffffbdfdfbg18/bffdffdg23/9fbdf",
  "bffffbdfffffffffdfdg66/bffdffdffffdg14/9ff9ff9ff9fbbg12/dfdg14/bff9fffffffdfff9ffdg10/",
  "9fdg23/dfffffdfdg25/9ffbg38/bg17/9bdg21/bg16/"]

/-- Packed bitset 38 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask38 : Nat := sunMask% [
  "g128/bfbbdffdfd9ffffdffffffbfffbg25/bffffbg12/bfbffdg18/bffdg29/dfffdfffdg55/dfff9g48/",
  "dffffdg32/dg77/bfffbfbg56/bg56/9fbffffffffbdg13/bg91/dfffbdfffdfdbfffbfffffffbfffbg25/",
  "bfffbfbg299/dffff9g48/bfffffffddfdg294/dffffdffffff99fffdg29/bfffffffbfffffffdffffffff",
  "fdfffdg19/bfdg306/bffffffffbffbffffdg33/bfdg32/bg86/dg22/bff9g53/bff9g11/bffdg55/bffbg",
  "56/bbffbg18/bbg26/bg23/bg17/bfffffffbg17/bbg46/dg27/bg43/bffdg23/dg36/bdg104/9ff9ff9ff",
  "dg35/bg11/bffdg10/9fdg23/dg134/"]

/-- Packed bitset 39 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask39 : Nat := sunMask% [
  "g128/bfbbdffdffdffffdffffffbfffbg43/bfbffbg51/dfffdfffdg55/dfff9g53/dg110/bfffbfbg56/b",
  "g56/9fbfffffffffdg13/bg45/9g45/dffffdfffdfdg42/dffffdg62/dff9bfffffdg49/dff9g180/9fddf",
  "9g50/ddfdg307/dfffdg29/bfffffff9fffffffdfffffffffdfffdg328/bg16/dg178/bff9g41/bfffffff",
  "bfff9ff9g11/bffdg96/bbg17/bbffbg46/bg23/bg17/bfffffffbg17/bbg46/dg62/dffffffffbffffbg5",
  "9/dg104/9ff9ff9ff9g35/bfffffffdfff9ffdg12/dg158/"]

/-- Packed bitset 40 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask40 : Nat := sunMask% [
  "g128/bfbfdffdff9g11/9fffbg25/bg17/bfbg54/dfbg17/dg14/bg28/dfff9g48/dffffdg17/dg14/dg77",
  "/bg62/bg56/9fbffffffdffbg13/bg36/dg58/bffffdfdg12/9fffbdg24/bfffbg666/dfffffff9fffdg29",
  "/bfffffffbfffffffdfffffffffdfdfdg290/bg37/bffffffffbffbg73/bg16/dg92/bff9g41/bg14/9g11",
  "/9ffdg42/dfffbffffffffbffbg37/bbg18/bg49/bg23/bg17/bfffffffbfffbg13/bfdg108/dffffffffb",
  "ffdg50/9ffdfffffffdg104/9ff9ff9ffdg17/dg17/9g11/bffdg10/dfdg57/9ffbg38/bg17/dbdg38/"]

/-- Packed bitset 41 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask41 : Nat := sunMask% [
  "g128/bfbffffdffdg11/bfffbg25/bg17/bfbg54/dfbg61/dfff9g53/dg110/bg62/bg54/df9fbg23/bg45",
  "/9g29/dg135/dfdff9bfffffdg49/dffdg36/dfdffdg190/bg306/dfffffffdfffdg29/bg15/dfffffffff",
  "dfdg292/bg37/bg11/bg166/dfdg14/bff9g41/bg14/9g11/9ffdg42/dfffbg49/bg19/bffbg46/bg23/bg",
  "17/bfffffffbfffbg13/bfdg27/dfdg78/dffffffffbffdfbg24/dg23/bffdfffffffdg89/dg14/9ff9ff9",
  "ffdg35/bg14/dg12/dg29/dfdg25/dg59/dbdg38/"]

/-- Packed bitset 42 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask42 : Nat := sunMask% [
  "eec5fef6c7ffe6c5f6ffffffeee7f6efc5fffec7f6f6dff6f7c5ffeec5f6e6e7f6e6c5f6e6cff6e6d7f6fe",
  "cdfffffffff6cfffffd5f7eecdfee6c5fe6ecfdf76cf5f66cf5fffffff66ff5f76cf5f76cf5ffffffff6ff",
  "5f6ecfff77ff5f67cf5f66cfdf66df7feecfdfffffff67cf5f7fff5feeffdf66cffffec4cef6c66ff7d55f",
  "fffffff6fc46f6c447f6c6f6fecfcef6cf4ffecff6fec646f6c4c6fffffff7df57feccfefffffff6cf4fff",
  "d55fffdddff6f44eg13/6d466ffffff66f4466fd4f7ffdefef7df57f6d44e7edf4666f6c666f66666dcc66",
  "7d646eedeceffffff66dfdf7ff757ffddcf66f44eeecfceffffff6fcffeffffffeeecce76c4df77d75ff7f",
  "ffffec44e6ec4ceefcece67c64e66c6ceffffffefeeeeffffffeecfff7fdf5feecdcef6c44fffc4def6c65",
  "ff6c476fffffff6e45ff6c45ff6c656f6ff56f6d4fefeccdef6e656f6c456f6ccd6f6d65efefcdefffffff",
  "6cf5fffd557ffffffffdddf6fc4ee7fe66f6fc4c6ffffff6fe4c66fcff77fc646ffcf66fff44eeffcceffc",
  "f46efc4566fc4f66fd647efcfceffffffefcfcf7fd557efcfceffffffefccfe77c6ffefcccfffffff6fe44",
  "767c45777d646f7cfc6f7c44e6fd44667c64667c4c767c4c66fd646ffcdceffffff6fcf4f7fd557efcdde6",
  "7c44e6ec4cf76f64f66c4f6ffffff66f6f677d75776c64efecf46f6c64e7ec546eecece66c4f677c4c666d",
  "656eeccceffffff66df4f7ff557eecdce66c45effffffffcecg19/66e66776e66ffffffff6c44fefc44766",
  "e667f6c44f66c4d7ffdfdg13/76ef6f7ff557eecdef67cc4g13/67ccd7g12/efcddf77ced7f7fff7ffccdf",
  "6fccd7e7deffefccdf67ccd767ded7efccdfffffff67dfffffffffefdfdf67ccdfffffff7fc6cf6fc556ff",
  "fffffff6666fc6477fce46ffcf46ffcf5e6fc556efcece6fc4cfffffff6fd646efccceg10/5fffd557efef",
  "ee6fc44e7ff5ff77f77g13/77fd77f7ff7777f7f7f7ff77fff57f7ff57777f7f777f577fffdff77f777fff",
  "dfffffffff7ff7ffffdfffffdff77ff7f7efeee76ee6f66ee76ffffff6eff76eeeeeffffffff6ef66fefee",
  "efeee6766ee6666eef666feef6ffe66eefeeeffffff66ef6f7fff77eeefeeeeeeee6ec4de76f65g13/efec",
  "5666e67777f7d7f6cfdef6c45e6ec45666cf5677d557ffc5d666d656eeeefeffffff76cf5fffddffeecdde",
  "66c4fe6ec5cef6c64feeecceffffff66e44667c4c776c6f6f6cf46ffcccefec566eedece66e66667e6efff",
  "ffffeeccceffffff66ef4f7fd557eecdce76c44f6ff4ceffffff66d446ffffff66f546e6d44776df4ef6ff",
  "56f6dc4e6ed446f6d65e66d446ffffff66df46eedddeffffff66df4fffffffeeddce67f64e6edfceffffff",
  "6ed446ffffff6fff4776f4477fd6f6ffdfc6f6ff6e6ed44666df4766df46f6d6c666d656ffdccefffffff7",
  "ffff7fdf57eeddcef6df4eeecccefececfeecccefffffffeeccefecccffffffffecfceffffffeeccceffdf",
  "dfeecccfeecccfeefeceeeccceffffffeecfcfffdddfffffffefccde6efffef6ff5f66ff56ffffff6fff56",
  "66ff5776ff5ff7ff56feffff6eff5666ff7e66ff5666ffd66eff56eefffeffffff66ff5f7ffff7eeffdfee",
  "ffdeg120/6effee77d7df66c4c6ffffff67e4c6f6c4f7ffffffffcfc7f6c4ceffffff77d7d7ffffff66ffc",
  "666f6c6eeccceg12/7fd5f7eecdce66c4fe7ff5dfffffff76c44effffff76e46effffff76c65efffffff6c",
  "4feffffff7ee64e76c44e76cccf76f64ffedcdeffffff76cf4f7fd55ffecdcef6c54f6fcfce76f64f77d55",
  "7ffffff66e44676c5f776c656f6cfc6ffffff6ec4f666c64766cc46ffffffffdfdfeeccceffffff66ef6f7",
  "fd557eecddffecc4e"]

/-- Packed bitset 43 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask43 : Nat := sunMask% [
  "eec5fef6c7ffe6c5f6ffffffe6e5f6efc5f7f6c7f6f6dff6f7c5ffeec5f6e6e7f6e6c5f6e6cff6e6d7f6fe",
  "cdfffffffff6cfffffd5f7eecdfee6c5fe6ecfdf76cf5f66cf5fffffff66ff5f76cf5f76cf5ffffffff6ff",
  "5f6ecfff77ff5f67cf5f66cfdf66df7feecfdfffffff67cf5f7fff5feeffdf66cffffec4cef6c66ff7d557",
  "fffffff6f446f6c447f6c6f6fecfcef6cf4ffecff6f6c646f6c446fffffff7df57feccfefffffff6cf4fff",
  "d55fffdddff6f44eg13/6d466ffffff66f4466fd4f7ffdefef7df57f6d44e7edf4666d64666f66666d4c66",
  "7d646eedeceffffff66df5f7fd757ffddcf66f44eeecfceffffff6fcffeffffffeeecce76c45f77d75ff7f",
  "ffff6c44e6ec44eefcece67c64e66c6ceffffffefeeeeffffffeecfff7fdf5feecdcef6c44fffc4def6c65",
  "ff6c476fffffff6e45ff6c45ff6c656f6ff56f6d4fefeccdef6c656f6c456f6c4d6f6d656fefcdefffffff",
  "6cf5fffd557ffffffffdddf6fc4ee7fe66f6fc446ffffff6fe4466fcff77fc646ffcf66fff44eeffcceffc",
  "f466fc4566fc4f66fd647efcfceffffffefcfcf7fd557efcfceffffffefccfe77c6ffefcccfffffff6fe44",
  "767c45777d646f7cf46f7c44e6fd44667c64667c44767c4c66fd646ffcdceffffff6fcf4f7fd557efcdde6",
  "7c44e6ec4cf76f64f66c4f6ffffff66f6f677d75776c646f6cf46f6c64e7ec546eecece66c4f677c4c666d",
  "656eeccceffffff66df4f7ff557eecdce66c45effffffffcecg19/66e66776e667fffffff6c44f6fc44766",
  "e667f6c44766c4d7ffdfdg13/76ef6f7fd557eecdef67c44g13/67ccd7g12/efcddf77ced7f7fff7f7ccdf",
  "6fccd767deffefccdf67ccd767ded7efccdfffffff67dfffffffffefdfdf67ccdfffffff7fc64f6fc556ff",
  "fffffff6666fc6477fc646ffcf46ffcf5e6fc556efcece6fc44fffffff6fd646efccceffffff7fff5fffd5",
  "57efefee6fc44e7ff5ff77f77g13/77f577f7ff7777f777f7ff77f7f57f7ff57777f7f777f577fffdff77f",
  "777fffdfffffffff7ff7ffffdfffffdff77ff7f7efeee76ee6f66ee76ffffff66ff76eeeeeffffffff6ef6",
  "6fefeeefeee6766ee6666eef666feef6ffe66eefeeeffffff66ef6f7fff77eeefeeeeeeee6ec4de76d65g1",
  "3/6fe45666e67777d757f6cf56f6c45e6ec45666cf5677d557ffc5d666d656eeeefeffffff76cf5fffddff",
  "eecdde66c4fe6ec5cef6c64feeccceffffff66e44667c44776c6f6f6cf46ffcccefec566eedece66e66667",
  "e6efffffffeeccceffffff66cf4f7fd557eecdce76c44f6ff4ceffffff66d446ffffff66f54666d44776df",
  "46f6df56f6d44e6ed446f6d65666d446ffffff66df46eedddeffffff66df4fffffffeeddce67d64e6edfce",
  "ffffff66d446ffffff6fff4776f4477fd6f6ffdf46f6ff6e6ed44666df4766df46f6d6c666d656ffdcceff",
  "ffff77dfff7fdf57eeddcef6df4eeecccefececfeecccefffffffeeccefecccffffffffecfceffffffeecc",
  "ceffdfdfeecccfeecccfeefeceeeccceffffffeecfcfffdddfffffffefccde6efffe76ff5f66ff56ffffff",
  "6fff5666ff5776ff5ff7ff56feffff6eff5666ff7666ff5666ffd666ff56eefffeffffff66ff5f7ffff7ee",
  "ffdfeeffdeg120/6effee77d7df66c4c6ffffff67e4c6f6c4f7ffffffffcfc7f6c4ceffffff77d7d7fffff",
  "f66ffc666f6c6eeccceg12/7fd5f7eecdce66c4fe7ff5dfffffff76c44effffff76e46effffff76c65efff",
  "ffff6c4feffffff76c64e76c44e76c4cf76f64ffedcdeffffff76cf4f7fd55ffecdcef6c54f6fcfce76f64",
  "f77d557ffffff66e44676c5f776c656f6cf46ffffff6ec4f666c64766c446ffffffffdfdfeeccceffffff6",
  "6ef6f7fd557eecddff6c44e"]

/-- Packed bitset 44 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask44 : Nat := sunMask% [
  "efcffffefffff7g15/7fffffffecffff6fff7f7ffffeeeff7fffffff6dff7fffffff6dff7ffdg17/dff7fe",
  "efffffffffefcfffffcg19/dfffffffffcg10/7ff5f6feg10/7df5fffffff6fdfffefcfdg13/7g19/ccfff",
  "ece6ff7fd5ffffffff6fcdfffffffffdg11/cfcffeeff7g19/7ff57ffcdg16/df7g37/76ffdfffffffffdf",
  "fff7fffffeff4fffff5ffffffff7ff7fffffff67ff4fefdg15/7fff7fffdfcg34/dg15/7fffffffd7f7ffd",
  "fffffffff7g34/7fff7ffffdg10/cdfffeeefff7fd77g19/ecfdff6ff7ffffffffeecdffffffffef457fff",
  "ffffffedffffddg15/d557g15/dg13/7g33/cffeffcg11/cffffffffeffeffeg17/7ffdg14/efcfffffdg1",
  "5/7feff7ffffffffdfffffefffffefff6ffff7g11/7ffffff6fdff7ffeg17/dff7ffcfffffffffeffffffe",
  "ffcg14/eg12/dfcffffffffeffeffeg11/edfffffffffeedg25/dfffdfdg15/dfdg38/7d5fffff5dffffff",
  "ff7d5dfffffffffdfdg19/7ffdd7g27/ddg21/dedfffffffffecdg15/dddfffffffeffeffefcfdg21/dfdg",
  "17/effff75g21/deefffff6g10/55g21/d74fffddcg15/df5g16/dfffff77g13/77fdg15/7ff7ffff57f7f",
  "f57g19/77ff7ffffdg17/dfffffdg368/effcfffffffff7f447ffffff77f5d7fffffffedffff6ff77f6fc7",
  "f6ef447g18/66dfc7effddg31/eg28/7ffffffffdefffffff7f6ff6fefff57fffffff6ff67ffffffe7d657",
  "ffdfcg15/df57ffdddfffffffefcffffecfdg14/eeg16/eefffffffffeeefdffffffffeg11/effffefcfdg",
  "15/dfdg304/ddg34/dg35/dg22/ecg10/cedfffffffffccg16/dcg11/ecfffddg16/dd5fffefefffffffef",
  "effffef66g13/76e6fffffffffeeffffeefeffffffffefefffffffff6fe7g38/eefffffffff"]

/-- Packed bitset 45 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask45 : Nat := sunMask% [
  "fffffffeg21/7fffffffeeffffffff7g23/7fffffffefff7g23/7feeg17/eg29/eg39/efffffeg17/7g24/",
  "eef7ff7ff7ffffffffeg53/7ff77ffeg58/6g17/7g35/7ff7feg17/7g60/7g83/eeefff7fff7g19/eeffff",
  "6g37/eg23/7g31/7g66/eg17/7g43/eg17/efffffeg32/7ffeg23/eg19/eg29/eg37/eg239/efffffffeg4",
  "8/77g22/effffff7g98/7g17/7ff7g446/7f66ffffffff7f7f7fffffffefffff6ff7g32/6ffe7eg113/eff",
  "eg544/eeg10/eeg10/eg30/eeg27/efeg14/ef66g14/6eefffffffffeeffffeefeg62/eefffffffff"]

/-- Packed bitset 46 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask46 : Nat := sunMask% [
  "g128/cg29/cg28/7df5fffffff6fdfffefffdg13/7g25/ee7ff7ff7ffffffff6fcg22/efeg26/7ff77ffcd",
  "g16/df7g38/6g17/7ffffffffeg25/77ff4fefdg15/7fff7fffffcg34/dg15/7g67/dg16/eefff7ff77g19",
  "/ecfdff6ff7g22/757g32/d75g30/7g33/eg32/eg17/7ffdg262/dg60/dg10/dg21/7ffdf7g80/dddfffff",
  "ffefffffefcfdg21/dfdg17/effff75g21/deefffff6g33/dfcfffdfeg40/77g14/7fdg15/7ff7g31/77ff",
  "7g22/dg387/7f66ffffffff7f5f7fffffffedffff6ff77fffeg26/66fff7effdg79/7g19/7ff77ffffffe7",
  "d657ffdfdg15/df5fffdddg15/dg77/dg17/dg342/dg58/ecg10/cedfffffffffeeg16/ddg11/ecfffddg1",
  "6/dd5fffefeg16/66g14/6eefffffffffeeffffeefeg20/6g41/eefffffffff"]

/-- Packed bitset 47 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask47 : Nat := sunMask% [
  "fffffffeg29/efffff6fffff7g29/6g29/eeg47/eg10/7ffff6feg21/efffffeg17/7g27/6ff7ff7ffffff",
  "ffefeg27/eeff7g19/7fff7g22/7g37/76g23/effefffff7g20/7ffffeg17/7fff7fffffeg134/efefff7f",
  "ff7g25/6g11/eeeg23/eg23/7g31/7g36/eg23/efffffeg17/7g43/eg17/efffffefff6ffff7g18/effff7",
  "ffeg23/eg16/effeg14/eg14/eg37/eeg89/7f7fffff7g112/eg27/eg56/77g22/effffff7g10/77g47/7g",
  "37/77g17/7ff7g448/66ffffffff7fff7fffffffefffff6ff7ff6g29/6ffe7eg89/eg23/effeg544/eeg10",
  "/eeg10/eg30/eeg23/7fffefeg31/77g94/"]

/-- Packed bitset 48 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask48 : Nat := sunMask% [
  "g120/efcfffffdg29/eg15/6feg21/efdfffefdg15/7g19/ccfffffe6ff7ff7ffffffffefcg22/cfeffeef",
  "f7g19/7fff7g20/df7g38/6g26/efffff7g19/e7ffffefdg15/7fff7fffffeg61/7g67/cffffffefff7ff7",
  "7g20/effff6ff7ffffffffeefdg29/dg15/d55g16/dg13/7g36/effcg26/eg17/7ffdg304/d5fffff5dg21",
  "/dfdg19/7ffddg63/edg26/eg31/dfdg17/effff7dg22/eefffff6g10/55g22/76fffdfeg15/df5g22/77g",
  "14/7fdg15/7ff7ffffdff7ff57g46/dg374/effcg11/64ffffffff7ffd7fffffffefffff6ff7ffffdg26/e",
  "6fff7ffffdg31/eg38/eg14/effff7g18/e7f6ffffffeg18/7g12/efcfffffdg16/eg18/efffffffffeeeg",
  "22/effffefcg17/dg306/ddg70/dg22/ecg10/eeg10/cdg29/ecfffdg17/df5fffefeg32/7g94/"]

/-- Packed bitset 49 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask49 : Nat := sunMask% [
  "g120/6fcfff7fdfffe7ff7ffffffffeff7fffffff76cf7g11/7ffeeg15/66ffff66df7fefcg15/7g20/cff",
  "ffee6ff7fd5ffffffff6fc57fffffff6fef7feefefffcf4ffeeff7g19/7df57fffcg16/dd7ffffffff6fc5",
  "g25/66ff5g14/7df57ffd75fffff57fffffff7f66766fec777d6f7efdg15/7ff757ffffef66f64g25/eeec",
  "dfffffff77d75fffffffffdf5f6ee4cg10/ecf77d7dfffffffefeeeg15/df7ffecfcff6e67fffc4fffffed",
  "ff7f477fffffff7f57ffffffff6cf57f6ff5ffffffffeefdffffffff7f657f6dcdg10/cdg16/55ffffffff",
  "fdddfeffcff7ffeffeffdf7ffffff6ffcf7fffffffffef7fffff7ffffffeffcg11/cg14/eg17/7ffdffeg2",
  "59/dfdg25/77f77fffffffffd57ffff55ffffffff7d55f77d5ffffdfdg19/7ffd57ffffff77dd5g17/dg33",
  "/ccffefecdfffffffffccdfefdfdfeffedfefccdg19/efdfdfefccdfffffff7fffeffff55g10/67fffffff",
  "ffcecfffcf4fffff5f7fe55g10/4cfffffffffd64fefcecg15/d55fefefef6fe67f7fffff7ff77g13/77fd",
  "77ffffff77f7f7f7ff7ffffdff7ff577fffffff7f577ffffff77f777g21/dfffffffff7ff7g241/efcffff",
  "fffffeffccffffffffeecdffffffffecefffecfefffcccffeefefffffffffeeefeffeefffffffefccdg15/",
  "ddffeecfcffefccf6ff4ffffffffe7fc4fffffff77f557ffffff76df4ff6ff57ffdc4f7ff757g18/66dff7",
  "fffddg19/eedfcf6ff66f6g37/d6f7ffdfc7fffffffffc47fffffff7df47f6d6f766d657fffccg13/7fdf5",
  "7eedfcff6ff4fefcfffffcg16/eeg16/eefffffffffeeeg11/efffeedfffeeffffefcg17/dfffffffffefe",
  "fff6g11/e7fff7g18/76fffffffff7ffffff6ffff7g12/66fff76effffeg17/7ffff7ffffffeeg124/7fff",
  "fffff7dffff5d7ffffff77f7f7g16/d7fff5dg19/7fffd777ffd7fffddg16/5f7ffffff77f5g26/7fe4fff",
  "ffffffec65fffffffffc4g15/7cf4f76fccf76f64fffdcg14/7fd55fffefeff6cf4f6fefff7ffeg14/67e6",
  "7fffffff76fffffeefeffffffffefefffffffff7eeg38/eeefffffffff"]

/-- Packed bitset 50 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask50 : Nat := sunMask% [
  "g126/7fdg69/7fdfffefcg41/ee6ffffd7ffffffff6fcg22/cfeg26/7ff77fffcg57/6g17/7ff7g23/efff",
  "fffff7ffffefdg60/dg101/effffff77g25/6ff7g22/657g15/eg47/dg53/cg14/eg23/eg259/dg41/d5g2",
  "8/dg55/dg33/cdg16/dddg13/efcddg21/dfdg13/7fffeffff75g27/ef6g33/d75fefcecg19/efefeg13/7",
  "ff77g14/7fdg15/7ff7ffffdg26/77ff7g413/6ffffffff7fdf7g13/eff77g30/77fff7g83/7g20/df57ff",
  "fffff7d757fffedg39/cg17/eg16/eeg41/cg111/7g307/ecg22/ccg16/dg13/dfffdcg22/efeg13/7ffeg",
  "15/7eeg15/eefeg22/eg38/eeefffffffff"]

/-- Packed bitset 51 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask51 : Nat := sunMask% [
  "g132/efff7g35/7g19/6fffff7fff7g46/e6fffff7g62/7fff7g31/7ff7g53/7g20/6fff7fffff7g88/7g1",
  "6/eef77f7g33/eefeff7f77g10/efffff677g55/6feg50/7ffeg59/eg38/eg302/77g19/7ff7g42/7g51/e",
  "eg20/eg173/7ff77g67/77f777g34/7g253/effeeg34/eg17/eefeffeg32/eeefeg19/efff6g173/eff6f6",
  "f7fff777g24/eeffeg15/eg63/eg59/eg59/66ffff7g178/7g152/e6g20/77ffff77f77g27/efeff7g10/7",
  "g113/"]

/-- Packed bitset 52 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask52 : Nat := sunMask% [
  "g120/efcfff7fdffff7ff7g11/7fffffffffeg17/eg21/6fff7fefdg36/dfffffe6ff7ff5ffffffff6fc57",
  "fffffffefeg10/cffffeeff7g19/7ff57fffeg30/5g26/effdg21/dfffffff5g19/7fffffefdg25/efffff",
  "dg55/7g67/cdfffffefff7ff77g20/eg16/eefdg28/eg29/ddffffdg13/7fffffffffef7g24/effcg26/eg",
  "326/5fffff5dg21/dfdg34/dg52/ccg26/effeffefeg23/dfdffffddg11/effff7dg22/eeg17/5g23/6fff",
  "cecg28/77fffffff7ff77g14/7fd7g22/dff7ff57g59/7g361/effdfffffffff7fe4g11/dffffffffeg13/",
  "cff7fff57g18/66fff7ffffdg25/7ff77feg38/eg17/ee7g18/effefffffeeg31/efdfffffdg16/eeg27/e",
  "eeg21/eeffffefcg50/7g41/7g18/7g212/dg36/dg28/dg28/edg10/eeg10/ccg26/7ffe4fffdeg24/efff",
  "ffdg26/7f77g91/"]

/-- Packed bitset 53 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask53 : Nat := sunMask% [
  "g128/dg16/eff7fffffffffeg33/efffffe6ff7g40/cfffffe6ffffd5ffffffff7fdf7fffffff6fef7g37/",
  "7ffd7fffeg27/7ff5g25/eeffdg21/dg21/6ffff77fdff7eg29/67ff5g37/7fff7g31/7g49/eeg11/777ff",
  "fffff7ff7fffffffffef77g33/eg11/eg28/dfdfffffff7g10/7ffffff7ffff7g381/5g20/7ff7ffffdfdg",
  "33/dd5g17/dg33/ccg20/efffffeffedfeffeg20/efdfdg17/effff5dg22/eeg41/6ffffecg27/eeffffff",
  "ff7ff77g13/77fd7fffffff7ff7g11/dg26/77ff7g32/7g364/effcg12/4g10/ddffffffffeg12/ddg26/6",
  "6fff7ffffdg25/6ff6g77/7f76fdf57ffffcg21/dfdg15/dg16/eeg45/efffffeeffffeg35/eg35/76g34/",
  "6fffff6effffeg29/eg176/dg30/dfffffdg28/dg28/e5g10/e67fffffffffc4g29/e4ffffeg24/efffcfc",
  "g25/77f77fffffff77g82/"]

/-- Packed bitset 54 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask54 : Nat := sunMask% [
  "g120/efefff7edffff7ff7fffffff6eff7ffffffffeeg10/6ffff7fffffffff7g13/e6ff7fffdg15/7fff7",
  "g15/ccdeffde6ff7ff5ffffffffefc4efffffffeeefefffffff7cfffffeffefffe4g14/7ffdffffffeffff",
  "ffffdfffffff5fffdddg31/eeg23/6dffffeff6fffffeg14/7g17/edfff7fff7fffffeg35/dg25/7g43/dg",
  "11/dg11/cfdefefefff7ff76fffffffeeg11/effef6ff7ef6f7fefeefdg20/7d6dfffffdeffffffffdfdff",
  "ff55g13/efeg14/6ffffff6feff6g23/eefffceffef5g13/efdfcfffdffeg10/cf7fffdfffcfdeffffffef",
  "ccffffdfffffffdfffffffefecdg10/effffefffffedffefffdfffffdg13/efdfdfffeg18/dffffcdg15/e",
  "ffeffffffeffffffeeg12/efeffffffffeeffefeeffeefefeg13/eeg77/eeeeffffffff6d5ffeff4cg21/d",
  "fdg14/effeffff5dffeefeg57/edffffffffeffeg14/effeg16/dg11/dfdg16/6effff7dg22/eeeffff6ef",
  "ffffffff55fefefdg16/76effffceg15/55fffeffefffffffffdff7ff77g13/77fd7g14/7ff7ffffdg11/7",
  "g41/dfffffdg13/eg18/7fff77g14/ef6ffffffeffff67ffef6g13/efff66ffffeeffffffefefef7fff7g2",
  "53/effcdg10/64ffffffff7ff57fffffffefffef6ff7ef6fdfeffffdffff67g13/e6ff66ffffdeffffffee",
  "ffeffffffffefdceffffffeg14/eeeffffffefffe7fffffffffefffffffef6fffeeff6feefffeg13/e6f6f",
  "fffffeeg17/7g12/effffeffdg16/eg18/effeffffffeeeg21/eefffeffcfffffffffeeeg312/dg12/dg17",
  "/dg40/ddg19/7fec7fffffffffeeg10/cdffffffff7feeg17/e4fffdfdfffffffffcfcf7fff5fffefeg31/",
  "77ff7g14/7g10/7fffff7ff77g55/"]

/-- Packed bitset 55 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask55 : Nat := sunMask% [
  "g145/eg11/eeg10/eg28/eg23/7fff7g22/e6ff7ff7ffffffffefeg28/effeg19/7g26/7g62/effffffff6",
  "g20/7g22/7fff7fffffeg136/efff7fff6g20/effff6g11/eeg24/6fffffffeg15/7g31/6g35/eefffeeg1",
  "8/efffeffffffeg12/7g43/eg17/efffffefffeg23/efffffffeg23/eg19/eg14/eg12/efeffffffffefff",
  "effeffeg18/eeg97/7g47/7g143/6fffff7g23/efeffff7efffffffff77g24/eg21/77g37/77g17/7ff7g4",
  "48/66g20/efffef6ff7efefffeg25/6ffe7fffffeg77/efffffeeffffeg18/effeffffffeeg55/eg18/eff",
  "effffffeeeg22/efffeffeg419/eeg10/eeg10/eg30/eg24/7fffefeg31/77g94/"]

/-- Packed bitset 56 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask56 : Nat := sunMask% [
  "g120/efefff7g17/7eg11/eeg10/6ffff7g23/e6g22/7fff7g15/eefefffe6ff7ff5ffffffffefcdffffff",
  "ffeeefefffffff7efffffeffeg19/7ffdg23/7g38/eg23/effffffff6g20/7g22/7fff7fffffeg35/dg25/",
  "7g67/effefffffff7ff76fffffffeeg11/effeg13/eefdg22/edg17/dffff55g13/eg16/7ffffff7ffff6g",
  "23/eeffffeg42/7g10/effffffefeg23/eg27/eg23/eg210/7f5fffff5dg23/dg22/5g64/edg26/effeg30",
  "/dg17/efffffdg23/eg17/5g23/6fffffdg17/5g16/dff7ff77g13/77fdg23/dg53/dg374/effcg11/64g1",
  "1/d7fffffffefffefffffff6fdfeg24/e6fff7ffffdfffffffeeffeg19/eg38/efffffffffefffeeffffeg",
  "18/eefeg38/effffeg19/eg28/eeeg21/eefffeg327/dg71/dg20/7feg11/eg11/edg29/ecfffffdg11/df",
  "ffff5fffffeg31/77g28/7g65/"]

/-- Packed bitset 57 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask57 : Nat := sunMask% [
  "g120/eg12/7ff7fffffffeeff7ffffffffeg11/eg28/e6ff7g23/7g18/effff6ff7ff7ffffffffeffeffff",
  "ffffefffeg37/7g26/7g187/7g69/dffffffff7ff77fffffffeg23/efffffeffdg41/dffff55g30/7fffff",
  "f7g77/7g17/effdg20/effdg26/eg23/eg198/eg11/effffeff5cg46/5ffffffeg119/dg17/efffffdg41/",
  "5g23/6fffffdg17/5g16/dff7fff7g13/77fd7g76/dg67/effff77g18/efff66g12/efffef7fff7g253/ef",
  "fddg11/4g20/efffeg16/dg19/e6fff6ffffdfffffffeeffeg10/dceffffffeg52/eeffffeg18/eg41/eff",
  "ffeg19/eg28/eeg22/eeg424/7g77/7fff7fffffeg31/77g28/7g65/"]

/-- Packed bitset 58 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask58 : Nat := sunMask% [
  "g120/eeefffffff7ff6ff7fffffffeeff7ffffffff6eg10/effffeeeg15/efffffe6ff7g38/efcdefff66f",
  "f7f75ffffffff6fc46fffffff6f6f6fffffff7g29/7ffd7fefeg30/4g175/7g17/7g49/ecdefffffff6ef7",
  "6fffffff6ef5fffffffffeef6fffffff6f6fefeefdeg15/efffffffffefefeg27/ddfffffff7fff7fffffd",
  "7ffffff7fffd7ffffff7g45/dfffffdg23/dg283/76e6effffffff6f4ffefe44g13/6ff6ffffffdg25/eff",
  "fefffec4g51/ecffefeeg14/6ffff7effed7g24/efffdf6fecdg11/efffffdg23/eg15/ef5g23/6fffffcg",
  "27/ef5fffffff7ff77g13/77fd7fffffff77f7g11/dff7ff57g20/7ff7g35/7fffffef7fff7g13/6ffffeg",
  "23/effff67g12/6fffffffff66effffeg36/7fff7g13/efff76ffffff7ffff7fffffff6ffff6eg21/6e6ff",
  "56g24/efffdf7g125/effccffffffff6fe4ffffffffeffcefffffffefffefffffff7fdff7fff57g18/e6ff",
  "f6feffdeg18/effdce6ff67feeffeefffffffff7eeg21/7fffffffff6fffe7ff7eeg15/7f7efffffffffee",
  "g30/eefefefffefffeeffefffffffefcg26/eeeeg14/efffffeefeffeeeeg26/efecffeffffeg11/6g18/7",
  "7g16/efff56g12/6ffff6efff56eg29/efffdg121/eeg11/efeefffffffeffeeg20/efcg26/eeffcfffffd",
  "g25/effcfffffddg10/eefffffff7fefffffffff7feg11/e4g23/efffffe4ffffeg23/defffe5cg14/7f77",
  "fffffff77f77fffffff77g16/7ff7g62/"]

/-- Packed bitset 59 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask59 : Nat := sunMask% [
  "g120/efeg10/7ff7fffffffeeff7ffffffffeeg10/effffeeeg15/efffffe6ff7g40/cfffffe6ff7ff5fff",
  "fffff6fc5ffffffffefefffffffff7g29/7ffdg35/5g175/7g17/7g49/eg10/7ff77fffffffeeg11/eg16/",
  "eefdg16/eg41/ddfffffff7g10/7ffffff7ffff7g379/7f5fffff5dg13/7ff7ffffffdg34/ddg51/ecffef",
  "eeg14/efffffeffeg30/dfeffcdg11/efffffdg23/eg15/ef5g23/6fffffdg29/7fffffff7ff77g13/77fd",
  "7g22/dff7ff57g59/7g361/effcfffffffff7fe4g11/dffffffffeg11/7fdffffffdg19/e6fff7ffffdg23",
  "/cf6ff67feg48/6g25/7f7eg41/eg24/eg28/eeeg15/efffffeeg34/efffffeg16/7g41/7g12/6ffff7eg3",
  "5/eg176/dg30/dfffffdg28/dfffffdg20/7feg11/eg11/ecg23/efffffe4g29/efffffcg25/77f77g91/"]

/-- Packed bitset 60 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask60 : Nat := sunMask% [
  "g133/6g10/eeg11/6eg15/eeeg21/e6ff7g40/cfffffe6ff7ff5g20/6fef7g37/7fff7g34/7g175/7g17/7",
  "g49/ecg22/eg11/eef7g13/eefdg16/efffffffffefeg29/ddfffffff7fff7ffffff7g10/dg83/dg283/76",
  "e6g11/6ffeff44g13/6ff6g36/efffec4g118/ddg11/efffffdg39/ef5g23/6fffffcg27/ef7fffffff7ff",
  "77g25/77g19/57g20/7ff7g533/eg40/7eg16/7f7efffffffffeg34/efffffeg15/eg28/eeeeg14/efffff",
  "eefeffeeg34/eg16/7g18/7g35/6ffff7efffffeg29/eg213/dg28/dg18/efffffffffeg11/eg11/e6g29/",
  "e6ffffeg28/efcg14/7ff7g19/77g19/7g62/"]

/-- Packed bitset 61 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask61 : Nat := sunMask% [
  "g120/eeffffffff7ff6ff7fffffffeeg11/6g11/eg28/e6ff7g38/efffeffff6ff7ff7ffffffffeffeefff",
  "ffff6fffefffffff7g29/7g38/6g175/7g17/7g51/dffffffff7ff77fffffffeg15/7fffffff6f7fffeffd",
  "g58/ddfffffff7fff7fffffd7g18/7g75/dg283/76f7fffffffff6f7ffeff5cg53/effffdcg118/ddg11/e",
  "fffffdg41/5g23/6fffffdg29/7fffffff7fff7g25/77f7g84/eg48/effff77g12/7fffffffff6g277/eff",
  "dcffffffffeff4g20/efffefffffff7ffffffffdg19/e6fff6ffffdg22/dcefff77g54/efffffeg17/7g42",
  "/effffeg19/eg28/eeg22/eeg34/eg22/6g18/7g40/eeffff6g30/efffdg209/dg34/dg32/7g45/6g34/de",
  "g14/7g22/77g16/7ff7g62/"]

/-- Packed bitset 62 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask62 : Nat := sunMask% [
  "g130/7ff6ff7fffffffeeg11/6eg10/eg28/e6ff7g38/efefffff67ff7ff7g20/6f6fffffffff7g29/7g38",
  "/7g193/7g51/dg20/eefdfffffffffeef7fffffffefefffeefdg16/eg41/ddfffffff7fff7fffffd7g10/d",
  "g83/dg284/6e6fffffffff6f6ffefe4cg49/efffeffffddg78/7fffff7g30/7ffddg17/dg39/ef5g23/6ff",
  "fffdg27/ef5fffffff7ff77g25/77g19/77g67/7g17/eg47/7g96/efffffeg23/eg32/dg263/eg60/7g43/",
  "efefffffefffeg11/eg29/eeeg21/efeg34/eeffeg16/7g18/7g41/effff7g30/efffdg121/eg26/eg21/e",
  "feg26/eeffefffffdg25/effcfffffdg12/efffffffffefffffffff7feg11/eeg29/e6g33/efeg14/7ff7g",
  "19/77g19/7g62/"]

/-- Packed bitset 63 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask63 : Nat := sunMask% [
  "913bf19f93f59b9bf9ffffff9311f9fffffff1b1f1ffffff9115f1b9f9fdffffffff9df9ffffffbf19f3d5",
  "f7g20/dd5ff59111f1df755f9fbf1f80304fffffff80201fffffff82200fffffff80201f8020cg19/a22f2",
  "fb3f33g26/1200fc020313f3315001149ffffff8400f1fffffff03001ffffff0001f9g12/af8c8bfffffff",
  "1488100f21g21/03010000111220111f0f31121151ffffff1200f1ffffff5665f5fffffff7555f120055ff",
  "ffffbfaefbffffff3a08f11af31g25/120011ffffffbfaaabg12/2f2a33ffffff6f2223ffffff3f3f332ff",
  "267ffffffffaeabffffffffba272ff22g19/ef2b23fffffff0200fff120df45445fffffff00515fffffff0",
  "2805fffffff00015f00245ffffffff8f8dg13/afa8g20/80f0fff441580a01d3f2237f41155ffffff00001",
  "dffffff806015g12/0048f5ffffffafaebfffffff20ff1540f21g19/c81315222237g240/22eaf3ffffff0",
  "45051g18/006009ffffff00d0110f444dffffffefcccfffffff20480300f20g19/c843011f4041ffffff1f",
  "1f11111dd1ffffff111d59g18/3f3fb31f1d55g18/311d1511ff1g19/d91f11111d11f4ff4fff66cff555d",
  "g20/4744g10/cdff44f4fffffffffcccffffffff54d4ffcfecg20/c475ff4c44fffffff1fc301g12/10813",
  "1ffffff3fa181ffffff108113308145ffffffbf8d8fffffff30894135f31g19/df8b0130af012222ff1f02",
  "ff4090ffffffff0000fffffffff02fffffffff0000ff1131g10/8cffffffff3f19ff03f2g20/c987ffffff",
  "ff55f445fff645f4ff45ffffff5ffc75ffffff54f445ffffff74f45554f4c5fffffffffccdffffff74fc45",
  "54f64g19/dcf74554f5f5002015ff5f5522baf3ffffff10041fffffff4f6455ffffff88f899000075fffff",
  "faf8c9bg12/00f21g20/a233300501120f4053f2627g12/000415ffffff002405ffffff111515555f55g24",
  "/50f65g19/e8170d00f605102f2d1f0ff1001f41g18/00af01ffffff224ff9f00f45ffffffef8f9dffffff",
  "2f0f0589ff8g19/c88f01fffffff834851f06852237efffffff000495fffffff42495ffffff6446d50004c",
  "5ffffffaf8c8fffffff200c9500f69g25/3377f7446445ffffff223263g18/086001ffffff222233800445",
  "ffffffeffccdffffff20884102fa0g19/c803810008012220011f12f14554c5ffffff080011ffffff00200",
  "1ffffff000f118888cdffffffaf9c89ffffffafa88bg24/c8f30100f0010068011ff2010810c1ffffff010",
  "091g19/0001144444fffffffefcecfffffff200f0111f31g19/c84f09c8f4f1f12f31ff22f3101065fffff",
  "f1201f1ffffff9a6021ffffff100031b00265ffffffffccedffffff30f82110f2g22/0329100fa10f2009f",
  "fffff029049ffffff511199ffffff00b109g12/22226g19/200809a6f22g25/000009"]

/-- Packed bitset 64 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask64 : Nat := sunMask% [
  "9133f19f13f59b9bf9ffffff9311f9fffffff131f1ffffff9115f1b9f9fdffffffff9df9ffffffbf19f3d5",
  "f7g20/dd57f59111f1df755f9f3f1f80304fffffff80201fffffff82200fffffff80201f8020cg19/a22f2",
  "fb3f33g26/1200f4020313f3315001149ffffff0400f1fffffff03001ffffff0001f9g12/af8c8bfffffff",
  "1488100f21g21/03010000111220111f0f31121151ffffff1200f1ffffff5665f5fffffff7555f120055ff",
  "ffffbfaefbffffff3208f112f31g25/120011ffffffbfaaabg12/2f2233ffffff6f2223ffffff3f3f332ff",
  "267ffffffffaeabffffffff3a272ff22g19/ef2b23fffffff0200fff120df45445fffffff00515fffffff0",
  "2005fffffff00015f00245ffffffff8f8dg13/afa8g20/80f0fff441500201d3f2237f41155ffffff00001",
  "dffffff006015g12/0040f5ffffffafaebfffffff20ff1540f21g19/c81315222237g240/2262f3ffffff0",
  "45051g18/006009ffffff0050110f444dffffffefcccfffffff20480300f20g19/c843011f4041ffffff1f",
  "1f11111dd1ffffff111d59g18/3f3fb31f1d55g18/311d1511ff1g19/d91f11111d11f4ff4fff66cff555d",
  "g20/4744g10/cdff44f4fffffffffcccffffffff54d4ffcfecg20/c475ff4444fffffff1fc301g12/10813",
  "1ffffff3fa181ffffff108113308145ffffffbf8d8fffffff30894135f31g19/df8b0130af012222ff1f02",
  "ff4010ffffffff0000fffffffff02fffffffff0000ff1131g10/8cffffffff3f19ff03f2g20/c907ffffff",
  "ff55f445fff645f4ff45ffffff5ff475ffffff54f445ffffff74f45554f4c5fffffffffccdffffff74fc45",
  "54f64g19/dcf74554f5f5002015ff5f552232f3ffffff10041fffffff4f6455ffffff88f899000075fffff",
  "faf8c9bg12/00f21g20/a233300501120f4053f2627g12/000415ffffff002405ffffff111515555f55g24",
  "/50f65g19/e8170d00f605102f2d1f0ff1001f41g18/002f01ffffff224ff9f00f45ffffffef8f9dffffff",
  "2f0f0589ff8g19/c80f01fffffff034851f06852237efffffff000495fffffff42495ffffff6446d50004c",
  "5ffffffaf8c8fffffff200c9500f69g25/3377f7446445ffffff223263g18/006001ffffff222233000445",
  "ffffffeffccdffffff20084102f20g19/c803810008012220011f12f14554c5ffffff000011ffffff00200",
  "1ffffff000f118888cdffffffaf9c89ffffffafa88bg24/c8f30100f0010060011ff2010010c1ffffff010",
  "091g19/0001144444fffffffefcecfffffff200f0111f31g19/c84f0940f4f1f12f31ff22f3101065fffff",
  "f1201f1ffffff126021ffffff100031300265ffffffffccedffffff30f82110f2g22/0329100fa10f2009f",
  "fffff021049ffffff511199ffffff003109g12/22226g19/20080926f22g25/000009"]

/-- Packed bitset 65 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask65 : Nat := sunMask% [
  "g120/dffdffffffffcffcg20/dfecffffffffcfed7fcfecg20/efff6fffff7g27/ee6ffff4fffff77ffff5",
  "5g20/cf447fffffffff7g27/7ffe7f4f65g26/4fc57g12/5fd777g32/d75g15/eeffffffff7efef7feg28/",
  "76f677g36/7ff77fffffff7fff7feffeeg10/eeg13/efff7g21/eg11/e6ffffde4fffd777g19/cee6g29/c",
  "g14/effcg20/dcfcffff757cffcff7ff67fffdddg19/dff4f7g12/cfdcffffffffeffeffffffff6fff7f4f",
  "ff5g19/cfffff6ff677g288/5fd557cfcccfffffffefcdcg37/cfcfcf7fec47g12/dfdfdg31/7ffff7dfdd",
  "dg19/7fff775dff5g19/dddfdg15/e6efffd5dg20/cf44g10/ddffeefeg10/ccg11/6ffcfecg21/effffce",
  "cdfffffff5ff77g25/7ff7e7ffffff5ff577fcfdeg10/defffffff76ff6775g22/dfffef74ff77g240/4fe",
  "fffffffff6g23/5fefffffffffcfffdffcefffffffffefcg15/44ff5g21/effff4ff5feffcff7ff66g25/7",
  "cf447g13/ddfdg25/74f65g19/eddfcf66f6ff5fefffffffff4fdf47g18/5fef47ffffff6fefffffcfcfff",
  "ffffefcfdfffffff6fff77cdffcg19/cdcfcg10/cffdfcg39/efcfffceceg10/cdffffffffeefefffffeg3",
  "2/4ff6ffffffff6fffeg19/5cf4cg13/cfffcg19/6efeff4efeg20/ddffdfe4fcff7fe5ffffffff4ff5g20",
  "/dfe54g13/ceefcfffffffeffdcfffffffefffeg25/cdffcf64f74ffffdffffffff5ff5d7g33/557g24/77",
  "ff7755f75g19/ddffdffdf5f7ffffffffe6ffffdf67g19/eef6fffffffffc577fdceefffffffffcfefffff",
  "fff6fe6ff6feg22/cfeff4efe74fe4ffffffff6fd46g19/dff77g13/eeeeeg20/6fe7fe6f66g25/66ef6f"]

/-- Packed bitset 66 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask66 : Nat := sunMask% [
  "g132/eg25/eg13/7g77/7fffff7g20/efef7g37/7fff7g31/6fe7g52/77g16/eg13/7g30/76f67g41/7g11",
  "/7g16/eeg39/eg11/e6fffffeg27/eeeg86/7ff6g29/6f7g27/eg408/7g247/7fff7g25/7ffff7g37/7fff",
  "7g30/7fff7g241/efefffffffffeg25/eg27/efeg41/efffffffffeffeg32/7fff67g94/67g48/eg16/7g2",
  "4/efffeg15/eg59/eg51/6g11/eg23/7ef7g38/7g35/e6ffff7g11/eg53/efffeg37/efffef66ffeg16/7f",
  "7g33/777g24/77g37/7g10/e6g27/eeg12/7g16/eg10/7g30/effff6efff6feg36/7g39/7g34/efefef"]

/-- Packed bitset 67 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask67 : Nat := sunMask% [
  "g120/dg11/eg25/eg39/efff6g40/cffffff7ffffd5g20/efef7g37/7ffe7fefeg27/6ff5g51/dg18/efff",
  "fffff7ffef7g30/7ff67g41/7g81/eefffffe7g26/eeeg30/dg14/eg32/dfdffdff7fff7ffffdg25/7g46/",
  "dg19/dg302/5g16/cdeg37/efdfefffec4g17/dg67/dfffdg41/effffddg23/eg28/dcg11/6fffffcg27/e",
  "ddfffffff5fff7g25/7g14/dg17/dffffffff77ff7g25/dfffff77g244/efefffffffffeg25/eg27/efeg1",
  "5/eg30/eg124/dg11/7fff5g23/77g26/dfdfffffff7fff77ffffdg21/dfdg10/effdfdg69/eefefffffeg",
  "32/cg11/6g23/7g41/6effffeeg22/dfffffeeg139/ddg34/5g26/77fff7dfffdg19/dfffdffff5g18/eg2",
  "1/ef7fffffffffd5g16/cfeg10/e6ffffeg22/dfffffefefdg38/7g39/6fe7feefeg27/eef7f"]

/-- Packed bitset 68 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask68 : Nat := sunMask% [
  "g120/dffdffffffffeffcg22/eeffffffffdfffffcfedg20/efff6fffff7g40/77ffff5g21/ef6g42/e7fd",
  "g46/7ff7f7g32/dg17/eeffffffff7ffef7g75/7g14/efffeg10/eg53/efffffe6g26/efeg45/effeg21/d",
  "fffffffffdfffff7ff77fffddg23/7g38/7fff7f7fff5g19/dg304/7efeeefffffffefeg65/dg33/7ffff7",
  "dg29/dfffdg161/7g44/dfdg11/dg12/7ffdg276/eg35/eg16/deg11/eg15/7effdg165/dff7g30/7fffff",
  "ffdfdfffffffffdg13/77ddffdg20/ddfdg10/dg46/dg30/efffffeg35/effffffff7g23/7ffeeg37/7efe",
  "ff7efeg20/dfffdg130/dg80/5df77g19/ddg24/dg23/eg42/eg38/dg11/6ff6g23/77g38/efe7feef66g3",
  "1/"]

/-- Packed bitset 69 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask69 : Nat := sunMask% [
  "99fffb9fffffbf9ffbg30/df9ffbbg13/bffbffffffbfbffbddg22/dddfffffffffdffdffffbfbfbfbdg20",
  "/9fbdffffffffdfffff9fbdg20/bfbfbg37/ddfff9bfbfffbf9df9g20/bdg10/9g32/bfdg27/9g12/dffff",
  "dfffffdg32/dg75/bfbg29/bg32/bg49/bbfffffdfbfffdffdg20/bfbg30/dg37/b9fffffffff9fbfffbfb",
  "fbfffddfdg18/9ffdg14/9fdg21/bfffbfdfffbg19/df9ffdg372/9f9fb9bf9dg34/bfbbdfddg20/bfbfbg",
  "168/dg40/bff9fdg11/dg15/dffbg271/99bfffffffffbfbg33/dfffbff9bg11/dg15/ddffbg20/bbfbfff",
  "fffff9fdg51/dg29/dg23/9ffbdfffffffdfffdff9ff9ff9ff9g20/bfbg12/bfb9g11/9ffdffffffffbfbf",
  "ffffbg20/9ffbfffffffffbdff9fdfbdg26/bfbg37/bfbfffdfffbg43/bg26/dbg11/bg16/dffffffffbff",
  "fffdfffbg19/dbdfbg22/dg23/dg14/dffdffffffffbffdfbffffffbffffbg24/ddfffbfffffffdfdfffff",
  "fffbffdg38/dddg27/ddg23/ddffdg20/9ffdg35/9f99g11/dg41/bff9ffffffdfbff9g32/bfbg39/bfbbf",
  "fffbg31/"]

/-- Packed bitset 70 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask70 : Nat := sunMask% [
  "g128/bfbffffdg20/9fbdg14/dffdg67/dffbffffffdf9g21/dg10/bg86/dg32/dg75/bfbg29/bg32/bg56",
  "/dfbg27/bg32/dg37/b9fffffffff9fffffbfffbffffdfdg18/9ffdg14/dg53/dffffdg617/dg43/dfdg11",
  "/dg291/9bg11/bg37/bffdg12/dg40/bbfbffffffff9fdg51/dg53/bffbdg14/bff9ff9ff9g20/bg14/bff",
  "dg11/9g40/bffbfffffffffbfff9fffbg161/bg55/dfffbg22/dg23/dg14/dffdg11/dg38/dffffbffffff",
  "fdfdffffffffbffdg38/ddg57/dg20/9ffdg35/9g14/dg41/bff9ffffffdg37/bg81/"]

/-- Packed bitset 71 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask71 : Nat := sunMask% [
  "bfffffdfffffbf9ffbg32/bffbg24/bfbffbg168/bffdf9g21/dg43/bg29/9g23/dg32/dg77/bg119/dfbg",
  "98/b9fffffffffbfffffffffbffffdfdg18/dffdg14/dg53/dffffdg423/dg193/dg45/dg11/dg291/bbg1",
  "1/bg37/bg15/dg40/bffbffffffffbg107/bffbdg14/bff9ff9ff9g35/bg14/dg11/bfbg29/bfffffffffb",
  "fffdfffbg69/bg91/bg25/bg29/dfdfbg22/dg23/dg14/dffdg11/dffffffffbffffbg24/dffffbg18/bff",
  "dg38/dg55/dffdg20/9ffdg35/9g14/dg41/bff9g86/bfbg37/"]

/-- Packed bitset 72 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask72 : Nat := sunMask% [
  "g120/dffdffffbfbfbfbdg20/dffdffffffffdfffffdffdg63/dfffbfffffffffdf9g21/dg86/dffffdfff",
  "ffdg32/dg75/bfbg62/bg49/bbfffffffbg98/b9fffffffff9fbfffbfbfbfffddfdg18/dffdg14/dfdg27/",
  "dfffbg19/dfbffdg378/bf9g35/bfbbdg237/bffdfdg11/dg15/dffbg271/99bfffffffffbfbg37/bffdg1",
  "2/dg16/dffbg20/bbg137/bff9ff9ff9g35/bffdg11/dg19/bg20/9ffbfffffffffbdg128/bg26/dg48/bg",
  "19/dfffbg22/dg23/dg14/dg14/dg38/ddg11/dfdg80/ddg23/ddffdg20/9ffdg35/9ffdg53/bffdffffff",
  "dg87/bg31/"]

/-- Packed bitset 73 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask73 : Nat := sunMask% [
  "bfffffdfffffff9ffbg32/9ffbg74/bfbfbfbg39/bfbg68/bfffffffffdf9g21/dg73/9g12/dffffdfffff",
  "dg32/dg77/bg112/bbfffffffbg98/b9fffffffffbfbfffbfffbfffddfdg18/dffdg68/dfdffdg372/9f9f",
  "bbg38/bfbbg238/bg16/dg291/bbg49/bff9g12/dg40/bbg137/9ff9ff9ff9g35/bfb9g11/dg43/bffffff",
  "fffbg129/bg39/bg55/dfdg24/dg23/dg14/dg14/dg38/ddg64/ddg53/ddffdg20/9ffdg35/9fd9g11/dg4",
  "1/bffdg126/"]

/-- Packed bitset 74 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask74 : Nat := sunMask% [
  "g120/dffdffdfff7fe676ffffffffcceefffffffff6e6ffffffffcceeffccedg20/e67f6ff7f7g27/576ff",
  "fcfcfffff77ff5f5fffffffffdg11/6f6f7fffffff4g29/7fff7g31/4ff7g13/7f57f7ffffffdg25/5g33/",
  "5fff7g25/7ff77g10/eg16/eeffffffff7fe6ffffffff7f7fff7ff6efffffffffeeeg52/ccffff67g14/ec",
  "fdffffffff6eef7fffffffefefffecfcfffffffffefcg14/effeg21/dfffffd55fdffddf7f777fff55f7ff",
  "ffffffdfdg10/7f7g12/7ffdf7g18/7fff777ff75g19/dfffdg296/6f6ffefc44fffffffefccefffffffef",
  "feg26/efdfcfff4c4fffffff5f5fff7d5ff7ffffffdddfdg19/7f7ff75ffff7g20/7ff7ddffdg35/cfffff",
  "ffff5dg40/cf4g10/dcfffffffff7f6fffffcg27/df5fffffff5fd77g13/dddfffffffff7g11/d5d7fffdf",
  "55fffffffffdddfffffff7fff7f75ffdg19/dfdfdf77fffffeefff5f5fff66g10/ccdg10/6efffffffff44",
  "5fff5dg12/efffffffff7fffff47g22/dddfffffffffdfffdfffff7g25/77fff7fffffff6fff75effd7g10",
  "/dfffffff76ffff76ff7g23/df76fffffeefffff7f7feeg11/eeg11/efffffffffefffff7fff77ffffffef",
  "eg15/7fff7g26/67f7g121/ddg10/6f5ff7g30/666ffffecf4fffffffefcfdfffffffef7f77fdffcg19/ed",
  "dfcffffffffcfcffdfdffffeg11/ccg28/eeeg21/efefffcfeg32/ccfcffffffff6ffff7g18/7ffeg38/6e",
  "fee76efeg20/cdffcfecfccg121/ccfcefdg17/effeg22/deg14/efdecfffffffeeffefddffdg19/cddfcf",
  "ecfcg16/54g10/cg11/eg11/56g29/e6ffff6g22/dfffff4fefdfefdfffffff66f6ffffffffdfdfdffffff",
  "f76f7g14/6fe6g21/67e7fe6f67g26/64f5f"]

/-- Packed bitset 75 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask75 : Nat := sunMask% [
  "g120/dfffffdfffffeg12/eeg10/eeg15/ceeg21/eeff7g40/cfffff77ffff5g23/6f7g41/7g34/7g157/7",
  "g17/7g68/eg24/dffffffffeeeg45/eg30/dfdfdfffff7ff77fffd7f7g10/dg10/7g44/7fff5g19/dfffdg",
  "298/6ffefc44g49/efdfefffcc4g13/7fdff7g36/5ffff7g23/7g51/dg40/cf5g23/6fffffcg27/df5ffff",
  "fff7fff7g25/7g20/57g19/7fff7f7g23/dg253/efffffffffeg12/eeg11/eg15/7fff7g25/7fff7g26/ef",
  "f7g133/7g45/7g64/effdfdg16/eg29/eeeg21/efefffffeg32/cg11/6g23/7g41/6effff6eg28/eeffdg1",
  "71/dg33/dfffdg28/dg16/dcg10/eg11/eg11/d6g29/e6ffffeg22/dfffffcfefdg11/7ff7ffffffffdg11",
  "/7g17/efe6g21/efe7feef6g27/ecf7f"]

/-- Packed bitset 76 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask76 : Nat := sunMask% [
  "g120/dffdffffffffef7eg21/eeeffffffffcfefffcdedg20/ee7feg34/efffdfffffff7fffff5g23/6f7g",
  "41/7g31/dg16/7ff7f7g32/dg33/dg29/7ff7g125/eeffffeg27/efeg30/cg14/effeg21/dffffff7dfdff",
  "dff7f77ffff55f7g21/7f7g12/7g23/7ffff77fffdg19/dfffdg301/efe6efffffffefefefffffffeffeg3",
  "5/eeg13/7f5g39/5g29/dfffdg206/df5g11/dg15/dg275/eeg35/eg29/eg15/7g30/eg124/ddg10/7f5g4",
  "1/dfdfffffffffdfdg14/dffdg20/ddfdg10/dg52/eeg23/efffffeg32/dcfeffffffff7g23/7ffeg38/7e",
  "feef7efeg21/dfffffcfccg122/cfceg61/effeefffffffeeffefddffdg19/dddfdfecfcg16/deg22/eg43",
  "/effffeg22/dfffffffefdg11/eff6g23/7g40/7effeff6g32/"]

/-- Packed bitset 77 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask77 : Nat := sunMask% [
  "g120/dfffffdfffffeeg10/cceg10/eefffffffffccffffddg22/eeg35/dg13/7g29/6f7g41/7g204/7g74",
  "/eg21/eefdfffffffffeef7fffffffefefffeefdg58/ddfdfffff7g10/7g10/dg55/7fffdg19/dfffdg296",
  "/ef6ffefe4cg19/effeg26/efffefffffdg55/5ffff7g23/7g40/cg51/efdg23/efffffdg29/dfffffff7g",
  "17/ddg10/7g11/ddfffffff7g26/7dg22/dg12/effff7g17/ccg22/4cffffddg28/7g23/ddg10/dfffdg44",
  "/effffdeffdg20/eg32/dffeg256/6g36/eefffffefeg49/efffeffffffffcfefffffffffeg11/cg29/eee",
  "g21/efefffdg34/ccfcffffffff6ffff7g18/7g41/eefee77g29/ecfccg121/ecfcg23/eg23/eg26/eeffe",
  "ffdffdg25/ecfcg28/eg11/eg12/6g35/7g28/efefdfefdfffffffeg11/dfffdg25/efe6g58/efdf"]

/-- Packed bitset 78 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask78 : Nat := sunMask% [
  "g126/dfffffeff7ffffffffcceg10/eeeffffffffccefffddfdg20/eefffffff7g27/dg13/7fffff7g23/6",
  "f7g41/7g48/7ff7f7ffffffdg89/7ff7g41/7g83/eeg20/edfdg10/efffffffffeg35/effeg28/7ffdfffd",
  "f7f7fffffdff7ffffffffdfdg12/7g12/7g23/7ffff77fffdg19/dfffdg301/efe6eg19/effeg44/5f5fff",
  "7fdg39/5g25/7fffdfffdg176/dg23/dfffffff7g27/dg35/eefff7f7fff6g11/ccdg10/eefffffffff4cd",
  "fffddg22/7g29/dddg213/7g167/7g133/dg54/efffffeg32/dcfcffffffff7g23/7ffeg38/7efeff7efeg",
  "21/dfffffcfccg122/cfcg23/eg50/eefffffdffdg20/ddfdfecfcg16/d4g10/cg11/eg48/6g22/dffffff",
  "fefdfffdfffffffeff6ffffffffdfdfdg10/7g14/efe6g22/7fffeff6g30/df"]

/-- Packed bitset 79 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask79 : Nat := sunMask% [
  "g120/dffdffffbfbfaff5g20/de64ffffffff8cafff8fafeg19/ee7fefbbf7g27/df4ffcfffffbff7b5bff",
  "5f9g21/4f5ffffffbffff9g27/ee7g27/791effdfdffbfff1f1ff17ff5f1g18/5f75f5ffffffffdfffdfdf",
  "ffffffffbffffbg12/9g29/7ff7ffffffffbfbg29/eeg29/efbfffffffffeeg38/abeefffffbg26/e7efff",
  "ffffffebff7g55/b9ffffff7ff99bfff3f37bfff55f5g18/dd75f5g12/7g23/7ffff779ff9g19/d9b7957f",
  "f7g254/eff6f7g35/7efe7efffffffefefffffffffef7ee7fff6eg22/7f7fffeefffffff1f1fb33f1ff3g3",
  "6/9g29/9fff9g21/bfb7g136/bg27/eg10/caffff9e7dg10/dg12/effdg35/aafffff3g28/c6fffffffffc",
  "cdfffd9g29/bg22/d99g129/98afdfffffffbfbg21/df7fffffffffbefffff98g11/cg15/18ff9g20/bbff",
  "f7cg124/d9bfff7f1ff17f9ff1g35/bf99fdfffffffffdg11/7ff7d9ff9g20/ddf91ffffffffbdg37/5fff",
  "fff7feff73fa6g23/eff1ff7g26/7ff7ffdceccfffffff3f7eg20/5f6cffffffff3feg27/7ffeef7efebg2",
  "0/ddffffcfccg13/6ff5f5g18/5df5ffffffff4ccfffcfcg11/ddffffffffeg29/ddf7f56cf5fdfcecef5f",
  "ffb1g54/efeeffffffff7f7fff5df7g21/ddffdecf4fdg14/9efdg20/6ffdg11/9ff96eg23/effff6g22/9",
  "7fdffffef9fffdfffffffafb6g23/7g38/ef7fffaff6bg25/effcdd"]

/-- Packed bitset 80 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask80 : Nat := sunMask% [
  "g135/7g22/77g40/7ffffff7g47/dfdg21/dfdg84/dfdfff7ff7f5g32/dg33/dg193/7g71/dfffffffffdf",
  "ffff7f77ffff55f5g18/df75f7g12/7g23/7ffff77g23/dffffdg261/7g37/7fff7g22/7ff7fff7g38/5f5",
  "fff7f5g39/dg29/dg210/df7g11/dg15/dg275/dg36/7g16/dg12/dg15/5g155/ddg10/7fdff5g38/dg11/",
  "dg15/ddg23/ddffdfffffffffdg37/5ffffff7ffff7g30/7ff7g35/dffffffff7g23/5ffdg38/7fffff7g4",
  "7/7ff5f5g19/df5ffffffff5fffffdg14/dg38/ddfffdfffffffdfdg80/5df7g21/ddffdg20/dg38/dffdg",
  "56/dffffffdg14/7g23/7g40/7ffffff7g32/"]

/-- Packed bitset 81 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask81 : Nat := sunMask% [
  "g128/bfbfbff7g22/77g14/bfbg23/7g45/bffffdbffdf9g21/dfdg11/dg59/9g12/1ffff1fff7f1g32/dg",
  "77/bg121/bg27/7g70/b9g15/3f37bfff55f5g18/df75f7g12/7g23/7ffff7g24/dfbffdg261/7g37/7fff",
  "7g22/7ff7g27/7f7g12/1f1fb3bf1ffbg36/9g55/bfb7g176/bg18/dg58/3g28/d7fffffffffdddg57/d99",
  "g184/9g12/dg40/bbg135/7f1ff9ff9ff1g35/bfb9g11/dg11/7ff7g26/dfb1g47/5ffffff7ffff7g78/bf",
  "7g24/dffffffff3g29/7g31/dg24/5f7g19/df5ffffffffddffffdg53/ddfff7g115/ddffdg20/9ffdg35/",
  "9ff9g53/bffdg86/7g39/"]

/-- Packed bitset 82 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask82 : Nat := sunMask% [
  "g120/dffdg11/7g20/dff5ffffffffddffffdg32/7g27/dffffdg38/dfdg11/dg58/ddfffffdffffff5fff",
  "ff7ff7f5g96/7ff7g160/7g71/dffffff7ffdfffff7f77ffff55f5g18/df75f7g12/7g23/7ffff77fffdg1",
  "9/dfffddg261/7f7g35/7g26/7ff7g42/5f5fff7f5g39/dg29/dfffdg200/dg19/dg58/7g29/7fffffffff",
  "dddfffddg52/dddg213/7g29/7g137/7ffff7g105/dg37/7ffffff7ffff7g30/7ff7g29/7ffddfddffffff",
  "f7g23/5ffdg38/7fffff7g24/dfffffdfddg13/7ffff5g18/5dg10/5ddfffdfdg11/dg39/ddfffdfdfffdf",
  "dfdg105/ddffdfdfdfdg14/dg23/7g48/7g22/dfffffffffdfffdg34/7g40/7ffffff7g30/dd"]

/-- Packed bitset 83 in the quad geo5r00neg z certificate. -/
noncomputable def certificateQuadGeo5R00NegZMask83 : Nat := sunMask% [
  "g132/bff7g23/7g14/bg32/7g38/bfffffbffffbg21/dfdg11/9g59/9g12/1fffff7ff5f1g18/5f75f5fff",
  "fffffdg15/bffffbg178/bg39/bg59/dg17/37bfff55f5g20/75f5g41/7ffffbg21/b7b7g261/7g37/7g26",
  "/7ff7fff7g23/7g14/1f1fbf3f1ffbg36/9g55/bfbg137/bg38/dbg18/dg58/7g28/d7fffffffffdddfffd",
  "9g52/d99g177/bffffff99g27/5fffbg20/bbg141/7ffff1g35/bfb9g11/dg15/dg25/dfb1g47/dffffff7",
  "ffff7g30/5ff7g44/3f7g24/dffffffff3g29/7fffff7fffbg21/dg21/7ffff5g19/dg10/5ddfffdfdg51/",
  "ddfff5g16/bg73/7ff7g46/dg41/dg53/bg48/7g40/7ffffff7bg31/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R00NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R00NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R00NegZMask2
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := certificateQuadGeo5R00NegZMask3
private noncomputable def m5 : Nat := certificateQuadGeo5R00NegZMask4
private noncomputable def m6 : Nat := certificateQuadGeo5R00NegZMask5
private noncomputable def m7 : Nat := certificateQuadGeo5R00NegZMask6
private noncomputable def m8 : Nat := certificateQuadGeo5R00NegZMask7
private noncomputable def m9 : Nat := certificateQuadGeo5R00NegZMask8
private noncomputable def m10 : Nat := certificateQuadGeo5R00NegZMask9
private noncomputable def m11 : Nat := certificateQuadGeo5R00NegZMask10
private noncomputable def m12 : Nat := certificateQuadGeo5R00NegZMask11
private noncomputable def m13 : Nat := certificateQuadGeo5R00NegZMask12
private noncomputable def m14 : Nat := certificateQuadGeo5R00NegZMask13
private noncomputable def m15 : Nat := certificateQuadGeo5R00NegZMask14
private noncomputable def m16 : Nat := certificateQuadGeo5R00NegZMask15
private noncomputable def m17 : Nat := certificateQuadGeo5R00NegZMask16
private noncomputable def m18 : Nat := certificateQuadGeo5R00NegZMask17
private noncomputable def m19 : Nat := certificateQuadGeo5R00NegZMask18
private noncomputable def m20 : Nat := certificateQuadGeo5R00NegZMask19
private noncomputable def m21 : Nat := certificateQuadGeo5R00NegZMask20
private noncomputable def m22 : Nat := certificateQuadGeo5R00NegZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo5R00NegZMask22
private noncomputable def m23 : Nat := certificateQuadGeo5R00NegZMask23
private noncomputable def m24 : Nat := certificateQuadGeo5R00NegZMask24
private noncomputable def m25 : Nat := certificateQuadGeo5R00NegZMask25
private noncomputable def m26 : Nat := certificateQuadGeo5R00NegZMask26
private noncomputable def m27 : Nat := certificateQuadGeo5R00NegZMask27
private noncomputable def m28 : Nat := certificateQuadGeo5R00NegZMask28
private noncomputable def m29 : Nat := certificateQuadGeo5R00NegZMask29
private noncomputable def m30 : Nat := certificateQuadGeo5R00NegZMask30
private noncomputable def m31 : Nat := certificateQuadGeo5R00NegZMask31
private noncomputable def m32 : Nat := certificateQuadGeo5R00NegZMask32
private noncomputable def m33 : Nat := certificateQuadGeo5R00NegZMask33
private noncomputable def m34 : Nat := certificateQuadGeo5R00NegZMask34
private noncomputable def m35 : Nat := certificateQuadGeo5R00NegZMask35
private noncomputable def m36 : Nat := certificateQuadGeo5R00NegZMask36
private noncomputable def m37 : Nat := (sunMask% ["g2880/"])
private noncomputable def m38 : Nat := certificateQuadGeo5R00NegZMask37
private noncomputable def m39 : Nat := certificateQuadGeo5R00NegZMask38
private noncomputable def m40 : Nat := certificateQuadGeo5R00NegZMask39
private noncomputable def m41 : Nat := certificateQuadGeo5R00NegZMask40
private noncomputable def m42 : Nat := certificateQuadGeo5R00NegZMask41
private noncomputable def m43 : Nat := certificateQuadGeo5R00NegZMask42
private noncomputable def m43c0 : Nat := certificateQuadGeo5R00NegZMask43
private noncomputable def m44 : Nat := certificateQuadGeo5R00NegZMask44
private noncomputable def m45 : Nat := certificateQuadGeo5R00NegZMask45
private noncomputable def m46 : Nat := certificateQuadGeo5R00NegZMask46
private noncomputable def m47 : Nat := certificateQuadGeo5R00NegZMask47
private noncomputable def m48 : Nat := certificateQuadGeo5R00NegZMask48
private noncomputable def m49 : Nat := certificateQuadGeo5R00NegZMask49
private noncomputable def m50 : Nat := certificateQuadGeo5R00NegZMask50
private noncomputable def m51 : Nat := certificateQuadGeo5R00NegZMask51
private noncomputable def m52 : Nat := certificateQuadGeo5R00NegZMask52
private noncomputable def m53 : Nat := certificateQuadGeo5R00NegZMask53
private noncomputable def m54 : Nat := certificateQuadGeo5R00NegZMask54
private noncomputable def m55 : Nat := certificateQuadGeo5R00NegZMask55
private noncomputable def m56 : Nat := certificateQuadGeo5R00NegZMask56
private noncomputable def m57 : Nat := (sunMask% ["g2880/"])
private noncomputable def m58 : Nat := certificateQuadGeo5R00NegZMask57
private noncomputable def m59 : Nat := certificateQuadGeo5R00NegZMask58
private noncomputable def m60 : Nat := certificateQuadGeo5R00NegZMask59
private noncomputable def m61 : Nat := certificateQuadGeo5R00NegZMask60
private noncomputable def m62 : Nat := certificateQuadGeo5R00NegZMask61
private noncomputable def m63 : Nat := certificateQuadGeo5R00NegZMask62
private noncomputable def m64 : Nat := certificateQuadGeo5R00NegZMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo5R00NegZMask64
private noncomputable def m65 : Nat := certificateQuadGeo5R00NegZMask65
private noncomputable def m66 : Nat := certificateQuadGeo5R00NegZMask66
private noncomputable def m67 : Nat := (sunMask% ["g2880/"])
private noncomputable def m68 : Nat := certificateQuadGeo5R00NegZMask67
private noncomputable def m69 : Nat := certificateQuadGeo5R00NegZMask68
private noncomputable def m70 : Nat := certificateQuadGeo5R00NegZMask69
private noncomputable def m71 : Nat := certificateQuadGeo5R00NegZMask70
private noncomputable def m72 : Nat := certificateQuadGeo5R00NegZMask71
private noncomputable def m73 : Nat := certificateQuadGeo5R00NegZMask72
private noncomputable def m74 : Nat := certificateQuadGeo5R00NegZMask73
private noncomputable def m75 : Nat := certificateQuadGeo5R00NegZMask74
private noncomputable def m76 : Nat := certificateQuadGeo5R00NegZMask75
private noncomputable def m77 : Nat := certificateQuadGeo5R00NegZMask76
private noncomputable def m78 : Nat := certificateQuadGeo5R00NegZMask77
private noncomputable def m79 : Nat := certificateQuadGeo5R00NegZMask78
private noncomputable def m80 : Nat := certificateQuadGeo5R00NegZMask79
private noncomputable def m81 : Nat := certificateQuadGeo5R00NegZMask80
private noncomputable def m82 : Nat := certificateQuadGeo5R00NegZMask81
private noncomputable def m83 : Nat := certificateQuadGeo5R00NegZMask82
private noncomputable def m84 : Nat := certificateQuadGeo5R00NegZMask83

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [32754, 70622, 32788, 45429, 43033, 23938, 23871, 32777, 41303, 42388, 18547, 24374, 26209,
    63927, 43898, 74846, 43661, 69554, 43640, 64288, 18520, 88758, 43610, 33187, 41328, 30354,
    24057, 43135, 18576, 43681, 36095, 8070, 43150, 161290, 126685, 27497, 76177, 41241, 32929,
    161309, 8245, 43753, 109109, 30375, 93881, 27574, 33649, 19643, 53947, 26577, 33600, 8843,
    31624, 32821, 161323, 43119, 70769, 92475, 73769, 76831, 33572, 29817, 28071, 41375, 19584,
    161339, 8687, 41594, 8192, 26729, 959, 55005, 19294, 43848, 73735, 41385, 27836, 32879, 41604,
    42855, 19537, 24230, 161345, 42823, 31489, 41406, 54509, 25085, 45497, 29960, 26365, 69085,
    36404, 19728, 71719, 33292, 8402, 27523, 33626, 79137, 36352, 92522, 1075, 31176, 32912,
    34420, 43987, 76805, 33632, 37028, 44233, 161375, 43965, 161382, 33232, 95996, 85992, 3009,
    10668, 20370, 161393, 84694, 84744, 161411, 33696, 9848, 44027, 44038, 36487, 32986, 44354,
    161434, 161447, 79619, 77459, 33000, 21440, 44197, 27997, 37056, 161458, 42555, 41465, 31636,
    30602, 36566, 10635, 9359, 161485, 161501, 161506, 161524, 161546, 141902, 42875, 119728,
    11910, 161553, 161573, 79447, 43223, 76347, 161592, 111373, 161615, 161626, 31663, 44465,
    161643, 96794, 93919, 161663, 161665, 96398, 88491, 152325, 72488, 20727, 90057, 26805, 93942,
    161691, 44580, 100305, 161702, 37844, 161715, 95243, 161730, 86446, 44625, 41724, 45543,
    25118, 42455, 161751, 142527, 150762, 111141, 161773, 2421, 9695, 161777, 92845, 87680, 87708,
    87464, 161796, 95011, 75185, 92745, 96279, 34532, 25298, 2508, 125955, 11173, 66607, 66635,
    28587, 111387, 96338, 44494, 80396, 93002, 93920, 45856, 90025, 28701, 10314, 30944, 31668,
    41700, 120060, 37807, 21797, 74218, 161820, 161835, 37285, 41506, 161853, 161864, 161883,
    37434, 161903, 42905, 126733, 161911, 44283, 70099, 161935, 161946, 12649, 44736, 22101,
    42919, 69527, 21119, 29927, 12740, 42719, 28296, 44311, 93870, 20215, 99260, 106495, 11826,
    161957, 21345, 24768, 161981, 161996, 162010, 69837, 30925, 33046, 162022, 21541, 10966,
    162047, 92917, 150908, 98932, 92726, 99809, 12126, 162058, 11040, 96295, 44404, 92990, 162078,
    96833, 72605, 33270, 121029, 93052, 162091, 58178, 2792, 36782, 43253, 37370, 114487, 99154,
    26891, 21938, 162103, 41549, 96622, 25529, 11583, 162125, 41799, 140380, 56475, 22156, 90356,
    3841, 41845, 120119, 41446, 33740, 50901, 37959, 31598, 162131, 162151, 162165, 162188, 13332,
    162197, 162210, 4434, 44871, 162229, 97327, 162243, 44939, 162263, 162282, 162291, 162305,
    38428, 128247, 162327, 162343, 162357, 162378, 44951, 44975, 90897, 42733, 42980, 162390,
    94519, 4885, 100182, 78568, 162403, 162423, 25750, 45023, 33401, 32072, 97665, 152646, 162436,
    33106, 162463, 93435, 81110, 94028, 162467, 162488, 32091, 162509, 162515, 22606, 38769,
    84937, 100022, 162535, 78623, 162555, 162569, 162577, 147362, 162603, 162623, 162631, 120332,
    162646, 162658, 162680, 162689, 162710, 162722, 162751, 162752, 162770, 6272, 162784, 61778,
    162802, 162819, 162843, 16123, 43332, 42051, 32358, 31058, 162852, 162870, 162883, 162899,
    33749, 42996, 162916, 162928, 45227, 162951, 91420, 160426, 125143, 162962, 29402, 16995,
    93490, 162980, 93516, 33486, 93524, 35801, 163007, 163008, 163037, 163051, 17124, 163069,
    163086, 163097, 97987, 86966, 86990, 163114, 163126, 163136]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [93552, 163159, 45265, 45284, 163178, 163192, 150200, 94254, 163214, 46416, 163228, 163242,
    43011, 40601, 163253, 43417, 163267, 98221, 93637, 163295, 45352, 27110, 17545, 63249, 93680,
    35243, 163305, 68502, 163323, 163332, 163351, 163362, 99649, 163378, 163394, 163415, 93696,
    163434, 40739, 163453, 163462, 98421, 163474, 42246, 17829, 163493, 163513, 163525, 40827,
    163551, 163560, 27135, 154323, 163568, 40934, 98510, 32717, 141739, 163593, 42294, 18102,
    40994, 163609, 84588, 42332, 163628, 163645, 163654, 163674, 163683, 27148]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26143, 43505, 54, 7280, 91, 23973, 24030, 42344, 43538, 18665, 7467, 70656, 41290, 260, 43196,
    18856, 33512, 7522, 7404, 63965, 395, 26186, 26204, 24521, 43597, 35965, 47495, 35927, 43045,
    7365, 290, 18714, 42380, 163710, 43697, 36078, 27479, 24501, 24151, 88721, 43721, 32945,
    64252, 43762, 8011, 31526, 109015, 323, 836, 43879, 43080, 92608, 36096, 88806, 43741, 36046,
    7555, 19710, 88820, 163726, 786, 36374, 163728, 78765, 19386, 88881, 47928, 1379, 85660,
    26288, 19853, 126875, 45486, 21212, 64927, 92507, 27844, 64929, 45524, 43158, 54970, 64833,
    1495, 1585, 44191, 92576, 19676, 24543, 26338, 24980, 8434, 24587, 64543, 1450, 79189, 32850,
    19196, 163752, 36871, 44391, 41429, 10261, 44217, 9299, 37044, 34326, 44268, 24001, 43670,
    26454, 8024, 1050, 19715, 19746, 36455, 705, 32845, 19863, 163766, 9401, 1644, 163787, 56037,
    44073, 31838, 79287, 163801, 69765, 163815, 163837, 31862, 89098, 34228, 20678, 107848, 28182,
    163854, 12200, 2570, 93889, 89364, 4033, 3439, 44600, 3554, 58087, 37303, 44667, 37444, 44320,
    36133, 43968, 36445, 43904, 27377, 20327, 163860, 9390, 163885, 44133, 30613, 9559, 21370,
    3192, 44174, 88980, 20122, 56776, 10919, 89838, 163888, 28000, 79899, 87472, 163905, 66513,
    44421, 44434, 45559, 30935, 96369, 12265, 89987, 163935, 21674, 37257, 20829, 25351, 12372,
    3516, 42589, 2749, 38016, 11374, 42665, 42672, 45873, 21920, 3709, 93122, 90213, 163949,
    37499, 43280, 22033, 41561, 84117, 13097, 46979, 163954, 72297, 3875, 50536, 80904, 86713,
    38294, 38327, 75527, 38340, 41965, 41976, 45575, 13843, 44995, 163969, 38609, 91160, 38703,
    5026, 163995, 124375, 164003, 164021, 164035, 164063, 61700, 164073, 164082, 164103, 164124,
    39845, 45152, 45179, 94037, 153867, 99589, 91443, 31095, 91577, 148476, 93575, 164137, 42179,
    91748, 45328, 164157, 40615, 45361, 32690, 164171, 94285, 164182, 40837, 40874, 42276, 45411,
    94097, 40977, 164207]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [7270]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [28, 7311, 35871, 18336, 18634, 27178, 23921, 18430, 18562, 43523, 36016, 560, 18470, 42411,
    35947, 85577, 19334, 8480, 19266, 26232, 372, 939, 7473, 7513, 8426, 24386, 31373, 42537,
    44088, 42475, 145399, 42573, 30824, 18788, 921, 27373, 522, 36603, 10250, 20616, 94393, 44452,
    13017, 20760, 25375, 164214, 20872, 164224, 120686, 75389, 31764, 42489, 38263, 38401, 45104,
    33430, 32347]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [76147, 7303, 68820, 83677, 84621, 68787, 43523, 88798, 45655, 42411, 79130, 35947, 92607,
    18788, 88708, 7513, 354, 45702, 69660, 45635, 85596, 43835, 65416, 93811, 88922, 1426, 48395,
    7894, 85950, 42573, 80558, 70653, 1293, 8972, 89011, 87393, 8817, 89057, 164253, 86093, 89423,
    66804, 93847, 75389, 164268, 97031, 44791, 77725, 67101, 93181, 90390, 90809, 149882, 164272,
    93673, 98395, 40855]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [7311, 18365, 68820, 18336, 27178, 84621, 18430, 36016, 85596, 85577, 42411, 88798, 65416,
    45655, 78781, 26233, 93811, 7988, 372, 69660, 42537, 7513, 33559, 48395, 7894, 8816, 10250,
    13017, 145399, 71650, 71795, 45685, 21230, 27373, 83796, 164299, 96199, 164307, 94393, 86093,
    28219, 89423, 20760, 89608, 75389, 164268, 67101, 164329, 149882, 32347, 164336, 159173,
    93673]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [18365, 26143, 7311, 54, 27178, 91, 27199, 23921, 68797, 18336, 24030, 27154, 7467, 18634,
    18665, 260, 7520, 45450, 26194, 43564, 41220, 41278, 7365, 36016, 24521, 33512, 7513, 372,
    7404, 395, 18714, 30824, 32945, 98664, 26186, 323, 42808, 35624, 31386, 27479, 31373, 41319,
    28038, 43762, 19316, 8011, 26304, 7555, 33521, 32850, 54311, 19334, 31544, 164359, 18831,
    36046, 24396, 8024, 19746, 31526, 94746, 121944, 45486, 41249, 24001, 24543, 26454, 7988,
    36374, 26288, 27817, 1962, 26281, 921, 24587, 21230, 27373, 9222, 41425, 10261, 44088, 32910,
    2553, 13019, 30935, 145399, 42835, 33559, 19706, 27844, 32845, 98891, 2096, 21249, 57671,
    79287, 45559, 12200, 28219, 25375, 46101, 37303, 33099, 3709, 37444, 120686, 22033, 22217,
    36119, 27698, 24556, 19833, 25038, 8434, 1394, 31615, 36832, 20327, 2064, 163787, 32886,
    164374, 31838, 26633, 27957, 44174, 1892, 71077, 26785, 20122, 20678, 10978, 28000, 2486,
    66545, 94393, 93889, 164397, 99026, 21646, 3456, 13044, 164214, 156814, 20872, 11374, 26842,
    164405, 31711, 42672, 33336, 164224, 20186, 25609, 41573, 28262, 50536, 4280, 13432, 38263,
    38294, 38327, 41914, 44899, 41944, 41965, 164424, 13843, 99981, 146290, 26998, 38609, 38631,
    5076, 164434, 39721, 32264, 32281, 32347, 164449, 32386, 164476, 31095, 164486, 32535, 32556,
    164496, 164517, 164538, 93575, 164544, 42179, 40586, 43392, 164573, 23441, 32653, 40669,
    32684, 32690, 164171, 40837, 164590, 43496, 164602, 18152, 118171]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [35871, 23973, 28, 7354, 18430, 70656, 18470, 18562, 560, 36283, 24632, 19266, 42380, 18788,
    7640, 19386, 939, 20100, 45524, 1585, 7473, 1351, 69660, 8256, 43056, 786, 36455, 19196, 8480,
    1457, 1495, 2118, 9299, 34228, 43246, 2720, 31764, 36829, 29643, 8595, 64929, 522, 43158,
    44391, 9072, 9099, 88138, 164621, 20616, 145144, 37124, 37176, 89364, 4033, 21700, 20829,
    42607, 21047, 43170, 13516, 41923, 38703, 45046, 45207]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [7317, 26159, 7354, 18430, 18788, 196, 18470, 18562, 27419, 29643, 7706, 560, 36283, 24632,
    8585, 31477, 7640, 19809, 9299, 108468, 20100, 26658, 7473, 29691, 8226, 8256, 7914, 786,
    36455, 19196, 24434, 8480, 1457, 1495, 164636, 37124, 89364, 31764, 8595, 1109, 27618, 27633,
    7894, 121909, 9072, 9103, 9125, 125951, 30871, 28616, 11246, 4033, 21700, 20829, 21047, 26687,
    11741, 164649, 41923, 42040, 164668, 164681, 17045, 164692, 41146]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26159, 23973, 43538, 84621, 70656, 68820, 18430, 78781, 85577, 163728, 47518, 42380, 19052,
    78765, 93811, 43741, 79189, 1585, 63965, 69660, 64929, 27618, 7894, 43056, 786, 45524, 36455,
    19196, 64833, 1495, 36871, 89364, 43158, 88138, 92576, 30871, 96369, 20829, 58121, 164711,
    80904, 164730, 164668, 16110, 45207, 164692, 164743]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [7317, 26159, 23973, 7354, 70656, 68820, 18788, 53894, 18470, 7706, 560, 42380, 29643, 78781,
    78765, 47518, 78918, 8256, 108468, 7473, 7650, 93811, 24632, 45524, 26658, 43246, 30871,
    30281, 24044, 27618, 43056, 9072, 88138, 20100, 79899, 125951, 28616, 11246, 57975, 4033,
    21700, 101776, 58087, 58121, 21047, 37926, 11741, 164649, 31979, 133352, 41923, 164730,
    164759, 164668, 164681, 164777, 45207, 164793, 164692, 83473]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26159, 54, 43505, 7303, 7280, 68787, 91, 23973, 68820, 43538, 42344, 41290, 7467, 70656, 33512,
    85577, 63965, 85596, 26233, 84621, 7522, 96071, 35927, 26204, 70680, 47495, 88721, 78781,
    68856, 163710, 7365, 18714, 85183, 68951, 88798, 43056, 74949, 42380, 100098, 45655, 43080,
    69660, 88806, 7894, 290, 88922, 85660, 75081, 64833, 8496, 65036, 87393, 163728, 96108, 70653,
    47443, 93811, 8738, 64929, 43741, 26302, 19853, 78765, 24001, 65416, 88881, 786, 54970, 19676,
    164815, 1426, 36455, 43158, 48050, 24980, 33559, 8434, 92507, 79189, 48395, 87192, 45524,
    131540, 85964, 44391, 92607, 86093, 133706, 26454, 19710, 64927, 83796, 32845, 66270, 36503,
    9401, 44073, 35642, 49101, 19955, 69765, 163815, 44174, 41429, 44191, 164827, 79318, 98798,
    71210, 92960, 86304, 84850, 21674, 56960, 25351, 3506, 42579, 93139, 86134, 71650, 27698,
    43904, 1450, 27377, 89057, 56037, 164836, 57756, 164854, 164874, 92676, 44217, 92576, 34326,
    34482, 56776, 80340, 49338, 89881, 79884, 85252, 122454, 102117, 3310, 44434, 164397, 96369,
    57992, 92781, 89423, 21646, 38001, 45515, 164894, 42665, 45897, 89608, 93847, 92796, 80558,
    75389, 90261, 77725, 3796, 90342, 67101, 163952, 93181, 90390, 164902, 94203, 80904, 38294,
    90809, 164917, 164930, 99981, 13964, 164329, 81076, 81098, 38609, 164952, 91283, 163995,
    124375, 164961, 164003, 164021, 82256, 164984, 164993, 165009, 52385, 16110, 164082, 164336,
    165028, 165042, 141417, 93478, 91516, 62765, 91577, 165065, 165079, 93575, 42179, 165091,
    165112, 165124, 165143, 45361, 92095, 40837, 164590, 76435, 42276]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [76147, 26143, 83677, 18665, 42411, 53907, 45685, 68768, 18803, 32945, 79130, 139947, 88820,
    354, 34055, 8011, 89162, 92551, 395, 24543, 54819, 1293, 24587, 45702, 47891, 1495, 85950,
    44060, 163837, 89135, 43670, 43827, 1195, 8972, 814, 20327, 163766, 86179, 107848, 20704,
    93889, 165162, 163935, 37444, 90324, 44768, 44791, 50536, 38327, 45575, 44995, 91160, 5026,
    94037, 94097]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26143, 24030, 27199, 27178, 18665, 26186, 7404, 45685, 53894, 27479, 139947, 836, 85547, 36046,
    24521, 24543, 32945, 43762, 8011, 88820, 79033, 7513, 36374, 31526, 28038, 71795, 24587,
    27844, 79238, 1495, 19863, 163787, 107848, 12200, 93889, 145399, 163935, 43670, 24396, 36445,
    19746, 126875, 20327, 9390, 163766, 9678, 94393, 56394, 99026, 89364, 165172, 37303, 37445,
    22033, 90324, 86713, 38327, 41965, 45575, 44995, 91160, 61581, 61700, 165191, 94037, 31095,
    105313, 45411, 164602]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [76147, 53766, 23902, 42411, 7497, 53907, 53896, 27268, 94135, 277, 85547, 139941, 32945, 79130,
    154564, 83729, 85150, 106037, 92551, 47475, 354, 71795, 1293, 48252, 45702, 47891, 1495,
    85950, 43670, 1195, 54819, 8972, 54842, 64865, 19863, 98901, 44060, 84760, 37445, 84086,
    44791, 86713, 45575, 44995, 91160, 5026, 94231, 83399, 165211, 53523]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [53766, 23902, 24030, 27178, 27199, 78673, 53907, 53896, 139947, 85787, 85547, 43762, 154564,
    128536, 7513, 24521, 64909, 8026, 30588, 165221, 47891, 28038, 71795, 8972, 54842, 79033,
    79238, 85950, 165242, 84760, 342, 29942, 24396, 19167, 165258, 20327, 165271, 21503, 165290,
    120006, 154639, 145399, 86355, 165300, 37445, 38074, 86713, 97469, 45575, 61581, 165325,
    165340, 61672, 165351, 165191, 165369, 94231, 83399, 40888, 165211]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [26159, 54, 7303, 27178, 27199, 68797, 23973, 24030, 68820, 70656, 69047, 33504, 84621, 85577,
    63965, 96071, 24521, 47518, 42380, 53894, 78781, 7513, 163710, 43080, 68949, 100098, 69660,
    27618, 75081, 31526, 163728, 64929, 7894, 70834, 64833, 8816, 87192, 76832, 118344, 78765,
    372, 28038, 54311, 26288, 54970, 84962, 43741, 45524, 42835, 19825, 24396, 24409, 71795,
    48050, 93811, 30541, 8026, 74174, 165376, 45486, 33521, 19715, 79189, 165400, 165271, 88138,
    165409, 165435, 165443, 127615, 145399, 163935, 27698, 33559, 24651, 19167, 20327, 42521,
    9401, 44391, 79287, 72032, 69765, 71077, 165462, 164827, 92576, 34482, 107848, 65284, 88164,
    28482, 85252, 120006, 125872, 2486, 30871, 31899, 56394, 12200, 165482, 164397, 96369, 57975,
    99026, 86304, 74454, 21674, 120542, 165300, 21827, 58392, 93139, 11733, 86134, 100287, 90390,
    27606, 89057, 165503, 44073, 164374, 9099, 9678, 10878, 20122, 49305, 165515, 102117, 12906,
    66545, 154639, 165535, 89960, 89359, 102234, 21646, 140270, 56960, 165172, 25371, 46101,
    58121, 42665, 45897, 10440, 37445, 127631, 165546, 165563, 108383, 38074, 165582, 41573,
    163954, 4280, 122587, 35731, 94203, 164711, 80904, 165591, 38263, 165608, 164730, 164424,
    45575, 99981, 165616, 163969, 59579, 38609, 165639, 165661, 14168, 165679, 165692, 164681,
    130053, 124361, 165697, 163995, 165716, 165729, 165751, 61581, 165767, 165776, 158676, 82303,
    61676, 128397, 165793, 116905, 164336, 165813, 165839, 126397, 165042, 45207, 165841, 165857,
    93478, 32520, 76728, 165883, 83204, 43392, 164692, 165894, 164590, 118069, 165210, 164602,
    41089, 165908, 165933]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [7280, 26143, 91, 27154, 18336, 43538, 134914, 7467, 7522, 260, 26186, 18665, 7404, 7365, 85547,
    30824, 88046, 41278, 27479, 43762, 42808, 65416, 88881, 27373, 19052, 54175, 74949, 1495,
    121944, 26204, 47495, 18714, 19710, 43056, 36374, 36871, 36046, 24001, 290, 27844, 1450, 7988,
    8011, 786, 36455, 126875, 165937, 163752, 163787, 140617, 41429, 12182, 120686, 71650, 25038,
    24587, 19746, 43158, 163885, 163801, 164621, 163815, 44174, 44217, 34326, 98798, 56776, 10978,
    3310, 2553, 45559, 93889, 3506, 37303, 80558, 22033, 22217, 38294, 41914, 41965, 165966,
    14186, 5076, 124375, 16110, 32347, 165978, 165993, 94037, 164486, 32535, 91577, 166011, 93575,
    42179]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [53766, 26143, 91, 27154, 18336, 7522, 43564, 260, 41220, 7467, 26186, 18665, 30281, 18634,
    7365, 27479, 47495, 27549, 30824, 30408, 18714, 42808, 65416, 24556, 121944, 18831, 29751,
    27373, 19334, 30588, 164359, 26204, 36046, 24001, 24044, 19706, 88315, 166024, 29852, 106034,
    163752, 2096, 41429, 29651, 27332, 78918, 27844, 21230, 7988, 83964, 163787, 44174, 108468,
    26658, 2553, 66754, 166036, 101776, 120686, 166058, 22033, 41249, 25038, 24587, 8011, 163885,
    140617, 9222, 44088, 145144, 165290, 10978, 125951, 164886, 3709, 33336, 34709, 22217, 31979,
    97279, 133352, 38327, 41914, 41923, 41965, 164759, 165966, 137442, 32347, 165993, 164486,
    32535, 91581, 166011, 42179, 164573, 166074]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [43505, 47239, 53766, 7280, 27154, 91, 23902, 63986, 7467, 7522, 85787, 35927, 85547, 7495,
    139947, 166085, 30408, 65416, 8738, 26204, 47495, 164815, 85183, 47891, 83796, 69176, 290,
    88922, 1426, 92507, 128536, 79238, 133706, 47443, 24001, 74067, 69589, 19710, 1450, 786,
    135153, 30588, 79033, 8496, 56648, 41429, 166101, 166117, 66754, 88046, 71650, 27304, 48395,
    36455, 43158, 165221, 165242, 56575, 166128, 163815, 44174, 76545, 165290, 56776, 89423,
    86355, 89608, 92796, 166159, 133038, 164902, 166171, 86713, 38294, 123444, 124375, 52033,
    165325, 164984, 52385, 16110, 164082, 165993, 93575, 165091, 166183]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [76147, 63809, 47239, 53766, 18336, 134914, 31123, 23902, 27154, 27210, 63986, 23915, 30408,
    47495, 85183, 69176, 41249, 74067, 68936, 71650, 65416, 24217, 83947, 54365, 165937, 18831,
    29651, 36119, 24556, 121841, 165258, 106034, 58453, 8124, 25064, 43158, 56575, 76545, 166196,
    88556, 125951, 11222, 66754, 56999, 133706, 120686, 166159, 22217, 30997, 25652, 38327, 41914,
    165966, 166217, 166236, 166244, 166264, 166278]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [7287, 23948, 68797, 27154, 7303, 54, 18336, 23871, 27178, 27199, 26159, 27210, 30281, 7515,
    31343, 64193, 30824, 27285, 7495, 18788, 43581, 7640, 27423, 18576, 43661, 42808, 31386,
    29691, 24057, 27332, 68936, 73735, 27523, 24217, 27304, 24228, 25052, 921, 33521, 959, 27836,
    33302, 69226, 33632, 372, 27698, 27479, 30375, 28038, 24556, 24396, 166292, 30791, 88315,
    30391, 1394, 24587, 27844, 27373, 8026, 32926, 7829, 27464, 18909, 70690, 27633, 121841,
    26281, 27396, 74086, 27618, 7894, 64740, 26243, 93881, 33649, 25038, 19715, 68949, 8124,
    27606, 8480, 19706, 42823, 31477, 30541, 92490, 19598, 19334, 64814, 8860, 166315, 72101,
    36210, 119273, 8901, 27648, 27677, 33910, 27760, 19138, 106034, 92537, 25064, 19421, 28071,
    26302, 36418, 71772, 10633, 19878, 20423, 127563, 166325, 127570, 9103, 34180, 24776, 119961,
    24785, 33680, 27959, 127591, 26596, 27881, 166348, 127915, 55597, 28125, 55707, 20605, 45486,
    26658, 166353, 44340, 114011, 119353, 66346, 79363, 127537, 28102, 127471, 161553, 9604,
    114212, 9681, 9721, 27817, 9222, 44088, 20616, 118545, 30925, 30009, 12010, 166374, 12043,
    114260, 28527, 30871, 56373, 28234, 57975, 30944, 119398, 166388, 120686, 34709, 166413,
    11569, 166429, 31803, 132708, 11741, 101918, 119776, 28927, 31979, 25652, 32974, 36855, 31577,
    20386, 127216, 126712, 55647, 163885, 25173, 30903, 26640, 10839, 165462, 165435, 10878,
    10885, 20122, 88556, 101679, 162058, 66545, 75333, 28587, 12182, 56945, 28669, 89384, 163935,
    21646, 31668, 120542, 56999, 101776, 12372, 21822, 37867, 166436, 28808, 42905, 70015, 127631,
    28845, 31964, 33724, 44283, 31790, 10558, 127302, 28262, 122587, 28413, 74474, 65284, 12077,
    21585, 84033, 28549, 12167, 166463, 31899, 45559, 11222, 12246, 13044, 25371, 161820, 11415,
    30499, 37351, 47069, 120089, 43268, 122401, 26974, 110920, 28274, 122716, 72307, 93208, 94976,
    12849, 31594, 114737, 166474, 122280, 75354, 66843, 24835, 25422, 42949, 34793, 119424,
    114872, 99893, 166487, 166503, 166521, 166531, 22336, 166551, 166575, 166585, 58968, 58976,
    25725, 115140, 166595, 166620, 166634, 13318, 166654, 166662, 166672, 44871, 166701, 13432,
    115342, 166705, 67344, 166723, 38327, 166750, 41914, 72909, 44899, 94013, 123028, 38401,
    162351, 42733, 13724, 166767, 137131, 166770, 41965, 166791, 119467, 166806, 32032, 33379,
    99981, 166829, 166847, 166849, 25750, 166869, 166887, 166899, 33401, 165966, 14041, 166217,
    166913, 14136, 165639, 166942, 165679, 81203, 166244, 5076, 38745, 166959, 165692, 164681,
    166961, 130053, 166991, 14569, 167005, 110233, 167014, 25786, 81455, 14614, 32158, 32169,
    32183, 30711, 38849, 167028, 130257, 167048, 167061, 167079, 167094, 123794, 167118, 119524,
    60663, 121218, 22821, 119794, 116070, 15052, 22935, 167133, 167151, 167157, 29114, 119540,
    29129, 29138, 167180, 15313, 81949, 84360, 167191, 167211, 167225, 61430, 119623, 167233,
    32245, 119644, 76975, 167257, 155193, 61619, 165340, 6272, 61736, 52292, 45138, 167268,
    167287, 167297, 31058, 167321, 32386, 167330, 128444, 16351, 167354, 16370, 167366, 34952,
    70424, 127669, 167381, 167394, 167409, 167430, 167450, 16707, 127425, 35769, 16771, 167462,
    167486, 131248, 167497, 167516, 167529, 167549, 32504, 167554, 167576, 167591, 40410, 117397,
    167610, 167623, 118968, 125113, 95606, 105188, 165857, 91447, 73438, 32520, 164486]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [167643, 32535, 167651, 76728, 91581, 167669, 167683, 167707, 166011, 87004, 32584, 167718,
    164538, 167731, 167751, 165883, 17331, 163178, 105293, 167765, 42179, 164692, 167790, 63167,
    167797, 167811, 32653, 167832, 117984, 167850, 163484, 167868, 167882, 29543, 27135, 167901,
    40947, 29554, 164602, 167911, 84601, 165908, 166074]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [32754, 32788, 32777, 7317, 7352, 7365, 18470, 26186, 24030, 18547, 26209, 18634, 24083, 33172,
    7522, 7473, 7441, 45450, 24374, 18706, 18831, 260, 43135, 323, 41328, 33187, 7603, 30354,
    24632, 33572, 7944, 33292, 8066, 8256, 24521, 24044, 8192, 32800, 18520, 27549, 85809, 7706,
    560, 7988, 32929, 19316, 7650, 30801, 26729, 29751, 8226, 27497, 31373, 8653, 33600, 8585,
    8864, 8974, 33217, 27559, 8011, 167929, 33626, 24651, 8724, 71719, 27574, 8785, 27859, 33232,
    7555, 24001, 27317, 41385, 19537, 24561, 31489, 19728, 7914, 64651, 41375, 31526, 31544,
    164636, 9072, 9107, 79287, 31176, 19167, 54509, 25085, 19294, 121909, 29960, 31615, 24434,
    8543, 36207, 9037, 2064, 9345, 10668, 27800, 89105, 20100, 33215, 2553, 20186, 33559, 8619,
    167950, 31439, 31636, 21345, 161546, 42875, 27942, 27969, 1916, 21440, 42891, 27997, 167965,
    108468, 88164, 12925, 28219, 88491, 11294, 41700, 33270, 12521, 167974, 25609, 33347, 22156,
    29927, 21120, 74174, 9055, 9342, 119728, 31838, 20519, 10269, 37056, 42555, 9848, 162047,
    10978, 12053, 95011, 11040, 12906, 11119, 154639, 165535, 167992, 31663, 12974, 12200, 102157,
    28616, 11246, 168005, 12274, 21700, 31939, 26805, 3456, 37807, 37813, 12430, 110992, 25529,
    11557, 21047, 107029, 164649, 33740, 12821, 28930, 32012, 13332, 41894, 42969, 41923, 44939,
    168028, 13847, 26976, 32072, 168032, 168051, 46270, 14255, 14301, 29022, 15635, 168065,
    104131, 168086, 168100, 34910, 32264, 116905, 134191, 32347, 164777, 82606, 33749, 168112,
    168129, 33454, 23395, 82854, 32468, 40419, 33769, 42154, 164476, 168144, 29402, 16995, 33486,
    17045, 168169, 168190, 45265, 32622, 29522, 26071, 32717, 168192, 31106, 18250, 27148]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [18365, 18389, 23881, 26143, 70622, 18430, 29643, 91, 43640, 196, 23921, 7404, 7465, 18562, 395,
    26454, 32945, 8703, 33539, 24543, 32850, 19746, 8759, 19643, 8806, 32886, 2376, 19809, 9299,
    36046, 8595, 7680, 26365, 76805, 21230, 32821, 32986, 9125, 10818, 71077, 11700, 1109, 8216,
    31624, 32845, 36566, 20327, 21249, 10135, 31848, 25202, 29874, 87464, 96295, 3282, 29892,
    164397, 33325, 33336, 41573, 12762, 28969, 26998, 33408, 168223, 32281, 32358, 42996, 31095,
    17111, 32594, 43011, 23441, 164590, 17986]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [26143, 18389, 23881, 23973, 23915, 19051, 27253, 7400, 24142, 18532, 27269, 18620, 18562, 7465,
    395, 18446, 8049, 31344, 30410, 125830, 8301, 7537, 19024, 27726, 27584, 8806, 8703, 33539,
    2376, 8759, 168238, 8569, 9125, 9299, 28870, 27224, 18844, 29651, 8595, 8216, 21230, 27756,
    8313, 28130, 21428, 10818, 25202, 19809, 9757, 87489, 12688, 29942, 34420, 1216, 7680, 1109,
    31517, 20317, 10651, 33248, 28207, 3282, 33325, 3414, 20795, 108684, 28827, 11678, 12762,
    33375, 4521, 28969, 26998, 33408, 32281, 31095, 17111, 29517, 33500, 168248, 23441, 17967,
    17986]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [68820, 26143, 45429, 23881, 70622, 23973, 70656, 23921, 27253, 43640, 7400, 7467, 88758, 69554,
    126685, 78781, 125830, 53894, 78765, 30410, 53947, 26454, 76805, 21230, 29852, 19643, 26577,
    32845, 36046, 29651, 8595, 79137, 30588, 78999, 33539, 36566, 32986, 140617, 32886, 33000,
    161375, 90390, 7578, 34420, 93811, 43915, 24409, 43150, 31624, 32821, 20327, 57671, 31848,
    71077, 28167, 33248, 87464, 56333, 89910, 11169, 164397, 96398, 108684, 33336, 58307, 41573,
    94492, 33375, 168258, 28969, 41883, 164730, 26998, 164668, 32281, 32358, 31095, 43011, 83473]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [63809, 68820, 18389, 23881, 23973, 23915, 27253, 19051, 18620, 7465, 27269, 18528, 53894,
    24142, 18446, 30336, 30410, 27437, 125830, 8301, 53947, 76805, 8049, 54853, 19643, 8703,
    27224, 33539, 8311, 29651, 8595, 7680, 8216, 8759, 30588, 78999, 27756, 21237, 57673, 21419,
    28026, 33325, 33375, 43915, 24409, 24417, 168280, 9140, 10818, 33248, 28207, 11169, 20795,
    108684, 28827, 11678, 11700, 28297, 30997, 168258, 28969, 80947, 26998, 168290, 155371,
    168312, 82428, 126355, 42996, 17111, 29500, 33500]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [63809, 18389, 23881, 7337, 7317, 23973, 24030, 23915, 18414, 7382, 18470, 23962, 7365, 18620,
    18446, 30410, 19051, 27269, 276, 18634, 27253, 176, 27224, 7473, 18831, 24083, 24933, 260,
    7597, 7603, 7441, 18706, 18528, 24632, 30336, 24168, 24142, 24044, 29651, 24001, 7578, 18720,
    8192, 8226, 323, 7944, 8216, 8049, 27437, 125830, 8066, 7720, 1216, 7751, 24952, 7650, 7925,
    33217, 27559, 27497, 8301, 8311, 29751, 19402, 7706, 7789, 120422, 19316, 113652, 24521,
    27358, 24561, 27386, 27508, 24434, 8864, 27549, 7680, 8724, 100098, 8974, 25085, 19356, 19125,
    27584, 9072, 1109, 113721, 31489, 24417, 27574, 92523, 8759, 19094, 8785, 27756, 27859, 8703,
    8585, 30329, 27317, 29942, 20261, 28048, 24664, 8619, 19114, 30588, 19631, 31526, 21237, 9037,
    27892, 24739, 27800, 9140, 140635, 27969, 19984, 33248, 28207, 12925, 28026, 30635, 28219,
    28297, 33375, 24651, 24409, 30553, 30429, 55018, 8917, 28084, 28342, 57673, 28356, 10016,
    21345, 27942, 28130, 119742, 24759, 31839, 9107, 25202, 20014, 25237, 10994, 11040, 11119,
    11246, 33325, 3414, 20795, 11294, 30480, 30519, 108684, 28827, 21018, 21047, 28870, 30997,
    667, 30575, 9055, 31636, 20317, 9342, 10668, 10728, 11883, 21377, 21419, 20519, 10818, 28390,
    27997, 33023, 9848, 28000, 11008, 28482, 85252, 25326, 3282, 154639, 165535, 11169, 114401,
    41706, 11306, 3456, 21786, 20872, 28795, 114691, 25437, 20963, 102918, 28863, 85028, 22168,
    11678, 34765, 114117, 129323, 12843, 28930, 115131, 13219, 162190, 13332, 13368, 28969, 80947,
    91002, 168321, 22533, 155371, 25770, 29022, 14551, 130151, 115764, 14708, 29026, 32205, 29072,
    116116, 29095, 25935, 133489, 29163, 23071, 130752, 29179, 116555, 15635, 15916, 32291,
    168336, 126355, 116909, 134191, 29237, 42996, 16687, 29343, 23395, 82854, 29385, 120395,
    52825, 29402, 29412, 29432, 117569, 17111, 29487, 117676, 168169, 29500, 33500, 168248, 29522,
    17487, 26071, 143870, 168364, 31106, 32739, 18192, 29611]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [2, 32754, 7400, 18547, 33172, 18520, 413, 19167, 7520, 29678, 27241, 18844, 7555, 30354, 33187,
    8595, 19537, 19386, 19728, 8137, 31517, 8806, 28147, 33292, 30801, 85809, 113601, 27726,
    74174, 9867, 164636, 85976, 168375, 30843, 1916, 33211, 2553, 28678, 12688, 13128, 13352,
    34910, 119816, 16740, 33454]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [2, 23897, 43510, 18520, 30248, 29678, 30290, 24363, 30269, 413, 7844, 18888, 7555, 30354,
    30308, 96022, 19728, 29807, 19386, 8137, 30453, 18737, 8595, 71650, 24536, 28316, 27726,
    19465, 118354, 9467, 119941, 119744, 28147, 11090, 113330, 119771, 27241, 18765, 24120,
    113601, 8634, 24468, 30443, 24700, 55541, 10012, 10080, 3220, 11910, 25197, 28678, 168395,
    12688, 21146, 35732, 168408, 31016, 100010, 14673, 120307, 30767]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [2, 32754, 43510, 30248, 68820, 18547, 18520, 30269, 19167, 29678, 30354, 30308, 33187, 73538,
    19728, 53894, 8595, 71650, 96022, 85809, 43915, 30443, 168429, 119771, 43135, 33559, 30801,
    93811, 74174, 43253, 93104, 12521, 67178, 12821, 100010, 168290, 120307, 168439, 119816,
    168451, 168112, 33454, 168467]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [2, 31123, 23897, 43510, 29678, 19167, 30269, 43915, 30248, 76832, 96022, 30308, 73538, 30354,
    63969, 19386, 168493, 30453, 31199, 71650, 93811, 85809, 72081, 54460, 19469, 31211, 118354,
    31228, 55541, 119941, 111345, 113330, 24120, 28316, 31254, 113601, 74174, 30443, 120582,
    57738, 3220, 120915, 93104, 21146, 119771, 168408, 75581, 100010, 168290, 115943, 109292,
    120307, 119816]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [32754, 63809, 32788, 70622, 23973, 134341, 68820, 18470, 24030, 30410, 78765, 53894, 78781,
    18547, 70656, 26209, 7603, 43135, 30354, 53947, 29751, 18520, 18831, 33292, 33187, 24521,
    24044, 33572, 74067, 27549, 161290, 27574, 54365, 69258, 93811, 19167, 33217, 27497, 31373,
    19643, 113654, 85809, 125830, 18960, 113540, 30801, 54509, 54853, 31526, 8816, 8192, 24651,
    31176, 43915, 76805, 71719, 88819, 121911, 29651, 41385, 100098, 31489, 19728, 19402, 54970,
    30588, 33232, 33000, 76482, 7578, 24409, 168498, 74174, 78999, 168523, 83964, 56575, 42875,
    168542, 161411, 110946, 33215, 28219, 127783, 166036, 33559, 29960, 31615, 167950, 70769,
    168557, 168566, 71077, 27997, 28167, 145144, 88164, 85252, 168584, 11169, 114094, 127615,
    168005, 168604, 21674, 168613, 95241, 164886, 114805, 58709, 10372, 58311, 165563, 161946,
    157037, 33347, 133038, 12699, 21120, 28297, 33375, 27386, 54750, 31439, 164374, 168280, 27800,
    119742, 21419, 2413, 69767, 9678, 168628, 33696, 9848, 162047, 154639, 165535, 167992, 168643,
    31939, 72532, 37807, 114436, 46113, 145732, 93104, 108684, 165582, 108389, 30997, 168258,
    13332, 13369, 168670, 80947, 41894, 164730, 32072, 168051, 4993, 38718, 168673, 168696, 15635,
    168435, 116815, 168704, 39719, 168723, 82428, 116905, 168740, 168757, 162928, 45227, 168770,
    168112, 45262, 25992, 168791, 168804, 168823, 168840, 29500, 168190, 45265, 125260, 98142,
    168859, 168865, 43392, 168882, 164590, 168896, 168922]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [53766, 7317, 32777, 45429, 42388, 26186, 27253, 260, 88758, 18634, 7365, 63961, 8070, 69554,
    79189, 24374, 43640, 18706, 7988, 33172, 87192, 43150, 167929, 32821, 69047, 27317, 27559,
    45524, 42380, 7467, 47518, 41328, 84962, 19537, 24561, 25085, 7706, 64651, 113980, 9072,
    33248, 24001, 71795, 34420, 33626, 8011, 75081, 27859, 36566, 57671, 2553, 161730, 29927,
    36046, 8434, 19316, 24434, 168234, 64833, 8543, 73769, 31636, 20327, 42521, 21345, 10978,
    87464, 12925, 12974, 11246, 96398, 88491, 90029, 21700, 129404, 58087, 12521, 21047, 22156,
    20215, 4280, 28969, 168934, 41923, 165608, 26998, 97665, 32347, 32358, 82606, 23395, 82854,
    168144, 93637]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [43510, 7317, 32777, 23915, 27253, 26186, 18620, 24083, 23881, 18446, 18634, 27269, 260, 7365,
    18528, 276, 71499, 96022, 24374, 53993, 27437, 8226, 8301, 120481, 18706, 27559, 8311, 9072,
    71650, 24632, 24561, 8216, 25085, 7706, 168953, 21237, 33248, 24001, 27317, 8724, 8972, 92523,
    168238, 19631, 27756, 9055, 27969, 164253, 94806, 33325, 90029, 161730, 129404, 24142, 19316,
    24417, 8619, 24434, 30443, 8785, 8585, 132618, 10668, 21345, 168375, 11910, 65644, 168964,
    28207, 10994, 95011, 12925, 168991, 114375, 11246, 88491, 11294, 3456, 114786, 28827, 21047,
    85028, 67178, 98865, 168992, 28969, 169015, 132128, 29022, 120307, 169033, 32264, 169051,
    168336, 32347, 169062, 23395, 82854, 40419, 168169, 33500]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [76147, 31123, 53766, 63986, 23915, 84621, 88758, 53993, 8070, 100296, 76832, 83947, 19537,
    8972, 36404, 79189, 45524, 71499, 69047, 24374, 415, 84962, 32821, 42380, 69641, 87192, 92475,
    169085, 64583, 169098, 20327, 56548, 73538, 43640, 47518, 65416, 84982, 169116, 92522, 43158,
    93920, 88491, 161730, 85577, 71795, 34420, 131539, 168234, 73769, 163728, 9401, 85898, 25237,
    11246, 129404, 111424, 166159, 22217, 98865, 169133, 28969, 165608, 166236, 169144, 169154,
    98060, 169179, 169196]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [33843,76147,2]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [33843, 2, 63809, 43510, 30248, 7337, 18470, 68820, 74409, 18620, 23973, 24168, 120481, 53894,
    78797, 30410, 68845, 31450, 23915, 73538, 29807, 53947, 7724, 7843, 74102, 27269, 7732, 276,
    27559, 18528, 113471, 29651, 7578, 30354, 113482, 24044, 96022, 24632, 30575, 31211, 109194,
    1216, 100098, 88381, 43915, 19469, 169210, 7603, 24952, 53993, 71650, 93811, 125830, 24561,
    113721, 19114, 34104, 74174, 118509, 9072, 70680, 24142, 24536, 19402, 30588, 24739, 27969,
    74067, 29942, 20261, 54365, 28048, 27437, 85809, 113700, 25085, 27386, 8938, 30443, 8785,
    55541, 11883, 113802, 119941, 119742, 24759, 30329, 140635, 120517, 80641, 28207, 85252,
    71213, 114321, 74556, 43253, 120078, 114712, 30989, 11588, 28297, 113330, 119771, 33375,
    30997, 41385, 27358, 19167, 24409, 54880, 27892, 10053, 71968, 120582, 120496, 21419, 56699,
    9678, 28482, 20705, 84063, 94409, 127615, 30635, 28219, 33325, 127783, 57990, 72532, 164894,
    114436, 30480, 28795, 114691, 169225, 28863, 12699, 34765, 114117, 67178, 169239, 169258,
    169274, 115785, 120723, 29036, 32205, 169293, 169299, 23071, 169323, 32236, 169337, 120307,
    168439, 67982, 169033, 45129, 169358, 82428, 32291, 168336, 70443, 127681, 169366, 62080,
    168770, 168112, 169379, 120395, 168467]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [24030, 18414, 23962, 35899, 7317, 76805, 18831, 8216, 176, 43135, 8192, 169406, 33559, 8226,
    7706, 24664, 33187, 24521, 24001, 18706, 7650, 30801, 24651, 8724, 7751, 8917, 21345, 65644,
    10994, 12925, 168643, 58773, 115764, 29072, 116116, 116264, 15635, 127637, 32264, 116909,
    33454, 29385]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [18414, 31123, 105827, 23962, 7325, 30269, 18831, 8216, 19749, 176, 63969, 19386, 108542, 43135,
    8226, 7706, 7751, 31254, 120422, 24664, 9140, 22014, 120574, 24120, 34055, 24651, 28316, 8917,
    28084, 169420, 10016, 113821, 109043, 111345, 10994, 12925, 114318, 169424, 20795, 57206,
    10464, 11713, 80230, 34800, 115764, 29072, 116116, 119595, 120266]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [24030, 18414, 31123, 35899, 64029, 68905, 68856, 121872, 63969, 54053, 43135, 120574, 33559,
    127193, 71719, 7706, 54964, 71777, 100854, 69353, 55287, 55616, 168375, 65644, 33187, 53954,
    31176, 64635, 127493, 19936, 120006, 120649, 122514, 72254, 106992, 72745, 102596, 127637,
    32274, 124957]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [31123, 31150, 105827, 23962, 64029, 78748, 85532, 68856, 71686, 54053, 63969, 31254, 127493,
    34001, 169450, 69561, 71795, 71719, 19749, 7706, 7751, 24664, 71777, 55287, 108542, 57746,
    53954, 120574, 34055, 64635, 10016, 69353, 19936, 120649, 106992, 22014, 72745, 77724, 80230,
    60185, 120266, 127637]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [76147, 76165, 87172, 45752, 26159, 68787, 23902, 42344, 42390, 63986, 41301, 69047, 70656,
    18486, 85787, 31343, 85596, 24947, 85577, 18945, 63961, 96071, 85547, 76482, 83729, 74067,
    68856, 43121, 18590, 32800, 71608, 119340, 54311, 85183, 169467, 85616, 78878, 43080, 100296,
    71671, 76832, 54420, 27464, 109476, 74086, 76272, 169484, 64826, 7578, 70976, 29809, 54842,
    45524, 75081, 165258, 85150, 92522, 26288, 29960, 33630, 76805, 54718, 169498, 83774, 33608,
    72118, 64865, 83947, 71144, 54401, 8972, 47966, 64543, 29942, 27304, 19833, 71917, 76222,
    64720, 8181, 84982, 68951, 43158, 163728, 69660, 87192, 83791, 74960, 8348, 73769, 24396,
    70812, 64929, 79189, 27606, 71650, 7667, 43965, 76827, 79137, 36352, 92475, 48050, 74697,
    76257, 77429, 1426, 24401, 33572, 85976, 79605, 169518, 33292, 169520, 42455, 169538, 42521,
    9401, 76849, 169559, 76545, 92701, 44217, 49984, 56765, 65715, 71948, 85956, 1561, 66241,
    163747, 79617, 19898, 79302, 85879, 85898, 86179, 164827, 76347, 37058, 161590, 34482, 85222,
    32986, 161449, 45946, 169579, 136367, 169589, 57703, 169600, 127457, 169620, 36678, 75109,
    74203, 79463, 83848, 168636, 55742, 56746, 165443, 169644, 65878, 161626, 71220, 100135,
    96792, 169650, 93002, 169667, 93920, 80405, 169687, 86277, 86304, 28669, 44527, 169710,
    122284, 90059, 169722, 86400, 161691, 75230, 164894, 93966, 28729, 46970, 89567, 169728,
    136516, 142478, 160395, 133748, 48948, 169756, 55630, 87222, 69791, 84694, 169766, 169788,
    83859, 169801, 79947, 169818, 74497, 75205, 84069, 56363, 12940, 96728, 87489, 66644, 80398,
    102157, 165482, 169837, 30635, 80052, 72506, 21646, 21674, 56964, 120034, 49645, 89443, 86399,
    37805, 133706, 100305, 95243, 46109, 46113, 93052, 169840, 93074, 169861, 45897, 31728, 89608,
    37445, 69955, 89654, 85016, 169886, 86513, 58392, 169899, 169918, 25586, 169926, 121580,
    86106, 67028, 73718, 66126, 58453, 41446, 24902, 65350, 86134, 100287, 72297, 84878, 101918,
    95405, 45715, 66320, 169948, 69345, 169965, 169972, 49305, 165290, 11955, 92845, 114260,
    79899, 79519, 85252, 120006, 71210, 95075, 169999, 89952, 28652, 76567, 89423, 11285, 170014,
    66804, 57063, 170023, 76391, 74556, 25388, 170043, 99844, 58255, 93104, 95285, 150461, 93847,
    57265, 170059, 89670, 89695, 83884, 170070, 66947, 164268, 57422, 70072, 154701, 84086, 10538,
    42919, 127302, 84132, 22176, 67101, 97061, 4292, 80614, 37597, 75071, 170090, 170101, 22279,
    170120, 99889, 77850, 13168, 170131, 170150, 170163, 95440, 170179, 170198, 80786, 93297,
    170219, 87761, 170237, 100175, 170255, 160121, 170265, 170283, 86592, 86613, 170294, 170308,
    80904, 85058, 170331, 86713, 170350, 99924, 90748, 170354, 38248, 71319, 59224, 170380,
    170394, 59349, 170412, 170431, 90866, 170440, 170459, 170471, 44951, 44975, 94209, 170481,
    170499, 115414, 150283, 97469, 170518, 170533, 99981, 99779, 72971, 59474, 170558, 78568,
    45023, 99989, 170561, 170584, 170596, 170612, 84215, 14084, 170627, 91140, 166236, 170647,
    164329, 170670, 81098, 166913, 137442, 71342, 91199, 81143, 75612, 42029, 84279, 59927, 81219,
    170680, 164952, 154986, 84317, 170701, 170711, 165692, 170722, 164683, 71357, 75687, 84338,
    85333, 60474, 170741, 167079, 74595, 170754, 170770, 86810, 170785, 170805, 76916, 85077,
    51409, 170819, 170833, 170862, 170871, 170883, 14867, 170897, 170922, 170930]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [170947, 170970, 170976, 141203, 171002, 171016, 171038, 127373, 171046, 171059, 171079, 171088,
    171113, 171127, 94231, 52996, 93478, 33486, 171138, 70503, 171158, 35801, 76728, 171170,
    171195, 171200, 171218, 171238, 86938, 86966, 166011, 86990, 98016, 171252, 171270, 118998,
    167718, 83181, 85109, 84956, 171293, 63029, 171298, 164692, 165894, 165091, 165124, 91822,
    87078, 53427, 171316, 92064, 76089, 164590, 94090, 139415, 171333, 76435, 171353, 171362,
    40919, 100413, 76106, 171388, 171394, 42792, 83600, 68703, 171414, 93767, 35854]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [70622, 47239, 7280, 53766, 43505, 23938, 47274, 68820, 23973, 85507, 32777, 83707, 53818,
    26209, 76761, 43640, 18524, 70680, 43661, 42380, 53907, 88758, 78662, 70653, 342, 26233,
    94112, 35996, 24057, 171439, 53796, 43835, 43150, 24230, 32945, 92463, 31460, 84621, 93811,
    87302, 41241, 25085, 54119, 94135, 47443, 92507, 43741, 88845, 161345, 45792, 19853, 54673,
    19600, 31624, 26204, 290, 54819, 100098, 19728, 85660, 70783, 65036, 35980, 7536, 20249,
    92608, 8907, 47891, 64909, 171454, 43987, 79238, 42823, 28038, 69589, 1075, 54563, 88922,
    36404, 45497, 1450, 106037, 32821, 89054, 86166, 44205, 111387, 44268, 70887, 19710, 64927,
    83796, 85950, 161434, 36503, 94895, 85864, 65186, 2220, 3099, 86063, 25156, 171462, 41429,
    76204, 21503, 79318, 9848, 11169, 66635, 69878, 50291, 84850, 90001, 42579, 44625, 26891,
    99874, 44311, 71795, 27523, 43904, 27377, 48395, 171483, 85992, 98901, 77303, 89057, 77459,
    171493, 9972, 11901, 171511, 92576, 84760, 87464, 99805, 92726, 92745, 66607, 12169, 92764,
    92990, 161663, 87210, 12208, 86355, 20767, 171532, 89456, 2763, 37877, 11417, 114631, 43253,
    96904, 37405, 102468, 31964, 37903, 96996, 22156, 93159, 34764, 50501, 171537, 90412, 93223,
    84194, 162197, 171558, 171577, 162210, 86688, 93400, 171592, 99942, 171606, 94519, 97549,
    13964, 97662, 33106, 162463, 81076, 84245, 171617, 171635, 60463, 171653, 171667, 155128,
    171680, 171705, 171712, 5616, 171728, 171754, 116134, 171762, 171780, 39329, 93516, 62765,
    91624, 171796, 171811, 100218, 171831, 40601, 83399, 40827, 40837, 163560, 83504, 163593,
    94290]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [32754, 7303, 23871, 84634, 53896, 7522, 7497, 277, 88806, 27268, 43610, 154564, 43056, 36299,
    139941, 41328, 131540, 43119, 47475, 88742, 354, 27698, 1293, 48252, 28311, 786, 48742, 44191,
    85607, 48122, 8738, 55005, 19584, 8843, 65254, 92676, 85917, 34532, 42665, 41799, 86566,
    38294, 100182, 5026, 171850, 87270, 86898, 45352, 94585, 53523]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [7303, 23871, 27199, 23915, 24030, 35904, 7522, 7497, 154570, 43898, 43610, 139941, 85683,
    119273, 30408, 69176, 19676, 54299, 786, 171860, 19469, 27698, 33559, 55005, 36455, 36264,
    8843, 44191, 165435, 42665, 47495, 73735, 64462, 69085, 161323, 66270, 165462, 65686, 34532,
    44434, 156774, 166101, 140270, 162091, 114487, 12699, 38294, 100182, 81033, 171850, 171878,
    171896, 14809, 171910, 15052, 171932, 171949, 91420, 87270, 45352]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [32754, 70606, 41212, 64056, 7522, 84634, 87348, 23921, 64162, 43056, 36299, 96085, 154570,
    47475, 77110, 54234, 89179, 88742, 18762, 69214, 8738, 48252, 69226, 28311, 786, 171964,
    94158, 48742, 44191, 85917, 85607, 18706, 48122, 55005, 47887, 44354, 65686, 171975, 34533,
    171998, 100320, 172011, 112345, 65969, 97045, 86545, 86566, 3913, 100340, 100368, 87270,
    86898, 83094, 94585, 53523]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [70606, 27199, 24030, 23915, 64056, 70635, 53837, 87348, 7495, 71622, 154570, 47861, 43610,
    69176, 78831, 69214, 96085, 54234, 85683, 43056, 36264, 30408, 74999, 79175, 27698, 33559,
    69226, 19749, 36455, 172026, 65254, 48742, 156774, 171998, 58041, 100320, 112345, 85607,
    79228, 69085, 27843, 119914, 55647, 65686, 55775, 171975, 79862, 34533, 166117, 99048, 10363,
    95267, 90085, 66960, 97045, 129680, 100340, 74566, 86722, 172043, 171878, 14757, 15052, 87270,
    86898, 83094, 84556, 45352, 94585]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [70622, 47239, 53766, 23915, 24030, 23948, 68820, 27199, 23973, 26209, 24374, 42380, 76753,
    43640, 18524, 88758, 69176, 415, 84621, 7495, 35996, 30408, 171439, 41241, 24228, 93811,
    25085, 71731, 161345, 74999, 31624, 19728, 54119, 54865, 19600, 26403, 45497, 128025, 33649,
    35980, 35461, 33559, 8070, 8907, 70769, 42835, 85660, 32821, 43840, 84962, 69085, 33640, 1075,
    27698, 25052, 100098, 54299, 30575, 165937, 2095, 76768, 36404, 64946, 165242, 161506, 46603,
    172048, 172073, 165462, 156774, 171998, 120542, 28038, 71795, 69258, 64462, 26596, 161434,
    165271, 89057, 77459, 86166, 27921, 36550, 25156, 65686, 84744, 9848, 66635, 30871, 166101,
    127615, 66754, 74454, 49623, 58041, 10363, 75354, 171532, 89456, 161835, 44625, 12406, 95267,
    112345, 46645, 43253, 30499, 20149, 114487, 119185, 12649, 99874, 44311, 57524, 93870, 93223,
    71719, 65163, 56575, 55162, 172087, 85864, 172110, 55647, 92576, 84760, 12008, 87700, 87464,
    56313, 34532, 154639, 11169, 66607, 129227, 166117, 69898, 140270, 172126, 21680, 96841,
    96542, 172138, 2792, 58747, 102468, 172155, 120686, 172170, 83924, 166159, 133038, 12699,
    171539, 50921, 25634, 101930, 85313, 162151, 162165, 38149, 164730, 172176, 94519, 75561,
    33401, 162463, 123444, 172043, 171851, 81248, 172197, 172220, 172238, 121148, 172244, 171617,
    171667, 172256, 86790, 14813, 172272, 118812, 116024, 172294, 15052, 172310, 172320, 172341,
    171754, 116152, 172352, 172369, 146981, 39310, 87270, 172393, 93516, 172400, 172417, 172441,
    165883, 100218, 40601, 172454, 83366, 172470, 17930, 172492, 63513, 172502, 83504, 172526,
    163645, 163672, 105796]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [7280, 54, 7303, 43505, 31123, 47274, 23871, 18547, 53818, 53907, 43898, 78662, 43610, 53894,
    154570, 166292, 7513, 20249, 54819, 70653, 342, 171454, 43150, 786, 41429, 47443, 24521,
    88922, 43987, 92507, 36455, 119273, 111387, 7536, 290, 30354, 24980, 64927, 48395, 54673,
    36264, 19469, 151696, 47891, 83796, 10681, 165172, 165300, 21827, 46511, 41385, 27523, 1450,
    171860, 79238, 42823, 33232, 172529, 86063, 171462, 165435, 10878, 99805, 92745, 44434, 92990,
    162091, 11417, 108383, 165582, 162210, 99942, 172550, 171635, 60463, 172568, 171705, 5616,
    116134, 171932, 5824, 171831, 45352, 172586, 83399, 118069]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [32754, 18336, 54, 7303, 63809, 134851, 27154, 23871, 31123, 71499, 18547, 27178, 7513, 342,
    43150, 24521, 83680, 30354, 41594, 68936, 20249, 27523, 24217, 8124, 165376, 73538, 318,
    69197, 78918, 113504, 131539, 161323, 12740, 54365, 69641, 42823, 33232, 172597, 10878,
    111387, 11222, 109742, 56999, 21827, 47069, 127631, 67080, 165582, 30997, 25652, 172615,
    166217, 84475, 83094, 166264, 163453, 172639, 172645]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [43505, 70606, 47274, 31123, 63809, 85507, 134851, 53818, 53907, 47413, 70635, 64056, 53837,
    53796, 43610, 46511, 74409, 41231, 71622, 85683, 35433, 20249, 92608, 71548, 64381, 7822,
    31460, 48742, 113865, 70653, 342, 43835, 64927, 32945, 79175, 79814, 7536, 47443, 78831,
    19749, 48395, 54197, 54234, 119914, 79238, 47891, 83796, 135736, 172026, 165376, 161465,
    58023, 127631, 69583, 27523, 27843, 69226, 42823, 85992, 77303, 94895, 169420, 172668, 172680,
    86063, 171462, 79862, 50291, 49576, 20767, 87238, 100320, 11417, 57155, 37903, 66960, 67080,
    84194, 93400, 162378, 99942, 100340, 172695, 75590, 172715, 75738, 60463, 172568, 116134,
    84475, 84556, 83399, 172639, 63563, 53685]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [7303, 70606, 47274, 31123, 63809, 53907, 7389, 47413, 41269, 53818, 70635, 64056, 23992, 64043,
    53796, 71622, 342, 71644, 74409, 7513, 43835, 35433, 69197, 20249, 113865, 318, 73590, 71548,
    172726, 19469, 64583, 70653, 7536, 78831, 68845, 64923, 172745, 46778, 131539, 701, 83796,
    49249, 161465, 73538, 27317, 36119, 19749, 20303, 54197, 113925, 71011, 172026, 86063, 41693,
    172757, 122257, 49576, 21827, 127631, 66960, 172779, 83680, 69583, 69226, 54234, 55111, 85849,
    149369, 135736, 169420, 50124, 76601, 161655, 109742, 162091, 57155, 77700, 67080, 75402,
    84194, 172796, 93404, 162378, 172695, 75590, 172811, 75738, 172568, 84475, 84482, 83094,
    84556, 172822, 110793, 91870, 172639, 154323]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [70606, 7280, 47239, 43505, 47274, 68820, 27199, 32777, 85507, 64056, 53818, 26209, 83707,
    47413, 43581, 64201, 76761, 53907, 53837, 18524, 18762, 70635, 70653, 69176, 85532, 78748,
    342, 78662, 85124, 53796, 47443, 43835, 84621, 171439, 85632, 71622, 78863, 27284, 68886,
    94112, 54234, 85683, 18909, 85672, 43056, 132774, 74999, 47458, 85750, 47861, 41241, 88881,
    94135, 85660, 78881, 53922, 78831, 64927, 172847, 96085, 161345, 79175, 47891, 35980, 921,
    64619, 92608, 48338, 43741, 119914, 70769, 65036, 2095, 66205, 19710, 88922, 19728, 19749,
    19600, 8907, 32821, 42823, 85950, 89057, 48742, 48784, 69589, 70787, 69214, 64909, 54563,
    36404, 45459, 69226, 19294, 48395, 27757, 83796, 55828, 44341, 85992, 55138, 77303, 86166,
    79814, 161465, 86093, 7536, 85607, 70887, 54297, 27843, 19307, 64946, 79238, 47824, 96171,
    75287, 171964, 77205, 85864, 9972, 172026, 75311, 36550, 172680, 25156, 171462, 65254, 76204,
    171975, 48813, 9848, 79862, 86218, 34533, 50206, 50736, 86297, 12246, 50355, 49659, 58041,
    100320, 90085, 72231, 65943, 112345, 172863, 86145, 78900, 85809, 79228, 43904, 27377, 96133,
    65163, 66315, 74180, 86036, 55494, 169420, 3113, 86063, 172869, 65686, 55775, 84760, 56831,
    49388, 80641, 84817, 87472, 50124, 92931, 66513, 96708, 172892, 79992, 66635, 96738, 171998,
    65900, 69878, 50301, 57957, 84860, 86355, 86372, 87238, 89456, 74534, 58072, 172897, 96879,
    57094, 11417, 45873, 72065, 37370, 21920, 172912, 80170, 85265, 66960, 41828, 83912, 11650,
    58808, 28296, 50514, 171539, 3913, 75443, 172938, 84194, 97189, 86641, 172956, 86688, 80918,
    93400, 150829, 172968, 99942, 95476, 137194, 100340, 97522, 74566, 172983, 100204, 81067,
    81076, 86722, 84245, 100368, 81232, 173006, 81556, 173021, 173030, 171635, 173048, 86746,
    86769, 14757, 171754, 116134, 171762, 171780, 173070, 173074, 84441, 87270, 62626, 86898,
    172400, 83077, 32566, 83094, 84556, 40601, 45352, 83399, 94585, 83504, 83534, 53523]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [32754, 53766, 23973, 41212, 42380, 23938, 85490, 87302, 92463, 84634, 36299, 78730, 89054,
    64149, 92405, 30408, 47475, 25085, 28311, 87314, 43661, 18714, 20249, 100098, 43987, 92507,
    1450, 54119, 44191, 84844, 37903, 26204, 48252, 55005, 96146, 45792, 54864, 173100, 92576,
    21541, 92726, 92990, 44268, 31964, 162125, 90310, 22156, 34764, 86566, 90412, 93223, 93240,
    90506, 173105, 81046, 91624, 160379]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [53774, 63836, 23973, 63809, 23915, 42380, 24111, 78801, 43640, 43661, 84634, 92463, 20249,
    87302, 35996, 70680, 100098, 54197, 35461, 25085, 84728, 30408, 28038, 1450, 54119, 54865,
    55851, 156774, 58696, 27523, 27698, 87348, 20303, 71548, 89030, 173122, 173146, 41429, 92745,
    3305, 92990, 99048, 44268, 72202, 31964, 162125, 22156, 93240, 146276, 171617, 75738, 163560,
    160379]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [7271]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [47229, 53774, 18398, 63809, 64043, 23915, 68768, 24111, 24067, 85490, 78801, 18977, 63911,
    84634, 78730, 43640, 64467, 54657, 64583, 35461, 70681, 47946, 53872, 30408, 21195, 69075,
    74860, 84728, 85849, 84682, 84844, 156774, 64149, 74409, 47928, 71548, 47659, 55851, 65481,
    79498, 65769, 173153, 3305, 69902, 173175, 99048, 86341, 58696, 127631, 31964, 75237, 84712,
    75738, 86817, 76679, 83152, 83366]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [63836, 70606, 53774, 47239, 23915, 47274, 24030, 68768, 23948, 63809, 27199, 31123, 53818,
    64043, 64056, 47413, 53905, 27419, 70643, 7389, 41231, 41269, 53796, 69176, 78801, 76761,
    30408, 35461, 53837, 18762, 43835, 74409, 43056, 94649, 70635, 47458, 35433, 30553, 29691,
    74860, 71622, 83718, 33559, 54234, 64549, 85683, 70737, 53922, 76768, 45459, 8070, 172726,
    74985, 64583, 78831, 318, 54297, 69085, 27843, 98699, 74999, 2095, 113865, 83680, 7536, 70887,
    69214, 54197, 70769, 79175, 71864, 70728, 1099, 47928, 69226, 20303, 71548, 83792, 55828,
    55111, 85849, 76239, 156774, 49576, 58698, 74534, 28038, 84962, 64923, 19749, 36550, 76204,
    95002, 49249, 66448, 11926, 79862, 87700, 76378, 50124, 34533, 69902, 87238, 58041, 72202,
    127631, 66960, 67080, 43848, 69197, 69583, 71795, 78918, 54563, 48371, 75102, 26596, 65163,
    36608, 172087, 76247, 172026, 71032, 75311, 48533, 86063, 71988, 79793, 65686, 49233, 75150,
    10955, 56831, 173188, 65769, 84817, 76601, 173153, 66607, 50273, 58613, 173175, 145391, 99048,
    21680, 49623, 171532, 100320, 95267, 65943, 72065, 57155, 36808, 65339, 83924, 72279, 50921,
    3913, 80764, 75437, 75443, 172938, 80827, 85313, 84194, 173201, 172796, 67376, 75516, 173220,
    173243, 99942, 173261, 172695, 74566, 75581, 168321, 75590, 162463, 81076, 59881, 172043,
    85449, 123530, 173264, 75738, 75763, 173283, 81752, 75785, 75816, 172393, 62626, 93516,
    159219, 71479, 84475, 83094, 86914, 84537, 84556, 63193, 83366, 83399, 83494, 83504, 53685]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [70622, 68820, 85507, 42380, 26209, 23973, 24111, 35996, 43640, 161345, 415, 84621, 64381,
    35980, 100098, 85660, 36404, 48784, 18524, 19728, 25085, 54119, 32945, 71731, 19600, 27757,
    79238, 47891, 32821, 48742, 79814, 90085, 42823, 89057, 46603, 12008, 65900, 74454, 89456,
    162165, 173302, 60463, 86790, 165883, 40601, 172454, 173325]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [35444, 70622, 68820, 53787, 26209, 23973, 64149, 7495, 63911, 42507, 18977, 84621, 35996,
    45626, 35980, 415, 36119, 7761, 113925, 53872, 54003, 69273, 100098, 32821, 85247, 71011,
    74454, 23992, 68845, 32945, 71731, 65173, 46603, 55169, 12008, 66533, 50736, 122257, 12246,
    109742, 57039, 72569, 12406, 37370, 66038, 80599, 57532, 173336, 75402, 162165, 173352, 38640,
    173368, 86790, 84482, 172822, 165883, 110793, 173325, 163672]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [18398, 68820, 47229, 53787, 24111, 26209, 63911, 24067, 79066, 18977, 69273, 64467, 64149,
    84621, 53993, 64619, 47946, 65173, 32821, 48784, 53872, 25085, 48310, 32945, 7761, 54657,
    27757, 79238, 47891, 55138, 77205, 85247, 48742, 48752, 49287, 49361, 75237, 79564, 45626,
    54690, 19728, 47659, 42823, 65481, 149369, 55162, 46603, 86166, 55169, 172668, 66533, 50736,
    65900, 3358, 80073, 80117, 90085, 66038, 85187, 86790, 84482, 62861, 83534, 87143]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [35444, 70622, 53787, 24111, 64149, 47381, 63911, 24067, 45450, 45626, 42507, 79066, 18977,
    69273, 54632, 27508, 53993, 64976, 55138, 113925, 65173, 71011, 53872, 31386, 8211, 54139,
    7761, 54657, 27757, 79238, 47891, 69155, 48742, 48752, 167965, 80117, 90085, 75237, 54690,
    48084, 54119, 71744, 71731, 113652, 55166, 55169, 55204, 66533, 50736, 65900, 74454, 109742,
    57039, 72569, 66038, 71102, 57532, 173336, 162165, 59556, 81323, 84482, 84601, 173325, 163672]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [31123, 23948, 68797, 43510, 53766, 63809, 47239, 23902, 23915, 24030, 70622, 71499, 23992,
    30410, 74409, 74846, 18848, 24500, 53894, 64149, 43196, 45454, 53993, 43121, 85596, 35433,
    31386, 68856, 29691, 27317, 68936, 71650, 41385, 24217, 29942, 47928, 68949, 30541, 71917,
    76768, 47966, 24587, 24401, 76583, 35461, 71795, 71622, 74086, 69197, 33559, 69085, 74374,
    46778, 74102, 166085, 69226, 48371, 19749, 71548, 54299, 76271, 113504, 71744, 26243, 64252,
    43753, 54180, 70728, 54119, 71731, 30375, 71557, 19525, 100296, 76832, 70690, 69583, 64946,
    54365, 24228, 71719, 54657, 64923, 43158, 27508, 25052, 54861, 168234, 19631, 92635, 64583,
    64879, 64419, 131539, 71825, 99752, 77015, 54964, 71772, 71777, 78995, 128536, 28084, 69641,
    72118, 64700, 27677, 79203, 70783, 55166, 77221, 69328, 69353, 126712, 71990, 1745, 120582,
    65622, 120602, 173380, 120611, 65271, 56744, 65452, 2095, 71011, 72172, 9498, 9644, 119146,
    173405, 71077, 72056, 71864, 55111, 55368, 65481, 85849, 114576, 55541, 169600, 119941, 55616,
    127512, 119742, 24759, 120496, 36690, 21419, 37045, 173408, 122090, 74497, 168005, 127783,
    74454, 10340, 72219, 12406, 121029, 58106, 173431, 58123, 74556, 20920, 25422, 77700, 173452,
    127631, 57408, 173468, 75274, 57532, 108389, 106495, 127937, 72814, 30997, 75402, 165242,
    165271, 65163, 56548, 56575, 69700, 10710, 169420, 56614, 71041, 65603, 119961, 119969, 9678,
    76335, 26774, 75048, 173477, 75205, 66607, 171998, 127615, 11222, 57957, 122257, 80442, 66783,
    72506, 21680, 31924, 58023, 96521, 41724, 11328, 109566, 47069, 170059, 120686, 72716, 75389,
    72745, 85016, 25486, 76893, 75263, 86106, 72279, 120119, 56495, 101930, 72364, 30891, 56774,
    88556, 79926, 28482, 127256, 58613, 169837, 69898, 57990, 173502, 72532, 56999, 87238, 75354,
    58087, 30480, 58236, 20149, 41760, 114528, 85285, 71311, 102553, 107037, 28274, 72307, 93193,
    122592, 98865, 75067, 58544, 21578, 69458, 28527, 111369, 31899, 173515, 85028, 77784, 173535,
    162165, 84194, 129628, 170283, 173540, 59154, 13390, 173556, 173577, 173586, 75516, 173602,
    173620, 93404, 173642, 75545, 162327, 162378, 44989, 173243, 164730, 173654, 173666, 172176,
    99431, 129733, 115448, 28991, 97526, 75561, 172695, 173690, 173698, 33401, 75590, 72982,
    173723, 170637, 173741, 123345, 173755, 71342, 72995, 173772, 81154, 42040, 169142, 172043,
    172197, 172811, 173787, 60195, 173799, 25801, 103108, 173812, 78057, 74595, 75763, 173832,
    60590, 173843, 118749, 51409, 173861, 5557, 86851, 14905, 173872, 173894, 173912, 33822,
    141224, 15154, 171949, 173923, 173936, 173959, 173979, 78632, 61250, 61266, 120240, 173999,
    103713, 174007, 174024, 174045, 174056, 174073, 174086, 82075, 25961, 174108, 174115, 124292,
    126777, 174134, 174155, 120307, 124439, 61581, 67942, 127637, 73275, 174164, 174188, 174206,
    126323, 15942, 174223, 127717, 68036, 174229, 104336, 82512, 174244, 162870, 174265, 174279,
    116995, 174300, 126600, 174311, 61896, 174334, 40094, 70443, 75935, 62039, 75944, 74326,
    75958, 73368, 73379, 62272, 174349, 40300, 42105, 174360, 174374, 174394, 16935, 174400,
    127878, 127453, 75988, 174423, 110698, 174438, 93516, 76033, 76706, 70503, 174460, 174464,
    174494, 76728, 174498, 174516, 174534, 84475, 174559, 83094, 86914, 100396, 29500, 171278,
    83152, 117685, 168190, 62941, 154234, 84556, 174563, 84956, 174583, 174603, 174623]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [63079, 174637, 174641, 63193, 87078, 174668, 168882, 125407, 174672, 23505, 174694, 93684,
    174710, 108929, 125497, 174728, 68529, 174738, 174758, 70572, 174770, 125621, 17713, 17737,
    174798, 174808, 166264, 63448, 172639, 172502, 63529, 163568, 172526, 174831, 172645, 41026,
    83624, 53685, 163645, 163672, 174846, 105796, 174848]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [76147, 18336, 76165, 26159, 68820, 109092, 23973, 63911, 27199, 7515, 35980, 7495, 35996,
    63986, 26209, 70656, 53954, 18590, 74067, 7578, 73590, 63961, 318, 43965, 69176, 76482, 68845,
    76805, 30354, 71644, 71671, 169467, 24651, 8124, 100098, 64462, 71608, 74860, 76512, 121911,
    64826, 107703, 43968, 121813, 64353, 74384, 8348, 54865, 74999, 8852, 69258, 54401, 74697,
    27386, 33572, 27606, 96082, 113654, 73538, 27304, 93811, 64635, 64929, 74960, 19469, 8907,
    1561, 76545, 33187, 53947, 33640, 36214, 30575, 174867, 169210, 169538, 133811, 45946, 174895,
    41693, 10878, 172757, 76510, 72202, 119398, 28038, 26288, 174911, 73769, 75102, 71948, 26596,
    72134, 149369, 174919, 174940, 174948, 174973, 66635, 93000, 122644, 161655, 13028, 56421,
    56960, 174985, 120542, 122175, 166388, 46645, 43253, 12566, 172170, 145772, 169899, 66129,
    108383, 38074, 76610, 72296, 76638, 43915, 74910, 8719, 161477, 9401, 76849, 172087, 71881,
    175001, 66346, 127471, 48940, 25158, 55647, 150437, 120517, 87680, 99809, 102077, 28549,
    75314, 80398, 140270, 175017, 172126, 175026, 170014, 166159, 132708, 25652, 175040, 85313,
    175066, 90687, 115213, 86592, 166723, 175078, 175097, 72909, 166767, 175109, 175121, 162463,
    175147, 175157, 175172, 86810, 170785, 123854, 81750, 175185, 175202, 116024, 39181, 60770,
    175218, 175235, 70281, 86879, 175249, 175270, 84519, 165883, 63029, 63048, 175283, 40626,
    175311, 175314, 76089, 83583, 53568, 175337, 175344]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [32754, 27154, 7303, 18547, 27178, 42380, 96071, 7640, 54311, 93881, 33649, 41594, 64720, 55005,
    36404, 79189, 32821, 27210, 69047, 24374, 47518, 42835, 45524, 84621, 25064, 45497, 169116,
    92522, 19334, 175371, 65686, 10885, 415, 85577, 29651, 42855, 20249, 92475, 169085, 42823,
    169667, 100305, 46970, 43640, 77429, 27698, 161345, 29960, 106034, 166315, 44027, 69684, 9848,
    119153, 102813, 57039, 67080, 165582, 94976, 90989, 175379, 175402, 175421, 172441, 73448,
    175436, 163453, 167913]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [33843,32754,2]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [7303, 35444, 42344, 87172, 41301, 70635, 30308, 47413, 96071, 64043, 53796, 18520, 54311,
    24947, 36404, 69047, 85577, 43827, 54197, 76469, 45497, 85183, 45524, 175448, 24374, 27332,
    71686, 32821, 53818, 84621, 415, 83729, 64720, 42835, 1216, 42507, 69660, 19482, 76529, 55169,
    112253, 7536, 77429, 27698, 76827, 54234, 71922, 31624, 79463, 11926, 169667, 49576, 73718,
    78831, 54563, 64549, 29960, 19600, 19262, 69155, 166315, 66320, 75109, 65686, 84744, 66533,
    96732, 102813, 12246, 58687, 57039, 46970, 89567, 57155, 45897, 2924, 58360, 66038, 67101,
    65350, 50921, 99924, 175457, 75687, 75738, 38943, 39479, 67858, 71479, 84482, 175479, 172441,
    73448, 92064]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [7287, 35444, 42344, 27178, 30308, 70635, 64029, 29698, 68760, 63887, 64043, 47413, 276, 53796,
    63969, 27269, 27210, 99735, 69047, 7640, 71580, 8211, 54460, 119872, 43827, 71686, 54470,
    55169, 27523, 1216, 69273, 42507, 69660, 8233, 175496, 76529, 66436, 7536, 27332, 54805,
    55005, 19197, 64814, 92474, 166319, 173100, 98727, 71968, 55310, 96732, 102813, 169667, 41740,
    33871, 69088, 64549, 54632, 8938, 54880, 26506, 69155, 175509, 66320, 57703, 175526, 20477,
    113227, 56765, 44415, 50273, 106867, 175550, 108662, 57039, 46970, 57139, 93074, 72254, 2924,
    72730, 66038, 42949, 94976, 22267, 175560, 76653, 75738, 75785, 175578, 175585, 119794,
    175608, 175623, 39479, 67858, 82050, 108017, 175638, 175649, 73448, 73519]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [2, 33843, 18336, 7287, 7337, 30248, 63911, 23973, 64029, 30824, 68820, 68905, 119872, 7495,
    36012, 7515, 24044, 74939, 27178, 29651, 33886, 7578, 54045, 8098, 30391, 276, 54053, 27269,
    71686, 63969, 73538, 53947, 120574, 74067, 68845, 118315, 69273, 99735, 19114, 100731, 74174,
    93811, 24561, 27386, 46844, 30588, 168523, 7640, 69561, 53954, 27523, 1216, 107703, 100098,
    100984, 30575, 77129, 31211, 55169, 109628, 26233, 33871, 69209, 64635, 19469, 71968, 69362,
    30354, 73735, 65396, 71580, 43968, 8124, 72081, 119925, 43915, 69660, 8938, 54880, 30443,
    28102, 127471, 74056, 140586, 57738, 9604, 114212, 101515, 30925, 85252, 120649, 74492,
    109231, 114436, 38016, 43253, 72254, 106992, 26892, 57429, 72296, 120138, 107059, 25652,
    76638, 25023, 27304, 64462, 33640, 8785, 66346, 10746, 127537, 55647, 72021, 56148, 27969,
    127591, 120517, 21585, 122514, 28026, 28549, 12167, 161663, 120542, 94424, 72202, 74218,
    119398, 41740, 30499, 65968, 41790, 175672, 72766, 77724, 38074, 102596, 22267, 25786, 175687,
    120736, 14721, 86840, 175711, 75794, 39181, 175585, 119794, 175222, 175608, 22959, 175235,
    175249, 175714, 119098, 175730, 175756, 75900, 175762, 175787, 175798, 73341, 124840, 127698,
    175819, 68302, 175834, 75981, 175848]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [27199, 63871, 27154, 78698, 18620, 24168, 24057, 113569, 18528, 7732, 18590, 113471, 28038,
    42507, 27606, 101000, 100839, 8901, 27648, 175526, 20477, 24776, 9681, 9206, 7603, 76482,
    74697, 19402, 120548, 37633, 28207, 114321, 114487, 114691, 114712, 28808, 114117, 75811,
    119540, 116444]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [27154, 74671, 105874, 68811, 18620, 35965, 43597, 24057, 7732, 27559, 18528, 74759, 120548,
    77072, 175867, 24952, 27698, 27844, 42507, 27606, 69305, 54070, 27648, 101103, 11891, 9206,
    113471, 7603, 77110, 19402, 24776, 56113, 37633, 114321, 114712, 28808, 66911, 34765, 37543,
    119540, 16360, 117275]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [27199, 63871, 68811, 78698, 35444, 33572, 318, 8233, 47345, 18590, 54401, 175887, 28038, 8211,
    42507, 69305, 7536, 69176, 76482, 43827, 54003, 54805, 69258, 74384, 54070, 54980, 66320,
    20477, 175026, 57139, 2924, 13108, 75785, 116028, 60770, 119540, 76703, 73240, 120277, 124505,
    73281, 120357]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [63871, 27154, 105874, 68811, 35452, 74028, 318, 8233, 27844, 47345, 18528, 64619, 101103,
    18590, 8211, 42507, 69305, 109495, 74759, 54070, 55221, 66911, 113471, 68873, 69258, 77110,
    45709, 72101, 54980, 163885, 56113, 101980, 56337, 11159, 65834, 175889, 126898, 106944,
    57139, 102447, 2924, 37543, 57552, 77793, 120277, 73281, 120357, 127866, 117275]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [76147, 76165, 42344, 35444, 53785, 53796, 63911, 70635, 27199, 63986, 70656, 64043, 29698,
    76469, 53907, 53872, 30336, 27419, 69047, 43827, 318, 47413, 18590, 47458, 83729, 76482,
    53954, 74067, 69273, 76805, 54281, 43965, 7761, 54307, 69176, 68845, 54401, 76177, 63961,
    71644, 43968, 42507, 54197, 18977, 64549, 76272, 54003, 71144, 74384, 73590, 8211, 71608,
    74860, 29809, 54632, 54764, 54945, 55007, 54234, 76512, 71686, 175448, 54805, 69258, 76827,
    27606, 71671, 71922, 54880, 76545, 53922, 7536, 27332, 64720, 27304, 1216, 64929, 74960,
    54139, 74985, 74999, 83774, 19482, 55169, 55186, 36550, 167965, 74697, 64462, 64543, 69660,
    8348, 78990, 19262, 73769, 113652, 75102, 69155, 96176, 65173, 71881, 55324, 55728, 49233,
    56765, 76510, 49576, 65339, 28038, 174911, 74910, 26506, 85002, 71948, 66241, 164636, 113925,
    71959, 45946, 66320, 169579, 71968, 48557, 75109, 84069, 44415, 76567, 72202, 46970, 46645,
    2924, 58360, 175911, 36808, 73718, 66129, 67101, 76610, 30575, 55836, 79617, 9401, 19898,
    65542, 127457, 75311, 55310, 55759, 57823, 107857, 66533, 75314, 57907, 80372, 71220, 50273,
    80398, 140270, 175017, 172126, 120060, 58041, 58687, 75230, 57039, 72569, 166388, 170014,
    58212, 93074, 57155, 57262, 58747, 57265, 57396, 70072, 66038, 173336, 122708, 37597, 58564,
    72835, 86592, 75503, 175560, 166767, 173261, 175457, 72971, 59474, 45023, 59556, 70214, 75612,
    175921, 22611, 60107, 71357, 173368, 75738, 107966, 38943, 76916, 175941, 78111, 75785,
    116024, 60770, 109282, 175952, 175975, 175249, 175984, 39479, 75861, 76703, 67858, 82050,
    76936, 84427, 62630, 176013, 71457, 84482, 84519, 85096, 86938, 63029, 76077, 73459, 175314,
    76089, 176017, 87999, 63646, 63708, 73519]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [23973, 70606, 87172, 68760, 26159, 68820, 26209, 68768, 30308, 85577, 53818, 53833, 96071,
    24947, 119340, 35996, 107703, 7495, 7515, 35980, 7578, 70887, 33572, 20303, 70976, 64826, 701,
    76204, 73538, 78831, 54690, 36352, 76786, 36214, 19469, 1561, 169518, 76247, 135736, 79463,
    76347, 93223, 53947, 77429, 100098, 27386, 33640, 85183, 45524, 75081, 26596, 72134, 76529,
    10777, 65686, 11926, 76601, 102077, 56960, 171532, 89567, 45897, 10460, 96935, 12562, 83924,
    89821, 76638, 85058, 74566, 38640, 75687, 75816, 71479, 84506, 165883, 175283, 73448, 173325]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [18336, 23973, 35860, 68760, 68820, 27178, 30308, 64378, 64029, 53816, 276, 63969, 7495, 33871,
    63887, 7441, 7515, 71580, 107703, 54460, 7578, 33572, 54336, 54734, 64826, 8852, 71513, 76786,
    54470, 73538, 54690, 54017, 8233, 19197, 36214, 19469, 54934, 66346, 66436, 11928, 41740,
    28795, 76638, 27386, 33640, 69088, 76529, 175001, 55221, 56627, 102077, 65834, 56960, 72254,
    72730, 57503, 72296, 57541, 25652, 59366, 72909, 76653, 85077, 120178, 39181, 176041, 71479,
    176051, 175283, 73448, 40626, 142090]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [63836, 35860, 68760, 70606, 26159, 24111, 45626, 47274, 85577, 47381, 68768, 53816, 53837,
    24067, 18762, 70887, 43056, 54734, 76786, 69214, 45459, 27843, 64826, 54903, 54934, 64976,
    55138, 76247, 48985, 78831, 54690, 54017, 70812, 33572, 20303, 45524, 26596, 55204, 56627,
    76347, 57541, 48084, 8233, 75081, 73667, 55926, 69731, 10777, 79463, 76204, 65686, 66448,
    76601, 73701, 50419, 171532, 41740, 45897, 89670, 83924, 12811, 75475, 85058, 67376, 59366,
    74566, 162463, 59811, 75687, 85077, 176078, 75816, 71479, 73448, 76737]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [70606, 35860, 68760, 68820, 27178, 64378, 30308, 53833, 33871, 63973, 276, 53816, 64029, 24067,
    18762, 63887, 54336, 74865, 7515, 107703, 54460, 24000, 64305, 54734, 76786, 71697, 54903,
    35599, 48985, 26488, 54934, 166319, 55138, 55204, 72791, 71513, 73538, 64189, 54690, 8233,
    20303, 19197, 54472, 64976, 55388, 72147, 69731, 56627, 66373, 45856, 38065, 73735, 77429,
    48084, 24561, 54017, 75020, 76529, 56730, 46060, 102077, 65834, 50215, 50419, 41740, 72254,
    72730, 57503, 12811, 76638, 67376, 59366, 72924, 176089, 76653, 74566, 59774, 59811, 75816,
    71479, 53416, 73448, 76737]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [18336, 35860, 68760, 30248, 35444, 68820, 27199, 27178, 63871, 43559, 63911, 68811, 53796,
    64029, 63887, 7515, 64378, 276, 27269, 64043, 30308, 47345, 71513, 53872, 318, 29698, 69540,
    47413, 18652, 53954, 30336, 43827, 63969, 69273, 68905, 7441, 33871, 68845, 73538, 53947,
    7536, 64097, 54401, 8211, 47458, 54281, 8233, 54336, 71580, 107703, 54041, 54307, 24561,
    54070, 69561, 54003, 71608, 76512, 71686, 54260, 54460, 54470, 73590, 42507, 64635, 64549,
    109495, 54092, 121909, 69176, 25023, 1216, 43915, 31477, 69155, 71644, 54945, 54805, 93811,
    54017, 55007, 69660, 71697, 64573, 64436, 55169, 48084, 100984, 74960, 69088, 71671, 71922,
    19197, 54734, 54632, 54880, 92474, 54934, 33927, 74056, 27332, 73735, 65396, 72081, 69305,
    64814, 74999, 19469, 31211, 26506, 65073, 76529, 71881, 55221, 71968, 140586, 69362, 72021,
    66436, 55324, 72202, 74218, 72254, 28795, 2924, 72296, 76638, 69258, 33640, 72101, 9003,
    54980, 24268, 35624, 65055, 69684, 71959, 72147, 66320, 55186, 28102, 127471, 75310, 69731,
    56113, 72373, 72407, 11928, 21585, 74118, 102077, 65834, 44415, 50215, 57039, 41740, 57139,
    57262, 57265, 72730, 66027, 66038, 72791, 25652, 47738, 74174, 71948, 72343, 76302, 9401,
    66288, 66346, 65542, 56627, 57738, 56681, 75109, 55310, 55759, 46060, 56765, 65769, 122514,
    28026, 56907, 84075, 50273, 66699, 140270, 56960, 172126, 50419, 122320, 57121, 43253, 30499,
    72065, 69951, 70060, 66002, 72766, 126055, 77724, 57503, 67113, 42949, 102596, 102666, 58586,
    72835, 59198, 72878, 59366, 72909, 123021, 175560, 176089, 76653, 72937, 72949, 72971, 123232,
    137423, 70214, 176109, 59969, 22611, 75634, 73050, 73108, 107966, 85077, 120178, 116028,
    75794, 175585, 60770, 61085, 61118, 73198, 39479, 67858, 73240, 119098, 6184, 120277, 73254,
    70366, 73281, 75900, 61910, 104646, 73331, 62117, 120357, 110528, 73354, 68302, 105041,
    125098, 73402, 97931, 164496, 171295, 63029, 63049, 73448, 40626, 73459, 125610, 63362,
    142090, 68676, 70587, 73519]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [33843, 76147, 7287, 7337, 23973, 63986, 63961, 74028, 64462, 35423, 74067, 27253, 29651, 76482,
    64929, 7495, 27523, 54690, 99735, 43968, 27386, 8938, 176124, 120138, 18590, 28038, 74384,
    100098, 30575, 85252, 99809, 58360, 22267, 58564, 127321, 176130, 119794, 175222, 175249,
    76703, 175730, 176051, 93547]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [33843, 27154, 23864, 7287, 35423, 64462, 74028, 27386, 7337, 33649, 99735, 27253, 29651, 74067,
    18528, 176156, 64619, 74148, 74718, 27523, 28048, 43968, 100098, 19114, 126851, 30588, 8301,
    9604, 114212, 74749, 106944, 107059, 68873, 45709, 74759, 30575, 8938, 119056, 49797, 11883,
    127591, 99809, 110050, 66155, 120138, 127321, 119794, 104141, 124550, 176051, 93547, 32556,
    176169]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [33843, 76147, 53833, 63986, 76469, 63961, 47516, 64462, 53905, 35423, 71528, 53922, 64189,
    74067, 76482, 64720, 54690, 64619, 64929, 24184, 54903, 75020, 72178, 43965, 43968, 74384,
    30575, 35599, 119056, 175526, 74426, 48557, 56202, 44233, 167965, 76506, 49576, 72615, 58761,
    38065, 127321, 78111, 61237, 76703, 63065]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [33843, 23864, 7287, 63961, 7337, 35423, 74035, 69066, 74028, 47516, 8101, 53922, 64233, 74067,
    27253, 99735, 64929, 33886, 64619, 24184, 74148, 64112, 69209, 27523, 54690, 45709, 126851,
    30584, 35599, 118513, 72178, 55658, 114212, 57235, 120138, 107059, 71528, 396, 68873, 8938,
    69141, 54795, 119056, 49797, 57703, 69724, 56109, 9604, 56161, 69389, 176186, 72615, 38065,
    66155, 25637, 74254, 119794, 40144, 74649, 93547, 176169]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R00.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (0,1,3) (7,7,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (0,1,3) (7,5,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (0,1,3) (5,7,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (0,1,3) (5,5,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,3,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (0,1,3) (7,3,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (0,1,3) (7,1,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (0,1,3) (5,3,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (0,1,3) (5,1,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,1,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,7,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,5,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,7,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,5,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,3,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,3,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,1,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,3,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,1,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,1,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (0,1,3) (7,-1,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (0,1,3) (7,-3,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (0,1,3) (5,-1,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (0,1,3) (5,-3,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,-1,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (0,1,3) (7,-5,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (0,1,3) (7,-7,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (0,1,3) (5,-5,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (0,1,3) (5,-7,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,-3,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,-1,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,-3,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-1,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-3,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-1,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,-5,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,-7,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-5,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-7,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-3,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,7,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,5,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,7,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,5,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,3,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,3,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,1,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,3,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,1,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,1,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (0,1,3) (-5,7,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (0,1,3) (-5,5,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (0,1,3) (-7,7,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (0,1,3) (-7,5,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,3,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (0,1,3) (-5,3,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (0,1,3) (-5,1,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (0,1,3) (-7,3,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (0,1,3) (-7,1,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,1,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-1,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-3,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,-1,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,-3,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-1,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-5,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-7,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,-5,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,-7,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-3,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (0,1,3) (-5,-1,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (0,1,3) (-5,-3,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (0,1,3) (-7,-1,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (0,1,3) (-7,-3,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,-1,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (0,1,3) (-5,-5,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (0,1,3) (-5,-7,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (0,1,3) (-7,-5,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (0,1,3) (-7,-7,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,-3,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (0,1,3) (0,0,-1) (1,1,0) R00.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (0,1,3) (0,0,-1) (1,1,0) R00.union 0 :=
  done0

end Sun273568.Quad.Geo5.R00.NegZ
