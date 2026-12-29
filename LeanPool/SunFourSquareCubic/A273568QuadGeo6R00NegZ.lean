/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R00Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R00.NegZ
/-- Packed bitset 0 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask0 : Nat := sunMask% [
  "fffffff66273f6f273f77333f6f2f3f66273f6e237ff6f77f66f77f66673ff6233fefafbf6f23bffffffff",
  "fabbf6f2f3fffffff77f77ff627bf663b3ffffff66f62be6f26b67f3abf662fbe6626b66e2abffffffeeea",
  "abf7737befeaabf6762b67762b7773bbefeeab6ffffbfffffff7733b6fe26b66732bffffff766f23e6f263",
  "677767f6f2f3e6626367e263g12/6ff2e3effaabf6766f6676237773b3ffeeab66f2f3g12/6662fb666323",
  "ffffff66f223f6f26367f363f672f3e672f3e6f22366f22776722366726b67722bf6f3276676677773bfef",
  "faab66fff7ffffff77733366f26beefbabffffff666623f7f77367f777f66ff3e666f3eeeeabf66f27666e",
  "23666667676e2bf6f6236676637777b3ffffbbfef6f3fffffff7773366666fefefabffffff6f6f23efff63",
  "7f7f2bff6ff3efff636fef63ff6f2f6f6f237f7f736fff23ffffa36fff23ffffbbefffabg12/7fff7f6f6f",
  "6b6f6f6fffffff76fa23f6f263fff323fefafbf6f26376f22376f227fefaab76f26bfffabbfffa2376f223",
  "77f7f7fffafbf6fff3g12/76ff7b7ef323g126/e762fbe7f26bfffbbbf762ffe7f36f67e32b6f622f67e66",
  "b67e26b67666ff77f2b67722b7773fbefeafbf7f2fbffffff77773b7f727b67632fffffff777333f7fff3f",
  "773b3f773fffff3f377f33377733f77f33b77737bg10/bb777777777fb3ffffbf77f3fbffffff7f7333777",
  "37b777b33g12/e7f36b6773fbf76ffbe7636f67e76f67632f67632b67737b67632fff732beffbabf773bbe",
  "febab67f7ffffffff77777f67636b7f6b2g247/666327e6f37ff77fa7ffffffeeebffffffff6f77ef66632",
  "7676377676327f67327667f277773f7efebbfeefbffffffff777b776f637f66632fffffff66f263e6f27f6",
  "77767f663f3ffffff77f37366666f666263666263676f6ff67a6f6e7263ffffffefeafb66f2f3ffffff777",
  "77766626b6667f3g247/773bbf6fffbff73abf663fbf673ebf6e3abf663aff763ebf663fbff67abf677eff",
  "677abffffffffebaff6f3fbg13/66febf663affffffff76f2bf6fa6bffffabf666fbf6626bf6e32bffe22f",
  "f6fa2ff7626bf7622bf6722bff722bff7fbbfffbbbf6f2fbfffffff7733bff636bf7733bfffffff7f777ff",
  "f373f7f777fffbfbf7f373f7fb33fffbfffffffff7f37bf7f333f7f33ff7f333fffffffffbfbfff3f3ffff",
  "fff7f33ff7f37bf7f333g126/e6ffffe6ff6f77ff2ff6ffffe6ff6f77ff3f66ff6f66ffff66ffff67ff3ff",
  "6ff2f66ffaf77ffbfefffafe6g10/7fffbf66ff6ff7ff3g133/e6f6f767f3f3fe62f3ffffffeeeaabeeeba",
  "f6662236ef2637f7333f6722377f333ffffffffeaaf6ef2f3ffffff77733bffffff66632bg126/6772f3ee",
  "f2f367fff3f7f3f3ee72f366faf3777ff7e672ff6672f7e772f3fe7ffbe6faf37777f3effafb66f2fbffff",
  "fffffbfb6f72fb6673fbffffff666233e6f3f3fffffff662f3feeaeb66e2f3666227f77333777777676f3b",
  "f67223667223ffffffeffaab66f3f3g12/6e666b666f23ffffffeffaabeffaebeffbabfffbfbeffeefefea",
  "abefeaaffffaabffffffefeabbfffaabeffafbfffbbbefeeabeffffbfffffffffbbffffbfbffebabffffff",
  "7f6223fff767ff73f3ff66fffff6637fe22bffeaaf7f62f37f6f6bffefabff7223ff7ff37f73b3ffffffff",
  "f6fbffffff7f7333ffffff7f6323ffffff666f2be6f26b67f3fbf662fbf77f7be6e22f66622f66622b6e66",
  "6be7e22bf6722b6672ab7773bbefeaab6efafbffffff77733fffffff6fe32b"]

/-- Packed bitset 1 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask1 : Nat := sunMask% [
  "fffffff66273f6f273f77333f6f2f3f66273f6e237ff6f77f66f77f66673ff6233fefafbf6723bffffffff",
  "fabbf6f2f3fffffff77f77ff627bf663b3ffffff66f62be6f26b6773abf662fbe6626b66e2abffffffeeea",
  "abf7737befeaabf6762b67762b7773bbefeeab6ffffbffffff77733b6f626b66732bffffff766f23e6f263",
  "677767f6f2f3e6626367e263g12/6ff2e3effaabf6766f6676237773b3ffeeab66f2f3g12/6662fb666323",
  "ffffff66f223f6f26367f363f672f3e672f366f22366722776722366726b67722bf6f3276676677773bfef",
  "faab66fff7ffffff77733366726beefbabffffff666623f7f773677777f66ff3e666f3eeeeabf66f276666",
  "2366666767662bf676236676637777b3ffffbbf6f6f3fffffff7773366666fefefabffffff6f6f23efff63",
  "7f7f2bff6ff3efff636fef63ff6f2f6f6f237f7f736fff23ff7fa36f7f23ffffbbefffabg12/7fff7f6f6f",
  "6b6f6f6fffffff76f223f6f263fff323fefafbf6f26376f22376f227fefaab76f26bfffabbfff22376f223",
  "77f7f7fffafb76fff3g12/76ff7b76f323g126/6762fbe7f26bfffbbbf762ffe7f36f67e32b67622f67666",
  "b67626b67666ff77f2b67722b7773fbefeafbf7f2fbffffff77773b77727b67632fffffff777333f7fff37",
  "773b3f773fff7f3f377f33377733f77f33b77737bg10/bb777777777fb3ffffbf77f3fbffffff7f7333777",
  "37b777333g12/e7f36b6773fbf76ffbe7636f67e76f67632f67632b67737b67632fff732beffbab7773bbe",
  "febab67f7ffffffff77777f67636b77632g247/666327e6f37ff77fa7ffffffeeebffffffff6f77ef66632",
  "7676377676327f67327667f277773f7efebbfeefbffffffff7773776f637f66632fffffff66f263e6f27f6",
  "77767f663f3ffffff77f37366666f666263666263676f6ff6726f667263ffffffefeafb66f2f3ffffff777",
  "77766626b6667f3g247/773bbf6fffbff73abf663fbf673ebf6e3abf663aff763ebf663fbff67abf677eff",
  "677abffffffffebaff6f3fbg13/66febf663affffffff76f2bf6f26bffffabf666fbf6626bf6e32bff622f",
  "f6f22ff7626bf7622bf6722bff722bff7fbbfffbbbf6f2fbfffffff7733bff636bf7733bfffffff7f777f7",
  "f373f7f777fffbfbf7f373f7f333fffbfffffffff7f37bf7f333f7f33ff7f333fffffffffbfbf7f3f3ffff",
  "fff7f33ff7f37bf7f333g126/66ffffe6ff6f77ff2ff6ffffe6ff6f77ff3f66ff6f66ffff66ffff67ff3ff",
  "6ff2f66ffaf77ffbfefffaf66g10/77ffbf66ff6ff7ff3g133/e6f6f76773f3f662f3ffffffeeeaabeeeba",
  "f66622366f263777333f67223777333ffffffffeaaf66f2f3ffffff77733bffffff66632bg126/6772f3e6",
  "f2f3677ff3f7f3f3e672f366f2f3777ff76672ff6672f76772f3f67ffb6672f37777f3effafb66f2fbffff",
  "fffffbfb6f72fb6673fbffffff666233e6f3f3fffffff662f3feeaeb66e2f3666227f77333777777676f3b",
  "f67223667223ffffffeffaab66f3f3g12/66666b666723ffffffeffaabeffaebeffbabfffbfbeffeefefea",
  "abefeaaffffaabffffffefeabbfffaabeffafbfffbbbefeeabeffffbfffffffffbbffffbfbffebabffffff",
  "7f6223fff767ff73f3ff66fffff6637fe22bffeaaf7f62f37f6f6bffefabff7223ff7ff37f73b3ffffff7f",
  "f6fbffffff7f7333ffffff7f6323ffffff666f2be6f26b6773fbf662fbf77f7b66e22f66622f66622b6666",
  "6b67622bf6722b6672ab7773bbefeaab66f2fbffffff77733fffffff6f632b"]

/-- Packed bitset 2 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask2 : Nat := sunMask% [
  "g129/66feff26ffffbfbfffffff7f77g25/effeaff67feg33/73ff7ff2fbg13/e6f7ff7ff7ffffffff6fff",
  "7f77f77g31/6g12/7fbfffefbffffff7g33/26ffffffbfffbfbff7ff7ff77f7ffffffeff227fffffffff37",
  "g28/baffffff7fffffffff3f3fff2fbg13/e6f7ff7f77bffff7ff66fffff7g10/66f7g10/67ff76e7fffff",
  "bbfffffff7f7bbfffffffff7g13/bf7777g15/6fefefffeb7ffffbff7ff7fffff7g18/7g16/3g10/bfffff",
  "bg40/b7ff7f26bffff77g30/7ff27g11/a7fffffff7f7f7fffffff7fff3g12/7eff7g136/bffefffebfffb",
  "bbg36/efffefffffeg13/effbg23/bg16/737ffffffbff7fbg10/7ffffffff7f73bfffffff7ff37g11/bbf",
  "fffffff7ff3g20/73f3fffffbg19/7f36bfffbfbf7g17/7f72g10/37g11/effffffff7f3fbfffbaff7f7g1",
  "1/7fffff3fbg253/eff6fe7f37fffffb7g30/6ff3f76ff767g13/7f7g11/bg13/77ff77g16/b7ffffbffff",
  "7f7ff7f7f7g14/777g10/377f77ffff7g23/7fff3ffffffff7fffff73fbg268/bbfeg17/eg20/affeffeg1",
  "5/effffffffbg14/efebg14/7f7ffffefffffffffe66ffffff7fffffffffe6eg15/666g28/7g10/77ffff6",
  "76g260/7ff7f7fffbff6fffff7ff7g19/7g12/6g11/7ffffffffeg19/76ff7g139/e7f6g38/effaeffff3f",
  "7f6fff3g14/eafffff3fbfffffffff3fbg140/7ag17/7f7ff77ffffffff7f7ff7ffffff7ff3ffeffafffff",
  "ffbffffffff77f3fffbff7ffffbfffffffffbfbg29/bfffffff777g14/766ff7ffffff7ff777fffffff67f",
  "e7g16/aff7f7f3g14/efeg17/efeg29/efefeg13/efffffffffeg65/7fff7ff3ff6g19/ag11/6fffefafff",
  "7fb3g56/6f6fffffeffffffbffeg17/63ag11/6ffff72fff7fabg10/bffffbaffffbg10/73g14/"]

/-- Packed bitset 3 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask3 : Nat := sunMask% [
  "g129/6efeffffffffbfffffffff7g32/bfff7g36/bff7ff6g15/e6g71/7fffffeg42/2eg31/eff2ag40/ba",
  "g22/6g23/7g47/eg29/7g17/7g16/7g73/bg46/bg239/bffefffffffffbg37/eg225/ag34/bfffffbag278",
  "/effefeff7ffffffbg37/eg20/7g11/bg17/7g69/77ffff7g23/7g18/7g271/bg41/bg21/eg23/eg17/7ff",
  "ffffeg29/6eg46/7g16/e7g551/3fff7g18/eag161/ag32/7g17/effag17/7fffffbff7g14/bg56/7g24/7",
  "7g22/7g40/eg153/bg17/bg63/efeg35/ag17/afff7g13/bffffbaffffbg11/bg14/"]

/-- Packed bitset 4 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask4 : Nat := sunMask% [
  "g129/66ffff66g14/7f77g28/eeff77g35/77fffff6g16/6g16/7fffff77f7g32/7g61/77g18/7ff77f7g1",
  "0/77g63/7g23/7g27/6g17/7g17/7f7g27/7f7g16/6fefffffefffffffff7ff7g41/7g157/eg146/eg47/e",
  "g19/eg68/7g71/7g29/7fffffffff7g53/7f7g288/7ffff77g43/7ff777g15/7g25/77ff77g68/77ffff7g",
  "36/7fffff7g274/eg17/eg20/eg47/eg15/7g16/eeg77/7fffff6g274/6fffff7ff7g32/7g11/7ffffffff",
  "eg19/76ff7g142/6g47/7f7f7fff7g15/eg181/7ff7g14/7g35/7g61/777g15/6fff7g19/77ff7g16/eg21",
  "/efeg17/eg135/7g41/7ff7g56/6f7g15/eg41/7g35/7g15/"]

/-- Packed bitset 5 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask5 : Nat := sunMask% [
  "g129/66ffff66g14/7f77g28/eaffe7feg34/bfffff2g16/6f7fffff7g50/7g12/7fbfffefbffffff7g33/",
  "37g22/7f7g10/77g39/bbg22/3g15/e6ffffff7g27/66g16/7feg15/7f7g11/7g15/777g16/7g26/7g35/7",
  "g10/bfffffbg40/b7ffff37fffff77g46/b7fffffff7f7fffffffff7fff7g12/7fff7g136/bffefffeffff",
  "fbg37/efffefffffeg13/effbg23/bg28/7fbg10/7g10/7bbg33/7g24/bg29/7g30/ag23/effffffff7f3f",
  "ffffbbg22/bg255/eff6feff37fffffb7g36/efffeg14/7f7g11/bg14/7ff77g16/b7ffffbffff7f7g21/7",
  "f7g14/77ffff7g23/7fff7g14/73g270/bg20/eg20/affeffeg57/7f7g33/efeg15/ef6g45/6f7g263/7ff",
  "fffbffffffff7ff7g32/6g11/7ffffffffeg19/76ff7g139/eff6g47/7f7f6fff7g14/eag17/bg143/ag23",
  "/7g13/7g12/effag17/7fffffbff7g14/bg57/e6ff7g19/67fe7g16/aff7f7f7g14/eg21/eg29/efefeg13",
  "/efffffffffeg65/7ffffff7g22/bg17/bfffffb7g56/6f6fffffeg27/6bag17/afff7feg11/bfffffefff",
  "fbg11/bg14/"]

/-- Packed bitset 6 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask6 : Nat := sunMask% [
  "g127/6f66feff66ffffbbffffffff6f76g29/bffe7f2f6ff6eg26/7737f7fe3g15/e6f77ffff7g14/eeg30",
  "/bbffeff7ffffeff7f73bg26/e62ff7fff7g10/26ffff6effff7g13/7ffffffeff227g12/ef766g10/667g",
  "26/7777fff2ffefffeffffffffe6f7fffff7fffff7ffffffffeeg28/76e7ff7ff3g38/6777fffeg11/7f7f",
  "ffff7g18/7ffffffff7f3g17/7fffffb77fff3fffffbg23/7f7f7f7fff7f7ffffffff7fb77fff77ffff337",
  "fffffff7f777ffffff77f777g22/377ff3377ff7g26/7g140/affefffffffffbfffffffeg29/effeffffff",
  "bfeffabg34/bffeg137/eff7ff7ff7g20/67f3ag13/67f7efffffafefffaffff3g20/77f7fffffbffffffe",
  "g248/6f3f7eff7fff7ffb7ffffffeeg10/6ff7eg13/efffefffffff7fffaf7ff3g20/7ffff7fff7ff7fffe",
  "ffffffff6ff67efff7f777f7g19/666f6g14/76feff6ff7f7fff67g24/777f7f766fffeg267/bffffffffe",
  "ffeg29/bffeffeg39/efffffffeffffffff76f7ffffeg15/77f7fffffffffe66g14/7666fff7f6ffff66ff",
  "f7g22/7777fff677fff7f7g500/7f3g20/eeeg18/3bff6ffaffff3bg26/7f3ffffffffefefeg130/af7fff",
  "fff7ffff7ffffffeff7g13/7g12/eff2f7ffffffeffef77ff7g23/bff7ff3g20/eg18/eefefffffff6e62f",
  "7g12/67ef3ff67f676ff2f7g36/7fef6g13/effeeffffbbfffffffefffefffffffffeaag13/effeffffffa",
  "feffafffffbbg53/7ffffff7g22/bg17/bfffff37ffffff7fffbg19/7ffff7g20/efeffff76g26/7632g14",
  "/7f72fff7f2ffffbafff73bg20/77f7fffffffffef6f"]

/-- Packed bitset 7 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask7 : Nat := sunMask% [
  "g127/7ffffeffffffffbbffffffff6ffeg29/bffe7fef6ff7g29/bff7fe7g15/e7g22/eg35/eg12/7g28/e",
  "7g18/2g11/7g23/3g65/6ffefffefffffffff6g23/eg29/6eg46/77ffffeg132/bg12/bg226/affeffffff",
  "fffbfffffffeg41/effabg37/eg195/efffffaffffbg285/6ffffeff7fff7ffbfffffffeeg28/eg11/7fff",
  "affff3g36/effffffff7g34/7f7g16/77ffff7ffff7g35/7f7g271/bg41/bffeffeg39/efffffffeffffff",
  "fff7ffffffeg59/6efff7g29/e7ffff7g502/7f7g41/3fff6g37/bffffffffefefeg130/ag20/eg29/effa",
  "ffffffffeffeg29/bff7ff7g50/7f7g15/77fffff77fff7ffbg56/effffffffbbfffffffefffeg10/bg24/",
  "effffbfffffbg102/bg63/eg35/7g18/7ag10/bafff7fbg33/efef"]

/-- Packed bitset 8 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask8 : Nat := sunMask% [
  "g127/6ffffffff6ffffbbg41/bffeff6feg32/bffffeg16/effffffff7g50/eff7g10/bg27/ef6ffffff7g",
  "10/2fffffeg19/7fffffffffb77g15/66g46/6ffffffefffffffffefffffff7fffff7fffffffffeg29/ee7",
  "fffff7g45/eg132/bffffff7fffff77g10/77g34/7fffff77fff7g167/bffefffffffffbfffffffeg41/ef",
  "fabg37/eg137/efffff7ff7g20/77g16/67f7efffffefefffeffff3g36/eg248/6f3fffffffff7g10/eeg1",
  "0/7g17/eg11/7fffaf7ff3g29/7ffffffeffffffff6ffffefff7g25/77g17/7efeffeffff7fff67g30/7ee",
  "fffeg355/eg16/7effffffeg30/7g14/7e7efffff6ffff66g33/e77fffff7g500/7f3g41/7fffeg37/bg15",
  "2/7ffff7ffffffeg29/eff2f7ffffffeffef7g27/bff7ff7g140/efffeffffbbfffffffefffeg10/bg26/e",
  "ffbfffffbg54/7ffffff7g40/bfffff77ffffff7g49/efffffff6g28/b7g16/72g10/bag41/7f"]

/-- Packed bitset 9 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask9 : Nat := sunMask% [
  "g129/66ffff66g14/7f77g29/bffeff2feffeeg28/bff7fe3g15/eef7fffff7g47/bffeff7g38/eeffffff",
  "f7g10/27g24/7fffffffffb37g63/2g15/eef7fffff7fffff7g38/7ee7fffff3g38/7f77fffeg38/7g35/7",
  "7fffbg53/7fffff7fffff77g10/77g34/37ffff7g172/affefffffffffbg37/eg50/bg143/7g27/7ffag14",
  "/7ffefffffafffffaffff3g29/bg255/effffeff7ffffffb7g18/6fffeg13/efffefffffff7fffaffff3g2",
  "9/7ff7g15/7fffffff7fff7g19/7fff7g14/7fffff7ff7f7fff7g31/7g315/bffeffeg39/efffffffeg11/",
  "7ffffeg18/7fffffffffeeeg15/e76g10/66g33/e77fffff7g523/eeeg18/7fff6ffag34/bffffffffefef",
  "eg130/ag23/7g13/7g12/effaffffffffeffefffff7g23/bg26/eg29/6eeef7g12/67ef7ff6ff676ffag38",
  "/7fef6g13/eg31/ebag13/efffffffffaffffbfffffbg54/7ffffff7g22/bg17/bfffff37g56/efefffffe",
  "g27/ebag16/72fffff6ffffbag39/ef6f"]

/-- Packed bitset 10 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask10 : Nat := sunMask% [
  "g127/7f6fffff66fffffbg41/bfffff6feffeeg28/37f7fe7g15/effffffff7g53/7g10/3g27/ef6ff7fff",
  "7g10/6g25/7fffffffffb77g27/777g27/77ffff6g16/efffffff7fffff7ffffffffeeg29/ee7fffff7g38",
  "/effffffeg130/7ffffffff7fffff77fffffff7ff77g34/7fffff77g171/bffefffffffffbfffffffeg41/",
  "effabg37/eg168/7g17/7ffefffffefffffag290/6f3ffeff7g15/eg10/7g17/efffefffffff7fffag25/7",
  "ffffffff7ffffffeffffffff6ffffefff7f7g23/77g17/7efefffffff7fff77g24/77ff7f76efffeg276/e",
  "g78/eg16/7effffffeg15/7ff7g11/7g14/7e7efffff6ffff66g28/77fffe77fffff7g544/7ffffffeffff",
  "3bg26/7f3g157/7ffffffeg16/7g12/effaffffffffeffefffff7g23/bg146/effeg14/efffeg10/bg14/e",
  "ffeffffffffeffafffffbg54/7ffffff7g40/bfffff77g30/7g25/effffff7eg26/7fb7g14/7f72fffff6f",
  "fffbaffff3g24/7g11/7f"]

/-- Packed bitset 11 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask11 : Nat := sunMask% [
  "fffffffffbfffffbg47/bfffffbg17/bg41/62ffff26ffffffbfffffff7f37bg13/effabfffffffffaaff6",
  "f62bfffffffffbbbg21/3bffff26bg14/effff7ff6bg13/7ff7bg28/aff7ffeg11/bfffefabg39/77fffff",
  "f3ffff7bfff7f7fff3f3g10/77g33/bbffffbbg17/b37ff77g14/ee6fffff7f7fffff7fffffffff7f3ffff",
  "fff6eff7f6eefffffffff7fffffff7f3fffffff7f7f3fffffbg17/3f7f7g16/efafffffebfffffbffeff7f",
  "ffffbg14/efabg16/a3g10/bbefffabg39/b3ff7f363g13/7ff73fffffff6fb27fffbg11/bbffffb23ffff",
  "fff7f7f7g24/7fff7bg134/efffffffefffffbfffeefffffbffffffffefebafffeeefffffffefefefffffa",
  "g10/bffffeag18/bg22/37ffffff3ffffbg10/3f3fffffffffbbffff33bg16/bg34/3b37ff37bg19/7f7ff",
  "fffffbf7fffff7f3fffffffff7ffbff7f3fbfffffff7fffffff7fffffffff7f3fbfffbbbg15/7g261/eff2",
  "ff7f77fffffb7fffffffffbffffffffefffeff6e33fffffff6fe767ffff27fffffff7f3f7g18/7ffff76ff",
  "37g14/efaeffffeff7ffff7fff7g22/e6ffffffff67efeff6feeg31/7fffff66eaebg255/bbg11/bbfefff",
  "ffffbfbfffffffefbg18/affeffeg16/bag23/ebg16/7fffff6ffffffbfeefffffff7bffffffffefeg15/e",
  "f6g24/bg17/bffef6bg15/7fffff373fffff7fffffffff373g28/37fff3bg16/bfbg15/3bfffff7bg148/7",
  "ff6fffff7ff7g14/eg10/67fffff6g11/7ffbfffffag13/7fffff66ff7g140/7f6fffffffffee6g21/ef2e",
  "fffffff7ff3f7f6f2a3g15/abg13/7ff3bbg141/6fffffefbfffffff7f7f7fff7fffffffff7fff7f7f7fff",
  "fffffeffefffffffbfffffffff7f3effefbg39/33ffff3f3fffffff6e6fffffbfbfffffff6eff7g19/6f66",
  "7g15/babg19/eeeeg17/eg31/efffefffffefffffffeg68/bfffff777fffff3fff7fffff773fffffffffbb",
  "ffffbfbg10/bffff333g56/ef6ff7f7effffffff6e7ffffff7ffffffff6efeg15/efeff7f76ffffffff7f7",
  "g23/7g14/"]

/-- Packed bitset 12 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask12 : Nat := sunMask% [
  "g129/66ffff66g14/7f77g28/eeff6ffeg40/6g16/effff7ff6g17/7g32/7ffeg17/eg40/7g19/7fff7g12",
  "/77g87/7g27/6g17/7fffffff7fffffffff7f7g27/7f7g16/efefffffefffffffffeff7g133/eg26/eg185",
  "/efffffffffeg43/eg82/7g71/7ff7ff7g21/7f7fffffffff7g43/7fffffffff7f7g23/7g264/7ffff77g4",
  "3/7ff777g15/7f7g18/7ffff77ff77g34/7g33/7fffff7g317/eg17/eg20/effeffeg41/eg32/eeg17/eg1",
  "7/eg47/eg274/6fffff7ff7g32/7g11/7ffffffffeg13/7fffff76ff7g142/eg51/eg19/eg181/7g17/7g1",
  "2/eg22/7g45/7g15/7f7g15/6eff7g19/6f7f7g16/eg21/efeg17/eg31/efffeg13/eg74/7g11/7g41/7f7",
  "g56/ef7ff7g11/eeg16/6g18/eg16/7g40/"]

/-- Packed bitset 13 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask13 : Nat := sunMask% [
  "g129/66ffff26ffffffbfffffff7f77g28/eafffffabg39/2fbg14/efffffff6g14/7ff7g35/eg11/bfffe",
  "fabg39/77ffffffbffff7ffffff7fff7f7g10/77g39/bbg18/3fff7g15/eeffffff7g27/6eg16/7fffffff",
  "7fffffffff7f7g27/7f7g16/efefffffebfffffbfffff7g41/3g17/bg286/efffffbffffeg32/efffeffff",
  "feg10/bfffffag41/37ffffffbffffbg10/7g11/bbg58/7fffffbfbg21/7fffffffff7g17/7ffbg14/7fff",
  "ffff7fffffffff7f3fbfffbbbg15/7g261/eff6ffff77fffffb7g22/eg13/6ff767g13/7f3f7g18/7ffff7",
  "7ff77g16/bg17/7g33/7g47/7fbfbg268/bbfeg17/eg20/afffffeg41/ebg29/bfeeg17/eg17/eg26/bg20",
  "/effbg271/7fffff7ff7g25/eg18/7ffffffffeg13/7fffff77ff7g142/6g47/3f7ffffa3g15/ag17/3fbg",
  "141/eg17/7f7fff7g13/7g12/effeg17/7f3fffffbg47/bfffffff7f7g15/eeff7g21/7e7g15/bag21/efe",
  "g17/eg35/eg88/77ffffff3fff7g18/bg17/bffff7b3g56/ef6fffffeffffffffeeg16/6efeg17/effff7e",
  "ffffffff7f7g23/7g14/"]

/-- Packed bitset 14 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask14 : Nat := sunMask% [
  "g129/66ffff66g14/7f77g17/eg58/77g15/effff7ff6g17/7g53/eg40/7fffffff7fffffffff7f7fff7g1",
  "2/77g59/7ffff7g15/e6fffffff7g15/7fffffffff6eff7ffeg18/7f7fffffff7f7f7g23/7f7f7g16/efeg",
  "15/eff7g20/efeg323/efffffffffeg19/efffefeg33/eg42/7fffffff7g15/7f7g69/7ff7ff7g21/7f7ff",
  "fffffff7fffff7f7g35/7fffffffff7f7g23/7g264/7g70/7f7g24/7ff77g34/7g81/7g275/eg17/eg68/e",
  "g32/eeg17/eg65/eg18/7fffff77g17/7g70/7ffffff7g152/7fffff7ff7g44/7ffffffffeg13/7ffffff7",
  "ff7g152/eeeg24/eg216/7g13/7fff7g35/7g45/7fffff7f7fffffff6f7g15/6eff7g40/eg20/eeeeg17/e",
  "g35/efffffeg82/7g11/7fffff7g35/7g58/ef6ff7ffeffffffff6e7ffffff7ffffffff6ffeg32/7f7g23/",
  "7g14/"]

/-- Packed bitset 15 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask15 : Nat := sunMask% [
  "fffffffffbfffffbg71/bg41/66ffff66g14/7f77g14/effeg16/7g41/6eg15/efffffff6g14/7ff7g35/e",
  "g11/bfffefabg39/7fffffff3fffffffff7f7fff3g12/77g33/bbffffbbg17/b37fff7g14/eeffffffff7g",
  "15/7f7fffffff6eff7f7eeg17/7f7fffffff7f7f7g23/7f7f7g16/efeg18/7g20/efbg82/7e7g17/bg10/b",
  "7fffbg18/eg10/7f7g24/7ffffbg134/efffffffefffffffffeefffffbg10/efafffeeeg17/eg10/bffffe",
  "ag41/3fffffff3g15/3f3g10/bffff3bbg51/7f77ff3fbg21/7fffffffff7g17/7ffbff7f3g17/7fffffff",
  "ff7f3fbfffbbbg15/7g261/eff6ffff77g16/bg12/eff6f7bg26/7f3f7g18/7ffff77ff77g14/efaeffffe",
  "g11/7g22/e6g18/eg38/6eafbg271/efffffffffbfffffffeg26/eg16/bag23/ebg31/eeffffffffbfffff",
  "fffeg44/bg17/bffeffbg271/7fffff7ff7g44/7ffbfffffeg13/7fffffe7ff7g376/6g17/7f7fff7fffff",
  "ffff7fff7fff7g29/7f3fffefbg39/37ffffff3fffffff7f7fffffbfffffffffefff7g39/babg21/eeg17/",
  "eg35/efffffeg76/bfffff7f7fffffffff7fffff7f3g10/bffffbfbg15/7f7g56/ef6fffffeffffffffeef",
  "ffffff7ffffffff6ffeg32/7f7g23/7g14/"]

/-- Packed bitset 16 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask16 : Nat := sunMask% [
  "fffffffffefffffe73ffff73fffffffffe73g16/77fffffffffe77fffeffffff7bfffffffffefbg16/77ff",
  "ff7g16/62ffff26ffffffbf6fffbg19/eebabffffffffeaaffff62beffeab7ff3fbg21/33f6fe26bg12/7e",
  "efffeff26ffffffffef6fbe6e267g24/effaaffff66feefebb77f3f3ffeeabg18/66e2fb66e33bffffff7f",
  "f67fffff73fffffffff2f3fff2f3ffffff7ffb37fff2f3g15/3377ff677fffffffffabbg15/7337ff67g14",
  "/eef2fffff7fffff7ff6effffeeefffffffff6ef6fffee2ffffffff7ee2ffff73ff6ffeff7f7g23/73ff6e",
  "66fffefeg370/affeffeefffffbbfffaffeffbefffffffeffeeffffeebffffffeffeefffffabfffbbbffff",
  "fbfffag23/afbeffbafffffff7ff77ffffff7fffffff7fffffff7f7fffffff7ff7ffff77g19/77ff7777ff",
  "f7g21/777f7f7ff77ff7g18/bfffffff7fffbg13/7ffafffffabfffffff7ffefffffabffffabf7fffbffff",
  "abg276/7efb2feff77fffffa7ffffffeeebg12/effff737ffffffefebafffffff76ff2f77f3f7g18/7ffb7",
  "7fff77f6fe32ffffffffefa6feff67f6fff6ff6f3fbg12/67ef6ffee26ffffffff7ef6ffffaef6ef263fff",
  "fffeffeg14/7fff7f66eafbeefffbg249/3g15/6f3fff6f3fffffffff6ebfffff3g10/effffff7fff7g12/",
  "ebg21/6effff6e7g12/3ffffa7bffffabfeeefbf7f37bffffffffea2ffffa2ffffffff7e36ffff22bfff22",
  "bfffffffffbbbg15/33fffe36bf7f73g248/effffefff6fffffaff6ffffe6ff6ffffffff6ffeffeg10/67f",
  "f3fffff3f66ffaf77ffffffffeg13/7fffff66ff7ff7ff3g133/eff6fffffffffee2fbg12/eeebaffef22b",
  "fffffffff7ffffff2bf7f33bffffffffeaag16/33bffffffe6e32bg126/7ff2g15/7f3f3eef2f3ffffff77",
  "fff7fff2ffffffffeffaffffffffe6faf37ff7f3effafbg15/bfbffffff66f7fbffffff7ee3ffeffff3fff",
  "ffff7f7f7feeaffffffff6eeef7fff333fffffff7ef3ffff66766f223ffffffeffaabg18/efeeef76ef2bg",
  "10/efeffafbefffebfffbfbeffeefffffffefeaaffffeefffffffefeabffffaabeffafbffffffefffabg36",
  "/7ffb3ffff777fffff3fff7fffff773g10/bffff3f3g10/bffff333fffff3g24/7ff333ffffff7ff37ffff",
  "fff7fef2ffff7efeffffbf6ebfbf7ff7fffffffeeebaffee76fffffffefebaffffbabe6f7ab77f3fbefeg1",
  "5/7fff3fffffff6fe32f"]

/-- Packed bitset 17 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask17 : Nat := sunMask% [
  "g129/66ffff66ffffffbg39/eafffff2beffeeg28/37ffff2fbg14/efffffff6g47/afffffefffffbg32/7",
  "eg18/77ffffffbg15/7f7g10/77g58/73fff7g15/eeg52/7feg45/7f7g380/efffffffffbg37/effffffff",
  "fbg40/bg17/77g22/7g72/77g29/bg25/7ffag14/7ffefffffabffffaffffffbg283/eff6feff77fffffb7",
  "g22/eg13/efffeg11/affff3g20/7ffff7fff77g14/efb6fefff7f7g42/7efeg10/beg25/7fff7f66eafbg",
  "289/eg18/eg47/eg19/7g23/7fffffffffefeg15/ef6g11/eg29/7fffef7g499/eff6g47/7ffffffabg33/",
  "3fbg141/bg23/7g13/7g15/bg11/bfffff7fbg21/bfbg24/effffbg25/eeef7g13/7ef7fffff67effag32/",
  "efeeg18/efeg33/eg23/eg65/7ffffff3g22/bg17/bfffff33g56/ef6ffff7eg26/eefeg17/efffffeffff",
  "feffff7g24/7g13/"]

/-- Packed bitset 18 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask18 : Nat := sunMask% [
  "g16/7fffff7g83/7fffff7g16/62ffff66g53/2beffeeg28/37f6fe3fbg14/efffffff7g53/6ffffebf7ff",
  "3g26/76e2fb7fff7g10/67fffff7bg15/ef7fffffffffb37g27/677g27/77ffff6g16/ef3fffff7fffff7f",
  "fffffffeeeg36/3ffeffeg32/6e67fffefeg370/affefffffffffbfffffffeg39/bbfffbbbg33/affeg142",
  "/bg25/7ffag23/abffffabfffffbg285/bffeff7g15/eg14/eg25/7effaf7g23/7g15/eg11/efefffff7g2",
  "3/67eg27/7ffff3g24/7fffff66effbeg254/bg21/7f7fffffffff6fbg63/6efffffeg13/7ffffeg15/7ff",
  "7fffffffffef6g23/6ffff66g28/77fffe77fffff7g493/eff6g26/eeeg25/2ffff33g28/37g11/7g154/7",
  "g13/7g27/bfbfff7g23/bg144/efeffag14/effeefffffffefeabg23/bbeffafbg58/7ffffff7g22/bg23/",
  "33g30/7g11/7g13/ef2ffff7eg26/eefag23/affeffabfff3fbg22/7fffffffffef6f"]

/-- Packed bitset 19 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask19 : Nat := sunMask% [
  "g129/62ffff66g35/abg15/73bfffffffff3fbg27/aebg14/effffff26g10/6g41/7efffffff7ff3fbg26/",
  "eeg17/77ffffff3fffffffff7f7g16/77fff3fbg16/37g34/33g20/eg34/6efffffeeg17/7fffffffff7f7",
  "g23/7g386/efffeg10/eg18/effffeeg17/abg11/bg45/77ffffff7g33/77g52/777g29/bfffffff7g17/7",
  "ffag23/abfffffff7fffbg285/b2feff77g29/effff73g25/77fff7g18/7ffff7g21/aefeff6g11/7g42/e",
  "g37/eeeafbg255/bg15/eg17/efffffffbg57/eg20/7fffff7bfffffffeeg17/efeg23/ebg34/7fffefebg",
  "258/efff6ffffffff7g52/77g22/7fffffeg143/eff6fffffffffee6g23/2eg17/bg34/3bg158/7f7f7g13",
  "/7fff7fff3g29/7f3g45/3fffffff3fffffff7f7f7g13/efff7g21/7e7g39/eeg17/efeffeg30/effffeeg",
  "17/eg59/3ffff777fffffffff7g18/bffff7fbg15/733g56/effffff7efffffffffeg16/eefeg23/eg10/7",
  "g24/7g13/"]

/-- Packed bitset 20 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask20 : Nat := sunMask% [
  "fffffffffeffffff7g35/7g16/eg59/66ffff66g52/e6feffeef7ff7g29/eeg13/7feffffff66g52/eefee",
  "fefffffff7g24/eeeeff67ef7fffffff7ff77fffff77g33/7g19/7g537/effeffeg95/effeg11/7ff77fff",
  "fff7g33/77g25/7ffff7g30/77ff7g71/efffffeff7g286/7fffffeff7g57/effef77fff7g30/efeg12/ee",
  "feg56/eg38/eeefffeeg295/7g57/eeffff6eg615/eff6g35/77g17/7g44/7ff7g253/effff7g33/7g17/e",
  "efeffeeg31/effeef76ffeg11/effffeg54/efeffeg54/7ffff77g34/7g18/7g43/7fff7fffffff7feffff",
  "fffeg34/77g17/efeeffef7ff7g32/6fef6f"]

/-- Packed bitset 21 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask21 : Nat := sunMask% [
  "fffffff9faf8ffb2fff5b0f6fffffff5f4f4fffffff1b8f0ffb1f1ffffffffb2f0f1b8f4f5b0fff1f0f0g1",
  "9/1f2fff1b2g14/66f66effe666eeeeeeg18/66ee667ff777ffffffeeefee6eee6666e666f7f7f6g18/66f",
  "66f6fe776g12/1082098fa051008045ffffffa2a227g12/5fd5f5ffffff98aa89008841888f993180c1g18",
  "/11f15f408011g12/0f8a088f8040g12/0ff0f4ffffff0ff8005f93f9ffffff4ff6445fccf40ff200g27/4",
  "4f6fa6f2g13/08a0fff885ff0801ffffffff8a88g15/9f3ffffffff0aa0ff4880ff0804fff80cg20/0f04f",
  "f4825g133/00df48ffff66129f14fffffff0df04ffffffc4df44df9fb9ffffff04bf0200df2f41df203f9f",
  "c4g18/11ff5g139/0182f8afa27f8c889cffffff0080f4ffffff44cc555f9131ffffff0fa6180198120090",
  "10g24/54f45f428012g132/40ff888fffd002ff84ffffff00ff85ffffff00ff8f5fffb5ffffff44ffcf00f",
  "f8088ff8831ffc0g18/40ffcf4ffff4g12/4ff64ffff55f4ff4ffffffff4ffccfffffff5ffc4f5fff7ffff",
  "fff4ff64f4ffc4f4ffc4f7ff4cg19/5ff45fdffddg14/88288ff8040f2a2fffffffff888fcg14/d135ffff",
  "fff2aa08f08880f191f1f191c0g19/0f24fff8010g12/009298af90c00090c5fffffff8988cffffff00dc8",
  "05fd1b1ffffff8aba8980988010908f319ff0g18/0ff0cfc09490g13/0f2aa8f8fd004a4ffffffff489084",
  "ffffff008fffdf99b9ffffff41aa80208890188080g24/40f0ef408f91g12/0ff2489ff9711ff955ffffff",
  "fff0f4ffffff0ffcc45ff571g12/1ff8400ff040fff0d0g18/4ff44g19/6fc64caf8f402f8004ffffff2f8",
  "00fffffff2f8c01ff9339ffffff2fa3002f8a0f2f80813f80c9g18/6ff44f6f801g13/40820ccfc24f408a",
  "f4ffffffd5d775ffffffc08a80dfb331ffffff44af1040aa00408600f18fc0g24/4082f8g13/5c64efffef",
  "4f6c44cfffffff4cd44fffffff4cf44ffdd75fffffff4e746ffcc44f5c44cg25/4f44ff4c454g20/9f5155",
  "d555ffffff159f5dffffff119951dfddfdffffff11f3513fbb73f191513199d1g18/33fffff19151g12/2f",
  "ff2aaffff22fff26ffffff2fff2fffffff6fff6f7ffff3ffffff2fff222fff222fff323fffe2g18/2fff6f",
  "6fff32g132/c8fafc9ff9fdaafafeffffff88f8fcffffff88f8fcdff9fdffffff88fafc88f8ff88f8fcfff",
  "cfeg18/88fffff8fafdg12/0082fa8f804832a22efffffff888ffffffff00cf085f9139ffffff20a208088",
  "928f193193f81g20/22f04f408f1g15/8218ff8040ff8024ffffffff8904ffffffff8800ffd575ffffffff",
  "e644ffc800ff8000ffa0c2g21/06g259/4f8f4c8f80620f800fffffff0ff444ffffff0f881f5ff131fffff",
  "f0fa2000f89100f82803f80cg19/4ff44f4f8211g12/d4c65ddf8041f08425ffffff32a227ffffff9a8989",
  "dfd9b9ffffff14a3091fc8031080f1b988c9g18/10f0g20/118208dfc44414a4f4g18/72aa2f5f91b1ffff",
  "ff10a2009888009c88883191d1g18/18ff4f5f8410ffffff"]

/-- Packed bitset 22 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask22 : Nat := sunMask% [
  "fffffff9faf8ffb2fff1b0f6fffffff5f4f4fffffff1b8f0ffb1f1ffffffffb2f0f1b8f4f1b0fff1f0f0g1",
  "9/1f2fff1b2g14/66f66effe666eeeeeeg18/66ee667ff777ffffffeeefee66ee6666e666f7f7f6g18/66f",
  "66f6fe776g12/1082098fa051008045ffffff22a227g12/5fd5f5ffffff98aa89008841888f993180c1g18",
  "/11f15f408011g12/0f82088f8040g12/0ff0f4ffffff0ff8005f93f1ffffff4ff6445fccf40ff200g27/4",
  "4f6fa6f2g13/0820fff805ff0801ffffffff8a88g15/9f3ffffffff0a20ff0880ff0804fff80cg20/0f04f",
  "f4825g133/00df48ffff66129f14fffffff0df04ffffff44df44df9fb9ffffff00bf0200df2f01df203f9f",
  "c4g18/11ff5g139/0182f8afa27f88889cffffff0080f4ffffff44cc555f9131ffffff0fa6100198120090",
  "10g24/54f45f428012g132/00ff888fffd002ff84ffffff00ff85ffffff00ff8f5fffb5ffffff44ffcf00f",
  "f8088ff8831ffc0g18/00ffcf4ffff4g12/4ff64ffff55f4ff4ffffffff4ff44fffffff5ffc4f5fff7ffff",
  "fff4ff64f4ffc4f4ff44f7ff4cg19/5ff45fdffddg14/08208ff8040f2a2fffffffff888fcg14/d135ffff",
  "fff2a200f08800f191f1f191c0g19/0f24fff8010g12/009298af90c00090c5fffffff8988cffffff00dc8",
  "05fd1b1ffffff8aba8900988010908f319ff0g18/0ff0cf409490g13/0f2aa8f8fd000a4ffffffff009084",
  "ffffff008fffdf99b9ffffff01a280208890108080g24/00f0ef408f91g12/0ff2489ff1711ff155ffffff",
  "fff0f4ffffff0ffc445ff571g12/1ff8400ff040fff0d0g18/4ff44g19/6fc64caf8f402f8004ffffff2f8",
  "00fffffff2f8c017f9331ffffff2fa3002f8a0f2f80013f80c1g18/6ff44f6f801g13/40820ccfc24f4082",
  "f4ffffff55d775ffffff408a005fb331ffffff40af1040aa00408600f18fc0g24/4082f0g13/5c64efff6f",
  "4f6c444fffffff4c544fffffff4cf44ffd575fffffff4e746ffcc44f5c444g25/4f44ff4c454g20/9f5155",
  "d555ffffff119f55ffffff119951dfddfdffffff11f3513fbb73f191513191d1g18/33ff7ff19151g12/2f",
  "ff2aaffff22fff26ffffff2fff27ffffff6fff6f7ffff3ffffff2fff222fff222fff323fffe2g18/2fff6f",
  "6fff32g132/88fafc9ff9fdaafafeffffff88f8fcffffff88f8fcdff9fdffffff88fafc88f8ff88f8fcbbf",
  "cfeg18/88fffff8fafdg12/0082fa8f804832a22efffffff888ffffffff00cf085f9139ffffff20a208008",
  "928f193193f81g20/22f04f408f1g15/8218ff8040ff8024ffffffff8104ffffffff8800ffd575ffffffff",
  "e644ffc800ff8000ffa0c2g21/06g259/0f8f4c8f80620f800fffffff0ff444ffffff0f881f5ff131fffff",
  "f0fa2000f89100f82003f80cg19/4ff44f4f8211g12/54c65d9f8041f08425ffffff32a227ffffff9a8989",
  "dfd9b9ffffff10a3011fc8031080f1b988c9g18/10f0g20/118208dfc44410a4f4g18/32aa2f5f9131ffff",
  "ff10a2001088009888883191d1g18/10ff4f5f8410ffffff"]

/-- Packed bitset 23 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask23 : Nat := sunMask% [
  "g11/bg234/7ffffbeg35/7ff7ffffffffbffefb7ffff7fffffbfffbg20/3ff3ffeff6g16/ef2efffe6ag12",
  "/effff7ffffffbffb7ffff3ffffffffeff66fffffffeff222g27/66fefe6g16/ef3fffff7fffff7fffffff",
  "feeg19/7fffffffffee2ff7ff7ff2f66g26/afefffefeg134/73ff7bffff7f33ff37fffffff7ff77ffffff",
  "f7ff77ffffbbffffff3fffb3ffff7f73ff337g23/33ff7g144/bafffffbffbbfffffffeg35/abfffaeefab",
  "ag31/efeg140/effffbg24/33g16/67ffef33ffebebffebbbfffbg18/6fffff6g21/6g10/7g30/7g22/eef",
  "fff7g23/77g23/aefffeeag13/eg20/77fffffffbfaabfffffffff3f3fbfbg21/bff7g20/2ffbffffffff3",
  "g11/effefffffff7fffff7ff7bfffffffeffbafffffff72f3af7bg22/6fffeffff7g15/2fffaafffff37g1",
  "1/eg10/33fffffffffbfffffff3eff722eff37ffff3g24/66ffff66eg135/7fff7fbffffb3ff33g11/7g16",
  "/bbbffffff3fff3f3ffffffff3f37ff3fbg18/7ff7ffffff7g14/3ff7ffffffff3fbf7fffffff7fff7ffff",
  "fffbfbfffff777ffffffffef37fffffff2fff6fbg29/6effeg13/7effefffefeg13/7g14/7g14/7e7efffe",
  "ffefff66eg28/6fffe77eg504/b3f33g28/33bffffffefe66feaef6af3f33bg24/a2f27g28/e6eg16/eg11",
  "/7ffff777fffffffffeefffff76fffffefff7g23/67g265/afff6f3ffb3fffffffefff67fffffffffbff7f",
  "ff33ffffff2fea232fef726ffaf23ffbg45/7ff7fffff7ff3fff7g18/bffffbfffffbfffffff7ff3bbfff7",
  "3ffffffbbfffbg18/77g24/efaaffff6ebg23/77fb7f7ff3fbffffff37e72bffef6ffffbaa3ff3fbg18/7f",
  "ff6g13/"]

/-- Packed bitset 24 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask24 : Nat := sunMask% [
  "g252/eg47/bfffff7ffff7fffffffffbg20/bffbfffff7g24/7g18/7fffffffffb7g16/77g11/37g32/e7g",
  "16/efffffff7fffff7fffffffffeg29/ef6fffff7fffffeg169/73ffffffff7ff3ff37fffffff7ff77g34/",
  "7f73ff37g174/afffffbfffbfffffffeg35/abffffeffbbg175/eg29/33g16/67ffef33ffefebffefbbg28",
  "/7g258/3g11/3g22/7g17/effbffffffff73fbaf7bg22/efffeffff7g20/afffff77g22/33g17/3efff23e",
  "fff7ffff7g30/77eg256/3g23/7g11/bg29/3g35/7g17/7g38/7g14/7f7eg10/76g34/77g506/3f33g39/e",
  "77febef7ff3f33g25/ebfbg386/afff6f3ffb3fffffffefff67fffffffffbg20/2fefff6ffbf73ffbg166/",
  "efffffff6g26/7fb7g28/bag29/eg13/"]

/-- Packed bitset 25 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask25 : Nat := sunMask% [
  "g300/bffffb7ffff7fffffffffbg20/bff3ffeg21/6fffffeag12/effff7fffffffffb7g13/eff76g10/b3",
  "g28/76fefeg17/ef3g11/7fffffffffeg43/eg169/7fff7bfffffff3ff37g11/7fffffff7ff77g12/3fffb",
  "3ffffff73ff3g26/3ff7g145/afffffbfffbfffffffeg35/abffffeffbbg180/bg24/33g16/6fffef33fff",
  "febffefbbfffbg24/6g21/eg65/eg53/afffffeag45/babfffffffffbg63/3g22/7g17/effbffffffff73f",
  "baffbg22/6fffeg25/afffff37g22/33g22/23eff3g36/67eg135/7fff7fbfffffffff3g11/7g25/bfff3f",
  "7ffffffff3fffffbg20/7ff7g24/7ffffffff3g44/bffffffff3g35/7g56/7g16/7eg10/76g29/6fffff7g",
  "506/3f33g40/7ffebeffbf3f33g28/37g77/effffff7g304/ef3ffb3fffffffefff6g10/bg14/3ffb3f2fe",
  "fff6ffbffbffbg166/efbfffffeg25/77ff7g29/ag25/7fff6g13/"]

/-- Packed bitset 26 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask26 : Nat := sunMask% [
  "g11/bg234/7ffffbeg47/bffffbfffff7fffffbfffbg26/eff6g18/7fffff7bg17/7fffffffffb7g16/77g",
  "10/737g27/77fffe7g16/ef3fffff7fffff7fffffffffeg29/ee2fffff7ff7f6eg28/efffffeg379/bafff",
  "ffbfffbfffffffeg40/beffabg180/bg24/37g16/67ffefffffebefffebbffffbg18/6fffff6g293/7g17/",
  "effbafffffff77f3af7g23/6fffeffff7g19/bafffff7g23/37g17/7eff7ffffff7ffff3g24/67ffff67eg",
  "322/7g35/7eg24/eg15/7g14/7g14/7f7eg10/66g29/7ffff77g547/efe66fffff6bf7f33bg24/a7f27g38",
  "9/7f7fff7fffffffefff67fffffffffbg14/6fea33ffff736ffaf37ffbg54/7ffffff7g18/bg21/bbffff7",
  "3ffffffbffffbg18/7g25/efabffff6fbg23/77fb7g13/b7f72bffff6ffffbab3ff3fbg18/7fff6g13/"]

/-- Packed bitset 27 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask27 : Nat := sunMask% [
  "g246/7fffffeg35/7ff7ffffffffbffffb7ffff7fffffffffbg20/bff3ffeff7g16/ef7effff7ag17/7g15",
  "/3g11/77g10/73g28/77g504/bafffffbffbbfffffffeg35/affffbeffbbg180/bg42/6fffef3fffffebff",
  "efbbfffbg18/6fffff6g21/6g10/7g30/7g23/eg28/77g23/aeffffeg35/7g10/bag10/bg63/3g28/7fffb",
  "fffffffeffbbffffffffbfbaffbg22/6fffeg24/eafffff37g33/bg11/7afefff7g29/6fffff67eg135/7f",
  "ff7fbfffff7fff3g11/7g16/bbfffffff3fff3f3ffffffff3fffffbg20/7ff7ffffff7g26/7g31/7g21/3g",
  "35/7g628/bff33g28/33fffffffefffffefeffffff33g28/37g385/bfff6f3ffb3fffffffefff67g12/7ff",
  "f33fffffffffb33affff36ffbffbffbg48/7fffff7ffffff7g40/3bbg11/bffffbg44/efbfffff6g31/7g2",
  "7/afbg23/7fff6g13/"]

/-- Packed bitset 28 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask28 : Nat := sunMask% [
  "g14/bg53/bg34/dg142/7g11/bff3f7g24/7g11/bffffb7ffff7ffbfffbfbbfbg18/bff7ffeff7g16/cf6e",
  "fffdeag12/affff6g12/dfdfffffffffeff76fdfcfffeff32g28/56g259/7fdf79ffffff33ff35g11/7g14",
  "/dfffffffff3ffff3f7dfff73ffbfffdffdg18/31ff7g151/bffbbfffffffebg34/abfffbeffbbg31/efff",
  "feg132/cfffe9dffff9dffffdffffffb3ffe7g12/dg11/4fffef13fffdebffefb9ffe9g18/49ffff6g17/5",
  "fff6fffffff5ff7g26/dfff7g23/effffdg20/7ff77g23/a8fffde8g13/bfffeg16/77fffffffbfbe9ffff",
  "fffffbg59/def11fbg26/5fffbfffffff9bfbffa7g10/b9g22/4ffdefeg22/eafafff37g11/bbg20/bg11/",
  "723aff3g30/6bffff67eg135/7fdf7fafffe87fff3dffffffbfaf2g15/df3fffffff2ff36f6fafff6fb3ff",
  "ff8be9g18/6ff77fffef7g13/7f8f6cffcfef51fffdg28/7fffffff5dff79ffffff73g34/77f7g159/7g16",
  "/dfdfffffffffdff7fd7ffffffff7fffddg22/7fffff7f7g260/9fffffbffbg44/8ffffffffbg26/9g35/3",
  "3f33g25/5fdf3bffffff6ff7fd0b8ff9f3b33g28/17g21/8fbfffafffffffbg27/df7g10/7ffffeff7ffff",
  "ffffag285/5fff7fbfefff1ff33fffffffefff6g13/5fff3g10/37f1fdfff6ff3bfbff9g20/5ff57g19/df",
  "dffdfffffff9ffbdg26/dfbfffffff9dfff99g11/b99ffdg19/dg24/cfbfdfcfef9dg28/5fdfbffffffffd",
  "ff6g11/afffdg21/1fff6f7fef7fffffff"]

/-- Packed bitset 29 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask29 : Nat := sunMask% [
  "g68/bg231/bffffbg14/bbg20/bfffffeg21/eeffffeag12/affffeg24/eg14/bbg29/eg271/bbffbg37/b",
  "ffffbfffffffbffbg25/bg155/bffbbg43/abfffbeffbbg169/eg10/bg12/bbg28/efffffbbffffebffefb",
  "bfffbg18/efffffeg21/eg65/eg53/eaffffeag13/bfffeg27/bfbfffffffffbg63/bg32/bg10/bg15/bg2",
  "2/efffeg24/eafffffbg12/bbg20/bg12/abaffbg36/efeg141/bfffffffffbfffffffbfbfbg17/bffffff",
  "fbffbffffbfffffbbffffbbg48/efffffeffbg53/bg665/bfbbg29/bg13/efaffbg33/bg392/bffbbfffff",
  "ffefffeg17/bg10/bffbfffffeffbbfbffbg57/bg40/bffffbg12/bfbg47/efbfffffefbg57/ag29/eg13/"]

/-- Packed bitset 30 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask30 : Nat := sunMask% [
  "g68/bg231/bffffbg12/bfbffbg18/bfffffeg19/dg21/bg17/dfdg15/dfdg36/dg304/dfffffffffbffff",
  "bffdg11/dg21/bg383/cffff9dffffbg12/bbg16/dg11/cfffff9bfffdffffffb9ffe9g24/eg21/eg119/e",
  "8fffde9g13/bfffeg29/9g70/eg31/dfffbfffffffdg41/efffeg24/eeg18/bbg20/bg12/ebaffbg36/efe",
  "g137/dfffefffeg13/bfafag15/dfbfffffffafffffefag11/8feg19/eg25/8fecffffeg43/ddfff9g222/",
  "dfdfffffffffdffffdg13/ddg291/9g89/bg69/bg13/cf8ff9g56/cg41/dg29/eg309/efffeg13/dfffbg1",
  "3/9g11/bffdg23/dg20/dfdg41/dfbfffffff9dg16/bdg48/efbfffffeg35/bg49/bfffeg13/"]

/-- Packed bitset 31 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask31 : Nat := sunMask% [
  "g68/bg189/bg41/bffffbg14/bffbg18/bfffffeg19/efeeffffeeg12/affffeg24/efffefffeg37/eg511",
  "/bfffbfffffffebg34/affffbg36/effffeg132/efffebfffffbg42/efffefbg11/bbfffbg18/ebffffeg2",
  "1/eg119/aeffffeg18/eg28/eg71/efbbg32/bfffffffbg17/bbg26/eg24/eafffffbg12/bbg20/bg12/af",
  "affbg30/efffffefeg141/afffefffffbfffffffbfbfag17/bfffffffafffefefbg11/bg21/eg36/bg718/",
  "bfffbg29/bg13/efag59/eg363/bfffffbfffbfffffffefffeg17/bg13/bg11/bg60/bg45/bg12/bbbg47/",
  "efbfffffeg35/bg49/bfffeg13/"]

/-- Packed bitset 32 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask32 : Nat := sunMask% [
  "g14/bg53/bg299/dg21/bg17/dg17/dfdg299/dg51/bffffbffdg11/dg190/bg34/affffbg36/eg137/dff",
  "fe9dffff9g12/bbg16/dg11/cfffefbbg10/b9ffe9g42/dfffeg37/dg81/e8fffde9g13/bfffeg25/bffe9",
  "g70/eg31/dfffbfffffff9fffffbg11/bg29/eg22/eefag16/bbg20/bg12/ebaffbg36/efeg141/efffecg",
  "12/bfffbg17/bfffffffafffefefeg11/cfe9g26/eg17/8fffffcg45/ddg226/dg11/dffffdg13/ddg451/",
  "bg12/d8f8ffdg56/8fffffag65/ag309/efffeg13/dfffbg13/9g11/bffdg44/dfdffdg40/bfffffff9dff",
  "f99g11/b99ffdg44/efbfffefeg35/bg11/eg45/efffffffff"]

/-- Packed bitset 33 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask33 : Nat := sunMask% [
  "fffffffffefffff2g17/6g17/7g11/bfbfffafffff3g50/eff66ffff66g31/7ff777g12/6feeefeeeeefff",
  "f7f7g18/e6f66f6fe77g13/3fe6fbeff27fefff67g36/bfffbb3feee3efefbf7ff3f3g21/37f6fe67g13/7",
  "ffe7fbffa73g12/bff2f7g12/7ff3fbffffff7ff77f7feff77ff637g27/67g499/affafbaffa7fafffbfff",
  "ffffa3fag19/7ffffffbfff3baffbb3fbfbbg26/7fe7ff7fe7g133/efffefbffff36fffe7g36/77ffff3ff",
  "fe7eaffefbbfff3g18/62ffeg19/6ff66fffffff6g14/eeg13/7fff7fffffff7ff77f7fffff6ffe6f7ff7g",
  "23/67g22/6bffffaeg15/eag17/33g10/b3fffeaa7fff3f7g27/26ffff67g13/3ffbffafffefffffefffff",
  "fffbfbag13/7fffbfffffffbffbbfffffff72fbaf3bg22/6ffbeg25/afffff2g12/bg33/7afefff7ffff7g",
  "24/62ffff66eg18/37bfffb73ffff7g10/3f7g15/777g15/af3fffbfffff3f3g21/6g20/effeefafff6f6f",
  "ff6fffffffaff22g16/bbfffffff3fff3f2ffaff6ff2ffbffbg20/6ff6fffffe7g16/bffeff2ff6g32/3ff",
  "ffffff7g11/62g34/76eg255/2fff2feffff7g12/ag17/7ffff7ffffffbfffbf2fffa7ffff37g30/6fff7g",
  "259/aff26f3fff2g10/bg14/7ff33fffffff7fff7f2fefaffff33f3ff3g20/2ff26g379/efff6fbff263bf",
  "ff7fffffffaff667g15/333fffffffff333afffb3eff2a7g51/77fffff73ffff37ffffffbff737g15/bg11",
  "/33b3ffbb3ffffffbffbfbg18/3ff3g20/3fef3fffff6g31/7fffbfffffff33ff3fbfefaffeefaf3bg22/3",
  "aff6fffefffffffff"]

/-- Packed bitset 34 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask34 : Nat := sunMask% [
  "g126/eff66ffff66g34/77g19/effeeg28/77fefeg15/7fe6ffeff6g55/7fffffffffbfbg24/efe6g17/e7",
  "fffff7bg15/ef7g15/3g19/7fff637g27/77g502/bffaffeffbfffbfffffffeg39/bbfffbbg34/eg140/bf",
  "fffb7ffff7g46/e7efffeffffffbg18/77g265/bg24/eg13/7fffbg19/76fbaf7g23/7g29/afffff7g53/7",
  "ffff7g24/77ffff66eg258/bg41/7g21/6g35/6eg660/33g17/affff33g25/bff37g403/effeeg35/bbeff",
  "ag54/7fffff7ffffff7g46/b3g30/7g23/7fef3fffff6g31/7g21/affeffaf3g23/3fff7g13/"]

/-- Packed bitset 35 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask35 : Nat := sunMask% [
  "g246/7feffbeff6fffffff7g36/bffffbg39/3ffefe6g18/7fffff7g46/77fffeg36/77g504/baffeffbff",
  "fbfffffffeg35/affffbg33/efffffeg145/bg42/7fffffbg11/bbfffbg18/6g27/6g41/7g11/7g40/77g2",
  "3/bffffeeg16/eg18/3g10/bbg103/7fffbg11/bg13/bbg26/eg25/afffff3g46/7afeg33/6fffff67eg14",
  "1/afffef7fff7g10/e6g17/bfffffff3fff3fag14/bg20/6ff7ffffff7g22/7g93/7eg259/6feg17/eg35/",
  "bg41/efff7g259/bff77fbfff3g29/3g13/afeg33/aff27g383/7fbfff7fbfff7fffffffeff667g16/33ff",
  "fffffff3f3bffffbg58/7fffff7ffffff7g40/3bbg11/bffffbg44/efbfffff6g31/7g11/7fff3fffeffff",
  "fffffbg23/3fff6g13/"]

/-- Packed bitset 36 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask36 : Nat := sunMask% [
  "g129/66ffff66g31/7ff77g15/eeefeffeeffff7g28/eg15/7feeffeff67fefff6g46/eefeg10/7g24/efe",
  "g15/7ffe7fffff7g16/eg14/7g19/efff7ffe7g532/effeffeffeg14/eg223/7fffff7g46/effeffefffff",
  "f7g282/7fffffefffffffffeg11/eg13/7g23/76ffef7g53/efffff6g49/efff7ffff7g30/eeeg31/7g28/",
  "777g27/7f7g171/7g35/7g21/6g35/eeg255/7fff6g59/efffff77g30/eg263/eff6g35/7g16/effffff7f",
  "ffff7g408/effffeg17/eeg37/effeg54/7fffff7ffffff7g10/77g204/"]

/-- Packed bitset 37 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask37 : Nat := sunMask% [
  "g14/bfffffbg14/dg14/bffdg14/bffdg31/bg262/dfdfffff9dg14/9g17/dfdg17/ddg35/dg500/dffff9",
  "ffffff9dffbdffffffdg21/bbffffff9fffb9bffdfbg33/dg140/dffff9dffff9dbfffdffffffbg17/dg11",
  "/dfffffbg11/b9fff9g19/bg22/dg11/dg29/dg11/dffffffffdg35/dg22/dfbfffddg17/dg16/dfbg11/b",
  "g74/9g28/dfffbfffffff9fffbfbg11/b9g52/bfbfffbfbg29/bffbg11/bbfbffbg31/bg33/9fffffdffff",
  "fffffdfdg17/9g15/df9fffffffffdf9g21/dg26/bffff9ffdffdfffffffffdbg15/dfbfffffffbfffb9bg",
  "11/bfddf9g26/dg17/9fffdfdfffd99g27/dg11/ddg46/dfdg147/dddffdffffff9g17/dfdffdffffff9ff",
  "ff9bfbffbg38/ddfdg372/df9fffffbdfdbfbfbg25/df9fbdg11/dbf9ffdffffffbf9dg20/bffdffdg31/9",
  "fbdg26/dg14/dg14/bg287/dffdbffffb9fdfbfffffffdffdg14/dfffbg11/b9bffdfbg33/dffdfdffdg12",
  "/dfdffdffbffbff9fbdffffffbfffbg15/dfbfffffff9fffb9bg11/bf9ff9g156/"]

/-- Packed bitset 38 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask38 : Nat := sunMask% [
  "g14/bg53/bg305/ddg14/bg17/dfdg17/ddg35/dg500/dffff9ffffff9dffbdg42/bffdfbg33/dg140/dff",
  "ff9dffff9dffffdg24/dg17/bg11/b9fff9g19/bg22/dg11/dg29/dg20/dg60/bffffdg36/bg11/bg74/9g",
  "28/dfffbfffffffbfffbg13/b9g52/bfbfffbg47/bfbg34/bg148/bg21/bg17/bfffffffbfffbg13/bg49/",
  "9fffffdffff9dg713/bdffffffbg25/dfdfbg15/9ffdg33/dg36/bg57/bg287/dffdbfffff9fdfbg25/dff",
  "fbg11/bbbffdfbg33/dg20/dfdffdffffffffdffdg26/dfbg11/bbbg11/bf9ff9g156/"]

/-- Packed bitset 39 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask39 : Nat := sunMask% [
  "g14/bg53/bg297/dfdfffffddg14/bg17/dg19/ddg541/dffffffddfffdg42/bffdfbg174/dffff9dffff9",
  "dffffdg36/dfffffbg11/b9fff9g54/dg29/dg11/dffffffffdg60/bffffdg36/bg115/dfffbfffffff9ff",
  "fffbg11/b9g54/bg51/bfbg205/bg17/bfffffffbffffbg12/bffffbg44/9fffffdfffdddg27/dg11/ddg1",
  "96/dddffdg24/dg11/dffff9ffbffbg548/dffdg56/bg290/dbffffbdfdg27/dfffbg12/9bffdfbg54/dfd",
  "g11/dfffffffffbfffbg17/bfffffff9fffffbg11/bf9g159/"]

/-- Packed bitset 40 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask40 : Nat := sunMask% [
  "g14/bfffffbg14/dg14/bffdg14/bffdg302/9g15/9g17/dfdg560/9ffffffdfffbdffffffdg29/bfffbbb",
  "ffffbg174/dffffbdffff9dffffdg55/dfff9g42/dg11/dg29/dg20/dg60/bg39/dfbg11/bg74/9g28/dff",
  "fbfffffffbfffbg13/bdg54/bfffbfbg29/bg15/bfbg68/bg51/dfbfffffffffdfbg48/bg39/bfffffffbf",
  "ffbfbg11/bg49/9fffffdffff9bg705/df9fffffbfffffbfbg25/dfffbg15/dg11/9g61/bg57/bg287/dff",
  "dbffffbdg11/dg17/dfffbg12/bbffdfbg54/dfdffdffbffbffbfbdffffffbfffbg15/dfbg11/bfbg11/bf",
  "9ff9g156/"]

/-- Packed bitset 41 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask41 : Nat := sunMask% [
  "g68/bffdg302/9g15/bg17/dg19/ddg548/dg33/bfffffff9fffbfbg184/bfffff9fffffdg42/bg11/bdff",
  "f9g54/dg29/dg11/dffffffffdg58/dfbg41/bg11/bg103/dfffbfffffff9fffbfbg11/bdg54/bg51/bfbg",
  "68/bg53/bg82/bg17/bfffffffbfffbg63/9fffffdfffddg28/dg11/dg47/dfdg147/ddfffdg24/dg11/dg",
  "10/bg39/dfdg509/dg56/bg287/dffdbffffbdg29/dfffbg13/bffdfbg38/dffdg12/dfdfffffbffbg12/b",
  "fffbg17/bfffffff9fffbfbg13/9ffbg156/"]

/-- Packed bitset 42 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask42 : Nat := sunMask% [
  "fecccef6ce4ff6ce46ffffffffeef6f6ec47f6ce46f6cf4ff7df5fffcc46f6ce66f6eef6f6cdc6ffde46fe",
  "eefefffffff6cf4fffdd5ffffffff6dc4f6ed5cf76d64f66d46g13/66d54776d646f6df46f6d46e7fd557f",
  "edece77d55766d4ce6fd647fedcceffffff6fdfff7fd577eeddce6ed46efecdcefecfffeeccceffffffeef",
  "cceeecccfffcfcffeffceffddffffffffeedeceeedccfeeccdeeedeceefccceffffffeedfcffffdffeecdf",
  "eeeeeeeffdddf7ed64f7edf46ffffff6ff4466ed4c77ef6cffeff46fed4fe6ef6666ed6476ed6676ef4c6e",
  "fde4eeedceefffffffedf4f7fdf57eedfce6ed44eg122/c4cff6c64fe6c45fffffffe6e44fe6c44ff6c64f",
  "f7df5fffc45fffdd5fe6d64ff7d55fe7c4cfe6deg15/6cfffffdf5feeefefe6c44fefd4fe7fc6ff6fc4f6f",
  "ffffffff4f66fc6f77fc6ffffcff6ffc5ff6fc4ffefcefe6fc4f66ff6f66fd6f6effeg14/7fd5ffffddff6",
  "fc4ff6eeeeffeceef66c466fffffff6e4f677d57776cf66f6cff6f6c46f6ed47666e66666c4767fd5f766f",
  "666fecceefffffff7cf6fffddffeecdee66c66e6ec6cff6c64f66c44fffffff66e44f76c44f76cf4ef6cf4",
  "ef6e4cf6ed44e66d64ee6c44e77d5df66d64feeccceffffff66efff7fd55feefdce66e66e6ee6ee76c64fe",
  "6c4f6g12/6ec64776c646f6cf4ff6f66e7fd55f6fc74fffffff66c4c666df46g12/66cf4fffd577eecdce6",
  "6c46effd5cef6dffffeddcefffffff6f5c6f6d5c7f6d7cef6dfc6f6f7eeffd5e6f6dfc6fed7c6f6f5c6f6d",
  "7f6g13/6dfcffff5d7fffffff6d5eeg240/6ee6ee76fe4f66c64fffffff66f666eececffffffff6cfc6f6f",
  "65e6ef6f666c64666c64666cfe666d646eeeeeeffffff66cf4f7fdf57ffffff67c64efee5fe76fecf66e4c",
  "6ffffff6ff7eeffffff77ffd7fffffff6e4ce6ee4c66eeec666e4c666f4c66ffec6eeeedeffffff77ffdf7",
  "ffdd7eeefce66e4feg240/6edfce7ed6cg13/6ef4c66ef6e77ef6c6fedff6ffd4ce6ef4c66edece6ed4c6e",
  "ff4d66ed6c6eefeeeffffff6effef7fd5d7feddce7fd5df6ecfff77cf4f6ecf4effffffeeeffe66cf5f77c",
  "f4efecfcff7dffe7ecf4e66ef4e76ff4e66dfce6fdf4effdfdfffffff66df4f7fdf5feecfee76cf5g121/6",
  "ecfcf76ef6g13/77f5d777d557fffffff7cf46f6c44eefccce67c64f66c44666d4c6ffffffeedcceffffff",
  "67cf4ffff557ffffffeecccg121/eef4ff76f6ff76g10/66f6ffeefcff76f6fff6fffff6f4ff6efcff66ff",
  "ff66fffffefcff66f6ffeffdffffffff76ffff7ff5ffeefdff66f5g123/eeeefffcecffeeeeg11/dffeccd",
  "ffececfffdfdffefccffecccffedecffffffffecccffedecffefccfffffffffcfcfffdfdffffffffecccff",
  "fd5fff6d65ffed4f6fffffffff447f6d4c7f6d646f6df66f6d44efed446fed646f6f45ffedcceffd6c6fed",
  "ccefffffff6df4fffdddfffddfeffd44e6edfcf76d64f66d4f6ffffff66f44676f447fedefef6df46f6d44",
  "e7ed44767d66666d4466fd4c7ffffffeefcceffffff67df5f7fd557eeddce66d54effcfceffe6efefc446f",
  "ffffffff557efd447ffc66fffff66ffc44effd5f7efd6f6efcf46efc4c6ffffffefccceffffffffdf6ffff",
  "fffefcdceffcffe7fd5df7fd75f7fd55fffffff7ff5577fd5577ff77fffdfdfffd55f7fdd57ffffffffd55",
  "fffd5d7ffdfdffffddfffffff7fdfff7fd577ffdddf7fdf5fffffff76cfcf66cc46ffffff66e44666cf47f",
  "7d757f6cf46f6c44e6edcf6eeeeeefeccce66c4f667d666g12/66cfcf7fd55fffffff66c44e"]

/-- Packed bitset 43 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask43 : Nat := sunMask% [
  "fecccef6ce4ff6cc46ffffffffecf6f6cc47f6ce46f6cf4ff7df5fffcc46f6ce66f6eef6f6cdc6ffde46fe",
  "eefefffffff6cf4fffdd5ffffffff6dc4f6ed5cf76d64f66d46g13/66d54776d646f6df46f6d46e7fd557f",
  "edece77d55766d4c66fd647fedcceffffff6fdfff7fd577eeddce66d46efecdcefecfffeeccceffffffeef",
  "cceeecccfffcfcffeffceffddffffffffeedeceeedccfeeccdeeedeceefccceffffffeedfcffffdffeecdf",
  "eeeeeeeffdddf7ed64f7edf46ffffff6ff4466ed4477ed64ffeff46fed4fe6ef6666ed6476ed4676ef4c66",
  "fd646eedceefffffffedf4f7fdf57eedfce6ed44eg122/c4cff6c64fe6c45fffffffe6e44fe6c44ff6c64f",
  "f7df5fffc45fffd55fe6d64ff7d55fe7c4cfe6d6g15/6cfffffdf5feeefefe6c44f6fd4fe7fc6ff6fc4f6f",
  "ffffffff4f66fc4f77fc6ffffcff6ffc5ff6fc4ffefcefe6fc4f66ff6f66fd6f6effeg14/7fd5ffffddff6",
  "fc4ff6ee6effeceef66c466fffffff6e4f677d57776cf66f6cff6f6c46f6ed47666c66666c47677d5f766f",
  "666fecceefffffff7cf6fffddffeecdee66c66e6ec4cf76c64f66c44fffffff66e44f76c44f76cf4ef6cf4",
  "ef6c44f6ed44e66d64e66c44e77d5df66d64feeccceffffff66efff7fd55feefdce66e66e6ee6ee76c64f6",
  "6c4f6g12/66c44776c646f6cf4ff6f66e7fd5576fc74fffffff66c4c666df46g12/66cf4f7fd577eecdce6",
  "6c46effd5cef6dffffeddcefffffff6f5c6f6d5c7f6d7c6f6dfc6f6f7eeffd5e6f6dfc6f6d7c6f6d5c6f6d",
  "7f6g13/6dfcffff5d7fffffff6d5eeg240/6ee6ee76f64f66c64fffffff66f666eececffffffff6cf46f6f",
  "65e6ef6f666c64666c64666cfe666d646eeeeeeffffff66cf4f7fdf57ffffff67c64efee5fe76f6cf66e4c",
  "6ffffff6ff7e6ffffff77ffd7fffffff6e4ce6ee4c666e6c666e4c666f4c66ff6c6eeeedeffffff77ffdf7",
  "ff5d7eeefce66e4feg240/6edfce7ed6cg13/6ef4c66ef6e77ef6c6fedff6ffd4ce6ef4c66ed6c66ed4c66",
  "ff4d66ed6c6eefeeeffffff6effef7fd5d7feddce7fd5df6ecfff77cf4f66cf4effffffeeeffe66cf5f77c",
  "f4efecfcff7dffe7ecf4e66cf4e76ff4e66dfce6fdf4effdfdfffffff66df4f7fdf5feecfee76cf5g121/6",
  "ecfcf76ef6g13/77f55777d557fffffff7cf46f6c44eefccce67c64f66c44666d4c6ffffffeedcceffffff",
  "67cf4f7fd557ffffffeecccg121/6ef4ff76f6ff76g10/66f6ffeefcff76f6fff6fffff6f4ff6ef4ff66ff",
  "ff66fffffefcff66f6ffeffdffffffff76ffff7ff5ffeefdff66f5g123/eeeefffcecffeeeeg11/dffeccd",
  "ffececfffdfdffefccffecccffedecffffffffecccffedecffefccfffffffffcfcfffdfdffffffffecccff",
  "fd5fff6d65ff6d4f6fffffffff447f6d447f6d646f6df66f6d44efed446f6d646f6d45ffedcceffd646fed",
  "ccefffffff6df4fffdddfffddfeffd44e6edfcf76d64f66d4f6ffffff66f44676d447fedefef6df46f6d44",
  "e7ed44767d66666d4466fd4c7ffffffeefcceffffff67df5f7fd557eeddce66d54effcfceffe66fefc446f",
  "ffffffff557efd447ffc66fffff66ffc44effd5f7efd6f6efcf46efc4c6ffffffefccceffffffffdf6ffff",
  "fffefcdceffcffe7fd5df7fd75f7fd557ffffff7ff5577fd5577ff77fffdf57ffd55f7fd557ffffff7fd55",
  "7ffd5d7ffdfdffffddfffffff7fdfff7fd577ffdddf7fdf5fffffff76cf4f66c446ffffff66e44666cf477",
  "7d757f6cf46f6c44e6ed4f6eeeeeefeccce66c4f667d666g12/66cf4f7fd55fffffff66c44e"]

/-- Packed bitset 44 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask44 : Nat := sunMask% [
  "g10/dfffffdg35/dfffffdg47/dg15/dffffff64ffff46g20/edecffffffff6d46ffff55ffffffff7d5g10",
  "/d64ffffdcg21/dddg10/dffffcffffffecg10/ddfffffffffcfcg10/dg16/dccfffffffefdecfffcdcg34",
  "/dfffff7fffffff7ffffff7ff5d7g10/dfffff77fff5ff7ff7f7fffffffff777g15/dg18/57ffffdg134/e",
  "c6cffffcdffffffff6e4dffffffffeceg10/c4dffffddg11/dfffffffefdeg27/eefefffffffffdfffffd7",
  "fffff5f7g20/dfffffeff7ffc5g16/d5f7g30/7fd5ffffddg10/efffffefeff7ff67fffffff6eff7ffffff",
  "ffcfefffffffffcfeffeg11/6ff77fffffffeffefffcg17/dffffecfefffffffffdeffffcffffffeefffff",
  "ffffeeg10/cfcfffefeg31/effeefffcdg17/ddffffddg14/ed6fffffff7g19/edefffffffffef7fffff5g",
  "46/d5f7fffdg10/ddg11/ddffffffff7ffdfffffffffdfdff7fffff7f7fffff5g22/d7g23/5dg253/efeff",
  "fffff7ff7f75g29/eff6f77f6ef7f7g10/67ffffff66d757eg37/edfffefeeff7f4ffffffff7ff7g12/dff",
  "fffffffe4ff6fe6e7fffffff6fcc7ffffff6ffecfefeg22/eefcg249/dffffeffeg14/efdfffffffffeffc",
  "ffeffffffffeffeg11/edfcg17/eg15/dddffedfcg15/df7fffff6ffffffffeeg13/effeefefffdfff7fff",
  "7ffffffffeffeg31/7fdf7fffcfeg134/eff6g32/7ff67f6c54fefefcffffffff7f74g13/efddcg16/d5g1",
  "36/eg33/efefff6fffff6ffff6eg11/7g10/66feffeg20/5fffefdg130/efffffcecfffffeg21/cecg10/d",
  "cfffecg22/defffffdcg15/dfdg15/dffffff6fffffeg11/7f7ffffffffdefff7fff7fffffffff6f7g20/d",
  "6f7ffdg17/dg22/ef7effff6f7fffffff6f7f7fffffffffefff6ffe7fef6effff7f7g28/eg20/effefffff",
  "ffffcfffffeeefffffdg10/ddfffffffffceefffffefffcccffffdg10/dfdg64/7ffffffff7ff7g26/7g14",
  "/7g58/cfcffffccffffffff6eff7ffffffffdfdff6ff67f6e66g26/7f777g20/d5dg13/"]

/-- Packed bitset 45 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask45 : Nat := sunMask% [
  "g129/66ffff66g20/efeeg28/7g11/eeg45/efffffffeg21/efeg37/efffefffffeg40/7g17/7g19/7g21/",
  "7f7g35/7g267/7f7g26/eff7g21/7f7g56/efffffff67fffffff6eff7g10/efffffffffefeg18/7fffffff",
  "effefffeg22/eefeg15/efffffffefffffffffeeg12/efffefeg34/effffeg40/ef6fffffff7g21/eg65/7",
  "g39/7g17/7g37/7g324/eg32/eg55/eg62/effeeg27/efeg254/effeg26/effeffeffffffffeg35/eg20/e",
  "ffeg32/eeg17/eg65/eg172/7ff77g21/7g207/efefffeg35/efeffeg20/7fffeg139/eefffffeg22/eg41",
  "/effffffeg60/7g13/7fff7g35/7g43/ef7fffff6f7fffffff6f7g11/efff6ffe7g40/eg20/effeg17/eg2",
  "9/efffffefffffeg82/7g11/7g41/7g58/efefffffeffffffff6eff7g13/6ffeg32/7f777g21/7g14/"]

/-- Packed bitset 46 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask46 : Nat := sunMask% [
  "g10/dfffffdg89/dg22/66ffff66g20/efeeg11/eg14/7f7g11/76g45/cfffffffcg10/dg10/cfcg27/ddc",
  "fffffffefdfcfffefeg40/7fffffff7fffffffff5f7g10/dfffff77fff7g17/777g34/57ffffdg135/e7eg",
  "15/edg10/dg12/7g18/dfffffffefdg29/efeg22/7f7g26/eg24/df7g56/effff7fff7fffffff6eff7ffff",
  "ffffefefffffffffefeg14/eff77fffffffeffefffeg22/eefeg15/cfffffffefffffffffeeg12/cfffefe",
  "g31/effeffffcdg17/ddffffddg16/6fffffff7g19/efeg11/7g52/d5f7fffdg33/7g12/dffff7fffffff7",
  "g28/d7g23/5dg263/7ff7f75g29/effff7g18/67fffffff6df57g45/eeff7f6g11/7g12/dg26/6fdefffff",
  "ffeffeefefeg22/eefcg257/eg14/efdg15/effffffffeg14/effcg17/eg15/dddffedfcg23/6ffffffffe",
  "eg13/efffefeg23/eg33/df7fffcfeg404/efefffeg34/7efeffeg20/7fffefdg277/7ffffffffdffff7ff",
  "f7g32/dff7ffdg17/dg24/7fffff6f7fffffff6f7g11/efff7fff7g40/eg20/effeg15/efefffffdg10/dg",
  "10/cfefffffefffefeg15/dfdg64/7g11/7g41/7g58/cffffffecffffffff7eg13/dffeffeg34/77g21/d5",
  "dg13/"]

/-- Packed bitset 47 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask47 : Nat := sunMask% [
  "g129/66ffff66g20/efeeffffffff6f7fffff77g23/6g77/eg37/efffefffffeg40/7g37/7fff7g213/7g2",
  "5/7g77/7fffff7f7g26/eff7g82/eg14/6g26/effeg23/effeg26/effeg23/efffffffffeeg12/efffeg82",
  "/ef6fffffff7g21/efffffffffef7g53/7g39/7g17/7fffff7f7fffff7g23/7g324/effefffffeg73/eeff",
  "ffeg38/efeeeg19/effeefefeg23/efeg254/effeg32/effffffffeg35/eg20/effeg33/eg17/effffffff",
  "f7g55/eg139/7g38/7g56/7g170/efefff6fffffeg28/e6feffeg20/7fffeg279/7g13/7fff7g11/7g23/7",
  "g43/efffffffef7fffffff6g17/7fff7g11/7g49/eg20/eg35/efffefeg82/7ffffffff7ff7g26/7g81/ef",
  "fffffff6eff7g13/effeff6efeg28/7f7g21/7g14/"]

/-- Packed bitset 48 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask48 : Nat := sunMask% [
  "g122/dffffff64ffff66g20/efeefffffffffd5fffff57g21/df4g40/dffffdffffffecg10/ddg11/eg39/",
  "dfdfffffeg34/dfffff7g36/7ffff7ff7ff7g48/5fffffdg249/dfffffd7fffff7f7g26/efffffcg53/dg2",
  "5/eff7fff7fffffff6fff7g22/effeg23/effeg26/effeg10/effffdffffffeefffffffffeeg10/efefffe",
  "g37/efffcg18/ddg22/6fffffff7g19/efeg11/7g52/d5f7fffdg10/ddg21/7g17/7fffffff7fffff5g22/",
  "d7g294/dg29/effffffffeg23/edfdg39/edfffffeeff7f6g11/7g26/6fe6eg19/effeefefeg22/eefcg25",
  "7/eg14/efdg15/effffffffeffeg32/eg15/dddffedfcg23/7fffffffffeg13/efffefefffffff7fff7g45",
  "/dfffffcfeg137/6g39/c5ffffefcg27/dfcg17/5g170/efefffeg10/7g23/eefeffeg20/7fffeg252/dg2",
  "6/7g13/7fff7g11/7g20/dff7g20/dg24/7fffff6f7fffffff6f7f7g13/7fff7fff7effff7g30/eg20/eff",
  "efffffffffcffffffeeg16/dg18/efffcdeffffdg77/7g11/7g100/dg16/7eff7g13/effefffe7eg28/7f7",
  "g21/5dg13/"]

/-- Packed bitset 49 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask49 : Nat := sunMask% [
  "ffceffffce7fffff7g21/ce7g11/7fffee7fffffffffeeg11/effffeeg16/df7fffffffffdeffffdffffff",
  "64ffff46g26/6dfffffd46ffff557fffffff7d5d7ffffff6fd647fffccg19/efdfcf7fd57fffffffffefff",
  "effeeffffffffefeg10/efeffeg25/eefeefefffeffefffeeeg19/eeefffeeeeffffddff7ff77fffff5fff",
  "ffff7ff77fffffff7ff7dfffff5fffd5ff7ff77fffffffffd77f7ff5dfffdf5g23/5fffdfffffdddg364/e",
  "fffffefff7f4f7fffffff6f6f7fffffff7ff77f6fff7fffceffef477fffffffff477fff7f7f6f667fffceg",
  "20/effeff6f7g10/ceffeffe6fffffffefecdfffffffffcf4fffcf4fffeccg15/cf4fffffffeffe6fffcce",
  "g15/dd5fffffffefee6fffffff7ff64fe7fff7g18/76e647f7df6ffff66f7ff55g13/66dcc766df47g20/d",
  "577eecfcf77dd7g17/cffffffff6ffd7fffffff6ffcff6ffcfffffeffffff7g10/cff6ffe7f6fff7g22/d7",
  "fffffffeg244/6ff6ff7ffe6ff7f65fffffff6ef6f7g13/6dfcffff75ffef6f7fffffff7f64777dfff66df",
  "57effeg14/7fff7fffffff67c64fffe5ff7ffeefe7f4dg10/7ffffffff77ffd7g12/7ff5d7ffffffffecef",
  "6ff4c7fffeefefeedg19/eeefcfe6f4g250/dg16/ef5g15/edfffffd5fffef7g10/d5g34/d5fffedfffffd",
  "5g14/efff4fffffffeeefffffffff77cf4ffecfcfffffff7fff5g11/4f66dfefffffffffdfdg13/7fdf5fe",
  "fcfef76cf5g127/7fff6g13/77f5d7g13/7df47ffd4ffffffeffffffff7d44f76d4c7ffffffffdccg16/55",
  "7fffffffedccg124/5ff7ff6fff7g11/6f7ffffffff76f6fff6fffffffcff6efcfffffffff7fffffefcff6",
  "6feffeg20/7ffeeffff66f5g244/d5ffffde5ffffcg11/457fffffffedecff7df77ffd44ffef6c7fffffff",
  "ff45ffefcefffd6c7fffccg15/dddfffffffffd44f7fdffffff7efeff4f7ffffff77f5d7fffffffefefff6",
  "dfd7ffd5df7ff5d7fffffff7f6e76ff4c7ffffffeffcg14/7ffff7eedfcf76d5efffcfffffeeefeffcdg10",
  "/dg10/ceefffffefffcccffffdg10/cfcfeffecfffffffefcccg27/cfff7fd7ff7fdf5ffff7ffffffff7ff",
  "557ffffff7ff77fffdfdfffd55f7ffd57fffffffff77g31/7fd5ffffffff7fdf5fffffff7fcfffe7ffc7ff",
  "ffff67ef77fffffff7ff57feefefffe66ffefcf7ffffffffcccfe6d4f77ff777g18/7fd55fffffff66c44f"]

/-- Packed bitset 50 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask50 : Nat := sunMask% [
  "g129/66ffff46g33/dceg15/d5g10/d75g27/dfcg15/effffffeeg52/eeg15/eeeg37/7ff7g17/7g18/7ff",
  "fd5g17/77g39/dg386/7fffffff6fff7g22/eg17/77g16/eg20/effeg15/cffffffeefffffffffeeg16/ef",
  "efffecg16/dfcg15/ccg41/64ffffff7g28/6ffff7eg29/77g24/efdfcg23/dffffffff7g17/7g26/dffff",
  "ffff7g286/7fff6ffff75g29/effff7g26/77df57g42/7ffeeffff4dg10/7g41/ceg13/efeg21/eeeg257/",
  "dg16/ef5g15/effffffd5g57/edg34/eeg16/eefeg23/cg39/cfeg133/7fff6g32/7ff67fffdg17/74g16/",
  "dcg157/7ff6g33/eg34/7fffffeg23/eeg258/defffffeg11/7f7g13/7fff7ffd7g28/d7f7fffeg41/7eff",
  "ffff7fffffff7f7f7g17/7fff7g35/eg24/eg15/eeeffffcg11/dg18/efffcceg15/dfeg55/7fff7ffff7g",
  "11/7g23/7g17/77g57/cfffffffcffffffff7eg16/eefefffe7eg28/77g37/"]

/-- Packed bitset 51 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask51 : Nat := sunMask% [
  "fffffffffeffffff7g35/7g16/eg59/66ffff66g34/67g28/77g25/efffef7ff77fffffffffefffeffeeg5",
  "2/eefeefeg32/efeg15/7fff7fffff7g55/7fffffffff7g525/eeffeffeeg33/eg19/eg58/66feffff7g33",
  "/77g19/6efef777ff77g26/efff77ff7g71/eff6fff7f7fff7g282/7ffffffff77g35/7g19/77ffff77fff",
  "7g42/7fffefeg59/7ffff7g30/eeeffff7f7g293/7g57/efffffff7g248/7fff6g40/eg17/eeffefeg653/",
  "7ffeffff7g33/7g17/eef6ff6f7g30/efffef77f7g11/eeffffeg35/eg18/efeffeg54/7ffff7g35/7g62/",
  "7fff7fffffff7feg42/77g17/efe6f7ff7ff77g31/7ff77f"]

/-- Packed bitset 52 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask52 : Nat := sunMask% [
  "g122/dffffff66ffff66g33/d4fffff57g21/df4ffffecg25/7ff77g16/eeg23/eg45/eeg35/dff7g44/df",
  "f7g27/dg410/7fff7g37/eff7g20/effeg45/dffffffeefffffffffeeg10/efeg41/efffceg41/6fffffff",
  "7g33/7fffff5g21/efff7g33/dg27/7g33/7g23/7g276/efffff7ffefff7f6dg38/ef7f7g18/66df57effe",
  "g29/7dfffedff7ffeeff7f6g11/7g26/7ff7g23/eefefeg25/cffff5g250/dg16/ef5g22/d5fffef7g52/d",
  "ffffff5g18/dfffffffffeg13/eg17/dg27/dfdg21/dfefffffdg127/7fff6g39/d5ffffffeg27/dfcg526",
  "/eg11/7f7fffffffffeg17/6f7g21/ef7fffeg29/7g11/7effff6f7fffffff7f7f7g21/7fffff7g29/eg24",
  "/effff7ffffcffffffeg17/dg22/ccfffffdg68/7ffffffff7g11/7g23/7g74/7fdg16/7ef77g20/e6fffe",
  "fef7g18/7fff77g30/7fff5f"]

/-- Packed bitset 53 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask53 : Nat := sunMask% [
  "fffefffffeg71/efffffeg41/66ffff46g33/d4g26/6fdfc7fffecg25/7ff77g124/dff7fffffffff5g19/",
  "7g13/ddg20/7fffffffff5g33/dddg364/efffffefffffcf7g19/7ff77fffffffffcg23/7f7f6fe67g31/7",
  "f7g10/defffffe6fffffffffecdfffffffffef7g41/6ffffeeg27/ee6g10/efffffff7g33/6g20/effeffe",
  "6df47g24/efffcffffd7g17/dffffffff6ffdffffffffeffeg36/7f6fff7g276/efffff7ffffffff7fffff",
  "fff6efff7g42/7fffff66dff7eg29/efcfffffffff7fffefffffdg10/7fffffffff7g37/7ffffffffeg23/",
  "efffffe7f5g250/dg16/ef5g22/d5g58/dfffffd5g28/eg13/eg47/dg23/efffdfdg127/7fff6g13/77fff",
  "7g21/4g23/eg11/ecg28/ccg491/7ffffeg11/6f7fffffffefeg11/6g23/efffffee7fffeeg28/66g10/7e",
  "ffff4f7fffffff7f5f7g21/5g23/6f7fffffffffeg22/dfcff7d5ffffeffffffeg17/dg22/ccg20/eg11/e",
  "g41/7fff5ffff7ffffffff7ffd57ffffff7ff77fffffffffddg62/7fdf5g121/"]

/-- Packed bitset 54 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask54 : Nat := sunMask% [
  "g122/dfdf7ff64ffff66g20/efeeffffffff6f7fe7ff57g19/efdf4fffffceg33/dfeffdffffffecefffff",
  "feffdceg10/efffffffffddffffffffeffecg15/dfffffcfceg20/cffeffffffffdddf7fd7ffffffdg34/7",
  "ff7ff7g24/dg19/7fffdg135/eefffed64ffffedg33/e5ffffffffeffe4g13/e7feg15/ecg10/eefefffff",
  "ffefdfff7fd7fffff7f6g20/efffffeffeffcfffffffffeg44/dfffffdg11/efffedeeff7fef6fffffff6f",
  "ef6g11/ef6fff6ffddfffefe76fffe6g14/efeeeffdg13/effffffffeddefffffffffdfdfffdffffff64ff",
  "fffff7fe44fffffffffefeeffeffeg15/ecg15/df4fffcfcfffffffffeffffff5dg20/efefff7fef6g19/e",
  "eefef6effff6g48/effffffdf7fffdfeffffffffddg21/7g17/7fffff7f7fffff5g22/d7f7g14/dfffffff",
  "f7g255/efeffffdffffedg10/eeeg13/eefeffefffffefffeffeecg15/dfcefffffefffffffecg23/edff7",
  "efecff7f6g38/6fe6ef6fefcg13/effeefffeg13/dffffffffeffeg249/dfdffed6cg14/ef4eg14/efffff",
  "ff7g11/ecg15/dfcfffffeffffffffeffeffff5dffedfcg23/5effffffefeffeg10/eeffefefffdfff7fff",
  "5fefffcg21/dfdfffffffefdfffffffdfffcfeeg132/7eff6g38/6cfffffefcf7ff75g21/dfcfffffffffd",
  "fcfffff57g132/effdfffefeg27/efefff6fffff6g10/eg17/e6feg23/7fffeg260/7ffffefefffffffff7",
  "67fffffffffefff7ff66fffffffff666g21/6e6ffffeeg10/eg21/dffffff7fffff6f6fffffffff5c6g17/",
  "7ffd5fefff4effff6g24/ceg10/dffff5dffffdg10/cffefffeg17/5g19/6ffcdfefff5f7fff6g62/7ffff",
  "ffff7ffffffff7ff7f7g21/7ff7g73/dg15/e6eff6g13/effeef6e7feffffffefeeeg16/7f7g13/ecfefff",
  "f5g14/"]

/-- Packed bitset 55 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask55 : Nat := sunMask% [
  "g129/66ffff66g20/efeeffffffffefffefff77g23/6fffffeeg70/eg47/eg40/7g47/7g44/7g216/7g49/",
  "7fffff7f6g26/effeffeg79/eg14/6g29/eg23/effeg26/effeg22/eefffffffffeeg10/efeeffeg37/eg5",
  "4/6g19/efefefefffffeg95/7g17/7g13/7g23/7g327/efffffefffeg23/efffffeg39/eeffffeg38/efee",
  "eg19/effeefffeg25/eg257/eg32/eg65/effeg33/eg14/effeg65/eg139/6g38/eefffffefeg47/7g170/",
  "efefff6fffffeg28/e6feg23/7fffeg267/eg25/7fff7g35/6fffffeg45/ef6g29/7fffffeg35/eg77/eff",
  "effeg81/7g129/6eg16/effeefeeffeg27/7f7g21/7g14/"]

/-- Packed bitset 56 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask56 : Nat := sunMask% [
  "g129/66ffff66g20/efeeffffffff7f7fefff57g23/4fffffdg34/dfeg21/ddeg10/eg47/dg24/efffffff",
  "ffdff7ff7ffffffdg34/7ff7ff7g24/dg19/7fffdg135/eefffffecffffedg33/edg26/effeg15/eeg10/e",
  "ffeg24/eg20/eg11/eg54/dfffffdg18/eff7fff6fffffff6fff6g25/eff7g20/effeeg16/effffffffeff",
  "eg22/ecfffffffffeeg10/efeg41/cg22/ddg22/efffffef6g31/eg48/effffffdf7fffdfefffffffffdg2",
  "1/7g23/7f7fffff5g305/efeffffdffffedg10/efeg19/efffffefffeg22/ceg13/eeg23/edff7ffecff7f",
  "6g38/7ff7g20/effeeg17/dffffffffeffeg257/eg16/5g23/7g30/dg22/ddffeffcg23/5fffffffffeg13",
  "/eg13/7fff5g29/dfffffffefffffffffdfffffeg133/7fff6g38/6efffffefeg29/dg17/57g135/dfffff",
  "eg27/efefffffffff6g28/e6feg23/7fffeg265/efefffffffff7f7g27/6f7g21/ef6g45/7fffff6f6ffff",
  "fffff5d6g21/7fefff5g30/dg11/dffff7fffffdg10/effffffeg17/dg22/edfffffdg68/7g17/7ff7f7g2",
  "1/7ff7g90/7eff6g19/6e7feg29/7g13/eefeffff5g14/"]

/-- Packed bitset 57 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask57 : Nat := sunMask% [
  "g124/df7ffffffff76g20/eg15/efffdg20/efff6fffffdg154/dff7fffffffffdg37/7g201/dg120/eg93",
  "/dg18/eg47/7g23/eg17/eg34/74fffffff7ff54g53/6g22/5dg26/7fff6g89/7fffffefffffffffdg53/d",
  "g25/7g23/7g301/efffffefffeg23/eg13/eg25/dff7fffeff7f7g38/7g27/eg17/dg11/eg274/5g77/5df",
  "ffffdg23/5fffffffeg29/7fff5g29/dfffffffefffffffffdfffffeg176/effffffffcg47/57g502/7fff",
  "fffefffffffff76g53/e7g16/eg34/7f7fffffffff5g25/efff5g30/dg11/dffff5dffffdg35/dg29/dg68",
  "/7g137/eg24/efffeg43/eg22/"]

/-- Packed bitset 58 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask58 : Nat := sunMask% [
  "g123/ddf7ff66ff6f66g20/6f6effffffff7f4fefffdg20/efffc7fefeceg24/6ff76g124/dff7ffffffff",
  "f5g19/7g14/dff7fff7g13/7fffffffffdg31/7ffd5g123/eccffffeeffeeedfffffffeeeeeffffffffeee",
  "efffffffffecg26/eg29/efffefefeccg10/efffffefefffffffffcfeffffffffeg11/edfffffeg17/efee",
  "ffefefffeg23/dffeffcfffffefffffefff7fef6g19/7fff7fffffffefcfffefe76g17/7f6feeeg40/efff",
  "f76ffff64fffffff7fe44fffffffffeg15/7ff66eg12/7ff7ffffff4fffeeeeg26/e66g10/efff7eef6g19",
  "/7fff7fffffff7fefffffddg13/effefff7ff46g24/effdceffff7ffffdg33/7f7fffffffff7f7fffffdg1",
  "7/7fffffff7g276/eefefe7ffefff6e6ffffffff66f6f6g19/6fefffef7f6g12/7fffffe6fff6eefefeg24",
  "/efe6fffeedff7fffeff6efcfffffff6ff7efffffff77g16/7ff7g14/eff7ffffffefefeg21/efffcfeff5",
  "g242/efffef7fffeg13/6ef5cg22/5ff6ef7eg16/7ffffffdfeeffeg23/cf7ff5ffefeg11/ef5fffffffff",
  "efffffffff7fffeg13/7fef4g19/efffcfffffdg19/efffef7fef7g122/effcg19/77fff7g19/6f5fffffd",
  "cg13/7ff7f7fffffffeffcg28/dcg491/7ffefef6fffffffff667fffffffefefefffffffff6fefef666g15",
  "/efefffee6fefeeeg23/efff66g10/6effff7f7fffffffef4c6g21/4fefef4eg16/6f7fffffffefefeg21/",
  "dcefff5dfffeffffffeg17/dg22/ecfffffdg26/efeg21/effdg11/ddf7ff77g16/557ffffff7ff7g11/5f",
  "f7fff7g52/ddf7fff5fffffff7g17/67ef46fffffff7f7f7fffffff6e6fe6efcf7g12/eff6f7g36/6fef4f"]

/-- Packed bitset 59 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask59 : Nat := sunMask% [
  "g129/66ffff66g20/efeeffffffff7f4fffffdg20/efffc7ffffdg25/7ff77g124/dff7fffffffff5g37/7",
  "g27/dg159/eefffffefffffeg22/eeg10/ecg65/eg40/eg11/eg63/effdfffffefffffefff7fef7g33/cff",
  "fefe77g17/7fefeeg52/e4fffffffffecdfffffffffeg43/4g46/efff7fef7g31/7fefffffdg17/efff7ff",
  "f7g85/7f7fffffdg17/7fffffff7g276/effeg11/effffffffeffeg21/efefffeg22/eg35/effeffffedff",
  "7fffeff7g10/6ff7g26/7ff7g14/efffffffffeg29/cfeff5g252/eg14/ef5g23/5fffef7g24/dg29/cfff",
  "f5g18/5fffffffffeg13/eg13/7fff5g29/dg23/ef7fff7g145/77fff7g19/6f5ffffffeg13/7ff7f7g10/",
  "dg521/7ffffeg11/777fffffffffeg17/6e7g15/efffffee7g33/66g10/7fffff7f7fffffffff5d7g21/6f",
  "ffff4eg16/6f7g39/5dfffeffffffeg17/dg22/ecfffffdg68/7g20/5d7g21/5ff7g57/dfffffdfffffff7",
  "g17/67ef77g19/6e6ff6efef7g12/eff6f7g36/6fff5f"]

/-- Packed bitset 60 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask60 : Nat := sunMask% [
  "g123/dfffff66ffeff6g34/6fffffdg20/efffe7fffecg25/7ff77g124/dff7fffffffffdg19/7g35/7g41",
  "/7ffd5g123/eefffffefffeg23/eeeg11/eg64/eeg125/efffffefffffff7g19/7fff7fffffffffefffffe",
  "77g17/7f7g56/6fffffffffeedfffffffffeg43/6ffffeeg27/eeeg10/efff7g37/eg20/effefff7ff6g29",
  "/cg44/7g45/7g276/efffff7ffefff6g10/eeg29/ef7f7g12/7fffffe6fff7eefeg26/efeeffffffff7fff",
  "eff6ffcfffffffeg12/7g16/7ff7g17/7ffffffefeg29/eff5g267/eg25/7fffef7g59/5ffffeg23/effff",
  "fffff7g17/7fff5g29/dg23/ef7fff7g172/7ffffffeg26/effcg28/dcg491/7ffefff7fffffffffefffff",
  "ffffefeg11/6fffef7e7g15/efffffee7fffeeg28/66g10/7effffff7fffffffefedg22/6fffef4eg16/eg",
  "11/eg24/cffff5dfffeffffffeg40/eefffffdg26/eg41/7fff7g17/dfffffff7ff7g14/7fff7g53/df7ff",
  "f5g121/"]

/-- Packed bitset 61 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask61 : Nat := sunMask% [
  "g123/ddf7ffffffeg23/6f7fffffffff7f7fefffdg20/efffe7ffffdg25/6fffeg124/dff7fffffffff5g1",
  "9/7g35/7g41/7ffd5g124/dg12/dg240/6g23/7g16/76g17/7ffffeeg40/eg11/4g11/cg43/7ff7ffffff6",
  "g50/7fffeg19/7g11/7g29/7fffeg29/efffffffffdg45/7f7fffffdg17/7fffffff7g289/eg10/effffeg",
  "19/efffffefffeg18/effffeg30/effffffefdff7fffeff6g22/77g16/7g20/7g36/cfeff5g293/7g60/df",
  "fff5g18/5g19/7g17/7fff5g19/efffefffffdg25/7fff7g122/effeg44/6ffffffffcg13/7ff7f7g10/dg",
  "521/7ffffffeg59/effffe7g29/efff76g18/7g11/eg27/5eg16/7f7g33/dfefff5dg58/dg65/ddf7g21/d",
  "fffffff7ff7g11/7g60/dfffffdg25/effffeg19/efffeeeg58/efffdf"]

/-- Packed bitset 62 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask62 : Nat := sunMask% [
  "g123/ddffff6fff6g35/7f6fffffdg25/7ffffdg25/7g128/dff7fffffffffdg19/7g35/7g41/7ffd5g123",
  "/eefffffeffffffdg21/eeg11/eg60/efffeeg125/efffffefffffff7g23/7fffffffffefffffe77g17/7g",
  "52/7fffff4fffffffffeedfffffffffeg18/66g16/7ffffff6g46/efff7g35/7feg23/efff7ff6g29/dg90",
  "/7g282/7ffefff6g10/eeg23/7fffffef7f7g12/7fffffe7fff7g30/efe6fffeg11/6ffcfffffffeg11/77",
  "g16/7g20/7ffffffeg25/efffcfeff5g242/efffef7g17/eeg25/7ff6ef7eg16/7g36/cf7ff7ffefeg33/7",
  "g17/7fef4g19/efffefffffdg25/7fef7g122/effcg44/7ffffffffeg29/dg521/7ffefff7fffffffffeg2",
  "3/6fffef7e7g15/efffffee7g33/66g10/6fffffff7fffffffffedg28/4eg16/eg41/5dfffeffffffeg40/",
  "eefffffdg50/eg14/ddf7ff7g18/dfffffff7ff7g72/df7fffdg121/"]

/-- Packed bitset 63 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask63 : Nat := sunMask% [
  "fa6f0dffff4df91f5ffffffff80f1dfffffffa2f2ffffffff82f1dff0f4dffffffff8f8dfffffff8ff4df8",
  "ff4g20/80f0ffaff0d777777ff666766766fffffff666677g18/6766777777f7ffffffefeeefffffff6f6e",
  "e766f66g20/e6fef666667g120/1339115ffe45081f41ffffff22aa33ffffff002f01ffffff0848190f186",
  "5ffffffaf8c89ffffff244801a2fa2g25/000809g120/8428f9ff66ff0012fbffffff3222fbfffffff020f",
  "bffffff00f4fb0240fdffffffbf9df9g12/88fag20/cf23f92804fbg121/0f801fffa11f0f051g19/1f115",
  "fffffff2f011f0f055fffffffffcf9fffffff2fa41f0f20g22/301f0f201ffffff1f02010f1051ffffff0f",
  "001fffffff0f2f0fffffffaf2f332f226fffffffaf9fc9ffffff6f4f65fff22g25/0f004f00a2011f8a058",
  "09041g18/54e445ffffff008211919155ffffffafafabffffff20880188fa8g19/c883011199f1202f513f",
  "f243203041ffffff300151ffffffbaaeebffffff2000552208f5ffffffbf8ccdffffff201f41g25/803f12",
  "000614f20015f02f16f3263ffffff4f8031ffffff4ff001ffffff4ff0514f00c5ffffffff9cc9ffffff6ff",
  "8016ff22g19/cf93014f81018faa9f9f8e9f0f124fffffff0f233fffffffff2f0fffffff8f021g13/af8ea",
  "g13/2ff22g21/0b0f0f020f02ff251f0bf1f0554fffffff00fff1ffffff212109ffffff400911280155fff",
  "fffbf9d99ffffff2089f120f70g25/81010100a3095f0309001949ffffff00013bfffffff13119ffffff10",
  "011915915dffffffaf8d8bffffff3009290ff30g19/c80ff980f109f4ff45ff0201f11141g19/13f11ffff",
  "fff00111f41055ffffffffac8bffffffff0801f0f24g20/80389f88f892fff2ffffaaf2ff26fffffffaff2",
  "3fffffff2ff33fffffff2ff23f2ff26fffffffaffeffffffffbffbbfaffa2g19/eff32f2ff23f0421ff1f0",
  "bff2011ffffffff00f1ffffffff00a1ffffffff0001ff22f3ffffffffafadffffffff2f2fff20f3g20/quadGeo6R00NegZ_c80",
  "3ff1111g124/2401ff0201ff1841ffffffff0011ffffffff2091ffffffff0013ff2267ffffffffaeabg15/",
  "60g21/4305ff0001c474451f1201005f41ffffff0010f3fffffff1ff11ffffff011491401045ffffffaf9c",
  "89ffffff20f8f144f20g19/cfff81f898c9557f5f9fbf9f313f5fffffff113f1fffffff113f1fffffff11f",
  "f1f113f5fffffffbfbf9ffffffff1bf5f11g24/7f3f113f1g121/4f64ff5f4fff4f54ffffffff6ff6fffff",
  "fff4ff4ffffffff4f44ff4f44ffffffffefcfffffffff6f4cff4ff6g20/cf47ff4f4cffaaaaabff8af9g12",
  "/888a99ffffff8abaf9ffffffcfcedd888acfffffffbfbfbbfffffff88a89ccg22/c88b99f88a89f63223f",
  "f2f7ffa7263fffffff222f3fffffff222b3ffffffff2233f262e7ffffffffaebbfffffff22a23f2f22g26/",
  "a3223822f25bf2223881041ffffffe4f455g18/910011800045ffffffaf8d89ffffffaf082181f2g20/c88",
  "b89931111f0a421bf8201b2ba63ffffff959191ffffffc4e445ffffff8fc0138290c5ffffffbf9d9bg12/8",
  "0ff0g19/d99311808f010ff0011f46012f32f1ffffff0ff811ffffff0f222fffffff0f08910f0045ffffff",
  "af8c8fffffff2f88412ff22g19/cff3010f0141g120/"]

/-- Packed bitset 64 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask64 : Nat := sunMask% [
  "fa6f0dffff4df91f5ffffffff80f1dfffffffa2f2ffffffff82f1dff0f4dffffffff8f8dfffffff8ff4df8",
  "ff4g20/80f0ffaff0d7777777f666766766fffffff666677g18/676677777777ffffffefeeefffffff6f6e",
  "6766f66g20/e6f67666667g120/1339115ffe45001f41ffffff222a33ffffff002f01ffffff0048110f186",
  "5ffffffaf8c89ffffff24480122fa2g25/000801g120/0020f9ff66ff0012fbffffff3222fbfffffff020f",
  "bffffff00f4fb0240fdffffffbf9df9g12/88fag20/cf23f92004fbg121/0f001fff211f0f051g19/1f115",
  "fffffff2f011f0f055fffffffffcf9fffffff2fa41f0f20g22/301f0f201ffffff1f02010f1051ffffff0f",
  "001fffffff0f2f0fffffff2f2f332f226fffffffaf9fc9ffffff6f4f65fff22g25/0f004f00a2011f82050",
  "09041g18/54e445ffffff008211119155ffffffafafabffffff20880188fa8g19/c883011191f1202f513f",
  "f243203041ffffff300151ffffffbaaeebffffff2000552200f5ffffffbf8ccdffffff201f41g25/803f12",
  "000614f20015f02f16f3263ffffff4f0031ffffff4ff001ffffff4ff0514f0045ffffffff9cc9ffffff6ff",
  "8016ff22g19/cf13014f01018faa9f9f8e9f0f124fffffff0f233fffffffff2f0fffffff0f021g13/af8ea",
  "g13/2ff22g21/030f0f020f02ff251f03f1f0554fffffff00fff1ffffff212101ffffff000111200155fff",
  "fffbf9d99ffffff2009f120f70g25/0101010023091f0309001149ffffff00013bfffffff13119ffffff10",
  "011911115dffffffaf8d8bffffff3009290ff30g19/c80ff900f109f4ff45ff0201f11141g19/13f11ffff",
  "fff00111f01055ffffffffac8bffffffff0801f0f24g20/80301f88f892fff2fbffaaf2ff26fffffff2ff2",
  "3fffffff2ff33fffffff2ff23f2ff26fffffffaffeffffffffbffbbf2ff22g19/eff32f2ff23f0021ff1f0",
  "3ff2011ffffffff00f1ffffffff0021ffffffff0001ff22f3ffffffffafadffffffff2f2fff20f3g20/quadGeo6R00NegZ_c80",
  "3ff1111g124/2401ff0201ff1041ffffffff0011ffffffff2011ffffffff0013ff2267ffffffffaeabg15/",
  "60g21/4305ff00014474451f1201005f41ffffff0010f3fffffff1ff11ffffff011411001045ffffffaf9c",
  "89ffffff20f8f104f20g19/cfff01f898c9557f5f9fbf9f313f5fffffff113f1fffffff113f1fffffff11f",
  "f1f113f5fffffffbfbf9ffffffff13f5f11g24/7f3f113f1g121/4f64ff5f4fff4f54ffffffff6ff6fffff",
  "fff4f74ffffffff4f44ff4f44ffffffffefcfffffffff6f4cff4ff6g20/cf47ff4f44ffaaaaabff8af9g12",
  "/888a99ffffff8abaf9ffffffcfcedd888acfffffffbfbfbbfffffff88a89ccg22/c88b99f88a89f23223f",
  "f2f7ff27263fffffff222f3fffffff22233ffffffff2233f26267ffffffffaebbfffffff22a23f2f22g26/",
  "23223822f25bf2223801041ffffffe4f455g18/910011800045ffffffaf8d89ffffffaf082181f2g20/c88",
  "b89931111f0a421bf8201b2b263ffffff919111ffffffc4e445ffffff8fc013829045ffffffbf9d9bg12/8",
  "0ff0g19/d99311808f010ff0011f46012f32f1ffffff0ff011ffffff0f222fffffff0f00110f0045ffffff",
  "af8c8fffffff2f08412ff22g19/cff3010f0141g120/"]

/-- Packed bitset 65 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask65 : Nat := sunMask% [
  "g10/4fffff7g23/6g11/5fffdfdg11/eg47/cg10/66f7ff66g31/6ff777g12/efeeefffffff6ffee776f66",
  "g21/efef77f777g120/5ffdff5ffe5f5fdf5g19/5cff5fffffff5fcddfdfdcg10/eg10/efe7ffefe7g26/d",
  "fddg487/dfce5feffe7g19/dfef4fffffffefeff7effeefffffffefdfcg16/e6g25/efec6f7fe6ff7ffe4f",
  "cfdf67g30/cfc777dfddg20/6ffe67fffecg19/efcfcf7ffdf76fffff7fff4fffffdg37/eg15/cfffffffe",
  "6fff7g30/64ffff6ff6ff5ff6ff7ff77g19/5ff44fffffff4fff5fcffcg11/ddg10/e7f6fff6g19/dfffdf",
  "6fff4ffffeffffcedfffdecg21/efcfffffffffcf5g15/eeeg17/6g21/cfcfffffdf4fffff5g30/dg10/5f",
  "fff7ffeg21/66fff764g28/efeffffff7ff5ff7ffcfffdg20/df5dg13/dffddfffffffeffdg14/6ff7dg19",
  "/cdffffe4f5dg10/75ffffd6g23/57ffffffffe557fffcdg10/ccg10/e6ffff64g27/efcf6g11/6ff66g22",
  "/77fffffffefffffeffeefffffffeffeg17/e6g19/efffef6ff67f6fe7ffdfcfff7ff7g32/cfe7ffeeg28/",
  "64f7g20/ddcfff75f7g242/cff4ff5ff64g29/dfffffff4ff5f7effeffffffffeffccg13/4ff64g19/cfff",
  "cffffccg247/7fefff4ff4g20/5g11/4fe5ffdffdffffffffefefffffffff6ffeg34/ecg251/6ffcffcf7g",
  "30/dff5f7ccfcffffffffeffdg13/7c5f6g20/cdfffff7f5f7ffecffffcefffffeeg19/dfecefffffffcfc",
  "ddfffdccg11/dg13/cfffcg19/dfdfdfffffffdffeffdfc64f7ff6g20/5fe66fffffff5fcdffffcccfffff",
  "ffffcccg43/7fe54g121/"]

/-- Packed bitset 66 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask66 : Nat := sunMask% [
  "g129/66ffff66g34/777g12/effeeg12/7g28/ef7ff77g121/7fffff7fff7fffff7g23/7g568/effeffe7g",
  "23/7g12/7g12/eg47/effe7f7ff6ff7ffe6fefff77g33/77g25/7ffff7g26/efff7g15/eg59/effffffff7",
  "fff7g31/6g127/eg64/eeeg39/efefffffff6fffff7g46/7g24/77fff7g30/efeffffff7ff7fffffeg26/7",
  "g26/eg41/efffffe6f7g244/efffffeg42/7g58/effff7f7g248/7fff6g42/7g16/eg41/efffffeg253/ef",
  "f6g35/7g26/7g37/eeg364/effffffefffffeg22/eeg90/7ffff7g23/77g73/7fff7g121/"]

/-- Packed bitset 67 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask67 : Nat := sunMask% [
  "g129/66f7ff66g52/eefffffff7ffff7fffeeg25/7ff77g121/dffdff5fff7fffffdg19/7g13/ddg30/7g3",
  "4/ddg489/defffffe7g21/ef7fffffffffeg19/cg16/eeg27/ec6fffffff7fff6fefff67g32/eg27/7fff6",
  "7g26/dfdg23/dg53/effffffff6fff7g31/6g244/efffff5g71/66fff7eeg28/efeg19/dg22/7g26/effdg",
  "14/eg23/efffffe6f5dg241/efefffdfdg41/e7g32/eeg24/dfff7ff7g293/5g17/ccg13/dffecg28/ccg6",
  "10/6ffeffcf7g33/5g14/eg17/cffeg20/cffffff7f5ffffeffffffefffffeg34/cdg32/eg71/7ff77ffff",
  "fffffddg62/7fff5g121/"]

/-- Packed bitset 68 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask68 : Nat := sunMask% [
  "g360/dffdff5fff7fffdg21/7g11/5fdg31/7fffff7g520/efffffeg37/7fffeeg28/eeg33/efff7fff6fe",
  "fdff7g36/dfdg21/7fff67ffffcg41/eg68/efff7g36/effeff5ff7g29/67fffffff5fffffcffcg11/dg11",
  "/eff6fffeg23/dg127/cfffff5g41/5ffff7ffeg21/6efff76g92/dffffffffeffdg17/7g20/ddg19/77ff",
  "ffdg24/7g16/ddg10/cg65/6g41/eg11/eg17/eeg39/dg39/dfffffeg29/6g23/dddg249/dffcffdffeeg3",
  "7/5ffff7g15/cg14/5ffe4g277/7ffffffff6g20/7g11/dg29/7ffeg287/6fffffdf7g35/7effcffffffff",
  "eg17/cff6g20/dg13/effffffefffffeg32/dfffffffdcg50/dfdfffffffffdffeffdffefffffeg20/7fe6",
  "6fffffffdfdfffffcfcfffffffffccg170/"]

/-- Packed bitset 69 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask69 : Nat := sunMask% [
  "fffffdfffffdg26/bg11/bffdg14/bffdg13/dg274/9bbdffffffffbf9g21/bg11/dfdfbf9f9dg10/ddg18",
  "/bg521/b9bffffbg18/9g15/bbg12/bffffbg16/bg151/b9fff9bffffbfffff9g36/bbg10/bg11/bffffbg",
  "38/bffbdf9g30/dbfffffffdfffffdf9dg11/dfbg11/bg24/df9fbbffffffffbfffff9g29/bfbfffffffff",
  "9fbg15/9g19/bg21/9fbfffffffdffffddffffdg36/dfdffdffdg11/dffdg13/dg35/9g46/dfffff9ffdff",
  "ffffffbffdg38/d9g20/bbfffdfbg22/bg16/dg11/dfbg48/bg11/bg39/bfbg11/bg21/bg31/bdbfffbf9f",
  "ffbf9g21/dg11/dfffffbg11/bg18/dg22/d99g131/bdf9g50/bg14/bg41/dffffffdffdfdffbfbdbffff9",
  "g30/dfbff9ffbfffffffffbfbdf9ffffffbfffffdfffbg19/dfffb9g366/bbbffbg30/9g11/dfdffd9f9ff",
  "fffffffbfbffbffffffffbfbbg278/bdf9ffdffdbfbffbg18/dffdffffffffdfffff9f9dg11/dfbg36/df9",
  "ff9ffffff9ffdfbdfdfffffbffbg18/bfffbfffffffdfdfbfff9dffffffffbffdffffffffbfbffbffffbg1",
  "51/"]

/-- Packed bitset 70 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask70 : Nat := sunMask% [
  "fffffdfffffdg26/bg11/bffdg14/bffdg288/bfbdg10/9g21/bg11/dfdfffdfddg553/9g24/9g29/bffff",
  "bg169/9fffdfffffbfffff9g108/dg41/dfffffdffdg11/dg38/dg19/dg41/dfbg57/dfbfffffffdffffdf",
  "ffffdg36/dffffdg17/dg49/9g52/dffdffffffffbffdg38/dbg25/dg41/dg11/dfbg48/bg11/bg39/bg13",
  "/bg53/bfbfffbf9fffbfdg94/b9g132/dg109/dfffffffffdfdfffffdbffff9g35/bg12/bffdg43/9g728/",
  "bdfdffdffdbfbffbg18/dffdffffffffdffffffffdg11/dfbg36/df9ff9ffffffbfffffdfdfffffbffbg18",
  "/bg11/dfdfbfffdfffffffffbffdg170/"]

/-- Packed bitset 71 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask71 : Nat := sunMask% [
  "g50/bffdg306/bg47/dfffff9ffdg11/dg541/9g24/dg15/bbg12/bg173/bbfffffffffbfffff9g36/bg11",
  "/bg11/bffffbg75/dg14/dffdg11/dg58/dg41/dg80/dg36/dffffdg114/dfffff9ffdffffffffbffdg38/",
  "dbg25/dfbg39/dg11/dg50/bg51/bfbg11/bg55/bfffff9fffffdg33/dg59/db9g131/bg110/dg486/bbbg",
  "47/dfffbg11/bg13/bfbg285/dffdbffffbg18/dffdffffffffdfffff9ffdg11/dg40/dff9ffffffbfffff",
  "dfdfffffbffbg30/dfdfbg13/bffdg10/bffbg156/"]

/-- Packed bitset 72 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask72 : Nat := sunMask% [
  "g11/dg41/dg306/9bbdffffffffbf9g33/dfdfbg35/bg521/bbg24/dg15/bbg12/bffffbg16/bg152/9fff",
  "bfffffbfffff9g108/dg32/dg14/dffdg11/dg38/dg131/dfffffdffffdg36/dffffdg31/dg35/9g52/dff",
  "dffffffffbffdg38/d9g20/bffffdg41/dg11/dg50/bg11/bg39/bg13/bg53/bfbfffbf9fffbf9g33/dg17",
  "/bg18/dg22/d99g132/dg109/dfffffffffdffffffbdg38/bff9g12/bffdfbg16/bg753/bffbffffffbfbf",
  "fbg30/dfffffffddg11/dfbg36/df9ff9ffffff9ffdfbdfffffffbffbg30/dfdfbfffddffffffffbffdg18",
  "/bg151/"]

/-- Packed bitset 73 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask73 : Nat := sunMask% [
  "g11/dg41/dg306/bbbg11/bg33/dfdfbg557/bbbffffbg18/dg15/bbg12/bg173/bbfffbfffffbfffff9g3",
  "6/bbg10/bg92/dg14/dfdg12/dg38/dfdg140/dg36/dffffdg114/dfffff9g11/bffdg38/d9g20/bffffdg",
  "53/dg50/bg51/bfbg11/bg53/bfbfffbf9fffbf9g33/dfffffbg53/d99g131/bffbg107/dg486/bbbffbg4",
  "4/dffdbf9fffffffffbg298/bffffffbffffbg18/dffdffffffffdfffff9g14/dg38/dffff9ffffffbffff",
  "bdfdfffffbg33/dfdfbfff9fffffffffbffdg170/"]

/-- Packed bitset 74 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask74 : Nat := sunMask% [
  "g14/dg345/dffddf5fffffffdg21/7g11/5d5g28/7ff7g31/775d5g121/ccecfffffeffecdefffffffffee",
  "efffffffffeeeg11/effcfcdg10/ddg14/ccfeg20/efffffecccg125/efffffefffffcf7g19/7fff7fffff",
  "ffefefffff477fffffffffefffffffff7ff7ff5ff7g26/4f66fffffffff567fff74f7ffffffdffedffffff",
  "f7feg15/7ff66g11/cfffffff7fff67fff66g25/7f444fffffff7fffffefdg33/efefffdfdf7fffffffeff",
  "fefffffff7fff6fcfffcg23/dfffdffffcefdffffffffcfefffffffffdffdffffffffeeg17/ecf7fffffff",
  "feeeffffffff67ff7g25/dfffff46fffcffccfdfdfffeffeg23/effffffffcfffffcffcg10/dddg10/effe",
  "fffeg19/efdfcfffcfcg121/ceffff5ffffff45fffffffffccg11/7g10/44cff7fceff7ffffffffdffffff",
  "fff66fff766g28/efcffffcg11/4fdffffffffeg12/7f7g14/7ff5dfffffffeffdeg11/ef6ff7g20/edfff",
  "fe4f5cfffffffff577fff75g21/7g17/dd55fffffffffeeg15/dfeg21/dffdfffcfcfffffeg10/6g53/eg1",
  "7/eeg23/effff77fffffff7fdg15/ccg22/ccd7ff6ef7g20/6fffff6g23/dddfff7dd7g130/767g16/eg11",
  "/7g10/6efffff77fffffffffeeeg16/e6g23/efff7fffdcfccg43/7556f77ff667ffffffffdccg13/54fe4",
  "g26/cdccg489/7f7ffe7ff7fffffffffefffffffffeg12/7ff7fef7e7g20/7ee7fff6g28/766fdfffffff7",
  "6ffff55f7ffffffeefedg22/6f7ced4e7ffffffefdfcg13/eff6g20/cfdfcfff55dffceffffffefffefeff",
  "ffffffdfdg21/dfcefffedcg10/dg15/eeg22/dddfffffffffcffcdf5ff6g18/dfffffff7fe6ffffffff4f",
  "4ef74fc457ffffffefccg38/cfffdf6f4f5g121/"]

/-- Packed bitset 75 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask75 : Nat := sunMask% [
  "g14/dg345/dffdff5fffffffdg21/7g13/dg63/7ffd5g364/efffffefffffcf7g23/7fffffffffefffff47",
  "7g22/7fffff7g26/ef76fffffffffdefffffeg11/edfffffffffeg18/eeg23/e7fffeeg27/ecefffffff7f",
  "ffffefdg35/efffdfdg21/7fff6g29/dfffdg82/efff7g31/eg244/efffff5fffffffdfffffffffceg29/e",
  "eff7g18/6efff76eg28/efcg27/eg29/7ff5dg23/ef6ff7g20/efffffeef5cg249/dg15/ceg24/d7ff6ef7",
  "g20/6fffff6g23/dfdfff7fd7g292/d6ff7ff667g24/5efe4g26/edccg491/7g16/efffffffffeg17/ef7e",
  "g22/eeffffeg29/66fdffffffff6ffffd5f7ffffffeefedg22/6ffded4eg25/eff6g20/cfdfcfffd5dfffe",
  "ffffffeg14/dg25/ceffffddg26/eg23/dfdfffffffffeffefffffeg18/dfffffff7fe6g10/ceff6fcc57g",
  "48/efffdf6fcf5g121/"]

/-- Packed bitset 76 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask76 : Nat := sunMask% [
  "g360/dffddf5fffffffdg21/7g11/5fdg63/7ffddg489/5effff7ef7g20/eg18/eeg11/cg16/eeg28/ceff",
  "fffff7fffffeg35/efefffdfdfffffffffefffefffffff7fffefdfffcg23/dffffffffeg68/effffffffeg",
  "35/cffffeffcffdfffffeffeg23/effffffffcfffffcffcg11/ddg10/effefffeg23/dfffffcg121/cefff",
  "f5fffffff7g33/5ffff7ffeg11/dfffffffff6efff76g29/effffffcg52/7ffddfffffffeffdg14/6ff7g2",
  "1/dfffffdf5dg10/7ffff75g41/5dg10/eg48/dfffffeg10/6g53/eg17/eeg28/7g10/dg39/cfffff6ff7g",
  "20/6fffff6g23/dddfff7df7g242/dffccg43/7ffff77g14/ccg16/ecg28/ccg610/6fffffdf7g48/eg17/",
  "eff6g20/dffffffff5ffffeffffffefffffeg32/dfffffffdcg50/dfdfffffffffcffcdfdff6g26/7fe6ff",
  "ffffff5fcfffffccdfffffffefccg38/dfffdf6fffdg121/"]

/-- Packed bitset 77 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask77 : Nat := sunMask% [
  "g360/dffdff5g29/7g11/5dg64/7ffddg122/cecfffffeffecg23/eeeg11/eg62/ececg125/efffffeffff",
  "fff7g23/7fffffffffefffff6f7g57/7g11/eg17/edfffffffffeg18/eeg23/e7g32/ecffffffff7g41/ef",
  "efffdg27/efdfffdg23/dg20/cg11/dg11/eg41/eg35/cg244/eeffff5g17/ccg22/4cfff7fcfff7g18/ee",
  "fff7g30/efeffffcg11/cg10/eg29/7fffdg23/ef7ff7g20/edffffecf5dg247/7g17/ccg22/ccf7ff6ef7",
  "g20/eg29/ddffff7df7g243/cfccg43/7dfef7fffee7g24/7dffdg26/cfccg494/eg13/eg27/ef7eg22/ee",
  "g34/6eg10/6fffffff7fffffffefedg58/7g29/5dg121/cffcdf5ff6g18/dfffffff7fe6ffffffff4ffff7",
  "g54/cfffdf6fefdg121/"]

/-- Packed bitset 78 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask78 : Nat := sunMask% [
  "g360/dffdff5g29/7g11/5dg64/7ffddg122/cecffffffffefdefffffffffeeeg10/eg15/cfcdg27/cfeg2",
  "6/ecfcg125/eg11/cf7g23/7g75/7g10/57fffff6g11/edfffffff7feg15/7ff6eg19/7ffff7fff6eg28/c",
  "dg49/efefffdfdg21/7fffffdfffcg23/dffffffffcg13/eg41/dg21/eg35/cfffffffcffdfffffeffeg23",
  "/effffffffefffffdffcg26/efffeg23/dfffffcg121/ceffff5g17/ccg22/4ccff7g24/6efff7g37/cg22",
  "/eg29/7fffdg25/6ff7g21/dffffecf5dfffffffff57fffff5g40/d5dg59/dg16/7g101/7g10/dg15/ccg2",
  "2/ccffff6ff7g20/6g29/dddfff7df7g172/effffff7g63/cfccg43/7ddff7ffffeg28/ecg26/cfccg508/",
  "eg29/7eg22/efffff6g29/6eg10/7fffffdf7ffffffeefeg56/eff6g29/5g122/cffcdffff7g18/dffffff",
  "f7ff6ffffffff4ffff7cffcdg49/dfffdf6fffdg121/"]

/-- Packed bitset 79 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask79 : Nat := sunMask% [
  "g11/dg41/dg31/bg274/dffddg31/7dg10/5ddg27/7f7g33/7ffddg121/ccacffffffffef9efbg20/eg10/",
  "efffbcfcg14/bg12/c8feg22/bffbecfdg250/57bfff76f3g18/5f6fffffffffbffff37ff6efffffffbfff",
  "fbg15/6ag25/7ff4cfdfefcfffffffeg35/efefffdfdfffffffffeg11/7fffefdfffeg19/dfdfddfffffda",
  "8bffffff7f3ef36f1g36/ab9eg11/effffffffeeffeg31/ecffffefbcff5f17ffeffefbg18/dff4f5fffff",
  "f6ffff54ff6cg10/cfbfffffffffef76ffeeg21/97d16fffcdg120/ceffff5ffff5ff7g22/dfffdffffff4",
  "ccff5ffeg11/dfffffffff6efff76dg34/88ffdffff7bg37/5effff9dffdfffffffaffdffffffff7fffff2",
  "ff7bg19/d9g18/17bfff15g21/d7g16/d97dfffffffffeeg48/dfafffefffffffaff6g50/bffeg14/effee",
  "g23/bffff7ffbfbfffbf9fff3f97g20/dce7ffffffff8cbfff2ff7ffffffffbg11/6fffff29g22/d997ff7",
  "df7g125/dfffffff5fffdf1g32/eff7ffffeg10/efbg41/5ffffffccfccg43/0d9ff16fbfefffffffafdcf",
  "bg15/e8g26/cfccddfffdf9g41/1g35/9g33/dg278/eg10/efffffbfbfefffffffbffffbfffffffeffeffe",
  "g23/bfffbffffeg121/9bffffbff7f3fffdf3g37/bf6ffffffffaffdfbffffffeffef78ff6g25/bfff5fff",
  "9bdffffffffbfbffbg30/9fffff9b9g12/dfbg13/bg22/d9bff9ffffff8ffccfdffff7affeg20/7ff6ffff",
  "ffff8ffffbfffecfffffffaffcg14/affeag19/dfff9f6ffdcg121/"]

/-- Packed bitset 80 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask80 : Nat := sunMask% [
  "g53/dg306/dffdg32/7dg10/5fdg27/7f7g527/77ffff77f7g18/5f7g14/77ff7g29/7g32/dg53/dfdg21/",
  "7fffffdg25/dffdfffffffdg121/dff5ff7g26/dff5fdffffff7ffffd5ff7g11/dg14/7g28/dg126/dffff",
  "f5fffffff7g22/dfffdffffff5fdff5g14/dfffffffff7ffff77g35/ddfffffff7g44/dg14/dg17/7g20/d",
  "dg19/7ffff75g22/7g18/7g77/7g112/dfff7fd7g32/dfffff7ff7g20/7fffff7dg22/dddg146/7g102/df",
  "fdg44/7ffff5g15/dg659/7fffffdf7g51/dg14/dff7g33/dg54/dg51/ddfffdffffffdffdffdg29/7ff7f",
  "fffffffdg20/dg38/dg131/"]

/-- Packed bitset 81 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask81 : Nat := sunMask% [
  "g11/dg41/dg343/dg10/5fdg27/7g178/bg35/bdfdg56/bg263/bg18/dg11/bffffbg12/bg184/3fffff1g",
  "36/bbg70/7f37g26/dffdffffffff7ffff75ff7g11/dg13/7g26/97f3g132/7ffff5ff7g22/dfffdffffff",
  "7ddff5g14/dfffffffff7ffff7g45/7g38/dfffff9g11/bffdffffffff7g29/dg19/97bfff17g21/d7g16/",
  "d97g74/bff7g50/bg59/bf9fffbf97g20/ddg10/ddffff3ff7ffffffffbg41/d997g139/5fffff1g95/5g5",
  "4/1fbff1ffbg12/dg464/bfbfffffffffbg42/bfffbg135/7f7fffdf7g39/7g11/dg13/7g48/bfbffbg30/",
  "9fffff9b9g12/dg38/d9bff9g42/7ff7ffffffff9g17/bffdg38/dfffbg127/"]

/-- Packed bitset 82 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask82 : Nat := sunMask% [
  "g53/dg306/dffddg43/5ddg63/7ffddg121/ddfdg50/dfdg27/dg30/dfdg250/57ffff77g20/5f7g15/7g3",
  "2/7g29/ddg55/dfdg21/7fffffdg27/ddfffffffdfffffff7fffff7g99/dfffffffdffdg29/dffdfdg11/d",
  "dfffdg10/dg42/ddffffddg120/dfffff5fffffff7g22/dfffdffffff5ddff5g14/dfffffffff7ffff7g37",
  "/dg56/dg10/dg14/7ff7g21/dg18/57ffff57g21/d7g17/dfdg59/dg16/7g101/7g10/dfff7g23/ddg10/d",
  "dffff7g23/7fffff7g23/dddfff7df7g243/dfddg43/7fdff5g15/dg18/dg631/dffffffff7fffffdf7g69",
  "/7g29/5fffdg52/dfdg51/dffffdffffffdffddg31/7ff7ffffffffdfffffffffdg10/dg38/dfffdf7ffdd",
  "g121/"]

/-- Packed bitset 83 in the quad geo6r00neg z certificate. -/
noncomputable def certificateQuadGeo6R00NegZMask83 : Nat := sunMask% [
  "g53/dg599/bdfdg14/bg12/dg28/bg263/bg18/dg11/bffffbg12/bffffbg16/bg85/dfdg21/7fffffdg23",
  "/dfdffdg15/7ffff37f1g36/bb9g69/7ff7fffffffbg18/dff5f5ffffff7ffff55g14/dfbg12/7g26/7f1g",
  "132/7fffffff7g22/dfffdffffff7ddff5g14/dfffffffff7ffff7g45/7g44/bg11/bffdg14/7ff7g40/97",
  "bfff17g21/d7g17/9g78/7g110/bfdfff3f9g21/ddg10/9dbfff3g11/bg11/7g29/d997g145/3g53/bg41/",
  "7g54/3f9ff1g15/dg56/9g77/dg329/bfbfffffffffbffffbg37/bfffbg135/7fffffdf7g51/dg14/dff7g",
  "44/bffffbg36/9bg13/dfbg36/dbg46/7ff7ffffffff9g17/bffdg18/bg19/dfffbg127/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R00NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R00NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R00NegZMask2
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R00NegZMask3
private noncomputable def m5 : Nat := certificateQuadGeo6R00NegZMask4
private noncomputable def m6 : Nat := certificateQuadGeo6R00NegZMask5
private noncomputable def m7 : Nat := certificateQuadGeo6R00NegZMask6
private noncomputable def m8 : Nat := certificateQuadGeo6R00NegZMask7
private noncomputable def m9 : Nat := certificateQuadGeo6R00NegZMask8
private noncomputable def m10 : Nat := certificateQuadGeo6R00NegZMask9
private noncomputable def m11 : Nat := certificateQuadGeo6R00NegZMask10
private noncomputable def m12 : Nat := certificateQuadGeo6R00NegZMask11
private noncomputable def m13 : Nat := certificateQuadGeo6R00NegZMask12
private noncomputable def m14 : Nat := certificateQuadGeo6R00NegZMask13
private noncomputable def m15 : Nat := certificateQuadGeo6R00NegZMask14
private noncomputable def m16 : Nat := certificateQuadGeo6R00NegZMask15
private noncomputable def m17 : Nat := certificateQuadGeo6R00NegZMask16
private noncomputable def m18 : Nat := certificateQuadGeo6R00NegZMask17
private noncomputable def m19 : Nat := certificateQuadGeo6R00NegZMask18
private noncomputable def m20 : Nat := certificateQuadGeo6R00NegZMask19
private noncomputable def m21 : Nat := certificateQuadGeo6R00NegZMask20
private noncomputable def m22 : Nat := certificateQuadGeo6R00NegZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo6R00NegZMask22
private noncomputable def m23 : Nat := certificateQuadGeo6R00NegZMask23
private noncomputable def m24 : Nat := certificateQuadGeo6R00NegZMask24
private noncomputable def m25 : Nat := certificateQuadGeo6R00NegZMask25
private noncomputable def m26 : Nat := certificateQuadGeo6R00NegZMask26
private noncomputable def m27 : Nat := certificateQuadGeo6R00NegZMask27
private noncomputable def m28 : Nat := certificateQuadGeo6R00NegZMask28
private noncomputable def m29 : Nat := certificateQuadGeo6R00NegZMask29
private noncomputable def m30 : Nat := certificateQuadGeo6R00NegZMask30
private noncomputable def m31 : Nat := certificateQuadGeo6R00NegZMask31
private noncomputable def m32 : Nat := certificateQuadGeo6R00NegZMask32
private noncomputable def m33 : Nat := certificateQuadGeo6R00NegZMask33
private noncomputable def m34 : Nat := certificateQuadGeo6R00NegZMask34
private noncomputable def m35 : Nat := certificateQuadGeo6R00NegZMask35
private noncomputable def m36 : Nat := certificateQuadGeo6R00NegZMask36
private noncomputable def m37 : Nat := (sunMask% ["g3600/"])
private noncomputable def m38 : Nat := certificateQuadGeo6R00NegZMask37
private noncomputable def m39 : Nat := certificateQuadGeo6R00NegZMask38
private noncomputable def m40 : Nat := certificateQuadGeo6R00NegZMask39
private noncomputable def m41 : Nat := certificateQuadGeo6R00NegZMask40
private noncomputable def m42 : Nat := certificateQuadGeo6R00NegZMask41
private noncomputable def m43 : Nat := certificateQuadGeo6R00NegZMask42
private noncomputable def m43c0 : Nat := certificateQuadGeo6R00NegZMask43
private noncomputable def m44 : Nat := certificateQuadGeo6R00NegZMask44
private noncomputable def m45 : Nat := certificateQuadGeo6R00NegZMask45
private noncomputable def m46 : Nat := certificateQuadGeo6R00NegZMask46
private noncomputable def m47 : Nat := certificateQuadGeo6R00NegZMask47
private noncomputable def m48 : Nat := certificateQuadGeo6R00NegZMask48
private noncomputable def m49 : Nat := certificateQuadGeo6R00NegZMask49
private noncomputable def m50 : Nat := certificateQuadGeo6R00NegZMask50
private noncomputable def m51 : Nat := certificateQuadGeo6R00NegZMask51
private noncomputable def m52 : Nat := certificateQuadGeo6R00NegZMask52
private noncomputable def m53 : Nat := certificateQuadGeo6R00NegZMask53
private noncomputable def m54 : Nat := certificateQuadGeo6R00NegZMask54
private noncomputable def m55 : Nat := certificateQuadGeo6R00NegZMask55
private noncomputable def m56 : Nat := certificateQuadGeo6R00NegZMask56
private noncomputable def m57 : Nat := (sunMask% ["g3600/"])
private noncomputable def m58 : Nat := certificateQuadGeo6R00NegZMask57
private noncomputable def m59 : Nat := certificateQuadGeo6R00NegZMask58
private noncomputable def m60 : Nat := certificateQuadGeo6R00NegZMask59
private noncomputable def m61 : Nat := certificateQuadGeo6R00NegZMask60
private noncomputable def m62 : Nat := certificateQuadGeo6R00NegZMask61
private noncomputable def m63 : Nat := certificateQuadGeo6R00NegZMask62
private noncomputable def m64 : Nat := certificateQuadGeo6R00NegZMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo6R00NegZMask64
private noncomputable def m65 : Nat := certificateQuadGeo6R00NegZMask65
private noncomputable def m66 : Nat := certificateQuadGeo6R00NegZMask66
private noncomputable def m67 : Nat := (sunMask% ["g3600/"])
private noncomputable def m68 : Nat := certificateQuadGeo6R00NegZMask67
private noncomputable def m69 : Nat := certificateQuadGeo6R00NegZMask68
private noncomputable def m70 : Nat := certificateQuadGeo6R00NegZMask69
private noncomputable def m71 : Nat := certificateQuadGeo6R00NegZMask70
private noncomputable def m72 : Nat := certificateQuadGeo6R00NegZMask71
private noncomputable def m73 : Nat := certificateQuadGeo6R00NegZMask72
private noncomputable def m74 : Nat := certificateQuadGeo6R00NegZMask73
private noncomputable def m75 : Nat := certificateQuadGeo6R00NegZMask74
private noncomputable def m76 : Nat := certificateQuadGeo6R00NegZMask75
private noncomputable def m77 : Nat := certificateQuadGeo6R00NegZMask76
private noncomputable def m78 : Nat := certificateQuadGeo6R00NegZMask77
private noncomputable def m79 : Nat := certificateQuadGeo6R00NegZMask78
private noncomputable def m80 : Nat := certificateQuadGeo6R00NegZMask79
private noncomputable def m81 : Nat := certificateQuadGeo6R00NegZMask80
private noncomputable def m82 : Nat := certificateQuadGeo6R00NegZMask81
private noncomputable def m83 : Nat := certificateQuadGeo6R00NegZMask82
private noncomputable def m84 : Nat := certificateQuadGeo6R00NegZMask83

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [37170, 82030, 37188, 52517, 50201, 27458, 27439, 37828, 37268, 9146, 49462, 22367, 78, 37303,
    29841, 48151, 49492, 22563, 100654, 27691, 9324, 75591, 50858, 22915, 38289, 109564, 75792,
    22488, 104166, 50778, 75633, 52559, 9521, 307, 37262, 34750, 48313, 152861, 9717, 50825,
    131349, 34439, 31209, 111065, 88385, 31174, 37873, 48233, 50865, 41071, 9702, 50254, 197610,
    37233, 197629, 35644, 197644, 111073, 31377, 31675, 35682, 64594, 86927, 48286, 23252, 37623,
    197654, 83436, 49885, 114110, 109753, 10576, 197670, 104295, 51078, 1456, 50292, 23937, 50426,
    197687, 34454, 10010, 30163, 28750, 48371, 10727, 98530, 1497, 37967, 83360, 10899, 51659,
    1647, 51682, 109726, 51667, 48391, 28146, 32170, 34265, 41240, 85902, 10154, 51701, 51108,
    27736, 51320, 48685, 197700, 28298, 48568, 104984, 99971, 197713, 88991, 43114, 109838, 29059,
    109951, 197728, 42297, 114253, 49948, 43232, 53387, 42344, 197758, 112178, 12426, 38030,
    51889, 11135, 48500, 35720, 49612, 11555, 197768, 30267, 12006, 197789, 197806, 111167,
    104604, 51201, 92636, 34959, 81249, 30373, 11213, 197819, 197824, 48653, 29009, 48426, 32255,
    197844, 152915, 197860, 83696, 105026, 111170, 197883, 143209, 115244, 39502, 110107, 36357,
    106133, 4566, 51990, 144791, 112699, 48727, 52616, 197899, 106219, 57454, 138879, 83923,
    50478, 119212, 41803, 52837, 14731, 37455, 119248, 51409, 42058, 197915, 197929, 197944,
    28933, 195301, 49927, 40440, 197960, 103865, 30253, 51811, 197983, 32286, 15209, 14259, 15291,
    36239, 14301, 197990, 81399, 34918, 99775, 43798, 51923, 39451, 37635, 51974, 13450, 110127,
    67746, 106157, 57425, 37408, 48764, 94199, 49710, 112749, 198013, 25680, 51542, 119226,
    101338, 51559, 48588, 36400, 57508, 114645, 4081, 198030, 115353, 43617, 42762, 106536,
    106547, 52095, 198038, 33783, 24720, 198054, 87645, 38090, 38111, 111358, 29248, 198066,
    29305, 24824, 115417, 24865, 35011, 165061, 198086, 110341, 198111, 198118, 198138, 48973,
    65838, 198153, 137526, 156567, 198168, 57983, 25442, 198178, 183889, 119149, 181704, 128224,
    13205, 14309, 101662, 39398, 198199, 198214, 66707, 85462, 42460, 110063, 198227, 198252,
    106115, 198262, 42505, 66129, 110145, 54464, 198284, 156227, 198301, 78467, 132120, 198305,
    43606, 138961, 24717, 106512, 52068, 198324, 52125, 82679, 36460, 152260, 38112, 34411, 50022,
    106698, 48913, 3101, 118955, 99026, 100093, 12912, 52628, 30315, 198341, 198367, 110444,
    156943, 110462, 198369, 198386, 111224, 69467, 198403, 198422, 32691, 37770, 198442, 49030,
    198457, 198476, 198485, 69877, 85745, 148767, 198502, 198526, 198535, 198553, 198560, 198587,
    119397, 198607, 167272, 198608, 174193, 198639, 198653, 198661, 198679, 198688, 198705,
    198730, 110703, 99187, 36643, 49122, 198746, 44639, 198753, 94762, 198779, 116996, 198794,
    198803, 52298, 32836, 198824, 198842, 18596, 198863, 198872, 18664, 198881, 124840, 136405,
    18808, 198900, 36819, 198920, 198938, 198957, 198970, 198989, 198994, 199009, 199034, 96575,
    19036, 19127, 199047, 29582, 61257, 199064, 52318, 199077, 199097, 172193, 199108, 26716,
    199128, 199145, 46566, 199163, 199173, 199197, 199203, 52342, 199224, 97468, 199232, 103295,
    199249, 110733, 110742, 199269, 107885, 199284, 110770, 195978, 199298, 199323, 110788,
    199333, 199348, 199372, 199381, 199407, 199411, 199431, 74189, 40065, 199441, 199466, 113411,
    199487, 199488, 108311, 199505, 199528, 199550]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [199559, 199579, 199596, 21089, 74442, 50104, 199600, 199619, 49289, 199644, 199660, 199677,
    74572, 199683, 50120, 49823, 52408, 50554, 199705, 199718, 199743, 199753, 199775, 50131,
    199786, 199802, 21567, 111466, 199809, 199839, 199840, 199868, 199887, 199899, 199908, 199924,
    199948, 47795, 21775, 118819, 199967, 37132, 111023, 199974, 199992, 21830, 200003, 200017,
    172662, 111027, 119514, 200040, 88290, 200061, 200064, 151784, 200081, 117624, 21985, 49392,
    200106, 49855, 200123, 109397, 88338, 109482, 200135, 102187]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [50673, 9072, 29839, 54, 37557, 50706, 31009, 35488, 263, 180, 40839, 287, 75565, 29901, 29882,
    29916, 200144, 50765, 40877, 48268, 9173, 27965, 27920, 410, 22698, 27634, 50232, 75964,
    104196, 27557, 200174, 9453, 29864, 50834, 104182, 50893, 91453, 50897, 51097, 100748, 9643,
    1075, 379, 31271, 200190, 50274, 50401, 35662, 27655, 37201, 41072, 109763, 50216, 49583,
    1192, 48333, 23520, 421, 86331, 30155, 10440, 51023, 51171, 82364, 906, 912, 50334, 10539,
    49561, 35513, 104385, 51288, 1139, 37602, 41365, 10846, 23706, 41265, 64579, 41176, 10406,
    41054, 77194, 30137, 1447, 35827, 109632, 104536, 41254, 789, 936, 37337, 23199, 11222,
    200205, 100804, 50933, 28042, 48451, 23372, 51155, 50950, 37936, 76125, 1622, 725, 31348,
    50317, 51724, 41504, 109930, 51251, 50395, 101606, 42319, 53400, 43429, 106330, 1585, 1126,
    30176, 111132, 104545, 35630, 30071, 2204, 170431, 51186, 200217, 3320, 50350, 12337, 48413,
    3459, 3472, 37918, 13042, 30415, 35765, 30098, 50371, 38800, 11961, 104745, 15264, 200232,
    51917, 33975, 14405, 39437, 51498, 36347, 200246, 4486, 200265, 43396, 51519, 36050, 200273,
    106197, 2897, 52042, 42584, 200294, 3963, 37466, 36124, 28394, 101395, 34858, 109711, 88942,
    50975, 154096, 37352, 77274, 105021, 32239, 51769, 200310, 51435, 28990, 51440, 51243, 42187,
    11836, 43202, 35972, 200327, 14236, 200349, 15177, 25473, 105151, 200362, 111194, 106025,
    105210, 111215, 13281, 37665, 37393, 36286, 77541, 14394, 2760, 51958, 105342, 110077, 4603,
    92389, 39512, 15443, 28315, 52024, 200383, 43578, 48793, 200395, 14816, 42714, 105542, 24111,
    105574, 13706, 105598, 48838, 200402, 200430, 48881, 29271, 50007, 38139, 48630, 200433,
    122806, 85996, 107013, 139312, 110482, 99160, 49766, 44281, 49107, 50485, 200458, 44642,
    200478, 200488, 200506, 200512, 200528, 200555, 46353, 200564, 19043, 200585, 200594, 8282,
    46518, 19259, 37501, 200613, 200630, 107965, 36948, 200646, 35216, 200660, 108231, 200675,
    110859, 102306, 50536, 200689, 111243, 49321, 88827, 110975, 50566, 37114, 200714, 200721,
    47776, 200748, 200755, 40716, 109189, 52702, 49377]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [9062]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [28, 40783, 9103, 22272, 22391, 50691, 27477, 22430, 40859, 49478, 9491, 338, 522, 22438, 23108,
    22836, 9241, 40931, 464, 9201, 50751, 9336, 22798, 22669, 10282, 36138, 22778, 31197, 35549,
    1568, 27859, 35707, 10810, 31695, 41158, 22983, 51398, 33946, 42634, 1387, 22896, 30197,
    10041, 10669, 29992, 29944, 10310, 128084, 36193, 37933, 143308, 12498, 14444, 200771, 13410,
    101762, 52008, 49642, 200785, 83985, 36574, 52283, 36861, 27188, 30857, 50617, 27345]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [88355, 9095, 80195, 50691, 50814, 40859, 98413, 109581, 338, 27697, 104137, 9241, 82109, 75750,
    104152, 52755, 9574, 104250, 50751, 104116, 104105, 82092, 52775, 76821, 38321, 22798, 22836,
    1237, 55773, 111147, 86931, 64234, 109655, 99932, 31533, 10810, 1387, 1396, 23923, 91828,
    104312, 87222, 109801, 104708, 101056, 77445, 105962, 105444, 101762, 106352, 106408, 68188,
    110276, 106614, 86450, 106747, 66386, 110511, 200801, 108821]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [9103, 22317, 22272, 22430, 75750, 9241, 27697, 109581, 9574, 91469, 22778, 9336, 22669, 76821,
    33946, 143308, 50751, 31197, 9620, 52775, 1568, 51298, 86931, 64234, 31533, 41158, 28973,
    200823, 109801, 118350, 24284, 76213, 10041, 173201, 53110, 200844, 87222, 200860, 36216,
    13106, 101762, 200785, 106614, 66386, 50044, 153636, 115910, 32710, 17148, 168726, 110988,
    30857, 50617]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [22317, 29839, 54, 9103, 22272, 80205, 30930, 22391, 27477, 37557, 35488, 31009, 180, 50732,
    9241, 29906, 29901, 48222, 9173, 48180, 9336, 22778, 22798, 27920, 287, 410, 9453, 27634,
    27965, 50834, 23108, 29882, 50751, 29864, 34786, 48247, 34834, 48356, 1192, 48161, 22669,
    117800, 31271, 9643, 35549, 31512, 31533, 31197, 37201, 10860, 10669, 912, 10406, 9476, 1622,
    41158, 63575, 9620, 1019, 30155, 37602, 35827, 906, 89288, 23520, 104276, 37337, 143308,
    30137, 23372, 37936, 48333, 38620, 50317, 36138, 38800, 28258, 33946, 421, 35513, 27859,
    30176, 23706, 10282, 10041, 35845, 31348, 22983, 200874, 87222, 36216, 13106, 35972, 12498,
    43363, 43429, 200892, 111132, 41254, 2643, 30411, 35765, 30098, 25271, 33727, 51460, 43194,
    12476, 2783, 52597, 51519, 36037, 32399, 25650, 15484, 37466, 3001, 48838, 24811, 85504,
    14081, 24261, 28720, 35856, 37352, 32239, 28234, 30391, 3459, 200909, 36193, 37933, 43174,
    24510, 200349, 98720, 200927, 105210, 37665, 200929, 14394, 33975, 14405, 98917, 2760, 4603,
    85686, 38059, 48773, 43578, 48793, 48609, 42714, 105540, 24111, 13706, 200785, 36441, 25791,
    200952, 200970, 43703, 200988, 201006, 201015, 128625, 24996, 30302, 48950, 36557, 36574,
    32710, 201037, 32724, 15990, 49050, 201052, 5218, 44248, 16289, 49107, 52283, 201057, 44586,
    16989, 37780, 46353, 200564, 19053, 19143, 46503, 8282, 46518, 37501, 36861, 201080, 201094,
    36948, 201114, 201121, 37814, 201150, 201161, 200646, 201182, 201197, 200689, 201200, 30823,
    201224, 49321, 201239, 37114, 130927, 201250, 30857, 50617, 47922, 201274, 27345, 201290,
    50191]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [40783, 28, 9162, 22430, 40931, 22375, 263, 49478, 464, 48268, 9491, 22836, 31695, 22438, 9744,
    50256, 50274, 522, 33563, 50232, 40987, 23589, 30197, 41265, 52574, 10700, 29992, 29944, 9201,
    22698, 23246, 48451, 35610, 1447, 1487, 35707, 12078, 2897, 37429, 49642, 106330, 3963, 77194,
    22896, 50334, 49675, 50350, 50457, 50371, 30437, 48557, 50395, 85486, 52580, 42480, 35808,
    36347, 200265, 13410, 51958, 13556, 29177, 14690, 200294, 42634, 50485, 201303, 61440, 19259,
    47487, 50536, 201319, 27188, 47780, 40716, 48138]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22340, 29823, 22430, 9162, 22375, 33563, 464, 22438, 9491, 9574, 9594, 83159, 9744, 31217,
    23589, 35580, 31426, 1075, 30197, 41265, 52574, 10700, 29944, 146866, 9201, 22698, 40987,
    23246, 35610, 1487, 83550, 100795, 29992, 49969, 53110, 11805, 30459, 48557, 35789, 38003,
    147764, 2897, 37429, 13556, 14690, 27749, 27876, 22896, 23475, 37584, 10758, 35707, 12078,
    35914, 13175, 25573, 42480, 35808, 36347, 13410, 201339, 36050, 32444, 28701, 37753, 201347,
    17148, 201303, 36844, 201368, 33064, 19259, 36990, 201319, 47780, 50148]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [29823, 22430, 50706, 263, 34235, 48268, 50232, 109763, 91469, 9574, 91694, 22860, 75565, 31426,
    50893, 50256, 127413, 50274, 1075, 41265, 91453, 86331, 23589, 22698, 48451, 76125, 100795,
    50334, 53110, 38003, 50395, 2897, 37429, 106330, 3963, 379, 28362, 104385, 109632, 51724,
    49675, 50350, 173201, 37918, 50457, 53400, 132403, 85486, 42480, 4486, 37721, 92389, 201387,
    200294, 201397, 201421, 110482, 201347, 116202, 50485, 161413, 17148, 201303, 201432, 201368,
    61440, 19259, 35216, 200660, 110859, 47487, 201441, 47776, 200755, 40716]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [22340, 29823, 9162, 22375, 33563, 31110, 34235, 464, 63190, 50232, 22438, 75565, 91469, 83159,
    9744, 50256, 50274, 35580, 31426, 9574, 1075, 34201, 91453, 91694, 10700, 146866, 11805,
    86331, 35610, 83550, 49969, 53110, 38003, 50395, 67867, 106330, 9201, 27749, 28362, 1396,
    23475, 100795, 35707, 88437, 33898, 1759, 35914, 92225, 85611, 201471, 147764, 13175, 85486,
    201339, 15399, 32444, 13771, 201481, 172843, 106747, 201421, 201497, 37753, 110482, 201347,
    50485, 17148, 201303, 201432, 36844, 201368, 33064, 36990, 110859, 201506]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [50673, 9072, 54, 9095, 29823, 80195, 50706, 35488, 40839, 31009, 27697, 75565, 200144, 201520,
    29916, 91469, 75750, 114055, 109581, 9173, 82092, 27920, 48268, 50751, 29901, 200174, 50893,
    91453, 82109, 100748, 104182, 50256, 50216, 52775, 27965, 10941, 100239, 9574, 109682, 91856,
    201547, 99932, 109763, 1228, 41265, 31533, 129920, 82057, 51288, 100804, 1139, 76232, 10440,
    34303, 48333, 86931, 50334, 10539, 29864, 34790, 86331, 80313, 104385, 28394, 77188, 23372,
    10846, 50274, 51023, 82364, 109655, 63423, 28042, 48451, 49583, 55773, 117881, 50232, 50933,
    101097, 23384, 109632, 76125, 23897, 35630, 64234, 31348, 104276, 51724, 111106, 3459, 3472,
    24431, 109801, 50395, 200246, 43429, 105444, 379, 104238, 56222, 1126, 50975, 37352, 93555,
    118913, 50350, 109924, 201567, 30415, 66585, 200823, 200844, 92239, 11222, 105054, 100335,
    77445, 53400, 105208, 200232, 106102, 51519, 2816, 36369, 101762, 105475, 115266, 114638,
    48793, 106330, 3963, 87315, 201578, 201595, 86450, 66386, 55703, 101395, 34858, 56033, 104545,
    1622, 88942, 104499, 35856, 111251, 34356, 3320, 201600, 32239, 50440, 92808, 201624, 87233,
    85957, 201637, 104708, 109883, 200349, 201658, 15264, 115072, 67664, 138088, 106053, 77541,
    119159, 2760, 200265, 138174, 201675, 43414, 32001, 32018, 92389, 36050, 201692, 39512,
    201387, 201711, 106352, 118350, 119265, 201719, 86375, 89027, 50007, 38139, 32545, 32110,
    183559, 83999, 50044, 153636, 118473, 201736, 93461, 107013, 107064, 201745, 110482, 201772,
    110511, 16178, 201777, 201795, 201812, 49107, 201824, 102303, 50485, 201852, 200506, 201860,
    201885, 152966, 201900, 200564, 201905, 19060, 201931, 201946, 61440, 201965, 19259, 150668,
    201976, 201994, 107965, 107981, 200801, 36948, 202011, 202031, 35216, 200660, 108231, 202034,
    110859, 111426, 202056, 108552, 202073, 202092, 110947, 88827, 200748, 200755, 202099, 109189,
    202119, 52702, 202138, 100564, 202144]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [88355, 29839, 50814, 263, 37557, 49506, 104105, 104137, 104152, 98413, 35662, 104196, 104250,
    10810, 9643, 170011, 35601, 35827, 111132, 51171, 49561, 200217, 338, 37936, 76821, 50401,
    41176, 104312, 170431, 104698, 14405, 37466, 37201, 55714, 23241, 37602, 30176, 111147, 789,
    91828, 98494, 40487, 2204, 109840, 101606, 11961, 105947, 105962, 111215, 110027, 33975,
    51498, 36341, 4486, 105342, 98984, 42584, 43578, 111307, 106408, 200430, 106614, 110297,
    106747, 30540, 202167, 107140, 110604, 107486, 202181, 107680, 142260, 108604, 111243, 47776]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [29839, 75462, 37557, 29882, 259, 63190, 104137, 35662, 9241, 35513, 31271, 50834, 104196,
    23520, 9643, 35827, 51171, 191332, 49561, 170011, 30155, 37602, 111132, 1192, 146761, 151954,
    200217, 200205, 100683, 37201, 55714, 30137, 37936, 23706, 64304, 41176, 37337, 2204, 170431,
    102886, 104698, 11961, 14405, 51498, 4486, 105342, 138608, 43578, 37466, 9453, 76213, 30176,
    789, 77274, 51429, 51440, 37918, 36193, 37933, 36216, 11996, 105947, 200362, 93664, 111215,
    37665, 36286, 33975, 39437, 42576, 200294, 42714, 200430, 30542, 139915, 124651, 158189,
    202194, 96405, 19043, 46518, 108604, 49321, 50617]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [88355, 63094, 50814, 31028, 63192, 259, 197, 9225, 27454, 49506, 104137, 104152, 104105, 54981,
    170005, 40487, 109858, 100683, 111271, 80747, 101410, 55789, 64304, 31653, 91828, 49561,
    109903, 63392, 86271, 37201, 188612, 55714, 23241, 37602, 50401, 98492, 104312, 109840,
    105947, 105237, 110027, 51498, 98984, 110184, 106408, 106614, 110297, 77728, 106747, 30542,
    107140, 111388, 100137, 16209, 110554, 110604, 110610, 70209, 107486, 142260, 108604, 108686,
    202219, 201224, 191250]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [63094, 63131, 37557, 27454, 91361, 202238, 63192, 104137, 202255, 100731, 9241, 50834, 55789,
    10297, 30974, 63392, 100683, 101410, 23241, 37602, 37936, 119568, 64304, 91824, 40487, 102886,
    170011, 23706, 200217, 31555, 11961, 110027, 43578, 37466, 202263, 86271, 188612, 2139, 55714,
    34934, 93521, 102794, 77274, 81265, 51429, 137800, 109840, 105194, 14394, 98934, 98984, 87582,
    200430, 77706, 77728, 202274, 107140, 100137, 110604, 202292, 33038, 202312, 202322, 19043,
    46555, 202337, 202363, 202376, 202397, 202410, 202416, 142260, 202219, 201224, 50617, 191250]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [54, 29823, 9095, 80205, 75462, 22375, 37557, 35488, 9241, 40327, 63190, 75565, 91469, 34834,
    114055, 31110, 50751, 27965, 83159, 37324, 50232, 34790, 200174, 143048, 50893, 91453, 91694,
    88848, 31426, 1019, 35580, 23520, 31533, 50216, 27634, 9574, 48333, 100795, 202439, 35513,
    127185, 85381, 38620, 63575, 86331, 1139, 37602, 50274, 23706, 200892, 77188, 1622, 31348,
    37337, 28258, 33946, 28042, 76125, 200874, 38003, 80313, 30137, 202450, 202469, 138357,
    200217, 53359, 3459, 202480, 3518, 51460, 11222, 109801, 50395, 202504, 202515, 43429, 105444,
    138608, 202534, 106330, 24261, 28724, 101434, 202547, 37936, 34934, 37352, 50350, 201567,
    81273, 202569, 53110, 153773, 31728, 137777, 92225, 202576, 36216, 101056, 11996, 202597,
    36286, 85486, 14394, 94161, 32018, 92389, 202620, 32399, 25650, 43578, 37466, 51603, 202632,
    14081, 39751, 202652, 93461, 34858, 42027, 51429, 35765, 36193, 37933, 147764, 12476, 35799,
    138389, 200327, 39355, 200349, 93664, 105194, 13281, 37665, 200232, 101692, 77541, 119159,
    66849, 200265, 202669, 201692, 39512, 202685, 48740, 85686, 33775, 128435, 29154, 39529,
    155350, 202696, 4036, 119279, 200402, 202717, 86375, 200430, 89035, 111375, 77706, 202721,
    32110, 83999, 50044, 202751, 115626, 32156, 156919, 107013, 202765, 202774, 110482, 99160,
    32710, 201347, 201777, 116202, 119354, 202798, 202800, 201812, 202821, 202841, 202292, 94650,
    102303, 50485, 201057, 200458, 37780, 202849, 17148, 202879, 202890, 202906, 124651, 200506,
    202921, 202933, 35136, 96168, 202312, 141025, 96229, 46310, 60880, 202952, 201432, 96557,
    125167, 202970, 19053, 19143, 202986, 46555, 96751, 61440, 203005, 203019, 201976, 201994,
    203027, 203055, 200801, 203071, 203083, 201150, 203092, 110859, 202056, 126310, 203119,
    201224, 110947, 88827, 85154, 50617, 202119, 27345, 202144, 203120, 75373]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [9072, 29839, 22272, 30930, 27477, 164258, 50706, 180, 287, 75750, 201520, 48268, 22860, 31009,
    29882, 100683, 200144, 29916, 9173, 48222, 109581, 100804, 379, 35549, 137144, 29901, 50256,
    10440, 9620, 9643, 34303, 1192, 10669, 41265, 91856, 27697, 27920, 410, 29864, 31197, 31271,
    50834, 30155, 23372, 10860, 51724, 143308, 129920, 127413, 48451, 30176, 111132, 35630, 64234,
    151954, 104276, 50334, 10539, 30415, 200823, 43363, 14713, 87315, 66386, 9445, 9476, 63615,
    27859, 35827, 41254, 35856, 49675, 155194, 32239, 30391, 50457, 200205, 38800, 15264, 105210,
    111215, 33975, 14405, 203140, 42480, 36037, 203156, 101762, 37429, 201387, 48793, 3963, 42714,
    118350, 201719, 13706, 36557, 44081, 203173, 201795, 49107, 16989, 139915, 46518, 168726,
    202031, 200646, 200660, 108231, 201197, 49321, 203195]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [29839, 63094, 22272, 22340, 30930, 27477, 22393, 287, 180, 50732, 29882, 48180, 22798, 23475,
    34201, 48161, 137144, 29864, 9173, 103787, 31271, 203208, 99932, 31512, 29916, 410, 35549,
    10860, 10669, 34216, 30155, 89288, 27920, 31197, 9620, 9643, 23372, 88437, 10406, 146866,
    33898, 15484, 103377, 9445, 203229, 35827, 30176, 111132, 41254, 83550, 64579, 146857, 30391,
    38800, 52597, 34584, 67867, 27749, 9476, 37899, 27859, 12078, 32239, 48531, 85611, 24510,
    201471, 28275, 57168, 14236, 15264, 203247, 105988, 105210, 36257, 33975, 98917, 201339,
    203254, 36037, 67809, 48773, 29177, 48793, 13706, 30527, 201497, 37753, 36557, 139335, 15947,
    203275, 201052, 203283, 44586, 36844, 96731, 168726, 201121, 202410, 200689, 201200]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [50673, 9072, 54791, 63094, 30930, 27454, 75602, 40839, 75750, 109581, 100683, 201520, 29916,
    100731, 100804, 41187, 34216, 200144, 29901, 31009, 170011, 76232, 1228, 10941, 27697, 55714,
    10440, 34303, 64304, 103377, 203301, 100239, 89913, 101097, 55773, 119568, 104276, 99932,
    9223, 137144, 27920, 29864, 82057, 51023, 82364, 86931, 35630, 64234, 89288, 146761, 10539,
    155194, 201600, 200246, 138174, 43414, 93787, 67867, 87315, 86450, 129920, 86271, 2139,
    109655, 98492, 35856, 203326, 102794, 200823, 65989, 203340, 101216, 11961, 93689, 203140,
    36050, 54125, 101762, 203355, 48793, 201719, 203375, 66386, 12883, 100504, 203391, 33038,
    201900, 19060, 201946, 168726, 202031, 108231, 49321, 203407]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [88355, 75393, 54791, 63094, 22272, 164258, 35267, 30954, 75602, 30930, 34184, 34166, 27495,
    27477, 27454, 48161, 146737, 100239, 34216, 31512, 146866, 33898, 27697, 1192, 10669, 98492,
    99932, 119568, 93787, 14717, 129920, 41187, 35630, 203326, 86998, 85611, 81318, 57168, 132403,
    203415, 34588, 119182, 67867, 203436, 106253, 200301, 203375, 89842, 203447, 66384, 203456,
    36557, 203482, 113318, 203501, 187993, 203516, 202031, 88204, 203407, 118871]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [9079, 27468, 80205, 30930, 9095, 54, 22272, 27439, 29823, 22340, 27495, 27477, 22393, 29849,
    22375, 30954, 34201, 9243, 31045, 9223, 75673, 203535, 287, 29962, 202238, 27683, 31573,
    37663, 31110, 34235, 33847, 34783, 34786, 27618, 34834, 27950, 9550, 28018, 113788, 27955,
    75906, 129409, 34750, 34893, 22592, 53977, 27634, 203548, 27763, 51659, 32170, 37899, 1456,
    30176, 53920, 63293, 31217, 31197, 203556, 31144, 86006, 103787, 111065, 146737, 34807, 31271,
    34439, 9574, 22973, 37873, 28362, 30137, 10460, 37584, 34247, 31426, 31236, 82114, 10152,
    170289, 31452, 9957, 29923, 28117, 80388, 10860, 34858, 35580, 28086, 99932, 31512, 31533,
    203570, 137336, 10915, 38620, 203589, 34909, 10669, 89298, 203604, 27888, 109757, 34519,
    120209, 31479, 203620, 41223, 35720, 12078, 12252, 28218, 153325, 42100, 36174, 153773,
    132266, 35737, 100293, 203640, 41662, 31890, 25271, 33727, 34557, 24510, 28258, 28298, 49938,
    51889, 35972, 28815, 34343, 203655, 54650, 24354, 25199, 25202, 146989, 35765, 65923, 203679,
    151994, 152925, 31728, 65002, 33946, 85954, 38852, 42344, 121553, 38030, 12434, 144510, 39355,
    14251, 98720, 103572, 144704, 13175, 145926, 14309, 203683, 24566, 31946, 143209, 110127,
    36357, 37721, 15418, 144528, 119182, 32399, 67867, 3938, 14713, 105632, 203697, 48881, 25791,
    42907, 173959, 32110, 185833, 203712, 32156, 89926, 28855, 11550, 81273, 80672, 130476,
    144292, 31555, 87215, 29059, 11939, 43232, 36216, 203733, 203754, 13205, 203770, 144999,
    36247, 37665, 101692, 32330, 98917, 31996, 203415, 201339, 14585, 203785, 34570, 148301,
    15399, 14655, 203801, 36037, 112691, 32406, 101790, 32444, 29154, 135273, 48773, 39529,
    138646, 176985, 202696, 4062, 13722, 24707, 200785, 33783, 42881, 14943, 203808, 24811, 34411,
    38208, 29405, 203824, 201497, 52628, 203842, 203857, 31882, 81238, 35799, 203878, 147365,
    12580, 13300, 51919, 33975, 43348, 110063, 134257, 32018, 78352, 32034, 88764, 29177, 28331,
    147708, 111358, 32519, 35055, 29332, 161852, 77116, 28493, 13393, 122242, 29226, 105558,
    24724, 36427, 36492, 12881, 37482, 203896, 203912, 34602, 156788, 203922, 203951, 203954,
    94375, 139124, 203976, 203992, 78934, 204001, 204028, 202765, 37753, 36557, 36574, 139335,
    204042, 198422, 32691, 32710, 204057, 15947, 204072, 204084, 32730, 201052, 204102, 204117,
    204133, 148661, 204150, 204174, 201347, 204187, 181986, 204194, 148739, 204208, 154612,
    204224, 204241, 204263, 204287, 16815, 204293, 36593, 204305, 102303, 36643, 204320, 204347,
    161169, 16989, 37780, 162059, 162071, 29442, 204361, 5919, 175999, 17148, 32836, 204373,
    143450, 204391, 140071, 204404, 36704, 32885, 204430, 204436, 29503, 35088, 204448, 6169,
    82887, 204466, 204492, 131260, 45070, 149664, 149691, 204500, 88619, 204523, 145408, 140290,
    204528, 143608, 204554, 6506, 45364, 204565, 204585, 204605, 204611, 204629, 45442, 143667,
    84799, 84814, 204640, 204670, 204676, 71977, 134416, 204689, 204709, 18105, 144653, 204723,
    36754, 145437, 36771, 204744, 204763, 204781, 204791, 46263, 124603, 145454, 35136, 204803,
    33038, 204830, 204843, 204856, 204865, 36819, 204891, 204903, 36844, 204923, 204939, 73054,
    19021, 19053, 39938, 19143, 204954, 199077, 168642, 204962, 33075, 125224, 35192, 204990,
    37501, 46653, 204994, 130722, 205018, 46849, 34674, 205029, 8666, 205047, 46911, 205066,
    205080, 19575, 144667, 205090, 205117]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [205128, 205146, 29615, 133107, 144675, 34697, 205162, 134525, 205180, 36884, 20009, 205188,
    205203, 33163, 155044, 33171, 205227, 27006, 29645, 205241, 205253, 155449, 205272, 205286,
    205301, 205317, 196516, 180252, 205335, 205352, 205366, 142044, 36939, 205385, 205407, 33359,
    205419, 205432, 33385, 40091, 205440, 205465, 205473, 194672, 205495, 21230, 47529, 49289,
    199634, 205505, 200689, 205534, 108748, 151427, 199683, 113515, 201224, 205546, 151545,
    205566, 199974, 205578, 50148, 30857, 29730, 205597, 27345, 205610, 27397, 80135, 205624,
    22094, 205640, 29769, 205659, 118871]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [37170, 37188, 9173, 9160, 9146, 27595, 22367, 37557, 37268, 27571, 29882, 35488, 22563, 22438,
    37840, 180, 31011, 31090, 9201, 22778, 27749, 50751, 9260, 22618, 31086, 464, 410, 48313,
    9643, 22488, 9816, 22798, 23108, 37569, 9594, 34279, 9744, 27876, 37623, 37967, 27920, 9698,
    37233, 31209, 23670, 10500, 37337, 10406, 37216, 9620, 10282, 23520, 23427, 34454, 35610,
    37936, 10041, 10779, 37324, 31255, 35549, 24261, 10008, 31799, 28724, 203229, 37602, 10435,
    1622, 49885, 10700, 85381, 35644, 31377, 53110, 31174, 23042, 30050, 11071, 10676, 111073,
    34959, 35513, 28146, 23372, 111132, 48333, 83436, 32205, 35845, 23937, 10758, 31396, 11449,
    37352, 200874, 177221, 11805, 38800, 11869, 11910, 13075, 12476, 12493, 12014, 12028, 12498,
    2783, 106747, 36124, 1423, 28750, 23475, 34934, 33898, 35914, 42164, 29009, 11724, 11728,
    36193, 30253, 35789, 205678, 29086, 12408, 25368, 13102, 105988, 135027, 13262, 36257, 34916,
    37635, 14484, 106133, 66129, 32430, 13456, 205693, 36400, 38090, 201481, 24824, 172843, 35011,
    35032, 24175, 14081, 14151, 14175, 27859, 34265, 10473, 28432, 11141, 11553, 197929, 32239,
    81249, 11213, 32255, 29026, 51811, 11337, 11354, 35994, 25392, 14236, 12573, 25526, 15264,
    13219, 13244, 31929, 205698, 93014, 66077, 35001, 36286, 29125, 37681, 32345, 36293, 31789,
    37709, 115244, 36022, 13450, 57425, 41782, 33775, 48793, 15484, 38111, 29305, 38112, 38139,
    28661, 101382, 24865, 200970, 14039, 66410, 24996, 4280, 30565, 28701, 25056, 205721, 36500,
    205740, 205750, 36523, 32679, 37770, 201029, 203275, 49030, 16234, 16289, 149235, 198746,
    16996, 26212, 17027, 205769, 205784, 205801, 205809, 39910, 35183, 8282, 33064, 205828, 46559,
    47031, 19817, 36873, 20050, 26933, 20162, 37804, 134572, 205848, 27066, 73751, 33287, 205867,
    36990, 37013, 33404, 20811, 205887, 205895, 85088, 21089, 37080, 205906, 30823, 205934, 21830,
    29753, 27371, 21985, 47993, 205942, 22160]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [22317, 29839, 22430, 22325, 82030, 49462, 27513, 9124, 33563, 78, 22896, 37828, 10024, 27611,
    9491, 29864, 37201, 91694, 31675, 37303, 23246, 1075, 100795, 83159, 421, 51667, 10884, 10967,
    30098, 114253, 13410, 2897, 50022, 30315, 2140, 1396, 27736, 1487, 11415, 28836, 103865,
    13154, 36239, 14300, 24111, 52125, 14065, 94453, 46353, 205956, 36861, 35201, 8931, 201150,
    20751, 21178, 37094, 21185, 30882, 37149, 22208]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [29839, 22325, 22859, 9124, 27513, 22414, 31029, 34218, 10024, 27781, 31000, 23102, 35520,
    34753, 9491, 9793, 22864, 33645, 33743, 27611, 27825, 2140, 10193, 31674, 9406, 75739, 421,
    63886, 1396, 27853, 23606, 28190, 10967, 11415, 1759, 32217, 127494, 13410, 36084, 32488,
    15016, 30315, 27736, 23246, 1487, 1612, 31339, 31599, 23923, 28757, 10884, 86697, 2305, 92225,
    31911, 30426, 11325, 28574, 25426, 14300, 32377, 34588, 52125, 32535, 13896, 28681, 32569,
    14065, 15882, 15959, 113318, 33023, 35159, 36861, 33199, 8931, 73723, 20255, 201150, 205969,
    36995, 33419, 37094, 21185, 205997, 33462, 22051, 30923, 22208]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [75462, 29839, 52517, 49462, 82030, 27513, 78, 37828, 104166, 37303, 91469, 91453, 34218, 50254,
    91694, 206010, 51682, 100795, 206022, 31675, 63190, 83159, 27611, 52559, 36239, 4566, 421,
    152861, 1612, 41254, 35856, 2305, 103865, 92225, 42297, 42505, 34588, 42714, 24111, 52125,
    115626, 94453, 110462, 110482, 5218, 113318, 124741, 206036, 201432, 205956, 8931, 201150,
    200106]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [75462, 34184, 34166, 75393, 22859, 22325, 27513, 37828, 10024, 22414, 31029, 34218, 206061,
    63190, 33645, 80259, 52559, 91694, 31000, 83159, 33729, 100795, 9406, 118893, 9793, 86697,
    34429, 27825, 88874, 206066, 206094, 206098, 147764, 80714, 36084, 32569, 63886, 27736, 27853,
    23246, 1612, 31339, 28757, 10884, 11415, 32217, 2305, 92225, 31911, 36239, 138473, 66682,
    34588, 25708, 144760, 32535, 68327, 144593, 206116, 15959, 113318, 33023, 35159, 205956,
    206133, 194470, 73723, 205969, 33419, 206145, 206166, 33462, 206188]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [75393, 22325, 9113, 34184, 27513, 22367, 34166, 9146, 9190, 27595, 27546, 22438, 22478, 27781,
    9173, 196, 22414, 31029, 22859, 34218, 180, 9382, 35488, 31000, 27571, 9309, 27749, 206203,
    33645, 9280, 9201, 9354, 9374, 23102, 31011, 22778, 31086, 31090, 9975, 23108, 27876, 9453,
    145366, 37569, 10282, 50751, 35513, 9816, 27853, 23670, 34279, 33729, 31420, 27736, 11112,
    37623, 410, 27976, 27825, 9793, 9698, 31174, 63886, 34265, 31297, 23246, 32179, 31122, 22798,
    9848, 31255, 31209, 28146, 23042, 10700, 31460, 10406, 10109, 24261, 10008, 31280, 748, 10758,
    10490, 31314, 31799, 88874, 23853, 111132, 23475, 30050, 23923, 11071, 31603, 144688, 34510,
    153558, 23520, 34307, 31674, 3334, 53110, 34429, 35610, 28750, 31339, 28757, 34477, 32205,
    23308, 127590, 10779, 86697, 206223, 144320, 131753, 31718, 29009, 92225, 12493, 12028,
    135027, 2769, 32051, 13759, 32569, 3163, 14151, 14161, 203229, 1409, 2147, 1612, 10867, 10884,
    34818, 27994, 31650, 11415, 31829, 34543, 34355, 35914, 28878, 28193, 32239, 28496, 11213,
    11701, 11724, 177221, 28541, 36193, 51811, 31911, 11869, 11337, 29086, 12476, 12498, 25567,
    35001, 34916, 31789, 36084, 32488, 32080, 68327, 24175, 14081, 28701, 77907, 91155, 25056,
    27922, 23862, 28432, 23181, 83746, 31396, 11478, 32217, 2305, 12201, 11592, 13020, 36176,
    30373, 11728, 32255, 132276, 11325, 11897, 11354, 25392, 29119, 144519, 13219, 13244, 138473,
    32299, 122116, 31929, 205698, 29125, 32345, 32010, 32377, 3702, 34588, 12664, 29146, 33775,
    25708, 13656, 123034, 131861, 138266, 144566, 38111, 13771, 29293, 13880, 24840, 32535, 29320,
    28661, 32579, 32123, 30565, 24221, 159831, 35058, 32656, 34052, 206116, 32679, 15959, 32770,
    16996, 26212, 17027, 32813, 32821, 26225, 113318, 26281, 206224, 17735, 144768, 18091, 26668,
    7618, 206243, 79499, 158193, 140899, 33023, 205769, 18672, 35159, 206267, 35183, 33051, 33064,
    19470, 19474, 33124, 206283, 19817, 36873, 19843, 33139, 20162, 33199, 33267, 153461, 73723,
    27066, 33287, 33360, 97669, 205969, 37013, 33419, 206166, 205934, 205997, 27371, 33462, 33482,
    142934, 37160]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [2, 37170, 37840, 22488, 37268, 30985, 9260, 1025, 10500, 9993, 10676, 80259, 9406, 1622, 10898,
    10967, 35856, 1759, 34867, 22563, 34454, 2140, 37602, 23290, 31367, 34934, 28234, 15264,
    32362, 106133, 2836, 36400, 13864, 38139, 13896, 36111, 143433, 14065, 114983, 37770, 18640,
    18763, 205809, 7939, 46982, 26933, 37804, 20255]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [2, 27449, 50678, 27696, 22488, 34152, 93, 33549, 9406, 30985, 54978, 33663, 9860, 9260, 9993,
    10168, 23288, 10500, 85878, 22618, 23904, 23062, 33700, 34399, 144729, 143433, 34454, 10041,
    34331, 31367, 34934, 89440, 65116, 12212, 137730, 32363, 2836, 144760, 13864, 13896, 13976,
    14065, 144593, 16264, 139630, 206300, 17455, 26313, 144616, 18640, 46982, 134572, 20255]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [2, 37170, 50678, 34152, 75462, 22488, 37268, 22563, 63190, 9260, 9404, 37936, 112314, 206094,
    80259, 83167, 118893, 37602, 206066, 34867, 206061, 34454, 10024, 34934, 89637, 197929,
    137770, 115244, 106133, 38139, 90380, 143433, 14065, 144593, 37804, 134572, 205848, 194470]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [2, 27449, 50678, 35267, 27696, 35286, 34152, 75480, 33549, 37268, 80259, 86016, 83167, 23904,
    34331, 206066, 23062, 33700, 155679, 65341, 137730, 33833, 85878, 206061, 88848, 80801, 11093,
    33869, 31367, 89637, 65116, 12212, 34399, 137800, 32363, 144760, 87677, 14065, 114983, 123325,
    144593, 144616, 145459, 20255]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [37170, 75393, 37188, 82030, 34184, 163205, 37828, 75462, 37557, 34166, 37268, 91469, 22438,
    34218, 91453, 63190, 22563, 50751, 33729, 83159, 22798, 86286, 137188, 23475, 33645, 27749,
    22488, 80259, 206061, 118893, 37569, 104195, 34279, 197610, 119064, 31090, 31209, 37936, 9404,
    52559, 37623, 41135, 50922, 41207, 49885, 35549, 31174, 206317, 146857, 86697, 332, 24261,
    88874, 28724, 27876, 37602, 206094, 10758, 38003, 103377, 10008, 34265, 203229, 847, 91694,
    50424, 100795, 206325, 92225, 35513, 101434, 63769, 27845, 23252, 206351, 34959, 53110,
    177221, 206357, 206379, 127801, 36009, 65599, 148260, 105444, 54464, 110328, 48973, 23008,
    80313, 85864, 1612, 28432, 34934, 33898, 202469, 146880, 42042, 98828, 32255, 147194, 80924,
    40393, 206387, 147764, 205678, 29086, 57168, 34916, 36286, 43316, 37681, 31789, 37709, 57425,
    33775, 205693, 42622, 32535, 32080, 206408, 53262, 27736, 41187, 98776, 206416, 2305, 87144,
    30373, 36193, 197860, 53372, 51852, 129618, 12476, 29119, 36239, 206440, 138473, 66680, 35001,
    128277, 77541, 115244, 34588, 106253, 138608, 206459, 134310, 206475, 144760, 34015, 52125,
    38111, 38112, 38139, 34429, 14081, 30565, 15959, 113930, 206486, 174069, 198476, 206508,
    198653, 70513, 198746, 26212, 17027, 149482, 113318, 99249, 33023, 205769, 124784, 35159,
    201432, 205958, 206519, 33064, 199173, 201994, 37514, 125316, 47031, 206537, 37804, 205848,
    194470, 73751, 195978, 151279, 206546, 206573, 85088, 206145, 52377, 206579, 200064, 21985,
    205942, 37160, 75373]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [63094, 49462, 78, 22367, 9146, 37303, 104166, 49492, 100654, 52517, 29882, 9173, 35488, 410,
    23108, 31086, 50254, 10282, 180, 48313, 31011, 31255, 28146, 27920, 9702, 9620, 9643, 37337,
    10406, 3518, 30459, 75561, 51682, 77188, 111132, 37967, 206022, 10500, 206223, 35914, 35789,
    37635, 106133, 4566, 57508, 34454, 30155, 76798, 1622, 23937, 23520, 86927, 32239, 29009,
    11724, 103865, 51811, 31929, 36257, 138918, 106330, 94232, 100004, 115626, 28701, 14151,
    14161, 110482, 37770, 16234, 198679, 16996, 205809, 206594, 201200, 201506, 27371]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [50678, 27595, 22367, 29882, 83083, 27571, 31029, 196, 9173, 22414, 180, 35488, 23108, 410,
    27513, 31086, 88734, 22618, 31255, 9643, 63886, 48313, 37337, 86776, 31799, 35610, 206010,
    10779, 10406, 53061, 85878, 27825, 28146, 64696, 100921, 111132, 37967, 206223, 3334, 29009,
    206623, 12028, 12498, 92346, 106133, 68327, 90380, 28701, 103020, 145393, 34454, 23670, 31339,
    83436, 127578, 11141, 34355, 160611, 35914, 197929, 81249, 51811, 11354, 35994, 80714, 13244,
    36257, 32345, 12664, 138233, 206626, 138918, 14816, 66410, 14151, 14161, 205740, 32679,
    110482, 37770, 206641, 16234, 32821, 205809, 20162, 206663, 206685, 27066, 205969, 108693,
    201200, 206697, 206166, 205934, 206706, 27371]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [88355, 35267, 49462, 37303, 63094, 78, 83083, 75602, 75445, 100654, 88734, 131696, 104166,
    48313, 88848, 35488, 86776, 50232, 64476, 37337, 119704, 9702, 170319, 88694, 10061, 86927,
    206623, 37967, 83436, 206735, 85646, 37635, 106133, 51990, 203436, 67904, 93927, 106330,
    66384, 203456, 114976, 110482, 37770, 206749, 198679, 107733, 206759, 203516, 20995, 110947,
    206778]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [38259,88355,2]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [38259, 2, 50678, 9113, 34152, 75393, 75480, 75445, 75462, 34184, 37268, 22438, 9354, 34166,
    9146, 145393, 34218, 63190, 91485, 27749, 103432, 9453, 80259, 31029, 35513, 196, 86286, 9852,
    86776, 85846, 35562, 51108, 52559, 118893, 9859, 85878, 206061, 34265, 23613, 64514, 206066,
    10490, 86016, 34307, 34279, 410, 10132, 31255, 27736, 10867, 10758, 83167, 33663, 101434,
    32179, 64578, 28193, 144320, 131753, 88734, 31799, 28710, 80313, 27853, 23670, 80801, 10061,
    153558, 81166, 83779, 12311, 195418, 53110, 147194, 92225, 138473, 147531, 122116, 24840,
    34429, 48973, 14151, 31280, 27876, 28750, 1612, 31339, 28432, 28757, 12201, 65341, 36176,
    32239, 11724, 80714, 13244, 32299, 89686, 147544, 128277, 34588, 12664, 138918, 122398,
    138266, 144760, 39625, 32535, 38139, 29320, 68327, 32579, 28701, 77907, 123325, 14161, 59307,
    206799, 206809, 144616, 206818, 206835, 123896, 144768, 124114, 206857, 18215, 26668, 7618,
    206873, 79499, 33023, 145293, 35159, 206885, 33267, 97345, 153461, 20222, 206898, 27066]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [37557, 22367, 40811, 22478, 27546, 9404, 206926, 28146, 63324, 332, 27976, 35610, 37623, 23308,
    99674, 10960, 9975, 111132, 206943, 177221, 51811, 98463, 37602, 37936, 34818, 27988, 28878,
    30373, 36193, 137770, 36257, 138089, 106133, 52125, 25056, 33199, 205848]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [63131, 126995, 22367, 82155, 22478, 35267, 27546, 145366, 35286, 35610, 64251, 63324, 86717,
    9975, 27976, 23308, 177221, 51811, 137730, 80421, 34818, 103838, 137683, 137770, 132276,
    25567, 144566, 24221, 67552, 67590, 158193, 140927, 33199, 145345]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [37557, 40811, 35267, 82155, 22478, 85906, 153541, 103377, 9404, 63324, 146720, 99674, 10960,
    49627, 63893, 63852, 131787, 192100, 177221, 152911, 119279, 98463, 52530, 37602, 80421,
    206943, 50664, 131531, 36193, 92287, 92346, 83923, 106322, 153289, 52125, 67552, 67590, 25056,
    145626, 206944, 124784, 205848, 151097]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [63131, 126995, 100668, 27546, 35267, 82155, 75740, 35286, 153541, 85906, 83478, 64251, 86717,
    9404, 63324, 9975, 27976, 63893, 83734, 63852, 91436, 52530, 83254, 81031, 81060, 145511,
    103838, 137683, 147177, 137730, 92346, 83923, 106322, 84298, 52125, 67552, 67590, 25058,
    145626, 206974, 18193, 124784, 73568, 33199]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [88355, 88373, 102196, 52904, 29823, 80195, 27454, 63131, 27477, 37557, 49462, 22367, 78, 37303,
    34176, 49494, 75602, 48149, 50751, 30010, 63245, 22534, 100731, 75906, 89216, 109581, 22801,
    75561, 114055, 100683, 22592, 27950, 63392, 31122, 88431, 86271, 50232, 63556, 31144, 131636,
    86006, 144444, 119704, 83224, 37216, 83191, 88848, 50216, 63575, 100239, 206987, 100752,
    91630, 88400, 207004, 86909, 207021, 119568, 83360, 86931, 83578, 10899, 35630, 98463, 76213,
    88694, 114102, 104303, 99932, 31533, 202439, 119064, 10305, 197687, 33847, 56033, 197670,
    100261, 76848, 100363, 48391, 63771, 81055, 98530, 82354, 64390, 48371, 88942, 56072, 31377,
    64594, 56222, 101395, 101434, 109711, 34454, 80547, 101410, 84059, 85864, 91769, 34303, 28117,
    80313, 28724, 63915, 101113, 202469, 98796, 80651, 98649, 81074, 111167, 93521, 102794, 43096,
    104604, 99981, 119118, 207025, 65643, 88991, 206735, 117907, 92649, 101472, 202576, 109801,
    49938, 42363, 38030, 207049, 82394, 65223, 87049, 98709, 65006, 99661, 65602, 111251, 119747,
    207066, 207073, 207098, 64940, 28880, 82580, 84142, 98571, 98844, 81200, 207109, 31713,
    144338, 207125, 109838, 201471, 207148, 114253, 42381, 101056, 86430, 2751, 207162, 102233,
    115194, 98934, 92346, 100415, 110077, 138174, 32018, 102468, 67754, 88526, 110145, 154184,
    106253, 90271, 119226, 153350, 106330, 115316, 48596, 59015, 101815, 81188, 207176, 207193,
    207210, 181412, 207225, 91033, 99990, 101554, 207246, 54424, 82412, 101216, 92875, 93664,
    207263, 106008, 58064, 101662, 207271, 93051, 115090, 112601, 85462, 77537, 99775, 43293,
    43798, 88497, 2752, 198252, 118220, 51515, 101286, 110107, 78337, 101303, 2837, 105444, 98749,
    87505, 88706, 90234, 101762, 94199, 49710, 53159, 106302, 66955, 14723, 110220, 68098, 68776,
    24671, 207287, 68140, 68794, 87582, 29238, 86375, 81480, 207299, 89035, 36460, 89054, 111375,
    81505, 203447, 106600, 77721, 77728, 86450, 171668, 207326, 119284, 207335, 207355, 207367,
    99100, 207384, 12239, 147095, 25442, 161657, 207392, 207420, 128224, 93687, 101637, 77516,
    111665, 101692, 207429, 207453, 13377, 122242, 119182, 207458, 54125, 115266, 198013, 93224,
    207479, 12672, 119248, 110236, 195497, 207491, 78467, 173568, 206473, 123046, 4062, 66996,
    138961, 201719, 13714, 207510, 68164, 90311, 52095, 33783, 87645, 30502, 89073, 85978, 143397,
    100071, 115531, 48915, 113914, 99024, 57548, 66401, 50044, 48981, 82490, 207527, 207544,
    207566, 207576, 101881, 100443, 99822, 69134, 207595, 207611, 100098, 207630, 119627, 207632,
    207662, 207677, 207681, 207710, 207722, 4873, 15755, 69424, 207734, 207754, 202765, 207773,
    207789, 99128, 201745, 202274, 15885, 207804, 100137, 207810, 90512, 207824, 16044, 206486,
    118546, 207851, 116246, 207857, 198526, 207872, 207897, 207919, 207924, 207936, 119372,
    119383, 53598, 44301, 207961, 207969, 206749, 201795, 207994, 208005, 208020, 119397, 208037,
    182075, 110579, 116524, 208062, 201812, 208066, 208087, 113202, 87901, 208110, 119006, 70366,
    208125, 94578, 202821, 208133, 208146, 208160, 70407, 202841, 208185, 119426, 110699, 167607,
    208204, 36643, 99201, 70512, 139833, 208208, 107673, 208225, 208250, 208267, 99854, 116996,
    36691, 208278, 52298, 117067, 208292, 208312, 189456, 102015, 81823, 6184, 208329, 208342,
    71254, 6253, 208363, 44926, 95319, 208377, 208392, 79309, 208405, 208428, 208436, 208458,
    102023, 208466, 87954, 208485, 71545, 208505]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [208523, 208540, 208555, 208572, 208576, 208595, 208619, 208633, 71769, 208654, 208665, 71893,
    161476, 208672, 124057, 208698, 208705, 187993, 208734, 110788, 208750, 191120, 200801,
    203516, 208760, 99447, 206573, 208775, 199487, 142206, 20788, 34096, 208788, 208808, 208822,
    126286, 208836, 119469, 208862, 208866, 21226, 208880, 119487, 208899, 119673, 202219, 88827,
    85154, 208919, 208934, 208948, 208971, 208977, 208992, 119518, 88290, 49362, 98206, 202144,
    209019, 99507, 47995, 209034, 109397, 85285, 102187, 209051, 209058]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [9072, 50673, 54791, 63094, 82030, 27458, 100627, 27697, 91350, 27920, 35488, 22492, 209073,
    209089, 82109, 40908, 22743, 104166, 109564, 63156, 29901, 31009, 98445, 82092, 100654,
    100748, 209119, 40892, 29916, 111271, 50893, 37201, 48233, 102374, 52540, 64540, 63447, 50254,
    49885, 109682, 209130, 41329, 109763, 55789, 83436, 91824, 127185, 29864, 55714, 50933,
    101097, 23241, 64169, 85902, 50975, 64234, 35682, 98492, 82057, 9431, 24261, 80747, 34858,
    27736, 104960, 51155, 64495, 76365, 30173, 100878, 118902, 9550, 2139, 99630, 98594, 1180,
    112104, 48313, 51288, 100804, 76329, 104545, 52968, 23148, 114085, 83349, 86927, 10539,
    104984, 100282, 77310, 57682, 57713, 101597, 119587, 209143, 93972, 114645, 55034, 109631,
    1647, 55703, 50334, 109903, 34343, 24340, 50350, 102841, 209166, 13016, 82606, 209174, 41662,
    209197, 43202, 109840, 88473, 100335, 109877, 51923, 87472, 114530, 106115, 105391, 3722,
    36050, 112699, 98984, 115287, 101342, 57489, 110265, 209209, 201578, 201595, 35011, 12883,
    86331, 51682, 1126, 109632, 1456, 109730, 37967, 56183, 35856, 34356, 209220, 109909, 109930,
    209233, 84126, 100393, 209257, 42121, 105026, 87233, 85957, 57945, 105921, 209278, 109984,
    110015, 198214, 34918, 42473, 209293, 209306, 57433, 110166, 138879, 93879, 209322, 83923,
    83936, 209336, 87315, 41860, 68689, 209355, 209372, 106417, 14801, 110276, 147721, 24724,
    38082, 100054, 89066, 84368, 181622, 32110, 83999, 100093, 145605, 209385, 113064, 43076,
    115929, 209401, 209421, 209432, 110482, 37770, 209450, 209470, 16209, 209477, 116294, 119635,
    119354, 209491, 110604, 116540, 198608, 87877, 209517, 209522, 209538, 209558, 110676, 102303,
    209579, 50485, 198753, 71301, 209595, 209610, 140253, 6385, 209628, 71434, 204523, 209641,
    209661, 146503, 209664, 209685, 209707, 209725, 209740, 209749, 199298, 199381, 209773, 74275,
    202416, 108206, 110889, 110916, 199600, 110947, 99474, 209777, 52702, 100564]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [37170, 9095, 9343, 197, 9225, 54962, 31028, 63192, 27439, 99555, 104137, 104152, 109528, 292,
    188612, 91062, 119091, 50778, 104182, 51667, 28394, 1228, 41269, 10676, 99608, 10641, 105054,
    9521, 34750, 170005, 50256, 1139, 76232, 41187, 48333, 114121, 100336, 118913, 105945, 118233,
    101323, 48793, 106410, 106474, 106484, 24865, 106632, 110311, 115466, 82703, 139285, 115981,
    107167, 198442, 209801, 174339, 20352, 107965, 110819, 111775, 35216, 108427, 111781, 50120,
    119693]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [9095, 9146, 37828, 27439, 40816, 203535, 9225, 104152, 209822, 50858, 34216, 100707, 1228,
    28776, 83103, 9521, 50778, 51667, 76232, 41187, 88913, 41265, 91062, 111073, 10641, 53303,
    188618, 76635, 65176, 83490, 202504, 88539, 93787, 106474, 209830, 34750, 170005, 28042, 1139,
    118913, 35924, 28912, 144281, 86407, 43232, 53387, 24539, 36239, 48727, 67867, 48793, 111339,
    203375, 24811, 24865, 139285, 198442, 209801, 204139, 201777, 209849, 209868, 100504, 174339,
    71282, 95306, 209872, 209898, 84799, 209913, 209923, 107965, 199619, 111781, 50120, 209941]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [37170, 82046, 9343, 54966, 37828, 99555, 109528, 104152, 104137, 48204, 86895, 114069, 64363,
    111595, 63530, 188618, 86864, 100962, 119741, 87090, 99608, 202504, 54995, 88913, 23924,
    91721, 114121, 100336, 114219, 188718, 88539, 67876, 50256, 1139, 76232, 41187, 82337, 117994,
    48335, 41269, 91062, 55396, 51735, 118913, 65176, 57069, 105945, 105962, 93113, 93787, 101323,
    85686, 110207, 87556, 58967, 48793, 111307, 106410, 106474, 119790, 203375, 106632, 110311,
    115466, 82701, 139285, 115981, 119802, 94561, 107965, 111775, 209958, 111781, 209972, 117681]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [82046, 22375, 37828, 82075, 54962, 9223, 104152, 86895, 34216, 86776, 114069, 83286, 100707,
    76481, 63530, 100962, 87090, 99608, 175557, 188618, 82330, 41187, 119741, 53033, 131368,
    143091, 209996, 202504, 50778, 50256, 82312, 1139, 88913, 76635, 91721, 88456, 10641, 114219,
    65176, 53303, 57069, 188718, 134257, 88539, 93787, 101323, 67876, 110207, 58967, 63324, 23252,
    82337, 55396, 87385, 65245, 101153, 35924, 88895, 87392, 88908, 24539, 92971, 93105, 202615,
    90220, 85686, 210011, 106410, 43617, 119790, 87615, 88768, 203375, 82703, 115981, 99160,
    100504, 71282, 95335, 45220, 210019, 123916, 135530, 151866]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [54791, 82030, 63094, 27468, 22375, 75462, 37828, 27697, 34216, 9382, 9223, 22492, 40908, 27667,
    104166, 83159, 100654, 52540, 31110, 37325, 48313, 9431, 154025, 100748, 209119, 40892, 41135,
    83411, 37873, 55626, 86845, 76481, 83436, 48233, 80259, 63447, 197654, 98492, 50922, 86776,
    129920, 89437, 33684, 9702, 55714, 34858, 51155, 41187, 76635, 24261, 203229, 56183, 88456,
    83349, 80611, 85595, 2139, 23148, 88946, 210043, 82312, 27736, 202547, 34343, 101141, 104984,
    100282, 200217, 210050, 102862, 57663, 210065, 57682, 197700, 147764, 202504, 134257, 210087,
    112699, 93972, 114645, 51659, 51701, 77188, 88913, 202450, 197713, 51201, 87385, 65245,
    210104, 28920, 209166, 102615, 144492, 144320, 41648, 83649, 86407, 88473, 100335, 78291,
    14446, 88539, 93787, 43840, 67867, 33775, 83923, 200301, 41860, 210116, 87615, 101362, 210137,
    67472, 90438, 210157, 43076, 86331, 138357, 86998, 65725, 35924, 87028, 87392, 88908, 92826,
    57989, 109998, 203683, 210172, 34918, 85486, 163090, 33975, 98917, 210188, 42473, 209293,
    81427, 144023, 90184, 210201, 13472, 110166, 209336, 210220, 209372, 210230, 29226, 134308,
    43617, 111339, 52125, 24724, 67152, 88768, 209209, 38090, 111358, 203375, 24811, 32110, 83999,
    203456, 100093, 210254, 28701, 106859, 156919, 209401, 210270, 110482, 32691, 37770, 209801,
    210287, 210298, 210309, 119354, 202798, 198608, 210334, 209558, 100504, 201057, 198753, 79088,
    17148, 210347, 44870, 71292, 132718, 44908, 210363, 95306, 210380, 210394, 6385, 45086,
    204523, 209641, 210402, 45364, 95495, 6737, 210425, 210441, 210456, 210468, 135530, 209707,
    210494, 210507, 210523, 86561, 149952, 45641, 209913, 210529, 203055, 199381, 202416, 210546,
    108331, 110859, 199596, 110916, 126310, 210567, 110947, 49321, 85143, 199908, 199992, 209941,
    47915, 52702, 100564, 88837, 210587, 203120, 210592, 75373]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [9072, 50673, 54, 9095, 35267, 27439, 22563, 91350, 22743, 109564, 50778, 209089, 82109, 50858,
    50933, 37602, 9241, 82092, 27920, 209073, 188618, 23241, 55789, 64540, 35488, 1139, 64169,
    85902, 10641, 53920, 50254, 203556, 51288, 39144, 1180, 114085, 49885, 111073, 63190, 146649,
    31009, 29864, 82057, 30173, 100878, 64234, 131368, 35682, 86927, 10539, 38425, 209233, 144155,
    14394, 36050, 138879, 93879, 209143, 43578, 35011, 127185, 34750, 28042, 48333, 118902,
    210621, 65176, 51409, 209174, 12324, 87233, 206623, 53387, 198214, 42460, 51923, 210634,
    98984, 210645, 87315, 43608, 200430, 66386, 12883, 99160, 209470, 116294, 210670, 71301,
    209595, 187063, 209661, 210686, 84799, 50617]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [37170, 22272, 54, 9095, 75393, 164227, 30930, 83083, 22563, 35267, 29849, 27495, 37268, 34166,
    27439, 98384, 137232, 50254, 9241, 83449, 85611, 131507, 35488, 53033, 48333, 49885, 64476,
    111073, 34588, 43578, 127185, 37602, 86927, 33898, 28823, 2305, 206623, 35799, 14394, 210701,
    110063, 115244, 202620, 122994, 210710, 14717, 198054, 200430, 39059, 202721, 12881, 36557,
    209470, 167272, 198653, 210670, 113318, 88204, 210731, 118871, 210748]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [50673, 82046, 75393, 35267, 37268, 164227, 100627, 54885, 54942, 22743, 209089, 98445, 75853,
    27920, 82075, 50778, 209073, 82109, 63156, 48191, 109564, 50933, 55034, 86796, 82092, 146649,
    37201, 64169, 63493, 63530, 85902, 53033, 41329, 91824, 64476, 35488, 31009, 55067, 82057,
    83286, 100707, 83212, 82330, 76365, 64509, 154253, 101597, 127185, 136196, 98594, 119741,
    82337, 114085, 50975, 64234, 143091, 86927, 10539, 82606, 209174, 36050, 34584, 93794, 12883,
    63316, 63349, 9694, 80402, 87090, 91783, 89617, 209996, 82566, 84126, 144155, 100376, 99738,
    87233, 92971, 110015, 198214, 66699, 88484, 51923, 210757, 209306, 3722, 98984, 93185, 210645,
    85686, 67876, 87300, 68689, 110267, 119790, 99160, 210775, 209470, 209477, 116294, 210796,
    210810, 95335, 187063, 199298, 97584, 210820, 88204, 99474, 75148, 151866]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [82046, 9095, 75393, 75445, 35267, 37268, 75480, 54942, 54885, 9197, 82075, 48213, 75791, 76434,
    98384, 27528, 146649, 82057, 63156, 210841, 83286, 54362, 83449, 49885, 82109, 55067, 86796,
    64509, 64476, 9241, 82330, 38425, 31009, 63493, 63530, 83212, 76365, 37284, 64071, 85611,
    131507, 68541, 63316, 53920, 200892, 119741, 82337, 87090, 91783, 31599, 137336, 10914, 89617,
    82566, 14394, 102260, 14713, 80324, 63349, 80402, 88874, 77231, 197806, 80626, 33898, 2305,
    98658, 84126, 66031, 66699, 14448, 81448, 98948, 98984, 48740, 85686, 210855, 210874, 87300,
    210894, 68689, 68125, 115365, 110267, 87584, 82670, 210904, 210912, 210929, 204139, 210944,
    45098, 187063, 87981, 210962, 210989, 47560, 88204, 151398, 211002, 74650, 98251]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [9072, 50673, 82046, 54791, 37828, 100627, 27920, 27697, 54966, 54885, 91350, 54942, 22492,
    82092, 82075, 82109, 209073, 100668, 91436, 98445, 63156, 52540, 31009, 55067, 75723, 80259,
    48313, 114069, 22973, 31044, 209119, 63324, 82057, 111271, 100707, 100748, 40892, 100768,
    63530, 100936, 50893, 55666, 55034, 211023, 83286, 51155, 86895, 100336, 80278, 91633, 50256,
    109682, 48233, 99630, 53033, 76481, 98492, 55076, 82330, 34858, 100962, 30173, 100878, 64169,
    50975, 64234, 99608, 10609, 55547, 86776, 55714, 101097, 104960, 91892, 64495, 41187, 76635,
    91721, 64071, 10914, 91824, 91615, 24267, 82312, 114169, 56022, 104545, 87090, 91783, 88456,
    76158, 55433, 55396, 34343, 209996, 100804, 2139, 50933, 50274, 100823, 98594, 76365, 88913,
    23148, 56183, 100252, 83349, 55364, 92606, 100282, 51735, 102841, 101026, 101597, 11361,
    109883, 112699, 93972, 55703, 56128, 109632, 119741, 82337, 86927, 82262, 89617, 65176,
    112360, 98556, 65760, 87028, 82606, 82275, 57682, 57713, 88895, 66531, 100306, 57069, 188718,
    101043, 202504, 100335, 57945, 57312, 211024, 115172, 101739, 93113, 3722, 88539, 202615,
    90220, 101323, 101788, 85686, 67876, 93893, 209336, 209143, 87562, 58967, 101342, 87315,
    68689, 209209, 86331, 80747, 51682, 87373, 109726, 37967, 50334, 65053, 93555, 87173, 101153,
    101002, 35930, 81183, 101496, 211047, 84126, 92762, 143153, 88473, 24539, 114396, 211066,
    114423, 92971, 77006, 67649, 203683, 114463, 98871, 114487, 66699, 68498, 42473, 101721,
    80730, 93787, 98984, 211086, 57433, 67867, 119212, 101799, 110207, 59050, 41860, 111294,
    210011, 68728, 78432, 209372, 210230, 68125, 119771, 111320, 110267, 119790, 12768, 87615,
    24724, 67152, 88768, 100054, 14886, 203375, 98992, 89066, 211088, 98759, 138327, 34429,
    100423, 119310, 87691, 211115, 211120, 210912, 119802, 100457, 99160, 37770, 210775, 16209,
    209477, 116294, 119354, 52643, 211138, 211159, 211172, 110604, 87877, 94561, 209517, 209538,
    110676, 91261, 102303, 99216, 211187, 71282, 211208, 59675, 95335, 71434, 88636, 211226,
    95504, 209685, 211233, 209707, 211257, 211265, 97480, 99879, 110916, 151345, 110947, 49321,
    99474, 100564, 210587, 98211, 211295]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [37170, 63094, 27458, 100610, 9343, 91418, 48204, 109564, 54995, 35488, 104152, 34216, 29916,
    104137, 22743, 63447, 102386, 111595, 100654, 109541, 29901, 109528, 102374, 23924, 75791,
    89232, 75829, 1180, 55844, 117994, 64363, 83436, 49885, 118902, 35682, 10539, 55930, 55941,
    76818, 41269, 114121, 35879, 104984, 51201, 109909, 24340, 105921, 105945, 14333, 106053,
    51923, 114645, 111307, 35011, 110311, 115466, 12883, 115684, 198608, 108206]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [63102, 75436, 75393, 27919, 22743, 34216, 35488, 109564, 63447, 40908, 50809, 75771, 75708,
    23924, 85595, 154253, 100654, 63493, 102374, 83212, 56097, 101075, 91703, 83436, 35682, 10539,
    104984, 41564, 209174, 110015, 77181, 23252, 63832, 35879, 211309, 87385, 66499, 102615,
    166064, 209197, 211312, 51923, 110311, 12883, 100093, 145605, 110365, 82792, 100504, 187063,
    108535, 85143, 75373]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [9063]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [54781, 22334, 63102, 75393, 75478, 100610, 37268, 27919, 91418, 99543, 63362, 54995, 55195,
    75511, 76101, 75829, 34216, 91490, 22753, 63168, 100654, 50809, 75708, 75791, 64043, 87451,
    75771, 86796, 83212, 80402, 56097, 91703, 64363, 83566, 75974, 86970, 85595, 101239, 14667,
    55930, 75889, 63832, 82372, 82169, 10583, 82137, 64476, 154253, 65699, 161093, 87392, 88908,
    211312, 101705, 51923, 99691, 32397, 211330, 66915, 32096, 78821, 82792, 100504, 79088, 87948,
    88175, 102170]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [75436, 82046, 54791, 63102, 75393, 27468, 35267, 75478, 37268, 37828, 27697, 27920, 54885,
    9197, 34216, 82099, 82092, 48191, 63156, 48213, 50809, 75771, 75791, 54942, 31009, 63324,
    55067, 80259, 52540, 76101, 100707, 82075, 100654, 82057, 9427, 98422, 27667, 98517, 53033,
    98384, 75708, 63530, 86796, 83286, 111897, 83436, 83449, 83212, 50256, 64509, 64071, 10609,
    64476, 63349, 56183, 91703, 63493, 9702, 82330, 55626, 41187, 87090, 114085, 88456, 76481,
    55547, 38425, 154253, 82312, 76365, 88913, 100252, 89437, 98492, 80611, 89617, 85595, 87451,
    86776, 55076, 80402, 82337, 63832, 64043, 76635, 75974, 83349, 87108, 35879, 87385, 65699,
    66499, 87173, 210043, 93794, 93972, 203229, 119741, 91783, 101141, 93515, 65725, 56770, 87028,
    82602, 78086, 82275, 85422, 57224, 98871, 78291, 14446, 88539, 68541, 57422, 102260, 101342,
    87300, 77706, 33809, 67472, 51697, 77188, 77231, 93495, 80667, 82566, 84126, 211356, 57682,
    87392, 88908, 87233, 88473, 98720, 114421, 92971, 77006, 211312, 66699, 89018, 33975, 98948,
    93787, 98984, 57433, 48740, 67867, 85686, 67876, 59050, 48609, 209372, 211374, 110267, 211376,
    88768, 78654, 87656, 211401, 211419, 211430, 211455, 94054, 201421, 145584, 82479, 99047,
    77861, 211462, 211475, 87691, 162814, 210912, 210929, 99160, 209801, 82774, 210287, 211496,
    88791, 210944, 210775, 211519, 210796, 211529, 211543, 211563, 87877, 82792, 100504, 211579,
    94723, 211595, 79088, 100190, 95190, 44870, 71292, 59675, 95335, 88636, 87948, 95504, 209685,
    73888, 97513, 74231, 99467, 210989, 62467, 88175, 88204, 211612, 85125, 85143, 99474, 102170,
    88837, 75148, 203120, 98251]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [82030, 27919, 100627, 54966, 85834, 98445, 48313, 109682, 40908, 63447, 41135, 75853, 22492,
    100748, 37201, 83411, 136196, 51155, 55666, 91824, 40892, 76548, 34858, 75723, 98594, 23148,
    50975, 50922, 88946, 100282, 102615, 88484, 57312, 3722, 112699, 55034, 104960, 80779, 104545,
    102841, 100376, 166064, 88895, 99738, 101597, 100335, 209306, 202615, 93185, 33775, 122994,
    58967, 14760, 41860, 211620, 200988, 94414, 211632, 16209, 209477, 119354, 94561, 209538,
    91261, 6385, 71434, 211654, 210441, 211673, 210546, 108331, 110947, 100564, 136564, 75373]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [75445, 82030, 63147, 75462, 52730, 83159, 85834, 22753, 9223, 48313, 75511, 40908, 22492,
    31110, 37201, 9825, 51155, 86845, 63447, 83411, 55666, 27528, 40892, 64461, 41135, 65100,
    131507, 34858, 86875, 31599, 88946, 100282, 102615, 100016, 14394, 112699, 63168, 80324,
    55941, 80779, 76434, 37284, 86970, 50922, 197806, 33898, 138357, 41648, 85611, 56542, 87259,
    84189, 33775, 210874, 68662, 67062, 67242, 211688, 175450, 115466, 200988, 210904, 87791,
    119354, 211699, 84713, 211654, 210441, 87981, 211673, 210546, 47560, 110947, 100564, 75373]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [22334, 54781, 63147, 27919, 91490, 75462, 99543, 54966, 22753, 98445, 63362, 75829, 83566,
    75511, 37201, 9825, 51155, 55195, 52730, 48313, 91530, 76548, 82372, 82169, 82137, 64461,
    91824, 102223, 63168, 75723, 86875, 76239, 98594, 56014, 56022, 86970, 66031, 88484, 57312,
    99691, 3722, 112699, 24267, 75889, 50975, 98636, 82516, 100282, 100376, 100306, 99738, 100335,
    66757, 81448, 202615, 14667, 67779, 93185, 87073, 102245, 33775, 209336, 101799, 66915, 87562,
    78821, 94414, 100457, 211718, 94565, 91261, 94907, 6385, 71434, 211654, 100564]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [75445, 82030, 27919, 63147, 75462, 52730, 22753, 75511, 63362, 63447, 63467, 31110, 83232,
    9825, 76548, 86845, 83411, 55666, 82372, 82137, 64461, 91824, 102223, 131507, 63168, 75723,
    91530, 86875, 76239, 56014, 31599, 82169, 50922, 88946, 98636, 86988, 65100, 82554, 138357,
    102615, 100016, 88484, 66757, 57312, 67779, 80324, 75889, 80421, 76434, 88673, 34519, 86970,
    66031, 87259, 84189, 93185, 87073, 66915, 87562, 210874, 87315, 67062, 78580, 32156, 211718,
    87791, 94565, 100149, 84713, 71434, 211654, 87981, 211673, 210546, 47560, 75373]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [35267, 27468, 80205, 50678, 63094, 75393, 54791, 27454, 82030, 75445, 37268, 34166, 75462,
    34184, 75480, 83083, 27528, 34218, 27556, 63190, 54942, 82155, 203535, 22648, 202238, 30002,
    83524, 83159, 85834, 88734, 51078, 86286, 9427, 27619, 27667, 52559, 63423, 118893, 27763,
    52530, 131696, 22915, 86271, 75633, 80259, 103432, 332, 206061, 28018, 84059, 88874, 101434,
    82337, 56033, 103377, 9404, 83232, 137232, 119704, 54362, 50825, 34439, 203301, 83212, 63447,
    83286, 86006, 86294, 88848, 75964, 82312, 80779, 64205, 88673, 85846, 83411, 29923, 83269,
    63913, 164672, 23613, 82114, 63748, 51108, 27845, 64509, 86331, 86845, 83436, 83449, 49885,
    80503, 89437, 64578, 211731, 146857, 127376, 83478, 10758, 38467, 64476, 211748, 86364,
    206325, 119068, 80433, 211765, 91750, 144492, 131755, 65933, 120876, 92789, 80699, 87423,
    87049, 66031, 77231, 80611, 80651, 99971, 101472, 87173, 78086, 83779, 85422, 86076, 50356,
    92239, 211785, 87064, 11131, 34355, 89637, 85595, 155840, 65667, 88991, 92649, 12242, 211806,
    131388, 87028, 144891, 83649, 144348, 77363, 78179, 78206, 11222, 81294, 104011, 211814,
    14394, 14446, 153793, 110063, 34584, 58371, 154184, 106302, 68651, 48596, 14760, 48609, 54181,
    68090, 153823, 29226, 153937, 67062, 144551, 200402, 68164, 77607, 36427, 78654, 114801,
    98992, 211824, 173606, 93306, 83999, 165960, 211841, 28701, 81074, 35902, 65106, 93521, 87385,
    28920, 28193, 144901, 162717, 83490, 39303, 81350, 65599, 57983, 77506, 211312, 66715, 85462,
    84189, 51919, 84215, 122232, 81427, 147959, 98948, 90184, 210201, 191928, 83885, 48740, 84251,
    210710, 68024, 86107, 211864, 138908, 210874, 106322, 87300, 211880, 68062, 68662, 211899,
    211908, 66996, 145718, 211931, 52125, 87622, 88768, 93232, 211937, 68238, 85978, 77706, 81548,
    89153, 211953, 210904, 48981, 86998, 211968, 28903, 83771, 206387, 80714, 138109, 83859,
    37709, 81448, 93813, 119182, 101790, 85686, 138608, 83923, 25713, 211991, 66245, 137876,
    67173, 111375, 84358, 132605, 81605, 39694, 24253, 80924, 39355, 114439, 77541, 31946, 66896,
    156227, 87677, 66384, 88587, 212006, 177841, 207763, 94504, 69471, 99128, 210912, 212016,
    212047, 139480, 212059, 207810, 113930, 209801, 139554, 116109, 84446, 212074, 212094, 84488,
    212105, 212120, 212129, 90602, 212144, 212164, 212180, 212199, 212217, 204263, 183973, 183997,
    212230, 87850, 148973, 212248, 208087, 212271, 212283, 100149, 82792, 81667, 212300, 79088,
    212313, 26214, 212331, 79124, 81768, 212346, 70719, 212361, 113318, 162115, 59307, 95086,
    212374, 212388, 212411, 95120, 86115, 71046, 212427, 212441, 212451, 145626, 208292, 212475,
    44870, 71276, 71292, 90771, 212483, 182371, 212511, 86521, 146185, 84722, 95452, 88636,
    212515, 87954, 212528, 212554, 212566, 212586, 17759, 87981, 212602, 153663, 149898, 84799,
    212610, 86561, 212639, 212650, 212665, 212683, 81838, 212697, 212716, 153394, 86136, 212731,
    150098, 152412, 212749, 88005, 72376, 212757, 84834, 143685, 84858, 212770, 212794, 81852,
    79455, 212804, 144056, 212825, 212840, 154834, 33023, 33038, 212849, 18776, 212879, 212885,
    96229, 212900, 212920, 212939, 60779, 146545, 146563, 212945, 153849, 212962, 212980, 213004,
    96515, 213011, 61240, 30710, 213037, 163277, 96783, 201994, 213045, 37514, 141265, 141290,
    213062, 155019, 213076, 88049, 84980, 150790, 206885, 86609, 81966, 213089, 213109, 213135,
    213140, 213152, 141521]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [153868, 73448, 213170, 88083, 153676, 88098, 213193, 213212, 213226, 97430, 213238, 213248,
    143829, 213265, 205366, 213294, 213303, 213316, 202404, 210989, 213343, 210546, 213354,
    196035, 142116, 213367, 213377, 142162, 213395, 213421, 199596, 213424, 27095, 88175, 47560,
    88204, 151398, 206697, 213445, 85131, 85143, 85154, 74650, 213464, 208919, 213483, 213491,
    126485, 213513, 213529, 86251, 213550, 151749, 213561, 213571, 47734, 213593, 74798, 213604,
    213616, 88256, 52702, 88290, 213633, 88837, 75148, 213658, 133504, 82003, 133578, 133590,
    213672, 85285, 75373, 63054, 191582]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [88355, 22272, 88373, 29823, 29849, 131332, 37557, 22375, 37828, 27495, 27477, 40908, 75511,
    9243, 40892, 9223, 75602, 100654, 85424, 75791, 31110, 34783, 146661, 76434, 85372, 80324,
    75561, 27634, 203548, 113788, 114066, 88656, 85878, 206987, 109753, 38339, 83224, 88913,
    63293, 27950, 88694, 91694, 100795, 91734, 99932, 86796, 83191, 35368, 137336, 213692, 34893,
    51701, 77188, 37899, 41187, 80421, 34519, 213711, 88946, 53920, 200892, 85864, 63769, 203604,
    55534, 41135, 100361, 50922, 41648, 86776, 51659, 10008, 80388, 76213, 213716, 213738, 137976,
    11550, 87144, 192100, 102615, 205678, 86430, 13377, 132469, 114645, 106809, 99100, 76017,
    27736, 34265, 56173, 80801, 203842, 90968, 81119, 206351, 138357, 2305, 84142, 28493, 137483,
    85611, 197700, 86407, 121185, 92843, 48717, 85486, 2752, 213756, 93167, 83724, 93845, 88736,
    88764, 86373, 87615, 84342, 102783, 213769, 84001, 80313, 37602, 147011, 81150, 65725, 82580,
    101549, 102877, 87392, 207125, 48665, 213777, 36009, 57168, 138391, 198170, 138473, 85646,
    101692, 213802, 115244, 134257, 106253, 14717, 144760, 13673, 87582, 213817, 86440, 136308,
    24724, 89054, 89066, 89073, 85996, 67472, 82724, 32657, 213824, 101928, 213843, 198476,
    182075, 139790, 70512, 213858, 208225, 213879, 17148, 87929, 213895, 84713, 213910, 208436,
    88619, 123653, 204523, 210441, 157745, 213928, 84814, 86582, 95590, 88813, 213944, 213961,
    18438, 179207, 213981, 203516, 199431, 206573, 191188, 74630, 113515, 21984, 209019, 80133,
    75266, 142987, 49440, 118871]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [37170, 30930, 37303, 49462, 9095, 22367, 30954, 22563, 22340, 50751, 37663, 129409, 114055,
    50232, 37873, 27697, 35513, 48313, 10669, 88456, 63575, 111065, 173198, 63852, 37623, 35630,
    203326, 88942, 31533, 197758, 210701, 14561, 43446, 112699, 88706, 115316, 101815, 34015,
    202721, 12881, 105841, 110482, 213995, 69986, 198653, 214006, 199372, 110947, 88827, 208934,
    117716]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [38259,37170,2]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [9095, 37303, 22367, 78, 63131, 49462, 114055, 48149, 50751, 102196, 82075, 63156, 27697, 55067,
    76101, 38383, 100239, 64043, 54885, 50232, 27922, 83254, 80547, 31009, 63493, 63530, 63575,
    88456, 64071, 82554, 57663, 22488, 24261, 101395, 119741, 88942, 214023, 64261, 86988, 214046,
    87259, 2837, 88706, 115316, 59015, 82330, 48391, 23887, 56183, 35630, 76481, 76848, 84126,
    65341, 81200, 101554, 54424, 135239, 112699, 83960, 87584, 43881, 49957, 67552, 32156, 67590,
    106859, 210929, 211699, 79114, 214048, 214067, 74363, 110947, 88827, 208934, 75157]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [9079, 27594, 78, 82075, 30954, 33570, 31029, 196, 63156, 75503, 54885, 27697, 76101, 55067,
    80216, 37663, 38383, 75659, 63530, 83254, 10127, 50232, 88456, 35513, 83734, 86875, 64071,
    64410, 214091, 102676, 34279, 80352, 80547, 11049, 51064, 119741, 88942, 203326, 65699, 65261,
    81200, 214046, 57927, 41803, 115316, 15094, 39677, 53533, 32156, 144816, 48391, 76615, 83338,
    131787, 31533, 64875, 87163, 28880, 207176, 101554, 64980, 85954, 136706, 87259, 67649, 66121,
    143352, 214099, 135239, 84232, 67037, 28331, 87584, 12923, 67552, 67590, 116020, 210929,
    204072, 214112, 214143, 214151, 214163, 79114, 214048, 72419, 214182, 214204, 79499, 214208,
    74363, 214237, 85110, 110947, 88827, 85268]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [2, 38259, 9079, 34152, 9113, 22272, 22393, 22340, 22375, 29849, 27477, 75511, 63259, 27495,
    63131, 144816, 9243, 9223, 40924, 80324, 63324, 53977, 27634, 196, 86776, 31029, 34783, 63629,
    35513, 34247, 86827, 28117, 27950, 113788, 9938, 34279, 203548, 85864, 10867, 31452, 64251,
    85906, 34481, 214243, 55067, 85878, 83254, 63893, 80313, 64514, 34519, 31118, 38398, 51659,
    84066, 10915, 80672, 132264, 137777, 37663, 80396, 27736, 81031, 83734, 76615, 63852, 28432,
    145511, 102615, 41648, 137483, 29007, 31890, 181659, 65958, 138266, 144760, 145573, 77673,
    85996, 67590, 99100, 28129, 80421, 81055, 83338, 56173, 81060, 80801, 84126, 65341, 65800,
    11724, 87425, 138473, 147531, 66121, 135239, 147999, 14717, 84298, 38903, 67037, 28331,
    138297, 136308, 90328, 81529, 89066, 84342, 15094, 3106, 131884, 67552, 32156, 25058, 204404,
    84814, 86582, 140556, 84930, 46208, 145220, 214259, 79499, 72559, 152457, 153953, 150515,
    214280, 124937, 214296, 214307, 214322, 8666, 214350, 73590, 61731, 79885, 27066, 214360]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [37828, 91386, 30930, 29962, 75551, 34307, 145492, 53920, 9453, 63293, 137201, 64561, 99674,
    49627, 10132, 10061, 127578, 192100, 143198, 177221, 109998, 48286, 27955, 27876, 41187,
    214382, 100601, 163130, 87392, 101692, 144920, 32018, 112691, 41803, 41886, 77905, 14151,
    14161, 157745, 213961, 140840, 214385, 144667]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [9146, 127042, 50765, 80235, 30930, 29962, 22733, 86647, 145492, 34307, 31479, 35388, 10490,
    9453, 63293, 80457, 10132, 63734, 31799, 10061, 40877, 27955, 31255, 28710, 28757, 153558,
    131832, 137683, 137730, 54447, 32299, 101692, 32018, 112691, 41803, 77907, 14151, 14161,
    157745, 18193, 84926, 214415, 144667, 73568]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [37828, 78, 91386, 75551, 80235, 63293, 214431, 80547, 34893, 9453, 80457, 86875, 88694, 64561,
    76301, 49627, 63734, 119741, 214382, 192100, 101554, 48286, 41187, 88913, 10741, 86307, 82580,
    147291, 87392, 4383, 101692, 115316, 87584, 147720, 77905, 213961, 84926]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [9146, 127042, 78, 29962, 75551, 30930, 80235, 131655, 86647, 86875, 10490, 9453, 35388, 80457,
    63734, 76301, 192100, 101554, 137683, 27876, 86307, 145541, 147291, 137730, 54447, 153623,
    78526, 14151, 14161, 77148, 123856, 140414, 84926, 152800]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [88355, 88373, 63156, 63145, 63131, 27594, 78, 37828, 27477, 33570, 82075, 27697, 75602, 75511,
    34753, 54885, 27922, 38339, 63168, 75771, 80324, 100654, 63229, 75659, 38383, 22753, 55067,
    50232, 63530, 75561, 63705, 75791, 63467, 76101, 88656, 85878, 9825, 80421, 88694, 88942,
    31009, 83224, 63571, 88400, 76615, 88456, 64071, 64261, 63493, 88385, 64043, 76386, 76481,
    48391, 86875, 88913, 63832, 64410, 37325, 86796, 83254, 200892, 51701, 77188, 63769, 83734,
    41187, 64162, 56183, 83360, 86909, 33684, 64461, 99932, 102615, 83191, 76035, 82227, 119568,
    31653, 40430, 86430, 86776, 80547, 76365, 119741, 83381, 34519, 84092, 98492, 31533, 87108,
    76848, 65020, 89617, 65100, 65143, 66482, 65699, 65725, 65231, 65740, 65261, 192100, 65496,
    88473, 210043, 57422, 115466, 87373, 55998, 81055, 76434, 86988, 81119, 206351, 66479, 65689,
    51753, 12997, 12257, 65341, 81200, 87392, 82412, 85611, 86407, 87259, 84207, 66833, 213756,
    87505, 88706, 67957, 12672, 115316, 130098, 115365, 67103, 87584, 86373, 211688, 89035,
    175450, 77721, 86450, 86473, 67472, 77086, 67566, 67590, 80402, 85864, 64184, 80801, 64776,
    64875, 78001, 87163, 64940, 28880, 84126, 207176, 84142, 81219, 101554, 64980, 65600, 92327,
    85486, 2752, 68541, 98984, 83724, 84232, 88736, 87540, 106253, 88764, 87287, 66955, 78391,
    68689, 66204, 68125, 214435, 83960, 67010, 67037, 86440, 42807, 12732, 81460, 87615, 81480,
    89054, 89066, 89073, 80996, 51639, 77728, 211419, 67366, 12923, 82724, 77861, 58649, 77905,
    32156, 87737, 69424, 32657, 214451, 82774, 84509, 87791, 87812, 69866, 214470, 214494, 84518,
    214506, 214143, 70407, 70512, 81736, 79114, 213879, 94760, 70801, 214517, 95310, 59675, 84713,
    214048, 90791, 86542, 213928, 214537, 214552, 72024, 95590, 87992, 72339, 72419, 88813, 79380,
    213961, 132989, 79499, 18438, 73888, 99447, 74363, 214567, 214237, 88149, 88186, 85110,
    211604, 211002, 88827, 214584, 142754, 75157, 209019, 80133, 75266]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [22375, 82046, 102196, 37303, 29823, 80216, 22367, 37557, 114055, 49462, 40908, 9243, 40892,
    100239, 214091, 41135, 101395, 83578, 214023, 50922, 9223, 80250, 31110, 27950, 59015, 87582,
    55076, 144444, 56173, 91783, 43096, 41648, 54424, 87233, 57168, 92971, 77006, 101692, 93224,
    14717, 106859, 210287, 208267, 213893, 210441, 214597, 157636, 60178, 62467, 47428, 119487,
    110947, 118871]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [22375, 29849, 27495, 22272, 75850, 40772, 80216, 37557, 63785, 75503, 196, 9243, 203548, 9223,
    85372, 27634, 27950, 41135, 83129, 85424, 31110, 50922, 63295, 113788, 63712, 35368, 85996,
    80352, 37899, 214243, 213711, 214611, 138357, 87269, 28331, 84392, 80396, 80313, 10127, 76239,
    83338, 56173, 81060, 64613, 83798, 41648, 65510, 84152, 57168, 138473, 78381, 14717, 144760,
    13675, 87582, 84342, 15094, 84426, 213824, 214112, 214151, 84599, 214637, 213893, 84814,
    86582, 214644, 179207, 18458, 214661, 74630, 153888, 118871]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [75436, 82046, 27919, 40772, 29823, 37303, 80216, 63109, 52730, 22367, 75889, 37557, 63785,
    80250, 63362, 82057, 50256, 83578, 41135, 49462, 76239, 55666, 50922, 55076, 31110, 101410,
    64566, 64613, 104604, 82275, 57312, 66915, 100071, 82490, 80313, 55941, 28045, 56014, 54424,
    65510, 81333, 77006, 101692, 68141, 67043, 87582, 67456, 69323, 69328, 87703, 210287, 69806,
    82803, 87916, 70769, 213893, 87948, 95504, 86592, 60178, 47428]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [82046, 40772, 75850, 63109, 80216, 75503, 196, 9243, 63785, 80340, 83129, 76095, 86801, 37840,
    63362, 75857, 63712, 80250, 85438, 85372, 80352, 28045, 63952, 83579, 55076, 63295, 22730,
    80396, 55941, 10127, 31447, 80575, 64566, 159031, 56542, 65510, 84152, 87269, 66915, 84313,
    68441, 82490, 80313, 76239, 56014, 83338, 56173, 81060, 83550, 76818, 35368, 64613, 64796,
    82539, 80847, 83798, 41648, 57168, 101692, 84280, 14717, 78483, 68141, 67273, 84342, 81016,
    84392, 67456, 84426, 69328, 87703, 210287, 214112, 87794, 214684, 84599, 70610, 70769, 82858,
    87948, 84814, 86582, 84926, 60178, 72526, 18458, 74571, 74630, 118871]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R00.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo6R00NegZ_c80` for the quad geo6r00neg z case. -/
noncomputable def quadGeo6R00NegZ_c80 : List Nat :=
  [22272, 40772, 34152, 29849, 80216, 78, 27495, 63131, 50727, 27594, 80235, 75511, 75551, 80340,
    63156, 31029, 75503, 196, 75850, 9243, 54885, 27697, 40327, 83129, 22684, 33570, 80324,
    214698, 85372, 63201, 63168, 63259, 63279, 76095, 27922, 75771, 38383, 38339, 76101, 63734,
    80421, 63324, 131655, 88656, 64043, 100654, 86776, 63705, 80396, 76615, 85424, 85878, 38317,
    80313, 88694, 64745, 55067, 80352, 80457, 83191, 63571, 63712, 83296, 85864, 10127, 76239,
    84066, 75791, 307, 83224, 83254, 63625, 80547, 76035, 64071, 38453, 64461, 63868, 28129,
    77188, 63769, 64251, 34519, 55389, 83315, 83734, 37899, 76812, 119741, 76434, 76818, 82227,
    83579, 85906, 76481, 145511, 86047, 83618, 40430, 154001, 102615, 57927, 85996, 86875, 81055,
    83338, 81060, 35368, 163431, 64410, 76301, 84092, 86060, 65740, 65261, 81200, 41648, 132264,
    137777, 83703, 214046, 32306, 66750, 57408, 130098, 84392, 57562, 67552, 67590, 200892, 55984,
    56674, 56173, 64514, 10675, 10747, 86307, 64613, 65020, 64776, 81119, 65699, 65725, 65268,
    80881, 64940, 84126, 65341, 192100, 80908, 83798, 101554, 87392, 4383, 80672, 86094, 83828,
    65510, 85954, 87259, 87269, 83724, 78526, 86440, 86373, 84313, 15094, 84001, 67472, 77086,
    40562, 77905, 32156, 25058, 31011, 51127, 80801, 31811, 83381, 76188, 64796, 64875, 65160,
    78001, 81150, 82580, 12257, 84142, 145541, 65401, 65800, 66589, 87425, 65479, 84152, 57168,
    132315, 121604, 66601, 147531, 153623, 85486, 81419, 66121, 78381, 84232, 83947, 84280, 14717,
    58535, 145030, 144760, 84298, 145573, 214435, 83960, 67010, 67037, 81460, 81500, 67242, 89054,
    77673, 81529, 84342, 80996, 67305, 3106, 84026, 82724, 77148, 84426, 84449, 214112, 44100,
    87812, 84518, 214143, 214151, 214684, 84599, 79114, 149399, 84651, 87929, 70831, 70835, 84677,
    84698, 84713, 214714, 86542, 123856, 71793, 213928, 149938, 84814, 86582, 72024, 87992,
    214730, 72178, 84818, 72419, 84926, 84930, 145220, 79499, 18458, 153953, 73030, 214737, 79720,
    73370, 61731, 79885, 214754, 27066, 85813, 85089, 47459, 214661, 85110, 74630, 136038, 75157,
    85219, 85260, 80133, 75266, 80160, 85268, 118871]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -3, -4) (1, 1, 0) quadGeo6R00NegZ_c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [38259, 88355, 9079, 9113, 22375, 75561, 27477, 75602, 9223, 63229, 63293, 88913, 213711,
    118011, 31118, 27634, 113788, 41187, 214243, 86338, 203548, 48391, 63785, 207176, 147291,
    86407, 38852, 106253, 115316, 89066, 39677, 67456, 153976, 88813, 213961, 132989, 179207,
    153888]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [38259, 27432, 9079, 30930, 35489, 86647, 9113, 22393, 85324, 27477, 27634, 34481, 31118, 76833,
    214243, 76071, 40341, 38442, 137683, 11724, 121214, 34279, 85528, 203548, 37873, 28432, 83398,
    85564, 64724, 144281, 65813, 85950, 38852, 11949, 138473, 84266, 36492, 67456, 105846, 131884,
    145170, 72526, 124937, 153888]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [38259, 88355, 34753, 75561, 27477, 83112, 63229, 55584, 64261, 27800, 31653, 63295, 27634,
    56183, 64566, 64595, 56542, 87233, 86338, 75602, 28045, 48391, 41187, 76251, 83398, 80667,
    86407, 87505, 84267, 57509, 115316, 68689, 67273, 89066, 67289, 87358, 67456, 153976, 105846,
    59826, 214048, 71777, 71962, 95623, 88813, 79380, 72526, 88827]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [38259, 27432, 9079, 35489, 75561, 9113, 54812, 85324, 63295, 83112, 291, 38398, 9941, 63229,
    27800, 63929, 76249, 64261, 34279, 75659, 76833, 76071, 40341, 85950, 153000, 153976, 48391,
    63832, 83398, 38442, 137683, 65813, 38657, 86407, 11949, 138473, 84267, 57509, 67273, 67289,
    67417, 67456, 71777, 95623, 132989, 72526, 124937, 79640, 214781, 73310, 73881, 137087,
    153888]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R00.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,7,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,5,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,7,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,5,-8) (1,1,0) R00.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,3,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,3,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,1,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,3,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,1,-8) (1,1,0) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,1,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,7,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,5,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,7,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,5,-8) (1,1,0) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,3,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,3,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,1,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,3,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,1,-8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,1,-4) (1,1,0) R00.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,-1,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,-3,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,-1,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,-3,-8) (1,1,0) R00.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-1,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,-5,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,-7,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,-5,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,-7,-8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-3,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-1,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-3,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-1,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-3,-8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-1,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-5,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-7,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-5,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-7,-8) (1,1,0) R00.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-3,-4) (1,1,0) R00.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,7,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,5,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,7,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,5,-8) (1,1,0) R00.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,3,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,3,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,1,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,3,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,1,-8) (1,1,0) R00.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,1,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,7,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,5,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,7,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,5,-8) (1,1,0) R00.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,3,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,3,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,1,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,3,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,1,-8) (1,1,0) R00.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,1,-4) (1,1,0) R00.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-1,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-3,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-1,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-3,-8) (1,1,0) R00.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-1,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-5,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-7,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-5,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-7,-8) (1,1,0) R00.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-3,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,-1,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,-3,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,-1,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,-3,-8) (1,1,0) R00.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-1,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,-5,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,-7,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,-5,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,-7,-8) (1,1,0) R00.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-3,-4) (1,1,0) R00.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-1,-2) (1,1,0) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (0,1,3) (0,0,-1) (1,1,0) R00.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (0,1,3) (0,0,-1) (1,1,0) R00.union 0 :=
  done0

end Sun273568.Quad.Geo6.R00.NegZ
