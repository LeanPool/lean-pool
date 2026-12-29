/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R06Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R06.PosY
/-- Packed bitset 0 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask0 : Nat := sunMask% [
  "184004fffffff888fa7232a35800209f001032f622322223988888900060111915500f2010f204f222fffa",
  "22afffffff3100f811001f115111f010f2f001f0f23222ffffff848010222222abafaf840004444464ffff",
  "ff511f1189afacf222ff88888f2332f2f00408262a3f22e322a010f2f000f0622222680020a44050bfaaaa",
  "2f222ba00100644665b99b9da0000ffffffff2f2ff6c44cf2f0020f00018f0443f8cccf9889efafeaefaeb",
  "affbc88cf88e8cf9fbaefaabaefb9f9df9ccccfc999df98a8ff9cfeefcfaaeff888cff8b9cf8999df9f88c",
  "fff1d9d5f154f6ffcff4fffffff94024f54014f3f226f3622ff36f67fdccecf3d915f9f88cf57f15f76aff",
  "fb509ff14026ffc20cf5401f33ff3f801cf2f28cf2eeeeee480e20951d116e6e66333f37840d2f011c2011",
  "1d99000c0000ae20f22eff6e6fef010da0540c080f0c3f0044208014f2f226f2f22ef24a042284fc10222e",
  "f2222623f02404000420777f77200404202e30f2a6ff48058f41f420f2f6fa20051fffffffb2fff2f10fff",
  "722322ffffff951111b22b2f322f23900100300120119d11ffffff98ab88f22bfff8018f1101201801f83f",
  "011f004011a33af3f480f1fa22334f403ff44455622233ffffffc44fff080031119911g13/aeaff08f09f0",
  "30835504019g114/eccfeffffffff888faeeefeed9b9bb8c88bbffffffeaaafb8c8aaa8888aafdddffffff",
  "ff88baeafaaaffcf88afffffff98f8fafffffff46f22f471f2f420f2f63222fffffffc3012f622a6f73333",
  "f62a22ffa8eafffffff46482ff6646f6fffffc218ff7ff62f4201affffff1042209472f2fffffffbfaba59",
  "533194ff183262263266a3d1531f10422815fb11104300106f00faffff18438f1142205f52083ff23g223/",
  "aa7af2fa62f2ffffff6e6666ee66766f6e762a6af3ba6222aaeaaf7f7f7f2f62222fe222fa62g14/3a622a",
  "2a62ff24f920a490f3f4c4f466e7ff7c8034a680b0aebaef26fa23e4c02f24a020359ff1248f6224a22ffe",
  "a2ff2c80af3d9131ffffff24903f1240419111f3f000f462b632480f20c4001022222226a2238000210000",
  "f09f9999200000403200f333ffff009f110ff110020800811g217/"]

/-- Packed bitset 1 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask1 : Nat := sunMask% [
  "104004fffffff888fa7232235800209f001032f622322223988888100060111915100f2010f204f222fffa",
  "22afffffff3100f811001f115111f010f2f001f0f23222ffffff840010222222abafaf800004444464ffff",
  "ff111f1189afacf222ff88888f2332f2f0040826223f226322a010f2f000f0622222680020a44050bfaaaa",
  "2f2223a00100644665b99b9d20000ffffffff2f2ff6c44cf2f0020f00018f0443f88ccf9889efafaaefaeb",
  "affbc88cf88e8cf9fbaefaabaefb9f9df9ccccfc999df98a8ff9cfeefcfaaeff888cff8b9cf8999df9f88c",
  "fff15155f154f6ff4ff4fffffff94024f54014f3f226f3622ff36f67fdccecf35915f9f88cf57f15f762ff",
  "fb509ff14026ff420cf5401f33ff3f801cf2f20cf2eeeeee480e20951d11666e66333f37840d2f011c2011",
  "1d11000c00002e20f22eff6e6fef010d20140c080f0c3f0044208014f2f226f2f226f24a042284f4102226",
  "f2222623f02404000420777f77200404202630f226ff08058f01f420f2f6fa20051fffffffb2fff2f10fff",
  "722322ffffff95111132232f322f23900100300120111d11ffffff98ab88f223fff8018f1101201001f83f",
  "011f004011a332f3f000f1f222334f403ff44455222233ffffffc44fff000031111911g13/aeaff08f09f0",
  "30035104019g114/eccfeffffffff888faeeefeed9b9bb8c88bbffffffaaaafb8c8aaa8888aafdddffffff",
  "ff88baeafaaaff8f88afffffff98f8fafffffff46f22f471f2f420f2f63222fffffff43012f62226f73333",
  "f62222ffa8eafffffff46402ff6646f6fffffc218ff7ff62f4201affffff1042209072f2fffffffbfaba59",
  "533194ff1032622632662391531f10422015fb11104300106f00faffff18438f1142201f52083ff23g223/",
  "aa72f2fa62f2ffffff6e6666ee66766f66762a62f3ba6222aaeaaf7f7f772f62222f6222fa62g14/3a622a",
  "2a62ff24f120a490f3f4c4f466e7ff7c8034a68030aebaef26f223a4c02f24a020359ff1248f6224a22ff6",
  "a2ff2c80af359131ffffff24903f1240419111f3f000f4623632480f208400102222222222238000210000",
  "f09f9999200000003200f333ffff009f110ff110020800011g217/"]

/-- Packed bitset 2 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask2 : Nat := sunMask% [
  "ffffeg21/cf6cffeffeffffff7fff379fcfeabfffff1fdf1fdfffe5ffff2fffffffffefafffffffbffff81",
  "g117/efffbg23/e3g16/99fdffffffffdfdfffeg17/dddfffffffffa8b9fff5ffffffffafbeg16/8cffag1",
  "7/9f9fffcffcff9fffffcg20/cffffbdfffffdffffecg47/37fffefeffffffeg10/eg16/bfffff737ffeba",
  "efffbg116/bg19/ef2fbffffaffffff7fff7fffffafbffffb7fff7fffefefffff3affffffffefafffff3ff",
  "fffff3feg33/bffbffffffff7fff7fbfffacbffffc1fff1g10/bag11/ef1fffb59ff9fc3ff1fffffeffafb",
  "g17/c8ffffeeg20/effcffbg23/bff9ffff99ffffccg142/bbffbfbbfbfffffffffbfbffffff9fbbffffdg",
  "11/bbfaffffffdfcg14/eg10/eg28/eg11/bffffbaffffbag10/e6cffff67g11/cfffff7ffffedg11/efff",
  "fbg16/d33dfffffag11/bfffffffff2g12/cfffefaaffffffffdb8ffffbg257/77g13/7ffff7fffbfbffff",
  "ff7fff7g10/7f7g21/bbf3ff7ffffffffbfb7g20/bfa2f2fffffffffbfbffeaag13/efefe7ffb33fffffff",
  "ffabff3fb337ffffff2ffaffffffefbf9g26/3ffffff7fffffbfafff6fbffaffffffffefffffbfb3g24/bf",
  "ag219/"]

/-- Packed bitset 3 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask3 : Nat := sunMask% [
  "g71/dg152/bg24/7g28/dfdg21/ddg11/9g16/bg45/dffdffffffffdg20/dfffffdfffffdg107/bg122/bg",
  "23/bg23/bfffff7fff7g29/7fffffffbg35/bg29/7fff7g25/5ffff5fffdff3ff1ffffffffbfbg48/dg26/",
  "bff9ffffddffffddg146/bg23/9ffbffffdg21/dfdg78/bg11/7g47/bg77/bg296/7fff7g37/3g119/bf9g",
  "93/bfbg219/"]

/-- Packed bitset 4 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask4 : Nat := sunMask% [
  "g224/bg24/bg65/bg14/bfbg21/bg29/bg92/3g53/bg122/bg23/bffffbffffff7fff7fffffffbffffb7ff",
  "f7g29/7fffffffbg35/bffbffffffff7fff7g13/7fff7g34/bff3ff3ffffffffbfbg51/bg23/bffbg158/b",
  "ffbfbfffffffffbfbffffffbffbg95/bg10/bbg11/7fffff7g41/bg25/bg11/bg39/bg283/7g12/7fff7g1",
  "2/7g24/3g11/bfb7g20/bff3f3fffffffffbfbg39/bff7ff77fffffff3ffbffffffffbfbg26/bffffff7g1",
  "1/7fbffbg17/7g24/bfbg219/"]

/-- Packed bitset 5 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask5 : Nat := sunMask% [
  "g249/bg64/bbg16/bg192/7f7fffbg122/bg23/bg23/bfffff7fff7g29/7g43/bffbg26/7fff7g10/bg14/",
  "bfffffbfffffbffbffffffffbfbg51/bg23/bffbffffbbg152/bg23/bffbg16/bbg89/bg11/7fffff7g41/",
  "bg77/bg296/7fff7g12/7g21/bff3ff7ffffffffbfb7g20/bff3f7g39/3g10/bbff3fbb77ffffff3ffbg56",
  "/7g22/7g24/bg221/"]

/-- Packed bitset 6 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask6 : Nat := sunMask% [
  "g26/dffdg24/bfffffbfdf9fdfffffffffbg24/d9g146/3g65/bbffff7g10/bg45/dffdffffffffdg20/df",
  "ffffdfffffdg95/bg11/bbffffbg116/bg21/3g25/bfffff7fff7g11/bg17/3g46/bg20/bffffd7fff3g10",
  "/bbg13/1fffb5fffdfd3ff1ffffffffbfbg48/dg26/bffbffff99fffffdg142/bbffffbg21/9ffbffffdg1",
  "1/bbg10/dg78/bg11/7dg23/7g22/bg16/d33dg27/7g18/bg10/bg264/7g31/7g39/bf3g13/b7g22/b3f7g",
  "40/bfffffffffbbff7fbb77ffffff7g13/dg93/bg221/"]

/-- Packed bitset 7 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask7 : Nat := sunMask% [
  "ffeeg10/aafaffffffffeffefff7f6fff6f2fff3f7ffaefeffb2f2fffbg11/2g10/aag11/affffa6g10/bb",
  "fbffeffeg12/affafaffbaeabfffffafaaeeeffefeg12/afeg15/effefefffeefaffeffffffefbfb2f2g14",
  "/bbfffffb72g12/bfbbff6fe677bffbffefeeg20/afb2e2fffb7fffffffffeeffafbeffffeg15/bffeffff",
  "beffbfffffbfbfffeffeffbg11/eg11/effefffffeg11/eg16/effefffffffffbg17/7g10/effefffbg13/",
  "7g15/7f6fffbg17/ef3fffef2g17/3fffe67bfff77afffefaffeffbfffffeffeeffffef2ffffffefffefaf",
  "fff2fffe6faffeffffffffbfbffag14/affebffffaffbffe7fff7fffafeebffffb7fff7fffefeg15/afeff",
  "fff6affffff3fag33/bffb7fffbf7f3fff7fbfafeeffaffb3fff7g25/bfbfea3ffbff3fa7ffffeeg10/a2g",
  "10/eafffff6fffff2g14/eff6ffbffbg20/bffbffefbbfffffag130/aafag12/bffbfbfffffffffbfbffff",
  "ffaffag26/efeeeg23/effff3f2ffa2f2g15/efefff6e6fff3f3ffabeeffeffeffffffffe6effff6f6g10/",
  "eg10/ag17/afag15/bffffff7bfffa66fffffbffffffffee7g11/efffeffbg10/eg10/a6g263/7ffffbf3f",
  "fffeebfebff7fff7fffffff7feff6g18/3ffb7f3fe7ffffffefbfb7f3ffe6f6fffffffffafeaff2f2ffbbf",
  "f3ffbfbefeaeg13/efefef2fe2g10/abff3fb373ffffff3ffefffffeefbfb3f3ffeag17/3f3fffaea3ff3f",
  "3afbaef2faaf2ffffffffe6effff2f3ffffffffbaffffbff3bffaff2fa7g218/"]

/-- Packed bitset 8 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask8 : Nat := sunMask% [
  "g35/efff7f3fffbffffeffefff3g17/7g10/ebg11/bfffff7g35/efeffbbfbbg11/effefeg14/eg18/efef",
  "ffeffaffeg11/2g23/bfbg14/bbg16/eg30/b7g13/affeg20/bfffffffbeffbfffffbfbfffeffeffbg26/e",
  "fffffeg73/eg17/7g21/bg122/bg23/bffffbffffff7fff7fffbfefbffffb7fff7fffefeg15/efffffffee",
  "g42/bffbffffff7f3fff7fbfffeeffffff7fff7g29/eefffbff3ff7g35/efffffag14/effeffbg26/bg11/",
  "eg131/bfbg15/bfbfffffffffbfbffffffbffbg65/7f3g15/efefff6f7fffbfbffabeefffffeffffffffe6",
  "effff6f6g21/eg17/ag25/bfffb67fffffbfffffffffe7g11/efffeg24/a6g263/7ffffbf3g12/7fff7g12",
  "/7g18/7ffb7f3ff7ffffffffbff7fffff7f7g12/bff2f2ffbbffbffbfbefeaeg13/efefeg15/eg15/3ffef",
  "fffffffbg28/3fffffb3ffff3afffef6fbffaffffffffeffffffff7g18/bfffffbfag219/"]

/-- Packed bitset 9 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask9 : Nat := sunMask% [
  "g14/eeg10/effefffffefffff3fffff7ffaefefffeg17/eg10/eeg11/effffbeg37/bffffffbg11/effeg1",
  "6/eg24/eefaffeg11/ef7g54/efeg31/7g13/bfffffffeg15/bffeffffbeffbfffffbfbfffeffeffbg26/e",
  "g76/eg20/7g144/bffffag14/bffffffffbffbffe7fff7fffafefffffff7fff7fffffeg15/efeg49/bg11/",
  "3fff7fffffeeffffff7fff7g31/3fffff3g19/aeg23/eg14/effeffbg38/eg131/efeg36/effeg29/eeg30",
  "/affeef2g15/efefffee6fffff3ffafeeffeg11/eeeffffef6g10/eg10/eg19/bg23/bfffff7fffffbg10/",
  "7g41/7g263/7ffffff3ffffefffeg17/eff6g18/3fff7f3fefffffffffbffff3ffeff6fffffffffefebffe",
  "ffffbfffbffffbefeeeg13/efefeg15/eg15/3ffeffffffffbffffbg23/3fffefafffff3affeef6ffeg10/",
  "efeffffef7g18/bffeffffag219/"]

/-- Packed bitset 10 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask10 : Nat := sunMask% [
  "g26/effffffff7fffffffffbf7ffaefffffef7fffbg11/ag10/eag11/afffffeg32/bffefbffbffbbfffff",
  "efeeefeffeg14/afeg15/effffffffeefbffeffffffffbffaf7g14/bffffffbf3g24/bffbffefeg23/beeb",
  "fffb7g13/bg26/effffbeffbfffffbfbfffeffeg14/eg14/efffffeg41/bg35/bg13/7g21/bg17/eg29/e6",
  "g11/effffeg11/eeffffeg12/eg10/eeffffeffffffffbg19/bffffffffbffffff7fff7fffffefbffffb7f",
  "ff7fffefeg15/efefffffebg46/7fffffff7fff7fffefffffffff7fff7g29/ef7g25/bbg11/bfffffeffff",
  "fag14/effeffbffbg23/bffffbffffffag130/bbfbg15/bfbfffffffffbfbffffffaffag28/eeeg28/bf7f",
  "fbbfbg15/efffffee7fffbf3ffabeg15/eeeffffeg12/eg10/ag17/ag17/bffffff7bfffaf7fffffbfffff",
  "ffffe7g15/effbg21/a7g263/7ffffbf3ffffefbffbffffff7fffffff7feff7g18/bffbff3fefffffffffb",
  "g20/bffbffaffffbbffbffbfbefeaeg13/efefef3ffbg10/efffbfbffbffffff3ffeffffffffbffbfffffb",
  "g19/3fffaeb3ffbf3affaef2ffaf3ffffffffefeffffaf3fffffffffaffffbffbbffaff7g221/"]

/-- Packed bitset 11 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask11 : Nat := sunMask% [
  "g45/bffffeffffffbg17/bg10/ebg11/bg122/bff2g23/bf3g12/bfbbg14/efeg30/bg14/bfbg21/bfffff",
  "ffbeffbfffffbfbfffeffeg29/eg17/eg47/7g53/bg122/bg23/bffffbffffff7fff7fffffefbffffb7fff",
  "7fffefeg15/efeffffffbffffffffeg33/bffbffffff7f3fff7fbfffefffffff7fff7g25/bfffffbffbffb",
  "g38/efffffag14/effeffbg23/bffbffffbbfffffeg146/bffbfbfffffffffbfbffffffbffbg28/eg54/ef",
  "ffff6f7fff3f3ffabeg15/e6effff6f7g10/eg10/ag17/ag25/bfffb77fffffbfffffffffeg16/effbg286",
  "/7ffffbf3g12/7fff7g12/7g21/bff3ff7ffffffffbfb7g20/aff2ffffbbffbffbfbefeaeg13/efefeffff",
  "2g10/efffbfbbfbffffff3ffeg37/3ffffeb3fffffafffff6ffffbffffffffeffffffff3g18/bfffffbg22",
  "1/"]

/-- Packed bitset 12 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask12 : Nat := sunMask% [
  "feeg22/eebfbbfabfbfeg10/beaffbffffffbfbbfffeaffffefbg10/abffffffffbfbbfbbfeg112/eff63a",
  "efaf7ffffff66aa67eeaafba6eaf3ffffff2ffafbb7bb736efff7bfbbg20/eeeeefffaaf3feaafbf6effff",
  "eeefbbfbfffffffffebaffffaaefbefafffffaefbabeffbbfbffbeefefffbbfffbaefffefeeffffffffbef",
  "efffbfefffbbffbfbeg12/eg29/af7fffefffbfff7fffefffbfbfffbfafffffff7fffffffbffffffeef7ff",
  "eaffffefffffff7ffffeg11/eeffffeg11/e6fffff7fffff7ffffeg11/eeffffeg12/efffffeffffefffff",
  "ffffeffefeeg16/6effffe6fff766fff76fff77f6ff676efff777ff7ff6ffef66fff7fffffffeffeff7ff6",
  "7ffffff66g15/7g23/7ffefef77ef77ffeff7ffffff7fff7fffffffffeg23/eg10/7ef77afbaf7fffffffb",
  "bbf7ffeafffeeeff76aa77fffffff7ffff2ffaf733ff7g19/aafaffabaafffafag146/bfbbfbffffffeaea",
  "fbffffffaafafbg12/eefeffffffffefeeeg20/6ef67fefbf7fffffff6fe67fffffffebafbf6fef7f7fb73",
  "f6aa6g14/6eeefffeef7ffffffffbbffffffebfebafbfffffff6fe7fbefafffffffffbfafb7ffbfbb6fffb",
  "37fa773feef3ffffff3bfafb3ffb7f32ebffb2eff3ffffffbeebff33fb73ffffff7g227/bffaf7g12/7fee",
  "ffffeff77ffe773afaf3beef63bafaff7fff7fbfeaef7feaf7g18/baeafb3aeffff6fffbbfbfffffffff66",
  "efffffffffa6baffaebaef26fa7beeeaef3ffffbffffff66afef37faffffffffeeaaff3fbb7bffffff2eff",
  "fff6eefbfffff7ffffffeebe7ffffffff7bff3aeffeba6ee73a6bef7aefef3fffffffeefefe6fef3ffffff",
  "ffeeffb7aff7bebefbe7g220/"]

/-- Packed bitset 13 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask13 : Nat := sunMask% [
  "g26/eg21/bfefffffffffbg14/bg10/ebg11/bffbg117/effffag20/affbf3g12/bfbbffffffffbfbg36/a",
  "fbg14/bg21/efffffffaefbfffffbffbffbeffeffffbg12/eg11/eg13/bffeg42/bg37/7g17/7fffbg17/e",
  "g17/eg11/e6fffff7g10/eg11/eeffffeg23/eg50/7fff7fffffef7fffff7fff7fffffeg17/efffff7ffff",
  "fff7g40/7ffffff7fff7g13/7fff7g49/bfbg30/bg14/7fffffbg23/bffbffbfbbg152/bffffbfffffffff",
  "bfbffffffbffbg28/efeg23/effffbg23/efffffefffffbffffabeg15/eeefffeeg23/ag17/bg17/bfffff",
  "ffbfffa77fffffbfffffffffeffffff7fffffffffeffbg270/7g15/7f7ffbf3fffffbbffbff7fff7g12/7g",
  "21/bfb3g11/bfbg21/affaffffbbfffffbfbefefeg13/6fefeffffag10/aaff3fbb7bffffff2g40/3ffffe",
  "bffffffafbfffeffff7ffffffffefeffffff3g17/7fffffbg222/"]

/-- Packed bitset 14 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask14 : Nat := sunMask% [
  "g26/eg21/bfag11/bbffffeffffffbg10/ebffffffffbffbfbbfeg117/affag16/bbffaffbfbg18/efffff",
  "ffbbg28/befbfffbfbg12/bg41/bfbfffeffeffffbfffffffffeffeg17/eg77/bg13/7g21/bg17/eg17/eg",
  "18/7g10/eg12/effffeg12/efffffeffffeg32/eg17/7fff7fffffeg17/eg17/efffffefffffff6g40/7g1",
  "0/7fffeg13/7g49/eg19/eefffffeg20/6ffeg26/eg161/bffbfbfffffffffbfbffffffaffag26/efefeg2",
  "4/7fffbf7g21/eg11/bf3ffafeg15/eeefffeeg23/afbg15/ag17/bfffffffbg11/bfffffffffeg16/effb",
  "g270/7feg18/bf3bfefefbffbff7fff7fffffff7feff7g18/bffbfb3fefffffffffbg23/affaffffffff3f",
  "fbfbefeaeg13/6fefef3ffbg10/ebffbfbffbffffff2g40/3ffffffbfffffafbeffaffef3ffffffffefeff",
  "ffeg16/bfffbfffffeg221/"]

/-- Packed bitset 15 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask15 : Nat := sunMask% [
  "feeg22/eeffbg18/beg12/bffffeaffffeg12/afffffffffbfbffbbfeg115/ebaffag10/eaefefaefbaffa",
  "fbg18/efffffffbbg20/efefefffaefbffeefffffffffeeffbffbfffffffffebeg32/beefefffbbffffeff",
  "ffefeeg15/bfefffbbffbfbeg48/eg11/efffbfbfffffafffffff7fffffffbfffffffefffffag12/7ffffe",
  "g11/eeffffeg18/7g10/eg12/effffeg12/efffffeffffefffffffffeg22/eefffffeg10/6fff7ffeffff6",
  "eg11/effef6eg11/effffffffefffffff6eg39/7g10/77g16/7g44/7ff77g17/7g30/7ffff777ff7g181/b",
  "ffffbfffffffbfbfbffffffaafbg26/efefeg20/eff6ffefbf7fffffffefee7fffffffefafbfffffffffb7",
  "3feg17/eeeefffeeg22/bbfbg13/eg11/bfbfbg11/bfffffffffefbfffffffffafffffbfffafffffaeffbg",
  "252/bffff7g12/7feefffffff7ffffff3bfbf7bfffffbbfaffffffffbfeaef7feff7g18/bbeaff3fefffff",
  "ffffbfbg21/bffbffffffff3fff7bffffff3ffffbffffff7fffff37fbg26/3g10/bg12/effeg13/3ffffff",
  "fffefbaffffffffef7ffffffffefefeffeg10/efffffffffbfbfffeg221/"]

/-- Packed bitset 16 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask16 : Nat := sunMask% [
  "g30/bg17/bg53/bg118/7fffbffffffff7fbbffffffffbffbg11/bg16/bg35/bbg16/bg11/bfffffbg11/b",
  "g23/bg35/bg48/bg29/bfffffff7g21/bg54/7g103/7fff77ffffff7g22/7g24/7g40/7g10/7g17/7g48/7",
  "bfbg29/bbg14/3ffbff7g23/bfffffbfbg153/bfbg12/bg71/bg23/bg11/bg53/bg29/bfffffbg11/b77ff",
  "fff7fffffffffbffffff7ffffbg278/7g10/7fffff77ffbf7bfffffbffbff7g16/7g21/bff3g11/bfbffff",
  "fffff7g11/bffbffffbbff7fff7g19/7fbffffffbg14/bfbfffffffff3g25/bg11/bff7g12/bg28/7g246/"]

/-- Packed bitset 17 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask17 : Nat := sunMask% [
  "g22/bfffdffdbfffffffffbfffffff9fdfbfffffff9fdf9fdfdfbfffff9dg10/bfffffffbffffd9g113/bf",
  "fbbffffbffffffff7f3fbfffffffbf7bg10/bbffbfbg17/7f7g10/bg16/bbbfff7g11/9g11/bfffff9dfdf",
  "fbfffffbfffffbfffff9dfffffdfdff9fffff9ffffffffdffffffffbdfffffdfdfffdfdffddfffffbfffff",
  "dg29/b3g16/dfdffdf9fffff9fff7f17fffbffffdb9fff5d77ffdb9dffddg116/df7dg14/7f5df7fffffff",
  "f7ff77fff77fffddfdffffd7f7f77fffd5fffff75ffffffffdddf5ffd75ffffff7f5dg20/7f7g21/7f7f7g",
  "10/dfd5fdf77g10/ddff7fffffffff5ffff5dfddfdffddffbffbffbf3g11/7g17/3bf7g12/9ff9ff9g20/b",
  "ffbffbffbf99f7dffdg142/b9bfbfbg11/bbffdfdfff9ff9ffffdg11/bbg10/99bfffffff9ff9g17/dg11/",
  "bbg10/bg18/bffff9g11/d9fffff5g10/99fffff7ffff99g28/bbfff5b35ffffffff7b37ff7ff7ffffffff",
  "fbffffff57ffdbbfffff9dfffffffffb9g16/bg242/7f7f77ff7ff7ff7f777f7bf7bg11/7f7g12/b37g21/",
  "bbf3f7bffbffbffbf9dffffffff7g13/bbffffbbfffffbffffdfbfffffff3f9fffbf9ffffffb3fffffffff",
  "99bf3fb93dffffff3g25/bg11/3ff7fffff7ffbfffbfbfffdffffdff9fffbf1fffffffd5ff3fffffffdfff",
  "ffff9fffdd9fdg219/"]

/-- Packed bitset 18 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask18 : Nat := sunMask% [
  "g22/bfffdffdg30/bfffbfdfdfbfffffbg24/d9g146/bg64/bbbg15/bg17/9dg29/dg10/9g17/bdfffffdf",
  "ffffdfffffdfffffbg53/dfdg10/9g16/bffffddffffdbbdfffdg170/7fff7fffff7g23/7g72/d7fff77g2",
  "4/5fffffdffdfdfffdffffffffbfbg45/dffdg26/bffbffbf99ffdffdg142/bbffffbg21/9ffbg16/bbg10",
  "/9bffffffffdffbg29/bg11/bg23/bg12/dg16/bffffff7fffffdg28/bbfffdb3dg27/bffffff7fffdbbff",
  "fffbg10/bg264/7g31/7g41/3ffffffffbffbfbg23/bbg32/bfbffffffbbfffffffffbbff3fbf7fffffff3",
  "g25/bg47/bg33/bg221/"]

/-- Packed bitset 19 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask19 : Nat := sunMask% [
  "g26/dffdg10/bfffffff9fdfffffffff9fdf9fdfffffffffbg11/bg13/9g122/bffffffff7fbg12/bg14/b",
  "fbg47/bbg16/bg17/9dg10/bg11/9ffffffdfdg27/dfffffdfdfffdfdffddfffffbg35/b3g16/dfdffffdf",
  "ffffdg16/bdfffdd77fffbbffffdg152/7fff7g13/7fff7fffff7g23/7g31/7g23/7fff7g12/d5fff7g25/",
  "dffffddffdfdfffdfffffbffbfbg30/bf7g15/dffbg23/bffbffbf99f7fffdg148/bg12/bffffffffbffbg",
  "16/bbg53/bg11/bg23/bg12/dg16/bdfffff7g34/bbffffbfdfffffffffb37g15/bffffff5g11/bg10/b9g",
  "275/7f7ffff7g12/7g38/bbf3ffffffffbffbfbfffffffff7g13/bbffffbbfffffbffffffbg22/bbffffff",
  "fffbbff3fbb3fffffff3g25/bg27/bfbg50/dbfdg219/"]

/-- Packed bitset 20 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask20 : Nat := sunMask% [
  "g22/bfffdffdg10/bfffffffbfdfbfffffffdfdf9fdfdfbfffffbdg10/bg12/d9g113/bffffffffbffffff",
  "ff7fbg12/bg11/bg52/bbg16/9g11/bfffff9dfdffbfffffbg11/9ffffffffdffdfffff9ffffffffdg15/d",
  "fffffdfdffdg42/bbg16/dfdffff9fffff9fffff37g10/bffffdfffffbfffffdg116/dg19/5g15/7fff77f",
  "fffffdffffd7f7f7fffff5ffffff5g16/7g31/7f7g21/7f7f7g12/d5fff7g12/dg18/dffdfdffdfffbffff",
  "fbfbg11/7g17/bbg14/9ff9ffdg23/bfffffbf99ffdffdg142/bbffffbg12/bg40/bfbg10/bg29/bbg10/b",
  "g18/bffff9g11/d9fffff7g11/9fffff7ffffd9g28/bbfff7bfdfffffffffbbfff7g12/bffffff5fffdbbf",
  "ffffbdg10/bg261/7fffff7ff7ffffff7f7bf7bg11/7f7g13/37g21/bbf3f7bffffffffbfbfffffffff7g1",
  "3/bbffffbbg12/bg15/bfffffff3fffffffffbfbf3fbf3fffffff3g25/bg27/bfbfffdffffdffffffff7ff",
  "ffffff5g22/df9fdg219/"]

/-- Packed bitset 21 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask21 : Nat := sunMask% [
  "g22/bffffffdg22/bfffffffbfffbfffdfbfffff9dg10/bg12/d9g113/bffbfffffbg23/bg64/bbbg15/bg",
  "17/9dfdffbg17/bffffffffdffffffff9ffffffffdffffffffbdfffffdfffffdfdfffdg59/dfdg10/9ffff",
  "fbg10/bbffffdfffffbfdfffdg136/7ff7g32/7f7fffff7g19/7fff7g72/dg16/ddg18/dffdfdg12/bfbg4",
  "5/9ff9g26/bffbffbf99ffdffdg142/b9g26/9ff9g16/bg11/99ffffffffdff9g29/bg11/bg23/bg12/dff",
  "fffdg10/bdfffff7fffffdg29/bfff7f3dg34/7fffdfbfffff9dg10/bg261/7f77ff7ff7g26/7g36/bbf3f",
  "7fffffffffbfbfffffffff7g13/bbg18/bfffffffbfffffff9fffffffbfffffffff99bf3fbf3fffffff3g2",
  "5/bg27/bfbfffdffffdffffffff7fffffffddg24/9g221/"]

/-- Packed bitset 22 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask22 : Nat := sunMask% [
  "2aee73fffffffeeeffffffff22effa26fa72ffffff3bfb73aafaff2aea7233fbf3a2eaf322faf2ffffffaf",
  "ebfaafef7f2fea7232eff237bf73aeffeef6ae7722ae6aaaafea26fe62ffffffbbff7feeeeee2aae62ffff",
  "ff6faee322aef2g12/abafe222fe6622aef23fff732ffa62f6affe77aa62afabea26faf2ffffff7fff77ff",
  "ffff6eee6637bb7326aae336aff2ffffffaeebeaa7af62f6ea7226aef622aef22efaf2ffaaf622aaf222aa",
  "fa26faffffffff3bfff3afaafa6efef633bbf332faf72feaf2ffffffaefbfaa3eff2f3fbf322fef2fbeef2",
  "2ffff2ffffff2bfaf23bfbfb2ffaf2ffffff7ffff7ebeffaabeaf23bfbf32feafbbbfaf2fffffffbebfaff",
  "eff62feafa3beeffaffe72aefa62f6ba76a6bee2a6baeff7faf2ffffffbffb77aebaeaafba62bffbfba7ba",
  "e3a6baf2fffffffeffeea7ff62aefaebafbef226ee6aaefaeafeaafef6aa6f26aafaf6fa6affffff3ffb7b",
  "eeaaea2eaeea37bb7b26aeeb26bafafffffffeabeaa7af6affffff37bfff26ae62aefa62ffab7622aa622a",
  "aeea26fae2ffffff3bfb73abaeeafaaaea3fbb7322aae3g18/e7efe633fbf32aaefa6feee66efee6f6eef6",
  "f6efe677ffff66fee6ffffff7ffff7eeeeee6eeee677fff7ffeee7g12/eeefeef7fff7g12/2abe626efe66",
  "ffffff6ffe662abaea2efa6fffffff3ffb73aabaeababaefffffffeabae32abaf2ffffffaebbeaefff626b",
  "fa622abef2a2aff3aefa62f6aa76ffffffe6eeeea7fa63ffffffbbfb73ffffffaafa6bf3bb73b3fffbaaaa",
  "f2ffffffaeabeaa3af62ffffffb2fff322be622efae2f7bb7766ee66a3aafe26fa62fffffffbfb73aaabea",
  "6eee6e33bb7366eee72faaf2ffffffaaabeaffffff22eaf262aff2bbbfffbefaeafeaafebaaaeabefaeebe",
  "faebffffffbffbfbbafbefbfaaefbbfbfbbaffebbaaffaffffffbaafefffffffbafaeabaaefa22fe632eff",
  "63f6fef722fe7f22ffeb26fef3ffffff7bff73aaffeb2afe7fffffff32ffe322fef3fffffffaffebafffe3",
  "22fe6322fef322fe6a6efaeaf6ee7eaabaea22aaeafefeeeffffff3bfbfbaaabef6eee6ef3bb7b22aaebf2",
  "aafaffffffaaabeaa3af6a22ebef22aefe2aae622eff62feab762aaa622aaaea2efb66ffffffbbfb73bfaf",
  "ea2aaa6fbbbb732faae36aaff6ffffffbfbbfbbbbf732aea6a2aaef222ae62bffb73f6eaf6ffffff32faea",
  "g12/3ffb73aaeaea2aae62ffffff66efe733bbffffffffaaabfaa3af6233ff7322fef2aeaeeabefafbf6ea",
  "762eaa62aeaaef26fe62ffffff3ffb73aebaea2faa62ffffff2eabe326aaf2ffffffaeabeaa7af6226ea62",
  "67aff2g108/33bf7f3ffb73f7bb7773bb73f3bbfbg16/7fffffff3bfb73bbfbfb33bbf333bbf3g12/b3bf7",
  "333fb7333bfff"]

/-- Packed bitset 23 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask23 : Nat := sunMask% [
  "g14/eeffffffffbfeffefffff6ffffffbfffffaffeffaffef2bg11/affef2ffffffffefffffffffbffef6f",
  "feff3g24/bffffebffe62ffffffbfffffefeeeeeffeeeffffffefefef2feg24/e662ffef3ffffff2ffef3g",
  "12/bfbffffffff3ffffff7fff7fffffff6fee67bfffffefeeg30/772ffff7ffffff3ffffbffeg15/bffeff",
  "ffffff3fffffbfaffb6ffefefffffffffeffaffffag24/2ffffbffffff2ffff7g12/bfffffbffff6ffffff",
  "7fffffeffffeafeffe7fffffefffffbffff6g18/3ffffe3g14/ee3fffe76ffffffbffefffffff3ffffffbf",
  "ff77afffefaffeefbfffffeffeeffffef2g10/eg10/eefaffef3g24/bfbfffffffebffffff7fff7fffafeb",
  "ffbfef7fff7fffefeg15/efeg13/3fbg27/bfeeffbffff7ffffff3fff73ffeeeafffeff3fff7g31/3ffff7",
  "3feffbfffffffffeefffeeg38/6ffeeg27/eg135/affeeaffaefeg17/bg11/bffffffeffeebffbg23/efeg",
  "13/bffffbffffffbffefaffbf77g12/bffeeag10/73bfafeaffefefffffffffeeef7ffef2ffffffffefeff",
  "fffff3ffef6g15/eeag15/efeffffebg11/bffffffffeeeg11/efffeffbg10/eg10/eeefffffbg118/efff",
  "ff7fffffffffafffffffeg15/afefffefefffff7fffefefffeg11/efeg11/efffafffffffff3ffff2g12/b",
  "faffeffff6g11/73bfafeb3faf6fffff7fffefef7feff6g18/3fff7e7fafffffffffbffff3ffeef6ffffff",
  "fffefeg12/bffffbafeeef2faef2ffffffefefef3g29/3ffefbg11/bg14/bffffffff3g11/3fffffbffbff",
  "3g17/3g23/7ffbg219/"]

/-- Packed bitset 24 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask24 : Nat := sunMask% [
  "g14/eeg10/effffffff6g15/efffffeg17/eg10/eg12/effffeg33/bffff3ffffffbg11/effeg14/6feg24",
  "/eef2ffeg11/ef7g42/6ffe7fffffffefeg31/7g37/bffeffffffff3fffffbfafff6ffeg61/7g23/6g20/e",
  "g20/6g41/3fffef6ffffffbg10/3g12/afffffeffeffbfffffeffefffffef6g21/effaffeg28/bffffffff",
  "bffffff7fff7fffffefffffff7fff7g21/efeg43/bfffffbg11/3fff7ffffffeffffff3fff7g31/3fffff3",
  "g19/eeg38/effeg173/efeg36/effeg30/eg30/affbff7g15/efeg11/3ffafeeffeg11/eeeffffefeg10/e",
  "g10/eg19/bg23/bg11/bg194/bg23/bg81/bfeffeg16/73ffffefffeg15/7feff6g18/7fff7f7fefffffff",
  "ffbffff3ffeff6fffffffffefeg12/bffffbefeeeffffeffffffffefefeg31/3ffeg13/bg14/bffffffff3",
  "g11/3g29/7g26/bg219/"]

/-- Packed bitset 25 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask25 : Nat := sunMask% [
  "g14/eg20/6g41/effffffffeg45/bffffebfff73ffffffbg25/efef7feg24/e6f7ffeg158/bfbg87/bffff",
  "6ffffff7g10/effffff7g16/7g18/3fffffbg20/ef6ffffffbffefffffff3g12/bfffefffffffbffffffff",
  "feffffef6g10/eg10/eeg33/bfffffffebg14/afeg11/7g21/efeg43/bffeffbg11/3fffffffffefffffff",
  "3fff7g31/3fffff3g20/eg215/efeg70/eg13/bg19/bff7g16/eag10/7fffafeeg14/efef7ffffeg18/7g4",
  "6/bg206/bfffffffeg15/afeg17/efffeg25/efffeg29/affeffff6g11/7g21/efff7feff6g18/7fff7fff",
  "eg17/eff6fffffffffefeg12/bfffffbfeeeg15/efeg31/7ffeg326/"]

/-- Packed bitset 26 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask26 : Nat := sunMask% [
  "g14/eeffffffffbfeffffffff6g12/bffefffffff7bg11/bffffaffffffffefffffffffbffef6fffff7g24",
  "/bffffebffe62ffffffbg25/efefbfeg24/e667ffef7g69/eg86/bfbg21/bffffbg54/bfffffbffff6ffff",
  "ff7g10/ebfffff7g11/bffff7g18/3ffffe7g20/e7g10/eg18/7fffffeg16/eeffffeg12/eg10/eeffffeg",
  "36/ebg14/afefffbfffffff7g21/efeg13/7g31/effffffff7ffffff7fff77ffeffeffffff7g35/7ffff7g",
  "20/eeg215/efeg29/bg11/bg28/eg33/bg18/eeag10/73ffafeeg14/eeeffffefag23/7g41/bg11/bg29/b",
  "g154/7fffffffffbfffffffeg15/bfeg11/7fffffeg17/eg11/eg41/6g12/3ffffff3fff7fffffffffefef",
  "7feff6g18/3fff7f7g32/efeg12/bffffbffeeefbfbffbffffffffefefbg29/7ffeg28/bffffffff3g11/3",
  "ffffffffbff3g41/7g222/"]

/-- Packed bitset 27 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask27 : Nat := sunMask% [
  "g14/eeg10/effefffff6g15/efffffef6g15/efaffffffffeg12/ef6ffeg32/ebffe72ffffffbg11/effef",
  "eg12/bfeg24/e662ffeffffffffaffefbg14/bffffffffbg18/efefffbfffffefeeg44/bfffffffeg33/bf",
  "afff6ffeg85/6g20/effeg17/7g23/eg15/efffffeg11/eg24/effffeg11/eeffffeg12/eg10/eeffffeg2",
  "8/bffffffffbffffff7fff7fffffefffbfff7fff7g21/efeg13/7g40/7ffffff7fff7ffffffeffffff7fff",
  "7g31/7ffff7g20/eeg38/effeg172/aefeg36/effeg28/efeg30/affbg18/efag11/3ffafeeffeg11/eeef",
  "fffefeg10/eg10/ef6g15/efag23/bg11/bffffffffeeg16/effbg21/efeg140/bg23/bg83/effeffff7g1",
  "2/3bfefefbfeg15/7feff6g18/3fff7e7fefffffffffbffff3ffeefefffffffffefeg12/bffffbefeeef2f",
  "fef2ffffffefefef3g29/3ffeg13/bg23/3g11/3ffffffffbff3g41/7g222/"]

/-- Packed bitset 28 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask28 : Nat := sunMask% [
  "g132/bfbffe3ffe63ffffffbg25/efef3feeg24/e67ffeg71/eefffeg81/bfbafeg18/bffafag21/bfbfff",
  "eg26/bfffff3ffff2ffffff7ffff7fffffebffffb7ffff7ffffffbffff3g18/3ffffa7g20/ef7ffffffffb",
  "ag17/bffffbeffffbbfffffffbfffeeffffaf3g10/eg11/effffef7g24/bfbffffffe6bg14/aeefffbffff",
  "fff7bg20/efeg13/7g19/eff6ffffffbfeffe3ffff3ffffff3ffff3ffefeg13/7fefeg25/7ffff37g35/7g",
  "57/eg66/7g29/6g23/efffff7g15/e76fffffffffefefffe6g11/73g10/7bffff73g41/7g14/bf77ffffff",
  "ffbfff7ffe62g10/73ffafee7fff7f7fbf737feeeffffefag18/7ffff27g32/afefffaebfffffffffbfbg2",
  "6/effbg21/beag21/eg14/3g11/7fffffbg17/7fffff3ffeg20/7g27/7fffffffffbbffffffeefffffffff",
  "bffffabef7fff7fffff7ffffeefffeafeg18/7fffef7ffeg137/efeg12/bffbfbbfeaeebfbffbffffffffe",
  "fef3g29/7ffeg272/bffffbbffffbffffffbffffbg21/bfbffffff"]

/-- Packed bitset 29 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask29 : Nat := sunMask% [
  "g132/bffffebffff3ffffffbg25/efff7feeg25/77ffeg158/bfbg81/bfffffbffff6ffffff7g10/efffff",
  "f7g16/7g24/7g20/ef7fffffffffeg42/effffef7g22/eg33/bfffffffebg14/afeg11/7g21/eg15/7g47/",
  "7fffffffefeg43/7ffff77g236/e76fffffffffefefffe6g11/7g17/7g42/7g14/bf77g16/62g10/7fffaf",
  "eeg14/efeffffffeg18/7ffff6g41/bg87/eg14/bg11/7fffffbg23/7ffeg48/7fffffffffbfffffffeg15",
  "/afeg11/7fffffefffeg25/eg142/efeg12/bfffffbfeeeg15/efeg31/7ffeg278/bg47/"]

/-- Packed bitset 30 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask30 : Nat := sunMask% [
  "g134/bffebffffbffffffbg25/efffffeeg29/eg160/bg92/6ffffff7g17/7ffff7g57/eg10/bg23/bg19/",
  "eg70/e7bg28/7g21/eg63/3g23/7g34/bg237/e76fffffffffefefffe6g11/7g17/77g58/77ffffffffbff",
  "fffff72g10/7fffbfffffffff7fff777g10/eg23/2g41/bg65/bg21/eg14/bg11/7fffffbg23/7ffeg58/b",
  "ffffffffeg14/bg23/eeg29/eg137/efeg12/bfffffbg56/eg319/bffffff"]

/-- Packed bitset 31 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask31 : Nat := sunMask% [
  "g134/bffebffefbffffffbg29/bfeeg29/eg160/bg24/afbg21/bfffffeg37/2ffffff7g29/bffffbg23/b",
  "g32/bg18/bffffbg90/e7bg28/7g21/eg51/7ffff7ffffff7g23/7g71/7g57/eg154/efefffe6g11/7g17/",
  "77g68/bffffffe72g10/7fffbfffffffff7fff777ffffffffefag23/2g33/efefffag11/bg31/bg23/ag36",
  "/bg11/7fffffbg23/3ffeg58/bbfffffffeg14/bbg22/eg168/efeg12/bfffffbffbg20/3g32/eg290/bff",
  "ffbg21/bfbffffff"]

/-- Packed bitset 32 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask32 : Nat := sunMask% [
  "g137/ebffe6bffffffbg25/efefbfeeg29/eg160/bg26/bg27/eg32/bffff2ffffff7g10/effffff7g11/b",
  "ffff3g24/7g20/eg10/beg22/bg24/eg12/eg53/6bg14/afeg11/7g21/efeg13/7g19/effeg17/7ffffff7",
  "ffff7ffeg50/7g237/efefffffffffefefffeeg12/bg74/bf7fffffffffbffffffeeag10/73ffafeefffff",
  "f7fff7fffefeffffefag23/7g41/bg41/bg45/eg14/bg11/7fffffbg23/7ffeg58/bfffffffeeg14/afeg1",
  "1/7fffffefffeg27/7g140/efeg12/bfffffbfeeeeg14/efef3g29/7ffeg290/bffffbg30/"]

/-- Packed bitset 33 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask33 : Nat := sunMask% [
  "7eg23/affffbefafbfffffffbfb7fbffbff3bfb7377fff7b3fbff3ffff2g21/bf776fffff7g23/bafeabff",
  "e6affffffbfff7fffeeeebbfffbfffffffffeefb3aeg21/bfffff7feg11/eeg15/efeg80/eeffffffafag1",
  "3/bbbg22/aafeg21/afbfffffffeg11/bfbfbfefeffffeffffffffag17/b3ffff2ffffff7fffffffeffeff",
  "fff3ffffff3ffeffbffff3g23/b7ffefffffffffefag16/bbg17/bffffbefffffbg15/7bafffffffffeg13",
  "/bfffffeffffeg28/7ff6ag14/bfeg11/7f37bfeg15/afeeg12/77g14/eg15/efee77fff6ffffff7ffff7f",
  "fefffffffff7fffff77ffeg36/e7feffffffeeeg18/77fff7g24/77fff7ffffeg14/effeeg127/efffffff",
  "ffbg13/eeeeefffeffffffffbbfffbfffffffbg52/7g25/aafefffa62fffffffffbf3ffafee7fffff7fff7",
  "77ffeefffaafag21/bf37g14/afag13/efffefefafbfffffffffbg21/afffffbaffag19/bfbfbfefffeg25",
  "/afffbbefef3ffffff7bfff7beffff3g11/33ffff33fefffffffffag15/bffffff7efffffeg17/bbbfffef",
  "ffefffffffbfffffeabff7g12/2fbfff3ag22/7ffff7eg11/effeag18/7effe6ffffffbbg13/bfffffff7b",
  "fbbef7baff6ffffffffbg10/bfffb7efef6fffffffffbg15/efeeeg12/bffbffbeebeebg12/6ffef37bbg2",
  "6/7efef7g243/bfbg29/bffffffbfbbffbfbffbg21/bfbffffff"]

/-- Packed bitset 34 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask34 : Nat := sunMask% [
  "g134/bffebffe6bffffffbfff7fffeeeeg16/efbfeeg29/eg112/eg47/aafeg21/afbfffffffeg11/bfbfb",
  "fefeffffeg27/3ffff2ffffff7g10/efffffbffffffbfffffbffff3g23/b7g31/bbg17/bffffbefffffbg1",
  "5/7fafffffffffeg13/bfffffeffffeg28/7ff6ag14/bfeg11/7g21/afeg13/77g34/7ffff6ffffff7ffff",
  "7ffefffffffff7fffffffffeg97/77g23/effeg152/eeefefffeg13/bfffffffbg78/bbfffffafafffffff",
  "ffbf3ffbffe7fffff7fff777ffefffffefag21/bfb7g30/efffefefafbfffffffffbg21/afffffbeffbg19",
  "/bfbfbfeg29/affffbefef3ffffff7bfff7beg16/33ffff3bfefffffffffag15/bg32/bbfffffffeg14/ab",
  "g17/bffffeg27/7g138/efefeg12/bffbffbefbfebg17/3g29/7efef7g275/bffffffbfbbffbffffbg21/b",
  "fbffffff"]

/-- Packed bitset 35 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask35 : Nat := sunMask% [
  "g137/ebffefbffffffbg11/bbfffbg12/b3feg21/bfffff7feg185/afbg19/bfbfffffeg37/3ffffff7g16",
  "/3ffffffbfffffbffffbg23/b7g50/bg11/bg15/7g65/7fffbg66/77g34/7ffff7ffffff7ffff7g18/7g71",
  "/7g212/efefffeg21/bg79/efefffaf2fffffffffbf3ffffff7fffff7ffff77ffffffffefag21/bf37g34/",
  "efffag11/bg31/bg21/bfbg31/bffffbffef3ffffff7bfff7bg23/33fefffffffffbg15/bg41/eg18/7g47",
  "/7g140/efeg12/bffbffbffbffbg17/3g29/7ffeg277/bffffffbfffffbffffbg21/bfbffffff"]

/-- Packed bitset 36 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask36 : Nat := sunMask% [
  "g25/afffffffffbfffffffbg16/77fff7b3ffff3ffff2g25/6g37/effffffffbg11/bg17/bffeg29/eg111",
  "/efffffffafag13/bg49/afbg25/efeg13/ag23/3ffffff7g16/3ffffffbg10/7g169/7fffeg53/eg13/7g",
  "33/efffff6g11/7g59/eg11/eg19/7g57/eg127/efffffffffbg13/efefefffeg21/bg52/7g32/af2g11/3",
  "ffffff7g20/afag39/efag13/efffefefag43/bg29/eg25/afffbfefef3ffffff7bfff7ffffff7g11/33ff",
  "ff33feg32/7g34/eg18/7g170/bg32/bfffffbffbg20/3g32/eg247/bg36/bfffffbffffbg30/"]

/-- Packed bitset 37 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask37 : Nat := sunMask% [
  "feg23/affffbefafbg12/bffbffffffff7ffff7bbffff3ffff2g24/7g35/bffeffffffffbffffffffeffbg",
  "17/bffeg29/eg111/efffffffbfbg13/bg25/afeg21/afbg25/efeg37/3ffffff7g16/3ffffff3ffeffbff",
  "ff3g24/7g144/7fffeg30/37g34/77g33/efffff6g11/7g59/efffffffffefeg19/7g29/7g23/eg141/bg1",
  "3/efefefffeg21/bg85/afafffffffffbf3g27/efag41/ag13/efffefefefbfffffffffbg31/bg25/efffe",
  "g25/afffbbefef3ffffff7bfff7ffffff7g11/33ffff33fefffffffffbg23/eg29/efffefffffffbfffffe",
  "fbg15/afbfffbg28/7eg15/ag18/7ffff6ffffffbbg13/bfffffff7bffbff7bfffeg29/6g42/bffbffbefb",
  "feg18/37fbg26/7efeg277/bffffffbffbffbffffbg30/"]

/-- Packed bitset 38 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask38 : Nat := sunMask% [
  "feef77g18/36effa2ffa72fffffffffbffaefaffffffff37fbffb7ffff3efaf2ffffffafefffffffffaffa",
  "fa37fff3f7ff73aeg16/baaffa26fe62ffffffbbff7feeeeee2afe72g12/b2affeg13/baff6fafeee32eef",
  "3fffffbaffafag12/afaffaaffafag18/effeffbfbbffffffffbfbffbg14/affaffeffefffffef6eff3bff",
  "bf3g36/bfaaff6efef6bbbbg10/eef6ffffffaefffff3fffffbfbfb22fef2g24/3bfbfb2ffaf2ffffff7g1",
  "1/affaf23bfbff2feaffbbfff3fffffffbffffffeff7afeafa3feeffffff7ffefag15/6bafff7fag11/b7f",
  "ffbaeffffa7ffffbfffffffff6fafffffffffeffeff7ff6ffefaeffffeffffffeeg25/7ff6affffff7fff7",
  "fefffea2ffffb7fff7f27bfef37bffaffffffffbfeff7bf6affffff77g15/6g12/7feffe7fffe6ffffff7f",
  "ff77ffeffeffffff7fffffffefeg21/efeeg11/effefe6effefeg12/7ffffff6fee6g18/6ffef677g22/ee",
  "ffeg133/bffffbg18/bffffbffffffbbfffbffffffaafefffbg22/efefefffaffag16/6abffaf2g18/bffa",
  "eafffffffffb73bfafea7ffffebfbbff7feeefffaafag21/bfb7ffffbfffffffefefag13/efffefefffbff",
  "fffffffbfbfffffffffafffffbfffafffffaaffbg19/efefefafffag109/6ff6feefbg14/32fbfffeffeff",
  "ffffffbffffbefbefeefffff3fb7faafbeff2fbffffffffbaffeffbffefaafbef22g10/affff2g18/6efff",
  "7ffffffbbfbf3ffffff2afaffbffbffafeaef7beff6g18/aaeafa2aeef2ffffffbffffbg15/efag12/3ffb",
  "7baeebea2efe7affffff66efef37bbfffffffffeeffff7ff7fffffff2efefafeeffbbffbfbg12/aeaafff6",
  "fe62ffffffbffb73eeffefaffaf2fffffffeefeff6eaffffffffeeaffff7af63eefefee7fff2g109/7ff7f",
  "fffff7g13/3bbg26/3bfb73bbffff33bbffbbbbfbg13/3bf73bbfbfbf3ffff"]

/-- Packed bitset 39 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask39 : Nat := sunMask% [
  "g26/effefffffefffffffffbffaffeg11/bffffffffbffafaffffffffefffffffffbffafbbfffffffff77g",
  "20/effebffe72ffffffbfffffefeeeeeffefeg12/bfeg17/affefffefe3feeffffffffaffafbg14/bfffbf",
  "fbfbg18/efffffffbbg28/affbg18/bffffbg36/bfaeffeffefeffbg12/efeg23/bg33/bfffffff6g23/ef",
  "ffbg13/7g21/bfeffefffffff7ffffeg17/eg18/7g10/e7g16/eg12/efffffeffffefffffeg36/7effffff",
  "7fff7fffffeeffffff7fff7f6fffeg17/efffffeeffffff7g40/7g10/77ffeffeg60/effeg14/7g29/6ffe",
  "g193/bg11/bffffffaffeg28/efeg28/af2g21/afafffffffffb73ffafeffffffeffffffffeeefffeefeg2",
  "1/bfbg15/efag23/bg11/bfffffffffeg16/effbg21/efeg118/7ffffbg17/bg23/beg11/7fffffeffffbg",
  "12/eg10/bg14/bffff2g35/3ffffffbffbg10/efef7feff6g18/bffbfa3fefffffffffbffffbg30/3ffbfb",
  "efebef2ffefaffffff6fefef3ffbg10/eg15/3ffeg11/bfbg21/ef2fffffffffbf3fffffffffaf2fffffff",
  "feffffffag10/bfffffaffbfffefeg222/"]

/-- Packed bitset 40 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask40 : Nat := sunMask% [
  "g29/efffeg11/bffbg11/bg11/bffff2g18/bffbfbfffff7g26/effe3ffe62ffffffbfffffffeeeeg18/bf",
  "eg27/7ffeg11/eg109/bg38/aeg23/eg25/bfffeg32/3ffff2ffffff7g11/bffffb7g11/bffff3g18/bfff",
  "fb7g14/ag16/bbfffffbg11/b7fffbeeffffbg17/ag12/eg10/bfffffeg36/6ag16/eg11/7f7g19/bfeg13",
  "/7g31/effe7ffff7ffffff7fff77ffeffeffffff7g56/eg50/7g166/bg35/bg38/efeg52/aeafffffffffb",
  "73ffafeeg12/7feeefffeefag21/bfbg15/efag17/efffffbfffffffffbfbg26/effbg147/bg17/bffffff",
  "eg16/beg11/7fffffeffffbg12/eg10/bg19/ag45/bg10/efef7feff6g18/bffffb7g32/efeg12/bffbffb",
  "febefbg13/efef3ffbg26/7ffeg11/bfbg15/bfffffff3fffffffffbfbfffffffffbf3g26/bg20/7g216/"]

/-- Packed bitset 41 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask41 : Nat := sunMask% [
  "feg23/efffebffffbg12/beg16/bfffffbffffag60/bffeffffffffbffffffffeffbg17/bg32/eg13/eg17",
  "/efffefeg59/eg11/eg138/bffff3ffffff7g11/bffff3fbffffbffeffbbfff3fffffffbg16/7g144/7fff",
  "eg31/7g23/7g10/77g15/eg17/efffff6g11/7g59/efffffffffefeg19/7g28/77g23/eg141/bg31/bfffb",
  "ffffffbbfffffbg33/ag21/ag23/afafffffffffbf3g27/efag41/ag13/efffefefffbfffffffffbg11/bg",
  "15/afffbg25/efffeg109/efffffffbg15/afffffeg11/bfffffefbfffffffff3fffffafbfff2fbfffffff",
  "ffafffffbg10/7eg15/ag18/7ffff7ffffffbbg10/3ffbffffffffbffbff7bfff6g25/efff6g42/3ffbffb",
  "ffbffbg17/37fbg26/7g329/"]

/-- Packed bitset 42 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask42 : Nat := sunMask% [
  "feg23/efffbaffffbg12/aeg172/eg17/efefffeffeg20/eg37/eg148/bfffbfffbf3g21/efbfbfbfffffa",
  "fffffff3fffffffbg134/eg26/7g20/ef7g12/7ffef77g17/7ff6fffffff77g15/7g14/effffffff7g10/7",
  "7g62/efffeffeg44/effef777g23/eg160/bffffbfffffffbfffbffffffaafeg28/efefffaffbg21/ag23/",
  "afbfffffffffb73ffffeg21/eeg39/eg17/efffffffffbg11/bfffffffffafffffbfffafffffaeffbg139/",
  "7ff7ffffbg14/7ffffffeg11/bffffbefbefeefffff3fb7fbafbeff2fbg12/effbffefffffff6eg10/efff",
  "f7g18/6ffff7fffffffbg10/2afaffffffffbfeaef7feff7g24/6eeg45/3ffb7ffffbff3ffffbffffff77f",
  "fff37fbg15/7ff7fffffff7g36/7fff3fffffffffbf3fffffffffbf3g26/bffff7bg10/7g220/"]

/-- Packed bitset 43 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask43 : Nat := sunMask% [
  "fefffeebfafaffffffeaf2f22af7f22afaf26af2f22af2ff2ef2f6ffffff6af2f23bf2ff3afef2fafaffea",
  "fffa2afefaffffff7effff7fffffeff8ffffffffafffff2ff6ff3ff4ff6ff1ff3ff5ff6ff4ff3ff1ff6ff3",
  "ffffffff3ff4fffff8ffffffffeffdffffffff6ff4ff77fffdebf9ffffffffa3f3ffaffefc23f0f4f3f0f4",
  "2ff0f427f0f4bbfdfd63f0f477fcf43ff4f4ffffffebfffdg13/7f4f466fffcebf9f8ffffffe2f3f062f7f",
  "46ff3f362f3f66afff06ff1f477f1f1eaf9faffffff7ff7f3faf9ffffffffeafdfaffffff66f7ffeeg28/b",
  "bf1f16ff2f22ef0ffffffff3ff1f9eafafa3af8f03af4f0fef0fffbfffb2af4fdffffff6ef4f4g108/6eff",
  "fcg24/22f1f4g12/26f3f633f3f5fff9fd32f3f632fff6faf9ffeffffe22g10/66f5f4f7fffdebf9f8g12/",
  "a3f6f0aff0f0e3f8f0eff0f1aff0f0b3f1f1fffffff7f4f4fbf4f0f3f1ffebfffab3f4faffffffeff6f666",
  "fffceffcfcfffffff7f7f5eefefc66f4ffe6f4f4eef4f4fffffff7f5f566f4f476fff476f4f4f6ffffffff",
  "fdeefcfcffffff66f4f4effffcfffefcffffffe7f6f466f6f666f6ff66f6f47ff7f5ffffff77f7ff76f6f6",
  "f6f6f476f6fcf6f6ffeefffc66f6fcffffff66f6f4eefffeeafafaffffffaafffaaafefaaaf8faeaf8faff",
  "ffffaef8faffffffeaf8fabbf9fbbafcfefaf8ffeefffeaefcfag12/6ffffceff8ffffffffaff2f43ff7f1",
  "fff0f06ff0f43ff9f12ff4f03ff1f1effaf8ffffff3ff4f0fff4ffffffff2ffff8ffffff6ff4f4f7fffcfa",
  "fff8fffffff3f3f3f2fff0fff0f0f3f1f1faf0f1f7f1f1f3f1fff2f2f0fffffff2f4f1f3f1g11/4fcfffff",
  "ffefcf4f7fffdfbfff9ffffffb3f3f133f7f173f3f373f1f13bf3f1ffffff33f1f1f3f1ff33f1f133f7f1f",
  "bf1fffbffff33f5f9ffffff77fff776fffceaf9f9ffffffbafffc22f7fff6f1f062f1f0faf9f82ef1f033f",
  "1f17ff1f1baf9f832f5fff6f5fffafff82af7faffffff6ef5f467fffeebfafafffffffff2f2ffffff23fbf",
  "663f2f22bf2f2ffffff37f3f3e7fff2bbf2f233f6faf3g11/3f7faffffff67fef6fffffffffbfbffffffb7",
  "f3fbffffff37ffff77f3fb3ff3ffbffbfb37f3fb77f3fb37f3fb37f7fffff3ffffffff77f7ffffffff7ff7",
  "ff66fffceaf8f8ffffffaafaf82af6f0f2f0f2fffffffaf0f077fff533f1f166f4f076f4f476fcfff2f8ff",
  "eafff822f4f8ffffff66f4f466fffcfafff8g12/3ffffa22fff86afff93afffa26fff8b3fff9f2fff8f2ff",
  "f832fff8f2ffffeafff866g10/77fffdeffffeeffcfcffffffa3f2f0a3f6f0fffffff3f1f1fbf2f2a7f0f0",
  "b3fdf1e3f0f0b3f0f4b3f4f0f3f2ffeffff8a3f4f8ffffffe7f4f4"]

/-- Packed bitset 44 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask44 : Nat := sunMask% [
  "feffffeg17/eefffb2ffff36eg10/2efff7ffffff6fffff3ffffffefff3ffffffefffffag11/7fffff7fff",
  "ffeffeffffffffafffffefffff3ffeffffffff3fffff6ffeff3fffff7g11/bffeg26/7g29/effefdeffefd",
  "ffffffeffcfdfffdfffffdffeffeg11/cfdffffffeffffdg15/dfdg108/eg29/bffbf16ffaf32ffaffffff",
  "ffbffdfbfbfaffbff8f93bfff1fffffffbffffbbfcfdffffff7ffdf7g108/eg29/7ffff5g12/6ffff77fff",
  "f7g11/77ffff7ffffffefffffeg11/7ffdf5g35/5fffffdfffff7g19/7fff7fffff5g30/67fffdeffeffff",
  "fffff7fff7ffffffeffefff6fef7effcf5fffffffffdf767fdfff6fff576fff7g11/deefcfdffffff76fdf",
  "5effffffffeffffffffeffeffeefeffeffeff66fef7g21/efff6fff77ffeffffffffeeffffeefeffffffff",
  "76fff7fffffffffbg14/eafefbbffbfbeafafbffffffaffafffffffffbg11/efeffffffffeffffffffefbg",
  "21/ag13/7fffffffffafbfffaf7fffbf3fffffbfffffffffag11/efbg17/bg11/7fffffffeg17/afff9fff",
  "ef9fbf9fdfff8f9fff9fffbf9fffffafffffffffafcf9g15/cfdfffffffefdfdg108/7ffffffffbfffffff",
  "fbeffffeag10/62f9fffbfdff3efbff7ffdff7ff9ffbaf9ff72fdfffffffffaffffaag10/7efdffe7ffffe",
  "ffag20/6ffff7f3faf72bfaffffffff3ffbffe7ffffbbfaff33g17/bg11/7fff7g18/bffbfbffffff3ffff",
  "f7ffbfb3ffbffbffbfb7g11/7ffffb37g28/7fffffeefffdeefaffffffffaafaffeafefffffef3ffffffff",
  "f8f1f7fff7bbf9f3e7fcfffefdfdf6fcffffffffeafff9bbfdf9fffffff6fdf566g28/6fffffeaffff3bff",
  "ff26g17/2ffff32g11/effffeeg10/77ffffefffffeffeffffffffabfbf3fbg22/e7fcf7bffdf3f3ffffb3",
  "f9f5f7fdf5ffffffeffffbabfcfdfffffff7fdff"]

/-- Packed bitset 45 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask45 : Nat := sunMask% [
  "g24/eefffbaffffbg12/aeg10/efffffbffffffeg166/efffffeffeffffffffeffeg14/effeg20/eg164/b",
  "f3fffffffffeg13/bfbfafffffafffbfff3fffffffbg130/eg53/7g17/7g29/7g40/7g11/7g79/7fff7g36",
  "/77g163/bg20/bffffbg12/affag21/efeffffffffeg10/bg21/ag13/7fffffffffafbfffffffffbf3g27/",
  "efbg37/eg17/efffffffffbfffffffffefbfffffffffbfffffafffffffffafffbg147/bffffffffbg24/bf",
  "fff3efbffffffff7ffbffbafbfff2g17/bg10/7effffefffffeffag20/6ffff7ffffff2ffaffffffff3ffb",
  "ffe7ffffbbfaff7g30/7g46/3fffffbffbff7g11/7fffff37g28/7g23/aefbg13/3fffffffffafbf7fff7b",
  "ffbfbe7fefffefffffefefffffffffeg17/6ffffeg29/eg42/ag11/eg130/"]

/-- Packed bitset 46 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask46 : Nat := sunMask% [
  "feg23/effffbffffbg24/7fffffbg10/3g48/bg11/bffeg17/effbg17/bffeg61/dfffefdfffffffffdfdf",
  "ffdfffffdg49/dg138/bffff3ffffff7g11/bffdffffffffbffcffbffff3g173/dg12/7g23/7g34/dg35/5",
  "g11/7g19/7g45/dfffefffffffff7fff7g21/dfdg11/777g27/dfffffdg150/bg17/bffeg23/eg19/bg21/",
  "ag23/afbfffffffffbf3fffffbg21/efbg55/efffffffef9fffffffff9g11/9g19/bg25/efdfdg117/bfff",
  "fffffbg26/dff3efbfffffdff7ffffffaf9fffffdfffffffffbfffffbg11/efffff7fffffffag20/7ffff7",
  "ffffff3g11/3ffbfff7ffffbbfbff7g30/7fff7g42/3ffbffbffbg20/3g302/dfffffffbffffffbff9ffff",
  "fdg29/dff"]

/-- Packed bitset 47 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask47 : Nat := sunMask% [
  "fffffefbfafeg13/afffebffffbfeg22/7ffff6bbfaff3ffef2fffeg21/eg34/bffeg17/effbg17/bffeff",
  "fffeg23/eg29/efcfffffffffcfcfffffffffcfffffdfdg17/eg11/dg17/eg138/bffbf3fffeff3g11/3ff",
  "9fffffffe3ffafb7ffdf7g11/bfffffdg120/7g32/9f5g12/bffbg13/d37fbf7g19/7g11/7fdf5f7fffdg2",
  "3/cfffff4f7fffcfffff7g11/dfffffff7fff7fffffff7fffffffffef7fffeg11/e7ffffcfffefefffffff",
  "7fff7fffffd7g14/dfdg11/577fffcfffff77ffdf7f7fffffffffdfefffefffffff6fcf4fffffffffefeff",
  "fffffffefefefffe7ffffffefefdg23/6fefefd7ffefefffefffffffffefffdfffffffefff6fefffefbfbf",
  "bffffffbefffafafefebffafafefcfeffffffbff8g13/eg13/bfbfffffffffefffag12/7ffffefffbg13/e",
  "fffffbfffaf2fffefe7ffff37ffffb7ffbfbfffffefffffffffefafffeg13/ag11/7g11/ag13/efffafff8",
  "f8fffffdfffdfffff9fffffbfffffffcfffffffffcfbfffbg21/efcfcfffffffbfffbffffffb3fbf3fbfff",
  "9fffff3fffdff3bfff5ffffff33f9ffffffff33fbf13ffff3fffffffbfffffbfff9g12/7efffcfbfbfffff",
  "fffbbfffeg11/cf6fdfcfbfdfdbefbff73f9f57ffff7fafbff3ffdfff7fffffffffdfafffefffffffeffff",
  "f7fffffbfafafffffffffafaffffff7ffff6f7fefe7bg10/37fbfff7fff6bbfbfb3ffffaf7g11/3fffafff",
  "ffff7fff6fffffffffbg32/3fffffbffbffffffff7g11/3g256/efffeg13/efffff9g21/cg13/cbffbfdbf",
  "fefag11/dg15/cff"]

/-- Packed bitset 48 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask48 : Nat := sunMask% [
  "g25/afffebffffbg24/7ffff6bbfbff3ffef2g60/bffeg17/effbg17/bffeg61/cg27/dg19/eg29/eg138/",
  "bffff3ffffff7g14/dfffffffe3ffefbfffff7g17/dg155/dg29/df7g23/7g11/7fffdf7fffdg23/cfffff",
  "4g11/7g19/7fff7g35/efffffcfffefefffffff7fff7fffffdg17/dg11/77ffffcfffff7g145/efffeffff",
  "fbg13/efefefffeg61/ag17/efffbg13/efffffffffafag11/3g17/efffffffffefag29/7g11/ag13/efff",
  "efffef9g15/bfffffbfffffffcg11/bg25/efffcg29/9fffff3ffffff7ffff5ffffff7g12/7fff13g22/9g",
  "13/efffffffbg39/efbff7ffdfffffffffafbfffffdg15/ag11/efffff7fffffffbfafffffffffafag11/6",
  "g18/3ffbfff7fff6bbfbfb7ffffeg13/3g11/7fff6g42/3fffffbffbg20/3g316/dbffbffbffffbg11/dg1",
  "5/dff"]

/-- Packed bitset 49 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask49 : Nat := sunMask% [
  "g25/afffffffffbg29/6fbffff3ffff2fffeg21/eg37/eg17/effbg17/bffeg29/eg31/eg47/eg29/eg143",
  "/3ffffffbg22/e3g10/7g11/bg161/7g30/37g35/7fffff7g27/efffff6g11/7g19/7g11/7g27/efffffff",
  "ffefefffffff7fff7g41/eg11/7f7g244/7g32/af2g11/3ffffff7g10/efffffffffefafffeg37/ag13/ef",
  "ffefffbfbg15/bg25/bg27/efeg11/bg23/3g11/7ffffff37g10/37ffff3g35/7g34/eg18/7ffbg167/bg3",
  "2/bfffffbffbffffffff7g11/3g280/bg36/bfffffbffffbg30/"]

/-- Packed bitset 50 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask50 : Nat := sunMask% [
  "840f018c9f8dffffff8c9f89a40ff1840ff1848f23ffffffa44f31ffffff842f0f860f2ffc0f05fffffffc",
  "8f898c8f898c8ff9862f81g108/189a018afa8dffffff00990fa898890f9af1ffffff099811f0df192898f",
  "908982fffffff989c89ffffffc89f89ffffff88b899c6dd45g108/00fe01dcfefdg12/20f8f188faf92ffa",
  "2349ff5100ff5128fcf9faffaf0ff88f10fe01fffffffaffaf00f8f1a8f8d904f921g108/081a05899a8dg",
  "12/2818f3081af1a899ab0f1891085f116c5efd08180f2a980f181c01ffffff88bffb4c1801f8989908f92",
  "1ffffffccdecdffffff464f45666e67454ef5ccdcff4d5e55444ff56c7cfd54fc7ffffffffcdccdffffffd",
  "ddfddffffffccfdddccdfcd151b13999b9fffffff111913ffffff575ff7f19b3f191913ffffff3919fb131",
  "f1f13191f111f1bffffff999f9b31191799999b311913af2af3aafaffffffff2f2ffbaaeffba22af3baaaf",
  "b2baaf3f37ff32a3afb2f2aff22faff333ff3ffffffaaaffb223af3eaaafba22bf3ffffffaabaag13/b2aa",
  "23b3bff3b2aa23abaaf3a2ef33ffffffe6eeffa2ff2ff6ee67ffffffaaefabaffab3aaaabba3abf3c44f45",
  "8cda8dffffff800901ffffff888af9c488f3990811804f11a8f8f9ffffffc20c8f900c01ffffff9f9f9980",
  "0f41f89899fffffff04a0ff8bf8dfffffff11911f00901ff4ef1f19933fb0c11fffffff998f9f0f80ff208",
  "0ff00f01ffffffff8f89f82801fffffff00901g216/23aa27afbabg13/232a27272af763aa272b3a37236f",
  "372bbaff676eff232a2f3f2e27ffffffffbfbf2f2a27bfeaff272bf7ffffff9d9aadffffff140929ffffff",
  "150aff1c88ef1d0c39144f393c18f914282f5f282f14fc2dffffff9f8fad140c29ffffff1cf929df1bf1g1",
  "2/af0b4fffffffff1bf19fff73ffffff9f5ff1ff5efd8f0a6f8f4b4fdffe55ffffffcfcfffffffff8f8fdf",
  "8f8bd98f8a8fb89a8fffffff00890f20880f0f8effffffff498a5f15df1fffffff5f991f82f80f158c8fff",
  "ffffd8ff8f00880faaaabf22ab2f26fff38cfffdffffff00fff120ffff00fff1g12/02fff1affffd80ffff",
  "12ffff54fff5ffffffd9fffb00fff5a8fff921fff1"]

/-- Packed bitset 51 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask51 : Nat := sunMask% [
  "ffffddfd9ffdffffffffbfbffdfffdffbfffbfbfbffffffffddfbg13/df9fbffdff9dffffffffbfbffffff",
  "ffd9ffddfff9g109/3ffbb7fffbbg22/bg10/bbf7f3ff7fbbg20/bg20/bbbbfffff7g113/dg34/bbffffff",
  "ff3ff7g16/99ff5ff15g10/bffbf9fffffbddfffdg110/7fff7fdfdfddg12/7f5df7fffffffdfdffffffff",
  "dfdfdf7dfffdffffffffdd5ffd7f75g12/5dfd5fffffff5ffd7g37/ddfdffdfdfdffffffffdfffdg13/dff",
  "ddg18/dffdddffdfdf3ffb17bfbfbfffffff777g16/d9b3g13/3ffdg15/9ff9fffffffbbbfffb9999fddfd",
  "ff7f7b3fbffbf7g12/7fbg11/3bf7bfbg11/7ff7fbfbffffffffbffbfff33ff7fffffffbbffff73bfffbbf",
  "fffffbg28/bbbg14/bbbffbbffbg14/bffbg17/bffffffffbfbbg11/5ffdg11/7fbbg10/bfff5fdfffffbd",
  "ff7ff3ffff9fffffffff7fd9ffdff5g11/9ff7ff7ffdf99g14/dff9dfffffff3ffbffd5f1dff7ffff5df3f",
  "fb5ffdg19/35f3ff9ff9dg10/bg15/7f3g241/7f7f77ff7ff77fff777b3bb7b37ff7g12/b33b3fff7ff7ff",
  "ffffffbg12/bff7f7bffffffffbd9fbdffffff777g11/3bff3d99ffffddbdf55f3g15/39fff5ff3dffffff",
  "ff9fbd3f9f3fffffff7ff93ffffff5g14/3g20/7ffffff9f5ff7fffffdffffff9f5fffffffd5g22/dfdfdf",
  "dg134/dg40/dffffffdg10/ddffffddg16/"]

/-- Packed bitset 52 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask52 : Nat := sunMask% [
  "fffffffddg20/dg38/dffffdffddg19/dfffddfffdg109/bffbfffffbg23/bg15/7g48/bbbg164/7ff7g17",
  "/bff7ff37g15/9fffffbfdfffdg136/7ff7g40/7fff7f77g12/7fff7g72/dg16/ddg21/dfdffffdfbfffbf",
  "bfbg45/bffdg32/bd9dbfddfdg11/bg16/bg11/3bf7g17/7g15/bfff73ff7g13/73bffffbffffffbg28/bb",
  "bg41/bg28/bg27/7fbbg10/bg15/7ff3ffff9g11/d9fffff7g17/7ffdf99g14/dg11/7ffbfff7f1dff7g35",
  "/dfbffdff9dg26/7f3g243/7f77ff7ff7g12/bf7ff7g12/bf3b3ffffff7g21/bff7f7bffffffffbd9g23/b",
  "bg15/5df3g15/bffff5ff3dg12/3fbf3fffffff7fff3g21/7g27/bf7ffffffffdffffffff7fffffffd5g22",
  "/dfdfffdg217/"]

/-- Packed bitset 53 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask53 : Nat := sunMask% [
  "ffffddg16/bffdfffdffffffbfffbffffffffddfbg13/dfdfbffdff9dg10/bffffffffdfffddfff9g109/3",
  "fffb7fffbg23/bg15/3ff7g45/bbbg119/dg34/bbffffffffbg20/9ffdff95g10/bffffdfffffbfffffdg1",
  "16/dg17/7f5df7g22/df7dg12/dddffd7ff5g12/ddffdfffffffdffdg39/dfdg33/dffddg21/dddffdfdf3",
  "fffb7bfbg11/7g17/9bbg13/3ffdg26/bbffffbf9dbfddfdffffffffbffff7g12/7fbg12/bf7bfbg11/7ff",
  "7fbfbffffffffbffbfff3bff7fffffffbbg10/bbffffffbg28/bbg20/bfffbg14/bg20/bffffffffbfbg15",
  "/dg11/7fbbg10/bfffffdfffffffff7ff3ffffdfffffffff7fd9fffff5g11/9ffffffffdf99g14/dg11/bf",
  "fbffd7ffdfffffffddfbg26/bdfbff9ff9dg28/3g241/7f7ff7ff7ff7g12/bb7ff7g12/bb7bbffffff7g21",
  "/bff7f7bffffffffbd9fffffffff77g12/bbffbd9bfffffffff5df3g15/bffff5ff3dffffffff9fbfbfbfb",
  "fffffff7ffb3ffffff5g14/bg27/9f5ff7g12/df5fffffffd5g22/dfdfdfdg217/"]

/-- Packed bitset 54 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask54 : Nat := sunMask% [
  "g216/3ffbb7fffbbg38/3ffffbbg20/bg178/bbg29/bfffffb7g13/bfffffffbg140/7f7ff7g24/7g19/7f",
  "77g138/3fff37bfbfbffffffff77g33/3g18/bffbg13/bbbfbg10/bbfbffbf7g14/bg15/bfbg16/bfbffff",
  "ffffbffbfff33ff7g14/bffffbfffffffbg50/bbffbg14/bg29/bfbg12/7g44/7ff3g14/7ffbfffff7g22/",
  "bbg17/bffffffff3ffbfff7g13/bg26/37fbffbffbg29/bg241/7f7ff7g19/3fff7g13/77fffff7ff7g21/",
  "bfffffbffffffffbfbfbg25/bfbbfffffffff7ff3g15/3ffff7ff3g13/bfbfbg10/bbffffff7g14/7g27/b",
  "ffff7g14/7ffffffff7g246/"]

/-- Packed bitset 55 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask55 : Nat := sunMask% [
  "fffffffddg20/dg43/dffddg19/dfffdffffdg158/7g242/7g16/dfffffffdfffdg136/7ff7g40/7fff7f7",
  "7g89/dg16/ddg21/dddg63/dg15/dg17/dddg87/77ff7g187/7fffffffdg18/7g38/dffdg15/dfddg43/df",
  "fddg270/7f7ff7g19/77ff7g13/77fffff7ff7g37/ddg40/5dg22/5ff7dg27/dg52/5ff7g14/7fffffffd7",
  "g22/dfdfffdg217/"]

/-- Packed bitset 56 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask56 : Nat := sunMask% [
  "ffcfddfd9g10/ebffbfc8ff99e8ff99cg10/bcfffbffffffddafffbf9ffffcfffdffffffffaffbbd8ff9fc",
  "8ff99fefd9g108/3ffe7baefbefffffff62bb6feabefb2fbaf3ffffff2ffa73f2ff7b2afffbeabaeffffff",
  "fbfbefbffffffeaffebfffffffefefff6ff6g113/dg20/8fef1fbfbf9fffaf3fdffdffffffff8fcfbfafff",
  "ffff9dff9fff1fffffffbfffffffcfdfefafbfcf9fbg108/efffffefffeg13/6f5ff74cfff5ffffff6f7ff",
  "76eff776cg12/dddf5c5ff5fffffffeffffedffefffffff4cfd6dg19/76f67ffefffff6ff5fdddffff7f77",
  "f5fff7fdfdfffffd7ffffffffdddfdg21/dddfddfcf3f5f5b9d9bdfffffff73bbf3ffffffdfdffff19bg14",
  "/3ff9ff53ff5ffffffff9fffbffffffb9ffdbbb9dfff9f9fb337b7bbf7ffbg12/7f3ffbfbfffbb3fbf3bbb",
  "bfbg13/bfbfbff3bffbbfbff33bff3ffffffbfbffbfffffffbbffbbf7bfbffffffbfbbg15/aaff3bfbff3f",
  "ffffffbabf3afff7ffffffff7ffffb3fffffefff7ffffffafefebfffffbeaabfbffffffff5f5ffddbdffff",
  "ffff72b6bfffffffd8afbf5ccfffd1b5bf7ff7ffffeg15/d4cg10/9fdbffafebfd99dbffffffff4f7ffcbf",
  "dffffffffbbbfbf93ff1fffff1f19977fb0cf1fffffff9f8fff4fa5ff319fff88ff9g15/cg11/b7bg216/2",
  "fefffaffag14/6f6ef7276bf767fef72b7aff33fff7abfaff676fff33fbff3f6ef7g20/eaff276ffffffff",
  "fbfbfffffffff777fffffffff373bff3fbbff3fff7b37ff7f3ffbfbffffff7f3fff37g16/bfbffbffffff3",
  "ffb7bff5ff9g12/ef2b6fffffffff1ff3ffff7bffffff9ffff7fffeffcf0a6fff5fdfdffef5ffffffffcff",
  "fffffffcf9fdf8fcbd9afffffffffeffffffff2ff6fffffff4g11/5bffff17g10/5fff5fb3ffdf1g11/d8f",
  "fdfa9ffefeaffff33ff7f2fffffag11/63fff379g22/03fff3affffff1ffff33ffff55fff5ffffffddfffb",
  "a9fffdfffff9f9fff9"]

/-- Packed bitset 57 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask57 : Nat := sunMask% [
  "g20/bg11/bfffbg11/bg19/bg17/bg11/bfffbg113/3fff7ffffbffffffff77bg12/bg11/bf7f3ff7fffff",
  "fffbg41/7ff7g148/bf7g19/bfffffffbfffffff7g21/bg140/7f7g15/7ffff7ffffff7g19/7ff7g24/7ff",
  "f7g33/7ff7ffffffff7f77fffff7g10/7g43/3fff7fbfbg29/bbg14/3ffbfff3ff7g19/bbffffbbbg155/b",
  "g10/bfbffbg48/bfbg12/7ffffbfffffffff7fbg11/bfff7fffffffb7ff7ff7g46/bg27/bfbg15/7fb77ff",
  "7ff7fffffffbfbfff7ff7ff37bfffbg31/b7g241/7f7fffff7ff77ffff77b7bffbbffffbbfbffffffffbbf",
  "bfffffff7g21/bff3f7fffffffffbfbfffffffff77g12/bbffbfbbff7fff7g21/bffff7g16/bfbffffffff",
  "f3ffb7g21/bg19/7fffffffbffff7g14/7ffffffff7g24/bg221/"]

/-- Packed bitset 58 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask58 : Nat := sunMask% [
  "g25/efffbbffffbfeg10/beg23/eg15/bg12/bg113/bffffbeffbg11/bffebfefbaffafbffffffaffafbfb",
  "fffbefffffebfag20/eg164/bfffffaf7g15/efffbfffffffbfffbfff7fffffffbfffffffeg122/eg34/7f",
  "fffff6ffff7fefff76eg16/7efff7fffffffeg16/6eg39/7g11/7fffff7g54/7g36/7g22/77g163/bg20/b",
  "ffffbfffffffbfbfbag24/eg10/eg10/bg21/bg23/afbfffefffffbfbg27/eg19/bg19/eg11/bfbfbfbfff",
  "bfffffbf7fbfffffef3fffffffbfafff7fafffffffffafffbg15/eg236/effag20/6ffff76ffef72bfaffb",
  "bffffabfaffe7ffffbbfbff7ffff7g24/27g22/77g10/3ffbffbffbff3g11/3ffffbffffff7fffff37g28/",
  "3g10/bg12/eg16/3g12/bffff7fffeffeffeg11/ef7g24/efffffag18/ag10/eg12/bffffbg23/bg17/abg",
  "10/bbg112/"]

/-- Packed bitset 59 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask59 : Nat := sunMask% [
  "g25/effffbfffffbg11/beg16/bffffffeg16/bg370/7fffbfffffaf7g27/bfffbfff7g15/efffffffffeg",
  "142/7ffff7g12/7ffff77g17/7ffff7g24/7g40/7g11/7g306/bg17/ag24/eg43/bg23/bfffffefffffbg2",
  "9/eg39/eg21/7fffff7f3fbfffffef7fffffffbfbg15/ag19/eg230/6fffffeffag20/7ffff767fef76ffa",
  "ffbbffffabfbffe7fffffbfbff7g54/7g10/7fffff3ffbff7fffffbg17/7fffff37g28/7g58/7ffffffeff",
  "eg13/7g24/efffffeg29/7g11/7bffff3g17/b3ffff3g17/abg10/77ffffefffffeg11/ebg28/a3fff7aff",
  "ffff7fffff7fffff7fff7g12/abg16/"]

/-- Packed bitset 60 in the quad geo1r06pos y certificate. -/
noncomputable def certificateQuadGeo1R06PosYMask60 : Nat := sunMask% [
  "ffeg16/efffffeg47/eg23/eefffffeg111/3fff7ffefbfffffffff2ff7g10/bg11/af7f2ff7f3ag19/eg2",
  "1/efefffeg143/bfbfffffbf7g27/bfffbfff7g15/efffefafffeg136/7f7ff7fffff7g18/7g19/7ff7g49",
  "/76f6fffefffff7ff7ffffffff7ff7f7fff7g54/3fff7fffbg10/7g34/7g18/bg16/bbbg10/bfbg37/7g37",
  "/7fff7g59/7fffff7g12/bfff7g13/b3fffffeg23/aebg12/7ffffbfffffffff7fb6g10/bfff7fefffffb7",
  "ff7ff7g22/eg18/eg15/6g16/bfffffffff7fffffff7ff7ffb7ff7g19/37ffffag250/7feffffffbg14/7f",
  "6ef7f77bf77ffef77b7affb3fff7bbfbfffffffffbfbffff7ef7g20/eag39/73fff3fbbff7fff7ff7ff7g1",
  "5/3ffff7g16/bfbg12/bffff7g17/6f6g25/bffff7g14/7ffffffff7g26/efffbg18/6ff6g19/7bffffbg1",
  "7/b3g22/bbffeffafffffbg23/7g28/b7g17/7fffff7fff7g12/bg17/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R06PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R06PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R06PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R06PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R06PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R06PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R06PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R06PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R06PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R06PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R06PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R06PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R06PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R06PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R06PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R06PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R06PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R06PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R06PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R06PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R06PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R06PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R06PosYMask22
private noncomputable def m23 : Nat := certificateQuadGeo1R06PosYMask23
private noncomputable def m24 : Nat := certificateQuadGeo1R06PosYMask24
private noncomputable def m25 : Nat := certificateQuadGeo1R06PosYMask25
private noncomputable def m26 : Nat := certificateQuadGeo1R06PosYMask26
private noncomputable def m27 : Nat := certificateQuadGeo1R06PosYMask27
private noncomputable def m28 : Nat := certificateQuadGeo1R06PosYMask28
private noncomputable def m29 : Nat := certificateQuadGeo1R06PosYMask29
private noncomputable def m30 : Nat := certificateQuadGeo1R06PosYMask30
private noncomputable def m31 : Nat := certificateQuadGeo1R06PosYMask31
private noncomputable def m32 : Nat := certificateQuadGeo1R06PosYMask32
private noncomputable def m33 : Nat := certificateQuadGeo1R06PosYMask33
private noncomputable def m34 : Nat := certificateQuadGeo1R06PosYMask34
private noncomputable def m35 : Nat := certificateQuadGeo1R06PosYMask35
private noncomputable def m36 : Nat := certificateQuadGeo1R06PosYMask36
private noncomputable def m37 : Nat := certificateQuadGeo1R06PosYMask37
private noncomputable def m38 : Nat := certificateQuadGeo1R06PosYMask38
private noncomputable def m39 : Nat := certificateQuadGeo1R06PosYMask39
private noncomputable def m40 : Nat := certificateQuadGeo1R06PosYMask40
private noncomputable def m41 : Nat := certificateQuadGeo1R06PosYMask41
private noncomputable def m42 : Nat := certificateQuadGeo1R06PosYMask42
private noncomputable def m43 : Nat := certificateQuadGeo1R06PosYMask43
private noncomputable def m44 : Nat := certificateQuadGeo1R06PosYMask44
private noncomputable def m45 : Nat := certificateQuadGeo1R06PosYMask45
private noncomputable def m46 : Nat := certificateQuadGeo1R06PosYMask46
private noncomputable def m47 : Nat := (sunMask% ["g2160/"])
private noncomputable def m48 : Nat := (sunMask% ["g2160/"])
private noncomputable def m49 : Nat := certificateQuadGeo1R06PosYMask47
private noncomputable def m50 : Nat := certificateQuadGeo1R06PosYMask48
private noncomputable def m51 : Nat := certificateQuadGeo1R06PosYMask49
private noncomputable def m52 : Nat := (sunMask% ["g2160/"])
private noncomputable def m53 : Nat := (sunMask% ["g2160/"])
private noncomputable def m54 : Nat := (sunMask% ["g2160/"])
private noncomputable def m55 : Nat := (sunMask% ["g2160/"])
private noncomputable def m56 : Nat := certificateQuadGeo1R06PosYMask50
private noncomputable def m57 : Nat := certificateQuadGeo1R06PosYMask51
private noncomputable def m58 : Nat := certificateQuadGeo1R06PosYMask52
private noncomputable def m59 : Nat := certificateQuadGeo1R06PosYMask53
private noncomputable def m60 : Nat := certificateQuadGeo1R06PosYMask54
private noncomputable def m61 : Nat := certificateQuadGeo1R06PosYMask55
private noncomputable def m62 : Nat := certificateQuadGeo1R06PosYMask56
private noncomputable def m63 : Nat := certificateQuadGeo1R06PosYMask57
private noncomputable def m64 : Nat := certificateQuadGeo1R06PosYMask58
private noncomputable def m65 : Nat := certificateQuadGeo1R06PosYMask59
private noncomputable def m66 : Nat := certificateQuadGeo1R06PosYMask60
private noncomputable def m67 : Nat := (sunMask% ["g2160/"])
private noncomputable def m68 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [5548, 55388, 19369, 25139, 5561, 33742, 97348, 59544, 49292, 17222, 24162, 81769, 17204, 62848,
    31577, 126870, 154596, 139283, 33859, 111238, 65887, 32491, 76653, 17427, 80277, 33271, 76853,
    1023, 46449, 19921, 55976, 49370, 14497, 49264, 147812, 130824, 81822, 80684, 25204, 150055,
    134303, 24381, 136562, 80714, 96069, 96716, 157445, 158357, 197021, 167830, 171068, 101433,
    185990, 54647, 6045, 6741, 14372, 19616, 56065, 159272, 46468, 62806, 114806, 62998, 101472,
    19050, 135079, 155369, 85838, 137039, 158022, 5926, 1311, 54623, 125644, 6261, 108880, 148944,
    199042, 130999, 6327, 51155, 131066, 39232, 162173, 61092, 22594, 46560, 136094, 183326,
    17754, 25656, 150279, 195218, 144938, 465, 148971, 81859, 49426, 135047, 49490, 161763, 15018,
    7223, 162945, 22059, 76792, 153788, 102108, 26218, 120936, 35770, 125498, 77038, 17674, 26673,
    121549, 24591, 49752, 148352, 59712, 114696, 168833, 202048, 162594, 14652, 101722, 78273,
    155517, 8321, 145421, 47336, 40615, 136130, 96818, 166390, 137284, 94774, 67657, 59759, 68541,
    181710, 119173, 26658, 14797, 102199, 15680, 144991, 40041, 149965, 101512, 32012, 111714,
    141818, 176696, 134420, 110321, 86072, 72539, 119618, 125069, 150504, 137274, 24570, 149889,
    72818, 213384, 68890, 131830, 112213, 24614, 77073, 35956, 68034, 41808, 36541, 54266, 30260,
    120975, 35600, 47524, 18226, 53587, 41445, 20948, 79512, 20416, 15007, 39965, 61993, 166724,
    17830, 77018, 51333, 61468, 73263, 77338, 119825, 47079, 47881, 143766, 9193, 176847, 145928,
    51763, 153834, 64018, 93098, 175573, 85787, 36575, 2132, 180284, 8690, 17918, 80331, 214709,
    14474, 93110, 20930, 98824, 99152, 186745, 73810, 9387, 134495, 50516, 105763, 114710, 153345,
    111603, 79580, 87053, 79585, 35710, 161858, 78195, 73244, 36423, 63464, 162065, 145028,
    150750, 8507, 119860, 113906, 57151, 61513, 53357, 105697, 73378, 148721, 79448, 186685, 8070,
    176128, 47925, 15340, 73446, 165443, 173608, 51474, 47969, 15890, 47994, 97798, 27493, 101936,
    56941, 77481, 2899, 134532, 175981, 77491, 2994, 144209, 87789, 40473, 141610, 57172, 165435,
    81710, 24713, 134502, 22067, 202944, 217783, 202986, 145107, 106124, 203005, 209848, 171880,
    203888, 165839, 146157, 151004, 180352, 159738, 127235, 221924, 193065, 194366, 183005,
    159799, 42474, 149446, 174946, 165477, 184954, 222158, 119248, 177429, 99233, 127483, 208320,
    126310, 142244, 129646, 193540, 116277, 197304, 10083, 69890, 42674, 209122, 10098, 136061,
    174981, 69957, 99366, 219011, 42838, 88215, 220335, 120265, 186622, 99464, 217812, 211870,
    204609, 43091, 27926, 204833, 197330, 156164, 168436, 218668, 16131, 193601, 205672, 70156,
    48372, 180483, 184065, 142438, 188670, 164959, 219478, 170755, 126496, 169535, 151561, 146701,
    48432, 118313, 166209, 151644, 201567, 142517, 221653, 157833, 116809, 142589, 167118, 213060,
    138464, 43844, 156424, 146827, 91484, 214516, 141638, 182240, 50106, 206082, 158117, 202191,
    197995, 210762, 83631, 74719, 130059, 28666, 161358, 107246, 104246, 58376, 176321, 194721,
    183389, 142832, 21321, 11654, 144288, 165005, 209330, 107370, 113014, 195305, 162357, 119402,
    75119, 152113, 175167, 48718, 123681, 168717, 221321, 213103, 141108, 201667, 222160, 83962,
    172721, 37741, 107658, 75334, 94374, 23851, 165281, 96033, 37887, 176477, 44645, 141400,
    188499, 215082, 170082, 194921, 133499, 152316, 123843, 217918, 212487, 170144, 173755,
    186342, 109905, 180743]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [205892, 118588, 75658, 215374, 170257, 200407, 161675, 215381, 123911, 205060, 84233, 75725,
    217920, 192853, 50754, 136395, 110007, 23260, 140933, 201709, 195465, 198431, 126679, 195635,
    84386, 208631, 124583, 198454, 200585, 121993, 210809, 179214, 129358, 100785, 143379, 217950,
    38411, 182841, 12880, 218025, 143428, 65461, 193122, 59340, 84649, 38487, 133920, 12927,
    117757, 70448, 217963, 210845, 194078, 31216, 77762, 133975, 141570, 195328, 108418, 184355,
    111378, 194273, 200319, 208210, 65714, 173415, 124084, 171833, 59357, 215152, 30694, 193145,
    101026, 134734, 103248, 118060, 217979]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 33672, 140030, 18686, 17083, 38717, 60417, 50357, 128, 33900, 71924, 19396, 130782, 50334,
    134219, 110609, 18793, 30721, 153156, 71872, 33814, 46266, 25511, 134171, 33724, 33797,
    134158, 60442, 33837, 197, 50310, 55416, 77866, 81673, 153185, 357, 39000, 5828, 33918,
    130839, 1099, 121217, 70913, 34547, 119522, 118839, 19614, 17970, 49324, 46312, 72166, 5694,
    134995, 61297, 97583, 200364, 76584, 34118, 97612, 51112, 90530, 143616, 5988, 17543, 62796,
    60467, 19491, 14127, 34474, 54561, 22634, 17496, 87181, 14037, 17298, 18724, 38913, 450,
    149160, 144927, 32697, 19867, 6656, 762, 92714, 35585, 51188, 164677, 96051, 39724, 62962,
    32639, 80662, 153218, 175443, 188912, 122860, 20004, 40584, 135827, 7779, 27024, 140285,
    105680, 183477, 120906, 42139, 77118, 154629, 62039, 6078, 111516, 76736, 1595, 62876, 191927,
    124715, 59680, 7213, 67733, 135764, 15053, 115619, 72522, 8318, 121777, 96630, 104784, 196648,
    119643, 47808, 27011, 105366, 15084, 179368, 18150, 159592, 150389, 66303, 82399, 63479,
    22790, 143725, 51372, 149915, 134454, 92905, 175611, 42199, 2186, 150873, 36590, 36227, 93012,
    6087, 162886, 112147, 71719, 119605, 63174, 1720, 32850, 7690, 46924, 103782, 40993, 35825,
    115524, 98682, 102209, 72808, 127777, 63373, 66153, 202140, 111978, 128123, 70973, 148693,
    93058, 61947, 24486, 49886, 41264, 92887, 189738, 99080, 155813, 8681, 99089, 164907, 42182,
    41899, 142018, 143801, 98945, 189569, 55050, 135369, 82753, 204247, 216240, 9854, 177411,
    104078, 27749, 27854, 183872, 136235, 221014, 183895, 129651, 103568, 173645, 126458, 168009,
    140149, 109569, 36813, 86294, 204394, 43813, 86304, 43899, 179735, 156508, 37347, 143954,
    37501, 85818, 148242, 75178, 191078, 81001, 220650, 201660, 176447, 120453, 192365, 83969,
    58730, 135512, 221850, 190305, 194904, 113165, 175999, 124400, 65050, 160824, 70277, 133809,
    218969, 76111, 183396, 108799]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [24156, 17149, 30713, 18707, 21529, 55406, 76417, 13574, 159350, 5605, 76481, 59593, 183761,
    67581, 115510, 29885, 32072, 38808, 19577, 71985, 90470, 59899, 20832, 134839, 25889, 34060,
    22620, 194039, 141710, 8979, 30177, 121635, 104673, 114749, 159475, 2591, 9288, 216581, 37727,
    143027, 163987, 161425, 140915, 216034]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [24156, 23500, 55406, 30713, 18707, 5628, 5605, 159350, 54206, 71985, 32072, 59593, 23523,
    134839, 56089, 63311, 31734, 25889, 86691, 81221, 194039, 30177, 121635, 104673, 98184,
    114749, 59951, 20832, 68056, 110492, 68124, 32248, 37727, 163987, 216034, 207816]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [24156, 23500, 55406, 13574, 30713, 76417, 18707, 159350, 54206, 183761, 67581, 29885, 38808,
    134839, 119802, 178542, 63311, 23523, 31734, 25589, 25889, 105164, 194039, 113939, 30177,
    104673, 114749, 20832, 91229, 150820, 131503, 118251, 41580, 37727, 143027, 163987, 123759,
    216034, 133884, 100828, 207816]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [24156, 30713, 13574, 76417, 33711, 46164, 38808, 19577, 134183, 183761, 67581, 71985, 95477,
    34389, 90470, 78865, 32072, 23523, 22620, 29885, 40573, 119802, 25589, 892, 34060, 105164,
    141710, 8979, 22511, 9481, 113939, 62147, 104675, 114749, 3094, 109292, 68056, 26823, 91229,
    9288, 131503, 8188, 83287, 216581, 50721, 143027, 190286, 123759, 161425, 12164, 140915,
    216034, 133884]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [23500, 39, 18686, 55406, 60417, 19396, 18793, 50342, 71872, 110609, 32598, 153156, 59593,
    33724, 134196, 86530, 81673, 54206, 134839, 130782, 23523, 5709, 153199, 121217, 31734,
    159350, 33797, 1099, 26010, 134995, 39566, 25863, 97612, 51104, 17298, 25588, 5828, 65905,
    33837, 61143, 81908, 34118, 143616, 19880, 34431, 33293, 144923, 32697, 25990, 180210, 33918,
    17401, 61313, 17543, 31797, 23583, 54561, 153752, 194039, 18724, 25889, 1595, 110475, 127915,
    56089, 72086, 130929, 6078, 62912, 76736, 34474, 34547, 34389, 34678, 6087, 62876, 153218,
    7213, 56561, 31368, 63311, 27024, 14226, 495, 17496, 122860, 15030, 15555, 40584, 145810,
    135827, 124513, 51631, 102223, 56726, 5988, 111516, 19596, 18025, 79175, 191927, 112147,
    54142, 1401, 71719, 47255, 66109, 67741, 97916, 96630, 30177, 119643, 82003, 47808, 27011,
    81263, 66062, 72656, 66153, 159592, 150389, 70973, 87440, 148693, 20832, 183824, 159562,
    47504, 2186, 77118, 110492, 85078, 64332, 36227, 93013, 111879, 120154, 32248, 2274, 184643,
    59871, 62147, 150472, 40195, 26426, 115524, 35172, 122976, 179368, 148664, 103978, 127777,
    130600, 140285, 18162, 168555, 121865, 9119, 119851, 63481, 22790, 67259, 51372, 2618, 183477,
    120906, 155806, 149915, 101591, 134454, 27226, 92905, 155815, 8681, 99089, 91229, 41899,
    142018, 41921, 3187, 69280, 119223, 3258, 40856, 36590, 98945, 189569, 41580, 55050, 30441,
    106047, 150961, 126232, 193469, 97077, 164917, 204176, 151020, 145182, 142228, 27666, 104078,
    143865, 104091, 27749, 168601, 178606, 27850, 187622, 136235, 221014, 198907, 3666, 220739,
    221940, 204198, 204326, 151286, 83117, 205558, 198717, 174504, 143954, 209580, 214003, 192365,
    163987, 16487, 122508, 135514, 204043, 212099, 188562, 175999, 48922, 123957, 160824, 115205,
    157034, 192901, 218969, 100828, 110571, 221834, 76111, 207816, 184391, 183396]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [33672, 33900, 13882, 5605, 18707, 33814, 136485, 54246, 47705, 134158, 25511, 50310, 6503, 128,
    284, 14295, 38913, 72166, 5628, 19577, 76670, 119522, 101254, 80662, 197, 136955, 70913,
    81221, 111943, 92714, 175511, 167708, 155391, 39618, 87181, 188912, 104784, 1557, 18150,
    98184, 72808, 68124, 19538, 19638, 17472, 162886, 62962, 32639, 90530, 6197, 92519, 7690,
    35839, 15127, 63373, 128123, 115807, 144738, 68056, 42139, 92887, 8730, 155959, 216244,
    170742, 191390, 132195, 135620, 210952, 129651, 103568, 133219, 214055, 188479, 221850,
    205653, 113165, 216034, 124400, 85471, 157132]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [21955, 33672, 17168, 134140, 94633, 155345, 136485, 52496, 106, 134158, 47705, 25509, 284,
    38913, 76670, 81221, 197, 19538, 120850, 63123, 128327, 77322, 5628, 148996, 60684, 5963,
    167700, 62962, 188913, 49774, 66007, 39968, 90078, 1557, 15101, 15491, 14127, 19638, 155391,
    17472, 26133, 35839, 15127, 32497, 68822, 72808, 66179, 63373, 128117, 67970, 1926, 42139,
    67313, 8730, 86274, 210237, 82747, 155959, 170742, 191390, 204301, 219206, 207448, 210952,
    3659, 103568, 75463, 107909, 216034, 5417, 85471, 45132]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [50273, 134140, 13882, 153172, 140035, 136431, 136485, 67581, 54246, 19832, 284, 38913, 81221,
    150334, 193254, 23588, 55842, 105164, 72349, 188913, 1557, 167700, 155391, 63123, 49774,
    39968, 178335, 26354, 18107, 131693, 79485, 73061, 14953, 17472, 125397, 50459, 7512, 177247,
    66007, 113939, 178542, 104673, 72726, 22783, 15127, 32497, 66179, 77322, 20763, 1926, 50607,
    144738, 42139, 155877, 8730, 27315, 86274, 191390, 110919, 204301, 219206, 146360, 210952,
    103568, 104579, 179344, 100291, 205653, 107909, 45062, 85471, 187103]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [50273, 33672, 140030, 38717, 33900, 18707, 136485, 54246, 38808, 67581, 30721, 6503, 25511,
    38913, 19832, 60442, 134158, 97583, 5694, 70913, 150334, 128, 197, 81221, 80662, 17970,
    105164, 87181, 32639, 90530, 72349, 39968, 104784, 119802, 178542, 63373, 66303, 46266, 19491,
    51188, 162886, 72166, 113939, 7690, 103782, 35825, 104673, 66179, 92714, 131693, 77322, 85946,
    143725, 115807, 144738, 42139, 92887, 155877, 131503, 118251, 154629, 216240, 132195, 210952,
    129651, 103568, 176305, 221850, 222177, 147157, 113165, 216034, 45062, 124400, 108799]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [23500, 140026, 18686, 55406, 134140, 50273, 38717, 19392, 153172, 49246, 38808, 136431, 55774,
    86530, 67581, 18724, 60442, 46266, 140035, 54206, 180210, 23523, 31734, 81673, 14410, 111496,
    6503, 6970, 33797, 31685, 175553, 67794, 197, 5828, 67691, 25990, 141710, 19832, 167918,
    49731, 33837, 892, 31797, 49324, 165627, 150334, 14226, 868, 34547, 14161, 581, 34118, 25816,
    127915, 72349, 121217, 46312, 108943, 81908, 46497, 162231, 124200, 111508, 34661, 59871,
    34474, 25216, 72502, 105164, 90760, 111429, 39724, 7205, 122862, 71719, 81263, 162508, 17970,
    46330, 18025, 39172, 80558, 154660, 47236, 54142, 49806, 67741, 39968, 20567, 188882, 66062,
    145902, 98874, 73061, 72086, 5988, 87435, 62147, 96630, 20163, 145810, 40195, 82003, 119802,
    27024, 98152, 32497, 113886, 203768, 8460, 118170, 27403, 143725, 20763, 124267, 49886,
    102237, 101591, 77118, 131503, 153957, 166159, 157557, 98947, 36227, 120029, 20465, 35132,
    178542, 187454, 102209, 115667, 26493, 131693, 77322, 46719, 168555, 73725, 115807, 178490,
    96295, 92887, 155877, 26823, 91229, 150820, 121363, 118251, 69035, 40856, 150655, 122309,
    92990, 139937, 131605, 36590, 205547, 141772, 189569, 82509, 151026, 3394, 204301, 143865,
    204143, 175723, 218142, 146360, 206984, 3574, 27813, 204198, 204326, 197083, 137988, 210603,
    163388, 165691, 211971, 99433, 102676, 207199, 42966, 211191, 194484, 123220, 182010, 127083,
    93473, 10347, 83117, 203128, 176305, 62740, 172695, 21336, 187882, 156639, 11775, 174591,
    118523, 16487, 135512, 154133, 44691, 212099, 214090, 213107, 159246, 84191, 107909, 176967,
    187921, 37979, 182605, 45062, 140950, 187103, 181179, 65193, 110072, 202738, 124644, 182890,
    100983, 49063, 32422, 180968, 113724]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [39, 60417, 18793, 130782, 19413, 128, 33724, 30721, 134839, 77866, 5709, 134158, 134196,
    110609, 71872, 33900, 39000, 143616, 76584, 97612, 51104, 153156, 5694, 19614, 25588, 70913,
    34389, 86607, 175443, 134995, 25511, 1099, 38913, 17543, 1595, 22610, 87181, 72166, 29885,
    33918, 32639, 1401, 190536, 30177, 135827, 27011, 66303, 2750, 2321, 76736, 95477, 70817,
    6087, 144923, 62876, 119605, 63174, 7690, 40584, 47808, 40993, 105366, 24456, 179368, 150389,
    70973, 87440, 147946, 85946, 95458, 51372, 2618, 92905, 189738, 99080, 8681, 99089, 164907,
    2186, 142018, 69280, 64332, 93013, 55050, 27340, 145182, 104091, 27749, 178606, 27850, 187622,
    136235, 221014, 103568, 37347, 214003, 192365, 123759, 222177, 108799]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [39, 17084, 60417, 18793, 130782, 78104, 92218, 33724, 134839, 54246, 5709, 110609, 17940,
    31607, 26010, 97612, 62560, 97338, 110475, 143616, 76990, 153156, 134995, 130929, 1099, 17543,
    34389, 1595, 144923, 55842, 60498, 56561, 27011, 284, 25889, 33293, 61313, 6078, 153752,
    14023, 32609, 7512, 30177, 47808, 24456, 81978, 20628, 66303, 102260, 32248, 56024, 25588,
    17401, 30812, 62692, 6087, 77883, 62876, 188913, 112147, 40584, 150472, 22783, 103421, 66179,
    150389, 70973, 140758, 51372, 2618, 18176, 57346, 183824, 92905, 8681, 159562, 99089, 2186,
    164722, 142026, 64332, 93013, 111875, 86274, 142228, 27749, 178606, 27850, 187622, 120355,
    214003, 192365, 205040, 164149, 48922, 183396]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [17084, 13669, 78104, 19413, 97338, 17940, 31275, 33724, 134839, 17343, 61170, 23785, 212,
    54248, 34389, 33954, 17298, 71924, 17543, 31837, 29885, 46546, 143616, 139934, 72693, 19469,
    68526, 61297, 25588, 33293, 30812, 22462, 162252, 92071, 46891, 61050, 25889, 113854, 153592,
    77883, 155037, 101403, 14023, 55941, 17631, 87181, 145289, 190536, 27011, 81978, 47002, 20628,
    20851, 186645, 35564, 15490, 17389, 17401, 46484, 62692, 70817, 6087, 39140, 165634, 55850,
    39478, 63020, 92552, 189678, 15555, 131388, 124966, 22783, 103421, 35893, 140281, 150388,
    79433, 112259, 18176, 164770, 57346, 99089, 121273, 142018, 15918, 137545, 153323, 85237,
    79046, 183513, 86274, 218838, 136227, 196482, 218098, 55219, 37347, 201627, 58490, 143076,
    123759, 205040, 178260, 167445, 193898, 49005, 192378]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [24156, 39, 13574, 130782, 33716, 54248, 50872, 71924, 72166, 134196, 77866, 141663, 60498, 212,
    134158, 153726, 55842, 76584, 162886, 5694, 33954, 158176, 22610, 14023, 55941, 33918, 61050,
    61297, 6078, 1099, 39002, 1595, 46585, 39478, 103949, 32758, 81978, 47002, 70913, 38913,
    62692, 95477, 7690, 190536, 105366, 171974, 7849, 148664, 103421, 70973, 155545, 82399, 20851,
    35564, 92905, 3165, 78942, 79046, 24813, 2321, 143076, 123759, 205040, 127632, 220905]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [24156, 39, 13574, 134140, 33672, 140030, 38717, 50357, 153172, 38808, 130782, 134171, 49246,
    46164, 33716, 71872, 67581, 33900, 33918, 141663, 71924, 33837, 60442, 197, 153726, 23523,
    134158, 72166, 121231, 33814, 19778, 46266, 5694, 49324, 134196, 61297, 70913, 34547, 46312,
    130950, 25589, 39000, 77866, 6078, 1099, 95477, 25241, 17978, 70817, 144951, 76584, 162886,
    46585, 62876, 141710, 72349, 110223, 40182, 34661, 59869, 76864, 31797, 34474, 1595, 95643,
    105164, 55941, 6312, 153226, 15053, 103782, 1506, 105366, 49832, 51034, 97543, 164677, 17496,
    9481, 72522, 62147, 198021, 104784, 40195, 82003, 32758, 87012, 77255, 178542, 15084, 98682,
    68813, 32497, 113886, 76816, 51362, 109292, 53531, 3165, 175611, 90967, 91229, 150820, 135199,
    153957, 118251, 104731, 97598, 38913, 892, 46330, 47320, 7690, 35132, 150472, 190536, 40993,
    2510, 188900, 24456, 27026, 148664, 66153, 140285, 66303, 70973, 82399, 51731, 73698, 3094,
    93058, 24486, 73725, 149564, 49886, 120910, 2750, 79465, 35564, 92905, 155813, 164907, 26823,
    42199, 131503, 54987, 73472, 180297, 93012, 8188, 205547, 60174, 2321, 215807, 178731, 83287,
    216581, 48474, 136676, 163705, 43739, 132838, 140687, 86750, 127174, 99845, 85573, 60311,
    75178, 123759, 135512, 221850, 16745, 127632, 70273, 70470, 173350, 171458, 200632, 183396,
    108799]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [18686, 30713, 17083, 50334, 53191, 118839, 19577, 33711, 76417, 55408, 38826, 14037, 19396,
    183761, 17298, 130839, 149160, 19867, 130726, 134183, 18724, 153185, 71985, 111516, 39724,
    762, 357, 15524, 32697, 22620, 6656, 135827, 32062, 19491, 25511, 51188, 76736, 136004, 81495,
    143616, 203502, 115619, 1720, 8318, 121777, 40584, 46924, 104675, 32070, 114749, 95732, 22790,
    183477, 79379, 149915, 8649, 35585, 137206, 150873, 154411, 98945, 189569, 156308, 50721,
    140915]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [18686, 50334, 118839, 110609, 25429, 33711, 55408, 14037, 143616, 180210, 17298, 22626, 762,
    134183, 18724, 25511, 111516, 95281, 22610, 6656, 60467, 31967, 147834, 96630, 33797, 357,
    5988, 39724, 40584, 135827, 81263, 63311, 14127, 62630, 51188, 31685, 17543, 76736, 72502,
    32697, 144447, 1720, 8318, 20004, 46924, 196648, 32062, 104675, 179368, 66062, 87440, 131697,
    121865, 9115, 63479, 183477, 149915, 41264, 8649, 8681, 51442, 77118, 98284, 69280, 150873,
    22894, 154411, 98945, 55050, 43410, 86304, 148242, 191078, 176447, 133219, 194904]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [23716, 212, 25429, 55408, 38826, 68526, 19392, 81673, 72137, 180210, 581, 46497, 53301, 33797,
    134183, 111508, 121727, 22610, 39724, 31967, 50872, 357, 868, 5988, 6841, 14023, 147834,
    26274, 20163, 103949, 104675, 114751, 98947, 33954, 14127, 31685, 155037, 450, 32697, 81495,
    80251, 203500, 115619, 124200, 35893, 2516, 27415, 183477, 9589, 79379, 149915, 166087, 47496,
    121273, 77118, 101605, 106018, 137206, 79046, 165729, 189121, 107223, 184147, 86958, 133219,
    143076, 182605]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [17083, 19388, 50334, 53191, 33711, 33786, 17254, 38826, 135014, 19396, 81620, 68526, 762,
    130839, 15524, 14037, 52486, 134183, 149160, 32697, 200004, 53301, 50872, 33797, 357, 19491,
    155037, 136000, 22620, 20163, 104675, 114751, 79379, 25511, 868, 14127, 31685, 81495, 80251,
    203500, 165675, 115619, 121777, 40585, 46924, 35142, 26389, 32070, 60522, 9589, 149915,
    166087, 106018, 137206, 192417, 154411, 170843, 79046, 156308, 189121, 16367, 86958, 176447,
    145615, 182605, 140915, 107959]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [23500, 19392, 17084, 55406, 134140, 18686, 55388, 49292, 18793, 97305, 78104, 121231, 33724,
    97338, 111238, 33839, 54198, 50822, 134839, 284, 62768, 31734, 76653, 62796, 31607, 39232,
    195211, 81908, 581, 85824, 141191, 111429, 39724, 25816, 17631, 167918, 30837, 17298, 86691,
    120834, 34118, 19760, 153592, 25216, 72502, 14226, 62035, 17401, 6461, 167830, 56065, 149287,
    193254, 6970, 97516, 49731, 76714, 79032, 52523, 161115, 158357, 171097, 143616, 19882, 25889,
    5828, 130824, 72173, 19050, 54104, 67794, 56024, 72086, 183471, 34427, 111508, 127915, 113808,
    49278, 76853, 34507, 150055, 25588, 38893, 207110, 56189, 94737, 61404, 7205, 49774, 7264,
    22051, 60684, 50459, 144991, 39874, 188913, 20510, 67733, 15555, 98039, 131388, 97741, 144379,
    145810, 125069, 150480, 81263, 20567, 26406, 40369, 7512, 66099, 128433, 164705, 86072, 72440,
    120936, 76990, 26354, 32895, 40195, 53338, 59759, 20234, 62147, 40215, 145832, 77006, 72726,
    20601, 70864, 27024, 34965, 17862, 72818, 66179, 70895, 90111, 168532, 161866, 166751, 46719,
    195425, 9387, 15894, 131819, 2899, 188170, 86274, 144213, 41629, 19100, 68856, 29912, 81988,
    115667, 41648, 15717, 125320, 213384, 51679, 140281, 137296, 15261, 61468, 135859, 78424,
    24598, 82213, 170585, 63435, 9115, 40743, 50607, 36078, 20861, 153834, 77412, 164770, 101591,
    175573, 183824, 71752, 186645, 8649, 155815, 219771, 159562, 77118, 164722, 142026, 110492,
    143801, 85078, 22894, 14843, 20948, 166136, 114760, 47994, 41998, 150654, 102414, 101950,
    30391, 115736, 57234, 36590, 137415, 205547, 42045, 162315, 2271, 41580, 51524, 30441, 166704,
    2994, 1557, 67970, 118170, 77081, 77387, 149564, 36033, 41793, 56864, 128146, 36493, 36123,
    15835, 148759, 90671, 8070, 2145, 161879, 99111, 9296, 127943, 80342, 15340, 70997, 119977,
    24713, 40856, 98826, 137547, 158062, 98874, 131627, 22067, 91715, 103448, 87846, 188958,
    87885, 164917, 203005, 143836, 110702, 151004, 217064, 127235, 151026, 68194, 27643, 159809,
    186231, 114891, 125003, 174946, 157659, 204301, 151106, 189895, 55153, 193506, 104091, 175723,
    99307, 27767, 177521, 111320, 178579, 42660, 69890, 183876, 215522, 3676, 204198, 178613,
    42861, 196482, 99433, 42936, 204575, 174031, 194484, 204609, 127516, 27948, 183977, 222198,
    199243, 183341, 91866, 216939, 88346, 192222, 112478, 10296, 93458, 199290, 121281, 83102,
    83117, 159963, 193615, 70156, 55219, 116595, 151932, 170784, 124870, 197456, 172695, 151993,
    209330, 107370, 114495, 58490, 208591, 11716, 214003, 172776, 118523, 37819, 124546, 16509,
    179344, 12029, 117271, 117309, 218883, 191245, 135520, 215082, 188562, 211442, 130115, 100442,
    147295, 172901, 164236, 218066, 213107, 167445, 48862, 84183, 75701, 96124, 107909, 143126,
    195786, 176554, 37979, 86490, 192853, 129269, 118617, 75772, 84315, 81102, 173227, 45181,
    89580, 170330, 38236, 144063, 212591, 38240, 156933, 120587, 108050, 207568, 199897, 65225,
    70277, 160889, 157034, 180890, 124038, 192901, 199443, 138990, 65317, 188002, 202046, 178084,
    13127, 13154, 121567, 124644, 100997, 59397, 49063, 124117, 32422, 134734, 209490, 54466,
    59439, 192378, 193009, 65841, 79083, 216861, 113724, 203387, 124159]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 2, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [39, 21955, 136485, 60417, 17168, 5561, 25139, 30770, 5548, 110609, 154596, 33797, 49471, 17721,
    97348, 23523, 17967, 130782, 62678, 495, 134995, 187377, 155391, 180210, 144923, 17496,
    183326, 134319, 50342, 81673, 6087, 81221, 67225, 17472, 62962, 25990, 34310, 5709, 33293,
    34389, 167700, 97612, 51104, 78085, 186101, 77932, 86530, 54647, 1023, 147814, 23583, 5963,
    26010, 159272, 25574, 80277, 61313, 19921, 46474, 164673, 14372, 19596, 77883, 19638, 465,
    65941, 7223, 46449, 6822, 34676, 130999, 96888, 39965, 39968, 35770, 150350, 15127, 130600,
    56726, 130929, 61143, 157445, 71719, 26135, 168833, 66007, 56561, 47336, 40615, 119643, 27011,
    68541, 119173, 102223, 63373, 69115, 119809, 131830, 112213, 7967, 140758, 140797, 99089,
    47504, 41420, 79580, 120154, 53064, 106047, 184643, 59871, 134289, 114016, 177297, 135250,
    128269, 131153, 121633, 150504, 26426, 24456, 26658, 26673, 148666, 72656, 41094, 141610,
    146063, 68903, 22790, 131736, 73338, 150415, 183479, 20832, 155806, 53357, 64018, 41264,
    85787, 27226, 176128, 8681, 41899, 47925, 101847, 8730, 136107, 32248, 183512, 2274, 61587,
    126236, 193469, 210237, 216702, 171738, 155959, 69524, 204190, 210331, 151020, 190938, 132037,
    210525, 191390, 142228, 143865, 208320, 168601, 27850, 187622, 198907, 219459, 189952, 220749,
    221940, 204326, 151286, 3855, 138197, 166903, 132504, 156561, 44307, 166052, 133615, 37985,
    45050, 176985, 5417, 85471, 208971, 217276, 195635, 210386, 193215, 76379]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [31577, 94633, 17319, 155345, 126870, 59593, 5628, 159350, 76547, 106, 52496, 39566, 62848,
    19616, 153752, 47707, 1595, 19538, 114806, 25509, 76670, 62998, 101472, 15018, 153345, 139287,
    153199, 6078, 14953, 17543, 49370, 195218, 120850, 6716, 40422, 128327, 181710, 159592, 70973,
    79485, 111603, 33859, 6045, 54356, 1200, 153218, 191927, 59680, 15030, 105427, 47808, 72787,
    15101, 171141, 34947, 148693, 111818, 73299, 2618, 105697, 42139, 92905, 2186, 157546, 3187,
    55050, 27340, 106124, 82828, 207448, 193540, 88183, 192547, 174504, 147109, 113165, 136395,
    216074, 202629]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [5509, 13553, 144125, 126870, 59593, 33931, 5628, 94633, 22417, 52496, 17940, 159350, 134785,
    316, 19538, 47707, 153752, 6496, 139283, 25509, 76670, 62821, 30792, 128327, 901, 50380,
    67590, 14953, 30812, 62692, 130927, 119554, 153345, 153199, 120850, 40045, 14622, 207590,
    215218, 124215, 115524, 72787, 15101, 125990, 148693, 111818, 73294, 112043, 73299, 2635,
    134454, 164896, 64110, 2187, 51853, 124791, 163163, 20997, 27340, 175766, 207448, 147109,
    113165, 187321, 202629, 65035, 25377, 199662]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [13553, 25408, 5598, 144125, 17940, 94633, 140035, 153172, 50984, 136431, 134785, 52496, 19538,
    47707, 22643, 67635, 153754, 59545, 95240, 30792, 61155, 67590, 62692, 47170, 119554, 145289,
    40422, 178335, 22783, 171141, 20628, 96933, 30812, 125397, 101472, 190518, 40045, 178542,
    72787, 15101, 122904, 72888, 111818, 77372, 20763, 9193, 155610, 30212, 2187, 18230, 124791,
    77456, 87770, 215512, 27612, 136395, 65035, 49141, 199662]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [31577, 17319, 17940, 140035, 136431, 159350, 153172, 39566, 126870, 62848, 19616, 153199,
    47707, 1595, 114806, 153752, 105164, 46560, 150334, 139283, 61155, 25509, 120850, 101472,
    15018, 153345, 33859, 6078, 30812, 62692, 49331, 125397, 40422, 202048, 181710, 20628, 157546,
    79485, 111603, 6045, 14953, 34547, 195218, 153218, 191927, 40041, 113939, 72539, 119618,
    178335, 178542, 22783, 70973, 168555, 3094, 73299, 20763, 9193, 2618, 105697, 178490, 92905,
    2186, 106124, 193540, 222208, 136395, 65035, 49141]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [39, 144125, 136485, 60431, 13553, 17168, 22417, 49175, 17129, 25408, 110609, 5598, 55656,
    52496, 17940, 154596, 59545, 80626, 141063, 61155, 180210, 187377, 5689, 134995, 130782, 495,
    50342, 144083, 110187, 144923, 136963, 19538, 136431, 95240, 153754, 128367, 30792, 23523,
    33293, 61313, 14248, 34389, 105191, 97620, 76538, 80277, 24332, 67590, 62936, 5963, 62962,
    5709, 1235, 50380, 47707, 67635, 34676, 1200, 46630, 68676, 97612, 130927, 80517, 80714,
    78085, 6806, 113854, 6822, 71561, 62692, 23612, 34290, 209809, 14622, 47276, 66007, 128269,
    125387, 35770, 171141, 150350, 15127, 130604, 20062, 130929, 30812, 81223, 17472, 24293,
    119554, 157445, 131153, 46924, 110648, 40225, 22783, 56726, 72888, 79580, 53064, 34452, 46449,
    96933, 21981, 55465, 164673, 134289, 54364, 1054, 61141, 67015, 145789, 177297, 40045, 148356,
    2352, 26133, 56561, 163048, 114091, 150472, 30177, 121633, 34917, 122904, 26658, 35840, 26673,
    49855, 20268, 119809, 125990, 8390, 115685, 112043, 2635, 131717, 24642, 183479, 20832, 36102,
    68051, 64018, 135734, 126073, 2187, 41899, 51853, 47925, 124791, 101847, 150844, 126110,
    181727, 109165, 66598, 183512, 126236, 216702, 145696, 155957, 206221, 3394, 204326, 215317,
    58730, 193111, 129225, 123897, 212120, 5417, 85471, 79799, 208971, 45885, 167806, 122618,
    199662]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [21955, 5509, 5628, 33931, 33797, 94633, 62678, 183326, 5561, 153172, 21573, 62821, 19575,
    46474, 19596, 17496, 17967, 153199, 316, 81673, 86530, 49471, 901, 55983, 67225, 39905, 42213,
    21611, 54647, 39116, 1023, 147814, 159274, 97533, 67708, 101679, 59680, 128327, 148666,
    131830, 148693, 41264, 41420, 8172, 191390, 208320]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [21955, 150008, 5509, 5628, 22291, 33931, 49217, 94633, 13641, 183326, 294, 23755, 21573, 46560,
    19575, 62984, 19596, 39425, 97327, 316, 55983, 94646, 159274, 19801, 59680, 39905, 19445,
    72011, 21611, 141652, 901, 39116, 1023, 39128, 49667, 47170, 195803, 39466, 119546, 78142,
    67708, 101679, 128327, 72574, 99022, 41694, 68564, 163034, 131535, 154711, 191390, 142768]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [150008, 5509, 38709, 22291, 33931, 49217, 31558, 13641, 153172, 294, 21573, 6414, 5561, 23755,
    46560, 140035, 141652, 55983, 150334, 94646, 195803, 67225, 19801, 78142, 98682, 154711,
    72011, 39128, 31685, 49667, 47170, 39425, 155454, 67708, 101679, 18069, 176054, 72574, 41694,
    59991, 9217, 51788, 183530, 215512, 184760, 142768, 176771, 105051, 37824, 191100, 180105,
    208489]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21955, 5509, 23797, 97348, 49217, 153172, 13641, 183326, 94633, 62678, 5561, 23755, 140035,
    46560, 17496, 33797, 81673, 141652, 55983, 125397, 67225, 19801, 78142, 39905, 102223, 54647,
    901, 1023, 31928, 31685, 47170, 17741, 34279, 56253, 178542, 41694, 109088, 141610, 20763,
    155806, 41264, 215512, 171738, 190938, 208320, 179875]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [60431, 144125, 22431, 5561, 17168, 38709, 25408, 49217, 5598, 153156, 23797, 153172, 17940,
    50872, 59545, 52496, 23523, 17702, 13641, 50342, 23738, 38844, 140035, 80626, 97348, 81673,
    46560, 114790, 19469, 6414, 18894, 165799, 22643, 95240, 212, 294, 72181, 33293, 17480, 76546,
    153754, 171857, 67581, 61155, 130782, 61313, 188755, 62962, 150334, 67225, 67691, 97620,
    78142, 136431, 141652, 20062, 80283, 1235, 24332, 134785, 164673, 79133, 103752, 90046, 19801,
    39478, 84991, 113854, 17389, 31928, 96933, 67590, 47170, 155037, 61170, 34279, 34290, 80517,
    145789, 26135, 97702, 7237, 72815, 134251, 68699, 62936, 62692, 77883, 18007, 171058, 6806,
    30792, 14622, 171141, 15127, 19445, 130929, 25204, 31685, 30812, 39032, 177297, 40045, 96888,
    111923, 15025, 111708, 163048, 150504, 92404, 72574, 22783, 98682, 122904, 15137, 27080,
    49855, 20640, 130604, 91673, 7967, 111818, 30212, 163142, 18263, 8816, 30871, 87770, 6045,
    33528, 54364, 18069, 130536, 148356, 96630, 32043, 40225, 178512, 178542, 187454, 150350,
    35844, 54886, 176111, 20268, 148041, 141855, 41694, 150388, 125990, 109088, 72888, 109246,
    77372, 20763, 2609, 131717, 183479, 20832, 36102, 53504, 135734, 174846, 102260, 135169,
    18230, 145956, 105938, 98355, 102430, 97809, 26936, 109165, 98469, 150719, 66598, 183530,
    203713, 142079, 215512, 216702, 208501, 218276, 109445, 146250, 106210, 69760, 181932, 205685,
    129659, 71276, 194538, 218668, 116452, 204423, 160520, 113033, 204481, 176771, 58730, 193111,
    37824, 5228, 179039, 170182, 173765, 218465, 94551, 85471, 167495, 197575, 135549, 113397,
    203263, 144693, 202738, 191709, 157268, 70567, 213199, 198520, 208489, 121202, 203804]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [17129, 49175, 13553, 29851, 22105, 495, 180210, 50380, 144923, 18724, 96832, 34389, 94646,
    119546, 154596, 90624, 71561, 55983, 187377, 97612, 121733, 47276, 35770, 102223, 60434,
    46449, 18025, 130927, 61238, 56561, 7470, 178469, 26658, 135887, 68051, 64018, 77135, 128185,
    70898, 183512, 77491, 126236, 206221, 204326, 215317, 196253, 81390, 209662, 134046, 167806]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [33655, 17129, 13531, 17192, 49175, 13553, 150008, 29851, 23755, 101397, 39128, 144923, 18724,
    50380, 21981, 67786, 87006, 31558, 154596, 90624, 71561, 187377, 61238, 154711, 14248, 55983,
    34389, 148443, 60459, 39425, 97612, 121733, 131153, 176054, 59991, 68051, 128185, 153333,
    126236, 145696, 155957, 127991, 206221, 142768, 196253, 220380, 105051, 167806]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [33655, 13531, 49175, 49199, 33673, 29851, 150008, 134182, 23755, 187375, 22105, 34661, 46101,
    121239, 30765, 101397, 50380, 67786, 49324, 32609, 90624, 68659, 96832, 34452, 54041, 47266,
    98056, 53565, 96848, 1088, 134404, 46310, 60459, 68676, 50542, 150125, 87006, 61238, 61784,
    59991, 128138, 99030, 68051, 20933, 47106, 67895, 54498, 126232, 69857, 171545, 167324,
    220380, 105051, 85375, 30592, 65068, 210153, 167806, 153068]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [33655, 13531, 49199, 33673, 46101, 22105, 34661, 76683, 101403, 32609, 68659, 67786, 49324,
    31837, 125776, 154596, 96832, 34452, 134404, 39140, 24203, 121733, 47266, 39968, 35564,
    154711, 1158, 96848, 34484, 1088, 46484, 46310, 18025, 150125, 87006, 72349, 61784, 66112,
    129950, 7470, 7839, 178469, 102223, 47426, 68970, 99030, 54266, 69348, 122309, 24736, 73590,
    126232, 57478, 69857, 99464, 202349, 196253, 175201, 84079, 135512, 30592, 217206, 181339]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [60417, 5561, 38709, 25139, 153172, 18724, 60434, 17940, 140035, 46074, 38844, 154596, 97348,
    23523, 67581, 33797, 136431, 33859, 81673, 17239, 17963, 39567, 130778, 22643, 34389, 19469,
    34661, 212, 33293, 155037, 134319, 180210, 47170, 136562, 105164, 31685, 171857, 171058,
    111496, 61155, 96933, 62692, 14497, 22594, 195218, 67225, 34484, 134785, 164673, 147812,
    49331, 80558, 67691, 61170, 130995, 141710, 81822, 113854, 31928, 46484, 30812, 39140, 175553,
    80517, 72349, 7223, 6045, 17389, 130929, 59871, 77883, 101472, 39478, 96888, 7237, 39968,
    124610, 46449, 18025, 150334, 145289, 49752, 71719, 161132, 78356, 119618, 20163, 92404,
    167963, 102223, 9521, 20628, 178136, 33271, 25204, 134289, 20093, 40041, 18069, 101512, 46891,
    72693, 96630, 40615, 119643, 150504, 80785, 162508, 63311, 22783, 129950, 7470, 7839, 63201,
    178469, 145902, 7967, 85787, 163142, 50516, 155687, 159653, 111603, 79580, 93013, 98500,
    87770, 155867, 77491, 61587, 6741, 56045, 32012, 113939, 178542, 187454, 41667, 150388,
    141610, 47426, 109246, 121864, 27403, 47881, 2530, 77372, 143766, 20763, 124267, 183479,
    20832, 61513, 53357, 54266, 35515, 20336, 102260, 155877, 176128, 164896, 91229, 18226,
    124628, 79485, 92966, 73810, 98355, 166159, 102430, 122309, 105763, 131605, 153370, 77456,
    189569, 142058, 142079, 202944, 197152, 126232, 193469, 222226, 202986, 145107, 171738,
    207915, 146157, 180352, 151020, 186177, 82863, 142228, 143865, 181932, 146360, 172130, 206986,
    27813, 10098, 99464, 114351, 218668, 104579, 145516, 127103, 3855, 112502, 166903, 132504,
    91093, 194721, 115394, 198015, 75119, 37828, 58736, 100291, 135512, 85375, 205040, 139673,
    222208, 152316, 173022, 173755, 186342, 173060, 177142, 217922, 37985, 12430, 154885, 193898,
    49005, 203263, 108201, 202738, 134059, 76379, 49141]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [39, 5548, 126870, 31577, 49471, 49246, 92218, 38808, 17723, 96069, 54246, 62848, 114806, 59544,
    134995, 25990, 110609, 153156, 77932, 144923, 495, 62962, 97612, 61050, 80684, 34547, 167700,
    14023, 26010, 159272, 96716, 5709, 868, 39172, 155391, 46560, 27011, 150350, 86530, 61313,
    1023, 19921, 46468, 19616, 6087, 19638, 17472, 183326, 177247, 63154, 56561, 72539, 35770,
    131830, 203768, 153345, 53064, 465, 81859, 92519, 26135, 39965, 168833, 135250, 202048, 47336,
    150472, 30177, 20181, 24456, 181710, 26658, 26673, 130604, 140758, 140797, 51372, 24677,
    27198, 178490, 135169, 71401, 150820, 47925, 79585, 32248, 183513, 189595, 129621, 3394,
    191390, 208320, 168601, 178606, 187622, 151286, 94376, 16487, 23851, 136395, 85471]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [39, 144125, 17168, 5548, 23797, 25408, 52496, 5598, 30780, 17702, 110609, 23738, 5689, 114790,
    59545, 49471, 187377, 61313, 79133, 34279, 186101, 134995, 495, 46560, 97620, 92218, 50342,
    95240, 144923, 62962, 97612, 96716, 30792, 29885, 27011, 150350, 50872, 77932, 134251, 17721,
    19921, 67590, 153754, 81859, 26010, 39965, 35770, 171141, 15127, 72815, 91673, 30212, 30871,
    53064, 54647, 1235, 46474, 6822, 54364, 6087, 17480, 40422, 26135, 168833, 15025, 56561,
    40573, 47336, 30177, 20181, 119173, 122904, 26658, 26673, 20268, 130604, 119809, 131830,
    140758, 72888, 135169, 145956, 47925, 109165, 66598, 32248, 183512, 215512, 216702, 208501,
    210530, 204481, 196253, 193111, 16487, 12141, 45050, 85471, 217276, 170375, 193215, 167806,
    199662, 104613]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [33655, 13531, 49199, 22431, 17164, 144125, 5548, 33673, 25408, 5598, 22105, 52496, 46101,
    38808, 13669, 49246, 71924, 62848, 50342, 17702, 5689, 34279, 46310, 114790, 6806, 50872,
    61050, 61313, 20074, 14023, 97620, 78142, 26135, 96832, 34452, 46560, 121733, 61784, 91673,
    120115, 34717, 868, 96848, 67590, 153754, 101403, 17480, 65927, 66112, 67657, 81978, 98682,
    171141, 62706, 109088, 72888, 68970, 99030, 135169, 35564, 8816, 120029, 53064, 183513,
    208501, 69760, 69857, 182010, 194538, 167335, 196253, 170182, 85471, 191709, 213199, 25376,
    33184, 70677]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [140026, 50273, 49199, 17164, 5548, 33673, 30780, 52496, 13669, 31577, 38808, 5598, 49246,
    71924, 197, 62848, 19832, 17723, 61050, 17343, 68526, 134251, 96848, 167700, 33231, 101403,
    114790, 72539, 24738, 153156, 77922, 868, 19921, 46468, 67590, 165625, 153754, 17480, 14023,
    46560, 60448, 65927, 81859, 26135, 66112, 51279, 81978, 113886, 91673, 24677, 26519, 46266,
    34547, 49324, 70817, 53284, 157447, 112145, 61784, 40573, 47336, 26218, 105354, 26658, 57066,
    120115, 79433, 178490, 135169, 35564, 131489, 20930, 47969, 85237, 141772, 120029, 79585,
    32248, 183513, 20465, 69857, 132323, 182010, 176305, 183389, 94376, 23851, 170144, 50754,
    136395, 191709, 33184]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [13531, 33655, 61766, 32682, 49199, 38709, 33673, 25408, 5598, 153156, 121217, 50872, 65887,
    13669, 13900, 80198, 55660, 78104, 97348, 46101, 17427, 19469, 212, 38844, 22105, 130778,
    55416, 55818, 52802, 65927, 53284, 72023, 49331, 33231, 55850, 121727, 101403, 17480, 14023,
    55909, 114790, 17631, 188755, 127763, 31837, 67691, 61170, 76630, 135043, 130227, 96933,
    46484, 67590, 5882, 62901, 207118, 67225, 154484, 171058, 125776, 14248, 47170, 46310, 46330,
    1311, 25982, 39656, 79108, 34264, 34452, 14161, 19681, 72339, 25960, 32609, 70913, 96848,
    134785, 164673, 22643, 67794, 134404, 55465, 67786, 77883, 39140, 191964, 150125, 29885,
    34661, 1158, 130804, 34484, 6045, 113854, 26082, 49324, 6741, 17389, 49541, 92794, 61784,
    49806, 20163, 149011, 129950, 81978, 63201, 27045, 166454, 140511, 20628, 41694, 141610,
    71614, 61382, 191920, 177297, 20510, 145848, 148356, 149965, 63272, 155497, 47266, 92552,
    80317, 40182, 124610, 92404, 162508, 72608, 7839, 98682, 98152, 35844, 145629, 17862, 176111,
    163005, 150729, 140281, 7967, 166751, 128138, 8433, 122700, 120115, 41808, 131745, 162285,
    53504, 66437, 96295, 8049, 35564, 120014, 15894, 80566, 85237, 92990, 171125, 24755, 134525,
    15490, 155867, 103448, 183530, 155037, 22761, 158496, 56378, 7570, 85856, 143689, 145995,
    105608, 176729, 50411, 143654, 98622, 158716, 57024, 86565, 210971, 72693, 96630, 136020,
    40573, 26354, 67455, 46968, 81953, 82145, 137296, 85946, 178136, 128146, 73355, 20336, 42169,
    163142, 57172, 90671, 51943, 150882, 101936, 127442, 122315, 18310, 68593, 111603, 87485,
    91715, 98500, 19171, 22381, 82515, 54498, 22051, 8978, 56192, 22907, 26274, 203500, 131307,
    47768, 129541, 92145, 79257, 119749, 26493, 57066, 146085, 63547, 98355, 60088, 24727, 105790,
    66549, 153614, 51491, 143823, 2297, 68190, 55096, 126211, 207719, 197152, 23688, 126232,
    215512, 137634, 157581, 174424, 159082, 209840, 218276, 154735, 69746, 110927, 71121, 71463,
    135621, 175723, 198892, 123149, 202764, 69857, 186624, 183341, 218668, 116452, 219181, 201432,
    112478, 151302, 203105, 184775, 88397, 106648, 203780, 83144, 192588, 10468, 28074, 176617,
    73971, 176159, 215694, 169503, 192605, 106847, 217506, 106889, 10778, 132686, 163681, 160143,
    163705, 134624, 151969, 90372, 11520, 192766, 144326, 205191, 196922, 115394, 201627, 195305,
    37390, 218601, 114495, 113033, 156610, 120440, 94343, 172785, 172814, 84047, 75367, 180049,
    16539, 164207, 170136, 212487, 94478, 173022, 170182, 182522, 58855, 170237, 103095, 95212,
    181126, 58950, 115471, 138925, 217206, 210127, 190368, 133869, 127678, 221509, 196679, 79856,
    38426, 67161, 168209, 135582, 110569, 65455, 204089, 193122, 186357, 141047, 202738, 191709,
    199559, 178084, 201858, 59357, 13199, 23409, 214820, 110106, 100983, 141491, 140482, 198520,
    17035, 45864, 54466, 192378, 153044, 203826, 33184, 13426, 59458, 70677, 211636]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 2, -1) (1, 0, 1) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [50273, 134140, 25139, 17164, 19392, 33797, 153172, 29804, 17963, 62848, 17940, 52496, 65903,
    76481, 50342, 61155, 71924, 54248, 49246, 97338, 85623, 165625, 21984, 25816, 111496, 25736,
    115503, 61352, 92071, 61050, 34759, 165634, 46344, 46560, 141710, 25429, 111429, 171857,
    56045, 25216, 144951, 54623, 6841, 19832, 167830, 25204, 95477, 72502, 193254, 46546, 31685,
    111508, 892, 31797, 24377, 15512, 140080, 122884, 7237, 128381, 91519, 144379, 150480, 35515,
    155397, 18025, 14511, 94829, 71719, 66112, 111578, 15609, 124200, 49581, 145810, 150504,
    67657, 32497, 41648, 131693, 47426, 78424, 61513, 41280, 47092, 48028, 80586, 15466, 141772,
    30420, 35650, 34654, 1251, 147812, 135672, 1452, 177266, 109193, 8321, 40530, 86221, 145832,
    178542, 22783, 17674, 187454, 35876, 102209, 153931, 20234, 145902, 168532, 161858, 61468,
    174654, 125990, 91673, 8460, 20851, 148509, 36541, 102260, 92966, 166136, 73810, 114760,
    15918, 137545, 56916, 27279, 73826, 98874, 82587, 85261, 36246, 120029, 48071, 61553, 79046,
    181633, 166704, 2330, 203058, 135971, 204301, 128251, 99249, 126310, 198205, 27767, 137879,
    99464, 127083, 10300, 122410, 193584, 127103, 185109, 55219, 177536, 184054, 135428, 36755,
    157833, 151718, 132712, 74919, 44189, 11537, 113014, 75312, 94376, 37828, 179344, 84079,
    135512, 173755, 118578, 50746, 144023, 182605, 65050, 212591, 140598, 197053, 173300, 124644,
    185933, 164652, 25376, 108721, 193009, 171026, 153108, 121202]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [23500, 17084, 5548, 5561, 140026, 19413, 46243, 31577, 38808, 46074, 60448, 23523, 5715, 6970,
    70817, 143616, 50822, 76853, 34547, 153592, 50432, 7223, 49278, 46468, 79032, 39232, 162886,
    24203, 7013, 81263, 26519, 47969, 171118, 24738, 79585, 61297, 81822, 25889, 17401, 1023,
    46449, 19921, 59871, 134289, 130824, 55478, 165799, 122862, 189678, 62147, 26218, 40195,
    105354, 178469, 47002, 131830, 203768, 153832, 85787, 20930, 136623, 137378, 20416, 205547,
    134532, 188170, 86274, 99307, 43120, 112502, 183389, 58490, 143076, 23851, 123759, 167445,
    84183, 37979]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [144125, 22431, 17084, 55388, 5561, 50859, 5689, 80626, 50822, 23523, 187375, 78142, 18793,
    49278, 105242, 90046, 143616, 46074, 54041, 84991, 153592, 80517, 97620, 134369, 97305, 22574,
    76853, 59871, 79032, 39232, 24203, 7223, 81263, 72815, 109088, 153834, 77412, 41998, 24736,
    49217, 81673, 49650, 81822, 25588, 25889, 17401, 96832, 1088, 68699, 165799, 34279, 2351,
    26135, 1702, 125650, 98578, 40195, 178469, 15137, 90111, 140399, 72888, 99030, 20832, 79564,
    57234, 188170, 98469, 86274, 69760, 99307, 42660, 43120, 180483, 156271, 115351, 144245,
    58490, 167335, 31198, 167445, 84183, 37979, 218465, 194958, 12430, 196661, 209490, 59439]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [5501]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [5501]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [134140, 144125, 22431, 55388, 17164, 18815, 49217, 153172, 50859, 17940, 76481, 80626, 29804,
    61155, 18793, 50342, 52496, 5689, 46074, 97338, 50822, 25482, 187375, 134207, 84991, 30765,
    72073, 61352, 62796, 105242, 34290, 54104, 68699, 54041, 72502, 54623, 46560, 90046, 78142,
    1118, 20074, 144190, 127924, 87006, 61238, 31700, 115503, 144951, 140080, 34279, 30792, 33289,
    25204, 54364, 6841, 49650, 61313, 96832, 1088, 193254, 171097, 49774, 7237, 150480, 134369,
    51656, 54886, 90111, 51679, 20062, 25588, 51010, 51169, 31777, 17401, 31685, 145341, 17548,
    79032, 153592, 15512, 18007, 2351, 145789, 31990, 70937, 40041, 170721, 98578, 135276, 14716,
    98056, 150504, 22783, 18112, 72815, 41648, 168532, 141855, 161866, 140399, 91673, 109092,
    109039, 110365, 99030, 77412, 126073, 105717, 53565, 41280, 166136, 114760, 41998, 24736,
    57234, 87770, 86274, 1251, 54071, 95671, 66112, 102002, 111708, 15555, 1702, 78949, 92569,
    150442, 103838, 1452, 177266, 8321, 98039, 32895, 178542, 187454, 15137, 153898, 34965,
    200142, 61468, 125990, 147930, 147947, 131693, 54896, 68970, 41793, 2029, 20832, 20861,
    102260, 126081, 139422, 103425, 73830, 69348, 79564, 67895, 98469, 162315, 61553, 123008,
    82634, 92260, 131937, 208501, 137692, 169199, 109445, 135971, 69760, 219206, 181943, 198205,
    27767, 137879, 42660, 43120, 73959, 157716, 135428, 213323, 156271, 115351, 219877, 144245,
    151718, 132712, 136465, 174520, 83422, 167324, 221201, 160520, 81556, 167343, 145317, 215192,
    172742, 183174, 147337, 159191, 12261, 218465, 205949, 113273, 194958, 167523, 144063, 210153,
    212591, 140598, 197053, 189421, 196661, 173300, 13127, 215152, 213199, 59439, 67405, 208489,
    121202]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [17084, 5561, 17963, 19392, 97305, 39859, 49278, 49246, 1288, 158022, 62848, 5836, 25216,
    130824, 76853, 46344, 111429, 25816, 24203, 97620, 6806, 143616, 22574, 81673, 25889, 868,
    23588, 165625, 144193, 183317, 149287, 80517, 7512, 144379, 145810, 20640, 72888, 47426,
    18336, 72086, 111508, 33528, 47685, 147812, 165799, 153754, 40369, 96888, 94829, 125650,
    32746, 40195, 81255, 102223, 150592, 153834, 61513, 92966, 47106, 188170, 120029, 164917,
    217064, 99307, 55171, 99464, 151391, 165905, 169934, 172695, 58490, 84079, 135512, 50746,
    37979, 30592, 94551, 75772, 85471, 209490, 193009, 65841]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [23500, 49175, 38724, 5561, 29851, 17168, 17084, 97305, 23755, 39859, 23523, 49278, 1288, 17702,
    134182, 130824, 181615, 68659, 6806, 81673, 33528, 60459, 97620, 62066, 145814, 20640, 33724,
    72086, 134281, 134858, 23588, 147786, 79133, 153754, 149287, 76714, 141718, 178512, 122904,
    111818, 41109, 153834, 30212, 174846, 20933, 47106, 188170, 170842, 99307, 152042, 58490,
    208591, 220380, 94551, 129269, 75772, 209490, 200500, 193009, 203804]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [5501]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [5501]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [5501]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [5501]
private theorem eq55 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [19392, 38709, 19361, 25139, 33673, 17164, 140026, 50273, 134140, 33742, 25429, 85623, 153172,
    19413, 60442, 121231, 50872, 153743, 46385, 68526, 31275, 130778, 46266, 197, 29786, 71924,
    65901, 144087, 23523, 33797, 212, 33954, 54647, 70913, 31797, 49324, 147814, 46330, 155037,
    31685, 46468, 892, 18941, 61297, 70773, 34547, 1311, 80277, 95477, 868, 24377, 25216, 18025,
    14511, 52834, 34661, 59871, 164677, 175553, 31837, 17970, 19921, 70817, 111496, 26082, 49331,
    17631, 51067, 92071, 171068, 121727, 162886, 167850, 6312, 34759, 22462, 165625, 165634,
    19832, 165151, 25816, 49490, 39512, 186110, 39172, 108943, 25736, 158176, 19778, 53301, 46546,
    141710, 76683, 183467, 56045, 135079, 6841, 149842, 195418, 54524, 166423, 55478, 118966,
    105219, 72349, 119522, 39160, 95643, 86546, 2510, 97888, 7559, 79247, 7316, 124200, 47336,
    26218, 56634, 166390, 178542, 77038, 154660, 105251, 1388, 155497, 71719, 189678, 203500,
    50411, 190536, 119070, 134758, 30943, 32497, 40687, 140511, 30031, 2516, 149564, 165410,
    77404, 155813, 150820, 131489, 15340, 127442, 93130, 85237, 101959, 90718, 79046, 39878,
    194309, 7013, 52600, 122862, 92552, 79257, 35132, 128381, 35825, 98682, 67054, 171974, 102223,
    63066, 47426, 8460, 122700, 118170, 162065, 168862, 79433, 115793, 41808, 136040, 47496,
    72944, 51839, 64130, 101605, 135088, 92962, 15388, 137545, 48028, 56912, 27279, 82587, 68607,
    77456, 77481, 134532, 181637, 95299, 49541, 158706, 40573, 15195, 35893, 155545, 77322, 35956,
    2530, 3094, 35446, 143725, 20763, 119868, 186706, 124267, 18176, 153832, 36123, 36142, 66455,
    126081, 35564, 121273, 94802, 127943, 153957, 118251, 90202, 105553, 31146, 47969, 15918,
    157557, 42044, 141772, 60127, 54445, 155867, 73244, 9589, 148509, 119948, 166641, 35614,
    131605, 174911, 178222, 186177, 42447, 3342, 145182, 165850, 184930, 204301, 198178, 198218,
    146360, 3574, 137930, 161268, 197083, 218498, 64758, 186622, 42886, 99444, 166863, 194484,
    222245, 134582, 10283, 68231, 48299, 122410, 183995, 106626, 218098, 110950, 171771, 28004,
    67373, 182070, 128692, 28074, 184054, 140134, 203156, 142434, 127128, 88468, 146701, 185147,
    216581, 4021, 48474, 203359, 163705, 158339, 186279, 191566, 192038, 104875, 86294, 199003,
    218532, 169630, 80902, 43837, 88759, 146827, 43952, 203420, 79691, 205006, 109667, 191181,
    205299, 212283, 99946, 143951, 200166, 83676, 60311, 4746, 107246, 184147, 171357, 97262,
    83730, 74919, 176321, 11520, 44189, 144326, 183389, 167323, 198015, 37468, 86958, 152113,
    213103, 123707, 201660, 141108, 135923, 107662, 94376, 143076, 23851, 100262, 84071, 123759,
    145615, 199377, 164130, 200048, 152286, 141562, 133497, 170117, 25374, 178260, 152316, 190336,
    100453, 172901, 44849, 173045, 195700, 107863, 117497, 124382, 29106, 84208, 195786, 205060,
    89465, 133617, 30578, 182605, 176599, 207630, 187941, 138885, 170296, 94560, 16745, 154864,
    126694, 173300, 167568, 200076, 190408, 124583, 155295, 198474, 168908, 200632, 185857,
    147664, 213264, 117847, 202738, 175355, 134059, 45723, 185933, 32422, 185943, 214700, 17035,
    104541, 53172, 171026, 211636]
private theorem eq56 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 2, 1) (1, 0, 1) c56 =
  m56 := by decide +kernel
private noncomputable def c57 : List Nat :=
  [24156, 55388, 13574, 17117, 46164, 49246, 17204, 31577, 153726, 38808, 80627, 33786, 97348,
    134183, 126905, 134158, 77866, 67581, 19614, 29806, 126870, 5719, 135014, 62848, 134303,
    46449, 38826, 157447, 26032, 67590, 15524, 6327, 101433, 81822, 33271, 46312, 144951, 111475,
    85647, 81786, 90044, 25589, 1099, 155397, 25851, 136562, 105164, 22610, 81495, 33900, 62039,
    5926, 39002, 19620, 6087, 125644, 6261, 23760, 55941, 15053, 137274, 52486, 50917, 1595, 433,
    90761, 111429, 76584, 17496, 9481, 78273, 134416, 7690, 32758, 162508, 51663, 80684, 6249,
    46560, 62876, 20121, 80251, 110223, 125947, 135791, 145421, 104784, 136130, 24570, 105366,
    118865, 115969, 14127, 39140, 148971, 136094, 111714, 40473, 61993, 155517, 47320, 40585,
    150504, 77006, 77255, 7096, 114751, 113886, 148664, 54896, 178136, 51731, 93058, 24486, 73338,
    1998, 3165, 47524, 98824, 51918, 118792, 166159, 48036, 137402, 40941, 102513, 78491, 6045,
    47682, 46585, 72543, 82003, 26389, 98097, 40993, 162909, 32070, 105849, 181710, 27042, 147844,
    159460, 140285, 7945, 82399, 90179, 9127, 109279, 3080, 73725, 79379, 149915, 178490, 92905,
    131514, 99127, 214709, 87615, 137206, 126121, 87025, 73810, 8786, 150882, 27493, 105966,
    134495, 134502, 67349, 93012, 8188, 87748, 205547, 24813, 2321, 95717, 180499, 126496, 178731,
    83287, 201567, 221653, 136696, 193748, 208109, 16367, 83537, 163834, 74546, 11260, 11286,
    202191, 83631, 107223, 130059, 222262, 75178, 81009, 83962, 190863, 120507, 75392, 135512,
    221850, 201091, 16581, 170082, 147295, 170144, 172970, 180001, 50754, 136395, 107959, 129358,
    45387, 108370, 189661, 222281, 89902, 205496, 206054, 108799]
private theorem eq57 : m56 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 4, 3) (1, 0, 1) c57 =
  m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [17083, 19388, 50332, 32478, 49155, 71872, 101205, 134171, 5548, 33859, 49264, 185990, 33814,
    76538, 76853, 165675, 15084, 17360, 357, 153599, 149160, 110345, 19050, 153226, 22817, 115619,
    72522, 98592, 1506, 104675, 109292, 36541, 53531, 61050, 1023, 38913, 162173, 80688, 20536,
    20161, 27363, 111978, 73690, 145028, 60522, 42199, 192417, 92956, 155837, 170843, 126490,
    156308, 202708, 43739, 189121, 222298, 192395, 31216, 147709, 16912, 101026, 183396]
private theorem eq58 : m57 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 8, 7) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [19388, 23716, 54248, 5548, 72166, 33859, 180210, 49264, 33814, 76853, 185990, 46344, 55850,
    581, 34118, 60498, 61050, 38913, 130824, 25947, 122781, 101472, 66041, 19050, 67794, 147834,
    87358, 104675, 15084, 36541, 53531, 86827, 154596, 113854, 1023, 52617, 20163, 145810, 24591,
    145902, 73690, 145028, 27415, 9158, 73355, 176128, 42199, 18226, 79485, 93110, 9387, 73826,
    79585, 2994, 151644, 200747, 208415, 43739, 189121, 99845, 91484, 222298, 90726, 94002,
    107777, 31216, 197094, 111378, 101026]
private theorem eq59 : m57 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 8, 5) (1, 0, 1) c59 =
  m59 := by decide +kernel
private theorem sp59 : fastSparse 18 20 m59 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [23502, 19388, 101205, 49155, 5528, 22292, 23716, 54248, 141219, 125, 17343, 46891, 46484, 1110,
    153599, 147786, 55850, 34118, 180210, 72023, 145902, 80688, 66041, 67794, 20163, 145810,
    159494, 145028, 9158, 36541, 53531, 82312, 133337, 110274, 192395]
private theorem eq60 : m57 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 8, 5) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [54008, 50332, 17083, 19388, 22292, 38773, 130726, 71872, 54248, 5528, 5548, 134171, 97341,
    25254, 49155, 33814, 78157, 77938, 165675, 136065, 49406, 21643, 122781, 39478, 185990, 67794,
    22817, 98592, 68667, 61050, 39288, 85867, 20536, 159494, 42199, 119190, 155837, 136106,
    156308, 43731, 222298, 193873, 16926, 183396, 45910]
private theorem eq61 : m57 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 8, 7) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [55398, 46164, 49246, 55416, 97327, 31577, 68, 54248, 17204, 13669, 38808, 144168, 54198, 62848,
    61050, 5715, 80198, 17343, 67581, 134303, 180210, 46449, 34654, 5926, 207118, 137039, 101472,
    67691, 49426, 6045, 46484, 53284, 191964, 91586, 101433, 108951, 22610, 6261, 60448, 62998,
    127761, 113854, 111508, 155397, 34340, 34118, 127907, 87181, 62035, 81822, 96848, 62901,
    46344, 54623, 162173, 581, 111429, 14023, 46560, 148971, 39232, 144951, 433, 55850, 101403,
    105164, 22594, 150165, 111714, 149113, 55465, 6087, 6127, 86583, 150334, 39835, 39478, 66041,
    20121, 147834, 15053, 78273, 1452, 79188, 46891, 52617, 113886, 24591, 39140, 55818, 61382,
    94829, 7237, 143654, 109193, 82003, 24570, 105366, 145902, 141610, 131514, 214705, 135199,
    14474, 93110, 20930, 73826, 159653, 2243, 67794, 40041, 149965, 61784, 202048, 40473, 26274,
    61993, 135791, 62147, 72539, 20163, 145810, 136130, 77006, 105849, 68541, 201375, 35331,
    174654, 178136, 59806, 165380, 24486, 178490, 176136, 26823, 127410, 18226, 73446, 86827,
    53587, 87709, 126121, 120014, 73810, 121394, 150882, 150655, 166159, 73878, 122309, 41549,
    85261, 15466, 20416, 48071, 40941, 183513, 102513, 22381, 78491, 25623, 40350, 145289, 177297,
    32012, 40195, 86221, 137274, 181710, 140281, 144970, 131830, 203768, 131693, 9127, 77379,
    113906, 114215, 1998, 47483, 26743, 73355, 63547, 36541, 85787, 18209, 189741, 47524, 134495,
    111603, 42016, 2899, 205547, 120029, 61553, 2297, 54506, 219593, 42512, 202850, 175723,
    193540, 69857, 206984, 174981, 163388, 196482, 99464, 42966, 171270, 219181, 193601, 106648,
    203977, 172346, 177536, 73971, 106847, 83287, 180549, 166209, 132686, 151701, 136696, 215351,
    189121, 28571, 91484, 83537, 93983, 205822, 146914, 28638, 44047, 130059, 160385, 21336,
    113014, 163947, 75119, 176447, 179344, 135512, 205040, 218883, 79752, 197723, 170136, 218066,
    173755, 187921, 156953, 121953, 12718, 197094, 66950, 29497, 212872, 205496, 121567, 180919]
private theorem eq62 : m56 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 4, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [23500, 24156, 13574, 5561, 5548, 55388, 153726, 134183, 97348, 49264, 157447, 134158, 19050,
    62764, 14161, 6249, 39724, 5694, 19614, 1099, 19620, 76584, 55941, 136094, 185990, 32758,
    29806, 33900, 33271, 25204, 1595, 136562, 90761, 17496, 200004, 7690, 120936, 98152, 51663,
    114751, 76853, 1023, 50917, 34474, 39002, 130824, 46497, 46585, 47320, 96630, 145421, 150504,
    81263, 40993, 27042, 7486, 102199, 115649, 148664, 82399, 73698, 73725, 115969, 79465, 92905,
    3165, 54987, 137206, 22894, 8786, 98874, 24813, 2994, 2321, 201099, 170082, 170144, 100575,
    50754, 136395, 84386, 31216, 111378, 100983, 101026]
private theorem eq63 : m62 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [23500, 33655, 13531, 5548, 5561, 78104, 49199, 46243, 17940, 61170, 97348, 159272, 29804,
    126870, 22643, 46312, 81908, 114790, 38844, 1023, 34452, 47170, 136562, 167830, 120936, 7486,
    49264, 33271, 25204, 14161, 72502, 14410, 72693, 96630, 145421, 150504, 81263, 20567, 187454,
    98152, 25350, 79585, 19469, 17389, 5882, 77883, 115503, 90760, 39724, 46585, 7223, 102199,
    57066, 20851, 171118, 60088, 98874, 134502, 98947, 2994, 143865, 185105, 55219, 201627,
    118523, 100575, 107909, 37979, 181126, 50754, 136395, 140950, 189388, 84386, 100983, 101026,
    192378, 33184, 29653]
private theorem eq64 : m62 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 8, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private theorem sp64 : fastSparse 18 20 m64 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [23502, 33655, 13574, 13531, 18692, 5561, 61861, 52496, 49199, 25482, 5598, 17940, 97348, 25960,
    49155, 62845, 54183, 49217, 125, 22643, 114790, 153156, 29804, 38844, 34700, 34452, 19729,
    7486, 24755, 25204, 50917, 67786, 67590, 47170, 22113, 14161, 76584, 1492, 150504, 1859,
    187454, 98152, 68154, 19620, 173521, 46585, 72023, 7231, 72693, 40585, 124610, 114751, 125990,
    18195, 20851, 42169, 36192, 41280, 57202, 137378, 98874, 55031, 2934, 87485, 67107, 222316,
    118523, 45096, 217206, 189388, 100983, 164652, 192378]
private theorem eq65 : m62 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 8, 1) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 18 20 m65 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [23502, 13574, 144118, 17117, 55660, 22292, 49155, 153726, 101205, 134158, 134183, 125, 25482,
    135014, 54183, 114790, 157447, 67786, 81786, 136094, 72023, 90044, 33900, 1110, 1099, 50917,
    67590, 46312, 162252, 76584, 46585, 17496, 611, 56024, 39002, 153599, 19620, 62845, 118104,
    25960, 7231, 135832, 32758, 51663, 114751, 33859, 34700, 130838, 33271, 5882, 35036, 131066,
    90761, 111924, 144997, 119605, 47320, 1492, 26389, 178161, 150525, 31872, 78000, 82399, 73725,
    115969, 98727, 42169, 79465, 92905, 99127, 137206, 118792, 57202, 134502, 2934, 24813, 128548,
    197304, 136657, 54283, 222316, 201099, 170082, 100559, 218470, 136395, 84380, 189388, 84386,
    144693, 179294, 134015, 129458, 214820, 113628]
private theorem eq66 : m62 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 8, 3) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [5501]
private theorem eq67 : m56 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 4, 1) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [5501]
private theorem eq68 : m56 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 4, 3) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,4,-1) (1,0,1) R06.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,4,-3) (1,0,1) R06.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,4,-3) (1,0,1) R06.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,4,-1) (1,0,1) R06.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,4,3) (1,0,1) R06.union m56 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,4,1) (1,0,1) R06.union m56 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,4,1) (1,0,1) R06.union m56 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,4,3) (1,0,1) R06.union m56 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 19 dirs17 dirs19 (3,0,1) (0,1,0) (1,0,1) R06.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 19 dirs17 dirs19 (3,0,1) (0,1,0) (1,0,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo1.R06.PosY
