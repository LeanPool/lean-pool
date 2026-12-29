/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R09Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R09.PosX
/-- Packed bitset 0 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask0 : Nat := sunMask% [
  "34f2a5ffffffa0f0b122f0a164f4e576f4f520f0a121f0f5a8f8a938f0e121f0ada8faf9f7f3b3f8faaf20",
  "f2ag14/1f8a1g12/aa989cffffffcedefcdefcfc8ad88caf98fccedcecbafaeecb98acaadbfcfbbfbf8e9b",
  "8caafaag13/ca988f28f084ffffffa8f8f800f0f0ffffff54ffff00f0c040f0f5ccfdcd91f1f14ff4e5a9f",
  "afff3ffb398fa8810f2g14/44fec4g12/a0009022a2a24444c45444f44444e40004f48898881951f500ffa",
  "0a8faf8fbbbbb888a88000f8g13/428880200384ffffffa401d60f83816445c55545f44445c52001f48a99",
  "c95041e04801a0a8affcf333bb888b8800039g13/41f990f9999ffffffff0009af1c28ff56cc6f555fff46",
  "fe6ff00f6f8988af068e2f800a2ff8ffaff33b3f88a8af0069g14/10882f530f5fffffff131f2f1f0d1f57",
  "cd4ff74f4f1f0d0f138f4f9b8d8f1f0f0f130f0f9baf8f33ff3f9badfff32dg14/138d0g108/2a22e6ffff",
  "ffa26ab222a2a26666e67777f73662aaa222f6ffffff32f2e26222a2fbaafafffffffaaeea2222ag19/aae",
  "afefffffffdc8f8ffffffccceccdcccfca8c9a8a9c8fcg13/8cca8aaeafafbffbbeaeaaag18/c8c88ce480",
  "84ffffffe080d8c6c4c4cfc4d4d4fff4ffffffc080f4f898ccdfc0e0cf80e4e88af8f3b3b3c88aacg18/quadGeo2R09PosX_c0",
  "8880200084ffffffa22ff6c4c4c457f4f4ffffff88e88c0040f4ffffff1140e41000b4a8cafcf3f3b78a9a",
  "8c20028g13/400884ac8a9cffffffa408918f80806f45e454f4f4444ce44400f6ccdfcc1640e08e8fe8fff",
  "ffff733b3cc8af804028g19/a232bffffffff51a9f08bf9fdcdedfffffff11539fffffff8cfa9f1072ff00",
  "32bffffffff333bf889adfcededg13/401e9g109/20f2e6ffffffe646d400b2c06666e65f46f40042cf00f",
  "2ffa89ad8f042e08002e0ac8af8ffffff88cac92a2ag14/d00ac12080fcffffffa2c0908888884cc4c474c",
  "ff422f2f2ffffff8a9f8834c0e00180a6a88af8g12/22a2ag13/c4ccc46454c4ffffffe454f444c4d44cf4",
  "c45454f44444c4cfccfcffffff5f5fe44d44ecfccefcf777f7ccfeec54c6cg13/444cc4afeaafffffffaf6",
  "0980fc080cfcccc5f5ff54f46f41fd1f58ff8f83f6fe20f40bfafcff8fff3b38fca880f428g13/4f488824",
  "11f4fffffffc99fa20b1g14/6455f42011f4a8b9f8ffffff22f7f2a89bfff333f3a8dbf820f3g14/6019f8",
  "667ee6ffffffa2aab6b3bfb3666ee6ffffff226aa2222af6aabaaa3f6fef3faaa2fabafaf33bb3ffaaaa2a",
  "2bag13/eaaaaa30f184ffffffb0f090f4f4c454f4c454f5f410f08f10f0f49cf88910f0e250f0afb8faf8f",
  "3f3b39ffb9894f2g14/50f8802201a4fffffff131f31485b04445e554f5f4ffffff8001f4f899a81141e0f",
  "fffffac8bf8f733f3fa8bac020fag13/4009f0edccccffffffeccddd4fcfc4554fc6ffffff4c44c4f444fc",
  "fcfccc5455e4444ce5eccffdffffffccceccf45fcg13/666ee6"]

/-- Packed bitset 1 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask1 : Nat := sunMask% [
  "30f2a5ffffffa0f0b122f0a164f4e576f4f520f0a121f0f5a8f8a930f0e121f0a1a8faf9f3f3b3f8faaf20",
  "f2ag14/1f8a1g12/aa989cffffffcedefcdefcfc8ad88c8f98fccedcecbafaee8b98acaa9bfcfbbfbf8a9b",
  "8caafaag13/ca988f20f084ffffffa8f8f800f0f0ffffff54ffff00f08000f0f5ccfdcd11f1f14ff4e5a9f",
  "afff3ffb398fa8810f2g14/44fec4g12/a0009022a2a24444c45444f44444e40000f48898881151f100ffa",
  "0a8faf8fbbbbb888a88000f8g13/420880200384ffffffa001920f83814445c55545f44445c52001f48a99",
  "891041e00001a0a8aff8f333b3888b8800039g13/41f990f9999ffffffff00092f1828ff564c6f555fff46",
  "fe6ff00f6f8988af060e2f000a2ff8ffaff33b3f88a8af0029g14/10882f130f5fffffff131f2f1b0d1f57",
  "4d4ff74f4f170d0f130f4f9b8d8f1f0f0f130f0f9baf8f33ff3f9badfff32dg14/138d0g108/2222a6ffff",
  "ffa222b222a2a26666e67777f73262a22222f6ffffff32f2e22222a2fbaafafffffffaaaaa2222ag19/aae",
  "afefffffff9c8f8ffffffccceccdcccfc88c9a8a9c8fcg13/8c8a8aaeafafbffbbaaeaaag18/c8c888e080",
  "84ffffffe08090c6c4c4cfc4d4d4fff4ffffffc080f4f89888dfc0e0cf80a0e88af8f3b3b3c88aa8g18/quadGeo2R09PosX_c0",
  "8880200084ffffffa22ff644c4c457f4f4ffffff88e88c0000f4ffffff1140e41000b4a88afcf3f3b78a9a",
  "8c20028g13/400884ac8a9cffffffa400910f80804f45e454f4f44444e40400f6ccdfcc1640e08e8fa8fff",
  "ffff733b38c8af804028g19/2232bffffffff1129f00bf9fdcdedfffffff11539fffffff88fa9f1072ff00",
  "32bffffffff333bf889a9fcededg13/401a9g109/20f2e6ffffffe646d400b2c06666e65f46f40042cf00f",
  "2ffa89ad8f042e00002e0a88af8ffffff888ac92222g14/500ac12080f4ffffffa2809088888844c4c454c",
  "ff422f2f2ffffff8a9f8830c0e00180a2a88af8g12/22a2ag13/44ccc46454c4ffffffe454f444c4d444f4",
  "c45454f44444c4cfccfcffffff5f5fe44544e4fccefcf777f7ccfeec5446cg13/444cc4afeaafffffffaf6",
  "0900fc080cfcccc5f5ff54f46f41f51f58ff8f83f6fe20f40bfafcbf8fff3b38fca880f428g13/4f488020",
  "11f4fffffff899fa20b1g14/6455f42011f4a8b9f8ffffff22f3f2a89bfff333f3a89bf820f3g14/6019f0",
  "667ee6ffffffa22ab233bfb3666ee6ffffff226aa2222af6aabaaa3f6fef3f2aa2fabafaf33bb3ffaaaa22",
  "2bag13/eaaaaa30f184ffffffb0f090f4f4c454f4c454f5f410f08f10f0f498f88910f0e210f0afb8faf8f",
  "3f3b39ffb9810f2g14/50f8802201a4ffffffb131f31081b04445e554f5f4ffffff0001f4f899a81141e0f",
  "fffffa88bf8f333b3fa8ba8020fag13/4009f0edccccffffffeccddd4fcfc4554fc6ffffff4444c4f444f4",
  "fcfccc5455e44444e5eccffdffffffccceccf45fcg13/666ee6"]

/-- Packed bitset 2 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask2 : Nat := sunMask% [
  "g23/bg39/bg17/bg50/dg37/bg15/dffffdg47/bg15/bg38/bffbfbg45/bfbg47/bfffffffffbg30/dg15/",
  "bbffffffdfdg31/bbffffbg33/dfffdg22/bffffffdffffdg47/bdg23/dg83/dg23/dg220/bg20/dfffdg1",
  "0/bfbg21/dg38/dfffdg29/dg33/bg48/bfdg57/bg64/bbg11/dfdg21/dfdffbg18/bf9g48/dg35/dg45/d",
  "g112/bg55/d9ffbg17/bfbg18/dg25/bffbdfffdg31/bfffffffbffbg30/dfffdffffddg22/ddffffdg72/",
  "dffffbg20/dffdffdffffdg24/dff9fffffffbffffffdffffdg18/dfffddg20/bg60/bf9g44/bg39/bffff",
  "fffbffbg41/dg18/dfffffdffffdg42/dffffddg22/dfffdfdg18/dg58/ddg17/dg113/"]

/-- Packed bitset 3 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask3 : Nat := sunMask% [
  "g255/bg180/dg15/bbffffffffdg31/bfffffbg33/dfffdg22/bffffffdg53/dg23/dg349/dfffdg73/dff",
  "fdg29/dg33/bg173/bbg11/dg23/dg74/dg35/dg158/bg56/dg71/dfffdg39/bg33/dfffdffffddg28/dg1",
  "01/dg78/dg21/bg107/bg47/bg69/dg101/dg77/dg113/"]

/-- Packed bitset 4 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask4 : Nat := sunMask% [
  "g81/bg50/dg37/bg126/bg138/dg15/bfffffffdfdg31/bfffffbg33/dfffdg29/dffffdg47/bdg23/dg34",
  "9/dfffdg73/dfffdg29/dg33/bg48/bg137/dg98/dg35/dg45/dg112/bg56/9g20/bg20/dg29/dfffdg31/",
  "bfffffffbg33/dfffdg29/dg77/dffffbg20/dffdffdg29/dffdg14/dg23/dfffdg21/bg107/bg39/bffff",
  "fffbg63/dfffffdg53/dg47/dg59/dg17/dg113/"]

/-- Packed bitset 5 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask5 : Nat := sunMask% [
  "g255/bg180/dg15/bfffffffffdg31/bfffffbg33/dfffdg29/dffffdg48/dg352/bg20/dfffdg73/dfffd",
  "g29/dg33/bg48/bg124/bg12/dg23/dg74/dg35/dg158/bg56/9g71/dfffdg31/bfffffffbg33/dfffdfff",
  "fdg29/dg72/dg28/dg78/dg21/bg107/bg39/bfffffffbg63/dfffffdg53/dg47/dg59/dg17/dg113/"]

/-- Packed bitset 6 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask6 : Nat := sunMask% [
  "g23/bg57/bg50/dg37/bg15/dffffdg244/dg15/bbffffffffdg31/bbffffbg33/dfffdg22/bffffffdg52",
  "/bdg23/dg107/dg241/dfffdg73/dfffdg29/dg33/bg188/dg47/dg48/dg35/dg45/dg112/bg56/dg41/dg",
  "28/bdfffdg42/bg30/dfffdfffffdg23/dg109/dffffdg24/dffbfffffffbffffffdffffdg22/ddg128/bg",
  "47/bg44/dg24/dffffdg42/dffffdg23/dg24/dg77/dg113/"]

/-- Packed bitset 7 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask7 : Nat := sunMask% [
  "fffbbg16/eag16/aafbffaffffffffbffaffffffafbffafffffbbffffaafbfffag43/dfffffdffeff9ffaa",
  "ffffaffffffffbffaefdfbbafffffffffbfbfffffcg19/dffefffffaaeg15/efag30/bffbfbffffefbffaf",
  "fffffbbbfffaabg43/eefedfffdddfeefddfeeeg19/dfffecfffefcffffffffeeeedfefcg13/dfeefeffbf",
  "9g15/bfbfffffdfffffffdfffffbffbg11/bffdfbbbfbfbffffffbbfdfffffbfbfbg13/dfffdffffbdg16/",
  "eefffffdfffffffffefeg16/aefffabefffbffaffffffffaacaffffdg15/eedffffffdg15/efbffffdg11/",
  "dffffffcfffffffffafaffbbf8ffbaf8ffbffbffbfdfffbfdg16/edeg110/aeeeg14/afaag12/bfeabfbff",
  "afeffffffbfffeaffffffffbafaffffffffaeeabfag24/ag20/dfffdffffefebffbefbffafeg16/eabffaf",
  "afffffbffffeeg18/dffedeffba8dg14/eeefffffdddffffdg21/aebdfabfdffbff9ffbfbbffaaadg18/df",
  "eeffffeeeeg32/eeeffffffeg21/efcg14/efcg15/eedeffefdg15/eeeefffffffffefcffeeeffffffeg11",
  "/effeffeg14/eefeg26/bag32/9g17/bfffff9fbbg10/bbffdffeg20/dffeg113/afeg15/efeffffffdfee",
  "fc9feag16/eafa9febf8bffag10/eaf9ffeg23/effeg14/efaadfffdfffeffeg18/bfefeabfaffeffbffag",
  "12/bfbfbg13/dfefdffffffdg15/efedfffdddffefcdffecfdffffcg10/eeffefeefffefcffffffdffeecf",
  "fefeg13/dfeedeffeaag15/eeabdfffdddffffddfeeff9ffbfdffffffbfefeb9febbfbffff9ffffbb9ffa8",
  "9g18/dfefdffffbfeg14/bg21/bffbfeg12/bffffabfbbffffbffbfffbfbbg28/eg14/bfbbg14/efffffff",
  "feg14/bfbbffbbfbffbbbbffafbfffafbg15/effeffffcg16/eefdfffdfdfffff9ffb9ffffaffffffffbff",
  "aefdfffefbffafffffbff9ffb9f9g17/dffedfffffecg17/edffffdg17/cg10/eg12/dg10/ecg18/dffffe",
  "ffffddg18/dfffdfffffffdfffdffffffdg17/dfffffdg16/dg19/"]

/-- Packed bitset 8 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask8 : Nat := sunMask% [
  "g39/bg17/bg23/bg50/dfffffdg14/bffffffffbffbffdfbg68/bg30/bffbfbffffffbffbfffffffbg142/",
  "dg15/bfffffffdfffffffdg25/bfffbfbffffffbffdg23/dfffdg29/dg52/bdg23/dg349/dfffdg13/bg59",
  "/dfffdffffbg24/dg28/bffffbg11/bffffffbg169/dg108/dg17/bfffffdg17/dg167/dffffddffbg20/9",
  "fffffbffbg11/bg49/bdfffdg25/bffffbbfbfffffbffbg30/dfffdffffffdg22/dffffffdffffdffffffd",
  "g58/dffffbg19/bdfffffdffffdffffff9ffffdffffffbfffff9fffffbffffbffffffdffbfdg18/dfffdg2",
  "1/bg24/bg23/bffffbffbfffbg46/bg41/bfffffbffbffbbfbg54/dfffffdfffffdffbfffffbffffffffbf",
  "fbg17/bfffffbffdg28/dg18/dg22/dg35/dg18/dfffffffffddg18/dfffdg11/dffffffdg60/"]

/-- Packed bitset 9 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask9 : Nat := sunMask% [
  "g39/efffffeg11/effffffffbffeg11/eg50/dg11/dffeg14/bffaefdfffefffffffffbfffffffeg22/eff",
  "ffffeg49/bfffffffffeg17/efbg133/bfdg15/bfffffffdfffffffdg20/bffdfffffbfbfffffffffdg23/",
  "dffffffffbdg23/dfffffffffeg25/efffbg11/eeceffffdg15/eedffffffdg41/cfffffffffefefffffff",
  "ffeg148/aeeeg14/bg17/eafffffefeg10/efffffffffbeg10/bfeeffag45/dfffdfffffffbfffffbg59/d",
  "fffdfffbbg55/bg14/bffbfffbeg21/efffffefeeg32/effffffffeg40/dg21/efdg42/eg11/efffffeg14",
  "/eg30/eg77/eg23/eg167/bff9fffffbffbg62/dfffdg30/bg24/bg17/dfffdffffffdg22/ddg10/dfffff",
  "fcg10/eeg21/eedffffeg16/edeffeaeg19/dffffdffffffdfffff9ffffdffffffffefeb9fffffbg10/bdf",
  "fafdg18/dfffdg21/bg47/bg44/eg14/bg44/bffbbg16/bg20/eg24/dg11/9ffbdg13/bffbffffffffbffb",
  "fffffbg26/dg10/eg41/eg35/eg29/dg22/dg11/dffffffdg40/dg19/"]

/-- Packed bitset 10 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask10 : Nat := sunMask% [
  "g39/afffffag11/eg23/ag50/dg11/bffafffffbg12/efdfbfeg126/ebg135/dg15/bfffffffdg16/bg22/",
  "bg37/dg29/dg28/effffffeg16/eceg29/dg17/bg23/dg14/bfffffbbg10/bfffffbg132/eeeg32/eeffff",
  "fffeg10/eefffffffffeg12/eeffeg24/ag20/dfffdfffffffbfffffbffafeg54/dfffdffffbg24/dg29/e",
  "g21/abedg18/dfeffffffeeeg32/eefffffffeg21/eg85/eg11/eg20/eefeg86/bg156/bg56/9g20/bfbg2",
  "9/eg17/bdfffdg29/eeg24/bg17/dfffdffffffdg22/ddfffffffffefffffffcg10/eeg28/eg18/efffaeg",
  "18/bdffffdg12/9ffffdffffffffefef9fffffbg11/9ffaf9g18/dfffdffffbg16/bg21/bffbg22/bbg11/",
  "bfbg29/eg14/bg41/bffbffbbg16/bg45/dg11/bffbfffffbg20/bffbg14/9g28/eg41/eg35/eg23/effff",
  "fdg18/dfffdg79/"]

/-- Packed bitset 11 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask11 : Nat := sunMask% [
  "g54/bffeffffffffbg65/dfffffdffeffdffeg14/bffaffdfbbbg46/aaeg48/bffbfbffffefbffaffffffb",
  "bffffag137/9g15/bfbfffffdfffffffdg20/bffffbfbfbfbfffffffffdg23/dfffdg29/dg11/eg22/beg1",
  "6/aceg22/dg41/dg16/eg24/dfffffdg17/dg112/eeeg14/bfbg17/bffffffeffffffbfffebffffffffbef",
  "effffffffefeebfag45/dfffdfffffffbfffefbffffeg16/eabffffefffffbg24/dfffdffffaag23/dg28/",
  "eeg15/bfbffffaag19/dg43/efeffffffeg21/efeg16/cg23/dg28/eg13/eg11/effeg17/eg30/ag32/9g1",
  "7/bfffffdg13/bbffdffeg164/dfffffdffbg20/9ffbfbbffbg60/bfdfffdg25/bffffbbg23/bfffbg13/d",
  "fffdg112/aag17/bg15/eeff9ffffdffffffbfefeb9febbfbfffffffffbfdffa8dg18/dfffdffffffeg122",
  "/bfbg24/eg14/bfbfffbbffffbbbbffafbfffafbg23/eg19/dfffffdfffff9fffbffffeffffffffbffeeff",
  "fffefbffeffffffffdfffff9g17/dg10/dg18/dg22/cg35/cg18/dfffffffffddg18/dfffdfffffffdfffd",
  "ffffffdg40/dg19/"]

/-- Packed bitset 12 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask12 : Nat := sunMask% [
  "g15/bg23/bfffbfbg15/bfffffbg11/bfbg50/dfffffdg17/dg12/bbfffbbg10/dg24/bbg21/bffffbg15/",
  "bfbfffbg20/bffbffffffffbffbfbg135/bddfffffffffbffdfbff9fffddddffffdffffffbbfbff9bb9f9f",
  "fffffdbffffbbbg15/dg17/dfffdg16/bffffffdfffffdffffdg17/dfffffffffbg19/bdg20/bffdffffff",
  "dg17/dfffffdg17/dfffffdfffffdg265/bfbg11/bffffffffdfffdffffffffbffffbbfbg15/bg40/dbffd",
  "ffffbg11/bfbffffffdffdddfffffdfffffffbfffffffffdfffffdffbffffbg11/9fbfdg25/9fbddffffff",
  "bg14/dg14/99f9fdg12/9bbffffbfbg59/dfdfffffffdfdfdfffffffdfdfffdfffdfffdfdg19/dg46/dfff",
  "dfdfffdg19/bg11/9fbg15/dfffdg19/dfffdg112/bg26/dffffdfbfbff99fbffb9fbf9fdfffd9bg16/d9f",
  "bfdg18/dbfffbf9g10/bfffffddffdbdfffdffdfffffbg10/9fbffbfdffffbbffffbbbg33/dfffdffdfffd",
  "g13/dffddffffddfdfffdg11/dg11/dg25/dg25/bffffffffbffbfbdffdffdffdffdffffdffffff9ffdfd9",
  "ff9ffffffff9g17/dffffdg18/dfffdffffbg11/bfbbdbdg20/bbfbffbbbbfbg25/9fbfbg19/bfffbg18/b",
  "fbg27/bbbffbffffffbfbffffbbg34/bbffbfdfffdffffffbffbfbfdffffdffdfdddfffffffbfffdfbff9f",
  "fdf9fdfdg26/ddg21/bfffffdg12/dffdfddffdfdddfdfdfffffffdfdfdfdfdfdfdfffdg23/ddg17/dffff",
  "fffffddg12/dfffdddfffdg14/dfdfdfdfdfdfdfdfdg48/"]

/-- Packed bitset 13 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask13 : Nat := sunMask% [
  "g170/bg41/bg42/bg180/dg15/bg47/bg37/dg29/dffffdg48/dg373/dfffdg73/dfffdg28/ddg33/bg186",
  "/dg23/dg74/dg35/dg21/dg19/dg173/9g71/dfffdg31/bfffffffbg33/dfffdg215/dg21/bg107/bg39/b",
  "fffffffbg63/dfffffdg53/dg47/dg59/dg17/dg113/"]

/-- Packed bitset 14 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask14 : Nat := sunMask% [
  "g43/bg17/bfffffbg11/bg52/dfffffdg30/bbfffbbg35/bbg26/bg15/bfffffbg37/bg136/dg15/bfffff",
  "fddg14/bfbg21/bbg37/dg29/dffffdg27/bg20/dg20/bfffffffffdg41/dg11/dg265/bg22/dfffdfffff",
  "fffbffffbffbg56/dfffdg28/ddffffffdg23/dffbffffbg11/9fffdg29/dg37/dg95/dfdfffffffffdfdg",
  "13/dg19/dg56/dg33/bg19/dg163/dffffdfbfbff99fbg13/d9bg17/9fffdg25/9g21/bdfffdffdfffffbg",
  "17/dg11/bg34/dfffdg169/bg67/bg21/bbfbg33/bfffbg19/bfffbg20/bg41/bffffbbg34/bbffbfdfffd",
  "g18/dffdfdddg11/dg11/dfdg26/dg22/bfffffdg18/dffffdg13/dfffdfffffffdfffdg23/dg29/dg18/d",
  "fffdg79/"]

/-- Packed bitset 15 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask15 : Nat := sunMask% [
  "g132/dg36/bbfffbbg10/dg24/bbg21/bffffbg15/bfbg41/bg136/ddg14/bff9fffdddg19/bf9ffffffff",
  "fbfffffbbg37/dg23/dfffffdffffdg17/dfffffffffbg20/dg20/bfffffffffdg23/dg29/dg288/dfffdg",
  "32/bg40/dfffdg29/dffffffdg23/dffbffffbg11/9fffdg29/dg21/dg32/dg78/dg17/dfffffffdfdg19/",
  "dg46/dfffdfdfffdg31/dfbg19/dg19/dg162/dfffffffffd9bg16/d9fffdg47/bdfffdg21/bffffdg10/b",
  "bg34/dfffdg169/bg67/bg28/bbbg27/9fffbg19/bfffbg20/bg41/bffffbbg34/bbffbfdfffdg18/dffff",
  "dddg23/dg28/dg22/bfffffdg18/dffdfdg19/dfdfffdfffdg23/ddg28/dg12/dfffdddfffdg22/dfffffd",
  "fdg48/"]

/-- Packed bitset 16 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask16 : Nat := sunMask% [
  "g39/bg41/bg50/dfffffdg31/bg68/bg15/bg26/bffbg13/bg136/dg15/bffffffddg31/dfffffbfbg33/d",
  "fffdg29/dffffdg47/bdg23/dg349/dfffdg73/dfffdg28/ddg33/bg18/bg31/dg63/bg71/dfdg23/dg72/",
  "dfffdg31/dg45/dg148/bg19/d9g20/bg20/dg28/bdfffdg31/bfffffffbg33/dfffdg29/dg103/dffdffd",
  "ffffdg24/9g17/dffffdg18/dfffdg21/bg60/bfbg44/bg39/bfbfffffbg44/dg18/dfffffdg53/dg28/dg",
  "18/dg58/dg18/dg113/"]

/-- Packed bitset 17 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask17 : Nat := sunMask% [
  "ffffbg16/efffffefffffeg23/efffffaaffffbfbffffbbfffbbffffeeg43/dffefffffeffdffefffffeg1",
  "1/effdfbabg13/dfffdfbffag23/abg16/afag39/efffffaffffffbbfffbbg135/bf9g15/bbbfffffdfdff",
  "fffdg25/bbbfffbfffffffffdfffffbfbbbg13/dfffdg22/aefffffdeg10/eg22/eeeg15/acg23/dg41/dg",
  "41/dfffffdg17/dg111/aeeg15/aaaafffefeg10/bffffffefffffffffeeeffeaaaffbafafffffffffeefb",
  "faaag21/eg21/dfffdfffefffbfefeffffffeg14/efeafffffafffffbg24/dfffdffffa8g15/efefffffdg",
  "28/eefdfaaeffffaffffbfbffffaag19/dfefdg21/effefffffeffffffbfeb9ffffefcg21/afefffffffff",
  "abfbfafbg21/eebg16/eaefffffefffefcg11/eg10/eeffeffeg10/bbfffffdffeebg23/bg15/bfbfdfffd",
  "fffffff9fffbg19/dg13/bfffffffdfdfffdg17/dg112/ag17/efefffefedffefcdffag17/efe9ffafafff",
  "ag17/ag14/dg27/bbdfffdg31/bg10/bg12/bfffbg13/dfffdfffffddg15/efedfffdefffefcffffffdffe",
  "fcg12/dfeeeefffeffffffffdffeeddfeecg13/dfffdeffeaag30/dffffffdffffdffffffffefefdfeabff",
  "ffffbffffbfdffa8dg18/dfffdffffffdg15/bg25/dg21/bfffffffbfffffffffbg24/eg15/bfbbfffefeg",
  "15/efeg14/abbaffbffaffbfbbffffbfbfabag23/eg16/eefdfffffdfffffdffeeffffeg11/eefffffefff",
  "feffffffffdfffffdg17/dffffffffbadg16/bfdg17/dffffcg10/eg10/bfefffffffffbadg18/dfffffff",
  "ffddg22/dfffffffdfffdffffffdg40/dg19/"]

/-- Packed bitset 18 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask18 : Nat := sunMask% [
  "ffffbg64/bffffffbbfffbbg49/dg53/dg50/bg47/bfffffffbg142/9g16/bbfffffdfdfffffdg65/dfffd",
  "g22/bffffffdg52/bdg23/dg41/dg47/dg17/dg241/dfffdg73/dfffdg29/dg45/bfbfffffbg94/bg60/bg",
  "12/dg40/bbfffffdg44/bfffdfffdfffffffdfffbg65/dg112/bg32/dffbg62/dg28/bdfffdg73/dfffdg1",
  "13/bg30/dg35/bffffbfdffffdg22/dffffffdg63/bfffffffbg50/bg47/bfffffbffbg60/dfffffdg41/d",
  "g53/dg77/dg113/"]

/-- Packed bitset 19 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask19 : Nat := sunMask% [
  "ffffbg16/efffffefffffeg23/effffffeg11/bfffffbffffeeg43/dffefffffeg23/effdffeg23/ag23/e",
  "g17/efeg39/eg156/9g15/bfffffffdfffffffdg31/bfffffffffdfffffbfbbbg13/dfffdg22/eefffffde",
  "g51/acg23/dg41/dg41/dfffffdg17/dg241/dfffdfffffffbfefeffffffeg14/efeefffffafffffbg24/d",
  "fffdffffa8g15/efefffffdg28/eeg15/bfbffffaag61/bffb9ffffffeg23/efffffffffaffffffbg40/ee",
  "efffffefffeg13/eg11/effeg20/dffeeg40/bfffdg11/9g23/dg13/bg144/ag23/efeffffffdffag17/ef",
  "edffefeg21/ag14/dg27/bbdfffdg55/bfffbg13/dfffdg112/aag37/dffffdffffffffefefdfeefffffff",
  "bffffbfdffaadg18/dfffdffffffdg41/dg29/bg50/bfbbfffefeg17/eg20/bfffffffbbffffbfbfafeg23",
  "/eg16/eefdfffffdfffffdffeeffffeg11/eefffffeg13/dfffffdg17/dffffffffbbdg16/bfdg22/cg33/",
  "bbg19/dfffffffffddg22/dg11/dffffffdg40/dg19/"]

/-- Packed bitset 20 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask20 : Nat := sunMask% [
  "ffffbg59/bffffbffffffbffffbbg49/dg35/dfbbbg66/bg45/bfffffffbfffbbg137/9g15/bfbfffffdff",
  "fffffdg25/bbbfffbg33/dfffdg29/dg52/bdg23/dg83/dfffffdg17/dg241/dfffdg48/bg24/dfffdg29/",
  "dg33/bbg10/bfbffffbbg72/dg21/bg73/dg47/dg28/bg17/bfdfffdfffffffdfffbg19/dg27/dg17/dg11",
  "2/bg32/dffbg20/dg41/dg28/bdfffdg31/bg10/bg30/dfffdfffffdg23/dg59/dg22/bbg30/dffffffdff",
  "ffdg12/dffbbffffffbffffbfdffffdg18/dfffdffffffdg63/bfffffffbg50/bfbbg44/bffbffbffbg54/",
  "dfffffdfffffdg47/dg28/dg18/dg22/dg35/dg18/dg113/"]

/-- Packed bitset 21 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask21 : Nat := sunMask% [
  "ffffbg16/efffffeg29/efffffeeg11/bfffffbffffeeg43/dffeg29/eg20/dfffdg28/eg59/eg156/9g16",
  "/bffffffdg73/dfffdg22/aefffffdeg51/acg23/dg41/dg47/dg17/dg241/dfffdfffffffbfffeffffffe",
  "g16/effffffeg30/dfffdffffa8g15/efefffffdg28/eeg15/bfbffffaag61/bffb9ffffffeg23/effffff",
  "fffag29/eg17/eeefffffeg28/eeg23/dfffeg40/bfffdg11/9g182/ag23/efeffffffdffag17/efefffeg",
  "23/eg14/dg28/bdfffdg73/dfffdg111/eaag37/dffffdffffffffefefffeeg14/dffaadg18/dg10/dg41/",
  "dg29/bg50/bffbg21/eg25/efffffbffffffffefeg41/efdfffffdfffffdfffeg17/efffffeg13/dg23/df",
  "fffffffbag17/bfdg17/dg15/eg12/efffffffffbag19/dg113/"]

/-- Packed bitset 22 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask22 : Nat := sunMask% [
  "3f37f32a2ff32f27f33a2fff3b37f3ffffff2a3fff2a6ff33bf7ff3a27f3ffffff2a27f73a2ff3fba7f3aa",
  "2ff7aaeffbaaffff2b27f3g108/08270d882c072f240518361f99755518340d2a262f193ff519f51d1fb51",
  "7ffffff08b465382425f9bf0f88ac8d8fac8daafc8f0f2405492ff9482841cfa8ff5c205f5935517a226b6",
  "a226f4cff53ffffff483041ffffff482f65f9b9f9f9a2414af845ca23c1caf8e95931d10823832a28138fa",
  "88b58201f99bfdb1c204b0f202f0f2f831bf1fb283003ffffff2820f73a2123f9a2034f6cc7ef64478afc8",
  "b0820f318f3091828095f644d1a201f19355998201958202f5c6f4dfffffffa222bffffff18306d3c20e9f",
  "9a2095d6c5d98f0199af8891820090faf870c2f8f0fbf45186f1f9b3f5519ff3f082f2f082f8519ff1f083",
  "f05ffffff083f67fc2f25f9af05ff2f25c82f058aff9d0a2f0d082b890828094f280f58281f393d5958ff0",
  "94e6c6fca2f0919f9f90f2809g13/cecedf9bb1d2b2a3f9939198ff889083cf9193b110af8018ff899b870",
  "1f1f35517e744ff8302f193f1139f1194e74c5ffffff88b8ed3f3f21f9b6014c7c5fac30019bf9f9083001",
  "3bff7359ff511f3f511f3f5fd9bfdf193f59193fff3b3f7319ff5f393f55ffffff1bff7539bf71f9bf599f",
  "bfdd9dbfdd9bffd91f3f51faabafaeaaefafabafbababfbbbfffbaafaffaaaffeeffefbbfbffbbbbbfffff",
  "fffaefffbaafaffbfaaffbffafafaaafaafaafffffff1ff311cd6d454f75451f611f1df551fdeb898dedaf",
  "0d6f01ffffff0dff01ffffff0d61653d6121ffffff0d79058d614f8ff98dffffff886f01286c010fe42318",
  "645f39755158644d0866af086f015df55d486f89ffffff086c657c6465f9e6f188ec8d88f4019ffe890864",
  "03f82321fcfc55ff2f01ffa01ffffffff82009f8a02ff8aff9fdf119ff3019fffffff820e5f82021ffaf01",
  "f82805fe3223faf889f8200f08230119395fffffff18201f3935515f644d08202f186f0519f1190a2001ff",
  "ffff4c64653b2323ffffff092815ccf4658af8892e2a2bg108/4c6745a8aca90f206118201f1f35d1fffff",
  "faaaaff082f0119f39f0c2001ffffff2ba267b82021f9e2c10c2885aa22f38af9890c22410823010828412",
  "ff0111f213ff9f5519aaf8908202facaf8919f119082021ffffff082065bb622bfba2052a2a2788200f8af",
  "8890920111b2701382f051ff703582f1f193f51f937199f262ff82f01ffffff182f41ffffff1826e5bd373",
  "3f9a621382e05993751ffffff182601082ffb086f239f6f039aaf9f193f5318af0bf9afaf5d7f7fffff7f5",
  "fff47ffffff4e6f6f382ff3fbaf23882f278a2f23bbffbb086f873b37332a2a232f2f23fa223f3b3773fff",
  "fff2af2af2b2f23ffffff2a222bffffff3b337g13/2a2a27fa6f23bbfffbaaaabbaaffab88af898faf89f8",
  "af9fb9bff998af8999ffbfbfafab9fff9989bf89g12/b8afa9f9affdfffffff9af898affc98faf9d3aab23",
  "bbbbab3fa323ffffff3fb773g12/7eef673bf33fbaababffffff3aa3673aa323fbab233aab27bfe323fafb",
  "ab3ba32399fbb9ffffff1f7f11fffffff97f5119715919713f99ff993ff33b197111ffffff1b717539f1b1",
  "fbf7735979f59975119bf99b197111"]

/-- Packed bitset 23 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask23 : Nat := sunMask% [
  "3f37f32a2ff32f27f33a27ff3b37f3ffffff2a37ff2a2ff33bf7fb3a27f3ffffff2a27f73a2ff3fba7f32a",
  "2ff7aaaffbaafffb2b27f3g108/082705082c070f240518361f19355518340d2a262f193ff519f51d1f351",
  "7ffffff083465382425f9bf0f88ac8d8fac8d8afc8f0f2405492ff1482841cfa8ff58205f5935517a226b6",
  "a226f48ff53ffffff483041ffffff482f65f9b9f9f9a24148f845c82341caf8e95931510823030828138fa",
  "88b18201f99bfdb18200b0f202f0f2f0319f1fb083003ffffff0820f7382123f9a2034f6c47cf64478af88",
  "b0820f318f3091828095f644d18201f19355918201918202f5c6f4dfffffffa222bffffff18306d382029f",
  "9a2095d6c5d98f0199af8891820090f2f07082f0f0f3f05182f1f193f5519ff3f082f2f082f0519ff1f083",
  "f05ffffff083f67f82f25f9af05ff2f25882f058aff9d0a2f05082b090828090f280f18281f193d5918ff0",
  "94c6c6f082f0919f9f90f2809g13/cecedf9bb192b2a3f9939198ff8890838f919331108f8018ff8991830",
  "1f1f35515c744ff8302f193f1119f1194c7445ffffff88b8ed3f3f21f9b2014c7c578830019bf9f9083001",
  "3bff7319ff511f3f511f3f5f99bfdf193f59193fff3b3f7319ff5f193f51ffffff19ff75393f71f9bf519f",
  "bfdd99bfd99bffd91f3f51faabafaaaaafafabafbababfbbbfffbaafaffaaaffeeffefbbfbbfbbbbbfffff",
  "fffaafffbaafaffbfaaffbffafafaaafaafaafffffff1ff3114d6d454f75451f611f1df551fdeb898de9af",
  "0d6f01ffffff0dff01ffffff0d61653d6121ffffff0d79058d610f8ff989ffffff086701086c010f642318",
  "641f19755118640908662f086f015df55d086f01ffffff0864657c6465f9e6f188ec8d88f4019ffe890864",
  "03f82321fcfc55ff2f01ff201ffffffff82009f8202ff8aff9f9f119ff3011fffffff82065f82021ffaf01",
  "f82805fa3223faf889f8200f08230119391fffffff18201f1935515d644d08202f182f0119f119082001ff",
  "ffff4c64653b2323ffffff092815ccf4658af8892a2223g108/4c674588a8a90f202118201f1f3551fffff",
  "faaaaff082f0119f31f082001ffffff2b2267382021f9a201082805aa22f38af9890822010823010828010",
  "ff0111f213ff9f55198af8908202f88af8919f119082021ffffff0820653b2223f9a2012a2a2788200f8af",
  "889092011192701182f011ff703182f1f193751f937191f262ff82f01ffffff182f01ffffff18266539373",
  "3f9a621182e05993711ffffff182601082ff3082f231f2f0398af9f193f53182f0bf9afaf5d7f777fff7f5",
  "fff47ffffff4c6f6f382ff3fbaf23082f278a2f23bbffbb082f033b33332a2a232f2f23fa223f3b3773fff",
  "fff2af22f2b2f23ffffff2a2223ffffff3b337g13/2a2a27fa2f23bbfbbbaaaabbaaffab88af898faf89f8",
  "af9f99bff998af8999ffbfbfafab9fff9989bf89g12/b8afa9f9aff9fffffff9af898aff898faf993aa323",
  "bbbbab3fa323ffffff3fb773g12/7eef673bf33fbaababffffff3aa3673aa323fba3233aab27bfa323fafb",
  "ab3ba32399fbb9ffffff1f7f11fffffff97f5119711919713f99ff993bf33b197111ffffff19717539f131",
  "fbf3331979f59971119bf99b197111"]

/-- Packed bitset 24 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask24 : Nat := sunMask% [
  "3fb7ff2g11/bf3fff7ff7ffffffff3f3fff3f6g23/27ffff2fffffffffafafffffffffafffffbf37g110/2",
  "ff7afafffa7ffffff3ff7bfffffff7ff7ff3ff6ff3ffff7g27/6afffffafafffafffffffbfffbfeff6f7ff",
  "ffffefffefffffffdfffdfdfffdfffffffffeeeg27/effffffffdffffffcfffcdffffffcffefddfffdf9fb",
  "f9fbfff9fffffffdfbfff9fffdfbfbbff9fbbbfbfbf9g21/bbg10/bbdg13/9fff9f9fbfff1ffbff5g11/1f",
  "3fff1fffff9f7bff5ffag28/3bffff6effffeeff7g11/dffeffbfaaff5fffc7ffffcfffffff5fffffdfffd",
  "7dfffff5fffef5fffc7g23/7ffffe7ffffcfffffe7ffffffdfffffdfffcfcfffcd8fff8fffffffdfffffbf",
  "ffdbdfffffdffeefefffabg27/efdfffb9dffffbfffffff8ffa898ffefb1fbbd30fff83ffffffbfff9f1ff",
  "fd3ffffffffb2afffbf93g20/bbg10/be83cfffdg15/b2833ffff35fffd7g12/dfffdf1f3fff1f3fff7f7f",
  "f7g48/9fffdb9f3fdfffabafbg13/bfbfbfffffbfbfbfffffffefffeg21/efffffafaffffaag25/7fffd5e",
  "fffcg17/dfffffffffefef6f6fc7g20/6ff7ffffefffffffefffeg23/8fffff9g10/7dffff7d3ff7fffff6",
  "7afff6f8bg20/eff7ff67f5ffefffffef8dg10/89ff67afffe7efffffd7ffffffffb79fffffffffb3bfffa",
  "2afffaffbg21/3f7ff22afffaf83ffbff7fffffffffacbff6ecg217/dfffcdbfffabffffff9fff9f9ff7d7",
  "g12/bfffabg21/3f7fff3a5fffbc1bffff5ffffff9ffb8fdff7cf1fb3918ffff3ffffff3f37bffff7d3fff",
  "ffffff2afbfaf8dg20/abffff62afffaa8f3fafe7ffffffaffaf98f22ff1fa7c13fff87ffffff5f3f9f1ff",
  "fd3ff37bfdf26afff2f8g22/7f7ff37b7ffaea9bfafcdg12/bf3fa30ffffb1ffff3ffffffffbfffffffff9",
  "fbfffffafff5f7g23/6fffff6ff7ffaff38ffff7ffffffbffffb8f6ff77fbfb36fffb3ffffffff3fbfffff",
  "f7fffffffffabf7f3fb3g20/3bg14/6fbfb7g11/bffbbbfafffafafff8g11/9fbg11/bfffbfbfffbg49/af",
  "ffcfafff9fbfababbfffbbg32/efe7g20/e3f7ffa3a7ffaba3g15/babbfa3a3bffff9g22/df3f73ff7f73f",
  "fffffd9g21/7f7fff3f5fffff77g11/bfffffbf73f3"]

/-- Packed bitset 25 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask25 : Nat := sunMask% [
  "ffb7ffag13/bfff7ff7g10/7fff3f6g23/6fffff2fffffffffafag17/37g116/eg14/7g17/6ff7ffff7g27",
  "/7ffffffffeg20/7f7ffffffefffeg11/dfdfffdfffffffffeeeg27/effffffffdffffffcfffcg13/dffff",
  "fffff9g15/bfffdfffdfffffffffbbbfbfbg23/bg13/dg19/dfbffffffbg64/bfffff6effffeeg22/bbg26",
  "/dg17/5g59/dfffffffffdd9fffbg66/dfffb9dffffbg13/dffffbffbffbafffeg11/bg15/b6bfffbff7g2",
  "0/bg11/beebeg29/dg17/dfffdg73/dfffdfffbbafbg13/bfbg19/eg25/efffffafbffffbag29/d5eg31/e",
  "fef6ffff7g20/6g19/eg23/cg16/7dffff7f7ffffffff7fffff6g29/67f5ffeg29/e7g17/7g22/ag29/77f",
  "fffaffbg20/7g224/dbfffag11/9fdfffdg53/cdbg17/dfffdfffbbf9g14/bfbg17/afbfag23/afffffeab",
  "fffaa8fbfafeg21/efefffffag11/bg15/efafffeg31/bffffeabbfffeg17/bbfffffbbg13/bg17/bfff7f",
  "7g23/7fffff7ff7ffbffbg20/7ffffffff7efffbg11/bffffff7g10/bf7f7ff7g20/7g15/6fffbg16/bbff",
  "fffffbfffag11/9g17/bfbg67/abbbbfffbg33/eg23/efffffefffffabbbg20/bbbbfffff9g22/dg10/7ff",
  "fffffdg27/3f5ffffff7g20/3f3"]

/-- Packed bitset 26 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask26 : Nat := sunMask% [
  "g330/efffefffffffdfffffdfffdg10/eeg43/eg11/cffefdffffdg41/bg180/7g12/5g23/7g28/7g17/7f",
  "fffffdfffffdfffffffffefffffcg17/dg10/eefffffabg51/eedfffffbfffff7fffff3g10/9g16/6bffff",
  "f93g40/dg16/7d77ffff75fffd7g12/dfffdg13/7ffff7g48/bfffff9fffdfffffefbg69/bg31/7ffff7ef",
  "ffdg17/dg11/eg35/efffffffefffeg46/7g11/7fffffffbg23/7fffff7g27/7fffff7fffffff7ffffffff",
  "f7g17/6fffffffbg23/7g17/7fffffffffeg228/efbfffebffffffbfffbfdff7dg13/bfffabg23/7ffffa7",
  "g11/7ffffff9fffffdfffdffffff7cffff3g28/afffff8g29/ag11/e7g11/9g10/efbg11/dfffbfdg15/af",
  "ffffbg41/eg13/bfffbb7fffffbffff7g30/7g34/7ffffffeg11/bffffbfffff7fffff7g33/efffffff7g4",
  "1/7g22/efffffcg11/9g19/bfffbg49/efffefbg11/bffffbg88/bbbfffbbg28/dg10/7ffffffdg24/7fff",
  "ff7g27/7f3"]

/-- Packed bitset 27 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask27 : Nat := sunMask% [
  "g342/dfffffdfffdg10/eeg36/dffffffcg11/cffefddg33/dg17/dg53/dg115/7ffff7g12/5g23/5ffff7",
  "g23/7fffff7g11/7ffffffdfffffdfffffffffefffffeg28/eefffffeg28/eg23/eeffffefbbfffdbaffff",
  "bffffffbfffdfffffdg10/6ffffffd7g36/efffdg16/6c7bfffffdfffdg13/dfffdg67/bfffdf9fffdg77/",
  "eg41/dg31/7fffd7g64/cfffffdg10/7dffff7g11/7g31/7fff7f5g22/cg10/7efffffdg10/7g53/7g23/e",
  "cffffecg217/dfffcdbfffebffffffbfffff9fffdg42/7fffbf5g11/5fffffffffbffdfffcf1ff3f19ffff",
  "bg15/7g11/7ffbfffddg27/3ffffffffbg11/bffbf9g12/bfffefffffff7fffffbg14/6eg28/7f7fffff7f",
  "fffffbfffeg13/bffff33ffffbbffffbg30/7g34/7g18/bffffbfffff77ffff3effffbg30/7ffff7g36/eg",
  "16/bfffbffbfffefbfffcg11/dfbg17/bg57/cfbfffffbffbfbbffffbg34/eg52/bebffffebbffff9g22/d",
  "g10/7g29/7f7fffffdg24/bff3f3"]

/-- Packed bitset 28 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask28 : Nat := sunMask% [
  "g456/dfffdffffbffbffbbfbg57/9fdg23/bg107/5fffffdg11/7fffff7ffff7g23/7g17/7ffffffdfffff",
  "dg11/9fff9g35/bg41/bfffffffdffffddffffbfffbf78g11/bfff9g16/6bfffff97g36/cfffdg25/dfffd",
  "g13/dfffdg67/bfffdfdfffdffffbafbg15/bg11/bfffffffeg33/bg36/7efffcg17/dg11/effffff7g40/",
  "eg40/7fffff7g49/7g23/dfffffffff7g17/7g11/3fffff2g31/7g17/7fffffffffeg230/bfffbfffffff9",
  "fff9fdfffdg42/7g12/bg11/9fffffdfffdfffffbbg16/bfffffdg11/afffff8g29/ag11/eg12/9fffffff",
  "ff7ef7fffcfffffff5fff9f5fffdffff7bffff7afffff8g37/bfffcg17/bfffffff3g35/7g34/7ffffffaf",
  "fff7ffffffbffffbg11/7g41/7g41/7g28/8g11/9g13/bfffffbfffbg49/afffffffff9ffffbbbbfffbg36",
  "/7g23/7g27/bbbfff3bffffffbg22/dffff3fffff7ffffffddg23/7fffff7g27/7f3"]

/-- Packed bitset 29 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask29 : Nat := sunMask% [
  "g330/effaffcffaffdfffffffffdg13/dffffbg48/cffffdfffbfbffffff7fffffdffcfffffdg17/eff5ff",
  "fffdffdg44/dfffff7ffeg115/77g11/5g23/7fffffdg22/7g17/7ffffffdg21/dg10/d9fffffdg10/efff",
  "fffdbfff9fbg45/ddbfffefffffff7fff8f1fffebg10/5dg10/6bfffff91fffdfdg15/dffffffb7g10/dg1",
  "0/dfffff2b37ffff77ffff3ffffff7g23/7ffff7g23/7g24/bg10/3fffffffffbfffffbg23/effefffffbf",
  "fbg24/bg37/effdd5g12/7fffdg11/bg31/7ffff7ffffff6ffff7ffffffeffdfdffffffeffffffffdffeff",
  "dff3fffff7ff5g11/7ff6ffff9fffdg17/dg31/9bff7fffff7f7fffef7g27/6g31/7g17/7fffffffffefff",
  "ffeg26/7ff7g12/bfffffffbfffbbg15/7f77fffbg19/afffbbaffabbg216/6ff7f74ffef5g15/7g14/eff",
  "fffffffddg30/7ffff7fffffffffefdg225/7fffffaffafffbfffffbffff7g11/ebfefffb7g41/7g12/aff",
  "ebfeg10/bdfff99ffffdg23/bbdg47/cfffddffffbg10/bfbfffbbbg24/7ffff7fffbbg16/7g14/7ffff7g",
  "10/bb3fffb7g16/9g11/dg10/7bfffffdfffffbbg15/5f7g28/bb7ff3b3"]

/-- Packed bitset 30 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask30 : Nat := sunMask% [
  "g330/eg11/dfffffffffdg67/cffffdfffbg224/7g11/5g23/7g28/7g17/7ffffffdg39/dg17/dg66/7g10",
  "/bg11/dg10/6bfffff97g28/bg11/dg16/7b7fffff7g12/7g23/7ffff7g75/bg60/bg41/ddg16/dg106/7g",
  "11/7fffffffdg53/dfff7fffff7g35/6g31/7g17/7fffffffffeg337/7fffffdg77/7g11/dg234/effffff",
  "fffbg16/ebfefffb7g41/7g16/bg23/dg23/bg49/eg27/bg83/bg35/dg10/7ffffffdg22/7f7g33/7f7"]

/-- Packed bitset 31 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask31 : Nat := sunMask% [
  "g330/effaffffffffdg77/cffffdfffbg17/eg206/7g11/5g52/7g17/7ffffffdg128/eg116/7g23/7ffff",
  "7g59/7g15/bg103/dg65/7ffffff7g16/dg117/7fffffeg29/6g31/7g17/7g87/7f7g30/bffbg229/dg77/",
  "7g11/dg225/7ffffffffag26/effeffff7g41/7g12/bg101/effffdg15/bfffffbg163/7g35/7"]

/-- Packed bitset 32 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask32 : Nat := sunMask% [
  "g330/effeffffffffdg77/cffffdg21/efffffdg83/eg128/5g29/dg22/7g17/7ffffffdg32/dg29/9g47/",
  "dfffffeg11/ef7g35/7g57/ef77fffff7ffff7ffffff7g23/7ffff7g59/7g15/bg32/bffbg65/df5g60/7f",
  "fff7ffffff7g134/7fffffef7g27/6g31/7g17/7g15/eg326/6fffff4ffefdg72/7ffff7fffffffffefdg2",
  "31/affag26/effeffff7g54/affeg119/bfffffbg35/bg95/7g31/7g33/3f7"]

/-- Packed bitset 33 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask33 : Nat := sunMask% [
  "g330/effaffeffaffdg23/dg53/cffffdfffbg17/eg23/effdg53/dg125/7g11/5g23/7g28/7g17/7fffff",
  "fdg33/dg23/dg53/dg16/affffffbg22/7bfffffbg29/bg28/3bg43/7ffff7g59/7fffffffffbfffffbg23",
  "/effeg71/efffddg72/eg11/effffdg117/7fffffeg29/6g31/7g17/7g353/dg77/7g11/dg234/eg26/eff",
  "effff7g82/dg23/bg49/efffdfffffbg10/bffffffbg25/7ffff7g36/7ffff7g12/bfffb7g46/dg24/7g35",
  "/7"]

/-- Packed bitset 34 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask34 : Nat := sunMask% [
  "g219/7fdfffffffffefffff7g17/6fffffff5g27/5f5g15/cfdfffcfffffcfdefffffcfffcdffffffdffff",
  "fdfffdg10/eeg34/dfdffffffefffffdffffdcffcfdfffdddfffbfbffffdbfffbbffffdffffffdbg10/bff",
  "fff9bg21/dg18/dffffdfffffffbg114/7ffff7g12/5g10/7g12/7g28/7fffff7g11/7fffff7dfffffdfff",
  "fffffb8g16/d9fffffdbg10/efffffeg28/deg22/cabfffeffbfff9b6ffff7affebfbfffff7ff5d3ffffff",
  "fff6af7fff93fff5g17/ceg13/efffdffffff3ffffffaff4833ffff35fffd5bfffff1fffffdfffdg13/7ff",
  "ff7g24/3ffff5g10/df9fffffbffff99fffdffffbbfffffeffffbefbfffbfbg26/bg20/bfffag13/bg27/d",
  "5g12/3ffdf1g10/bg28/df73ff9f7ffffff7ffffffffdg18/b3fffff1fffffffff5fffff5f1fffffffff7b",
  "fffffb9g23/7fff7fdg10/edfffdf1ffffaffff7affff7e5ffffd5ffffabfff59g16/6effffff9fff1g18/",
  "e7fff5eg12/5fffefbfffffffffcg218/cfffcdefffe9fffbfbbfffbf9ffdd5g16/abfffbg17/eeffff9a5",
  "ffffffeffff5bffefb8ffff9dfffc55ff7d54ffff5g15/7f5fffffffff6efeffffdfff7g17/6e7fff7efff",
  "ffff7ffff7dffefffffefdffffff1ff7e37ffff7bfffaf5fffbf1ffff3fffffffffeafffffa7g21/6e7bff",
  "7b7g12/9ff7f3ffffffbfffbbg112/b3fffffbaffffbffffbffffff3fffffffffebfefffb3g47/3fffffba",
  "ffbbfbfffabdfffc9bfffbfffff9fbg21/bg25/bfffbg18/9dfffed9fffffbffbbbfffffbfffbabg28/eff",
  "ffbg48/abffffabbffff9ffffffbg15/d1fffffffff7g31/7bffdg13/dbff5f1fffdfbbff3d3"]

/-- Packed bitset 35 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask35 : Nat := sunMask% [
  "g342/dfffffdg14/eg35/dfdffffffeg11/cffcfdfffdg23/dg47/dg146/7ffff7g12/5g23/7g28/7fffff",
  "7g11/7ffffffdfffffdffffffffbg95/efbfffeffbffffbeg11/bffffffff7g11/6fffffff3fff5g17/cg1",
  "4/eg20/4f7g18/dfffffdg77/dg182/dff7ffdg53/5fffff7g11/7fffffffdg23/7fff7fdg27/7fffff7f7",
  "g15/5g29/7g19/7fff5g13/7g15/cg218/effffdeffffbffffffbfffffbffdg19/bfffbg17/efffff9f5ff",
  "ffffeffff5g18/5ff7f5g21/7g11/7fffffffdfff7g23/7g25/dg24/7fffffbg14/eg29/6f7bff7f7g29/b",
  "g113/3fffffbg27/efffffffbg53/beffbfffffffbfffffbg89/dffffffbffbfbfffffbg39/bg49/bfffff",
  "bbffff9g33/7g31/7bffdg13/dg15/3f3"]

/-- Packed bitset 36 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask36 : Nat := sunMask% [
  "g342/dg77/cffffdg27/dg47/dg164/5g52/7g17/7ffffffdg86/dg29/eg41/efffffff7g57/ef77fffff7",
  "ffff7ffffff7g23/7ffff7g29/7g149/dg12/3g47/3ff9f7ffffff7g94/7g39/7fffffff7fffffffff7g49",
  "/7g17/7g15/eg218/effffdeffffdg65/5ffffffeffff5ffffffeg10/75ffffdcffff5g15/7g14/effffdg",
  "27/7ffffffff7ffff7fffffffffefdg234/eg26/effeffff7g54/ag16/dg89/dg57/bg95/7g31/7g30/bff",
  "3f7"]

/-- Packed bitset 37 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask37 : Nat := sunMask% [
  "g263/5g47/dg12/eg17/dg65/eg10/dcffffdg27/dg47/dg146/7g17/5g10/7g41/7fffff7g11/7ffffffd",
  "g110/efffffeg355/5g39/dff7ffff7ffffff7g62/7g31/7fff7g19/7g15/7g17/7g29/7g19/7g17/7fffe",
  "g11/eg287/efffffdffffffffeffffffffeffeg137/7g20/efffffff7g21/6f7fff7f7g15/7f7g159/eg55",
  "/7g107/dfffffdg57/bg61/dg23/5fffffffff7g31/7g17/dfffff7fffffffff3f7"]

/-- Packed bitset 38 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask38 : Nat := sunMask% [
  "g342/dfffffffffdg55/eg11/cffffdg227/7g12/5g23/7g28/7g17/7ffffffdg39/dg72/bfffeg13/7g15",
  "/7dg10/6bfffff93g40/dg16/6b3g132/bg51/bg41/dg13/7g110/7g11/7fffffff9g23/7fff7fdg11/dg1",
  "5/7fffff7f7fffff7fffffffff7g17/6g31/7fff7g13/7g15/eg223/dg71/5g11/5g18/5ff7f5cffff7g15",
  "/7g14/eg32/7ffffffff7ffff7fffffffffefdg227/7g16/bg16/ebfffffb7g54/efffbfffffffdfffdg11",
  "/dfbg21/bg49/dfffffbg16/bg88/bbg34/dg10/7g31/7g33/3f3"]

/-- Packed bitset 39 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask39 : Nat := sunMask% [
  "g330/efffefcffaffdfffffffffdffffefffffeefcg28/dg24/cffffdfffbddffffffafffbf8ffabffffff",
  "fdffffffffaefbffbbf8g53/9fffff9ffbg116/7fffffdffff75fffffdg11/7fffff7g28/7g17/7ffffffd",
  "g15/ef8fff0fcffa0fdfffffffff5fffff0ffffe6fcfff0dg36/afff3fffffffcfffed9ffffdfffff7ffff",
  "fffffe9fffff9g10/efffff63fffff97g28/27g10/5g16/757fffff75fff5g13/dfffdg13/7fff77g23/dg",
  "12/bfffdfffffffbfffdfdfff55ffffefbfffffbffbg18/afffffffeg33/bg11/bg22/77fcfffcf4ffff55",
  "ff7ffdfff5g11/efffff67g36/efffefffffffcfffcdg18/5ffeff5fffff7ff7fffff6ff7ff6ff5ffffdg2",
  "3/5fffff7g18/dffffdfff7f7fff7g13/7fff7g17/6g31/7fffff7g11/7g15/7g222/77bfffbfffffff1ff",
  "71f5fffdfffffffbffbff3fff37g23/7ffff37ffffffbg11/9fffffdfff5dffffe7ffff4fffff37ffff3ff",
  "fffdg17/cg29/2g11/27g10/8dfffffdffffefffffcfbfff8fdfff9fdfffdfffffdfffffefffff8g37/bff",
  "f8g13/9fffbfffffff7fff2fffff07ffff9g11/0fffffff7fff7g30/7ffffffefff37g10/bfffffd7fff77",
  "7ffffffefff77fff7fffff77g10/effefff77g41/7g22/efffffafafffffffff9g13/bfffffbfffbg29/eg",
  "19/afffcfffff9fffffffbfffbf3fffb7g24/7ffff7g23/7g12/3fffb7g10/bfbff3b7g28/5ffffb5ffffb",
  "7fffffddg23/5fffff7g28/77"]

/-- Packed bitset 40 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask40 : Nat := sunMask% [
  "g438/bg17/dffffffffbffbffbbfbg59/9g130/7g53/7g17/7g22/ef8fff9fcffa8fdg20/eefdfff9dg40/",
  "bg11/ed9g10/7fffffffffe9fffff9g16/6bfffff97g28/ag11/dg24/7g18/dfffdg13/7ffff7g40/dg11/",
  "dfdfffd7ffffeg10/bg18/bfffffffeg33/bg11/bg25/efffdg17/dg11/efffffe7g40/eg11/cdg33/7fff",
  "ff7g43/7g23/dfffffffff7g13/7g21/6g31/7g17/7g240/bfffbfffffff1fff9f5fffdg13/7g28/7g12/b",
  "g17/dfffdg11/dfffffbfffffbfffffdg17/cg29/ag11/eg12/dg10/efffffffbfff8fdfff9fdfffdg11/e",
  "fffff8g37/bfffcg13/9fffbfffffff7g10/7g24/7g34/7g11/7g30/effff7fffffffff7g19/7g70/bfbff",
  "fffffff9g13/bfffffbg63/9fffffffbfffbf3ffff7g24/7ffff7g23/7g30/bfffbg47/ddg23/7fffff7g2",
  "9/7"]

/-- Packed bitset 41 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask41 : Nat := sunMask% [
  "g330/efffffcffaffdg14/effffffffdg58/dfffbddffffffeg35/eg59/dg184/7g17/7g22/efffffbffff",
  "a0g17/0ffffe6fffff1dg40/7g11/edfffffdg15/ebg23/3fffffbg29/27g10/7g16/7f7g42/7fff77g58/",
  "77g15/bg26/eg69/7fcfffdg29/eg43/efffeg12/dg18/dfffff5g20/7ffdffffdg53/dfff7fffff7g35/6",
  "g31/7g17/7g15/7g330/efffff5fffff7g29/eg29/6g11/67g10/cdg124/7fffff0fffff9g11/0g11/7g59",
  "/dg13/efff7g25/efff77g64/efffffbg11/dg23/bg29/eg23/cfffffdfffffffbfffbfffffbg25/7ffff7",
  "g41/7g12/bfffbg35/7fffff7fffffdg24/7g34/77"]

/-- Packed bitset 42 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask42 : Nat := sunMask% [
  "g330/efffefeffeffdfffffffffdg13/dg53/cffffdffffddg24/dg17/dg53/dfffffdg131/5g23/7g28/7",
  "g17/7ffffffdg15/efffff8ffffeg12/dg10/eefffff9g53/eg12/7fffffffffebfffff9g16/6bfffff97g",
  "28/ag11/dg16/7f7fffff7g36/7ffff7g48/bg15/efbfffffbffbg60/bg37/efffcg17/dg11/eg43/efffe",
  "fffffffeffffdg33/7g11/7fffffffdg23/7fffff7g23/dfff7fffff7g35/6g31/7g17/7g347/7ffffeg35",
  "/cg29/ag11/e7g11/dg191/7g29/7g12/eg14/7g11/efffffff7g41/7g22/efffffag11/dg23/bg49/efff",
  "dfffff9fffffffbfffbfffffbg25/7ffff7g36/7ffff7g10/bfbfffb7g28/dg17/dg24/7g35/7"]

/-- Packed bitset 43 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask43 : Nat := sunMask% [
  "g330/efffffcfffffdg21/efcg28/dg29/dffffddg34/efffffbg61/dg130/7g53/7g17/7g22/efffffbff",
  "ffa0g17/0ffffe6fffffddg52/edfffffdfffff7fffffffffe9g23/3fffffdg29/27g10/7g17/dffffff7g",
  "36/7ffff7g23/dg30/dfff55g15/bg26/eg68/7ffcfffdf4ffff55g21/eg47/eg11/cdg18/5fffffdg14/6",
  "ff7g34/7fffff7g23/dfff7fffff7g13/7g21/6g31/7fffff7g11/7g15/7g223/7bfffbfffffff1fff1g13",
  "/bfffff7ffff7g23/7g30/dfff5dg222/7fff3fffff07ffff9g11/0fffffff7g34/7g10/77g34/77g29/7g",
  "82/dg83/dfffffffbfffbf3ffff7g24/7ffff7g23/7g17/7g12/bfffbg35/7fffff7fffffddg23/5fffff7",
  "g28/77"]

/-- Packed bitset 44 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask44 : Nat := sunMask% [
  "6fb148e9ffcfffffff60f478f1f55dffffffffaa4a70f04871b1f960a448ebaeeae0e0486fa27ee8a8cae2",
  "af48f9b9ffe8f8ccf0a14a14a14098ffc8ffffff98acc89f37f5fffffff8aacaf0f0405120f032226398ec",
  "c830204010204498acc812ff42f575ff98f8c810206220af7fa8fff8ffffff203658bf3555fffffff322f2",
  "63f0f03124f0202152e8acd8ffffff20205cf8a8d822afd8f135ffa8f8dc202052ccedccccffccffffffcc",
  "ecdcddffddfffffffeeeeeffffffcfeeffddfdddcfecccecefcdcdfcccccecccceefdcfdfdffccfccccded",
  "eeffb951fbfffbfffffff33d51fbbdddfffffff33bf3f3fb5ffb39f1f3395fffbdd9fb39d1fffffffffddd",
  "f3ff51f339fffbf9d9f77f5708ad4088ffcfffffff002c40913d5fffffffff6ef62afae20128f0202850c8",
  "accf2028f0002844ccecce577f55f139ff8ffac8222a627dfdfdfdfff9ffffff19f7f99935fdfffffff933",
  "fb19f1f91931f99931f999bdff3f31f91931fdb9b9ff1f3ff9ff31ff9df9f9fb3ffbf2fbe6aeffeaffffff",
  "22ffe2b3ff77fffffff2fa6262fff2fffffff7fa62aafeeaa2fa6222fa66eafbeaf3ff73ffffffaafeeb22",
  "fef2aaafeac8ffcfffffff31f5539dbfdffffffff1a64600f44301a4f240a442ffaccf21a442ffffff88ac",
  "ca42af42f1bfff99fdfbffe446aafbfe8cffdcffffff8cacfcd9bdddfffffff8eadebffafea9b8fc88aadc",
  "99bdddfffffff8bfddfaafdc8aafdcf9b9ff8cf8dd8ca8df8ca9d888ffc8ffffffefedccb9bddg13/ccfdc",
  "c8faff888a9d88fadc9a8a9c8f8a9cc89a9c8fffffff9bdfff8f9c888b9ca44e544ccffccg12/d575f5fff",
  "ffff666e644f444fff6f6456444ccecdc64644444e444ffffff666f6ff5f5ffffffffccecce5def4fdcffd",
  "cffffffdc6444df7555fffffffc6646dcf4f45d7ff45cf4dcdeeccf7c6ff45c6444dceccefffffffd75ffd",
  "dfccc5c644fefe766fcffccffffff0024f09fb555fffffff02f42ffffff112ff011315188accf66f666446",
  "4ff88a8c8f26f40f331ff89f8c844644f73bff3c8fff8ffffff446ff4f13ff5fffffff93ff37ffff341aff",
  "8402ff4c8eff9682ff8402ff4cfeffd422ff0f57fffccfff8402ff688fbc989ffc9ffffff446665d7775df",
  "ffffff0234388f2410f2ff10f224188feef64664f00235588aad9022f41f933ff88fae9f8aedf44ff44aaf",
  "feaffffff00ff42d5fd55fffffff0fa4210f84801faf800fa40ccfcccaaf840f0f8f48af8c806ff40f1fbf",
  "ff8fac804f84219b1719ffff9ffffff113551913575fffffff1337399ffd91131f1113151ffffff3131511",
  "13155fbb9d99bbfd9f131ffb9f9f955755722a76288ffc8ffffff262662913755fffffff1375310f450fff",
  "fffff24408cfcc82024c000244488acf8023f40f135ff88fff808245213f1539fffdbfffffff1355b91b55",
  "7fffffff133df11f1533333f3g12/31315311315799b9dbfffffff3f3ff99f9fff1f1735eb152caffdafff",
  "fff433452f33557fffffff232d252f8524334f2ffffffffbcfaf63152423156ffffff423f56f375ffcaf8d",
  "b42397a8cf9c88cffc8fffffffcfcca9dfdddfffffffffbdb9dfbff8df8f89df9df8cfec8acfac88cf8fcf",
  "fffff8fffcafdf9ffccfccc8cf8fa22a36abaffeag12/b33777fffffff6f676a2f2626322f2222262fefee",
  "e222273aaaaeefaaaea222ff2f333ffaffaea262262f5ed6cg12/75ef54f5f555fffffff5e646ffffff75e",
  "4f475ec44fdecccfdf644f5e4c4fdeccd77ff44f5f5ffffffff75e4c7"]

/-- Packed bitset 45 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask45 : Nat := sunMask% [
  "6fb148e9ffcfffffff60f478f1b55dffffffffa24a70f04871b1f960a048ebaeea60a0486fa27ee8a8ca62",
  "af48f1b1ffe8f8c8f0a14a10a14098ffc8ffffff98acc89f35f5fffffff8aacaf0f0401120f032226398ac",
  "c830204010204498a8c812ff42f575ff98f8c810206220af7fa8fff8ffffff203450bf3555fffffff322f2",
  "21f0f03120f0202152a8acd8ffffff202054f8a8d8222f50f131ffa8f8d8202052ccedccccffccffffffcc",
  "ecdcddffddfffffffeeeeeffffffcfecffddfdddcfecccecefcdcdfcccccecccceefdcfdfdffccfccccded",
  "eeffb951fbfffbfffffff33d51fbbdddfffffff33bf3f3f95ff339f1f3395fffbdd9f33951fffffffffddd",
  "f3ff51f339fffbf9d9f77f5700a94088ffcfffffff002c40913d5fffffffff6ef622fa620128f000285088",
  "accf2028f0002844ccecce577f55f139ff8ffac8222a625df5fdf9fff9ffffff19f5f99935fdfffffff933",
  "fb19f1f91931f91931f999bdff3f31f91931fd99b9ff1b3ff9ff31ff99f9f9f93ffbf2fb62aaffeaffffff",
  "22ff62b3ff77fffffff2fa6222fff2fffffff3fa62aafeea22fa6222fa66aafbeaf3ff73ffffffaafaeb22",
  "faf2aaafea88ffcfffffff11b55399bddffffffff1a64200f44301a4f200a442ffaccf21a442ffffff88ac",
  "ca02af42f1bfff99fdfbffe446aafbfe88ffdcffffff88acfc99bdddfffffff8aadebffafe89b8fc88a8dc",
  "99bdddfffffff8bfddf8afdc8aafdcf9b9ff88f8dd88a8df88a9d888ffc8ffffffcdedcc99bddg13/ccfdc",
  "c8faff888a9d88fadc9a8a9c8f8a9cc89a9c8fffffff9b9fff8f9c888b9ca44e544ccffccg12/d575f5fff",
  "ffff6666644f444fff6f6456444ccecdc646444446444ffffff666f6ff575ffffffffccecce5def4fdcffd",
  "cffffff5c6444df7555fffffffc66465cf4f45d7ff45cf454dceccf7c6ff45c6444dceccefffffffd75ffd",
  "dfccc5c644f6fe766f8ffc8ffffff0024f09f3555fffffff02f42ffffff112ff011315188accf66f666446",
  "4ff88a8c8f22f40f131ff89f8c844644f73bff3c8fff8ffffff446ff4d13ff5fffffff13ff37ffff3412ff",
  "0402ff0c8aff9602ff0402ff4cfeffd422ff0f57fffc8fff8402ff288fbc989ffc9ffffff446665d57755f",
  "ffffff0234300f2410f2ff10f224188feef64664f00235588aad9022f41f133ff88fae9f8aadf44ff44aaf",
  "feaffffff00ff42d5fd55fffffff0fa4210f84001f8f000f840ccfccc20f840f0f8f488f8c802ff40f1fbf",
  "ff8fac800f84211b1719ffff9ffffff113551913575fffffff1337399ffd91131f1113151ffffff3131511",
  "13155f9b9d99bbfd9f131ff99f9f955755722a76288ffc8ffffff222662913555fffffff1375310f450fff",
  "fffff244088fcc820244000244488acf8023f40f135ff88fff800245211f1539fffdbfffffff1355391355",
  "7fffffff1335f11f1533333f3g12/31315311315799b9dbfffffff3f3ff99f9fff1f17352b152caffdafff",
  "fff433452f33557fffffff2325252f0524330f2ffffffdfbcfaf23152423156ffffff423f52f331ffcaf8d",
  "b4231728cf9c88cffc8fffffffcfcca9dfdddfffffffdfbdb9df9ff8df8f89df9df8cfcc8acf8c88cf8fcf",
  "fffff8fffcafdf9ffccfccc8cf8fa22a362baffeag12/b33777fffffff6f67622f2622322f2222262fefee",
  "e222273aaaaeefaaaea222ff2f333ffaffaea22226275e564g12/75ef54f5f555fffffff5e646ffffff75e",
  "4f475e444fdeccc75f64475e444fdeccd77ff44f5f5ffffffff75e447"]

/-- Packed bitset 46 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask46 : Nat := sunMask% [
  "6fbffcg12/effffef7fffdffffffffeefe73fdf9f3b5ff6fe4feebbffaeaeg10/aeeffefaffdg14/bffbbe",
  "ffeeg12/9fbfccdffffdffffffffbffefffffdfffffffefffffbffeebag10/9efffcfaffeeg13/abfeg19/",
  "2ffffafffff7fffffffff2f277f9f3fffdffe4ffd6eeffdeg13/cfafa77fffeg128/bfd5g14/bff9ffffdg",
  "14/bfffffbbbffffffdfffffd9fbbg16/bfff1g16/d70fafd7g12/4fafcfd77fdfffffffff6ff6bbfbfff3",
  "39ff66fdf7cabfcfaaafffffffffceefce57fff7g12/633ff6fdfffdg17/9fffffdg13/9fbf9fdf3fffff7",
  "fdfbg17/9fffffffff9g126/aeefeeg12/7ffffbg14/eef6g12/67fee6ffffffbfefefffffffaffffaeeef",
  "eag18/aefffeg12/8ffffedfffdg12/ebffbffffffffeefffffbffdg17/deeafffeg12/cfffdg110/5f7d5",
  "g18/d77ff5g12/d5fdfdfff7ff5575f5dffffdg36/dfffdg21/efeg15/66f7fdfdf7fd7ffffef4fdfeg17/",
  "ceeeg20/e7fcfffefeeg17/dffffddffffffffbg11/bg11/bfcfffffefffffffffefceffefeg17/ef73fff",
  "7g12/7ffffff77ff7ffffffff3ff37ffff3ffbfff646ff6cafffbfaag11/efff76aff2g12/423ff7afffeg",
  "13/6fffe5g15/bfb9ffbf5ffffff4ff6c58fffefefffefffffff8ffadf4fffeg17/dg19/0fffeadfffd7g2",
  "4/55ffd7dfffdffag10/8fffcf77fff3g12/dfffdg111/bg15/2fafe3g14/bg17/6ee7affffbafafffffff",
  "ffbffffb7fbff3g12/6f3ff313f7f7g14/bfdg15/33ffbbfbfbf33bg14/bbbfffffffff99fbdbg19/bfff3",
  "7efff6g14/bff7ff7ff7ffffffff3ff2fffffff77g11/bffbffbg15/73bff7g13/33ffbeefffeg16/dbdg1",
  "7/9dfffffffdffddg10/aeg16/cffffag13/efffafef7feg19/77ff7g24/7777f7g19/efefe66eg16/6fff",
  "6f5effcg12/7fefd4f7ffdfffffffffe6f7fffffff5f5ffffedddffffddg14/efdf77fff6g12/77fff7"]

/-- Packed bitset 47 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask47 : Nat := sunMask% [
  "g45/dffffffff7g71/dfffdfdg36/bffffbbg10/dg47/3ffffbg15/bfbfffbfbg35/b7g135/dg15/bffbff",
  "ffdg14/bfffffbg14/dffbbg20/7g16/dg23/dff7ffdg12/7fffffffffdfff7fff7g43/3g274/77fff7g66",
  "/9fffffdfffdg13/bffbg18/dg37/dfffdg110/5ffd7g39/dffffffff75fdf7dg85/7ff7fffffffdffffff",
  "fdg21/dg24/7fdg29/dg205/7g23/bg17/9g17/dfffdf7g21/dg24/bdfffd7g24/75fff7dfffdffbg10/9f",
  "ffff7ffff7g12/dfffdg127/7ffff7g78/7ffffffbfff7g14/bg17/7fffbbfbfbfbbbg27/bfffbg44/bg41",
  "/bfffffbg34/bbg25/dbdg17/bdfffffffdfffdg28/dg48/77ff7g24/777ff7g24/7g18/7g22/7fffd7f7f",
  "fdg12/7g15/dffffffdg43/"]

/-- Packed bitset 48 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask48 : Nat := sunMask% [
  "g38/effffffdffffbdg16/eg11/efffffeg17/bfffbg17/9fbfdddffffdg11/efffffdg13/bffefbbg10/d",
  "ffffefaffeeg36/3ffffbg15/bfafff9fbfffdfffffffffeffdg14/dffff77g132/bfdg15/bff9ffffdg14",
  "/bg20/d9fbbg20/9g18/0fag15/5fbfffdg13/6g11/39ffffffffefffffafafffffffffefefff5g17/ef7f",
  "fffdg41/dfffdfdg29/dg136/aeefeg18/bg14/eef6g24/bfefffffffffeffffeeeefeag18/bg17/bfffff",
  "dfffdg13/bffbg18/dg18/eeffffeg12/cfffdg138/dg13/dfffdg58/dg39/6ff7fffff7ff7g10/eg17/ee",
  "feg21/7fffffffeg18/dffffddg58/eg20/bg39/bfffffbg12/eafffbffeg16/eaffag12/eabfffffffeg1",
  "3/7g41/afffeg13/cfffdf5fffeg17/dg25/dfffdg35/dffbg10/cfffcff7g16/dfffdg127/3fbffbg41/b",
  "bfag17/bffbg14/3ff31g19/bg17/73ffbffbfbff3bg16/bg39/7eg18/bg17/7ff2fffffff77g14/bffbg3",
  "4/33fffeg21/dbdg17/bffffffffdg14/eg17/cffffag13/efffafeg77/efefeg25/deg15/7fffdff7ffdf",
  "ffffffffe6fffffffff7f7g28/efdf77fff6g13/7fff7"]

/-- Packed bitset 49 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask49 : Nat := sunMask% [
  "g45/dg16/bg41/bg21/dfffdfdg36/bffffbbg10/dg47/7ffffbg15/bfbfff9fbfffdfff5ffdfffffdg14/",
  "dffff7g135/dg15/bffbffffdg14/bg20/dffbbg57/7fffffdg13/7fffbffbffffb9ff7fffffffbfffbfbg",
  "33/7f7ffffdg41/dfffffdg29/dg177/7g12/7ffff7g72/dfffdg13/bffbg18/dg17/dg19/dfffdg134/7g",
  "17/dfdffffffff77fdg88/7ff7fffff7fd7ffffffdg21/dg24/7g31/dg80/bg39/bfffffbfffffffdfffff",
  "bfffffbbg33/dbbg21/7g23/9g11/dfffdfbg17/dfffdf5g21/dg25/dfffdg25/55ffdfffffdffbg10/dff",
  "fdf7g17/dfffdg127/7g49/bg15/7ffff7g12/7f7g41/7fffbffbfbff3bg26/dg49/bg17/7g10/77g17/bg",
  "34/33g25/dbdg17/bffffffffdffddg28/dg149/7fffdff7ffdg35/dg17/dg25/"]

/-- Packed bitset 50 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask50 : Nat := sunMask% [
  "g25/7g17/bfdg11/dfffbfffffbg64/dg36/bffffbbg10/9ffffffbg17/bbg21/3ffffbg15/bf3fffbffff",
  "fffff7fff7g21/bfb77g134/ddg14/bff9ffffdg14/bfffffbbbg13/9fbbg20/dg16/dg21/bg17/7ff7fff",
  "ffff339fff7fdf7fbbfffffbg13/dg20/77ff7fdfffdg17/dg19/dfffdfdfffffffffdg19/dfffffffffdg",
  "180/77fff7g66/9fffffdfffdg13/bffbg56/dfffdg110/5ffd5g37/5g11/dfdfdg46/dg39/7ff7fdfdf7f",
  "d7ffffffdfdg19/dg56/dg33/bg19/dg151/7ffff5g15/bff9ffbffffffff5fffd59g17/9ffbdf7g21/dg1",
  "9/9ffffbdfffd7g24/75ffd7dffffffbg10/9fffff77fff7g12/dfffdg127/7ffff7g32/7ff7bffffbbfbf",
  "ffffffffbffffbg18/7f7ffff3fff7g14/bg17/7fffbbfbfff33bg26/bbfbfbg19/bfff3fffff7g14/bff7",
  "fffff7ffffffff7ff7fffffff77g11/bffbffbg15/7bbff7g13/33g25/dfdg18/dfffffffdffddg28/dg22",
  "/bg25/7fff7g73/7fff7fffffdg12/7fffd7f7ffdg20/5fdg30/dff7fff7g12/77ffff"]

/-- Packed bitset 51 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask51 : Nat := sunMask% [
  "g109/eeffeg12/ddfdffdffffdfffffffcfefeg19/cfffdfffeffdcfcffffffffdeffdefdfdffffffffdce",
  "cfef0ag16/137ffff3g10/3a6f6fffff5ff3dfffffffff8ffddfffffff0f4fdfffffffaefdfff35fff9fdf",
  "ff8acdeefeffeg12/ddfddg14/eeeeeg18/efffcfffefefddfdfdffffffeefffeffffffcffcfcddfdfffff",
  "9f9g13/bbdfffbbffdfffffffbbffbffffdg17/d9g22/d9fbbdfffffffbffffff1dbdg14/1f3dff9b3g11/",
  "7fff3g18/9g10/55fdffffffff577ffffdbdffdffffff77fff7dg16/5g18/dfffffffffdfdfdfffffffffd",
  "g10/5ffdfdffffff5ffffdffffffddfdfdfffffffbfbeeg19/bg13/eeffffffbg22/effffeeffffffffbff",
  "fbfffffffffefbfbfeffaaefeag12/b1ffdfdfffdfffffffffe6ef1fffd3f9fdg16/eeeg13/c2efd2f9g12",
  "/e4c6bbfffeg12/9dbfffdbbfdffffffffbffffbffffff9bfffffffffb9ffdffffffff9g10/8fffdef9bff",
  "f8dffffcdffdg134/77ff5fffffff77ff7ffffddg13/dg10/77fff7ffffff777ffffffdfffffffffdfddg2",
  "2/7g15/ef7f7fffff7g13/effeg10/7g27/ef7ffffe7e7g13/9f5fffffff7g19/b3g18/7effcf5ffffffff",
  "fa6fc9ffb7fffffbf9fc6ddg19/ddfffffbbffdfffffff9bffbfffffff9g10/e8fff9ffefffc9fffcfffff",
  "fcbeff8fdffffcdfff9eaaffeg108/c4ffcg13/b3ffffd7ffdg13/bfffeff1fbfffffffffdffdffffefff0",
  "f8ffffffffe6fffff5fffffeffffd4fdcg127/373g26/3g12/bffffaffe6ef36ffe6ffffffbeffeaf737ff",
  "fffffffe2ef2g108/5fbdf3g12/5fbdg15/2fef27ffffbfffdg13/af7ffff4ff9g15/37dffcaf8ffdbb9ff",
  "feffebg13/dfddg18/bfffffffff9g17/eeffffag15/dfdfffcfdfcfffcfababbfag18/bfbg10/efffeaff",
  "febfbfbg12/efffffffaafbeeffffffeeeffefffffffffbfafffbfbf5fdfdg19/7ffd5fffffff7f7ffffff",
  "fff7g23/dfdffffffff77ffd5f7f7fffffffff5f7d7"]

/-- Packed bitset 52 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask52 : Nat := sunMask% [
  "g132/dg12/eg23/eg11/dfdfffffffffefffeg13/cfdfef4eg34/3e7g11/dfffffffffaffdffffffff1f5f",
  "ffffffffaefdfff75fffffffffcfddg112/bfdg19/bg11/bbg25/d9g22/d9g18/1fbg21/9g13/7g33/7g11",
  "/dffffffffdffdfffffff7g50/dfdg51/dg31/bg44/effffefffffffffbfffbfffffffffefbfbfeffeeefe",
  "eg32/eeg28/efeg13/eeeffeg18/bffffeg18/dbffdg13/bg18/bffdffffffffbg10/cffffeffffff8dfff",
  "fcfffdg134/7fffdg17/dg25/7g19/dg51/efffffffff7g13/eg41/effffffffe7g64/effdg11/effcg12/",
  "bffffdg26/bg11/bbg10/9g10/eafffbffefffe9g12/effafdffffddffffeabg135/dfffdg20/9g14/dg19",
  "/e6g11/effffdfffdg174/affefffbg15/eaff77g10/3ef2g108/7ffff7g31/2g27/bf7g23/37fffeafaff",
  "fbbbfffefffbg45/9g23/ag15/dfdfffcfdfcfffcfabbbbfbg18/bg24/bfbg12/efffffffabfbffffffffe",
  "eeffefffffffffbfafffffffdfffdg19/7ffdg10/7fffffffff7g23/dfdffffffff77fff5g13/7f7f7"]

/-- Packed bitset 53 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask53 : Nat := sunMask% [
  "g109/eg22/dg12/cfeg33/cfcffffffffdeg17/dfcfff0ag23/3g10/3e7g10/7dg21/4f5fffffffffeefff",
  "ff75fff9fdfff9fdffeg72/dfdffffffffeeg10/cffdfffdfdfffff9g22/bg11/bg54/dg122/7g36/dg11/",
  "dg22/7g11/dg11/dg14/bg71/eg23/efffffeg135/bbg22/bg23/dg17/dg149/7g11/7g34/77g10/777fff",
  "fffdg51/ef7g35/7g27/effffffe7g69/efdg17/7g11/dg27/bbg22/bg18/eg15/efefffffffffeg120/4g",
  "47/1fbg21/4f8ffffffffe6fffff5fffffefffffffdg178/eg22/777fffffffffeg112/5fbdg33/2feff7g",
  "24/7g23/37dfffafcfffbf9fffeg89/dfffffcg10/bbbbg20/bfbg10/effffeffffffbfbg32/eeeg12/bff",
  "fffffffdfdg21/7g11/7f7fffffffff7g23/dfdffffffff77fffff7g11/5f7ff"]

/-- Packed bitset 54 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask54 : Nat := sunMask% [
  "g132/dg36/eg11/dfdg27/dfdfff4eg23/3g11/e7g10/bdg21/5f5g10/efffff75fffffffffcfdg113/bg2",
  "2/bg11/bg52/bg124/7dg47/dg22/5g11/5g11/dg14/bg71/eg23/efffffeg135/bbg22/bg11/bg41/dg13",
  "7/77g46/7g10/7ffffffffdg75/eg41/eg53/bg83/bbg22/9g10/eaffffffefffddg12/effffdffffcdg16",
  "7/9g34/eg12/eg186/eg22/777fffffffffefeg110/5g50/dg15/7ffff4g18/37dffdaf8fffbf9fffeg89/",
  "dfffffcg10/bbbbg20/bfbg22/bfbg32/efeg12/bfffffffff5g23/7g13/7fffffffff7g23/dfdffffffff",
  "7g18/5f7ff"]

/-- Packed bitset 55 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask55 : Nat := sunMask% [
  "g109/eg16/ddffffdg12/cfeg29/efffdfcfffffffffefffffdfdffffffffddfcfff0ag16/137g15/3a6ff",
  "fffff7ff3dg21/5f4fffffffffaefffffbdfffffffffdecg20/ddg48/effffdfdfdffffffeeg10/cffcfdd",
  "dfdfffffbg16/bdfffbg12/bg49/dffffdfffffffbg114/7g17/5g18/dg11/dg22/7g11/dg11/ddg14/eg3",
  "4/eeg34/eg23/efbfffeffbffffbg12/bg20/6g29/eg14/eg20/6e7bbg16/9fffffdbffdffffffffbg11/b",
  "g34/bg11/bdffffdfffdg138/dg42/77g19/dg35/7g15/ef7g35/7g27/effffffefe7g44/3g34/affcfffb",
  "g10/c6g220/4ffcg13/bbffffdfffdg20/1g23/dg10/e6g11/effffdfffcg127/373g26/7g20/e6ffb7fff",
  "7ffffffbffffff737fffffffffe2ff3g108/7fbff3g12/7fbg16/2g29/7g23/37ffffbfffffbbbfffeffeb",
  "g13/dffdg68/dfffffcfffdffffffbabbfbg18/bg24/bfbg32/eeeg12/bfbfffffbfdfffdg19/7ffdg10/7",
  "fffffffff7g23/dfdg13/dg13/5f7d7"]

/-- Packed bitset 56 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask56 : Nat := sunMask% [
  "g108/15bf5g19/9f3g11/afffffffff757fffffffffbbffef33bf6fffffffdfefcfffff6ff77fff98fffff",
  "8bg27/bf7f7fffffffffebfffff9ffbffdfffffffffeffdfffffffbfff5ffdedffffefdff575g124/bfdg3",
  "3/bbg24/dffbbg19/dffbfbg14/0fag21/9f3g11/6fffbffbffbf39ffffffffefbdff2fafff6fffffefeff",
  "fdfffffff79ffcfffffef7fff7dg24/7g21/7d77g14/7fffff5ffffffdffff5g11/dg36/3ff7g10/a7f7g1",
  "7/bbffffe3ff6feffeffefffffffff7fffffffeffeffebfeffeeefeg33/ee7g25/67ef6fffffffeffeffef",
  "efeff7g16/bg23/dfffdg13/bffbg14/bffddg17/dfcg11/8ff8ffcffedg134/77g18/dg17/dg20/7fffff",
  "fffdfffffffffdg42/eg22/eg14/7ffeefeg20/effffffff6g23/5g41/6g35/5f73bg22/93g11/bg10/1g1",
  "0/eaffff7fefff4fffffcfefffffeffff5ffffddffffc83fffffffeg23/7g19/7g11/effeffffff7f6ff35",
  "feffedf7fff4fffffffefffffffffdg25/d5ff5g35/dfabffefffffffcfffdf7fff7ffffffffeffffdfff5",
  "g147/bg24/effffag19/7fff77g10/367f1g41/bff9ff3f3bg14/7fbfff1ff1ffdffdg11/bff9ff9ffffff",
  "ff5fff7g33/3fffffffff777dg10/bffff7bf7f4ffb7g14/37dffcbf8ffd33f7g26/dg25/dg18/effffeg1",
  "2/dffdfdfffcfdfffcfeg26/bfbg12/effbffbfffbfbfffffffffefeefbfbfffaffafffefeefefeffffbfb",
  "ffbffafffffffff5ef6g20/5ff5fffffffffe67ffffffff7g13/ccfffff6ffffcdfffefcf7g18/7f6ef"]

/-- Packed bitset 57 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask57 : Nat := sunMask% [
  "g108/ddffdg19/dg24/dg28/dg18/dg34/bf7f7g10/bfffff9fffffdg12/dg14/dfdg138/dg59/dffbbg39",
  "/1fbg21/9f3g11/7fffbffbffffb9g14/bfbg35/7ffffdg24/7g22/d77g27/dg53/bg13/bg20/bbfffffbg",
  "35/bg44/7g67/bg23/dfffdg13/bffbg14/bg21/dg13/bffbffdfffdg134/77g18/dg174/7g101/7f73g23",
  "/b3g11/bg22/bg35/dffffdb3g31/7g53/df7fff7g17/dg25/dfff5g38/bg10/dfffdfffff7g13/dfff5g1",
  "47/bg29/bg19/7g15/7f7f1g41/bffbffff3g17/bg27/bff9g12/7g33/3g10/77g17/bg28/bfffff33g54/",
  "dg165/5ff7g20/7ff5g10/77g23/dg17/df7g18/7ffff"]

/-- Packed bitset 58 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask58 : Nat := sunMask% [
  "g211/eg30/7g11/ebfffffbg40/efffff77g160/bg52/bg196/7g105/eg28/effffffffeeefeg34/eg28/e",
  "feg13/efefeg64/bg53/ag141/77g142/eg41/effffffffeg65/eg62/bbg11/bg10/bg10/eaffffffefffe",
  "g13/eg16/effffffffeg55/eg11/6g15/efffffffeg81/eg26/eg186/eg23/77g189/7ffff6ffbg15/37ff",
  "febfafff3g74/effffeg21/eg34/bfbg12/effbffbfffbfbg12/efffffffaffaffffffffeg14/ag33/7g13",
  "/7fffffffff7g53/7ffff"]

/-- Packed bitset 59 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask59 : Nat := sunMask% [
  "g134/7g70/eg36/7g11/ebfffffbg40/eg371/7g45/7g102/7ffeg28/effffffffeeefeg34/eg27/7ffeg1",
  "3/efefeg19/bg41/bffbg14/bg35/affag141/77g142/eg41/effffffffeg65/eg62/bbg11/bg21/eaffff",
  "ffefffeg13/eg16/ebfffffffeg43/7g11/eg11/7g15/efffffffeg36/7g44/eg26/eg186/eg185/7fffff",
  "ffff777g16/7g28/ebfefff33g78/eg27/eg114/efeg33/e6g24/efffffeffffeg30/ef"]

/-- Packed bitset 60 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask60 : Nat := sunMask% [
  "g132/dg39/eg23/efffffffdcg34/bg13/ebfffff9fffffdg24/dfffffffffefdg129/bg35/bbg24/dg23/",
  "dg19/0fag21/9g13/6fffbffbffffb9ffffffffefffffffefff6g11/dg11/cfffffef7ffffdg47/dg83/bg",
  "13/bg21/bffffffffeg28/efffbffffeeefeg33/eeg27/7efeg13/efefeg19/bg23/dfffdg13/bffbg14/b",
  "fffdg19/eg11/8ff8ffcfffdg134/7g19/dg57/dg65/eg41/effffffffeg65/eg35/dg26/bg12/bg10/9g1",
  "0/eaffffffefffeg13/efffffffffddffffc8bfffffffeg55/eg11/7fffdg11/cfffffffefffffffffdg25",
  "/dfffdg35/dg32/effffdfffdg177/eg35/3fff1g44/9ffff3bg20/1ff1g20/9ff9ffffffff7g37/3g28/7",
  "fffffffbg20/ebfafff33g54/dg23/eg12/dg14/cg28/bg14/efffffbfffffbfffffffffeffefffffffaff",
  "affffffffefefffffffffbffafffffffff5eg22/7ffdfffffffffe6fffffffff7g25/cdfffffff7g18/7ff",
  "ff"]

/-- Packed bitset 61 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask61 : Nat := sunMask% [
  "7fb3g15/3f7fff7f5g10/aaff7af5fff3b1ffffe4ffebffffe2e2ff6fa3fffeaaffe2afffffffffeaf8fff",
  "3b1ffbefbeag12/9bbddfdg12/abacffefdffffffffbabaeb9bffebbabafffbbcffbefecbbaffeaffffff9",
  "bffcedab8ef24g16/31f7fffff5dffffffff3f6ff73f5f7f1fdff20f5deeag10/23f4fef8ffde22ffdffff",
  "fffbbfddfe4f4d7g18/ddffdfdfffddfffffffeeeeg13/ddfdfdcfffececffffcdfcfeddffddceffdcffff",
  "ffcffceccdedeeffbbdg15/bdfffffdddfffffffbbbfffffffffbb9fffbb9dffffff9fbbg13/ddffffd9ff",
  "fffffbffd9ffffff88ag15/dfbdffdffdg10/6efffffffff139ffa23affcaffffafafffcd6cffcceeffd7g",
  "10/effeffe22afffdg17/df7g15/df7fffdfffdfdf7fffdfffdfffffffff7fffdf7fdfdfffffffffdfffff",
  "ffdfffdg25/bg17/bfaefebg13/eeaefffeeabfafffbfefefffbfffbfffbffffffaffeebebfefaaeefeag1",
  "2/b7g18/e6ff37f7f7ffffff66efeaffffff67e6ffffffffeeeeeaeeeffag18/bafbfeg12/9dfdffdfffdf",
  "fffffff8ffffbg30/bfffffffffecefffeffffff9cf8ffcff8df8cabd8g21/ddg13/ccfdfdffbfff88f9d8",
  "cffffdb8effff9affc89abccg13/8f9c8dbb9db65efc4g21/dfdfffffff76fef65fff7ffffffe56dfcffff",
  "fff5efff65fdffffffffeg17/ededcefdefcg14/df5dffff7f7fffffffc66effcf5f7fd7ffffcf4fcfeffe",
  "ffdffffff64f5fceefeg15/cdfffffffffe7eg14/1f5ffffffddfffffff13fdffffffff73ffff131d9faff",
  "eff6f6fff575fffceecdf2efc9fffffff9f8c9f46ccg109/affbfbg12/7fffffdff7fdg20/3fff1f3bfd8f",
  "ffff6fe6ff0f23f78faaf99fafffffffff8ffaf9ffffffc4ffccg12/99ffdfdfffd5g19/1ffff84ffc8dff",
  "ffdfafffff9fffc8affc8e6fff2fffffffcffcfd4ffcf59b3f1g12/33b7ffdff7f5fffffff1f7ffbbfffdf",
  "fb3ff1133d9ffffff33b3ff1133f5fbbbdfbbbffbffffffb9fbf9d577d73fa7e2g12/3fbffffffff7fffff",
  "fff37ff7ffff7ffffffff2feabffffa3fa6ff3ffef6bfaefabfbfeaffffffbffffaff2ff213f3f3g13/dbd",
  "g15/133ff55f5fff333g14/71b3ff11b1f7fbfbfbg12/99f9fff1f3f77efff6g12/73bffff7fff7fffffff",
  "23g26/bf7bbg14/73bff7ffffffeafffbfabbfeaefbfbg13/dfddfdffdfdfffffffffbdf9dfffffff9ffdd",
  "g10/acfaff8dfaffffffff8ffffaffffffccfccccff8fab2a3fag19/7f7f7fffffff6f6fff2f7f7f333ffa",
  "aaaebffffff26a2ffabaafefaaaeag12/affaeaf6f2e2fdeffcg19/7ffdfffffffffe7dffffffff5f5g17/",
  "6fffde4f4fdefdd77ffd6g13/7e6f7"]

/-- Packed bitset 62 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask62 : Nat := sunMask% [
  "fff3g15/3f7fff7g13/bfffbf7g11/7fffbffffeafbg11/bffeag19/7g26/dg14/ag20/dfffefbffbfffff",
  "fffbfffffffffeg15/beeg19/33f7g15/3f6fffbg10/e4f7deeg18/8fffe76g16/e6ffd7g110/bbdg15/bf",
  "ffffffdg29/dffffffffbbg77/6g16/6fefffaffffffag10/eeefff7g18/eefffdg19/7g21/dfffdffffff",
  "fdfffdg19/dg137/eefeeg13/7g18/e6g14/67ffeeffffffffeefffffffffeffeaeeeg22/efbg20/dfffdf",
  "fffffffaffffbg40/eceg16/cffedg113/d5g23/dg12/7g16/dg46/dg22/7g15/e6ffffcf7f7fffffffef7",
  "fdfeg17/ceg29/eg77/efffffeg132/bg14/7g35/5ffffd9g17/9ffbf9g25/cfffeg12/bbffffdfffd7g25",
  "/4ffcefffffffag17/7g16/dfffdg111/afeg13/3fbg21/7ffff7ffffffff6fefbffffbbfafffffffffbfa",
  "efbffbfeg15/2ff3f7f3f7g14/bg16/777g27/bbbfffffffffbfbfbg19/bf7fffefff6g13/3bffffffff7f",
  "ffffff67g26/bffbbg14/7bbg16/bbffffeg22/dg14/bff9g11/ddg10/befbg14/dg24/ef7feg19/7fff7g",
  "13/6f7g33/efffeg19/6f7f6fdeffcg19/7ffdfffffffffe7g40/efdff7g17/7e6f7"]

/-- Packed bitset 63 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask63 : Nat := sunMask% [
  "g111/bebg12/9fbfffdg15/eg19/bfffebfffeg14/bfffeag12/dfbafff6g17/1f7g15/3f6fff3fff7g25/",
  "3f6fffffffffeffdg14/5f6d7g18/ddffffdfffdffffffffeeeeg19/efffeffffffffdg10/eefffeffffff",
  "cffeecddffffffbbg16/bfffffffdfffffffffbg49/dffffffffbffdfffffff98g16/dfbfffdg13/6g22/a",
  "g11/d6g10/7g17/76g40/dfffffdfffdfdg23/dfffdg11/dfffffffdg29/bg19/eeffbg20/eefffefffffe",
  "fffffffffbfffbffffffbffeebfbfeffaeffeag12/b7g19/6ff37fff7g21/eg14/eefffag18/bg17/9ffff",
  "fdfffdffffffff9ffffbg30/bg22/9dffffdfffdffeeg40/eg24/efffffeg22/effeg36/dffffffff7fff7",
  "ffff7g62/efcg14/df7dg14/cf7fffcfffffdg11/efffffdffffff67fdg22/dfffffffffefeg59/effffff",
  "ffd7g10/afff9fffffff9ffc9fc6fcg217/c4ffcg13/bbffffdfffdg20/1g23/9g10/e6g11/effefd4ffcg",
  "127/3fbg17/bffffffff7g12/bffffaffe7fffffff7ffffffbfffeag14/2ff213f3g16/bg21/55fffff7f7",
  "g17/7fff1f3f7g18/bffbffffffff7ffff7g14/bg16/2g27/bf7g29/bfffffabbfeeeg17/dffdg19/bg24/",
  "dg28/ccffcfcfffffbabbfag37/efffffbfbg16/effffbebfeg21/beafffbeafdfffdg19/7ffdg10/7ffff",
  "fffff7g23/dfffdffffff77ffdg14/7f7f7"]

/-- Packed bitset 64 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask64 : Nat := sunMask% [
  "g108/befbeeg12/9bbfffdg12/ag22/bbffebfbbfffffffffbeffcbfaffeag12/dab9g20/33g17/3f6ff73",
  "fff7fffdfffffffffag17/9fffe72ffdg14/6ffd7g110/bbg16/bg16/bbg26/9fbbg20/9g18/8fag15/dfb",
  "fffdg13/6g10/339ffffffffebg16/efefffd7g16/e76ffffdg41/dfffdfdg29/dfffffffffdg126/aeefe",
  "eg13/7g18/eeg27/7efffffffffeefffaeeeffag18/bffffeg12/9fffffdfffdffffffffbffffbg40/ecff",
  "ffeg12/cfffdg138/dg13/dg101/ef7fffffff7g13/eg17/eg32/eg83/cg17/cg109/effbg14/7g41/ag17",
  "/8ffaffdg41/bbffffdfffdg38/bg10/8fffcfe6g16/dfffdg127/3fbg17/bg21/bffffaffag11/bffbfff",
  "feag14/2ff213f3g16/bg16/bbg10/333g16/bg10/bfbfbg24/7ffff7g14/bg16/23g26/bf7bg34/bbbffe",
  "eg20/dfdg17/bffffffff9g32/dffffbg12/cffcfafafbfeg37/bfffffbfbg16/bg10/afbeeg21/bfafdef",
  "fcg19/7ffdfffffffffe7fffffffff7f7g28/efdff7fff6g13/7e6f7"]

/-- Packed bitset 65 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask65 : Nat := sunMask% [
  "7fb7g15/bf7g16/efff7bg16/ebffffebe7ffffafffffffffeeag16/bb7fffffbeg19/dg15/eg19/dfffef",
  "ffffffffbfffffffcfbfffeg13/dfbaef2eg17/bf7g15/bf6fffbg16/eg12/bfffffaffffbeg16/eefff7g",
  "24/dfffdfffffffffeeeg19/cfffefedg10/ddffddceffdg13/dfffffffbfdg15/bfffffffdg10/bg27/bb",
  "g13/dg26/8g36/6g22/affffffbfffff6efffceeg21/baag39/dfffffdfffdg31/dg136/aeefeag32/e6ff",
  "bffff7g20/e6fffffffffeeeeaeeeg21/bg23/dfffdffffffff9ffffbg30/bg10/dg17/dfffdfeebbfbg36",
  "/eeg23/beffffbafffebfbeg25/6fefc4g23/dffffffffefef6ffff7g20/eg15/eg24/defdg16/7fffffff",
  "7fffffffd7ffffcfff7g13/eg12/67f7fceg29/e7g17/7g15/97g22/afffffff6ffff77fffceffffaeg16/",
  "e6eg219/cfffcg13/bffffdfffd5g37/bg34/deffcff9b3f1g13/bb7ffdffff5fffffff9ffffbffffdg18/",
  "3bb3fffb33f7fbfbffbbbg21/bfafeeg14/bg39/bffffabg10/ebffefabfbfeg15/bffa3ffff3g14/bg16/",
  "dffff7dg22/7bbffffbfff7fbfffbg19/bffff7efff6g13/bbffffffff7fffffffag27/bffbbg14/7bbg16",
  "/abbfefeg40/bg23/bdg34/dffffffefffeg37/eg24/efffffeffffeefeeg19/effeefdfffdg22/dg10/7g",
  "29/7fffff7f7g10/dg16/7f7"]

/-- Packed bitset 66 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask66 : Nat := sunMask% [
  "ff373f2f2f2f2ff62faf262f6ff6ffbfeeaf7f6e6fafaefffffeaf3f36ff2f262f2f2f2fff362f6f3f2f6f",
  "666fbfbfbf2f262fbf377g112/6666fff6f6ffee76ff676g12/7ff6ff7ffff7fffeee7ff77f6ff6666ffff",
  "ffff7666ffe66effeeefff7ff6ff7f6fff777g110/02021f0fffffffff1f22425ffec61f4a0f1f931f3f02",
  "82fffa9a3f223b1f0f023f3ff2ff22f25f0ac61f02025f331f1f22029f1313ff8a88ffffff1ff2001f3a02",
  "5ff6441f62ff1f0f0f5f46cffffb993f333f1f9311ffffffff66675f0a043f02521f131f1f4204bf9b9bff",
  "07140f0f1f0ff6f40f26f75ff6541f461f1f061f0f0e94fffe9e2ff63e4f06fc0f0f35ff267f4f0e14ff07",
  "16ff971f2f0614bf171fffff080fff0f0fff0f0ffffa4fff6c1fff0f1fff0f8fff88ffff8f2fff2a4fff4c",
  "2fff2affffaa4fff1c0fff1e1fff1f4fff6c9fff1bff0a008f0f4f8ffa808f2f02ffffff9f420fff021fff",
  "0280fffa88af322a8f0202ff0f20ff2222df4e448f0212bf131f9f1311ffffffff024f0f0f5g13/5ff7571",
  "f42ff1f024f2f02d2fffede2f226f0f06428fafeaff226afffffffffa4a1f135f0f02f6df3353ffbaafdf9",
  "f9fdffb8fcfaa8feffecfdfca8fdf8a8fcf8a8ffffa8g13/cfcfafffaaaffffaafff8a8fffffffcf8a8fdf",
  "bbffffffff6f4f0fffffff2f6212ffffddffffffbfeaafaf4380fffa88ffffff2f42002f4f20ffffffff4a",
  "f4afcaaa3f535faf6200bf5353ffcecf4fff4f4ff654cff6464ff6645f464f5f5f5f6f66e6ffffcc6f6f6e",
  "cfc6446f6f66ff6666cf4e456f6e765f575fcfdeccdf575fff02f82f2fff8ffff11f2af24ff6f41f43ff1f",
  "f2ff0f82f0fffaf86ff2fa1f02f00f1ff0ff22f24f8af61f1bf31f13ff2f22f2bf13f3g110/12f20f0fffc",
  "ff2f00f22f64ff6f45f42ff1f02g11/af86f22fa8f12f80f0fffff2g11/aafa9f9bff0f02f09f53f3fff3f",
  "13fffbfffffff1ff3135ff75g13/5ff7d5fffb9d3ff33b1ff3911fff31fff3335fff55bffb9bffffff1fff",
  "11dff75g111/428f1f4f8f1ffa811fe2835ff6c5ff528f5f428f1f4281ffffff3f62ab1f42819fffe1fffa",
  "bf5ffa859f42871f539fffffff9f5393ffff442f1f2fffff082f3f1fffffff3fff0fffffff3f1f81ffff88",
  "afffafffffff2f1f21ff3f22ef9fae2f1f023f3f3faf5f00bf3f3fff57550f4f0f2fff620f62025ff644ff",
  "ca8f9f531f3f62a2fffa88ffffff2f4f000f4f20ff62224f5f0f0f4602ffffffff56019f5b1bff030f3f0f",
  "0f0ff28f2f220f4ff74f1f533f1ff20f0f028ffffaaf2f222f8f020f0f0f2ffff22f4f8a5f8f064f1f171f",
  "0f02ff9f531fff0a101f1f1f1ff7f10f221a5fff551f461f5f06ff0f8290fffadcaf22ba4f465f0f4f30ff",
  "6677ff2a14ffffff5f575f8fca989f93ffff57555fff5g13/5ff75f5fdf5f5f575f5f57d5ffffddg12/5f5",
  "f75ff77777f7f775ff75f5f575f7f5757df7757"]

/-- Packed bitset 67 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask67 : Nat := sunMask% [
  "ff373f2f2f2f2ff62f2f262f6ff6ffbfeeaf7f666fafaefffffeaf3f36ff2f262f2f2f2fff362f6f3f2f6f",
  "666fbfbfbf2f262fbf377g112/6666fff6f6ff6e76ff676g12/7ff6ff7ffff7fffeee7ff77f6ff6666ffff",
  "ffff7666ffe66effeee7ff7ff6ff7f6fff777g110/02021f0fffffffff1f22425ff6c61f420f1f131f3f02",
  "82fffa9a3f223b1f0f023f3ff2ff22f25f0ac61f02025f331f1f22029f1313ff8a88ffffff1ff2001f3202",
  "5ff6441f62ff1f0f0f5f46cffffb993f333f1f1311ffffffff66675f0a043f02521f131f1f4204bf9b9bff",
  "07140f0f1f0ff6f40f26f75ff6541f461f1f061f0f0e94fffe9e2ff63e4f06fc0f0f35ff267f4f0e14ff07",
  "16ff171f2f0614bf171fffff080fff0f0fff0f0ffffa4fff6c1fff0f1fff0f0fff88ffff8f2fff2a4fff4c",
  "2fff2affffaa4fff1c0fff1e1fff1f4fff6c9fff1bff02008f0f4f8ff2808f2f02ffffff9f420fff021fff",
  "0280fffa88af322a8f0202ff0f20ff2222df4e448f0212bf131f9f1311ffffffff024f0f0f5g13/5ff7571",
  "f42ff1f024f2f02d2fffede2f226f0f06428fafeaff226afffffffffa4a1f135f0f02f6df3353ffbaafdf9",
  "f9fdffb8fcfaa8feffecfdfca8fdf8a8fcf8a8ffffa8g13/cfcfafffaaaffffaafff8a8fffffffcf8a8fdf",
  "bbffffffff6f4f0fffffff2f6212ffffddffffffbfeaaf2f4380fffa88ffffff2f42002f4f20ffffffff4a",
  "f4afcaaa3f535f2f6200bf5353ffcecf4fff4f4ff6544ff6464ff6645f464f5f575f6f66e6ffffcc6f6f6e",
  "4f46446f6f66ff66664f4e456f6e765f575fcfdeccdf575fff02f82f2fff0ffff11f22f24ff6f41f43ff1f",
  "f2ff0f02f0fffaf86ff2fa1f02f00f1ff0ff22f24f0af61f1bf31f13ff2f22f2bf13f3g110/12f20f0fff4",
  "ff2f00f22f64ff6f45f42ff1f02g11/af86f22fa0f12f80f0fffff2g11/aafa9f9bff0f02f09f53f3fff3f",
  "13fffbfffffff1ff3135ff75g13/5ff7d5fffb9d3ff33b1ff3911fff31fff3335fff55bffb9bffffff1fff",
  "11dff75g111/428f1f4f8f1ff2811f62835ff6c5ff528f5f428f1f4281ffffff3f62ab1f42811fffe1fffa",
  "bf5ffa851f42871f539fffffff9f5393ffff442f1f2fffff082f3f1fffffff3fff0fffffff3f1f81ffff88",
  "afffafffffff2f1f21ff3f22ef9fae2f1f023f3f3f2f5f00bf3f3fff57550f4f0f2fff620f62025ff644ff",
  "ca8f1f531f3f62a2fffa88ffffff2f4f000f4f20ff62224f5f0f0f4602ffffffff56019f5b1bff030f3f0f",
  "0f0ff28f2f220f4ff74f1f533f1ff20f0f028ffffaaf2f222f0f020f0f0f2ffff22f4f0a5f0f064f1f171f",
  "0f02ff9f531fff02101f1f1f1ff7f10f221a5fff551f461f5f06ff0f0290fffadc2f22ba4f465f0f4f30ff",
  "6677ff2a14ffffff5f575f8fca989f13ffff57555fff5g13/5ff75f5f5f5f5f575f5f57d5ffffddg12/5f5",
  "f75ff77777f7f775ff75f5f575f7f5757df7757"]

/-- Packed bitset 68 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask68 : Nat := sunMask% [
  "ffffbg16/effeffeg14/effeffffffffbffeffefffeg11/bfffffbffffeefffffffag122/eeg55/efffefe",
  "g11/efffeeg134/ef8g15/abefffffdfdfcfffffdfdg13/bfebbfffcfeg13/dfcfcfbfabafffbf9ffffbff",
  "dfffdffffb9g16/aaeffffdcg35/dg15/a8cfffedfffff9ffffbfcffffdg41/dg21/dg25/dfffffffffdff",
  "fffdfdg113/bbg14/bfbbg16/bg16/bbg25/bffbbfffffbfbfbbfbffffffff9fdg19/dfffdfffdfff9fcfe",
  "feffffeffffffbfffffefcfeeeffffefffffbg14/9fdfdfcffedfffdfffbaag15/afafefffdfffdfffffee",
  "g34/bfbffffaag13/cf8bffdg28/efffffdffffffbffbbffffffeg23/efffffffffafefffebfffffffbffb",
  "fdffffffffdeg17/efefffffeffffffffdg17/effeffeg17/cffdffeeffffdfffffdffdffffffffbffag14",
  "/bfffdffffddfdfff9fffffeffffcg11/affdffcefffffffbffbcf9fff9f9fffffbfffeffffeffdg114/af",
  "ag14/bbffcffefcdfffff9fdag17/afaefdffeeg19/baffffbfffcffffcdfdffffffbfbg16/bbdfffdg28/",
  "bfbg18/dfffdfbffbbg13/dfffdg111/eaag27/dfffffffffdffffdffffffffefabffcfeg10/bffdffaadf",
  "fffffffdf9fffffffdfdfdffffffeg41/dg18/eg10/beffffeg12/effffcg27/bbbfffedeffffff9fdf9ff",
  "feefeg14/cffceffffefffbbbffdf8f8fcf8fffffffffdff9ffffffffefbg15/eeefcfffffdfdfff9ffeaf",
  "ffeeg10/eeafffffeg13/cfceff8fceefffdfffcfcfffdffffffffbbg17/bfdffffdg12/cg14/bbfffffff",
  "effffefffffffffbbcg12/cffbfcdfffffffdfdg23/dfffffffffdfdffffffdg36/dfffdfffffffffdffff",
  "fffff"]

/-- Packed bitset 69 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask69 : Nat := sunMask% [
  "ffffbg16/eg35/effffffeg11/bfffffbffffeeg130/eeg59/eg17/eg137/9g15/bbffffffdfdfdfffffdf",
  "dg21/dg19/dfffbbbg13/dfffdffffbdg16/aeeg57/acdfffeg13/cffffdg41/dg65/dg241/dfffdfffdff",
  "fbfefeffffffeg14/cfeefffffefffffbg20/effedfffdffffaag15/efefffffdg45/bfbffffaag15/eg32",
  "/eg12/bffbbffffffeg23/efffffffffaffffffbg12/dffffffffdeg17/eg16/dg17/eg26/dffeeg40/bg1",
  "5/9g37/bg11/bg17/dg114/ag16/bbfffffefeffffffdfdag17/efeffdg23/bag14/dffffffffbg20/dfff",
  "dg73/dfffdg111/eaag27/dfffffffffdffffdffffffffefefffcg15/dffaadg18/dfdg50/dg29/bg23/cg",
  "33/edeg15/eg16/cffcfffffeffffbbffffbfffefeg21/eg17/eeefdfffffdfdfffdffeeffffeg11/effff",
  "ffeg13/dfffffffeg11/efffdffffffffbbg17/bfdg17/dg28/efffffffffbbg18/edfffffffdfdg23/dg1",
  "8/dg60/"]

/-- Packed bitset 70 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask70 : Nat := sunMask% [
  "ffffbg22/eg14/effeg11/effefffeg11/bfffffbfffffefffffffag122/eeg55/efffefeg11/efffeg153",
  "/bfffffffdfdfdfffffdfdg13/bffbbfffdfeg17/eg16/bffdfffdffffbbg60/dg15/eacg15/bfcffffdg9",
  "9/dg157/bg16/bbg29/bg21/bg21/dfffdfffdfffdfcfefeffffeg12/efdfeeeffffeg26/dfffdfffdffff",
  "aag15/bfffeg49/bfbffffaag13/efbbffdg34/dg17/eg23/efffffffffeg19/dfffffffffeg34/dg23/eg",
  "17/efffffeg11/dffdg26/bfffffffffdfdfff9fffffeg23/efffffffbfffcf9fffffbfffffffffeg139/b",
  "fffcffefcffffffdfdeg17/afaefdg23/bfffffffffeffffcdg10/bg18/dfffdg28/bfbg28/bg13/dfffdg",
  "112/aag37/dg15/efffffeg13/dffaag19/dg10/eg41/dg18/eg11/effffeg12/effffeg50/eefeg14/eff",
  "eg44/eg21/eg11/bffebfffeeg10/efbg19/efcfffffefffffffffeg68/bbg12/efffffffffbbcg15/bfcd",
  "g113/"]

/-- Packed bitset 71 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask71 : Nat := sunMask% [
  "ffffbg22/eg26/bffeffffffeg11/bfffffbfffffeg130/eeg59/eg17/eg137/8g15/bfffffffdffffffff",
  "fdfdg15/ebffffcfeg13/dfffcg19/dfffdffffb9g17/bfffffdeg35/dg15/a8cffffdg12/cffffdg41/dg",
  "47/dg17/dg131/bbg16/bg16/bg30/bg21/dg21/dfffdfffdfffffefeffffffeg14/cfeefffffefffffbg2",
  "0/dffedfffdffffaag23/dg45/bfbffffaag19/dg52/eg23/efffffffffeg19/dffffffffdeg34/dg23/eg",
  "20/dffeg11/dffdg26/bg15/9g37/bfffdfffffffdg132/ag20/dffefeffffff9fdag22/dffeg20/bg43/b",
  "bdfffdg28/bfbg42/dfffdg111/eaag27/dfffffffffdffffdffffffffefebffeg12/bffdffaadg18/dfff",
  "dg48/dg53/cg28/bbfffefeg17/eg27/bbbffffafffefag23/bg19/dfffffdfffff9ffeaffffeg11/eefff",
  "ffeg13/dg23/dffffffffbbg17/bfdg32/bg13/efffffffffbbcg17/cdfffffffdfdg23/dfffffffffdfdf",
  "fffffdg40/dg19/"]

/-- Packed bitset 72 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask72 : Nat := sunMask% [
  "ffffbg16/eg23/effffffffbffeffffffeg11/bfffffbffffeeg130/eeg59/eg17/eg153/bfffffffdfdfd",
  "fffffdfdg13/bffbbfffdfeg17/efffffffffbfdfffffffdfffdffffb9g16/efeg41/dg15/eacfffefffff",
  "f9ffffffcffffdg327/dg21/dfffdg18/effffffbfffffffdfeefffffeg20/dfdfffffffdfffdffffaag15",
  "/ag53/bfbffffaag15/efffdg28/eg12/bffbbffffffeg23/efffffffffaffffffbg12/dfffffffffeg17/",
  "eg16/dg17/efffffeg23/eeg10/dffdg11/ag14/bfffffffffdfdfff9g10/cg11/effdffcffffffffbg11/",
  "bg14/eg134/bfffdffefeffffff9fdag17/afeffdg23/baffffbfffffffffdffffffffbg20/dfffdg28/bg",
  "44/dfffdg111/eaag27/dfffffffffdffffdffffffffefefffcfeg13/dffaadg18/dg10/eg77/eg51/edeg",
  "15/eg16/cffcg10/bg33/eg17/eeg14/bffebffffeg11/eg23/effffeg11/eg51/dg14/bbg12/effffffff",
  "fbbcg17/cdg113/"]

/-- Packed bitset 73 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask73 : Nat := sunMask% [
  "ffbfbfffffffafffffffbfbg15/eeefefeg12/effffffffefeg13/afffefefffffffafbfafbg116/7e77g1",
  "1/7ff7f7g12/7ff6ff7ffff7ffffff7fff7g17/effffeffffffeg16/77g112/eff9f9fffffffff9fbfffff",
  "ffffdfdaefbfbbbg13/bffabg21/bfeg13/9fbbff9ffbfffffaafffffff7fffe73f3f377ff77f7f66ffbff",
  "fbg33/6667ffffffffef77ffffffbffbbg15/cffffffff7fffff7g14/eeffffeff7g20/cff7ffeeffffeef",
  "7ffeff7ffffffffcg13/af0fff1f6fff0f5fffff7fff7f7fff0f7fff6fcfffcdffffff2fff3fffffff6g15",
  "/3dbg11/cfffed9fff1ffffae78f0f5f8fff979f7f1fffffffff4fffff2f3fff6fcfffffffef7eefffffff",
  "ffdff7ff2f27ffce6fbfff37g21/bffffff5g13/dff75f5f42ffff22ef6fffd7g18/cg21/cfffffff8f8bf",
  "fdff357ffbaafffbffffffbffffbfbg10/aafffeeefefeg29/bfbffffaafffffbfffffffefebg14/efefdf",
  "ffffff7f77ffffffdfffffffffeeefffffe7g20/cffdg14/dfeg11/ddfffffffffeffefffff4fffffdffff",
  "75ff7ff5f46ff7f7fffefefffffffffefefffffffff6feff7ff76f7ffeeffefeff7ffffffcfdffdfff7fff",
  "f66ff3fffff8ffff71fbff7ffffff5f73ff3ff2ffcfeg12/bffffffff4f7ff7ff2ff7ffaaffffbff7fffff",
  "fefeffffff3g223/7bfffbfffffff1ff7175fff5g13/5fffd5fffffffffbffffffff7ffff5g12/bfffdfff",
  "ffff9fff9fdfff5g112/2af7fffff3ffbaffff7ff5fffdffff3dffff7ef5fffcfffffff3fffefffffffdg1",
  "4/aaf9fff9g13/9ff3bfffffef3fff3fffff0fffff9fffffff7fff0fffffff7fffdfffffffafffbfffffff",
  "6fffffffff67ffffafffff37g20/77f7g10/77ff77f7fff77g15/eff7g18/efefffff6777g10/77g20/bff",
  "fffffffafffffffbf9fffffffffdfffbfffffefefffffffffafafbg21/8fffffdfdfffffffafffffffffdf",
  "ffeeffffffff3ffff53f379g19/6fefd5ffffffafaabfffffffffcff5ff7677ffaa35g14/cb9dbff3g110/"]

/-- Packed bitset 74 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask74 : Nat := sunMask% [
  "ffffbg33/eeefefeg12/eg24/bfffefefffffffafffeg118/7eg16/7g36/7g17/eg169/dfdfeg19/bffbbg",
  "21/bfeg13/9ffbffdffffffffbbg22/7ffff6eg40/e6efffffffffeg12/bg76/dg29/dg13/ag11/0g17/0f",
  "ffff6fcffffdffffffbfff7fffffffeg15/bdg12/cfffeddffffffffeeg27/6fffff7f3fff6g12/eefffff",
  "ffffdg11/ceefbfff3g43/dff75fdfdeffffe6efeg23/cg35/dfff5fffbaag10/bg17/eag39/bfbffffaag",
  "13/effbg46/eg29/dffdg14/dg14/dfffffffffeg23/7g10/7fffffeg11/eg17/7fffffefffffeg11/dffd",
  "ffffffffe6g26/dfffffbff6ffcfeg21/cfffffffefffffeeg14/eg251/dfff5g18/dfffffffffbg13/dg1",
  "2/bg11/bfffffdfff5g112/aag10/bag25/dg15/efffffffdg14/aaf9fffbg13/dfffffffffeg11/0g17/0",
  "g31/efffffffff7fffffafffff3g21/77g12/7g10/77g15/eg29/677g11/7g63/efffffffffbfefbg21/cg",
  "15/efffffffffdg18/dg39/bbg12/dfff7fffffbbdg15/bg116/"]

/-- Packed bitset 75 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask75 : Nat := sunMask% [
  "g39/eeg47/eg11/efbg335/bg11/9g15/efbfffbg61/9g130/7g53/7g17/7g22/ef0fff3f6fff0f5fffff7",
  "fff7fffff0f7fff6fdffffdg36/bg15/ed9g11/8fffff8fffff9g21/3g30/7ffff27g10/7g43/dfffdffff",
  "7fffffbg62/dff357fffeg11/bg26/eg71/efffdfffffff7g20/efffffff7g52/ddfffffffffeffffffff7",
  "fffffdffff77ff7fffff6ff7g34/7fffff7g23/dfff7fffff6ffffffffeffff77g17/7ff6g31/7fffff7g1",
  "1/7g15/7g223/7bfffbfffffff1ffff75fffdg13/7ffff5g23/7g12/bg17/dfff5g223/7fff3fffff0g17/",
  "0fffffff7g34/7g10/37g34/77fffff7fff77g18/7g166/dg13/3ffff7bg23/7ffff7g23/7g30/bff3g110",
  "/"]

/-- Packed bitset 76 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask76 : Nat := sunMask% [
  "g39/eefeg39/efffffefffffffafffeg337/bg23/dffbefbffbbg41/eg13/9fffffdffffffffeag11/efff",
  "ffbg10/effbfffbg35/eg19/bffbbg24/7g29/7g23/7g11/7fffff7g22/af0fff1fffff0fffffff7fff7f7",
  "fff0f7fff6fcfffcdg34/3dg12/cfffeddffffffffbf78fffffffff9fffff9g17/3fffffdg24/7ffffffff",
  "fe6g28/bffffff5g13/dfffdf5ffffffff3ff7fffd7g40/dfffffffbffbffdfff57fffaag10/bg18/ag41/",
  "bffffaafffffbg25/efffdg17/dg10/eefffffe7g40/eg11/ddg33/7fffff6g43/7g23/dfffffffff6g13/",
  "7g12/5fffff3ff2ffdg28/7g17/7ffffffeg232/7bfffbg11/1f5fffdg13/5fffd5g23/7g12/bg11/9ffff",
  "fdfff5g112/2af7ffffffffbaffff7ff5fffdffff3dffff7efdfffcg34/aafbfff9g13/dg11/3fff3fffff",
  "0fffff9fffffff7fff0fffffff7g34/7ffffbfffff37g21/7f7g10/77fffffffff77g18/7g40/77g40/9g1",
  "3/bg51/dfffffffafffffffffdg18/7fff7bg48/7fffffffffb37g15/bbg115/"]

/-- Packed bitset 77 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask77 : Nat := sunMask% [
  "ffbfbg33/eeefefeg12/eg24/bfffefefffffffefffeg361/dfdfeg19/bffbbg21/bfeg13/dfffffdfffff",
  "ffffbg11/eg15/6fffbg37/efefffffffffeg89/dg29/dg13/ag11/0g17/0fffff6ffffffdffffffbfff7g",
  "23/3dbg11/cfffeddffffffffaeg15/7g11/efffff7f3fff7g11/7g11/dg11/ce6fbfff3g43/dff75fdfdf",
  "fffff7ffeg59/dfff5fffbaag10/bg18/afffeeefefeg29/bfbffffaag13/efeg29/7g47/eg17/dg14/dff",
  "fffffffeg20/dff7g10/7g17/eg11/efffff7fffffefffffeg11/dffdfffffffff6g26/df7fffbff6ffcfe",
  "g23/7fffff6ffffffeg14/efeg249/dfffdg18/dg23/dg12/bg17/dfff5g112/2ag10/bafffffffdg14/7f",
  "fdg15/eg22/aafbfffbg13/dfffffffffeg11/0g17/0g41/7fffffbfffff3g46/7g16/eg29/6g75/efeg11",
  "/eg23/eg15/eg28/dg26/eg11/aabfffffffffcffdfffffffffb3dg14/eg117/"]

/-- Packed bitset 78 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask78 : Nat := sunMask% [
  "ff37ff2f3g11/a6ff7ff7ffbfffff7f6eefafaeg10/76ffafafef3f3fffff3fef6fffef7fefefffffffafb",
  "eefff77g113/6e6eg14/6f6g12/7ff6ff7ffff7ffffff7ff7ffefffeg11/ee6fffefefffeg16/7f7g110/e",
  "f8fbfag11/afdfdfffdfbfebffdfffdfbfbbffffffffbfabff9fafafbfbfffffffffdfefcg16/b8fdfffdf",
  "fffb99g15/e9ffff7d5ff66ffff6fag21/bbbfffffffff66e7ffaa84ffefd6fffffffffeccffffdfff77d5",
  "ff7g12/6f75fffd75f77ff5ff6df5f3ff4ffffff7ffffedfbffcdf3fffff36ff5fbed4ffbfd6ffffffffbf",
  "feff77dfffffff3fffbg12/b7fffff5fffff1fffdf9ffffdffffff3ffffbffffff3g10/bdfff9dffffbfff",
  "ffffdffffddffffffffee2ag13/efb2g14/62bfff2ff6ffffffeff6efffffffff2ff6ffffffffeeef8faff",
  "ag21/2df6f6g15/5ff7d71f62ffff62efaff2f6g14/afeaafaffeg17/affffff9fbaffdf77d7ffbaafffbg",
  "11/aebfffffdfdfeag34/efffffafaffffaag13/cfba8fdg11/efeg11/e6feffffddffffffffeeefef6ff6",
  "g20/6ff4fffffffffef6ffffeeg20/eedg16/6d6fff7f7ff66ffff7fffff66f6ffffffffeffeffeffeffff",
  "ffff66e6ffefffffeff6fffffffffeccffffffff22ff2f2g11/afffffffff1f73ff1ff2ff8fafffffffff6",
  "ff2ffffabff8f3fffff33ff4faaff5fbfffffffffefbaffff7g224/13fffbg11/9b5ff7dg13/5ff7f5ffff",
  "fffff3fbbffbbbfffff5ffffff5fffd5bfff9bffffff9fff9fdff7dg111/ea8fffefbfffffffffeefbdfff",
  "ddffffffffeb9f9feafdffffffbfefeb9ffbaf9ffffdfffebfdffa8d9fef8g13/dfffdffffff63g23/7g11",
  "/7g11/ag11/2g10/7ffffff2ffff2ffffffaffffaffffffff77f76f6fbg11/b37ff7f7ffeaffffffbf7f6f",
  "f6g16/bf7f7fffff62a2efffef6fefa6g10/bbffffffff6faf3f7fbfffffffffefdf5fffff1f7fff1fff8f",
  "1f6fffffffff2f6fef8fffeg13/cfefff8fffcfffffffafffffdfffdffffbb87fffbg10/7ba5ffff5g15/3",
  "f4ffffffeff3fbffffff5ffff4fff7f7fffbbcg15/bb8dff7fffffffd7g17/5fffdf5fffff5f77dfff77fd",
  "g18/5f7ff5fff7f77ffff75fffdg15/77f7"]

/-- Packed bitset 79 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask79 : Nat := sunMask% [
  "g20/eeffffffffbfffffffeeefbfeeg11/effffefeg21/efeg130/eeg16/efeg40/eg17/eg135/ef8g15/a",
  "fffffffdfffefffdfffdg15/ebffffafag13/dfefcg19/dfffdffffb9dg15/ebfffffddg32/bbbg15/ba8c",
  "ffffdg17/dg40/edfffbg29/bfffffbedfffbfdg17/dg112/eeag14/efbag16/bfffaffefffffffffeeg12",
  "/effffffffeeefbfag45/dfffdfffffffffefffbffffeg14/efeafffffeg30/dfffdffffaag23/dg45/bfb",
  "ffffaag19/dg34/dffffffffefffffeffeg23/efffffffffefeg26/eg18/efefffffffffeg10/eefeg11/e",
  "ffeg17/efffffeg23/bag16/bg15/9ffbg34/bbffdfbag247/9g16/bbdfffdg18/dfffffffffbfbbffbg20",
  "/bfffbg13/dfffdg111/eaag15/eefbg14/efff9ffffdffffffbfefeb9ffbbg13/dffaadg18/dfffdfffff",
  "feg124/bbg20/effeg16/bg10/bbbffffefffefag23/ag19/dfffff9fffff9fffag17/efdg17/dfffff9g1",
  "7/dffffffffbbdg16/bfdffffdg27/bg13/efffffffffbbcg18/dg10/dg18/dfffdg11/dffffffdg40/dg1",
  "9/"]

/-- Packed bitset 80 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask80 : Nat := sunMask% [
  "fff7ff2g14/7ff7g11/7ffeffeg14/eg38/affffffff7g113/7efeg14/7g14/7ff6ff7ffff7ffffff7g21/",
  "efffffffefffeg16/7f7g112/afbg15/dfffffdfbffbffdg17/bffbg24/eg17/cfdffffffffbbbg16/9fff",
  "ffdg11/ag35/eg11/dg11/ddffffdg48/7g35/7fffff7g28/bg19/dfffffdg17/bffffbg22/bdg12/dffff",
  "ddffffffffee7ag15/bg16/6bffffff7ffffffeffeeg12/7fffffffffeeg28/bff7g17/dfffdf1ffffffff",
  "3fffffff7g48/9ffbffdff7d7fffaag17/bg53/bffffaag31/eg21/dg11/effffff7g23/dg16/eg40/7fff",
  "ff7fffff7g13/7g29/7g11/7g11/dfffffffff2g26/9ff3ff9ff2ffdg11/effag23/ag14/eg232/bbfffbg",
  "11/9f5fffdg13/5ffff5fffffffffbfbg11/7g12/bg11/9fffdfdfffdg112/aag37/dg11/bfffeg22/aafb",
  "fffdg13/dg11/3g23/7g11/7g11/eg22/7g11/7ffffffbffffbfffffffff7f7eg20/7g19/7g36/effff7g2",
  "4/bfffbg11/dfffffffbfffffbg17/afffeg25/efffcfffffffafffffffffdffffbbbg15/7bg34/bfbg11/",
  "7fffff7fffbbg16/bfbfff7g110/"]

/-- Packed bitset 81 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask81 : Nat := sunMask% [
  "fff7g17/7ff7ff7ffffffff7f6effbfeg11/76ffafefffbf7fffff7g11/eg17/77g113/7eeg15/7g20/7ff",
  "ff7ffffff7ff7ffefffeg17/efefffeg16/7f7g112/9g15/bfffdfffdfffffffdfffffbfbg12/bff9fbfbf",
  "bfbg13/dg19/dffffffffbfbg26/7g29/bg11/6fffffeefeg29/7g18/5ffff7dfffff5fffff5ffff6fffff",
  "f7ffffefffffeg153/ee2g16/bg15/e6bfffaff6ffffffefffefffffffffbff6ffffffffeeefefag24/bg2",
  "0/dfffdffffbfffffbffbg59/dfffdfffbaag69/afbffffaag63/efefef6ff6g20/7ff4g11/effffeg23/d",
  "g16/7fffff7f7fff7ffff7fffff6ff6g11/effeffeffffffff66f7ffefffffeg24/6g16/bg18/3g17/2fff",
  "fbg11/33ffffbaffffbg17/7g224/9g16/bfdfffdg13/dffff5g11/bbffffbfffff7g12/bfffbg13/dfffd",
  "g111/ea8g19/dfffdfffffffffebg14/bfefeb9fffbfbffffdfffebffffa8d9fefcg13/dfffdffffff6g36",
  "/7g23/6g10/7ffffff3g28/7g16/bffffff7g10/bf7f7ff6g16/bfff7g15/6fffbg23/eg25/bfffffbfffb",
  "fbg11/bfffeg47/dffffbbag15/7bg24/6fffffffffbfbffffff7ffff7fff7f7fffbbeg21/7fffffffdg18",
  "/7fffdf7fffff7f77fffffffdg18/7ffff5fff7f7ffffff7fffdg15/77f7"]

/-- Packed bitset 82 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask82 : Nat := sunMask% [
  "ff7g18/7ff7g11/7f6eefefeg11/7eg16/7fefffffffffefefffffffag122/6e7g15/7f7g18/7ffff7ffff",
  "ff7g21/eeg142/ag15/bfffffffdfbfffffdg17/bffbg24/eg16/bffdffffffffbbg17/bffff7d7ff7g41/",
  "77e7g10/dg12/cffffdg40/eg35/efffffeg137/ee7g16/bg15/7fbfff6ff7fffffffffeeg12/7ffffffff",
  "eeefbg26/eg20/dff7dfff7effff66efeffff6g18/effffeg24/9fbfffdfffd7ffbaag15/bfbg51/bfbfff",
  "faag13/efbbg29/7g16/efffef6ff6g23/cfffffffffefeg27/eg19/7fff7f7ffffffff7fffff6ff7g26/7",
  "ff7ffefffffeg14/dffffffffb2g16/bfffffffff1fffff1ff3ffeg11/7ffaffffffffcfffffffbfffffba",
  "ffffbfffffffffeg232/3g16/bb5ff7dg18/5fffffffffbfbg11/5g12/bfff9g13/dfffdg112/aag37/dg1",
  "1/bfffefffffffdg14/aag19/dg10/eg36/7g23/6g10/7g18/effffeffffffff77f7g21/7f7g14/eff6g26",
  "/67e6ffffffefefeg43/7fffffbfffff3g17/3g33/dfffffffafffffffffdffffbbag16/bbg33/bfbg11/c",
  "fff7f7fffbbcg15/bf8g114/"]

/-- Packed bitset 83 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask83 : Nat := sunMask% [
  "ff7f3g15/77g10/efefff6f6fefeeffffffbfff7effeff76fffff7ffffebfffffbfffe66fbfffffaf77g11",
  "9/66g16/7g36/7fefffeeefffffffffeeeg14/7g127/ag23/edfdfbfffdg12/bffbffbbbffdfeefffffeff",
  "fffeff9fefffffffdfffffdfbbfedfffffffbbbg10/39dff7g11/6g30/7ddffffffff66efffffffffe6fff",
  "fff9fff73fcffffdg69/dg29/dg13/aeg10/0fffffffeffffcffff0fffff6ffffffcffffdfffff7eefffce",
  "efff6effffeedfffbdbffffe9fffffeffffedffffffffe2g12/dff7g17/5f3fff6ffdffffffff3bffef4f6",
  "fff5f7dffffffffceefbff33fbf57bg15/beg20/dff75f9fdfffdfc6cfeffefefffedfbffe6fefd74ecfff",
  "eeg18/9f97dfffffffdfff5fffbaag10/bdfffffffefffffffffafdfeecfffeffffffa9g21/bfbffffaaff",
  "fefffffffffcfabffdg25/7ffffffffdffffffffefffef6ffefffeg16/dffeffffffffceffffeefeff57df",
  "ff77fdffffdffffeg11/7fdffffffdffffdffffffff5fffff77g10/efffffeg11/7fffdfefffffeeffdfff",
  "ffffdffdffffffff66g13/9ff7fffffffff9fdfff9ff6ffcfeg12/efaff4ffcdf5fffff6ffecfceffbffff",
  "b9fdfffef67g133/cffffffcffefcffffff9fcag11/affffaafaefdfffffdg17/aafabfbfff8ffbf8dg10/",
  "bg18/dff75g16/7fdffffdffffbfbfff7ffdfff7dffffffdfffffbffbbbffffff9ffff9dfff5g112/2ag10",
  "/baffff7g17/7ffdffeg11/eeffff7efdg11/dffaafbffabg13/dfffffffff6g11/09g16/0g12/dffff9g1",
  "3/efff6fffff7fefffafffff3bffffbg11/7g25/dff7ddffffffdfffdfffe6feg14/4fcccfdfffff67eeg2",
  "1/7fdffffffff67g11/7ffff77ffefffffffff7ffff67fefeefffffeffff6e7g16/6ffeffeffffeeffff77",
  "ffeff7ffffff7g16/7f9fffffbg15/6ffcfe6fffffaffff2abbffffffcfdffcff767ffffbbcg14/cbf8dg1",
  "13/"]

/-- Packed bitset 84 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask84 : Nat := sunMask% [
  "ffffbg37/effeg11/eg18/bfffffbffffeefffffffag122/eeg241/dfdfffffdg15/bffbbg23/efffffffd",
  "fffffdffbffdffffffffbbg82/effffff9ffffbfcffffdg99/dg227/bg21/dfffdfbg11/effffeffffffbg",
  "11/effffeg18/9f9fdfffffffdfffdffffaag31/dfefcg33/bfbffffaag13/cfabffdg34/dg17/eg23/eff",
  "fffffffefffffeg13/dfffffffffeg34/dg17/eg30/eg10/dffdg36/dfdfff9g22/eg30/9fdfffeg143/cf",
  "fefcffffff9fdag16/bafeg27/affbfbfff8ffbfcdg29/dfffdg28/bg20/dg17/9ffffbdfffdg112/aag37",
  "/dg14/eeg19/dffaag19/dfffffffffeg61/eg11/efffeg53/dfffffffdfffdffffeg20/eg34/dffffffff",
  "eg21/eg14/efffffeg10/eg21/effeg14/eg53/dffeg11/ag13/efffffffffbfcg15/bfcdg113/"]

/-- Packed bitset 85 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask85 : Nat := sunMask% [
  "ff7fbg15/77g16/6f6fefeg12/eg24/bfffef6fbfffffef7g120/7eg71/eg169/dfdg21/bffbbg21/9feg1",
  "9/dfffffffbbbg10/bbg15/6g41/e6efffffffffeg11/77g76/dg29/dg13/eg11/0fffffffefffffffff0f",
  "ffff6ffffffdg10/7fffffffeg15/bdbfffffbfffffefffffdffffffffeeg12/dg22/bffffffdffffffffb",
  "bg10/dffdffffffffceefbfffbfbfffbg15/bg21/dff75g10/7ffeg11/bffeffffffffcg35/dfffdfffbaa",
  "g10/bg18/afffeeefffeg29/bfbffffaafffefffffffffefeg29/7g47/dg11/deffffefffff77ffff77fdf",
  "ffffffffeg20/dg13/7g17/eg17/7fffffefffffeg11/dffdg26/7fffffffffdfffffbff6ffdfeg21/df7f",
  "ffff6ffffffeffbfffffbfffffef6g249/dfff5g18/dfffffffffbffffffffdffffdg12/bg17/dfff5g112",
  "/2ag10/baffff7g17/7ffdg14/eefffffffdg14/aafbfffbg13/dfffffffffeg11/0dg16/0g31/efffffff",
  "ff7fffffafffff3fffffbg37/dff7g38/cfdfffffeg24/7fdg26/7fffefffffffff7fffffffffeg11/ef7g",
  "27/efffff7fffefffffffff7g18/dg21/6ffffeg11/aag10/dffdff76fffffbfdg14/eg117/"]

/-- Packed bitset 86 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask86 : Nat := sunMask% [
  "ff7fbg33/6f6fefeg11/7eg18/bfffffbfffe66fffffffaf7g120/6eg71/eg169/dfdfffffdg15/bffbbg2",
  "1/bfeg13/dffbffdffffffffbbg27/7g42/6eg10/eg10/73fdg104/dg13/ag19/eg15/6ffffffdg10/7fff",
  "ffffeg15/bdg12/efffffdffffffffeeg33/dfbfffeffdfffffffffbg22/ceefbffbbg21/beg20/dff75fb",
  "fffffdfd7dfeg11/bffeffffffffeg35/dfff5fffbaag33/eeeg33/bfbffffaafffefffffffffefabg89/e",
  "fffffeg11/7fdfffffffffeg34/5g17/eg17/7fffffefffffeeg10/dffdfffffffff6g26/dfffff9ff7ffe",
  "g14/efbg21/effbffffbffffffeg232/bg18/dff75g28/bfbg24/bffbbbffffff9fffffdfff5g112/aag37",
  "/dg15/eg22/aafbffag14/dfffffffffeg42/dg18/efffffffff7fffffafffff3bg45/7dfffffffdfffdff",
  "feg21/efffffffefeg22/7fdffffffff7g21/eg15/7fffeg11/ef7g27/efffffffffefffffffff7g43/eg1",
  "4/abfffffffeffffffff67ffffbbdg15/bfdg114/"]

/-- Packed bitset 87 in the quad geo2r09pos x certificate. -/
noncomputable def certificateQuadGeo2R09PosXMask87 : Nat := sunMask% [
  "ffff3g35/7feg14/eg17/ebfffffbfffff6fffffffaff7g119/7eg71/eg144/bg24/dfdfbg19/bffbbg21/",
  "bfefffffffdffffffffbffdffffffffbbg10/3bg58/6eg22/3g76/dg55/0fffffffefffffffff0fffff6ff",
  "ffffdg18/efff6fffffeg13/dfffffefffffdfffffffffbg12/dg22/bffffffdfffffffffbg10/dffdg12/",
  "bfffbfbfffbg15/bg21/dfff5g13/eg11/bg11/efffeg31/dfffdfffbaag10/bdg17/afffefefffeg29/bf",
  "bffffaag13/efabg50/eg38/eg11/7dffff7fdfffffffffeg13/dg20/7g17/eg17/7fffffeg17/dffdg23/",
  "9g12/dfffffbfffffdg23/df7fffff7fffffffffbffffb9fffffef7g134/dffffffcffeg11/eg16/bag10/",
  "dg20/bbfbfffaffbf9dg29/dff75g28/bg26/bffffbg11/bdfffdg112/aag10/bag25/dg14/eefffffffdg",
  "14/aag29/6g11/09g16/0g31/efff6fffff7fffffafffff3bffffbg11/7g28/7dg37/efdfffffefeg22/7f",
  "dfffffffff7g11/7ffffffffefffffffff7fffffffffeg11/eg18/7fffffeg10/77ffeff7ffffff7g16/7f",
  "dg53/dfff6fffffbfdg15/bfdg114/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R09PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R09PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R09PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R09PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R09PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R09PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R09PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R09PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R09PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R09PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R09PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R09PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R09PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R09PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R09PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R09PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R09PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R09PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R09PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R09PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R09PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R09PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R09PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R09PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R09PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R09PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R09PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R09PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R09PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R09PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R09PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R09PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R09PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R09PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R09PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R09PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R09PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R09PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R09PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R09PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R09PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R09PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R09PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R09PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R09PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R09PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R09PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R09PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R09PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R09PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R09PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R09PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R09PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R09PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R09PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R09PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo2R09PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo2R09PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo2R09PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo2R09PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo2R09PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo2R09PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo2R09PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo2R09PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo2R09PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo2R09PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo2R09PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo2R09PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo2R09PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo2R09PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo2R09PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo2R09PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo2R09PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo2R09PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo2R09PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo2R09PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo2R09PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo2R09PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo2R09PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo2R09PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo2R09PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo2R09PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo2R09PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo2R09PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo2R09PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo2R09PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo2R09PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo2R09PosXMask87

/-- Ordered certificate data `quadGeo2R09PosX_c0` for the quad geo2r09pos x case. -/
noncomputable def quadGeo2R09PosX_c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 0, 0) (0, 1, 1) quadGeo2R09PosX_c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [63768, 22266, 16829, 63805, 22395, 33943, 72378, 114173, 95826, 142, 22564, 33557, 44190,
    188726, 149, 59502, 42326, 145451, 27945, 59209, 17298, 17060, 187730, 365, 43432, 31912,
    68372, 42038, 29471, 227, 167142, 467, 118303, 42378, 81469, 108782, 42068, 149226, 120860,
    923, 189701, 197514, 179180, 119831, 17460, 120548, 189749, 34274, 25412, 40451, 65329, 65044,
    25716, 96141, 119819, 528, 119665, 124907, 164029, 188653, 22944, 50656, 102115, 42185, 86473,
    547, 34151, 95959, 45056, 120590, 31333, 40313, 44982, 98157, 1225, 65174, 189817, 128789,
    24140, 44902, 73014, 50978, 31886, 34484, 222609, 64290, 8041, 60270, 18336, 156596, 18258,
    108847, 44683, 141832, 65148, 24179, 1332, 184227, 51262, 189836, 164167, 188751, 89716,
    38615, 80749, 136074, 24161, 248481, 65029, 8427, 30955, 7765, 974, 1324, 51410, 189779,
    26385, 24358, 71145, 60408, 184947, 216061, 164383, 198342, 190044, 2888, 146825, 78921,
    45734, 112875, 189856, 98006, 24634, 25668, 19183, 149336, 34678, 51822, 2304, 189957, 19772,
    51572, 8936, 174682, 187932, 51878, 86401, 115466, 164414, 77158, 190022, 203696, 141887,
    34637, 190054, 138011, 92047, 187836, 73531, 188674, 102394, 142272, 69266, 137866, 78784,
    184741, 92326, 96443, 141893, 89834, 189987, 32237, 23089, 176855, 198232, 194740, 113225,
    80949, 109357, 66534, 44012, 2509, 145607, 60631, 35602, 90131, 137937, 192299, 159447, 28760,
    26457, 92048, 173787, 9366, 60565, 192526, 134377, 9428, 82220, 9995, 224436, 3113, 185024,
    3744, 134576, 160430, 66946, 174072, 173082, 159623, 164807, 162365, 121987, 157328, 53922,
    35058, 170593, 74009, 158936, 26264, 42751, 53072, 92941, 61952, 159832, 31060, 244594,
    136362, 35164, 92999, 40796, 210802, 90785, 99712, 228150, 256340, 121597, 35209, 190229,
    77437, 148000, 208840, 66638, 134693, 19946, 87838, 210107, 246353, 33829, 69575, 2404,
    138220, 213049, 66937, 53792, 52826, 109308, 66982, 35512, 67021, 52875, 53034, 61829, 118748,
    61900, 11457, 34904, 109457, 190272, 60660, 61221, 53294, 53371, 108164, 54256, 71682, 38701,
    53411, 109513, 29031, 68686, 26362, 190243, 9592, 109235, 164941, 150071, 77392, 2397, 141358,
    71277, 79026, 3309, 35045, 182321, 99064, 3471, 136841, 54021, 190124, 35882, 82046, 115445,
    117926, 190351, 134925, 190352, 12282, 232134, 228265, 205821, 262525, 249410, 245108, 207481,
    241448, 195672, 231243, 264745, 261606, 204205, 150092, 148023, 248260, 256776, 165172,
    190438, 12477, 103455, 70484, 54992, 152354, 251150, 82939, 259762, 255487, 12734, 190537,
    232761, 190563, 190585, 207611, 230720, 83010, 55219, 130788, 119706, 199141, 152492, 229752,
    4770, 142855, 163617, 12954, 142932, 209212, 261377, 74732, 222769, 79177, 235938, 185820,
    244132, 190703, 203874, 199179, 190719, 74808, 236792, 190748, 20799, 190767, 64693, 190773,
    148298, 200346, 122730, 177289, 62477, 86922, 248859, 190803, 103709, 180606, 62572, 55683,
    138996, 204391, 75018, 152903, 219639, 145916, 257796, 20987, 190925, 188384, 199269, 220488,
    103835, 190965, 190976, 139240, 242274, 262299, 119279, 182653, 177409, 234171, 108370, 36979,
    215283, 191045, 110814, 32871, 252006, 224594, 197885, 191077, 37035, 5458, 56316, 224081,
    158139, 21297, 67428, 143913, 37079, 153244, 196193, 202455, 94047, 203118, 56436, 139296,
    14303, 111007, 14334, 165940, 186275, 262564, 224743, 171644, 28877, 191187, 261185, 204792,
    240628, 205784, 256061, 191205]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [67499, 123473, 191241, 262590, 48646, 144201, 101360, 139454, 62875, 254404, 228531, 228973,
    68765, 228547, 94362, 151058, 228607, 202605, 5813, 191331, 5917, 228618, 29071, 104504,
    14991, 5982, 198442, 154924, 94539, 229348, 174145, 111458, 111473, 135531, 250014, 23760,
    118401, 262711, 191427, 193970, 37656, 99175, 191513, 199644, 225238, 94869, 186620, 211975,
    156086, 126441, 186655, 191541, 201601, 182788, 94905, 191578, 219956, 139714, 15465, 228698,
    127272, 124071, 112822, 191596, 191615, 105055, 191638, 221280, 70162, 154141, 57577, 120316,
    243086, 191727, 191741, 184026, 63459, 191785, 88959, 111772, 95235, 220796, 95249, 264663,
    214146, 184411, 90528, 191888, 198294, 191920, 76420, 133578, 198305, 259442, 191964, 112086,
    173584, 87249, 201504, 192032, 63642, 58622, 187642, 192090, 141057, 228847, 201565, 211128,
    192121, 264784, 124544, 105733, 91329, 221063, 221003, 149163, 192168, 89644, 84269, 16715,
    222116, 196825, 16758, 59070]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [31748, 3, 35, 59135, 72352, 50283, 39805, 25012, 22309, 102049, 116, 126875, 27928, 6871,
    44263, 163991, 220, 22406, 6834, 65835, 115114, 24040, 17535, 7593, 50324, 28501, 7727, 298,
    72699, 25172, 22800, 50429, 124842, 108793, 234473, 17266, 7012, 59455, 22419, 78725, 59294,
    68831, 994, 44796, 776, 44363, 108591, 119799, 60237, 118435, 28701, 168397, 45601, 61288,
    7851, 86174, 17749, 34324, 189768, 125015, 66722, 41254, 97826, 59375, 1014, 189742, 129315,
    180195, 66074, 114919, 184680, 46411, 99398, 35278, 174609, 99012, 23359, 11773, 146652,
    28570, 107673, 50971, 51104, 112368, 1056, 979, 72899, 8400, 195456, 198790, 71429, 179796,
    73159, 155365, 99480, 192506, 31703, 120962, 8591, 188566, 185114, 101184, 89910, 146946,
    11258, 81956, 127883, 69613, 3391, 163420, 197985, 90980, 3868, 52903, 169524, 130217, 225447,
    174089, 183349, 11432, 70424, 28270, 67082, 163129, 107403, 79077, 35217, 115664, 35723,
    116436, 171346, 186034, 193859, 190992, 193919, 67346, 97067, 194627, 244543, 148466, 147364,
    193402, 161441, 14802, 80460, 229261, 174181, 123898]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 16914, 124882, 189137, 193203, 225225, 41114, 28551, 164418, 29581, 371, 60322, 70949,
    91599, 95922, 51989, 221351, 92002, 176438, 11047, 46282, 130200, 106087, 138275, 49148,
    216192, 27640, 256705]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16, 63833, 135846, 31214, 41114, 193203, 113180, 124882, 44582, 91599, 65996, 745, 51989,
    256274, 123331, 43178, 216192]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 16914, 124882, 189137, 44582, 41114, 28551, 70949, 164418, 29581, 65996, 95922, 51989,
    92002, 173735, 107724, 130200, 106087, 138275, 79254, 256274, 216192]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [33522, 63833, 201693, 135846, 225225, 193203, 107655, 41353, 180165, 73037, 120689, 173735,
    176438, 176249, 31270, 70625, 24504, 100158, 113180, 7651, 226476, 221351, 92002, 11047,
    130200, 61262, 20894, 198106, 243940, 43178, 173855, 256705]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [43, 3, 50283, 39805, 179074, 59135, 33522, 117529, 6871, 22309, 176251, 59303, 31214, 7012,
    17420, 31308, 255, 135846, 50339, 184572, 22444, 22406, 34038, 164038, 17266, 63817, 124842,
    95867, 24040, 59157, 59329, 29574, 7565, 146653, 44590, 51125, 7976, 33637, 17323, 59280,
    107675, 994, 8137, 192235, 72417, 189800, 170113, 51104, 17599, 7188, 50876, 113180, 60290,
    108591, 180203, 187683, 125015, 174609, 192506, 26381, 60217, 24320, 61288, 96092, 60839,
    66085, 99480, 137559, 19999, 66015, 135961, 248254, 64186, 170241, 136293, 119551, 71161,
    19021, 198790, 2013, 108934, 24400, 51739, 2294, 108623, 101674, 52197, 136794, 140495,
    134529, 138197, 98358, 88101, 89997, 53851, 29850, 114325, 46265, 29725, 30115, 118542,
    127670, 214441, 163131, 73734, 193586, 1056, 97551, 126902, 9049, 18495, 28124, 194060, 24210,
    159790, 71168, 23359, 152128, 9855, 61549, 224430, 136875, 101184, 193710, 87872, 82315,
    192431, 194255, 114564, 226636, 93268, 182423, 200912, 96762, 82375, 96798, 109362, 141961,
    10243, 176744, 169524, 195569, 26283, 115634, 54032, 173176, 70424, 42389, 90121, 114207,
    138274, 40164, 67074, 19546, 39243, 79476, 54301, 35217, 10786, 86814, 115664, 114614, 170808,
    74473, 154806, 202099, 214866, 192693, 151310, 4341, 193830, 185639, 194313, 130765, 36154,
    210190, 4707, 192773, 195855, 91403, 116510, 190907, 260234, 13813, 81086, 192848, 190936,
    75161, 256274, 123331, 48629, 48742, 48872, 163942, 149675, 40338, 100066, 216192, 256891,
    6537, 6701]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [31748, 72352, 220, 28501, 63833, 126875, 59455, 44263, 124882, 50324, 22419, 41114, 201693,
    72699, 60237, 193203, 298, 25172, 17535, 91599, 68129, 211152, 17236, 44363, 97826, 7170,
    24536, 34324, 59882, 99012, 66795, 174644, 45601, 28570, 41130, 174480, 17983, 25893, 136269,
    45100, 118425, 102182, 86174, 72899, 46411, 51989, 19035, 66722, 78841, 71429, 52022, 151945,
    120962, 195502, 53539, 28970, 184283, 213169, 89910, 146946, 24685, 79070, 130217, 195173,
    225447, 28270, 79077, 77445, 91028, 97061, 260051, 14802, 161557, 235095]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [72352, 63833, 106, 6823, 30925, 70315, 71004, 40504, 22682, 6967, 39876, 135867, 17074, 134063,
    64010, 34211, 201693, 229269, 41114, 22419, 22363, 45600, 22922, 84824, 34501, 120734, 43403,
    78666, 22732, 193201, 59643, 32076, 136269, 84619, 180105, 162772, 66148, 7087, 107655, 68809,
    8259, 24506, 7803, 70327, 91599, 137751, 59882, 8062, 29555, 73054, 19601, 109215, 120926,
    46474, 151945, 136087, 175597, 80872, 114488, 78052, 213169, 142307, 23525, 50958, 45119,
    28612, 18236, 184581, 1120, 17624, 184874, 129489, 46411, 78841, 99457, 73199, 183674, 42477,
    174644, 53539, 188566, 140459, 74197, 107061, 114506, 26662, 68867, 26734, 146946, 66493,
    195546, 66496, 82116, 138289, 185073, 74163, 74182, 62151, 114630, 219281, 202158, 4458,
    142697, 248430, 55311, 182601, 231796, 208125, 229443, 229363, 132431, 229220, 196341, 63360,
    244218, 180445]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [72352, 63833, 106, 116, 6823, 30925, 27928, 71004, 220, 102049, 65827, 25172, 124882, 97826,
    34211, 59252, 134063, 107655, 63950, 17074, 79714, 41114, 22922, 72899, 155726, 120734, 43403,
    78666, 44363, 22419, 45601, 18236, 32076, 108793, 84824, 34501, 211152, 7087, 1014, 7471,
    7803, 70327, 84619, 34324, 59856, 8062, 114319, 109215, 120926, 71429, 52022, 46474, 24618,
    114488, 78052, 213169, 89910, 142307, 79070, 50958, 8259, 50971, 28612, 69018, 1120, 86174,
    59882, 65386, 120358, 189218, 155444, 129489, 112471, 176690, 46411, 66732, 121190, 183674,
    170446, 117820, 138173, 114506, 184283, 87867, 26734, 146946, 130217, 225447, 208829, 28270,
    62042, 152329, 200287, 202158, 4458, 160529, 193289, 213520, 142697, 248430, 55311, 231796,
    14802, 235095, 248881, 244218]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [95806, 63833, 106, 158441, 71004, 28501, 135867, 59455, 25172, 17236, 193203, 39876, 168408,
    97826, 201693, 163284, 229269, 98124, 64010, 60237, 167291, 50324, 44968, 69110, 164232,
    68129, 22732, 70625, 107655, 8259, 136269, 7651, 41353, 91599, 180105, 120926, 99012, 175597,
    24504, 1014, 45119, 17975, 7803, 118425, 34324, 164084, 66795, 168078, 23525, 45601, 174480,
    25886, 25893, 17624, 112368, 50996, 17535, 38754, 19661, 86316, 46411, 78841, 24601, 52024,
    99457, 34738, 125557, 174644, 53539, 74197, 28970, 92656, 66493, 196951, 225447, 79079, 74163,
    74182, 91028, 256625, 190374, 114630, 193094, 185477, 4458, 242879, 193289, 244615, 248430,
    145855, 182601, 190992, 97061, 5752, 208125, 177678, 229363, 105065]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [31748, 3, 59135, 72352, 63832, 102049, 44148, 116, 126875, 27928, 22406, 28501, 220, 7012,
    50429, 65835, 50324, 31214, 44263, 78320, 95867, 70949, 7270, 124882, 24040, 78272, 50905,
    140284, 72699, 30925, 163649, 22419, 96003, 108793, 63899, 170029, 124842, 78725, 59280,
    25172, 994, 234473, 44590, 100750, 51379, 22444, 70704, 22922, 108591, 776, 189768, 194707,
    211152, 298, 44363, 59240, 28570, 60290, 101688, 192245, 125015, 41114, 97826, 45601, 60217,
    96092, 60237, 745, 66074, 140411, 120414, 176785, 31703, 1014, 45189, 120804, 86174, 34324,
    180203, 42457, 52022, 41254, 120962, 45840, 7170, 7803, 45100, 1120, 24324, 112368, 983,
    34435, 59882, 46411, 19035, 60447, 61448, 8789, 71168, 112863, 24618, 156753, 65446, 23359,
    106740, 99522, 73734, 41130, 50958, 107673, 26381, 50971, 38588, 7471, 24538, 25204, 72899,
    112471, 162318, 71429, 73155, 155365, 72487, 99480, 192506, 108623, 140377, 88073, 192531,
    140470, 140495, 11032, 213169, 89910, 146946, 29850, 79070, 92809, 202034, 69613, 47600,
    130217, 3433, 152148, 225447, 208829, 70424, 32664, 35894, 243726, 19485, 24478, 93417, 71216,
    138249, 28270, 67082, 19540, 39243, 18847, 54301, 10786, 86814, 115664, 35723, 79851, 185418,
    116510, 107422, 171396, 13813, 152924, 207816, 213693, 215239, 146892, 256274, 193919, 67346,
    178764, 186207, 197085, 93829, 163039, 131736, 169838, 244543, 212611, 153391, 249137, 161441,
    14802, 193412, 193961, 215392, 235095, 6217, 248881, 104752, 216192, 206750, 246828, 220075,
    49352, 191707]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35, 16, 39805, 25012, 22309, 50283, 589, 118307, 63950, 189137, 6834, 28551, 22800, 7727,
    31221, 61288, 7593, 92002, 99012, 11773, 95801, 68830, 7735, 189742, 7652, 65996, 118435,
    229266, 8400, 66722, 8591, 11258, 174089, 11432, 138275, 192651, 194182, 79254, 193859,
    106296]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [39805, 22309, 50283, 188287, 17420, 95801, 63950, 118307, 589, 17074, 17266, 61288, 34543,
    69018, 7727, 32076, 65996, 189798, 167292, 229266, 183674, 176251, 107655, 68830, 66015,
    31359, 7284, 170113, 176690, 163702, 154673, 102735, 138173, 11258, 96798, 102919, 187394,
    10520, 195077, 260802, 155882, 138274, 163131, 79476, 260234, 195113, 81086, 194182, 231796,
    48258, 103962, 260041, 123331, 195157, 106296]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [25012, 50283, 28901, 188287, 16903, 95801, 17420, 63950, 118307, 589, 22800, 61290, 40423,
    76873, 40274, 59458, 50493, 32076, 72441, 18378, 22752, 170113, 92229, 183674, 81342, 59375,
    68830, 17738, 73136, 38726, 229266, 176690, 159790, 19156, 102735, 138173, 102753, 11258,
    102919, 187394, 198927, 150588, 195077, 159166, 100547, 155882, 138275, 192643, 102996,
    195113, 65679, 194182, 253438, 231796, 103927, 195136, 195263, 126535, 106296, 37833]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43, 39805, 25012, 22309, 50283, 589, 6834, 6871, 17535, 59455, 17266, 22800, 61288, 7727,
    44796, 119799, 66722, 99398, 92229, 99012, 11773, 176251, 66015, 65996, 118435, 198790,
    159790, 24400, 11258, 53851, 11432, 79476, 171346, 48258, 97061, 123331, 48629, 106296]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [43, 3, 50283, 39805, 179074, 59135, 33522, 63833, 6871, 116, 22309, 135867, 59303, 176249,
    50339, 135846, 168397, 298, 59455, 59252, 22446, 28501, 22406, 184572, 39882, 65835, 24040,
    63817, 97826, 59157, 17266, 33637, 164038, 44363, 193203, 17454, 184271, 7593, 95910, 70939,
    95867, 150474, 50324, 146653, 100158, 17535, 201693, 59280, 107675, 41353, 91599, 124989,
    129315, 164084, 447, 124842, 112368, 7565, 192235, 107655, 19584, 34472, 69110, 60237, 189800,
    120689, 70625, 66015, 24504, 113180, 7651, 187683, 73037, 125015, 50429, 17236, 45601, 25886,
    60217, 7807, 51104, 136269, 102182, 61288, 72417, 59856, 187387, 66074, 120926, 99457, 99012,
    175597, 219163, 174480, 17975, 193590, 141816, 17599, 7188, 24324, 34324, 108583, 180195,
    65386, 120358, 38754, 86316, 60839, 71161, 46411, 198790, 10897, 174609, 192506, 23359, 19999,
    136652, 41485, 98358, 24685, 168078, 224387, 1014, 46390, 25893, 184583, 118425, 1056, 68129,
    8400, 19661, 69410, 206278, 223835, 113361, 28124, 35278, 24400, 195488, 188566, 152128,
    61549, 93178, 28970, 69521, 101184, 52716, 2361, 138197, 87872, 194255, 114564, 41288, 66493,
    108996, 245074, 92841, 197985, 90980, 169524, 130217, 183339, 225447, 53119, 113928, 40164,
    39243, 107403, 61262, 79077, 35217, 73734, 74182, 91028, 115664, 65607, 114614, 229125, 74473,
    193094, 232297, 4183, 140558, 192693, 255470, 263659, 130681, 194313, 193289, 244615, 194332,
    193305, 209650, 210190, 142697, 135117, 4707, 145855, 20894, 188982, 217826, 226661, 75161,
    190992, 97061, 254184, 5752, 162598, 48629, 230078, 80460, 193412, 163942, 43178, 229261,
    174181, 40338, 97214, 240198, 132665, 105065]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [31748, 63782, 126875, 95806, 22322, 25012, 6834, 7012, 112844, 979, 350, 17749, 225225, 28570,
    994, 189742, 72899, 72699, 180165, 114919, 41254, 173735, 50971, 24536, 86174, 1961, 99398,
    226476, 221351, 134266, 120962, 225296, 89910, 11175, 70415, 115722, 33850, 3868, 130200,
    11385, 28270, 186034, 198106, 194627, 104325, 193402, 14802, 243940, 194437, 194672, 216807]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [95806, 63782, 193036, 220, 31218, 168365, 29574, 31214, 98124, 25172, 22463, 44968, 44590,
    180105, 87748, 59329, 24536, 189734, 170241, 194467, 158441, 22732, 68831, 60290, 50996,
    229269, 18495, 64186, 243704, 60825, 66719, 159790, 134266, 117821, 136875, 120029, 192431,
    11163, 99598, 82375, 29725, 67074, 211309, 10786, 198593, 71862, 245886, 260234, 186032,
    182601, 123331, 224824, 104325, 225991, 194560, 198457, 6537]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [31748, 126875, 220, 6834, 7012, 22419, 31214, 979, 44590, 44796, 44263, 17749, 59329, 68831,
    994, 72899, 72699, 92229, 41254, 176438, 25172, 28570, 50971, 24536, 189768, 51989, 99398,
    61448, 159790, 120962, 11047, 89910, 114546, 33850, 29850, 82375, 11385, 174089, 70424, 28270,
    67082, 10786, 186034, 194627, 123331, 194437, 194672, 28276, 216807]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22322, 95806, 63782, 126875, 107147, 168365, 6834, 29574, 44263, 98124, 31218, 112844, 31214,
    257, 22800, 17323, 22463, 28570, 44968, 193557, 180165, 225225, 350, 24536, 69058, 184254,
    87748, 194467, 147446, 59329, 22732, 50971, 50539, 189734, 50996, 229269, 117779, 9663,
    243704, 60825, 226476, 225214, 159790, 20048, 73597, 206870, 120029, 11163, 92432, 11385,
    174089, 28807, 198593, 194627, 191230, 153446, 194437, 230098, 216807, 194560, 198457]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [22280, 44143, 68771, 64930, 59135, 63748, 184556, 117529, 77907, 221326, 22602, 134063, 155,
    22682, 50429, 50354, 78312, 59303, 40504, 22732, 17183, 17074, 176251, 64010, 163653, 78666,
    193201, 22811, 6979, 22716, 201252, 163284, 45600, 73136, 40904, 197581, 40891, 50936, 17563,
    31986, 184592, 64036, 188770, 72715, 39853, 18051, 189707, 91538, 129270, 22527, 124948,
    39870, 158490, 50793, 172748, 169339, 17682, 184678, 86037, 994, 59643, 120818, 96092, 60093,
    187693, 8275, 18297, 73037, 73054, 229269, 120689, 81469, 61288, 1324, 18104, 112929, 184639,
    59455, 25536, 50905, 157214, 66148, 8062, 8195, 68809, 188653, 1250, 18378, 72929, 175009,
    184730, 184691, 50965, 17738, 18365, 97551, 179180, 162772, 17860, 184714, 59938, 28561, 7177,
    34484, 40620, 51267, 98167, 72446, 42593, 80834, 113391, 136087, 106545, 65112, 106720, 18431,
    114346, 64186, 229709, 86401, 119992, 108531, 227332, 19021, 184886, 155361, 81169, 60891,
    174314, 217124, 99429, 155343, 184902, 42477, 8566, 107732, 163713, 66191, 69266, 184741,
    91345, 125641, 183245, 170389, 156618, 187934, 8999, 121725, 61341, 218667, 18465, 66693,
    69410, 119551, 159445, 1521, 45653, 18543, 197976, 8789, 9737, 78921, 66357, 19686, 167767,
    98006, 154687, 134324, 46599, 86519, 146703, 109060, 45486, 91446, 42215, 8938, 151880,
    174682, 98954, 79953, 73372, 184805, 11060, 26662, 185024, 3224, 81256, 183304, 46241, 147002,
    32351, 44069, 74182, 61324, 184940, 227406, 180791, 73484, 64399, 71161, 173714, 185292,
    61392, 60447, 184947, 141360, 114462, 31708, 64457, 34765, 8603, 45543, 184793, 114372, 88058,
    77260, 81845, 212493, 113916, 92656, 65515, 176285, 96320, 84990, 189250, 20209, 3284, 108996,
    41494, 99054, 190102, 86763, 3884, 20278, 2476, 119377, 201906, 53102, 90080, 187902, 114207,
    185219, 11521, 185247, 31056, 211236, 127722, 194808, 99696, 185061, 20408, 65283, 12032,
    127923, 12055, 194260, 93079, 65612, 53480, 42446, 163702, 81560, 208796, 74197, 23484, 20027,
    20121, 185302, 26634, 9441, 11089, 26174, 246353, 30077, 134758, 185388, 53851, 200926, 29842,
    173082, 157328, 35058, 119904, 113881, 42714, 134792, 53977, 23525, 185183, 66591, 39123,
    2512, 61952, 87997, 218397, 92982, 185353, 185200, 187394, 201786, 185397, 114243, 147823,
    182459, 39204, 151580, 24745, 67046, 35626, 35892, 185049, 19519, 10569, 11643, 99744, 82087,
    10737, 40594, 127519, 93064, 35704, 68686, 141140, 84799, 61554, 200110, 60565, 9913, 46820,
    151169, 140494, 147780, 26734, 108990, 183576, 61935, 31055, 159832, 129699, 19453, 18810,
    206881, 100552, 87479, 134839, 185510, 160481, 74597, 243886, 185557, 248149, 202099, 118583,
    148023, 116085, 145773, 177008, 265639, 148085, 138785, 82892, 185573, 165204, 185589, 39371,
    165218, 179300, 162796, 88548, 142650, 106876, 157684, 248430, 110023, 83047, 178622, 91109,
    116283, 83057, 265582, 263415, 136009, 185718, 39428, 150623, 118033, 148207, 254949, 156371,
    185749, 62365, 74732, 110107, 83177, 122612, 41618, 150134, 185786, 69835, 185795, 192795,
    74778, 235959, 77655, 13272, 185836, 202292, 83373, 219552, 259687, 131062, 74942, 131077,
    251204, 47724, 235979, 253201, 13730, 113986, 131125, 20996, 257848, 209438, 214317, 159258,
    257515, 55819, 47970, 186019, 186032, 186074, 218847, 183090, 203380, 131416, 186090, 195967,
    262305, 231796, 186111, 5273, 157955, 36852, 186181, 75225, 143648, 197096, 186252, 123065,
    208011]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [236084, 108420, 110982, 253095, 131641, 216500, 249556, 223062, 232216, 165940, 257579, 186257,
    106187, 106192, 201830, 215880, 111056, 259211, 111086, 167582, 240621, 177527, 48402, 80247,
    186309, 21478, 162562, 230010, 120252, 144144, 5771, 198687, 221243, 262590, 198415, 230019,
    216545, 14541, 14550, 197172, 252107, 33006, 111204, 140844, 227325, 186371, 149547, 94254,
    14661, 113114, 151723, 104353, 230086, 132044, 186454, 231118, 191326, 186473, 5789, 62993,
    246054, 262350, 132148, 155592, 228610, 153575, 177821, 173353, 214667, 163221, 15000, 232936,
    15039, 6017, 230115, 230545, 101434, 41677, 132383, 229354, 94595, 15210, 15242, 155708,
    115097, 161602, 218332, 23783, 153729, 196341, 250120, 186544, 186586, 63251, 37656, 191483,
    263786, 186601, 202630, 189390, 75854, 153832, 241330, 75866, 153889, 246781, 186655, 262366,
    201601, 215464, 132782, 211072, 186698, 186713, 153965, 186739, 257330, 223291, 100697,
    128456, 186777, 244775, 198473, 186789, 230236, 191707, 128474, 111725, 15616, 57672, 15664,
    255245, 154224, 147253, 144803, 206781, 253602, 57784, 111795, 15849, 230936, 140060, 49644,
    162632, 163043, 15875, 135670, 186870, 180689, 77825, 241118, 133383, 186908, 30693, 231149,
    144929, 241501, 178097, 187630, 77857, 30726, 220591, 230987, 202824, 187001, 111974, 187013,
    23885, 39634, 235793, 253977, 95579, 85989, 178162, 174993, 40202, 197424, 39681, 187040,
    182158, 260462, 50063, 38403, 91478, 187255, 253985, 124692, 218568, 41963, 58989, 162254,
    234391, 124797, 16788, 136528, 238712, 90649]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [35, 6815, 50283, 22266, 33943, 63795, 33522, 39805, 167682, 310, 50339, 6939, 59294, 28507,
    6945, 17420, 31308, 44386, 70568, 22406, 439, 106, 167142, 365, 107655, 98124, 286, 255, 467,
    17255, 17141, 59329, 22363, 203128, 184572, 27945, 44540, 187740, 17533, 71021, 69006, 227389,
    223570, 95867, 44527, 44590, 17936, 81389, 31805, 189798, 170113, 40853, 17266, 66015, 68023,
    137751, 61275, 38623, 65329, 8013, 51281, 188752, 95979, 7630, 188663, 45070, 65875, 17664,
    119798, 51442, 24179, 17769, 59731, 80777, 119193, 1014, 24320, 108768, 87673, 42068, 8137,
    244916, 80872, 207403, 31514, 45119, 50876, 65174, 120734, 51297, 77139, 60839, 129861,
    127801, 45732, 1686, 31714, 155241, 140459, 90764, 134531, 61683, 147754, 183156, 218653,
    31034, 173176, 88130, 216333, 74163, 10810, 40451, 8259, 32076, 1056, 44919, 180203, 126902,
    125239, 60418, 162318, 108557, 187836, 100769, 46474, 137559, 65425, 51781, 18599, 188825,
    225640, 51613, 19273, 187437, 10915, 225620, 129908, 92596, 84709, 65254, 115522, 11046,
    193710, 2375, 242775, 187442, 10137, 226636, 26264, 20307, 42389, 10701, 141286, 115801,
    18236, 9049, 180247, 60408, 25990, 176690, 73750, 159790, 151826, 107756, 46617, 158988,
    46706, 138399, 86534, 9855, 179464, 187792, 190178, 41414, 10102, 187855, 43688, 10243,
    147697, 11347, 190312, 113928, 71322, 66638, 10786, 108205, 147855, 157598, 130498, 148046,
    165187, 249892, 4341, 142697, 55286, 244554, 4825, 177291, 13464, 221613, 4959, 159225,
    219639, 260234, 249063, 223103, 230504, 48440, 97076, 191207, 213767, 186358, 216589, 68925,
    230543, 94328, 188128, 112666, 220450, 163210, 252141, 248350, 211750, 189339, 198442, 230140,
    6108, 126296, 180418, 115076, 229220, 254695, 123841, 264096, 172131, 6662, 198689, 49388,
    199747, 227833, 197324, 199779, 233993, 264663, 262487, 223407, 133558, 58369, 243143, 206811,
    221044, 162216, 42290, 189078]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [63768, 6823, 24032, 59209, 158441, 64995, 167189, 59157, 77937, 142, 31218, 65814, 29574,
    41114, 102115, 59502, 188287, 168365, 188726, 141832, 178292, 25149, 119665, 17308, 44274,
    95957, 7765, 97852, 134207, 119844, 22564, 31214, 150480, 42038, 59856, 189836, 189779, 60246,
    124842, 25525, 26371, 91694, 42185, 138035, 141961, 17323, 118303, 50958, 44847, 91706,
    180105, 97976, 129418, 60785, 120926, 174609, 151945, 19772, 114506, 142307, 160430, 109362,
    195546, 162357, 19410, 4012, 44902, 34501, 64290, 59882, 71168, 125259, 138020, 193677,
    219163, 69466, 35032, 152128, 174702, 33829, 66496, 130079, 195577, 211309, 192693, 109805,
    151362, 157659, 231382, 91403, 205845, 192850, 216409, 256274, 188615, 202605, 196329, 188506,
    223228, 63175, 43270, 99175, 108646, 105090, 198292]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [44102, 24997, 97475, 187315, 118216, 167128, 6823, 25045, 7125, 67971, 158445, 64993, 50469,
    44201, 142, 29574, 50520, 167189, 41115, 40234, 31218, 63950, 50606, 22702, 60129, 114173,
    25149, 902, 34229, 184245, 126874, 164, 141798, 179841, 568, 180105, 8115, 51424, 40290,
    154666, 70967, 155773, 189933, 45378, 98301, 182414, 114506, 79648, 117858, 11223, 32379,
    25525, 41131, 68420, 86176, 44847, 23196, 25444, 119867, 23298, 101050, 210734, 38936, 61501,
    24648, 179243, 61079, 66916, 10093, 3239, 106431, 227278, 77105, 127963, 141119, 29767,
    265471, 247764, 4287, 192701, 109805, 157659, 222832, 205847, 216409, 114810, 155559, 161268,
    155583, 250987, 75590, 150745, 252736, 80608, 57716, 226334]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [44102, 72352, 24997, 97475, 118216, 25045, 6823, 50469, 63950, 65814, 188287, 22702, 41114,
    28451, 38530, 107147, 50411, 25149, 167189, 119665, 18006, 568, 164, 17308, 25525, 41346,
    64288, 51401, 25637, 43403, 17216, 26371, 91835, 23196, 118303, 50958, 68420, 69018, 923,
    100410, 25592, 59882, 97976, 91773, 189933, 61501, 45378, 32222, 51836, 78784, 35032, 98301,
    79648, 117858, 86715, 11223, 190156, 41218, 91706, 71168, 101050, 210734, 154664, 38936,
    151945, 34769, 121384, 26126, 114506, 35373, 52716, 33829, 70404, 105961, 3239, 121980,
    109362, 155882, 4151, 247764, 4287, 88476, 192693, 200285, 202158, 200304, 222832, 192850,
    216409, 114810, 256274, 161264, 226384, 212258, 216991, 191683, 155664]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [44102, 24997, 97475, 24032, 63833, 7131, 25045, 67971, 158445, 167128, 44201, 142, 167160,
    44274, 31218, 29574, 22420, 50520, 178292, 41115, 102115, 167816, 102048, 22702, 95957,
    119665, 135865, 17298, 59319, 114173, 188240, 180105, 189779, 45378, 44847, 91706, 8115,
    11223, 77937, 68422, 7765, 141798, 136585, 61501, 193673, 106625, 188566, 193242, 79648,
    66916, 142305, 162357, 11689, 32379, 31214, 118303, 41131, 46390, 44902, 7262, 193431, 128602,
    89877, 19114, 115220, 106032, 195488, 167947, 152128, 61079, 196935, 224430, 10093, 105961,
    106431, 109133, 109362, 26230, 211309, 74149, 77445, 46375, 265471, 4287, 192701, 157659,
    122754, 205845, 188445, 265016, 157896, 161264, 118929, 150745, 252736, 223228, 132463,
    215915, 218877, 161719, 80608, 83696, 198292]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [44102, 43, 33943, 187306, 6815, 22266, 33536, 6823, 118216, 97475, 44114, 24997, 187319, 25045,
    167692, 167189, 136249, 145452, 22702, 167183, 127126, 40234, 50477, 126874, 67971, 59364,
    167128, 22789, 29383, 59381, 124851, 44190, 28507, 6945, 241, 7125, 104, 902, 69006, 114173,
    60290, 179841, 749, 169395, 67992, 17266, 41115, 25578, 72961, 51424, 142, 59258, 81389,
    44527, 50606, 568, 44582, 96031, 80763, 140317, 102048, 107147, 25525, 137819, 34349, 141798,
    95911, 141262, 65875, 28705, 187350, 34544, 8115, 61275, 69395, 118692, 44808, 137751, 155773,
    96100, 164, 24308, 68412, 68420, 41346, 119798, 189798, 192327, 108604, 108557, 45864, 46292,
    41131, 8259, 31514, 28611, 19584, 188663, 23196, 25444, 178341, 45268, 17769, 85686, 125239,
    73750, 175927, 60462, 142357, 45927, 26047, 19273, 9878, 33787, 174537, 115522, 96307, 73885,
    3239, 11277, 20258, 115613, 88000, 77105, 54251, 46375, 213073, 52398, 28074, 86176, 45119,
    1302, 41239, 91716, 42068, 125185, 76951, 162318, 159021, 23298, 213227, 38936, 31714, 78932,
    46706, 23084, 179243, 61079, 155346, 179464, 182414, 53668, 61683, 47443, 142368, 11846,
    11223, 20185, 121970, 159125, 92841, 92854, 227278, 10243, 188879, 127963, 121675, 23614,
    208840, 145743, 195598, 47257, 77480, 32379, 141119, 29767, 10823, 4391, 203638, 13319,
    187466, 177291, 93511, 205847, 204505, 36788, 216409, 114810, 106591, 207843, 189000, 204833,
    104281, 131871, 132066, 257294, 188262, 111323, 56892, 57004, 98078, 14977, 6069, 123717,
    208268, 196378, 208451, 197292, 27742, 205223, 80608, 15732, 57716, 15824, 262487, 231175]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [16873, 33522, 63795, 39805, 282, 59294, 25149, 22420, 158445, 44148, 63950, 187723, 188752,
    38530, 50520, 1180, 50339, 24040, 46390, 34229, 51297, 170113, 24179, 60915, 188825, 242775,
    17420, 184572, 119193, 50866, 108768, 84636, 141202, 203128, 51442, 97976, 193451, 41268,
    10915, 187792, 114506, 164780, 36143, 231194, 222832, 80562, 252736, 166308, 15693, 83696,
    133558, 175547]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [16805, 16873, 33522, 74, 39805, 158445, 25149, 22420, 23980, 63950, 22578, 187721, 68784, 1180,
    38530, 50520, 79744, 59503, 167142, 24040, 183025, 7262, 51442, 97976, 73088, 89673, 102080,
    78216, 18193, 50866, 84636, 34501, 42546, 19126, 9359, 109388, 109529, 169147, 231194, 222832,
    219905, 15693]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [16805, 16873, 74, 63795, 59503, 25149, 63950, 22578, 212463, 23980, 1180, 38530, 44148, 31308,
    119193, 97976, 73088, 35045, 28907, 184572, 78216, 18193, 18904, 38615, 50866, 203132, 34501,
    193451, 24179, 164390, 42546, 84858, 9359, 3838, 109388, 112438, 109529, 115803, 169147,
    231194, 219905, 156534, 182888]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [16873, 33522, 63795, 74, 39805, 23980, 44201, 22420, 158445, 44148, 22578, 187721, 59503,
    68784, 188752, 6939, 50520, 79744, 24040, 46390, 203132, 188825, 17420, 31218, 184572, 173946,
    65329, 7262, 84636, 50997, 128748, 40918, 51442, 42546, 19126, 147726, 46767, 164780, 36143,
    231194, 157938, 166308, 15693]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [44102, 43, 33943, 6815, 118216, 63795, 6823, 24997, 30855, 25045, 145452, 167682, 44148,
    167189, 7148, 17048, 59294, 63950, 50469, 22789, 241, 282, 28037, 25149, 28507, 6945, 16903,
    59258, 6939, 126874, 31308, 38530, 50339, 78272, 28907, 34229, 41346, 44527, 69006, 104,
    25525, 50606, 97976, 902, 60290, 51297, 44808, 25633, 102048, 107147, 18193, 141262, 65875,
    187372, 119798, 184245, 60098, 51401, 188752, 119193, 61275, 72819, 568, 44582, 95911, 203128,
    187328, 749, 137751, 38623, 608, 210799, 8137, 64288, 24179, 8115, 80777, 68420, 32076, 34349,
    179841, 189798, 17769, 95979, 45119, 69018, 50876, 23196, 141202, 9682, 129861, 189933, 45732,
    80872, 78784, 10915, 3735, 3771, 121970, 76997, 60039, 7646, 1180, 34501, 85686, 60839,
    162318, 138325, 112863, 38936, 151945, 61003, 138077, 26047, 201898, 52160, 127474, 34769,
    18599, 35032, 187437, 98301, 179464, 20097, 46841, 114506, 79648, 147754, 117858, 46939,
    73885, 187442, 10137, 11223, 105961, 35045, 159125, 67021, 3838, 9490, 35550, 10243, 77105,
    213073, 115801, 40451, 1056, 118460, 41380, 18495, 115340, 76951, 180247, 119867, 60418,
    25990, 91929, 129574, 127801, 23298, 101050, 31714, 179492, 19822, 32222, 79595, 84858,
    173044, 179243, 51622, 9825, 179362, 9359, 26106, 26126, 46773, 69284, 88073, 174537, 78082,
    61683, 98792, 26703, 10093, 33829, 3239, 226636, 106431, 11277, 125701, 92854, 26778, 117894,
    122153, 188879, 47635, 88256, 127963, 35670, 112438, 108205, 47257, 125863, 141119, 4151,
    130498, 118571, 64653, 148042, 252278, 251041, 4287, 88476, 245611, 249892, 200285, 152361,
    202158, 4341, 36143, 127021, 177291, 222469, 5055, 211355, 258281, 119607, 199286, 239911,
    216409, 238452, 114810, 178725, 199325, 13894, 13933, 155559, 161268, 230504, 48440, 155583,
    226384, 213767, 230911, 131971, 188128, 149606, 27518, 132066, 151058, 14827, 56800, 94387,
    75590, 56892, 80562, 14977, 189343, 154924, 212258, 180418, 49152, 250266, 191691, 212730,
    233777, 197308, 199779, 233993, 57716, 264663, 262487, 58091, 221044]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [16805, 22266, 22702, 50283, 97475, 65814, 71021, 17308, 212463, 18006, 28451, 17216, 102115,
    17266, 155688, 193451, 50411, 31214, 17420, 127429, 25596, 51281, 188287, 41218, 91835, 95867,
    180203, 59882, 142097, 51836, 155241, 26371, 100410, 42068, 19004, 2055, 71168, 154664, 47306,
    188825, 121384, 9855, 84709, 90764, 134529, 92841, 216323, 190156, 74163, 13464, 56156,
    211816, 115076, 63472]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [16805, 16873, 22266, 44114, 97475, 22702, 40234, 136249, 137394, 187319, 29383, 135892, 59381,
    69032, 31414, 212463, 120540, 17216, 193451, 73088, 59503, 28611, 100410, 155688, 44190,
    68412, 1093, 19584, 91835, 81389, 41131, 24308, 86176, 91716, 29485, 42068, 118692, 28705,
    73750, 19004, 159021, 107257, 121384, 86534, 115522, 147916, 73950, 196892, 92841, 109529,
    29767, 4391, 203638, 231194, 264221, 197112, 6069, 16142, 182888, 80643, 189078]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [16805, 16873, 95801, 22329, 16821, 29213, 393, 189642, 50283, 187319, 120540, 136249, 29383,
    31414, 69032, 17216, 188287, 22654, 212463, 50411, 17420, 17005, 78597, 155688, 59381, 17308,
    59136, 68412, 1093, 91835, 7652, 18006, 102115, 41218, 80717, 91716, 69059, 118692, 25596,
    28705, 65386, 129828, 140338, 25763, 217375, 121384, 107061, 42261, 109529, 142065, 203638,
    13464, 211816, 197324, 63472, 189583, 160200, 16142, 58157]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [44114, 187306, 22266, 33522, 187315, 50283, 22702, 97475, 136249, 31414, 59381, 17308, 40234,
    71021, 39805, 167142, 29383, 167183, 7125, 44549, 8013, 51424, 17420, 28611, 100410, 155688,
    187350, 193451, 184572, 19584, 25444, 81389, 60915, 115522, 242775, 41131, 86176, 1093, 91716,
    42068, 118692, 155773, 170113, 107257, 47306, 196921, 188825, 121384, 86534, 51878, 225620,
    61079, 84709, 193710, 227278, 29767, 4391, 203638, 13464, 205847, 160160, 216589, 188262,
    98078, 6069, 144796, 189078]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [44102, 43, 6815, 22266, 16873, 97475, 118216, 63795, 33522, 24997, 39805, 24040, 167692, 25045,
    7125, 41115, 29574, 64993, 22420, 6939, 6945, 50520, 40234, 135865, 44201, 17420, 22702,
    167160, 44274, 158445, 167128, 31218, 102080, 187315, 27945, 67971, 241, 286, 167142, 114173,
    142, 98124, 141798, 104, 102048, 31214, 73109, 179841, 51424, 28507, 178341, 223570, 44590,
    203128, 180105, 189779, 149983, 128748, 188752, 68129, 8115, 251630, 65329, 8137, 51297,
    59258, 29383, 61275, 24308, 137832, 90689, 119798, 51442, 11223, 124851, 184572, 167816, 8259,
    46390, 19584, 91796, 87673, 45070, 44847, 7430, 44746, 129861, 188829, 11046, 240360, 242775,
    164780, 2397, 74149, 68422, 31514, 45119, 28611, 45242, 108768, 45145, 188663, 25444, 7262,
    125213, 204042, 125239, 60408, 162318, 175927, 108557, 45732, 154666, 45378, 188674, 106625,
    167947, 79648, 2341, 147754, 66916, 187955, 154737, 10102, 203458, 32379, 28074, 41131, 86176,
    125435, 115340, 25986, 73750, 159021, 23298, 108604, 210726, 1755, 31714, 121292, 46706,
    86534, 19273, 51878, 225620, 61079, 142289, 187792, 41414, 11844, 10093, 213042, 105961,
    106431, 26230, 92841, 227278, 10243, 147697, 28265, 121675, 141126, 46375, 52398, 130498,
    243312, 265471, 4287, 192701, 210947, 262532, 157659, 152729, 122754, 159225, 205847, 260234,
    188585, 188445, 265016, 114810, 155559, 161264, 230504, 48442, 81131, 189002, 111323, 150745,
    104522, 194574, 14977, 252736, 132463, 238443, 166308, 208268, 196364, 49388, 144796, 80608,
    15693, 233993, 57716, 146199, 83696, 135654, 85972, 251581, 105280, 250347, 27773, 220530,
    252940, 175547, 162880]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [33943, 63833, 16880, 467, 59294, 68373, 70568, 76916, 137819, 189091, 66015, 95867, 25578,
    77937, 95957, 84636, 44527, 44540, 189800, 61683, 118303, 7765, 1056, 50997, 72965, 8427,
    214461, 193673, 193242, 3239, 10701, 120489, 44902, 17769, 121781, 120926, 60839, 172877,
    41268, 51613, 188566, 152128, 46767, 193710, 32534, 82322, 150071, 150953, 54417, 142305,
    157346, 3606, 211309, 23590, 13464, 210294, 157896, 191205, 163210, 252141, 211750, 230140,
    223228, 104674, 87035, 199779, 264663, 262487, 198292]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [33536, 44114, 23980, 50477, 167183, 16880, 59381, 126874, 156590, 68373, 189091, 189844,
    145452, 22578, 173946, 137819, 67992, 59364, 902, 60290, 76916, 44527, 65875, 169395, 140317,
    120489, 68784, 91716, 91855, 84636, 50997, 25578, 8427, 47443, 3239, 168064, 47257, 167189,
    25525, 44919, 23196, 68432, 17769, 214461, 125185, 121781, 76951, 121857, 24648, 198211,
    84568, 188566, 46767, 179464, 182414, 73885, 36788, 157938, 191205, 111310, 98078, 100366,
    133032, 205223, 232632, 144839, 223407, 192178]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [33943, 33536, 44114, 6823, 50477, 167183, 22789, 59381, 467, 44148, 59294, 126874, 50339,
    189798, 169395, 59364, 44527, 25578, 44808, 61683, 31308, 902, 91716, 50997, 65875, 45442,
    47443, 3239, 167189, 25525, 23196, 137819, 84636, 568, 17769, 214461, 125185, 76951, 60839,
    101050, 24648, 41268, 51613, 187437, 10915, 179464, 182414, 193710, 11881, 47257, 115801,
    185544, 13464, 222832, 216761, 216409, 106591, 98078, 174855, 133032, 205223, 262487]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [95806, 44114, 23980, 16880, 50469, 126874, 126889, 72664, 68373, 31290, 168397, 371, 189091,
    173946, 76916, 84636, 25578, 7765, 87421, 50997, 85677, 117605, 101001, 120489, 68784, 902,
    149931, 108792, 77932, 8427, 73885, 3239, 168064, 68432, 72965, 29786, 214461, 121781, 120926,
    180545, 195456, 206435, 121857, 84568, 188566, 152128, 187433, 46767, 193242, 61698, 3090,
    150071, 54417, 81976, 96806, 157346, 211309, 13464, 210294, 157938, 232632, 198292, 196825]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [6823, 50283, 59135, 72352, 39829, 117529, 77917, 22564, 33971, 65814, 241, 167189, 43403,
    28451, 59258, 50339, 134063, 50411, 42326, 31214, 17420, 31308, 50354, 78312, 17308, 6945,
    50369, 78272, 282, 59136, 22444, 25198, 7148, 6979, 310, 63950, 331, 107655, 17141, 41114,
    187740, 38623, 32076, 193586, 95867, 146658, 7284, 24555, 50751, 119819, 179939, 86473, 39870,
    69006, 124882, 124948, 44590, 25592, 17738, 31805, 60290, 50965, 120860, 18378, 194707, 18236,
    69018, 192245, 18081, 195331, 211152, 26371, 22922, 120746, 108833, 8157, 44656, 44683, 50958,
    40451, 25301, 59856, 51357, 43513, 90703, 51297, 137751, 59882, 170113, 69147, 994, 45119,
    7646, 108782, 8137, 17407, 96092, 60246, 97925, 25637, 17936, 8087, 119193, 50876, 34501,
    18297, 97974, 184730, 96100, 129418, 40961, 70327, 120734, 59731, 7803, 41218, 79890, 164383,
    213159, 53567, 19204, 24657, 32472, 120818, 121725, 9049, 114319, 129489, 115340, 109215,
    138009, 8789, 1669, 2142, 92047, 92048, 78921, 214784, 1686, 46474, 24618, 19700, 80872, 2321,
    51836, 8936, 179519, 145660, 35032, 184833, 18988, 119551, 160391, 176690, 192304, 134467,
    113205, 188802, 46462, 121882, 154664, 112863, 217124, 174613, 151945, 60973, 154673, 129902,
    142272, 23359, 2304, 106720, 121393, 125641, 107061, 196894, 175969, 195077, 180916, 24478,
    87477, 67082, 35670, 82116, 60039, 43603, 162318, 60447, 43654, 38936, 99421, 24388, 183674,
    192383, 45927, 179464, 90931, 52197, 198886, 192531, 147922, 197613, 134529, 35373, 52716,
    120073, 102802, 86715, 11152, 70404, 93256, 88101, 79026, 125701, 26209, 67021, 141961,
    170593, 66496, 3471, 198758, 164861, 53189, 60631, 61198, 122083, 122109, 198844, 85753,
    99510, 122130, 138274, 216323, 125833, 190156, 47215, 213069, 2613, 78376, 4071, 232872,
    86814, 68686, 141286, 93121, 96955, 119969, 80785, 112399, 24210, 141360, 114462, 122285,
    42593, 138081, 114372, 187437, 9351, 9366, 19999, 114488, 117820, 198822, 78052, 86644,
    117834, 88073, 230409, 89896, 147916, 114506, 11062, 102400, 98792, 213169, 193710, 35442,
    84990, 114564, 33829, 69575, 43673, 3771, 46241, 92809, 23512, 10201, 43688, 176744, 3431,
    66228, 98219, 31034, 109030, 125733, 115634, 39147, 173163, 43754, 97688, 145607, 185214,
    99685, 125822, 254769, 24766, 35164, 130113, 19485, 260802, 108145, 102609, 113061, 138249,
    53371, 10701, 190231, 43556, 62042, 38701, 32367, 115801, 102735, 10915, 179877, 138173,
    61693, 11089, 32541, 2375, 26778, 147697, 190312, 42389, 198927, 10520, 10542, 121079, 99726,
    80800, 108205, 185434, 246381, 30250, 54597, 187971, 54641, 220869, 103157, 188005, 198943,
    261645, 198950, 184533, 4151, 177000, 116039, 140530, 165153, 138680, 158608, 190438, 199029,
    155516, 152329, 247764, 199052, 178575, 151310, 250797, 249892, 202158, 4341, 154825, 88494,
    228851, 188051, 199071, 142613, 169131, 82944, 199135, 71878, 130790, 231382, 31116, 136994,
    27171, 68212, 71908, 118041, 199162, 195100, 250482, 20672, 13148, 207723, 222783, 190703,
    199177, 215142, 74787, 199184, 83291, 110223, 138883, 122693, 138906, 219547, 248859, 222151,
    232428, 13464, 209688, 222469, 23690, 4959, 169192, 13543, 20865, 199225, 116496, 249038,
    199237, 113986, 152914, 247858, 116595, 116623, 192850, 190936, 181425, 195922, 80176, 55845,
    202417, 216409, 217860, 238452, 110672, 106591, 239934, 231796, 256274, 214699, 199325, 13894,
    195968, 143506, 188458]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [158727, 258254, 48255, 56075, 186183, 175656, 178764, 186207, 160961, 56156, 36979, 199349,
    186242, 123065, 68726, 110982, 216491, 37139, 259620, 14303, 238471, 176339, 256411, 224743,
    169838, 223103, 30502, 56543, 5662, 94137, 221247, 48629, 204827, 230019, 226384, 80318,
    56673, 186371, 62806, 199456, 202551, 199484, 94387, 199535, 230115, 199541, 199555, 246750,
    41682, 123644, 144382, 199583, 43239, 215915, 161606, 68936, 63175, 98890, 99298, 104820,
    57254, 63251, 107896, 186601, 189373, 29086, 189677, 199664, 241330, 21603, 225549, 186632,
    215441, 205111, 201117, 195030, 227081, 186735, 144664, 153965, 189438, 127272, 37745, 63360,
    105021, 197465, 106310, 226065, 98647, 193023, 100697, 120316, 198473, 226413, 63436, 67702,
    197324, 218077, 206781, 160179, 30679, 199779, 199797, 137309, 148832, 200552, 133274, 159337,
    57857, 135670, 180689, 144911, 241118, 149730, 144933, 218168, 199861, 33364, 77857, 262820,
    137390, 159069, 95454, 111974, 199939, 112023, 89240, 38061, 58369, 199990, 16475, 95620,
    232001, 63600, 124447, 230340, 238265, 154448, 205459, 200057, 255301, 58706, 202903, 133872,
    232225, 76715, 38403, 89523, 124652, 145389, 158894, 146768, 41941, 84269, 264437, 126754,
    196825, 159990, 59070]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [27928, 63768, 16829, 95801, 39821, 33943, 22266, 22395, 63832, 33557, 116, 28907, 40274, 24049,
    65835, 50324, 76873, 16903, 38530, 142, 40423, 188287, 7012, 17005, 59502, 17060, 30925, 365,
    31221, 22745, 127420, 78320, 17074, 78666, 31912, 68372, 149, 78725, 22363, 34038, 17323,
    124842, 59280, 180759, 22752, 50656, 7471, 118230, 108793, 7270, 63899, 175263, 102049, 923,
    179180, 70949, 140284, 34051, 155726, 50905, 42185, 66033, 72899, 17460, 589, 22964, 227389,
    72417, 65029, 42365, 60059, 1120, 96411, 34211, 102115, 18258, 179128, 180203, 189184, 155444,
    175855, 140288, 182995, 108591, 64159, 8318, 91773, 22944, 31359, 81469, 45056, 86174, 87428,
    31886, 51379, 8041, 78782, 200848, 229266, 126836, 73253, 248254, 189218, 86381, 9739, 44363,
    95957, 42378, 983, 43497, 196909, 776, 66074, 167292, 24179, 73090, 207017, 59962, 65386,
    9012, 184924, 18495, 237595, 73155, 34646, 61448, 2888, 23314, 45719, 98018, 52514, 23409,
    32156, 173044, 32237, 220609, 140470, 32664, 220815, 243726, 54530, 28075, 96003, 44902, 7652,
    118460, 192297, 114256, 71145, 71168, 105932, 25668, 219164, 188825, 207201, 87767, 9855,
    200937, 66418, 46114, 93166, 19946, 65254, 53653, 102753, 9995, 89910, 71535, 109366, 182447,
    54032, 70424, 73655, 18713, 54190, 228192, 79519, 155882, 28270, 108190, 79476, 77437, 99075,
    88307, 7980, 18336, 64186, 170241, 60408, 46411, 1948, 203696, 10876, 28760, 194060, 51554,
    9715, 42586, 189856, 108623, 19772, 149891, 134693, 174506, 232246, 194740, 81805, 20099,
    224436, 87867, 84729, 174554, 120033, 106710, 10033, 96593, 192431, 159598, 150380, 26735,
    134576, 142307, 121441, 89997, 53881, 127492, 68161, 155891, 105984, 208829, 61900, 52326,
    54067, 130084, 137925, 112559, 194797, 150588, 86779, 35894, 19519, 71682, 71723, 88320,
    71732, 130359, 190352, 231320, 86823, 157557, 181070, 188364, 103292, 254836, 74664, 165172,
    210158, 193126, 200285, 62341, 4458, 190537, 55311, 138844, 209212, 248787, 244132, 130909,
    122770, 62477, 31608, 260921, 256271, 110388, 140705, 219639, 147427, 194182, 201027, 36778,
    253438, 215235, 146892, 56010, 5324, 255741, 111007, 241264, 69982, 123544, 101883, 206650,
    257456, 14802, 139567, 193408, 191427, 225499, 216217, 233666, 94869, 15428, 214630, 126535,
    70162, 43330, 205151, 262893, 15744, 189583, 76163, 175092, 241001, 234317, 199929, 50009,
    27853, 201673, 189524, 149138, 58840, 221061, 89644, 23938, 222118, 42290]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [31748, 63805, 70303, 167106, 80674, 42038, 126875, 158450, 97826, 24032, 59458, 28501, 22406,
    44190, 120590, 237576, 220, 44263, 59228, 50461, 43432, 70704, 234473, 8400, 50493, 87414,
    17391, 31703, 46692, 225640, 102996, 25172, 45601, 101975, 41130, 107673, 81429, 38893, 42401,
    24324, 34324, 118307, 170107, 156753, 65446, 193686, 248385, 38680, 26816, 19540, 65015,
    60749, 174484, 18314, 1014, 7170, 38588, 25893, 45189, 112368, 65174, 8169, 141887, 173715,
    170212, 179796, 155365, 192506, 73531, 200179, 39028, 187932, 184816, 20067, 86703, 54454,
    3838, 11457, 53202, 118355, 35723, 39306, 233393, 208032, 131736, 195263, 246828, 111772,
    83975, 76675, 172685]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [6801, 106, 22578, 44224, 29349, 17039, 59458, 25149, 59331, 120522, 28507, 44386, 17255, 59353,
    7118, 120532, 50461, 18904, 112845, 120586, 189634, 65015, 101975, 41346, 29394, 27945, 70315,
    439, 50493, 66015, 59536, 203128, 51267, 189798, 214379, 46692, 102996, 6939, 467, 78208,
    60749, 81429, 17591, 24320, 65875, 43943, 157214, 71081, 8739, 121190, 81169, 197976, 19686,
    18599, 39028, 225640, 86703, 196874, 25127, 45145, 69059, 18006, 51071, 118251, 17696, 17769,
    29596, 80777, 201130, 40020, 108531, 163702, 190044, 170212, 101050, 2169, 115221, 60952,
    200179, 187932, 30025, 46773, 190164, 46841, 26662, 96798, 137644, 41546, 115765, 39306,
    254669, 12282, 244060, 185528, 171188, 231852, 232089, 85355, 13572, 211369, 190901, 55774,
    65679, 213767, 114898, 210531, 244218, 154105, 15602]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [31748, 70303, 44238, 167106, 29349, 126875, 24032, 100714, 158450, 17039, 120522, 59458, 28507,
    120586, 44263, 22578, 44386, 112845, 7716, 25172, 149855, 189634, 50461, 189798, 439, 17255,
    42401, 41346, 59536, 214379, 46692, 220, 196874, 467, 50493, 59353, 101975, 41130, 18904,
    174484, 34543, 40994, 45189, 8400, 60146, 197976, 172876, 31703, 65446, 248385, 129959,
    102996, 6939, 65015, 7170, 1105, 81429, 45100, 69059, 65174, 117571, 170212, 155365, 2169,
    72489, 115221, 193686, 200179, 39028, 187932, 61630, 20067, 190164, 183281, 26662, 86703,
    54454, 137644, 10431, 134803, 39306, 139327, 131736, 120258, 227796, 99175, 83975, 21902,
    172685]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [31748, 63805, 167106, 42038, 24040, 28507, 59329, 96141, 22406, 220, 43432, 65044, 120590,
    189798, 439, 107673, 91446, 141379, 6939, 25172, 34543, 45189, 201253, 101688, 163702, 31703,
    65446, 46694, 29471, 118303, 66015, 174480, 24324, 34324, 119665, 72487, 115221, 225640, 9428,
    73734, 467, 31333, 1014, 7170, 45100, 65174, 141887, 121190, 2294, 73531, 34678, 141893,
    187932, 113225, 96646, 96798, 11457, 136362, 35209, 185073, 118355, 39306, 190907, 260234,
    13813, 81086, 55774, 233393, 80202, 131736, 240628, 213767, 210531, 57329, 195157, 132985,
    191741, 133150, 111772, 63642, 187146, 38323]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [6801, 24997, 16821, 44143, 25045, 95801, 30855, 39821, 33943, 104, 30925, 28907, 126792, 38530,
    28175, 120532, 28507, 16903, 188287, 17060, 25149, 44224, 29370, 64010, 221326, 107147, 6967,
    189634, 50324, 59303, 212463, 42006, 17074, 17048, 40853, 17005, 25091, 184556, 6939, 70315,
    17255, 193201, 167682, 18006, 91835, 7096, 50469, 18904, 29394, 63899, 41346, 1056, 81362,
    91538, 112845, 69111, 22363, 43450, 7471, 25536, 107592, 24179, 134121, 95979, 69059, 129270,
    72819, 97913, 203128, 29687, 78341, 29596, 8642, 44386, 184695, 81429, 7652, 568, 102115,
    180203, 8062, 42365, 17769, 138327, 45715, 68809, 1250, 50705, 34484, 193570, 65875, 51267,
    189798, 80777, 18431, 18465, 9739, 52160, 18599, 173044, 184581, 160021, 69395, 51071, 87428,
    25938, 129396, 73054, 65386, 77139, 189218, 91900, 129574, 140338, 189933, 115221, 92072,
    137559, 214379, 78784, 185247, 217457, 228192, 35654, 229466, 59294, 76997, 17624, 135982,
    227406, 1521, 108531, 129828, 81169, 2090, 129863, 77221, 101050, 51554, 142097, 100773,
    92165, 105932, 107732, 69266, 39011, 91345, 219189, 200179, 19280, 46773, 176401, 182304,
    71465, 112491, 11277, 96716, 10243, 185219, 100530, 200239, 113949, 134839, 194260, 109529,
    80717, 91862, 86174, 18495, 136567, 19004, 45653, 2055, 2099, 45732, 138379, 45486, 121384,
    25821, 61554, 222175, 47331, 9900, 190164, 81805, 73418, 77286, 20097, 46841, 183281, 26662,
    115409, 96593, 70909, 187442, 134576, 105961, 189260, 35045, 145597, 3838, 119904, 214440,
    155891, 218630, 2476, 43729, 137644, 125751, 10385, 96907, 185397, 125799, 39204, 151580,
    200248, 12007, 182479, 251636, 35892, 23137, 18810, 121612, 182494, 222178, 12282, 244060,
    130472, 185528, 242392, 202099, 148042, 74664, 88476, 200285, 109811, 219344, 165204, 69797,
    20646, 207228, 83177, 69835, 230878, 202292, 127021, 156408, 13572, 106919, 176311, 190901,
    214317, 240262, 145961, 231957, 229421, 216122, 178725, 216084, 36852, 200412, 236084, 72050,
    200416, 230504, 186323, 213767, 235073, 200489, 49134, 15242, 153756, 15313, 113577, 43270,
    139596, 189390, 243614, 195310, 72276, 200528, 216991, 191691, 253952, 197308, 63472, 189583,
    161856, 262487, 58091, 126598, 199929, 166806, 200581, 161977, 200614, 39681, 63625, 250741,
    38323, 221044, 124797]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [77901, 63832, 176251, 59502, 149, 220, 439, 17039, 59179, 59353, 31221, 7765, 22752, 140284,
    44363, 68372, 95959, 31912, 34136, 18072, 118230, 24236, 119665, 179128, 70979, 24049, 102049,
    45600, 23155, 59643, 150480, 50905, 43943, 43818, 776, 17696, 8739, 188825, 137925, 124842,
    78208, 64072, 19573, 96411, 24320, 983, 34211, 140288, 22964, 189184, 101688, 71239, 60408,
    200710, 28760, 28922, 112875, 19772, 98018, 65254, 222675, 113477, 17323, 189715, 1120, 923,
    45145, 227389, 60146, 73090, 73253, 136328, 170241, 1501, 118707, 187836, 23364, 129463,
    155138, 127607, 18629, 46692, 187934, 142146, 66418, 30025, 113917, 3076, 120033, 106710,
    142307, 109362, 187394, 125785, 182457, 19519, 239716, 127923, 71329, 122205, 53450, 77437,
    10786, 114614, 210158, 13208, 122770, 93478, 147427, 193522, 216523, 241264, 48470, 48703,
    14861, 233666, 201601, 226903, 76134, 211128, 98108, 239152]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 16805, 77901, 118216, 22329, 22280, 168888, 29213, 22811, 127126, 126874, 31221, 225585,
    68420, 59643, 34136, 201856, 17183, 91717, 50793, 193219, 43943, 41152, 137925, 95873, 45600,
    45252, 29485, 95911, 28012, 41380, 200710, 129463, 222675, 188879, 142065, 22654, 78216,
    18193, 45145, 64036, 18258, 118460, 218667, 1501, 71239, 80834, 182271, 187934, 226636, 42261,
    23110, 130065, 159832, 187394, 125785, 20408, 134630, 239716, 127923, 203638, 157742, 55459,
    123096, 163635, 216523, 230545, 235485, 75854, 201601, 160200, 200645, 16455, 222336]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 16805, 77901, 118216, 22329, 63832, 76873, 149855, 29213, 168888, 22811, 44363, 7765,
    140284, 59353, 68420, 22752, 22654, 31221, 225585, 24236, 17183, 23155, 19573, 50905, 201856,
    43943, 43818, 41152, 17696, 137925, 124842, 95873, 45600, 64072, 45033, 29485, 34136, 95911,
    8739, 200710, 23364, 129463, 222675, 113477, 54240, 24049, 78216, 45252, 983, 227389, 40003,
    1501, 71239, 118707, 28760, 187836, 151857, 19772, 155138, 127607, 99258, 109362, 122004,
    125785, 134630, 239716, 122201, 55459, 185868, 233441, 123096, 163635, 193522, 216523, 235485,
    239152]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [63795, 118216, 22280, 64930, 59502, 155, 22811, 44363, 38548, 176251, 27945, 439, 124842,
    68420, 486, 24236, 201252, 59209, 96411, 91717, 119798, 41152, 40504, 17183, 17323, 45600,
    23155, 59643, 50793, 201856, 95911, 60093, 8999, 34769, 188825, 137925, 28037, 18193, 19573,
    1120, 983, 42068, 150480, 50905, 18258, 189184, 118460, 64399, 28760, 187836, 80834, 73230,
    86519, 225640, 65254, 130065, 113477, 12032, 142065, 902, 81469, 97551, 101688, 184902, 61003,
    98018, 81530, 141893, 187932, 9825, 66418, 84709, 3735, 113916, 3076, 3239, 226636, 109362,
    117894, 71583, 187394, 20408, 19519, 11643, 137937, 127923, 10786, 192693, 157742, 55459,
    114810, 143687, 163635, 193522, 216523, 161264, 48440, 131971, 14861, 230545, 201601, 233993,
    160200, 211128, 222350, 91478]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16, 6801, 77901, 25045, 16821, 95801, 39821, 63832, 65783, 76873, 29370, 31221, 149855, 29349,
    42006, 120532, 78725, 38530, 25149, 188287, 184556, 59502, 28507, 212463, 17039, 24049, 17005,
    17074, 25127, 127420, 220, 25091, 124842, 120522, 78320, 44386, 44363, 22745, 59353, 31912,
    180759, 65015, 50324, 467, 6939, 17323, 72907, 22752, 50705, 203128, 162938, 8400, 102049,
    78208, 23155, 34211, 29394, 140284, 175263, 51267, 18904, 60322, 118230, 155726, 112845, 776,
    43534, 17975, 1120, 69059, 41346, 44574, 50919, 65875, 196909, 167292, 70979, 923, 18006,
    150480, 102115, 22964, 227389, 78341, 60162, 59280, 95959, 64072, 7471, 45242, 140288, 102108,
    34136, 43943, 189798, 24179, 17696, 17769, 127607, 189715, 84619, 45056, 7652, 86174, 18072,
    97913, 118251, 117571, 8318, 73253, 189218, 135982, 8739, 214379, 129463, 121384, 219189,
    173044, 113917, 183167, 109308, 113477, 243726, 54240, 19573, 80717, 18314, 96001, 81429,
    31359, 17591, 96409, 45145, 43497, 129396, 65386, 136328, 18495, 40020, 136567, 60406, 203696,
    28760, 170212, 28922, 81169, 101050, 9739, 100773, 137559, 19686, 105932, 25668, 140433,
    98018, 8603, 200179, 39028, 183281, 134556, 86703, 160443, 11284, 121441, 96762, 73958,
    109362, 137925, 115765, 109529, 60749, 28075, 44902, 91862, 17624, 1056, 91835, 983, 73090,
    135959, 184463, 118460, 1521, 19004, 118707, 200710, 140338, 73155, 2888, 51554, 23314,
    115221, 142097, 19772, 138379, 45486, 78784, 81546, 79595, 155138, 32156, 207201, 46692,
    208813, 26662, 184283, 3076, 84729, 88083, 174554, 106710, 115409, 26181, 26735, 70909,
    142307, 96716, 52820, 159125, 68161, 42714, 105984, 10305, 208829, 137644, 125785, 112559,
    73655, 194797, 35892, 228192, 18810, 42106, 71329, 125846, 109513, 157399, 185528, 242392,
    201801, 210158, 219344, 69797, 229628, 171188, 244132, 260643, 149909, 232089, 31608, 85355,
    13572, 157841, 177453, 233441, 222970, 255981, 255741, 200412, 262564, 117026, 200489, 153756,
    75839, 156088, 76013, 49212, 244218, 37814, 27657, 141609, 239116, 241501, 182029, 174922,
    234317, 95491, 140128, 192053, 63598, 135793, 38397, 98108, 239152, 133959, 145395, 253696,
    124731]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [31744, 27928, 22266, 33557, 126792, 100714, 17060, 16903, 44488, 40853, 149, 6967, 108793,
    7270, 63899, 68372, 54530, 65835, 70315, 79608, 175855, 163702, 174484, 42401, 189768, 80777,
    10876, 99353, 72489, 188825, 96443, 89910, 187944, 19519, 79476, 194182, 143393, 193864,
    193882, 171518, 97196, 225499, 108641, 133285, 21902, 162718]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [30836, 33943, 118216, 24997, 30855, 126792, 59303, 17060, 107147, 44224, 29213, 65835, 50469,
    168888, 68439, 167682, 16903, 91503, 6967, 69111, 41152, 40853, 50493, 22363, 17048, 76997,
    69395, 109388, 201914, 22654, 70315, 225585, 7096, 43450, 45033, 29485, 72819, 91345, 154653,
    149433, 43729, 183361, 125751, 96907, 185247, 23137, 134839, 36092, 4687, 142950, 230878,
    202632, 63625]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30836, 33943, 118208, 100714, 30855, 24997, 22266, 126792, 167682, 91503, 65835, 107147, 50469,
    68439, 44224, 6967, 17048, 69111, 41152, 134077, 154653, 158550, 22654, 225585, 50493, 175855,
    69395, 189768, 109388, 128646, 70315, 7096, 59240, 101975, 79608, 7170, 176775, 18962, 201898,
    183361, 125751, 96907, 54530, 36092, 195796, 15313, 202632, 63670, 38306]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [24997, 33943, 22266, 107147, 126792, 167682, 439, 6967, 16903, 65835, 149, 68372, 44224, 17060,
    50469, 63899, 66033, 79608, 45715, 40853, 70315, 50493, 101975, 45033, 69395, 128646, 7096,
    22363, 18258, 29596, 80777, 18962, 1501, 10876, 121190, 2090, 32045, 188825, 120033, 10033,
    105961, 43729, 23137, 19519, 53393, 10786, 74664, 36092, 193864, 48470, 113577, 201097,
    258311, 21902]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [16829, 33943, 63795, 22266, 106, 28907, 30925, 16903, 28507, 176251, 188287, 64010, 142, 17060,
    127420, 59502, 6967, 27945, 365, 31912, 17074, 149, 124842, 17255, 59329, 40853, 59209, 70315,
    78666, 6939, 44386, 59280, 146653, 68372, 40313, 24236, 179180, 66015, 65975, 96141, 50905,
    63899, 34543, 81362, 34051, 119665, 39876, 8041, 17323, 59643, 91538, 102115, 50705, 64159,
    439, 118303, 7471, 42068, 150480, 17460, 119831, 198734, 923, 140284, 42185, 203128, 78341,
    51267, 78782, 17769, 227389, 18258, 72929, 189184, 101688, 745, 189798, 42365, 101621, 95959,
    17591, 1056, 45056, 66033, 180203, 776, 73054, 24179, 118777, 22363, 1120, 84619, 162772,
    8062, 467, 22944, 24320, 1250, 18072, 51071, 80777, 102462, 77139, 189218, 9739, 99480,
    137559, 91446, 136362, 42378, 91773, 9012, 184940, 86386, 192299, 60408, 19021, 203696, 71168,
    151826, 92165, 25668, 19772, 98018, 9855, 225620, 220609, 84709, 96349, 155891, 136841, 54190,
    32184, 229466, 95979, 184581, 18336, 135959, 126902, 60785, 103029, 136293, 227406, 28760,
    163702, 155361, 176785, 23314, 45715, 100773, 170446, 38789, 42477, 69266, 18599, 188825,
    81530, 225640, 45543, 134693, 98301, 92596, 222175, 65254, 224436, 185024, 159598, 226636,
    3254, 11277, 200912, 66982, 173082, 46265, 109362, 182447, 35058, 130309, 43729, 173176,
    185219, 187394, 200239, 18713, 23137, 122205, 79476, 18847, 77437, 185073, 10786, 7976, 64186,
    170241, 69410, 71161, 190044, 121179, 2055, 2090, 42586, 187836, 99239, 32045, 141893, 187932,
    46773, 46841, 26662, 3076, 115409, 82315, 192431, 129654, 147780, 26734, 187442, 134576,
    142307, 121441, 53851, 29850, 182321, 96798, 30115, 119904, 10243, 2476, 40126, 61829, 70424,
    201786, 185397, 12007, 35892, 99696, 35654, 19519, 137937, 155882, 19546, 71682, 114614,
    227452, 230431, 227459, 12282, 244060, 74473, 130472, 190409, 242392, 219281, 202099, 192693,
    200285, 229888, 195773, 248430, 201360, 4707, 160636, 222728, 244132, 4825, 127021, 193492,
    232089, 136020, 42835, 156408, 13572, 113524, 27302, 176524, 190901, 219639, 260234, 81086,
    214317, 185994, 228916, 159258, 36778, 190976, 227674, 177453, 186170, 108378, 68715, 62641,
    228500, 193522, 144012, 131641, 111031, 200416, 14407, 123331, 144144, 123544, 213767, 140844,
    14617, 139454, 113114, 229443, 14861, 200489, 97150, 201212, 191398, 166379, 23760, 196341,
    132599, 182760, 216217, 199650, 21591, 210531, 37693, 94869, 57329, 156086, 195157, 186655,
    201601, 33150, 154003, 216991, 264100, 246847, 49212, 244218, 196402, 180687, 230236, 205151,
    6758, 253602, 264663, 262487, 155664, 257933, 114120, 199929, 259428, 187013, 191920, 201494,
    133624, 235710, 166951, 41891, 187146, 211128, 192121, 38323, 39739, 124797, 42290, 134022]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [27928, 63768, 95801, 39821, 39805, 63832, 33522, 116, 22395, 24040, 33557, 188726, 78320,
    22309, 38530, 7012, 31456, 29574, 43432, 42038, 164029, 76900, 71004, 102049, 102108, 44363,
    50656, 120590, 17005, 96411, 34324, 22964, 72417, 34484, 17266, 86174, 157214, 108591, 155444,
    46694, 50324, 184572, 29471, 22745, 81469, 72899, 25716, 108793, 7270, 65875, 64290, 18495,
    32156, 65044, 34211, 87428, 84824, 65029, 65386, 73253, 248254, 61448, 2888, 115221, 73531,
    19183, 158988, 173044, 32237, 89910, 160430, 93268, 152148, 32664, 92999, 96003, 60059, 91835,
    983, 43497, 65174, 65329, 51379, 46411, 141887, 28124, 2294, 108623, 141379, 92326, 45583,
    174506, 224430, 87838, 87867, 174554, 87872, 35045, 162365, 105984, 61900, 54032, 130084,
    137925, 185041, 28270, 35209, 54256, 53411, 35217, 118355, 141140, 193126, 4458, 259762,
    255487, 12734, 160529, 55311, 209212, 245796, 130909, 74808, 62477, 260746, 247504, 111007,
    240628, 191427, 99175, 202650, 228696, 126535, 70162, 43330, 191727, 262893, 15744, 189583,
    198294, 27853, 63642, 146384, 189526, 149138, 89644]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [6801, 24997, 95801, 25045, 33522, 44143, 107147, 25149, 167142, 22682, 17216, 38530, 31456,
    17048, 59303, 40504, 189634, 76900, 22716, 167682, 22811, 18006, 184572, 44363, 17266, 45242,
    134121, 60749, 29394, 17183, 43450, 18904, 91835, 34484, 221326, 25536, 41346, 112845, 196909,
    18104, 17654, 17860, 18431, 193201, 184691, 68809, 129270, 568, 597, 51125, 65875, 91900,
    189933, 115221, 228192, 17005, 23155, 69059, 97551, 8999, 218667, 18465, 1521, 42446, 19004,
    197976, 167767, 214379, 78784, 91345, 173044, 19280, 71465, 207408, 183156, 201906, 103061,
    114207, 221420, 92999, 113939, 12032, 134839, 45600, 44968, 81469, 97913, 81169, 51554,
    113391, 99023, 184902, 107732, 45486, 92326, 25821, 47331, 10990, 87872, 105961, 35045,
    130065, 11422, 125751, 200248, 121569, 20408, 11643, 121602, 93029, 127923, 194260, 112438,
    141140, 84799, 69255, 222178, 243303, 106847, 88476, 202189, 255487, 168742, 20646, 185749,
    209212, 157742, 201593, 190895, 114810, 216122, 111056, 182674, 48440, 97076, 198687, 215428,
    202650, 126537, 72348, 140007, 197308, 233993, 189583, 126598]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [6801, 27928, 63768, 95801, 25045, 39821, 63832, 22395, 31221, 78320, 25149, 167682, 38530,
    40423, 189634, 120532, 59353, 18006, 17005, 102049, 221326, 22745, 22752, 60749, 41346, 72899,
    225272, 50656, 7096, 18904, 22964, 29471, 44363, 193201, 96411, 29394, 112845, 568, 120665,
    24049, 50324, 45600, 34484, 196909, 43818, 29687, 118251, 51379, 184924, 115221, 214379,
    200179, 208796, 93268, 137925, 243726, 228192, 96003, 983, 69059, 34211, 65875, 29596, 65386,
    184463, 1521, 81169, 197976, 61448, 2888, 189933, 108623, 32156, 18629, 173044, 93166, 86703,
    105984, 11422, 73655, 221420, 113939, 81429, 7652, 86174, 7270, 97913, 87428, 73090, 73253,
    18495, 170212, 77221, 51554, 121384, 174506, 20097, 207408, 134556, 113917, 84729, 174554,
    70909, 105961, 125751, 79519, 35209, 113497, 99075, 103292, 210158, 4458, 55311, 20646,
    185749, 171188, 13208, 147427, 239625, 216122, 255741, 247504, 101362, 235073, 153756, 221855,
    126535, 43330, 15602, 189583, 222118]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [6815, 63768, 63748, 39805, 44143, 33522, 22395, 167142, 188726, 22309, 22682, 7012, 114173,
    64995, 31456, 22732, 42038, 59303, 25149, 59157, 29574, 164029, 40504, 22811, 22406, 29394,
    120590, 25525, 45600, 229269, 34484, 221326, 17005, 184572, 17266, 63817, 17183, 28561, 7270,
    64290, 18431, 120926, 76900, 129270, 547, 51125, 157214, 8427, 173714, 24400, 29471, 193201,
    68809, 7765, 65875, 8003, 18465, 28124, 197976, 46694, 71465, 160430, 93268, 195569, 23525,
    20307, 218653, 114207, 92999, 53409, 8259, 44902, 44968, 81469, 65044, 189779, 248254, 192506,
    73531, 108623, 158988, 45486, 46706, 208796, 174682, 152128, 140459, 74197, 10990, 87872,
    3284, 3788, 96716, 3309, 108990, 195546, 162357, 169524, 60660, 20408, 12032, 127923, 35209,
    54256, 108211, 69255, 241431, 222178, 152354, 151362, 255487, 12734, 168742, 142697, 178622,
    20646, 91403, 209212, 245796, 74808, 162449, 62477, 165575, 220488, 216500, 198687, 188615,
    200754, 108745, 229220, 99175, 202650, 111579, 228696, 126537, 70162, 27802, 198294, 16715]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [43, 33522, 95806, 63805, 63833, 68771, 158441, 39829, 142, 44190, 42326, 31214, 168365, 78312,
    114173, 135846, 59303, 135865, 176249, 98124, 44274, 170029, 24032, 146653, 29574, 17141,
    22406, 50429, 50369, 31218, 286, 167142, 16903, 439, 184572, 22716, 22732, 41044, 107655,
    59329, 59455, 365, 184691, 66015, 1014, 65329, 203128, 223570, 189701, 198734, 31290, 25893,
    7807, 95867, 91599, 68023, 51262, 17599, 137819, 178347, 76912, 41353, 141798, 173955, 158490,
    167844, 135910, 180105, 29555, 229269, 84416, 193586, 51104, 187693, 128602, 24506, 1225,
    189779, 66148, 119844, 141832, 8427, 95957, 46390, 81494, 72417, 189836, 189800, 184718,
    73109, 201693, 8195, 59970, 44968, 44847, 51267, 72965, 184581, 45242, 17860, 40538, 1056,
    73136, 45070, 65174, 60093, 17738, 1250, 137832, 180203, 38596, 98991, 121725, 60969, 8566,
    77077, 121358, 188829, 41380, 87748, 229709, 178319, 86401, 69410, 60825, 206276, 1521,
    173714, 66325, 172877, 45734, 69450, 138035, 137559, 193673, 158988, 34765, 167947, 32045,
    45486, 189979, 84859, 52514, 174682, 201991, 45531, 225640, 51878, 23089, 19999, 193242,
    120029, 35796, 242775, 54417, 11347, 31055, 4012, 188879, 23590, 32337, 31695, 121781, 120926,
    125213, 192474, 51678, 190022, 125239, 71161, 79909, 113361, 206435, 156789, 45378, 99457,
    34738, 92171, 125557, 219163, 19772, 195488, 84838, 174472, 51596, 101674, 19960, 9900,
    102742, 101127, 80949, 185302, 164941, 224430, 87838, 61698, 2361, 26174, 47482, 194255,
    109286, 154737, 187841, 150071, 141358, 160430, 96733, 96762, 196951, 162357, 10243, 3884,
    147002, 195577, 23525, 11362, 218653, 91001, 54023, 92964, 88256, 40164, 190231, 53409, 74163,
    93079, 26362, 180247, 195456, 80789, 156747, 24210, 46462, 52024, 138020, 195477, 188566,
    152128, 28970, 196935, 192526, 138589, 232248, 65254, 174702, 134531, 136875, 84945, 10022,
    112500, 2375, 52769, 109133, 98358, 108996, 52993, 136841, 142215, 113928, 107350, 42389,
    82087, 19553, 39243, 74182, 81295, 141887, 9855, 187433, 129908, 136794, 99630, 67011, 118542,
    230385, 3391, 66591, 246381, 256625, 241431, 195608, 195635, 209612, 236418, 193094, 241448,
    213345, 82751, 232297, 202099, 118583, 148023, 256776, 103348, 74641, 152351, 71789, 28798,
    262599, 192693, 145779, 160496, 146477, 245611, 262626, 190492, 209914, 151362, 198593,
    195776, 55192, 88548, 55229, 156481, 265533, 181220, 142736, 90285, 210200, 67219, 160620,
    103521, 195814, 194879, 4762, 195855, 110081, 91403, 90430, 232390, 259687, 13464, 194355,
    62549, 91189, 237698, 88897, 232444, 47724, 20894, 110388, 192847, 141518, 199269, 188445,
    188982, 195936, 103835, 99293, 36829, 119279, 157896, 195967, 239531, 116740, 196075, 158770,
    196089, 143749, 116766, 162513, 224594, 196160, 108407, 97061, 48391, 5542, 196220, 139392,
    48410, 230504, 97076, 21476, 56543, 256061, 191205, 48629, 196229, 99106, 113279, 194158,
    262699, 201059, 236098, 249163, 146064, 198145, 75581, 104469, 62993, 37377, 196281, 196293,
    248350, 234270, 168607, 189162, 194560, 80562, 196329, 230559, 236590, 168772, 94497, 111473,
    232592, 210479, 166308, 111504, 166379, 57033, 118985, 256459, 254695, 196341, 196364, 248025,
    139813, 196425, 129159, 154980, 6662, 163269, 105076, 239089, 63436, 57674, 33262, 245101,
    241867, 172207, 196467, 196517, 214038, 140077, 220505, 144880, 87167, 90505, 239636, 205955,
    196639, 144963, 87199, 262820, 210621, 196668, 166738, 155664, 191888]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [198292, 111974, 196688, 166762, 232693, 209819, 83906, 259442, 161889, 39634, 253977, 250711,
    215700, 256555, 182107, 172503, 262747, 41874, 242615, 163592, 196723, 249390, 159478, 95688,
    124605, 149155, 38397, 50084, 196784, 84222, 192170, 89554, 58958, 23941, 218568, 234772,
    196825, 42290, 87344, 208723]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [3, 16829, 50283, 39805, 22395, 126889, 63782, 6871, 72378, 107147, 59157, 193036, 59252, 50324,
    25090, 59502, 227, 33637, 97826, 59209, 257, 59136, 188726, 28501, 44363, 43434, 59280, 467,
    7131, 193203, 22463, 17266, 42038, 128748, 22309, 70625, 107675, 96141, 112844, 40451, 34038,
    17502, 172759, 27937, 189817, 124989, 222609, 60239, 167291, 167310, 129315, 184271, 120548,
    72829, 34484, 17236, 68373, 7565, 120590, 128611, 38615, 7188, 7651, 34151, 108583, 51410,
    187387, 68129, 71145, 147861, 7734, 25886, 7765, 100158, 108857, 9663, 198342, 198790, 125505,
    61501, 19183, 210107, 11163, 64074, 31333, 136269, 44982, 1320, 90707, 50996, 34472, 248481,
    66074, 77139, 38754, 115466, 86316, 64362, 194467, 147446, 60408, 226476, 194060, 92047,
    19126, 174609, 183069, 20048, 129986, 30067, 136652, 173082, 141945, 54500, 90044, 85728,
    145607, 190156, 11689, 108164, 73732, 115664, 118303, 974, 44902, 149931, 81469, 113180,
    61288, 44921, 197557, 29786, 141855, 19661, 137975, 223835, 193466, 52446, 45653, 203696,
    225214, 71168, 92048, 2207, 52058, 61009, 138053, 34678, 225620, 81218, 198232, 117821, 78109,
    193706, 89970, 114513, 33828, 99598, 66493, 200926, 109362, 168078, 163420, 197985, 90980,
    43688, 169524, 107803, 66534, 118732, 61770, 195563, 159142, 121523, 85074, 2513, 115751,
    211309, 80800, 61262, 54305, 82127, 66638, 24808, 11778, 91028, 65607, 108204, 82668, 232745,
    12282, 74473, 185477, 248136, 140558, 28807, 138800, 255470, 244615, 193305, 209660, 88652,
    245886, 228311, 90393, 193492, 209383, 42835, 87525, 253721, 107628, 75068, 55826, 186032,
    139240, 190992, 215830, 143785, 159314, 168760, 181575, 236411, 5698, 224824, 191230, 48646,
    232783, 197967, 150745, 204961, 212295, 94539, 15167, 250014, 208253, 209766, 40338, 94680,
    192950, 108646, 43291, 227007, 226074, 179659, 49303]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [179074, 116, 22266, 22322, 50339, 50306, 29471, 120482, 298, 100760, 225225, 112368, 17454,
    44488, 17535, 168397, 59829, 87439, 192235, 22446, 25439, 1152, 164029, 108782, 1332, 98142,
    70939, 50656, 150474, 180165, 24140, 172887, 2098, 78921, 2304, 68831, 96199, 134421, 118425,
    189742, 97550, 184254, 173692, 26385, 99398, 179792, 2888, 114486, 73597, 194598, 224436,
    174563, 41288, 41485, 102876, 106086, 40138, 34908, 224387, 4183, 165172, 82939, 85282,
    103809, 197885, 194627, 225991, 132665, 105065]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [22266, 104, 155, 44201, 29471, 255, 225225, 6835, 17420, 164001, 209170, 51442, 167128, 428,
    50306, 95979, 89692, 44488, 85677, 168888, 167816, 8259, 98142, 90672, 140256, 44590, 41115,
    108768, 188663, 69006, 87439, 17900, 193431, 9011, 71126, 8580, 66811, 105961, 10786, 50965,
    164029, 64119, 40313, 189742, 97551, 150474, 184254, 42446, 70865, 61079, 140459, 93178,
    74197, 200110, 114488, 194598, 142305, 53881, 147697, 92866, 87959, 224387, 134839, 81099,
    64598, 185073, 130154, 82939, 204272, 135117, 165575, 27218, 247898, 226534, 197885, 155592,
    198442, 15117, 63251, 132665, 161719]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [179074, 22266, 104, 120482, 149, 29471, 255, 187730, 225225, 298, 17420, 44488, 34274, 168888,
    8259, 17535, 44590, 50656, 25439, 164029, 112368, 108768, 1332, 70939, 90672, 87439, 24140,
    170241, 86386, 2098, 159790, 66795, 2304, 22446, 1152, 40313, 118425, 189734, 97551, 26385,
    220858, 73750, 198074, 112875, 23359, 93178, 74197, 200110, 224436, 213049, 29725, 147697,
    34904, 224387, 138274, 10786, 170808, 165172, 82939, 135117, 103595, 116780, 197885, 208125,
    198442, 63251, 132665, 154141, 161719]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [179074, 22322, 63980, 6835, 120482, 428, 298, 50306, 8259, 112368, 45138, 17535, 209170,
    168888, 225225, 41337, 89692, 140256, 69006, 44636, 44590, 85677, 25439, 18905, 87439, 105961,
    22446, 41115, 96199, 17959, 1152, 50965, 108768, 98142, 44488, 150474, 184254, 17900, 26385,
    66811, 200699, 164029, 64119, 189742, 188663, 97550, 59829, 77210, 99398, 151904, 70865,
    38807, 140459, 93178, 74197, 200110, 114488, 73597, 194598, 115395, 174563, 142305, 213049,
    41288, 41485, 134792, 40138, 71320, 224387, 81099, 85282, 204272, 237131, 147112, 226787,
    67521, 15117, 132665]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [22280, 44143, 22266, 64930, 16873, 6835, 39805, 77907, 104, 6939, 126889, 50354, 196874, 68373,
    102048, 167128, 107147, 7131, 41115, 168888, 241, 22602, 155, 221326, 117529, 22682, 188240,
    44201, 27945, 70625, 164001, 22811, 17420, 22702, 167816, 40313, 61288, 128748, 187765, 1085,
    91678, 189091, 34200, 209170, 29597, 28501, 95979, 31514, 136269, 172757, 51432, 51442, 627,
    44590, 77932, 85677, 8137, 18130, 8115, 8259, 994, 81469, 86342, 140256, 150474, 159758,
    227389, 68432, 118251, 119798, 45600, 7765, 71041, 24320, 98167, 7262, 17563, 96092, 51297,
    91821, 136087, 240360, 218397, 102669, 7177, 188663, 97551, 7426, 51281, 197559, 81756, 1542,
    10895, 115220, 61501, 150549, 163713, 185091, 66811, 213233, 121379, 198211, 46706, 8631,
    86534, 3090, 168064, 96806, 92866, 87997, 115751, 24821, 45119, 25389, 1320, 61324, 89877,
    9011, 29786, 60770, 79890, 159445, 180793, 225214, 77043, 210726, 2207, 18546, 217124, 188674,
    107732, 106625, 80872, 109225, 81560, 45543, 173785, 19273, 46121, 140459, 142289, 54388,
    2341, 174545, 41414, 89970, 11196, 10102, 164780, 136909, 105961, 147804, 121961, 183304,
    173082, 147697, 53977, 19408, 121523, 88130, 185200, 114207, 134839, 67082, 138289, 28561,
    50965, 32076, 149931, 218667, 66693, 203759, 180545, 204042, 227422, 25986, 42446, 221344,
    66759, 106032, 147726, 69266, 109060, 84677, 91446, 184805, 114372, 225620, 53596, 74197,
    200110, 60565, 206877, 78982, 26662, 32534, 175202, 10093, 134578, 138210, 150953, 142305,
    106431, 26230, 227278, 67026, 2512, 71320, 28265, 3606, 211309, 18847, 185073, 74149, 11778,
    68682, 141286, 211342, 85886, 54833, 135002, 265159, 148063, 170961, 138785, 188055, 264722,
    157657, 36181, 55264, 171099, 248430, 258219, 136156, 90330, 195807, 88652, 198379, 23642,
    23652, 126160, 209381, 165575, 159225, 167517, 188585, 47970, 143785, 247898, 56264, 226534,
    14217, 99992, 14491, 5771, 48617, 198415, 48646, 180631, 14550, 252107, 111310, 182693,
    111323, 150745, 155592, 257973, 104522, 173353, 14991, 6017, 198442, 208268, 115076, 221815,
    94680, 232975, 182760, 63251, 108646, 260770, 161719, 128474, 139999, 253602, 232632, 175103,
    57776, 230936, 15875, 133391, 226175, 215604, 105280, 189043, 197344, 187013, 210644, 16368,
    178986, 243143, 235810, 112188, 39681, 90597, 90629, 162195, 220308, 124806]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [16841, 197477, 16829, 428, 137413, 33637, 6871, 59157, 59209, 59252, 59280, 41337, 65835,
    38615, 197497, 90707, 120548, 141760, 64995, 7565, 108792, 40913, 42185, 34484, 207017, 19183,
    22564, 108768, 34238, 72843, 189817, 41061, 167310, 197520, 81167, 42038, 120862, 7188,
    113180, 7651, 90672, 120590, 34472, 207344, 876, 8074, 198342, 11060, 79023, 96737, 31333,
    25886, 59829, 184254, 108857, 38754, 2730, 19661, 1917, 179439, 29973, 92180, 179440, 9298,
    20048, 73855, 11163, 33828, 66493, 53851, 43688, 54500, 61900, 87959, 10701, 82127, 10786,
    244513, 244615, 145855, 245886, 27218, 131062, 143771, 97024, 123284, 139409, 72162, 40338,
    43291, 148866, 146250, 208595]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [44102, 44114, 118216, 6815, 24997, 16880, 97475, 428, 167692, 59209, 167160, 120489, 124851,
    173946, 67971, 187315, 40504, 134063, 72664, 25578, 90689, 29383, 108792, 11060, 168397,
    68422, 59643, 1148, 84636, 50997, 34472, 64399, 174314, 149252, 73372, 65515, 79023, 11223,
    157328, 59258, 108768, 34484, 40620, 68129, 115340, 214461, 18543, 159021, 26475, 146703,
    197440, 9298, 101075, 183245, 96474, 46767, 79648, 61135, 33828, 81256, 203458, 74956, 4959,
    210294, 157938, 139409, 262590, 33006, 215793, 15664, 57716, 214004, 253278, 178097]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [44102, 6815, 137413, 59157, 97475, 167692, 59319, 6871, 59294, 134063, 67971, 40504, 64010,
    65835, 38623, 168408, 59258, 61275, 68422, 59643, 108768, 34484, 189817, 64399, 174314, 98018,
    73372, 11060, 79648, 65515, 11223, 3284, 203458, 157328, 69613, 10786, 44902, 7188, 25444,
    115340, 227406, 18543, 159021, 66191, 183245, 96474, 20048, 147754, 81256, 66493, 43688,
    10701, 214884, 71862, 74956, 218847, 161264, 186309, 33006, 101426, 215915, 95117, 87035,
    178097, 250347, 16228, 146250, 16702]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [16841, 197477, 16829, 120489, 428, 257, 137413, 6871, 59157, 97475, 59209, 59252, 167692,
    168397, 67971, 38615, 120548, 197497, 63980, 65835, 25578, 41337, 90707, 156566, 19183, 34238,
    108792, 90703, 41061, 197520, 81167, 102337, 63847, 68422, 120862, 60325, 50997, 120590,
    34472, 189817, 184254, 207344, 8074, 89806, 198342, 179439, 159021, 11062, 79023, 105991,
    11500, 121689, 31333, 87421, 98142, 59829, 59938, 38754, 2730, 19661, 42546, 167361, 29973,
    38807, 155846, 179440, 20048, 11163, 33828, 66493, 192610, 214884, 244513, 109859, 244615,
    199141, 36339, 116316, 97024, 123284, 30478, 186309, 139409, 72162, 43219, 215915, 178097,
    208595, 209095]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [33943, 59135, 44143, 50283, 22266, 39805, 59157, 33975, 6871, 77907, 6939, 59209, 29471, 227,
    64995, 117529, 22811, 33637, 178292, 17420, 255, 59280, 101934, 155, 27945, 42038, 17266, 467,
    70625, 7976, 50978, 38615, 40313, 96141, 34484, 167310, 31514, 184606, 34274, 95979, 108768,
    189091, 34038, 90672, 163284, 44590, 227389, 17563, 42185, 189817, 8259, 44919, 119665, 17664,
    168408, 64097, 119193, 7177, 7188, 188751, 108857, 170113, 40451, 7765, 120590, 51410, 189845,
    45600, 44902, 136269, 24320, 96092, 51297, 170241, 136293, 198342, 136087, 118303, 45119,
    81469, 61288, 97551, 64186, 71145, 19183, 187932, 9995, 29725, 30102, 72529, 121523, 92982,
    185200, 115751, 10701, 79476, 77437, 10786, 32076, 42378, 8999, 77139, 60785, 19661, 201141,
    60408, 28124, 125259, 106648, 100769, 217124, 174609, 107756, 207403, 213233, 46706, 141893,
    86534, 225620, 140459, 53596, 74197, 47353, 198232, 52197, 3076, 185024, 193710, 11196,
    200912, 108990, 173082, 3819, 147697, 134839, 11689, 18847, 40594, 108070, 138289, 185073,
    66638, 2730, 159445, 203759, 73750, 184886, 146833, 26457, 194060, 159790, 71168, 176785,
    9737, 73199, 42477, 194754, 106032, 34678, 69266, 98018, 167337, 81560, 51622, 19273, 46773,
    200110, 60565, 11060, 190178, 92656, 41414, 87872, 192431, 26734, 10102, 147939, 66493, 53851,
    96798, 30115, 109362, 74009, 169524, 107803, 54500, 183576, 109030, 61900, 43758, 114207,
    211309, 19546, 54256, 11778, 115801, 30250, 170810, 12282, 74473, 114630, 261606, 244513,
    152354, 138800, 157659, 130765, 171099, 248430, 119706, 181257, 197827, 130855, 198379,
    193492, 209383, 165575, 131062, 159225, 190895, 190907, 250535, 260234, 81086, 190976, 139240,
    242274, 231796, 194387, 136476, 123473, 62804, 208125, 177678, 48872, 112925, 223202, 6017,
    198442, 149675, 174168, 40338, 232975, 182760, 63251, 99175, 211938, 230617, 108646, 144706,
    139753, 161719, 244775, 105090, 88959, 253602, 252887, 262487, 238193, 191920, 16228, 261018,
    201504, 198500, 265394, 265655, 38419, 84206, 198543, 162195]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [3, 63768, 179074, 16829, 22395, 72378, 107147, 188726, 50324, 17236, 193203, 68373, 107675,
    22309, 187730, 222609, 866, 7565, 141760, 17848, 164029, 86473, 149931, 7651, 60290, 60239,
    187387, 1324, 1334, 39876, 34472, 68129, 115466, 99012, 188674, 2304, 20048, 11163, 114325,
    168078, 79079, 73734, 115664, 59502, 7131, 25886, 112368, 113180, 44982, 34151, 66074, 26385,
    38754, 192297, 77158, 223835, 203696, 24601, 92047, 112875, 127850, 9399, 117821, 224436,
    35393, 138197, 147780, 213049, 157328, 176744, 92941, 34904, 224387, 35209, 67074, 35217,
    54305, 24808, 91028, 185477, 248136, 165172, 244615, 209660, 160558, 135117, 145855, 245886,
    150623, 186032, 5230, 190992, 215830, 224824, 48646, 150745, 211891, 105055, 154141]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [44102, 64930, 22280, 6835, 167692, 22602, 67971, 221326, 64010, 167128, 22702, 44201, 68373,
    104, 126889, 40504, 17183, 61275, 1085, 134063, 50354, 159758, 51442, 40853, 41115, 78666,
    29437, 70568, 59319, 167816, 7131, 128748, 140256, 129270, 201252, 8115, 22682, 40913, 8137,
    3606, 994, 7651, 91678, 119798, 127801, 188674, 73372, 46121, 147754, 10093, 142305, 69613,
    59643, 98167, 188663, 69006, 162772, 40620, 193431, 17769, 61324, 89877, 60770, 10895, 18543,
    61501, 18546, 174314, 155343, 107732, 106625, 66191, 121379, 184805, 20048, 78982, 26662,
    3090, 174545, 106431, 157328, 26230, 67082, 74149, 91369, 54833, 265471, 71862, 36181, 74956,
    167517, 188585, 186309, 48646, 163210, 150745, 101434, 132463, 57784, 264663, 15849, 97780,
    210644, 38403]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [63768, 16821, 22395, 106, 17074, 188726, 40504, 17298, 22602, 44386, 22363, 221326, 64010,
    59643, 70568, 50354, 17183, 134063, 50339, 51442, 41115, 866, 22564, 78666, 124842, 137751,
    22309, 187740, 68809, 129270, 222609, 119798, 22682, 6967, 113180, 1334, 150480, 7565, 17533,
    31805, 17936, 59731, 17323, 164029, 120860, 188663, 119819, 8137, 162772, 120734, 64290,
    31886, 175009, 24179, 80777, 46474, 127850, 2304, 80872, 46265, 31034, 88130, 194260, 115664,
    59502, 18236, 86473, 1324, 98157, 98167, 60290, 34151, 40620, 29786, 9049, 184874, 115466,
    119551, 192297, 203696, 18543, 78921, 31708, 51739, 108623, 91446, 42215, 9366, 64469, 90764,
    26662, 138197, 210107, 33829, 157328, 176744, 190312, 115634, 92941, 38701, 108205, 230431,
    222178, 103157, 165172, 252564, 36181, 228309, 4959, 27469, 163210, 132449, 63360, 154141,
    264663, 15849, 38403, 146768, 162216]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [16829, 22280, 6835, 22395, 104, 188726, 22602, 126889, 25090, 107147, 17236, 68373, 1085,
    167128, 44201, 221326, 187730, 65835, 167816, 107675, 128748, 159758, 51442, 187765, 22309,
    41115, 120548, 72843, 207017, 22682, 28501, 164001, 188663, 7565, 141760, 68432, 87439, 85677,
    17848, 209170, 876, 29597, 113180, 90707, 140256, 129270, 179231, 222609, 207344, 68129, 8115,
    20048, 168064, 115664, 22564, 168888, 25886, 1320, 7651, 17533, 34472, 18130, 193431, 60770,
    81756, 61501, 188674, 29656, 121379, 11163, 121961, 96737, 190156, 29730, 24808, 59502, 7131,
    50965, 98157, 98167, 59829, 34151, 66074, 29786, 38754, 218667, 192297, 77158, 2207, 19242,
    102711, 9298, 46121, 20121, 26662, 33828, 142305, 157328, 130217, 88140, 71320, 67082, 248136,
    109699, 188055, 252564, 244615, 136156, 135117, 145855, 88652, 245886, 188585, 5698, 48646,
    150745, 265675, 94680, 139999, 175103, 57784, 97780, 58157, 210644, 178986, 235810, 169304,
    112190, 146768, 220308]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [197477, 16841, 16829, 104, 6835, 126889, 6871, 63780, 107147, 25090, 59252, 428, 167128,
    168397, 6939, 50306, 257, 7131, 28907, 137413, 59157, 41115, 63980, 59209, 168888, 164001,
    22467, 22564, 44201, 17420, 70625, 42038, 28501, 128748, 29597, 38615, 100158, 112844, 65835,
    41337, 1085, 31514, 34038, 7565, 159758, 85677, 41061, 187765, 167816, 95979, 8259, 44921,
    60325, 120548, 172757, 87439, 156566, 61290, 29197, 627, 197497, 141687, 179231, 209170,
    184254, 51432, 17236, 18905, 42378, 98142, 44590, 120590, 189817, 90703, 8074, 68373, 31333,
    97550, 72829, 227389, 28673, 189845, 197520, 876, 81167, 76997, 50965, 89692, 184271, 69006,
    193431, 68129, 42224, 25886, 136269, 24324, 1320, 90707, 188663, 1148, 150474, 17900, 51175,
    66074, 198342, 17959, 7177, 18336, 25536, 189742, 7651, 140256, 34472, 141279, 207344, 197557,
    60770, 81756, 29973, 38807, 19183, 203771, 164584, 151029, 11163, 168064, 118732, 173163,
    115751, 134839, 974, 120862, 72446, 113180, 59829, 50996, 77139, 29786, 184940, 38754, 77964,
    19661, 9663, 71126, 180545, 1917, 117621, 9103, 28124, 194060, 121238, 61501, 80834, 217124,
    129439, 188674, 150549, 107732, 138053, 189963, 127474, 39011, 232889, 213233, 29656, 121379,
    80892, 19242, 9298, 220551, 93178, 200110, 114488, 20048, 54344, 187792, 11062, 3090, 35373,
    89970, 79023, 105961, 121961, 96737, 30102, 72529, 163420, 147697, 92866, 196960, 134796,
    105991, 18682, 159142, 201906, 88140, 64598, 112439, 121693, 64119, 149931, 43496, 120806,
    51410, 108857, 2730, 218667, 77013, 89806, 18988, 159447, 203759, 167361, 204042, 25986,
    226476, 175287, 225214, 70865, 66759, 113391, 183069, 51572, 109225, 149252, 179440, 46121,
    140459, 53596, 74197, 60561, 81218, 194598, 129986, 192588, 73855, 96551, 114419, 193706,
    200206, 96324, 33828, 142305, 185390, 66493, 147804, 73950, 109320, 196892, 9490, 96798,
    109362, 127883, 245074, 197993, 43688, 169524, 130217, 195557, 20274, 180133, 90044, 67026,
    121533, 87959, 2513, 71320, 29730, 211309, 54256, 81099, 18847, 61258, 138289, 232872, 185073,
    194279, 11778, 138522, 130154, 147463, 206519, 232745, 225703, 74473, 248136, 54833, 135002,
    109699, 138687, 116085, 91083, 148063, 244513, 159189, 138800, 109859, 255470, 188055, 55140,
    157657, 244615, 85282, 88611, 55264, 258219, 136156, 204272, 145855, 88652, 90393, 126160,
    209381, 42835, 87525, 146866, 250535, 118922, 160858, 236055, 163181, 247896, 30478, 177546,
    139409, 156912, 191230, 153390, 48617, 198415, 56662, 5800, 150745, 72162, 56961, 104522,
    14977, 208268, 40338, 209797, 94680, 108646, 256507, 226074, 161719, 244775, 49303, 254592,
    76227, 226175, 133414, 77871, 166683, 58080, 166719, 95413, 259428, 97780, 58157, 146250,
    178986, 243143, 169304, 112190, 206805]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [3, 22280, 22395, 50283, 22322, 39805, 72378, 50324, 150448, 227, 298, 22446, 188726, 17266,
    45138, 44363, 33637, 107673, 44636, 193203, 59280, 1152, 34544, 27937, 7163, 22463, 97826,
    43434, 124989, 222609, 40621, 118243, 108583, 187387, 151904, 192651, 225225, 128611, 115466,
    86316, 193466, 71168, 52058, 61009, 73597, 78109, 114513, 41288, 53881, 11305, 54500, 224387,
    73732, 108204, 223633, 74951, 180336, 237131, 75068, 5698, 227053, 226787]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [22280, 44143, 64930, 39805, 16873, 22811, 127370, 76888, 102048, 241, 221326, 22602, 120489,
    27945, 63847, 188248, 22702, 29917, 22682, 7163, 19572, 77932, 7426, 91821, 102337, 71041,
    98167, 44483, 34200, 179439, 151904, 92278, 114513, 19408, 185353, 45600, 64265, 87421, 41239,
    8137, 118251, 51281, 129396, 79890, 1542, 207392, 121337, 91446, 70890, 225620, 142289, 41414,
    89934, 26230, 192610, 165005, 73732, 74149, 36181, 119706, 243763, 36339, 116316, 74951,
    180336, 237131, 182693, 173353, 198442, 230936, 83855, 191881, 235785, 208595, 239586, 209095]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [22280, 44143, 22266, 50283, 64930, 39805, 50324, 227, 22811, 76888, 221326, 22602, 163972,
    27945, 33637, 22463, 222609, 22682, 22702, 207017, 77932, 17848, 187387, 102337, 64995, 17266,
    81469, 108583, 91821, 18130, 151904, 92278, 114513, 59280, 45600, 7188, 98167, 128611, 118251,
    192297, 61009, 8925, 46054, 198211, 225620, 11080, 216916, 41414, 108990, 173082, 54500,
    61900, 114207, 10701, 73732, 108204, 23642, 180336, 226534, 5698, 198442, 230936, 83855,
    191881, 208595, 239586]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [22280, 64930, 39805, 241, 102048, 76888, 22463, 221326, 22602, 43434, 33637, 97826, 44363,
    163972, 193036, 193203, 188248, 22702, 150448, 63847, 19572, 44636, 222609, 44483, 91821,
    7163, 41239, 108583, 187387, 64995, 59280, 107673, 84508, 129334, 45138, 91529, 34200, 124989,
    151904, 92278, 114513, 11305, 185353, 45600, 28561, 64257, 44959, 45043, 87421, 98167, 29917,
    118243, 173692, 87694, 86316, 26457, 52058, 207392, 121337, 46054, 189240, 174563, 53881,
    162980, 115434, 54500, 61770, 61900, 69245, 190155, 10697, 79476, 73732, 42776, 108204, 4323,
    36181, 243763, 74951, 180336, 237131, 14452, 226787, 235111, 238060, 191796, 83825, 235785,
    198314, 239586]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,7,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,5,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,7,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,5,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,3,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,3,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,1,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,3,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,1,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,1,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,7,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,5,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,7,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,5,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,3,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,3,7) (0,1,1) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,1,5) (0,1,1) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,3,5) (0,1,1) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,1,7) (0,1,1) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,1,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (4,1,2) (2,1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-1,-1) (0,1,1) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-3,-3) (0,1,1) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-1,-3) (0,1,1) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-3,-1) (0,1,1) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,-1,-1) (0,1,1) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-5,-5) (0,1,1) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-7,-7) (0,1,1) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-5,-7) (0,1,1) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-7,-5) (0,1,1) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,-3,-3) (0,1,1) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-1,-5) (0,1,1) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-3,-7) (0,1,1) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-1,-7) (0,1,1) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-3,-5) (0,1,1) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,-1,-3) (0,1,1) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-5,-1) (0,1,1) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-7,-3) (0,1,1) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-5,-3) (0,1,1) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-7,-1) (0,1,1) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,-3,-1) (0,1,1) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (4,1,2) (2,-1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,7,-1) (0,1,1) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,5,-3) (0,1,1) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,7,-3) (0,1,1) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,5,-1) (0,1,1) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,3,-1) (0,1,1) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,3,-5) (0,1,1) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,1,-7) (0,1,1) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,3,-7) (0,1,1) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,1,-5) (0,1,1) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,1,-3) (0,1,1) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,7,-5) (0,1,1) R09.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,5,-7) (0,1,1) R09.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,7,-7) (0,1,1) R09.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,5,-5) (0,1,1) R09.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,3,-3) (0,1,1) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,3,-1) (0,1,1) R09.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,1,-3) (0,1,1) R09.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,3,-3) (0,1,1) R09.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,1,-1) (0,1,1) R09.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,1,-1) (0,1,1) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (4,1,2) (2,1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-1,7) (0,1,1) R09.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-3,5) (0,1,1) R09.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-1,5) (0,1,1) R09.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-3,7) (0,1,1) R09.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,-1,3) (0,1,1) R09.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-5,3) (0,1,1) R09.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-7,1) (0,1,1) R09.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-5,1) (0,1,1) R09.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-7,3) (0,1,1) R09.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,-3,1) (0,1,1) R09.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-1,3) (0,1,1) R09.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-3,1) (0,1,1) R09.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-1,1) (0,1,1) R09.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-3,3) (0,1,1) R09.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,-1,1) (0,1,1) R09.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-5,7) (0,1,1) R09.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-7,5) (0,1,1) R09.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-5,5) (0,1,1) R09.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (4,1,2) (8,-7,7) (0,1,1) R09.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (4,1,2) (4,-3,3) (0,1,1) R09.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (4,1,2) (2,-1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,0,0) (0,1,1) R09.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (4,1,2) (1,0,0) (0,1,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo2.R09.PosX
