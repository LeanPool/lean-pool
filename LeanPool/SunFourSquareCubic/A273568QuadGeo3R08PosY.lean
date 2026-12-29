/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R08Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R08.PosY
/-- Packed bitset 0 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask0 : Nat := sunMask% [
  "98f988a888f8ffffff8f8fcfccecdc9dff998fc8aa988888c88898f88ca888a888eafaaaaf89ffecfccd99",
  "99fbfffaaac88a88fffffffeeeeeaaaafaffffffaaaaafaaaaeabfbbbfaaaafafefefeeaaabefaaaabaaaf",
  "afaffaaaefabafeaaafaaaabbafefaaaeaafaaffffffffaafaffaafaffffffffaaffffaafaffbbffffaafa",
  "ffaafaffaaffffaafaffaafafffffeffabg10/affefffafaffaafaffffff98a8fc8888f8ffffff888aff8c",
  "a8f89f99fb8a88fa9c89f8f888f8f888fc9888f8affaffaf89ffaa88f8fffffffc88f8cccefcfffffff8f8",
  "8f999fffffffff98aacf88a88f9f999f888aaf98888fc888fff889bfffffffaafabfef898fffffffaaabbf",
  "ff888fc88aafffffffd99999eaaefaffffffc8fa8fc8bf88dd9999c8ccaaff8f88c88898f888aac88899ea",
  "feeaefefcfec89cbd99999fc9888g13/8b9fa8898fefffffff89aff88f8faffffff8898ff9f98fafffffff",
  "89afadcdcfebffbfbafb9ffa8b8fa8f99fafc98fbf99bffffffffd88888f999f9ffffff988a9f99aa88g12",
  "/dcccccf88f98fc8fa8fcceedbafaaaffcdcffecccd9889bdfcaf8ad8ca8cffffffbaaaaaabaafbg20/bbb",
  "bbbbbbfbbaeaafffffffafaafaaaeaaeafaabafabafaaaaefaaabbafeaaaafaaaaag13/c8bffffffff8dab",
  "cf8cabc89dfff9cf8fef9dcfc8fd8bdafcabe98c8bc8aefbebaf8bcfacfbc8bc8bdafc8be8dc8bcfffffff",
  "98c888a8c8f8ffffff88ca8ffffffffdd999f9c8abb8c888c8c898f9d9b988cf89abfaaaffc98fffffffc8",
  "e998ffc888d9db99ffffffbaaafaaaaafaffffffbbbbffabaaffffbbfbabaafafeeefeeaaafefbaafaaaaa",
  "faaafafaafabffaaaafaeeeffffeaafafbbbfbfffffffafaafaafffafffffffafbafaafaaffffbbbebfaaa",
  "bafaeafffffffafaaaaafaaafefeeeaffbaffafafeaafbfafefafafafaaaffffffdcccccdccdfcffffffdc",
  "ceffdcecccddfdddfdcceefffffffcccfcfcccecdccdccfefeeeffcdcffcccccdccddcfeeeeefeeeeeffff",
  "ffdcfc8ac8fffafffffff8ff8fcffc9addff9fcffcafd8fc8ec8fcdafcfceec8fc8aeafeabeffd8ffcfffa",
  "cffdbafcfc8bc8fefeg12/aebafeffffffbfbbffaefaabffffffaeaaaabeaaaag10/bbaeeaaaaefbaaffff",
  "ffaeaffabfbffbfeaabag12/988888aaeafaffffff888f8ff8a8889d999fa889abbaaaaac888fcf888b888",
  "8888aafbfaafffafba88c8aafbfafc8898c88a8fffffffdc88f88888f8ffffffeccfff98a8ff9f99f9cccc",
  "ff988ff8c989f8f898f88888f8bbfbfbaf89fff8c9f98f8ff8fc88f8c88bffffffffd88fa8e888f8ffffff",
  "d88a8fffffffdd99f9dbd9bbf88888ecc898fa88acc888c8fbfbbbefab8fec88c9eaabbafc8889d88a88ff",
  "fffffeafaaeaaffaffffffeaafafeaafaaffffbbeaafaffaafaafffffffaefabeaefaeeaffeaffffffeaaf",
  "efeeaffaffffbfeaafaag24/8f9aafc8b8a8dd9bf9889cfa9899a8c898b9f9fbb98898aaaafeaaaf99afa8",
  "98f8ac99b8fc98a9cc9ae8ffffffffbbbbbffbfbfffffffffbbfbffbbfbffbbbbfbbbbbfbbbbfffbfbffbb",
  "bbbfbbbbbffbfbffffffbfbffbbfbfbbg18/babfaa8cd9f8ffffffc89b8f88b98cdddddd8899aaf89d89c9",
  "99b8f899a8f89f88abfbaaaf99ffecddcc9abd98ffffffc89b88ffffff98888ag18/cceceebd999bccccee",
  "f8888bc8889af888aa8c8c8baafaaaefcdcfa888cff889bafd99fbd99bffffffffb8c888a888f8ffffffa8",
  "8a8fa9ecf8bd9f99aaaaaab99999f99999fa88afa8f88aaafabaaf898fa888c8a88998fcfeccf8ca98ffff",
  "ff9998888c98f8ffffff889acf8fbfa89d99998898fa98fff8cc98f8f899a888f889abfaaaaf998fa899c8",
  "8899f8ff9888c89a88ffffff9af8f8g12/9bffff8ff8ff9ff9f9eefcff9bf9f9caf8f8faf8fc8af8f8eefe",
  "feaff9ffaafafabafffafef8f8g12/9cf8f99c88f8ffffff988aff98a8f89d9dfbdcccfe9c88f8d8b8f8f8",
  "8cf89888f8bbfefabf8dffb888fa98a9f8fd88f8d8eaf8ffffff999d99a88cg15/cad889f9d99aaaeaafc8",
  "c88cc8c98f8fca8888f88aafeaaafffafa88cc8888f98fc8cacc98e88fffffff8ff88888ff8ffffff888f8",
  "ffaafaa9d9f998c8faaf88f8cfffffffa8fbcffffffaaffaabf9f9fb8ffc8888f98feffaacccfccffffff"]

/-- Packed bitset 1 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask1 : Nat := sunMask% [
  "98f9888888f8ffffff8f8f8fccecdc9dff998f88aa988888c88898f888a8888888aafaaaaf89ffecfccd99",
  "99f9fffaaac88a88fffffffeeeeeaaaafaffffffaaaaafaaaaaabfbbbbaaaafafeeefeeaaabafaaaabaaaf",
  "afaffaaaafabafaaaafaaaabbafefaaaeaafaaffffffffaafaffaafaffffffffaaffffaafaffbbffffaafa",
  "ffaafaffaaffffaafaffaafafffffeffabg10/affafffafaffaafaffffff9888f88888f8ffffff888aff88",
  "a8f89f99f98888fa9889f8f888f8f888f88888f8affaffaf89ffa888f8fffffffc88f8cccefcfffffff8f8",
  "8f999fffffffff888a8f88a88f9f999f8888af98888fc888fff889bfffffffaafabfaf898fffffffaaabbf",
  "ff888fc88a8fffffffd99999eaaafaffffffc8fa8fc8af88dd9999c888aaff8f88c88898f888a8c88899ea",
  "faaaefcdcfe889c9d99999fc8888g13/899fa8898fafffffff89aff88f8faffffff8898ff9f98fafffffff",
  "898faccdcfebffbfbaf99ffa898fa8f99fafc98fbf99bffffffff988888f999f9ffffff988a9f98a888g12",
  "/dcccccf88f98f88fa8fccccdbafaaaffcdcffccccd988999fc8f88d88a88ffffffbaaaaaaaaafbg20/bbb",
  "bbbbbbfbaaaaafffffffafaafaaaaaaaafaabafabafaaaaefaaabbafeaaaafaaaaag13/c8bffffffff8c8b",
  "cf8cabc89dfff98f8bef9c8bc8fc8bd8fc8be98c8bc8aefbebaf8bcfacfbc88c8bd8fc8bc8cc8bcfffffff",
  "98c88888c8f8ffffff88ca8ffffffffdd999f8c8ab98c888c8c898f9d9b988cf89aafaaaffc98fffffff88",
  "c998ffc888d9db99ffffffbaaafaaaaafaffffffbbbbffaaaaffbfbbfbaaaafafeeefeeaaafafaaafaaaaa",
  "faaafafaafabffaaaafaeeeffffeaafafbbbfbfffffffafaafaafffafffffffafbafaafaaffffbbbaafaaa",
  "bafaaafffffffafaaaaafaaafefeeeaffbaffafafaaafbfafefafafafaaaffffffdcccccdccdfcffffffdc",
  "ceffdcecccdddddddccceefffffffcccfcfcccecdccdccfefeeeffcdcffcccccdccddcfeeeeefeeeeeffff",
  "ffd8fc8ac8fffafffffff8ff8fcffc9addff9bcffcafd8fc8ac8fc9afcfceec8fc8aeafeabeffd8ff8ffda",
  "cffd9afcfc8bc8fefag12/aeaafaffffffbfbbffaefaabffffffaeaaaabeaaaag10/bbaeaaaaaefbaaffff",
  "ffaeaffabfbbbbfeaabag12/988888aaaafaffffff888f8ff8a8889d999f8889abbaaaaac888f8f888b888",
  "8888aafbfaaffbafa888c8aafbfafc8898c88a8fffffff9888f88888f8ffffffcccfff88a8ff9f99f9cccc",
  "ff988ff8c889f8f888f88888f8bbfbfbaf89fff889f98f8ff8fc88f8c88bffffffffd88f88c888f8ffffff",
  "c88a8fffffffdd99f9d999bbf88888c88898f888a8c88888fbfbbbef898fe888c9eaabbafc8889c88a88ff",
  "fffffaafaaeaaffaffffffeaafafeaafaaffffbbeaafaffaafaafffffffaafabeaafaaeaffaaffffffeaaf",
  "efeaaffaffffbfeaafaag24/8f9aaf88b8a89d99f98898fa9899a8c898b9f9f9b98898a8aafaaaaf99afa8",
  "98f88899b8fc98a9c89aa8ffffffffbbbbbffbfbffffffbfbbbfbfbbbbbffbbbbfbbbbbfbbbbfffbfbffbb",
  "bbbfbbbbbffbfbffffffbfbffbbfbfbbg18/babbaa8899f8ffffff889b8f88b988dddddd8899aaf89989c8",
  "9998f899a8f89f88aafbaaaf99ffecddcc889998ffffffc89b88ffffff98888ag18/ccecce9d999bccccee",
  "f8888bc8889af888aa88888baafaaaefcdcfa888cff8899afd99fbd99bffffffffb88888a888f8ffffffa8",
  "8a8fa8a8f8bd9f99aaaaaab99999f99999f888afa8f888aafabaaf898fa888c8a88998fcfcccf88a98ffff",
  "ff9898888898f8ffffff889a8f8fbf889d99998898fa98fff8c898f8f899a8889889aafaaaaf998fa899c8",
  "8899f8ff9888c89a88ffffff9af8f8g12/9bffff8ff8ff9ff9f9cefcff9bf9f9caf8f8faf8f88af8f8eefe",
  "feaff9ffaafafaaafffafef8f8g12/98f8f99888f8ffffff988aff98a8f89d99f9dcccfe9888f8d888f8f8",
  "88f89888f8bafafabf89ffb888f89889f8fc88f8d88af8ffffff999d99888cg15/8ad889d9d99aaaeaaf88",
  "c88c88c98f8fca8888f88aafeaaafffafa88cc8888f98fc8c88c88e88fffffff8ff88888ff8ffffff888f8",
  "ffaafaa9d9f99888faaf88f88fffffff88fb8ffffffaaffaabf9f9fa8ffc8888f98feffaacccfccffffff"]

/-- Packed bitset 2 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask2 : Nat := sunMask% [
  "baffabg12/bfffffeeffffbfffbbbfffafbaafabeaffbbffffffabefafefffabffffffeeffeg13/efffabg",
  "12/bbfbffffffffaabfafaffaffbfbbbfbafffffefeffeffaffffffffabefafaffaafffffffeaeg10/efee",
  "fefafag116/8g23/cfcff9ff9ffdfffffdcf9fffafag14/affaffffffffaaf8fffffffffcfcffcg119/d9d",
  "f99fbg10/efffafe8ff89ddd99bd9ffbfffcf99eaeabbffffffc9c89deafefbffffffeee9cbfffffffcdce",
  "g14/bbffb9bfbfffffffffbbaff99fafbffffffd9ffffffdeg20/bffbfbffffffabfafffffffffddfffffb",
  "fffffffffddcfcdf9f9f9ffffffffbaff9bffc9g12/dececdfaaffbfffffffdceedbafafbg26/cbdffffff",
  "fbfffefbbfbg22/bbg10/eeeg13/abeeefeafaffffffffbbfbfffffffffeeeefffabg17/bg10/bbfffffbd",
  "bg14/dfd9fffbfbfffffffffbdffffffbg20/dffdffbbdfffffffd8cf89f9fffdffffffaafafffffffffdd",
  "9ffffffafb9ddf9g12/89cf8dbffbbbg20/cccdffdbfbffffffbbbffbfffbfbffffffbbbbg10/bbfbbbg10",
  "/eabaffffffffebfag29/efffffbfbfffffffeffaffbfffbfffffffafbafbaffaffffbbbfbffffbafaebg1",
  "2/abfaag14/afeg11/eg14/dcfffdddfffdfffffffefeffdefecdfffffffdffeffffffffefeffffffffddd",
  "dcdfefeeffffffffececdffffffffeeefffefeffffffffefffbfbfffbg12/cffcfbdfffffdffffffafcffe",
  "eg10/cffcffeafefbg19/efdffcg17/bffbg14/eefaafffffffbeffefbfeaabg15/bbfbffbbbffffffaeef",
  "fbffffffffeeg15/abfeg14/abfaffafaebffbbbffaffaffaffabfeg11/bfaaffafbfbfffffffafaebffff",
  "fffefffffffbbg13/99f9g14/9cf8ff9fb9ffdcffff98fffffbebfffffffff9e8ffbbfbfffffffffeedfff",
  "ffffffcecffcfabfffffffffbcfa9fbf9f9fffffffbbfbg17/bffa8c89feebfffffffffbcacdfbffbbffff",
  "fffec8cffffffffececdff8bcfffffffffafaffbfffbffffffebbfaffbffabg10/afffafbbg12/ebefafeb",
  "ffefffffffebefeg49/c8f8e9ddbbf99affffdcfdedg12/89f8efaafeeg25/cffffbffffffffbfbbg18/bf",
  "fbbfffffbbffffffbfffbbfffbfbg15/bfbffffffbffffbg24/bfbfab9df9ffffffffeebbafbdf99fddddd",
  "ddcffeffdfd99g13/dffcffffbbfffffffeedffdg12/cfff8bg115/ddffdfdfffdfffffffbbfffffffffbf",
  "bffbbffffffddffdfbfffbffffffa9ffffaafffbfffffffbcff9fffffffcfffdffcffbffffff9fff89fffd",
  "ffffffffaffag14/9fffff9ffff9effbfbffffff8ff88dbffaabg21/ccdfffbabg115/dffffbg11/bfffff",
  "bdfdffbfbffffdffffbffdg14/bdddffbg13/ddfffffffffdddg14/9b9fbfbdfdg15/dffffbf9fbfbaffaf",
  "fc9cffeeaebbffffff89cfefaafeag20/cccefcf8febg114/"]

/-- Packed bitset 3 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask3 : Nat := sunMask% [
  "bbffbg25/bfffbg14/bffbg47/bg37/bfbfbfbbg28/bg12/bg18/bfbg116/ag23/efdfffffdg32/ag12/ag",
  "140/bg17/efeeffcddfdf9bg12/eeefbbg12/eefeffffffffefefebfffffffedg16/bbg63/bg11/ag12/dd",
  "fffffbg16/9fdfbg12/dfffcg21/affbg12/bafffbg26/efffffffffbfffffbg25/bg33/effeffffffffbg",
  "13/efffffeg37/dg63/dffdg12/dfffdffffffdg28/ag30/bg36/bbbg29/bffbg12/eabg58/efffffbg17/",
  "effffffffbbfbg70/ddffffddfffdg12/dfffcdg50/cfcdffffffffefeg20/bfffbg55/bfffbg42/bg29/b",
  "fffeg37/aeeffbg26/bg31/bfffffag30/bg10/ebg16/bg13/bbg22/bg18/bg16/bbg42/dfbffffdfdg28/",
  "bg30/bffffffffdg14/dg14/effffbg58/ebg10/ebeg51/ceffffddfff9fbg28/eag75/bg17/bg29/bg24/",
  "bfbfffbdfdg17/dffddddg46/dg142/dg22/bffffbg31/afffbfffffffbcffbfffffffcffffffeg13/dfff",
  "fdg207/dffffbg20/dg38/bg24/ddg15/9f9fbfbffdg22/9fbfbfffag25/ag25/efeg121/"]

/-- Packed bitset 4 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask4 : Nat := sunMask% [
  "d9ff9db9fffdg12/dfffdd9fff9dg13/bffbg17/bfbfffffffffddg16/bg13/bbg11/effefafffffbfbfbf",
  "abaeg15/afeafffffffaffeafefafefeaaefffffffffefffffeafag116/affffbbg11/efefffffdff9ffdf",
  "feffeg15/efcffffffffaffefffffdfffafdg17/eg118/bfbbfffffbfffffffeffefefffcddf9f9deeefaf",
  "ffffffeeafbbg12/eefeffefefffefafebfffffffcdffbg13/bbg33/ebbg16/bbfffffffffbfffffafffff",
  "bfbffbfffffffddffbg12/decfcffbddfbfffffffffeff9fff8g21/afbbffdfafffffffbbfeabffcfeg14/",
  "eefefffeeeg11/abbbfffbg20/bfbbbbbfbg25/eafeabbfbfffbbbg10/eefeffeeeeg14/ddg19/cdfdfffd",
  "ffeg11/effffeffedg14/dg16/cdffdffefefffffffdfdfddbfdffdg20/dfdfffffafffffffefffffffffb",
  "9ffffffefffffffdfeg15/dfc9g13/abffbfffffbg12/ebffffffbffbebbfffffffffeafffffffeg16/bg1",
  "6/efffbffbg10/affefbbg14/efebffafffffbbebfeg17/eag13/efffeg14/efffbg12/dcffefdddg15/df",
  "fdcfffffffffeeeg14/ecceg20/ececffffffffeefeg127/bg21/bfffffffafaeag37/aeaffbg28/ag24/b",
  "bfffffafafag15/befbffffffaffffbafffffbfffebg14/aebg117/8fa9ffdff9g10/efffffffffddf9fff",
  "fbg11/bfffaeag11/bbffafffff9ddg12/9ffaeafffffffffeffffbfffbg10/efebffabffffffefafag14/",
  "befafffffffebffeffffffffbbg19/ag28/effcbfdffddfff9abfeffffffffeafffbfbfff9ffffffaafefb",
  "fffdffbbfdf9fffffffcfffbfefeg10/bfbbbffffbg23/bg20/bffbg11/bffffffffbffbg25/bbfffbg17/",
  "bbfdffddddffbbbg11/bffffb9dfffffffffbffffffddffffdg142/dfffdfffffffeg10/bfffbbafeg16/b",
  "9fffffffffaaffffefdffffa8fd9fffffffdfffffeeg226/eg17/efefffbfdffffbfffffeeg15/b9g12/ef",
  "fff8dfffa9cg10/dg15/df9fffbfddg17/deb9f9dffafaeeg16/eefffffffaffeebg20/cfeg121/"]

/-- Packed bitset 5 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask5 : Nat := sunMask% [
  "g24/dfffdd9fff9dg16/bg30/dg43/eg37/eg21/eeg142/bg22/bffdg23/cg21/ag164/dg21/bfbbg26/bf",
  "fbffffffffdffbg14/bg34/bbg17/bfffffffffbg11/bfbg27/dfdfcg19/bg31/dfefffffffbbfefbffdg3",
"7/affbg28/bbg29/afefbfffffffbg11/effeg20/dg20/edg28/edg31/cg16/dfffdffffffdg54/eg27/quadGeo3R08PosY_c9",
  "g14/bffbg26/bffbfbbg18/eg16/bg141/dffffffdg48/ddg22/cg173/bfeg38/eag31/ag25/bfffffbfbf",
  "eg16/effffffffaffffbffffffbffffbg136/abg16/eg12/bg16/bfffeeag12/bffeg20/bg36/efffbbfff",
  "fffffbg17/efffffffffeg13/bg48/effcfffffddfff9bbg10/eefffffffff9ffffffaafefbg19/cfffbg3",
  "55/eg16/bg29/aag11/aaff9fffffffdg251/efefffbffffffbg36/effffcffffa9g11/dg15/dffffffffd",
  "g18/ebffffffbfffeg16/eg36/eg121/"]

/-- Packed bitset 6 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask6 : Nat := sunMask% [
  "fbffbffbg22/bfffbg14/bffbg47/bg224/ag25/dfffffdg23/cffffffffaffefffffffffbg19/eg120/bf",
  "fffffbg16/dddfdfddffffbg11/bbg29/bffffffffdg16/bbg63/bg11/bg12/ddg22/bfdfbg12/dfffdg21",
  "/affbffdg10/bfffbg26/efeg13/bg25/bg33/effeffffffffbg13/efffffeeg36/edg20/effffffffdg32",
  "/dffdffefffffffffdfffdffffffdg28/ag25/eg27/cg14/bbffffffffbg36/eafffffffeg51/effffbbg2",
  "6/bbfbg19/eg33/eg16/ddffffddg16/dffdcg27/ddg24/cg11/eg161/eg38/eeffbg28/bg35/ag15/befb",
  "ffffffeffffbg10/ebg14/bebg117/efag17/eg17/bg15/eeg40/beg10/effffbg58/ebg64/cffdffddfff",
  "9fbg11/afffbfffff9ffffffeag44/bg30/bg20/bffbg11/bg11/bg25/bbfffbg20/dffddddfffbg12/bff",
  "fff9dfffffffffbg12/dg142/dg11/eg10/bffffbg20/dfffffffffaag11/acffbfffffffdfffffeeg252/",
  "dg28/9g35/dg15/df9fffbffdg26/bfffeg16/effffffffbffffbg20/dg123/"]

/-- Packed bitset 7 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask7 : Nat := sunMask% [
  "f9fffff9fffdg12/dfffdddfff9g17/bg17/bg11/ddg241/ag17/efefffffdffbffdfffffeg17/cfffffff",
  "fag12/bg138/bfbffffffbg16/dfdfdfddg14/bfbbg26/bffbffffffffdg16/bbg33/eg19/bfffffffffbg",
  "11/bfbffbfffffffddg22/bfdfbg16/dg21/afbbffdg10/bffabffdg16/eefeg17/afbg25/bfbfbfbg27/e",
  "fffafffbfffffbg11/efeg20/dg20/edfffffdffeg11/effffffffdg32/dffdg12/dfffdffffffdg22/dff",
  "fffeg25/eg27/cg14/abffffffffbg12/eg11/eg20/eg51/effffbg27/bfeffeg17/eg33/eg22/dg17/dff",
  "fdg28/dg24/dg171/aeeg38/eaffbg28/bg31/efefeg16/effffffffeffffbg10/ebg136/bg17/eg33/eeg",
  "12/bfffeg40/bg16/eg13/ag17/efffffffffebg12/bg58/dfff9abg10/eefffbfffffdffffffaag10/bbf",
  "ff9g28/bfbffffbg23/bg20/bffbg11/bffffffffbg28/bbfffbg20/dffdddfffbbbg11/bfffff9g23/dg1",
  "46/dg24/efeg27/ag13/afd9g272/bg23/bg17/bfffffbg27/dfffffbffdg17/defffffffbfeeeg16/eg34",
  "/dg123/"]

/-- Packed bitset 8 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask8 : Nat := sunMask% [
  "ffffff1b00a40b50b4ab22af0f40af5b31b58bf0a43b33b73b00e4ffffff2b00ecffffffbf33ff4f44f69b",
  "19f54b40f42b33a64f55ffffffff99afcf095f9fff6fef898f8f591f9f09ff8f7f6fef1f0fcfffffff290f",
  "8fffffffdf9fbf4d4fcf090f8f094fff2f3faf4d5fcffffffffb22b6095090ab22afffffff5d11916df4c4",
  "6f66ee1900c0g20/99bf4d44c40ff0800960f0ffffff4d74c4ffffff5f4ff4195fb4af2faf0d0fad7f3fb3",
  "4dffef2b2fa2190fe2fffffff9ffbfffffff9fbfbf6f6fe6898fa8194ff02b2faa4d7fe4ffffff3b11f13b",
  "5191bbfbbf3f11b17b1591fbf1913bb3bb3b31d9ffffff3b15d1ffffff3f11bf7f75d53b15917b51f1bb3b",
  "b37f55f5g12/0b5290af22af0b00895f91910ff1803b33b3fb00f1ffffffab8888ffffff9f33bf4f64f40b",
  "008f0b40f0aba7a25f74ecffffff99008009f092fb32af09f289ffffff4ff4c42f26b2g24/9f11bfcdcfcc",
  "89888f09c0f0ffffff4d54c4ffffff39c0896dd5dfabefaff9d08979d1992df08f6be2aa39c0c8ffffff29",
  "c08fffffff7fd1fffdc4ccg12/2bf3aa6ff6eeffffff191080095090ef76ef0910895d13918bf1886f76e6",
  "g13/b1f80ffffff1f95bfcd55c40914800b50f03b33a25f54c4ffffff1d808009f890aba2af09888f5991b",
  "109f0802ba6a2f980c0g18/1f91bf4de4c509808f89e0f42ba3a2fdd4c5ffffffffefefabfabffb26af2b2",
  "aafff33bf2bf2af2b23ag13/3bf6afffffffbfbbbf6f66ef2bf2bfffffff3b23af6f76efffffff590fd619",
  "f1dfababefffffff5951d309f1c22f23f2g12/290dffffffff1f1fffffffff0903c21961f22b23e24d55ce",
  "ffffffff62ef6ff2ffaf62ef2f6aebff73fb2ff2eb2f62ee3f62faffffffff62efffffff3f7fff6f66ef2f",
  "63ea2f6ffa2fe3ea6f76efffffff3b32b23bf2b2ab22ag13/2bf2b22b22e23b22e2ffffff2b22a2ffffff3",
  "f3fbf6f66e62b22b2efeefe2b27a27f77f7g12/2f72f2afaaff0f88f97ff3ff0ff4f0ff22f61f00f0fffff",
  "fff22f2g12/4f44f49f9ff90f40f02f23ff6f76ffffffff194090095090abeabf0940955955910df0d12bf",
  "2b21940d0ffffff294090ffffff1fdfbf4f5fd48940900f42f4g24/2f72b2afbaaf0d10f55d919f0df0f02",
  "f32a21d10cfffffff2d109fffffffff13bf4f54cf0d10f14d5ff42f3ba24d54c4ffffff1b31ff5b59b5g12",
  "/5b19b12bf0a02bf2b2fb10e0g18/1f11bfff54e4ffffff1b51f12b33a24f54e4ffffff19f1d13bf3f3bbf",
  "3ff19f191dbf3915df5d53bf3b319f1fdffffff39f191ffffffbffbfffdf5d539f19119fff33bf3f3fdf5f",
  "5ffffff5b0f8c4d5f99fb2faff90f8d5d3f9949ff986b2fbb590fc8ffffff690ff9ffffff5f1fbf6d4fecc",
  "91f88595ff9ffffff5d5fccffffff1b24800b7490ff37bf09248159b5f989f48f3b66a65f34c0ffffff292",
  "482ffffff1f35bf4d64c40d36940964f02b2fe34df4c4ffffff5d4ff409d890ffffff090f8959999109f98",
  "46f6ee61908c0ffffff2f0880ffffff1f19bf4d4ccc191999195ff1ffffff4ddfcfffffff3b63bf2bf2f2a",
  "f62bffb62b37b73b36ff6ff3b73b33b62fag18/3f73bfffffff2b63f2abeafe2f6ffa6f76f7g12/5d55ddb",
  "ff3bfff119f7911937ff3b37b77b3g12/b999f9ffffff1f11bf5f55ff9911911951f13b33b3g14/44c44bf",
  "f90eb22afcbc8895bf1d14bf0826f32a25b00cg25/cfcccc4f00804f54f4ebafaacf54c4ffffff39ffe169",
  "f091abf2af39f081ffffff29f281abf2f339f2f1ffffff29f081ffffff3ff1bffdfff529f08129f0f12bff",
  "a36df6c5g114/39028f39ff9ffb2aaf39008f79119f2bf2af2b22afff00cfffffff3f22ffffffff3ff1bfe",
  "d64ffffffff294fff2b23af6f75cfffffff191880095cd0abfaafffffff7b3fb309f98f2f3ba21918c2fff",
  "fff293890ffffff1f19bf4d5cd41918c00958f2ab3be24ddcc4fffffffd64f4195195abaaaff900817911d",
  "14df5c42b22a61900c0fffffffd0080ffffff3f11bf4d44c409009089c4f0fbabafffffff"]

/-- Packed bitset 9 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask9 : Nat := sunMask% [
  "ffffff1b00a40b50b4ab22af0f00af5b11b50bf0a43b33b71b00e4ffffff2b00a4ffffff3f33ff4f44f41b",
  "11b50b40f42b33a64f55ffffffff998f8f095f9fef6fef898f8f591f9f09ff8f6f6fef1f0fcfffffff290f",
  "8fffffff9f9fbf4d4fcf090f8f094fff2b3faf4d5fcffffffffb22b2095090ab22afffffff5911914df4c4",
  "6f66e61900c0g20/99bf4d44c40ff0800940f0ffffff4d54c4ffffff5f4ff4095fb0af2faf090fa17f3fb3",
  "4dffef2b2fa2190fe0fffffff9ffbfffffff9f9fbf6f6fe6898fa8194ff02b2fa24d5fe4ffffff3b11f13b",
  "5191bbbbbf3f11917b1191fbf1913b33b33b11d1ffffff3b1191ffffff3f11bf7f55d53b11913b51f13b33",
  "b37f55f5g12/0b5090ab22af0b00815f11910ff1803b33b3fb00f1ffffffab8888ffffff1f11bf4f44f40b",
  "008f0b40f02b23a25f54c4ffffff19008009f090fb32af09f081ffffff4ff4c42b22b2g24/1f11bfcdcfcc",
  "89888f0940f0ffffff4d54c4ffffff39c0896dd5ddabefaff9d08979d19929f08f2be2aa39c0c8ffffff29",
  "c08fffffff3fd1bffdc4ccg12/2bf3aa6ff6eeffffff191080095090ef76ef09108159119109f1806f76e6",
  "g13/91f80ffffff1f11bf4d55c40910800950f03b33a25f54c4ffffff19808009f090aba2af09808f59919",
  "109f0802ba2a2f980c0g18/1f91bf4dc4c509808f09c0f02ba3a2fdd4c5ffffffffefefabfabffb22af2b2",
  "2afff33bf2bf2af2b23ag13/3bf2afffffffbfbbbf6f66ef2bf2bfffffff3b23af6f76efffffff190fd209",
  "f1dfababefffffff5911d309f1c22b23f2g12/2901ffffffff1f1fffffffff0901c21941f22b23e24d55c6",
  "ffffffff62ef2ff2ffaf62ef2f62ebff73fb2ff2eb2f62ea3f62faffffffff62efffffff3f7fff6f66ef2f",
  "63ea2f6ffa2f63ea6f76efffffff3b32b22bf2b2ab22ag13/2bf2b22b22a23b22e2ffffff2b22a2ffffff3",
  "f3fbf6f66e62b22b2efeefe2b23a27f77f7g12/2f72f2afaaff0f00f17ff3ff0ff0f0ff22f21f00f0fffff",
  "fff22f2g12/4f44f49f9ff90f40f02f23ff6f76ffffffff194090095090abeabf09409159519109f0912bf",
  "2b21940d0ffffff294090ffffff1f5fbf4d5fd40940900f40f0g24/2f72b2afbaaf0d10f15d119f0df0f02",
  "f32a21d10cfffffff2d109fffffffff11bf4d54cf0d10f14d5ff42f33a24d54c4ffffff1b11ff1b51b1g12",
  "/5b11b10bf0a02bf2b2fb10e0g18/1f11bfff54e4ffffff1b51f12b33a24f54e4ffffff19f1913bf3b3bbf",
  "3ff19f19159f1915df5d53bf3b319f1f1ffffff39f191ffffffbffbbffdf5d519f19119fff13bf3b3fdf5f",
  "5ffffff590f88495f99fb2faff90f89591f9949ff986b2fbb590fc8ffffff690ff9ffffff5f1fbf4d4fcc4",
  "91f88595ff9ffffff5d5fccffffff192480097490ff37bf0924815935f109f48f3b26a21f34c0ffffff292",
  "480ffffff1f35bf4d64c40934900964f02b2fa34df4c4ffffff5d4ff4095890ffffff090f8159199109f98",
  "06f6ee61908c0ffffff2f0880ffffff1f19bf4d4cc4191991195ff1ffffff4d5fcfffffff3b63bf2b72b2a",
  "f62bffb62b37b73b36ff6ff3b73b33b62f2g18/3f73bfffffff2b63b2abeafa2b6fb26f76f7g12/5d55d5b",
  "bf3bfff119f5911913ff3b33b33b3g12/b999f9ffffff1f11bf5f55df1911911951f13b33b3g14/44c44bf",
  "f90eb22afcb88895bf1914bf0806f32a25b00cg25/cfcccc4f00804f54f4ebafaa4f54c4ffffff39ff8129",
  "f091abf2af29f081ffffff29f0812bf2f339f0f1ffffff29f081ffffff3ff1bffdfff529f08129f0f12bff",
  "a36df4c5g114/39008f29ff9ffb22af29008f79119f2bf2af2b22afff00cfffffff3f22ffffffff3ff1bf6",
  "d44ffffffff294fff2b23af6f55cfffffff191880095890abfaafffffff7b3fb309f98f2f3ba21918c0fff",
  "fff291890ffffff1f19bf4d5cd41918800958f02b3ba24d5cc4fffffffd44f4195191abaaaff9008159119",
  "14df5c42b22a21900c0fffffff90080ffffff1f11bf4d44c40900900940f0fbabafffffff"]

/-- Packed bitset 10 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask10 : Nat := sunMask% [
  "ffffff7ffff7ff7ff6ffffff2ffffffb3fb7ffffff3b3fb73b2fe6ffffff2bffeeg12/6f6ff6g12/ab3fa6",
  "eg19/5fffff7fefabffff5b1fbfffffff7fffef1f0fcfffffffab4f8g13/6f6fefffffffffefff2f3faf6f",
  "dfcg126/dg12/7g11/abffff1dg28/6g12/dg23/bf7ffff55ffffffff3ff7bf7fffbfffffff7bb7ff3f35d",
  "fffffff7ff5dg15/7g12/5ffbf3fbf7fd5g16/5ff5ef3faf6bffag20/b8ff5ffffffebc9cg13/4f6cf6fff",
  "fffffefffebafaefffcecffffffbdg12/3fff3g17/2f2g33/cddg10/dcfffffffff6ddfffffffff39f3fff",
  "fd5fffffffffbffff79d5ffffffff6fe7eeb9e7ccffffff29c1eg15/cdeg13/2ff3ee6ff7eeffffffb9fff",
  "dg12/abf2af5d13b5ffffff6f7ee6g13/b5f84g12/dd55d5fffffffff5f5fb33b67fd4c4ffffff3dfbb5ff",
  "fff5bfb3bfbbfbbf7dd7f5ffffff3bbfb7fd93f5g25/df7f5fffffffff7f53bb3b7fff7f5g19/bbfffafff",
  "afffbfbfffffff3fbg15/3bffag13/6fefeg14/bbfff6fffeffffffffbfff7fff5ffbbbfffffffff5975f7",
  "ffffff3f37f7g12/29edg27/de5f73f37f76df5feg15/6ffef76ef2ffaefff73ffffffff2f62fe3f62feg2",
  "4/ef66efffffffffefff2fe3ef6ff7efffffff3ff3b7fff6f7abbag20/6fe6e7bfaaefffffff3ff3b7g12/",
  "6f66e7ffffffffefffefefeg22/efefffffffffbff7ff7g10/2aff7f45f6ffffffff6ff6g12/5f7ff7ffff",
  "ffffe5f76fefff6ff6ffffffffbffbbg10/afffffffffbffbfffffffabf2b63b7af6ffffff7f73bg13/6f7",
  "ff7ffffffffe7f7g27/6feffbaaffff2fffd91bg10/3bffd5fcffffffffd509g16/ccffffffffddffdfffb",
  "aefdd5ddffffff7bf3ffff5df5g12/5f1bffffffff6bfff6fb50f7g26/57f4ffffffffddfdebbbfe7fd5f5",
  "ffffff7ff7f5fff7f7fbg23/bf7b759f1fdffffff79f3d5g13/df5fffffffffdfff77ff3fffff5f5ffffff",
  "7bff9ffffffffb3faffbffaffdffbfffffff6b2fbff92fcdffffff694ffdg12/efefeg20/ddfcg15/7ffff",
  "fffffebffa7d9bfffffffff7f6fe65f3fc4ffffff796ff6g37/dffc4g17/effffff2bffaffbfbb7ffffff6",
  "feee63bbae6ffffffefeeeeg12/6feeeeg18/7g127/55ffbff3fffff3bg13/7ff7bg15/d9g29/5ff3f33bg",
  "16/7f5fffff4fb33ffffffff5bf1f5ffffff6f33f65bf1g26/cfcdfcg11/defefffefd5f4ffffff39fffff",
  "ffcfdabf2bf3bf7bg13/abf2ffb9f2fdffffff29f08dg25/df5fdfbffaf6dffcdg114/bffbdffffffffbfb",
  "bf3bf3bf7d5fffffffff3b73ffff51dfffffff7ff7g15/d75fffffffffdffff3f33bffff5dfffffffbfffb",
  "fff5g17/7fbfffffffaf3fff999fefffffffed7g15/cddg15/ab3fefedffeg109/"]

/-- Packed bitset 11 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask11 : Nat := sunMask% [
  "g24/effffffbg10/bbbfbffbfffeffffffbbg34/ebffaeg28/efabfffffb9g17/afffffffffebefag31/ef",
  "bfafffffeg151/abg47/dg142/efffefebffag20/bg10/ebg19/dg14/ebffaffffeeg21/bfffbg55/dg10/",
  "dcg21/b9g17/bg16/efefeefbeffeffffffefefeg15/ddg14/efffeeg12/bbg16/abffbfdf9fffffffffef",
  "fefeg13/bffbeg27/dfffbffbffffeffffffffbfffbfffffffbfbfbg19/bfbfbg51/bfbg35/eg13/bg17/b",
  "bffag50/bg10/bbbg23/bg15/eg32/dg38/bffeg14/bffefeg78/effeg20/efeeeg45/eg59/aeffffeg11/",
  "eg30/dffefeffffffeffffffffbfffbg20/bg10/affebffbfffeg10/bg63/bfaffffeg18/bg17/bg16/dg1",
  "0/dfffffffag37/dg11/ebfffffbfeg41/dffebg21/dfffffffbg23/bffbffbg11/bg19/dfffffffffdg23",
  "/bffbffffffffbbfaffbffag13/ebafbg13/efeg43/eg25/ebfffffbbg11/efeeffbg10/beffeg40/eg25/",
  "abffaffbg17/bbefeffffffefeeeeg243/dffffbg20/dfffffffbbg10/bg48/dffdg42/affebg19/affeg1",
  "4/affeag28/dffffffafffffeg115/bg12/bffbfbbffffffdfffffffffbbg37/dfffffffffdg22/bfffbg3",
  "1/efffffffbfffffffffeg19/dg15/ebbfefffffeg109/"]

/-- Packed bitset 12 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask12 : Nat := sunMask% [
  "g52/eeg78/efffffdfdg17/dfffffffffefeg29/efffefffffeg273/dg83/eg35/eg35/eefffeeefffffff",
  "dg72/dg21/eg12/dg36/efeefdefecffffffefefeg15/dg19/eeeffffeg24/efffefdfdg12/eeeg16/eeg2",
  "9/dfffffffffefeg11/dg41/dg29/dg11/dg180/eg65/efffeffffeeg16/eg50/efffeg159/eeffffcffef",
  "fffffffeg33/efefffeffeg23/eg23/efffffffeg76/effffffffddg16/ddfcg10/eg27/ddffdg108/eg22",
  "/dg37/dfffdg37/dg38/efffffeg77/eg25/efffffdg13/efeeffffddffffffffeffeg40/eeg24/eg19/ee",
  "fefffffeffffffefeefeg269/dg18/dffffdg59/defefffeg231/dg20/ddg19/dg38/dg65/ddfeg47/efff",
  "ffeg109/"]

/-- Packed bitset 13 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask13 : Nat := sunMask% [
  "ffffff7ffff7ff7ff6g14/7ff7ffffff7f7fb7ffffe6g26/7ff7g16/b6g239/dg12/7g17/3g68/7fffff7g",
  "12/bg16/7fffff7g11/7g29/7ffbfffbg24/7g10/eg77/eeg20/3fff3g17/7f7g35/dg21/7g19/dg17/dg1",
  "1/efeeffeffcffffffbffbg16/dg20/efffffeg114/3ffffdfffffdbfbg21/3fbfbfff93fdg27/7g11/7ff",
  "3ffbbffff7g22/bfffffffag15/bg19/bg37/7fffeg12/7fff7ffbfbfffffffff5f77f7ffffffbfbg15/bg",
  "32/7g13/eg20/7fefffffefff7g11/efffffeg29/7g179/2bffff57f7g26/7g12/7g11/7ffffffffbffbg1",
  "1/ag20/bff2b6bffffeffffffff77bg58/efeffbaafffffffff9bg16/5fcfffffffff7fbg17/dfffffffff",
  "dg32/7g12/7ffbffffffff7ffff6fffbg29/7f7g15/bfe7ff7ffffffff7ff7fdfff7g29/7b77ff3g13/7g1",
  "5/7g14/7ff3g14/7fffbfffffffff3fefffffag13/7f2fbfffffeg53/eg15/7g15/dg13/efee7f7fd5ffff",
  "ffff7g43/e6g17/effffff3fffaffffbf7g14/bae6g176/d7ffbff3g20/7ff7g50/3ff7bg16/7f5fffffdf",
  "f3fffffffff5ff3f5g12/7ff3g53/7f7g226/dg11/bf3fffff7f5fffffffff3fffffff7fdg27/7g243/"]

/-- Packed bitset 14 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask14 : Nat := sunMask% [
  "g34/bg13/bfbffeffffffbg35/efffaeg270/bg93/bg13/bg51/bg25/efffffefffeg33/dg29/efffefffe",
  "ffffeg22/bg57/dfdg11/cg21/bg25/dg15/bfeffcffffffbfdg17/dg15/efffeeffffeg115/bg11/bg16/",
  "dg64/bg31/efffefffffbg29/bg41/eg19/bfbg111/eg71/eg17/bfffbfffffffafbeg38/bfffbg27/eg65",
  "/dg27/dg17/effffffffeffffffffbg121/beaffffeffffffbg27/dfdg17/dfffffffffdfffffffbg37/dg",
  "20/eg44/eg22/dg36/dffffdg11/dg52/bfffffffffbfafffffefffffbg17/ddffffffffdffdg38/dfcg33",
  "/bg15/dfffdcg52/cg25/efffeg19/bfbefeg281/dffffffffbg27/dg29/dfdg23/dg241/bfffffffffdg1",
  "9/dg53/dfffffffbfffbg23/bg13/df9g29/dg15/efffefffffeg109/"]

/-- Packed bitset 15 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask15 : Nat := sunMask% [
  "ffffff7ffff7ffffbfaffaafffffffff7ff7g14/efe7g30/bffbf7ffebffafffa77f7fffffffffbfffffff",
  "5fffffffffeg17/7fffff7fdfffffffffefeg29/efff2fffff6fdg12/7f7ff55d5g57/dfffff5ff7ff7fff",
  "ff5ffffffffdf75f5g14/5ffdafffffffbfffff7g15/3feffag18/bg19/effbeffffeff7ffcffffff3ff3f",
  "bff55f5fffbff3f33b37fffd1ffffffffb3bbffffddffffff7ff7ffffffff7ff5ffff7fd53ff7b3fff1ffb",
  "fffb7g22/d5g42/efffeg16/df5g11/eefffe6fffcecfffffffff3f7fff392ff32bf3ff2bbg12/aff7f2g2",
  "4/bff3bfffdffdg11/9ffffff4f57f5fffffffffbffffdddfefefeffffbebg12/efefeaffeffaffffffefe",
  "feg15/ddfdg16/eeeffffeffffff3ff3f3ffffffef76ef6f33ab5f7fffffffff6f77e6g16/e6ffffff3ff5",
  "ffff55d5fff6a2fff5f83ff7b75f54cfffffff3ffff3fffdf7bfbbfffffbbg13/3fb7b3ff9ff1g18/3ff1f",
  "ffff5f53ff3fffff1fd3fffb7fff5f5g20/2fffafbfffff7g11/2g35/7fff2g17/eg16/7ffffffafafffff",
  "ffff5f5ff3ffffff2f27g14/6fefffffffff3g14/7eg15/5dcefffffffffbfffff2ffef6fef3f7aebg12/2",
  "fe3ef3feffbffffffffe6g16/7fff6g10/b2ff3ef7f77g130/eeffffbefbg14/23ffbf8ff0g26/7fffbfff",
  "fbfff1f9aff3ffeff6g22/eaff2ff2b7fffffbffffffaff3f23ffff6g18/3fffbfff7ff7fffffffff3feg2",
  "8/b2afbfafffffff7fdfdfffffff2fffa2bf9fcfffffffeg15/bfffffdg12/c7ffff7ff5fd5g14/7ff7g12",
  "/7f7ffbffffff7ff7f6ffbfe2g18/7ff7fffff7f7fffffffff7fb6ff3e76f76efffffff7ff7f3fff3g11/7",
  "b3g15/3b37g11/7ffff7fffffffffbfffff7d57ffff3fffffb7ff3g18/bfffff99ff3fffff3faf5fffdbff",
  "ffff6f2fbb7fafeeg18/7fffffffdfffeffffag12/7f7feeg16/ddffffffefffffdg15/ee7fffd5ffffffe",
  "fefffffffff7g11/6fffffffeffeffffff4fffc4g15/9faffffff2f7fff5ffff3ffffff7f6ff6fffff2fff",
  "fff6feef6ffffff3fffffff7fff3ffbfbfffffbg32/efffff7ff7ff7g11/7ff3g36/effffaffeffeeffffe",
  "ff7ff7g14/d5ddbff3bfffb3bf7fdfd3g10/bbg24/3ff9bfffffffbfffb3fff1f93ff7b7g17/7ffff99ef2",
  "3bfefffbb5fffd1g48/6ff7f6fffdfcefffbfcf55f7g16/99affbafbfffbbg12/effffbfffffbffffffeff",
  "feg18/daffbbffffff9afffafffffddg114/bfffffffff9fffafbf3f3fff7f5fdg15/efdfffffff7g11/3f",
  "ffbfff7g15/3fffbfff7g125/55d7fffffffff7f77f5fd7ffffff7ff7f77fdfd7fffffffff7f7fffffffff",
  "5ffffddff7ff7f7fff5g14/"]

/-- Packed bitset 16 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask16 : Nat := sunMask% [
  "ffffff7g25/7g19/eg69/5fffffffffeg17/7fffff7fdfffffffffefeg29/efff7fffff6g130/deg29/7ff",
  "ffeg42/eg26/5ffffffff7fffff7g14/7ffffffdfffffff7ff7g29/5g30/d5g46/eg16/df5g11/eefffeef",
  "ffeeeg11/7fffff7ff7eff7g22/6g32/dffdg18/6ffff7g14/dddg11/eg15/efeeffeffeffffffefefeg15",
  "/ddg18/eeeffffeg24/6ff7ef5f7fffffffff7f77e6g16/e6g27/5fcfff7ff7ff6ffffffff7ffff7fffdf7",
  "g24/7ffff7fffff5g27/5f5fffffffff5fd7ffff7fffff7g20/7g11/7g11/7g57/eg16/7ffffffeg11/5f7",
  "ff7ffffff7f7g15/6g45/eg16/7ffef7fff7ffeeg13/7ff7ff7g14/7g32/6ff7ef7ff7g131/efffffeg16/",
  "efffffcff6g39/5fdefffffeff6g23/eg23/7f67ffff6g26/7ff7fffffffff7feg29/7g14/dg14/7ffdfdg",
  "42/dfffff7fffff7g14/7ff7g12/7f7fffffffff7ff7f7ffffe7g27/7f7g12/eff7ef6ff6eg46/7f77g11/",
  "7ffff7g15/7dg16/7g28/7fffffffef7g11/7f7g61/eeg16/dfffffffefffffdg15/ee7fffd5g48/6fffe6",
  "g15/dffffffff6fffff5ffff7ffffff7f6ff6fffff6ffffff6feef6g14/7g149/dddffff7fffff7ff7ffff",
  "7g57/5fd7ff7f7g23/dff7fffeg70/cefffffeff7f7g16/ddeg41/efffeg30/defffeg131/dg13/7f5g27/",
  "7g19/7g15/7g227/"]

/-- Packed bitset 17 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask17 : Nat := sunMask% [
  "ffffff7g25/7g19/eg69/5g27/7fffff7fdfffffffffefeg39/efdg17/7g107/5g17/7g15/7g47/eg45/dg",
  "17/dg29/dg41/dg47/eg31/efffffffffeg21/7fff7g55/dg21/cfdg17/dfdg27/efffffefffffffffefeg",
  "17/dg21/eg25/7fffffffff7f7g39/7fffffff7fdg13/7g17/7g35/7g53/7g149/7f7fffffffff7f6g15/6",
  "g11/7g55/7fffff7g17/eg17/eg37/eg159/efffffcg45/efffffeg145/dg17/dfdg51/dfdg15/7g15/7f7",
  "fffffffff7fffffffffeg47/efeg53/7g11/7g21/dg45/7fffff7fff5fffdfffffff7f7g27/7fffffffdg2",
  "5/eg47/ef7g11/eg11/7g29/eg29/7f7fff5g11/7f6g15/7fefffffffff7fffffff7g53/7fffff7g63/eg2",
  "5/dg15/7g41/7g23/7g31/7g75/efffffcfdg99/efffeg131/dfffffffff7fff7f5fdg25/7g11/7fffffff",
  "7g15/7g227/"]

/-- Packed bitset 18 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask18 : Nat := sunMask% [
  "ffffff7g11/bg13/7g19/eg43/bfffff7g19/5g33/7fdg11/eg33/bfffffffdg17/7g69/7g17/dg23/bfff",
  "ffffbfffff7g15/3g23/bg207/eg41/eg21/3fff3g47/bfffffffdg21/7fdg17/dg29/efeg15/efeg15/dg",
  "57/5g33/efffffff3fffffffffdffffeeg13/5fffcfffffff3g11/bfbg21/bfbfffffbg21/7g11/7g11/3g",
  "31/bfffbfbg17/bg39/7g41/bfbg21/bfag27/3g50/effff7fffff7g17/eg17/eg179/bg21/bf9g45/bg13",
  "7/bg11/7fdfdg13/bf9fdg51/dfdg15/7g15/7f7g19/eg49/7fffeg83/dg45/3fffff3fff5fffdffffffff",
  "f3fff7g53/7fffeg31/dg15/ef7fffdg19/7g11/7g17/5fffcg25/3f7fff5g13/6g27/3g157/dfffbg11/7",
  "fdg63/3g31/3fffffffffdg71/dg23/bfffffbg39/eg31/bg139/bfff3f3fff7f5fdg25/7g19/7g15/3g13",
  "3/dg33/7fdfdg27/dg27/"]

/-- Packed bitset 19 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask19 : Nat := sunMask% [
  "ffffff7ffff7g20/7ff7g16/e7g46/b7g20/5g33/7fdg53/dg128/dbg29/3g23/bg34/dg52/dfffffff7g1",
  "1/7g23/bg28/5g83/effffecg20/3fff3g22/eg24/bfffffffdg21/7fdffdg14/dg29/efeeffeffeg26/dg",
  "20/efffffeffffff3ffff7g15/bff5g11/7ff7e6g17/7ffffff3ff7fffff7d7g16/b77ff7cfffffff3ffff",
  "7fffff7bfbffffffbbg13/3fbfb7ff9ff5g18/3ff3fffff7f5fffffffff3ff3fffb7fff7f5g20/bfffbfbg",
  "17/bg74/7ffffffbfbg21/bfag27/3g44/bfffffaffff7fffff7aeg15/e3g17/7g16/7g18/3fffff7g136/",
  "beg16/23ffffcffcg26/7g12/3fffff7fffff7g44/bff3f63ffff6g18/3fffbg16/3g31/6ffbfbffffffff",
  "fdg14/7ffdfcg23/bfffffdg24/7g14/7ff7g12/7f7fffffffff7ff7f6ffffeg19/7ff7fffff7f7fffffff",
  "ff7fffffbff7ff7efffffff7ff7fffff7g29/3b77g11/7ffff7g15/7g14/7ff3g18/bfffffffff3fffff3f",
  "af7g11/7f3fbf7fffeg49/7fffeg18/dg12/dg15/ee7fffd5g38/eg13/c6g15/bfeffffff3fffff7ffff7g",
  "17/6g176/d7ffbg74/7ff3ff7bg18/7ffffffff3fffffffffdffff5g66/dfd7f7g238/bf3f3fff7f5g19/d",
  "fffffff7g11/3fffbfff7g15/3fffbg223/"]

/-- Packed bitset 20 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask20 : Nat := sunMask% [
  "ffffffffe6e7ff72f7ffffbfffffffff73b7g14/7fe7g21/bg11/bf7fff2fffff3b7ff7g236/effffbffff",
  "fafffffbg29/bg11/bg24/effffeg10/bg17/bbfffffbg10/bg42/bg11/bg22/7f5g27/7f7g16/dg22/6ef",
  "fff6fffff7feffffecg15/afeff3fbffff2g16/7ffeg27/3bfffffddg20/7ffcg14/dg12/affffdg11/eaf",
  "efffffcffffffffdfdg15/dffdg17/effffeefffffffff2g17/bg36/9g10/7fffff7d7fff686fff6ffffff",
  "b6ffffc7g116/eg11/3fbfffaafffff3bfffffffff23g18/bg15/77fffffabg10/7ffff7feg12/7fffffff",
  "fbg23/ag42/7ffffeg11/7g11/77effffeffff7fffff6eefff77g10/77feg32/7ffffff7efff7ffffff7ff",
  "ff7g131/bfffffbeg16/23feg32/5ffffffffdff63fffff3g16/73f7g15/2b7fff7b7fffffffff2f6ff7ff",
  "7g10/bg28/3g28/7ff6ffbfbfffffffffdfbg12/7ff1fdfffffffff9f9g11/bfff5fdffffff7ff5g11/7fe",
  "6g14/7ff7g14/7bg11/6f6ffffeg28/7f7ffffffff77g10/7feefffffffff7fffff7g11/3f7fff3f7fffff",
  "ffff3f7g16/9dfffffffffbfffff7d5fff3f7fffffffff3g16/7fbfff5fffff3fffff2fafffffbdfffffff",
  "f3fffffffccg26/dfffffffcg15/7feeffffffffefffff77f5ff7fffffeffffff7fdg11/effffd5g21/7g1",
  "2/dfff67g12/c6g15/afeffffffffafaffffbf5g14/bfe4g21/bbg29/dg123/d7ffffffbg10/3g54/bg10/",
  "3bg15/67f7ffffffff3g12/3f5ffffffff77ffff5g36/7f6ffdffffffffeff5ff7g10/eg11/bfffffbg24/",
  "dg10/bg22/bfdg10/bffffffdg128/bfbfff3fffff5g43/bfff7g19/bfff7g125/57f7ffffffff77f7ff57",
  "f7fffffffff7ffff5fdg22/7ffffdg11/d7g14/"]

/-- Packed bitset 21 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask21 : Nat := sunMask% [
  "fffffffff6e7ff7ff7g14/77b7g17/7g33/bf7fffafffff7b7g256/bg71/eg10/bg17/bbfffffbg10/bg54",
  "/bg24/5g75/eg12/ecg20/3fbg21/7g77/dg12/bffffdg11/ebfefffffcg10/dg15/dffdg17/efffffeg23",
  "6/bfffffbg17/bg43/bg17/eg12/7ffffffffbg23/ag42/7ffffeg25/efffffffff7fffff6fefff7g47/7f",
  "ffffffeg153/bg17/23g43/dfff3g139/effbfbfffffffffdfbg12/7ffffdfffffffffdfdg17/dg24/7g14",
  "/7ff7g14/7g12/6f6ffffeg28/7f7fffffffff7g23/7fffff7g11/3f7g15/3f7g17/dg15/7f5fffff7ffff",
  "fffff3g18/bfffffffff3fffff2fafffffbfffffffff3fffffffcdg52/eg15/7ff5ff7fffffeg25/d5g38/",
  "eg13/c6g15/bfeffffffffbfaffffff7g16/e6g176/d7g72/bg10/7bg16/7f7ffffffff3g12/7f5fffffff",
  "f77g58/dff7g238/bfffffffff5g47/7g19/bg223/"]

/-- Packed bitset 22 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask22 : Nat := sunMask% [
  "fffffffffeeg11/bfffffffff7fbg17/eg34/bfffffafffffbbg257/bg41/bg24/effffeg46/bg79/7g83/",
  "effffeeg15/bfeff3fbg53/bfffffdg39/dg17/dg12/bfefffffeg26/dg20/efffffeg82/dffffe8g11/bf",
  "ffffcg153/bg74/7ffffffffbg23/bg78/eg10/7g61/eg172/bfeg32/7g11/6bfffffbg138/bg11/bg12/7",
  "ffffdg29/dg24/7g14/7ff7g14/7g12/ef6ffffeg30/7ffffffff7g13/eg30/7g15/bf7g34/d7g15/bg18/",
  "bfffffffff3fffff7fffffffbfffffffff3fffffffceg34/cg17/eeg14/7ff7ff7g31/d7g34/dfff6g13/c",
  "6g15/bg19/7g17/6g176/dfffffffbg65/bg11/bg27/3g14/7g14/dg38/6g17/7g22/bg64/bg12/bg135/b",
  "fbfff7fffff5g43/bfff7g19/bg144/7ffdg17/dfdg27/dg27/"]

/-- Packed bitset 23 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask23 : Nat := sunMask% [
  "fffffffffeefff7affffffbfffffffff7fbg52/bfffffafffffbbg329/eg35/bg10/bg42/bg11/bg24/7g2",
  "9/7g39/eeffffeg12/eeg15/bffff3fbg59/dg39/dg17/dg12/bfefffffeg10/dg15/dg20/efffffefffff",
  "ffffeg54/dg17/dffffe9ffffeffffffbfffffdg131/bfffeeg16/3bg34/7fffffffbg17/eg12/7fffffff",
  "fbg23/bg47/eg30/eg10/6eeg59/eg147/bg24/bfeg44/7bg139/effffbg11/bg12/7ffffdg29/dffffff7",
  "g16/e6g14/7ff7g14/7g12/ef6ffffeg30/7ffffffff7g13/eeg29/7fffff7fffffffffbf7g35/7fffbg11",
  "/bg18/bfffffffff3fffff6fefffffbfffffffff3fffffffcg53/eg15/7ff7ff7fffffeg25/d7g34/dfffe",
  "g13/c6g35/7g17/eg184/bg65/bg11/bg27/3g14/7g53/6g17/7g238/bfffffffff5g47/7g19/bg141/7ff",
  "7g22/dg27/dg27/"]

/-- Packed bitset 24 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask24 : Nat := sunMask% [
  "ffffffffe6e7ff7fffffffbfffffffff73b7g17/7g33/bf7fff6fffff3b7ff7g325/eg10/bg24/bg65/bg2",
  "4/5g29/7g39/eeffffeg12/ecg20/3fbg21/7g37/dg21/7g17/dg17/dg11/eafefffffcg10/dg15/dffdg1",
  "7/effffeeg238/bg65/bg17/eg12/7ffffffffbg23/ag42/7ffffeg11/7g11/7fefffffffff7fffffefeff",
  "f7g11/7ffeg32/7fffffffefff7g11/7g131/bg23/23feg32/dffffffffdff7g24/bg24/bg10/bg18/bg60",
  "/effffbg11/bg12/7ffffdg29/dffffff7g32/7ff7g14/7bg11/6f6ffffeg28/7f7ffffffff77g10/7feef",
  "ffffffff7fffff7g11/7f7g15/3f7g17/dg15/7f5fffff7fffffffff3g16/7fbfffdfffff3fffff6feffff",
  "fbdffffffff3fffffffcg51/7feg15/7ff5ff7fffffeg25/d7g38/eg13/c6g17/eg10/effffff7g16/eeg1",
  "77/7g17/3g54/bg10/3bg15/67g10/3g12/3f5ffffffff77g46/dg11/7ff7g238/bfffffffff5g47/7g23/",
  "7g191/dg27/"]

/-- Packed bitset 25 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask25 : Nat := sunMask% [
  "ffffffff4aa5ff7ffcffffffff4befff3fb7g15/af4ffffffff5ffdg14/5ff7fffff5fffeffffffa6ff5g1",
  "19/ebbffffbffffefag29/eeg34/eeg16/eeg22/afffffbfffffbg53/eg17/eg10/7g12/bfffffbfffffbg",
  "16/7g11/7g17/7fffff7g12/bg21/5ff4ff6fffff4fcfffdff5g44/7ff7fffeffff4effffffeffffeecg20",
  "/3fafffff8g53/dfffffeg15/7fefffffffffdbffffd7g11/3ffffd3bg16/7fcffffffffd7g16/d7ddg16/",
  "aefff7eg118/2cffffafdg10/cffff3bdg15/3fdg27/7fffff7effff7fffff3affff6cdg22/afffffag35/",
  "bg41/eg12/7fff3ffffbg11/77f7g51/7ffff67g10/77feffffffff6g11/6fffff6fffff7g20/eg26/7fff",
  "fffffeff6g23/76f7fff6ffffaebg40/7b7g21/6f7ffeg11/77f7g15/afeffaeffff9g24/bfdg26/5fffff",
  "fffdff76fffff7fffff6g10/73f7ffffffffeebfffffffff77b7g15/eg10/77bg24/eg32/7ffeffbeafff1",
  "3ffff93bg17/dfffffffff57dg17/dffff6fdff5g23/77ffff7bf7g14/7bg17/aeg27/77f7ffffffff77ff",
  "fffbeeff77f7fffffffff7ddfff7g11/3f7g21/3fdg11/5g15/7f5fffff5fffffffff3g16/6fafff5fffff",
  "2fafff2fafffffbdg16/cdffffffff9ffdg17/dfffffeg14/7feg15/7ff5ff7fffffefcg23/d5ffffffff7",
  "g26/5ffeg13/c4ffffffffeffffffff6ffffffffbfaffffff7g16/e6g52/eg123/d7fffff7g40/9g17/d7g",
  "17/3bg15/46f5ffffffff26g11/3f5g15/2g28/dg11/deg10/56f7g225/2ag10/eafffffffff57g17/2cg1",
  "0/7g16/77g10/dg11/77cg217/"]

/-- Packed bitset 26 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask26 : Nat := sunMask% [
  "ffffffff5aa5ff7ffcffffffff7fffff3fb7g17/4ffffffff5ffdg14/7ff7g16/a6ff5g241/eg11/bg71/e",
  "g10/7g12/bg11/bg28/7g36/bg135/bfefffffeg77/efffffffffdbffffd7g16/d7g17/7fcffffffffd7g1",
  "6/d7dg17/eefff7eg118/2eg17/effff7g17/3g29/7g11/7fffff3affff6cg29/eg35/bg41/eg12/7g20/7",
  "7f7g56/e7g10/7ffeffffffff7g17/6fffff7g20/eg26/7g11/eg23/7ff7fff6ffffbebg40/7b7g26/eg12",
  "/7f7g15/efeg74/7ffffff7fffff6g10/77f7g20/77b7g26/77bg60/effbeafff77fffff3bg47/dfffffff",
  "ff5g24/7fffffff7g15/bg47/7f7g21/7g11/7ddfff7g35/3fdg11/5g15/7f5g32/7fafffffffffbfafff7",
  "fefffffbdg16/cdffffffff9ffdg40/eg15/7g37/d5g52/c4g17/eg10/effffff7g17/eg52/eg123/d7fff",
  "ff7g40/9g17/d7g17/7bg15/5ff5ffffffffbg12/bf7g15/bg28/dg11/dg11/5ff7g225/bg12/bffffffff",
  "f5g18/3dg10/7g16/77g22/77dg217/"]

/-- Packed bitset 27 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask27 : Nat := sunMask% [
  "fffffffffee7ff7ffeg14/7fb7g17/6g35/7g10/b6g250/bfffffbg71/eg29/bfffffbg65/bg21/5ff5fff",
  "fffffeg60/effff4eg12/ecg20/3fefffffeg77/eg15/dg17/dg20/cffffffffdg17/dg20/effffeg119/e",
  "ffffeg12/effffffdg15/7fdg27/7fffff7effff7ffffffbfffffcdg64/bg41/eg12/7fff7ffffbg11/77f",
  "7g51/7ffff67g13/eg20/6fffff6fffff7g20/eg26/7g38/7g51/7g25/7ffeg14/7g26/bg65/7ffffff7g1",
  "7/3f7ffffffffeg12/7b7g26/77bg60/effbfafff3fffffdfbg17/dfffffffff5fdg17/dfffffffff5g29/",
  "7ff7g14/7bg18/eg27/77f7ffffffff77g13/7fffffffff7fdfff7g35/7g13/dg15/7f5fffff7fffffffff",
  "3g18/bfffffffff2fefff2fafffffbdg16/eg53/eg15/7ff5ff7fffffeg25/d5ffffffff7g26/5g16/c6g1",
  "7/effffffffbfaffffff7g16/e6g176/d7g83/7bg16/7f5ffffffff2g12/3f5g15/7g28/dg23/dff7g238/",
  "bfffffffff5g19/dg27/7g243/"]

/-- Packed bitset 28 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask28 : Nat := sunMask% [
  "ffffffff7ee7ff7ffeffffffff7fefff7fb7g15/ef6ffffffff7g17/7ff7fffff7fffeffffffb6ff7g241/",
  "bg11/bg53/eg17/eg35/bg65/bg21/5ff5ff7fffff7g60/effff5eg12/ecg20/3fafffffeg77/eg15/dg17",
  "/dbg19/cffffffffdg17/dffdg17/effffeg119/cg17/effffbbg16/7g29/7fffff7effff7g12/cg23/ag8",
  "3/eg12/7g20/77f7g56/e7g10/7ffeffffffff7g11/7g11/7g47/7g11/7g23/76f7g51/7g25/7ffeg11/7f",
  "f7g89/dff7g23/73f7g21/7b7g26/77bg57/7ffeffbfafff7fffffdfbg47/dfffffffff5g29/7ff7g14/7g",
  "18/eeg27/77f7ffffffff77g10/7g12/7ddfff7g11/7f7g21/7g13/dg15/7f5fffff7g26/7fbfff5fffff3",
  "fefff6fefffffbdg16/cg53/eg15/7ff5g34/d5g35/5g16/c6ffffffffeffffffffeg10/effffff7g16/ee",
  "g52/eg123/d7g83/3bg15/47fdffffffff3g12/3f5g15/7g28/dg11/dg11/5ff7g238/bfffffffff5g19/d",
  "g27/7g23/7g219/"]

/-- Packed bitset 29 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask29 : Nat := sunMask% [
  "ffffffff5aa5ff7ffcffffffff5feg24/4ffffffff5ffdg14/7ff7fffff7fffeffffffa6ff7g241/ag65/e",
  "g17/eg101/bg137/efffffcg53/dfffffeg17/efffffffffdfffffdg38/cffffffffdg19/dg17/aeffffeg",
  "118/ecg17/cg22/7g29/7fffff7effff7fffff7efffffcg23/ag83/eg12/7g80/e7g10/7ffeffffffff7g7",
  "1/7g35/7ef7g51/7g23/ef7g17/7g92/7ffffff7g16/7g13/bg39/77g58/7ffeffffafff5g55/dffff6fff",
  "f5g133/ddfff7g13/7g21/3g13/dg15/7f5g32/7fefff5fffffffefff7feg23/cfffffffff9ffdg40/eg15",
  "/7ff5g34/d5g35/5g16/c4ffffffffeffffffff6g10/eg24/eg52/eg123/d7g46/9g36/7bg15/4ef5g39/b",
  "g40/deg10/5ff7g226/bg11/bg29/dg27/7g11/dg11/7fdg217/"]

/-- Packed bitset 30 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask30 : Nat := sunMask% [
  "99df8fa9988cg12/cfddcc899d8eeffeeeffffffafbfaeff98fc89988cc9988cffffffcfdcceg12/899c8c",
  "ebfeaeg108/988f8faaaebeffffffaaefaaa88d88ccddcceefeeeffffffabaeaaffccf8898c88889f8g20/",
  "ceccf888c88d8ac8898ffff88f8f8ffffffaafeaaccfdecc8f9a8eafaafffffffaffaaafff8ffffffff88f",
  "8a8ffffffaafeeafffffffcfcefccfceff8fea8fffffffbbbbbffffffbfeeaaaaabfaaaffaag12/aaaaaaf",
  "fffffeffeeebbbbbffffffffaeefafffffffeeeefaeaaaaeaaefa9a8f8feeeeeeffffffaaaeaaaa89888a9",
  "988afaaaaffffffaaafabff8afa8b88f8fa9889ffffff8aeccafffffffecccf8a888fcfac98f98f9f8baf8",
  "fffffffebafaf999f8f89ff8fefefefffffffafffafffcffff98f8f9fdfbfffffff8bdfcffffffffdcfcff",
  "fffffd9ffafffffff888988g12/8af9888f998faaafaaffffffaaafaaff89f88989afc8f988ffffff8acdc",
  "ffffffffeefefaf8988eaafab9fff9f8f8f98ffffffafaeba8f8998af9999afaabag14/88f8ff8898cf989",
  "8ffffffbfddd9ffffffffcddf8fa898ffaeba988f8f888a8fffffffaaafba8c8b88889b89aaaaafffffffa",
  "aabaaff8bf8g18/aaeeeaffffffffdecf8f8a88caae88dcffcfecffccffffffaeffaa8cff888eff98aeffa",
  "ag17/99dff8c8fff98ffffffceffccg12/9dffb9eeffaabaafff8888f8ffffffaaaefad889f8afbffaeeee",
  "feffffffaaaafeff88f8c988ff8f98f8ffffffcecdfcfffffffcccff9999f9c88cfc98cf9f8889bfffffff",
  "fafeba888f9f889f9aaaaebaffffffafaabaff88fcffffff88989fffffffceccdcfffffffcccdf8c889fca",
  "fcd9988f8f8c9888ffffffaaeeaa8889888fbff8aaaafag14/88f899f999f8988fffffffaaccc8fffffffc",
  "cfcfffffffcffc88df8f9fc8899ag12/c88f9ac99f9aeaaebaffffffeaaabbff88faf9889acc98bbffffff",
  "dadcdafffffffcccdfccccdecf8c9affcf8fac8c8ag18/a8998aaabaaag14/cfffad888ag12/aacccaffff",
  "ffffccdfa9888ef9bf9bdf8f9fffeeefffffffffaeaacf8998dff988efaaaag14/98facf898acfb898ffff",
  "ffcffcc9ffffffffcccfef9888cf8e88dcff8fc8f988g18/c8f98deafaaafffffffaffaafff8f8c9f8f8d8",
  "f89cfffffffafcc8fffffffcfccfc8f888d9fd9f98cfafccccccffffffaaaeaa888988ffffffaaaeaaffff",
  "ffaaabfaff88fc8988c8999f99ffffff8aecf8fffffffcfdcf8c8888e88e88fecfcfaaafaeffffffaabfaa",
  "889f8888ff98afafafffffffaaafabff8ffc898f8f889f8cffffffeaefeafffffffddfdfa88f88c88f88f8",
  "8fffc8c9dg13/d999d9c99fc8eaabeaffffffeaabeaff89ffd989c8c899ccffffffcbcdc8g12/c889f8dac",
  "dc8dfcfef8f88aaffffffffeeeeefcdeecf9bfaefeeeeffffffafaafaff9ffb8f88ae9f99bbffffff8fcce",
  "ag14/98facf8daa999f9f99999ffffffffbbfbbb9999fddddffbbbbbbffffffbbbfbbff99fbffffff99999",
  "bffffff9bdddbg12/999f9bdd9f9b9f9f9faafafag24/aaaafaffffffaaaaeaff88f8898888f99888fffff",
  "f9bdddffffffffccccf888889c88d899e8f8fceccccfffffffeaeaa8e998faeffaaefeeefffffffbfbbbff",
  "f8af88fc8a8ae9888ffffff8eccc8ffffffffcecfae88a8cf8e88ffff9fbfff9fffffffbfffbf9ff99f9ff",
  "f9fbffbbfffffffbffffffff9ff9ff99ffff99fffffffbg14/ddffff99fdffddf9bff8fc98d88ffffffabe",
  "eba8f8d98f99d88abaeaaffffffabaeaaff9dfd89cf88cf9c8cffffff8bdcc8fffffffddddfffffffd98d8",
  "8fd9f9fbbffbbffffffbbffbb99fdf9999d99bbbfbbffffffbbffbbff9dfb999d99999dd9ffffff9bfdd9f",
  "ffffffddddfffffffd9ddd99a8faf8c88a8fffffffaaeaa8cc9a8eabbafaeaaaaffffffaeafaeff88f8cdc",
  "cec9999b9ffffffaaccecfffffffdddfff8a8fac88ca8g108/"]

/-- Packed bitset 31 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask31 : Nat := sunMask% [
  "999f8f89988cg12/cdddcc89998eeffeeeffffffabbfaeff98fc89988c89988cffffffcfdcceg12/89988c",
  "ebbeaeg108/988f8faaaebaffffffaaafaa888d88ccddcceefeeeffffffabaeaaff8cf8898c88889f8g20/",
  "ccccf888c88d8ac8898ffff88f8f8ffffffaafeaaccfdec88f9a8aafaafffffffaffaaafff8ffffffff88f",
  "8a8ffffffaafeeafffffffcfcefccfceff8fea8fffffffbbbbbffffffbfaeaaaaabfaaabfaag12/aaaaaaf",
  "fbffbeffeeebbbbbbfffffffaeefafffffffeeeefaaaaaaeaaefa9a8f8feeeeeeffffffaaaeaa8a89888a9",
  "988afaaaaffffffaaafabff8afa8b88f8fa9889ffffff8acccafffffffecccf8a888fcfac98f98f9f898f8",
  "fffffffabafaf999f8f89ff8fefefefffffffafffafffcffff98f8f9f9fbfffffff8bdfcffffffffdcfcff",
  "fffffd9ffafffffff888988g12/88f9888f998faaabaaffffffaaabaaff89f88989af88f988ffffff8acdc",
  "ffffffffeefef8f8988eaafab9fff9f8f8f98ffffffafaeba8f89988f9999afaabag14/88f8ff88988f989",
  "8ffffff9fddd9ffffffffcddf8f8898ffaeba988f8f888a8fffffffaaafba888b88889b89aaaaafffffffa",
  "aabaaff8bf8g18/aaeeeaffffffffdecf8f8a88c8ae88dcffcfccffccffffffaeffaa8cff888cff98aeffa",
  "ag17/99dff888fff98ffffffceffccg12/9dffb9eeffaabaafff8888f8ffffffaaaefa9889f8afbbfaeeee",
  "feffffffaaaafaff88f88988ff8f98f8ffffffcecdfcfffffffcccff9999f9c88cf8988f9f8889bfffffff",
  "fafeba888f9f889f9aaaaabaffffffafaabaff88f8ffffff88989fffffffceccdcfffffffcccdf88889fc8",
  "fc99988f8f889888ffffffaaaeaa8889888f9ff8aaaafag14/88f899f999f8988fffffff8accc8fffffffc",
  "cfcfffffffcffc88df8f9fc8899ag12/c88f9ac99f9aeaaabaffffffeaaabbff88faf9889ac898bbffffff",
  "dadcdafffffffcccdfccccdecf8c9aff8f8fa8888ag18/a8998aaabaaag14/8fffa9888ag12/aacccaffff",
  "ffffccdfa9888af9bf9bdf8f9fffeeefffffffffaeaacf8998dff988efaaaag14/98facf898acf9898ffff",
  "ffcffcc9ffffffffcccfcf9888cf8e88d8ff8fc8f988g18/c8f989eafaaafffffffaffaafff8f8c9f8f8d8",
  "f898fffffffafcc8fffffffcfccfc8f888d9fd9f988fafccccccffffffaaaeaa888988ffffffaaaaaaffff",
  "ffaaabfaff88f8898888999f99ffffff8accf8fffffffcfdcf888888c88e88fccfcfaaafaaffffffaabfaa",
  "889f8888ff98afafafffffffaaafabff8ff8898f8f889f88ffffffaaefeafffffffddfdf888f88c88f88f8",
  "8fffc889dg13/d999d9c99fc8eaabeaffffffeaabeaff89ffd989c8c899c8ffffffcbcdc8g12/c889f8d88",
  "dc8dfcfef8f88aaffffffffeeeecfcdee8f9bfaefeeeeffffffafaafaff9ffb8f88aa9f99bbffffff8fcce",
  "ag14/98facf8daa999f9f99999ffffffffbbfbb99999fddddffbbbbbbffffffbbbbbbff99fbffffff99999",
  "bffffff9bdddbg12/999f9bd99f9b9f9f9faafafag24/aaaafaffffffaaaaaaff88f8898888f99888fffff",
  "f9bdddffffffffccccf888889c88d899e8f8fceccccffffffbeaeaa8e998faefbaaefeeefffffffbfbbbff",
  "f8af88f88a88e9888ffffff8eccc8ffffffffcecf8e88a8cf8e88ffff9f9fff9fffffffbfffbf9ff99f9ff",
  "f9fbffbbfffffffbffffffff9ff9ff99ffff99fffffffbg14/ddffff99fdffddf99ff8f898d88ffffffaba",
  "eba8f8d98f99d88abaeaaffffffabaeaaff9df9898f888f9c88ffffff8bdcc8fffffffddddfffffffd98d8",
  "8f99f9fbbffbbffffffbbbfbb99fdf9999d99bbbfbbffffffbbffbbff9dfb999d99999d99ffffff9bddd9f",
  "ffffffddddfffffffd99d99988faf8888a8fffffffaaeaa8889a8aabbafaaaaaaffffffaaafaaff88f8cdc",
  "cec9999b9ffffff8acce8fffffffdddfff8a8fac88ca8g108/"]

/-- Packed bitset 32 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask32 : Nat := sunMask% [
  "99ff9ff9dfbdg12/dfffdd9fff9g17/bfffdffdbfbfffdbff9dg10/dg13/ddfffdfbffbg217/b8g17/efef",
  "ffdffeffdfdbfeffebg10/ebffffcffffffffa8ffafffffffabffeg14/cfceff8ffbg113/ag17/efefffcd",
  "df9f99efefafffffffefafbbffaffbefcffdffffcfffffffefefebffffffffdfdfffefefffafdffbff9g20",
  "/dffcffdff9fefffeg21/9f8fbfffbfffffffffdfdffffffffddfcg11/bffffffffb9db9g12/dffdcdffff",
  "ffbaafafffffffffafbbff8dfdff8fafd8fd8g20/eefefffcdcdffffff9fff9f9fbfbdg20/bf9dbfbfbg21",
  "/af9deffebfffffffbfffdfffffffffefdfdfecddfffffffcffcffddg10/efffffdffcdfdfffdffeeeffff",
  "fffffefffffcffdg32/dfffffcefffeefffdfffdffffffdg18/9fffd9efffag18/9ffff8dcfff99g24/dff",
  "ffdffffbfbaffffbbbffbg24/effeffffffffeebffffffeffefbg40/efffffeg22/eg11/efeeg16/eeg33/",
  "eeg10/effffffffaf9fffbdg12/dffdcdbffffffffeg17/dffbfffddg12/bfffcdg10/eg11/9g116/ddg28",
  "/bbeeg21/dffbg13/acfdbg13/dccdff9bfdfffffbg30/befafag15/befbefefabeffffbffffffefffebff",
  "ffffffeffffffefffffffffefffffbg29/ag11/eg29/ag11/efffffefeg123/bbg22/dfffbffbg14/bffbf",
  "fdff9fffd9g23/ddffffdfffdfffffff8g29/dfffdfag11/efffbg12/eaffddfffffffbffd9g17/dfbffdg",
  "22/eg10/bffbffeeg16/bffbbfefbfbfffbbffffffffeffbg20/efffbbfffffbbg16/dfdffddddffbbbg11",
  "/bfffff9dffffffff99fdfffffffffbdg16/ddffffd9g119/dffdg22/bbefeg11/bfbfffdfffefffbbefff",
  "fdffffffffcfd9ffffffffcfdfffcffdff9f9g221/bfffffbg21/bfbfffbfbg15/bfffffbfbg43/9bffbf9",
  "d9dbg21/bfbfbeeeag16/efbffcfef9bfdbbfffffffecfeffffffffddg10/dcg111/"]

/-- Packed bitset 33 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask33 : Nat := sunMask% [
  "d9ff9ff9fffdg12/dfffdddfff9g17/bg17/9g11/dg13/ddg227/ag17/efefffdfffffdfdffeg20/cfffff",
  "fffaag11/bg19/eg225/bg23/dg10/eg29/bg24/ddg127/9f9ffffdg22/9dbg29/efffbg23/dfdfecddg13",
  "/ddg16/dffedfffffdffeeg10/efffffcffdg32/dfffffceffffffffdg10/dg28/ag30/bg24/dffffdffff",
  "fffaffffbbfffbg24/effeg17/eg51/eg22/eg11/effeg17/eg33/eg20/ag19/dffdcg28/dg24/cg11/eg1",
  "61/eg39/eg31/bg30/befefeg16/effffffffeffffbg10/ebg15/eg231/bg23/dg21/bfffffdfffffffbg2",
  "3/dg17/9g35/bg11/efffbg12/eag11/bfff9g17/dg27/eg13/bffeeg19/bg10/bbffffffffeg28/bfffff",
  "bg17/dfdffddddfffbg18/dfffffffffbbg11/bdg16/ddg128/dg22/bbffeg13/bg27/efd9g274/bfffffb",
  "g67/dfffbf9fddg26/bfeeag16/effffffffbfffbbg20/dg123/"]

/-- Packed bitset 34 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask34 : Nat := sunMask% [
  "fbffbffbg22/bfffbg17/bfffffffbfffffffffbg254/ag17/efefffdg31/cffffffffa8g11/bg19/cg120",
  "/bg17/efefffcddf9f9dg14/afbfffafffeffffdffffdfffffffefefefffffffffdfffffefeffffffffbg2",
  "3/dfffffdg34/bg24/ddg22/bddfdg12/dfffcdg20/afbfffdffdffdfafd9fd8g27/cdcdg10/9f9ffffdg2",
  "0/bf9dg28/9deffebfffffffbfffdfffffffffefdfffecddg13/ddg16/dffedfdfffdg14/efffffcffdg38",
  "/ceffffffffdfffdffffffdg22/dg24/dffff8dcffffdg24/dffffdfffffffbfffffbg41/efffffffeffeg",
  "48/eg22/eg32/eg33/eg20/efdffffdg12/dffdcdg27/dffffffddg16/cdg10/eg233/bg59/ag17/eg16/e",
  "g15/bg71/bg143/bg59/bg41/8g47/eg16/eaffddg29/dg62/bfffbfffbfbg13/eg28/bfffffbg17/dfdff",
  "ddddg16/bfffff9dffffffff99fdg10/dg16/ddg125/dffdg44/dfffffffffeffffdffffffffcffdg17/dg",
  "330/dbffbf9dddg47/effffdfef9bfdbg145/"]

/-- Packed bitset 35 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask35 : Nat := sunMask% [
  "fffffffbdfbdg16/ddffffbg27/bg38/dfbffbg236/efefffdffffffffbg16/ebg13/eeg10/abffeg20/8f",
  "fbg242/dfffffdg30/bg28/dg130/9fbfbdg20/bfbdg26/af9deffeffffffffbg20/cddg13/ddg16/dffcf",
  "fdg67/efffeg15/dg52/adg40/bfffffffffbg41/bffffffeffefbg69/eg66/eg22/bg20/dcdg34/ddg318",
  "/efffafeg11/efffeg16/eg231/bbg53/bg209/bfffbfefbg15/eg34/bbg16/dfdffdddg17/bfffffbg40/",
  "dfffffd9g119/dffdg38/bg29/cffdffffffffcffffffffdff9g229/bg103/9d9fbg21/bfbg27/cfeg38/d",
  "cg111/"]

/-- Packed bitset 36 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask36 : Nat := sunMask% [
  "fffffff9fffdg16/ddffff9g32/bffbg26/dfffdfbffbg236/efefffdfffffdfdbg22/dffffffffaaffbff",
  "fffffabffeg20/8ffbg242/dffcffdffbg29/bfffffbg20/dffdg11/bg115/9ffffdg22/9dg28/bfeffeff",
  "ffffffbg15/dfdffcddg125/dg23/bg34/bbg34/bg12/bg45/effeg71/eg66/eeg21/bg20/dcdg27/dg36/",
  "eg11/9g116/ddg70/bffdg14/dfcdff9g39/bg28/bfeffffbg10/ebffffffffeffffffeg255/dfffbg17/b",
  "fffffdfffffffbg169/eg37/bbfffbfffffbbffffffffeg23/eg10/bg17/dfdffdddg23/dfffffffffbbg1",
  "1/bdg16/dfffffddg122/dg22/bbg16/bg11/bg15/efd9ffffffffeffffffffdffffbg251/bg79/9ddg57/",
  "bbffbg20/ddg10/ddg111/"]

/-- Packed bitset 37 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask37 : Nat := sunMask% [
  "9bdf8ffbdf9dg12/cfffdd9bffbg15/bfbfffffff8bffcdcfffcdffffffeg17/ebffaffbffbg218/8g23/c",
  "fffdfbffbg16/ebffffeffffffffccfdefffffffaaffeffffffffcfcffeefeeg115/db9f9g13/efbfafeaf",
  "f8ddb9dbdg13/aafbfffaeffebccfffedcddffffffeaefcffffffffedccfeaaeafffbc9fff9fff9g13/bff",
  "f9dg30/efffffffffdfdfffffffffafdg10/dcg10/dg10/9bdd9dg12/8efffdbfbfbg14/aafbfffaffff9c",
  "dafccfdcdffffffeecfcg13/efefafffffafffffff9fdf9dg12/8ffd9dbf9fbdg21/effffcf9dcfdcddfff",
  "fffbfdfdfffffffffcfdfffaebfffbefffeffef99dfbfffffffabbfbf8cff8f99fffdg13/eafbfffag36/e",
  "cfefaeaffabeffdeffeffdfffdffffffaeffffccffedffffbg25/9fffadfffffdg31/effefbbbffffbg10/",
  "bbbfffffffffbfbg16/abefffffeffebfeffeffeg21/efefffbbffffabeffbaffffbbg11/bffffaafffffb",
  "g47/eg11/efffffeg10/98af8f9ddf9dffffffbbffbf9fffcdg26/aeff99fd9dfcdccfffffffbaefefffff",
  "fffccfcg10/effffcffffbdg15/cfffffdbg17/eeg10/beeffcedefffffffffbg11/ecdffeeeeffffdcfff",
  "fefefbg71/aag30/9f9g15/bfaffffdddfffdbg21/beffffdf9ffffdddg10/cdffffffffdffffffeafffff",
  "ffddffffd9fdg20/dffdg15/afffffffefffffffffcfcfffffffffeg11/cfcffeafefff9fdg111/eefeffb",
  "ffbffffffffabfaffaffaffbffbg14/affbfffffffebefafeeffefffffffeaefeg20/affaff8ag21/dbffd",
  "dfbbg17/bfffffffffd9efcfeeffeg25/eabffffaffcfffefeg19/efffeg21/eeffffbfffefeeeg13/afef",
  "eg23/af999f9f99dd9fffffffffbfbff9fd9fddddg15/bbfbg13/dddddg27/bfbffd9f9fffdg53/bfffbfd",
  "f9fffdddfffffffbfdg12/dffffbfffff9ddfdecfffffdffdfffffffeg10/bg25/afff8fcffdfedffdffff",
  "ffffcffdffffffffcfffefffffff9fffffff9fbfffbfffffffbfffbfffffffdfffbg25/9ffd9fffffdg22/",
  "dffffffbffffddg115/bfffbfffffffbbffbfb9fdg21/bffbffffffffdddfffddddfffffffbbg11/ddddg1",
  "0/ddf9b9fbf9ddfbg21/bfbg21/bfffcdcfefdfdfffffffffaacfeg14/aaffff99fag109/"]

/-- Packed bitset 38 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask38 : Nat := sunMask% [
  "bbffbffbg22/bbffbg17/bfffffffbg264/ag23/cfffffbg19/efffffeffffffffeg11/aag138/bfbg23/d",
  "ddf9fbdg14/bfbfffbfffffdg29/dg17/bg22/dg52/ag12/ddg22/bfdfdg12/dffffdg20/afffffafffffc",
  "feffeffeg27/efeg13/9ffffdg18/bfbfbdg21/effffef9deffeffffffffbfffdfffffffffefdfffeg37/d",
  "ffffffdg72/dg10/dg52/adg42/bbbffffbg41/abffffffeffeffeg45/eg22/eeg65/eg17/dfffffdfffdg",
  "16/cdg34/ddg14/efefffffffffefeg43/dbg47/bg12/ddg20/bg71/aeg30/bfbg29/bg22/effffffbg17/",
  "eg32/bg41/bg29/eg11/efffffeg125/bg101/cg29/bbg31/efeeffeg41/eg23/eg22/effffbfffefeeeg1",
  "5/efeg252/dg44/bg23/cffdg28/dfbg53/dfffdg157/bg42/bffbfffffffffdg28/dddg14/9b9fbf9dg24",
  "/bfbg25/dfcfeg33/eg117/"]

/-- Packed bitset 39 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask39 : Nat := sunMask% [
  "g24/effffffbffbg25/abffeg13/eg17/ebffag248/eg25/eg26/eeg11/cfdg140/efffafeeffcfffbfbg1",
  "4/aafffffffffebccg14/eeeg10/eddffeaafag13/9g13/bfffddg52/efdg10/dcg22/bfdddg37/aeg10/d",
  "cfeg31/efffeg13/9fff9dg20/bfbdg26/ef9dg26/efffffafbg13/dg17/dfffdg97/ag41/bfffag50/bg1",
  "0/bbbg28/abfffffffffeg54/bg11/bffffeeg53/eg11/eg22/ddffddg48/ddfdddg13/eefefffffffffeg",
  "22/bg16/cfffffdbg18/eg11/eeg27/ecdffeeeg15/bg71/eeg48/bfaffffddfffffbg29/9g17/eg17/bg1",
  "3/dbg22/dffdg15/ag29/eg11/efdffeag125/bffbffffffffbbfbg11/bg26/bffbg67/dfffdffbbg17/bf",
  "ffffffffd9ffcg71/eg22/effffffffefeeeg13/efefeg195/df9g15/dg12/dffffbg20/dg68/cffdg42/b",
  "fffbg37/9ffd9g28/dffffffbg121/bg18/dfdg63/ddg21/9fffbg23/bg25/ddg16/eedfeg14/bbg117/"]

/-- Packed bitset 40 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask40 : Nat := sunMask% [
  "fffffffbffbg20/bffbg15/bg10/bg35/bffag257/bg16/eg39/dg146/bfffffdfdf9fbdg56/dfffffffbg",
  "13/bg17/ddg54/dg10/dcg21/bbfdddg12/eeg23/aag10/9ddg16/dfdg13/efffefffffeg115/9dg10/abf",
  "fbfccffcfddg17/eg46/efffaffefeg20/aeffffceffeg35/bg38/effeg19/bg31/bg40/eg40/eg66/eg22",
  "/bfffbfffffffbbg40/bbffbg27/eg12/eg26/cg66/edfffeefffffffeffffffffbg123/affffdfffffdbg",
  "27/df9g17/dfffffffffdfffffffag13/dbfdg20/dffdg15/ag46/eafffffffdg117/bg11/bffbg11/bg14",
  "/bg11/bg77/bbg28/9ffdg31/ebffffffffcg29/eg22/eg54/eg171/dg17/dg38/dg68/dffdg12/effffff",
  "fdg229/bffffffffbffbg69/dg12/ddfffffff9fffbg23/bg26/ddg17/dg16/afffffdg112/"]

/-- Packed bitset 41 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask41 : Nat := sunMask% [
  "fffffffbdfbdg16/dffbffbg15/bg298/cfffffbffbg16/ebg13/eeg10/aeffeffffffffdfdg255/dg54/d",
  "g10/dcg22/bddbdg22/bg14/aafffffafffffcfafeeffeg29/eg13/9fffbdg12/cffddffffffdg21/effff",
  "ef9deffeffffffffbg15/dffffeg15/ddg15/ecffcffdg17/eg44/effffeeffeg15/dg52/adg92/bffffff",
  "effeg71/eg66/eg22/bfffbdg16/cg31/bfffddg50/dg21/dg31/effffffeg21/eddfffefeffffdfffffff",
  "ffbg71/ag56/ddffffdbg29/9g17/cdg15/eg15/bg41/ag17/eg11/eg17/efeg123/bg41/bg89/bbg31/ef",
  "eeffeg35/dg29/eg27/bfffefefeg15/efeg189/bfffbfdg15/bfdg12/dg10/dfdfffffffffdffdg44/bg2",
  "3/cffdffffffffcg11/dg229/bg41/bfffffffffdg15/bg13/dddg11/dfffffff9fdfbg21/bfbg27/cg16/",
  "acfeg21/dg111/"]

/-- Packed bitset 42 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask42 : Nat := sunMask% [
  "ffffffff99bdg14/ddeefb9fbg15/bffefffffffbd9g33/bfcacfffeeeg118/bfffffffeeffffefefeeg18",
  "/bbaffeffffffbfbfbg26/efffffbffffffefeeffffffbff9fffffffffefeeffdfffffffbbg13/bffag26/",
  "bg14/dfffffffffcfeeg223/bfbfbg11/efddffcg33/bf9g13/9fffdffffffffdeg13/efffffffbf999dg1",
  "2/eefdffff99bg13/baaffeffffffb999bg14/bffdg13/efff8ceeefeg115/9ffbdfffffffeeffffccffcf",
  "d9fbbg14/eg28/bbg16/effa8fcefecg12/dffffffeeffefdeffeeg34/bdg12/dg24/effeeg50/abfeg37/",
  "eefffffffffeg24/effffedcfdffddg17/effeg37/ecfffefffdfffffddffffffbf9fddg16/cg31/bbf99d",
  "g25/edfffffffffeffecdffffffdffddg67/dfffdffffffffcdcffccfcfeefeeffffffffbg56/bg14/bbg1",
  "7/bfbg29/eefcfddfedff9bg43/dfffddffffffffddffeffaaeg230/bg17/dfdffdfffdg13/bg11/99fdg3",
  "8/ddfddffffffffdfdg42/efffffffddfdg31/ecfffdffcfccffffffbfbg19/eeg18/bfaffeg24/bg23/ef",
  "ffeg169/9b9fdg13/9fffdg10/dffdffd9fdffddfffffffffddfdfffffffffeg28/bbg31/dffffffffceff",
  "efffffffdg229/bg21/ddg14/bbg12/ddg14/bg13/ddg10/dddfffffffbf9fbg11/effffffffbbfbg14/ee",
  "g10/ddg15/bbg17/affffdccg111/"]

/-- Packed bitset 43 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask43 : Nat := sunMask% [
  "ffffffff9fbdg19/bffbg15/bg11/dg38/dg228/bffdfffffffffefefffdg22/bffeg26/bg14/dffffffff",
  "fcfeg224/bfbg13/effdffcg33/bf9g17/dffffffffdeg250/effffecffcffdg17/eg49/efffefeg13/dg1",
  "2/dg39/bdg12/dg24/eg54/bg148/eg22/bg21/cg31/bfffddg39/edg10/dg72/dffffffffcddffdefcfff",
  "ffeffffffffbg71/bbg50/eg10/dbg47/ddffffffffdffffffeg232/bg22/dfffdg13/bg12/9g41/dg67/d",
  "g32/dfffdffffdfffffffbfbg19/eg21/eg225/bf9fdg13/9g27/dfffffffffdffdg38/bg32/dffffffffc",
  "g11/dg229/bg21/dg15/bg13/dg15/bg14/dg10/dfdfffffffff9fbg21/bfbg27/dg15/bbg17/efffffddg",
  "111/"]

/-- Packed bitset 44 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask44 : Nat := sunMask% [
  "ffffffffdfbdg16/efffffbg18/effffffffdg37/aeg231/dg38/bffeg294/efdfffcg53/dfffffffffeg1",
  "3/efffffffbfddg14/effdffff9dbg13/bffffeffffffff9dbg17/dg13/efffaeffffeg115/9g11/efffff",
  "dfffcfdg65/efffaffffecg19/efffffdfffeg35/bg41/eg133/eg67/efffeg71/bfffbg40/eg11/dg82/d",
  "fffeffffffffeg131/eeffffdfefffdbg47/dfffffffffdfffffffaeg257/dg26/9g41/dfdg54/eg10/dg3",
  "1/efffffffffcg29/eeg23/eg52/eg171/9g37/bg15/dffdg71/dffffffffcfffefffffffdg229/bg21/dg",
  "59/dg12/ddg217/"]

/-- Packed bitset 45 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask45 : Nat := sunMask% [
  "ffffffffdfbg15/dfeg24/effffffffdg37/aeg124/bg95/eg23/eg83/eg239/efffffcg33/bf9g17/dg23",
  "/eg227/dg17/dg77/dg107/eg281/bg41/eg11/dg71/dfffffffffdg145/efffdffeg52/dfffffffffdg29",
  "3/9g151/ceg28/eeg23/eg52/eg171/9g19/dg17/bg15/dg83/deg10/dg229/bg81/dg13/dg217/"]

/-- Packed bitset 46 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask46 : Nat := sunMask% [
  "ffffffff9dg17/dg22/bg48/dg230/bffdfffffffffefeeg25/bffeg51/efeg224/bfbg13/effdffcg33/b",
  "f9g17/dffffffffdg24/9g41/bg11/9fbg14/bg20/effeg137/dffdg50/bg26/dg25/dg39/bg38/eg54/bg",
  "40/eg44/dg62/edg13/dg106/effffffffdg75/dfffffffffdfffdefefffffeg81/bg50/efcg57/dg249/b",
  "g53/9g41/dg67/dg32/dffffffffdfffffffbfbg19/eg247/df9g19/dg17/dg15/ddg11/eg28/bg41/dg27",
  "9/bg57/dg217/"]

/-- Packed bitset 47 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask47 : Nat := sunMask% [
  "ffffffffddfdg15/dddff9fbg15/bg11/bffffbffbfffffffffdg18/dfdg228/bdfdfffffffffefeefecff",
  "fffdfdbg13/affeg14/aafebfffffffabffeg20/cfeg243/dffcg33/af9fffffbg11/dffffffffdefcg236",
  "/ddg10/effffecffcffddg66/efffefefffffffffdfffdg52/bfffffbfffffffcfffedg19/eg12/bg10/ef",
  "ffffeg22/afbg27/eg35/ddg16/ddffdfdddg34/eg23/eeg13/dfffffffbg20/dcdfffffdg28/dg29/dg10",
  "/cdfffffffdddg21/dddg23/eg34/ccfffdeffffffcfffffffffbddg23/dg27/afcg15/abdfdg14/dfddg3",
  "1/efffdfdffdg26/cfef9feffeffffffffcfffcfffffffffeffffffcg230/bbbg22/dfffdg12/bg13/9fff",
  "bbg154/bg21/eg31/afefbfbfffbfffffffafffeg16/eg14/d99dg15/dfdffdddg15/bfbfffffbffffffff",
  "fbbg12/dg16/dfffffddg10/bg41/eafffffafff8f8g15/9fdfdg23/dg12/dg38/bfffffbfffefffbg15/e",
  "fddffffffffefdg235/bg23/dfbfbg13/bg11/dfdfdg13/9g15/dg11/dffffffffd9g13/effcffefffbfbg",
  "27/efffbbffbfffffffbacfeg20/dcg111/"]

/-- Packed bitset 48 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask48 : Nat := sunMask% [
  "ffffffffdffdg17/dg37/bffbg30/dg241/efeffedg40/eeg10/efffeg20/cg245/dffeg35/bfffffbg20/",
  "dffcg348/dg66/efffeg140/dg16/ddg41/eg23/eg14/dfffffffbg20/dedg76/dg116/ddg53/eg19/dg14",
  "/dfddg31/eg35/efefbfeffeffffffffefffcfffffffffeffffffcg446/bg53/bfefbfffffbg28/eg15/bg",
  "17/dfdg38/bbg12/dg16/dfffffddg122/dg68/efddffffffffeg237/bg71/bg36/ddg13/effdffeg33/ef",
  "ffbbffbg32/dcg111/"]

/-- Packed bitset 49 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask49 : Nat := sunMask% [
  "ffffffffdffdg16/ddffdfbg15/bg50/dg228/bg12/efefffdffffffffbg13/bffeg26/abffeg20/cfeg24",
  "3/dffcg33/bf9g17/dffffffffdefcg237/dg10/effffedffcffdg67/efffefeg13/dg52/bg13/cfffedg7",
  "4/bg124/eg23/eg22/bg20/dcg35/dg29/dg10/edfffffffffdg82/cdfffdeffffffcfffffffffbg71/abg",
  "52/efffdfdffdg30/9feffeffffffffcfffcg16/cg232/bg53/bg159/bg21/eg31/bfffbg17/eg193/bf9g",
  "15/9fdg25/dg12/dg38/bg29/effdffffffffeg237/bg41/bg13/dfdg13/bg15/dg11/dfffffffff9g13/e",
  "fffffffffbfbg68/dcg111/"]

/-- Packed bitset 50 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask50 : Nat := sunMask% [
  "ffffffffddfdg15/dfdg20/bg48/dfdg228/bffdfffffffffefeefedg22/bg30/bg23/cfeg243/dffdg33/",
  "bf9g26/dffcg401/bg18/dg49/eg106/ddffdg38/eg23/eg14/dg28/ddg65/dg10/edfffffffdg85/dfffd",
  "effffffdfffffffffbg72/bg52/efffdg37/effeg12/dg16/eg232/bg53/9g159/bg21/eg237/bffffffff",
  "fdf9g19/dg36/dg71/dg246/bg41/bg11/dfdg31/dg11/dg217/"]

/-- Packed bitset 51 in the quad geo3r08pos y certificate. -/
noncomputable def certificateQuadGeo3R08PosYMask51 : Nat := sunMask% [
  "ffffffffdffdg17/dg71/dg241/efeffedg52/efffeg20/cfeg243/dg38/9g26/dffcg415/efffeg103/eg",
  "53/ddg41/eg23/eg14/dg28/dg77/cdfffffffdg85/dfffdeffffffdfffffffffbfdg51/bg17/efffdg14/",
  "dfddg31/eg41/effeffffffffcfffcg16/cg230/bg41/bg13/dg159/bg21/eg35/bg17/eg50/dfdg69/dff",
  "fffddg52/eg10/bg17/9fffdg23/dg12/dg70/ddg10/dg235/bg41/bg13/dfdg13/9g15/dg11/dg23/effd",
  "ffeg37/bbg35/ddg111/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R08PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R08PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g3240/"])
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R08PosYMask2
private noncomputable def m5 : Nat := (sunMask% ["g3240/"])
private noncomputable def m6 : Nat := (sunMask% ["g3240/"])
private noncomputable def m7 : Nat := (sunMask% ["g3240/"])
private noncomputable def m8 : Nat := certificateQuadGeo3R08PosYMask3
private noncomputable def m9 : Nat := certificateQuadGeo3R08PosYMask4
private noncomputable def m10 : Nat := certificateQuadGeo3R08PosYMask5
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := certificateQuadGeo3R08PosYMask6
private noncomputable def m13 : Nat := certificateQuadGeo3R08PosYMask7
private noncomputable def m14 : Nat := (sunMask% ["g3240/"])
private noncomputable def m15 : Nat := certificateQuadGeo3R08PosYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo3R08PosYMask9
private noncomputable def m16 : Nat := certificateQuadGeo3R08PosYMask10
private noncomputable def m17 : Nat := certificateQuadGeo3R08PosYMask11
private noncomputable def m18 : Nat := certificateQuadGeo3R08PosYMask12
private noncomputable def m19 : Nat := certificateQuadGeo3R08PosYMask13
private noncomputable def m20 : Nat := certificateQuadGeo3R08PosYMask14
private noncomputable def m21 : Nat := certificateQuadGeo3R08PosYMask15
private noncomputable def m22 : Nat := certificateQuadGeo3R08PosYMask16
private noncomputable def m23 : Nat := certificateQuadGeo3R08PosYMask17
private noncomputable def m24 : Nat := certificateQuadGeo3R08PosYMask18
private noncomputable def m25 : Nat := certificateQuadGeo3R08PosYMask19
private noncomputable def m26 : Nat := certificateQuadGeo3R08PosYMask20
private noncomputable def m27 : Nat := certificateQuadGeo3R08PosYMask21
private noncomputable def m28 : Nat := certificateQuadGeo3R08PosYMask22
private noncomputable def m29 : Nat := certificateQuadGeo3R08PosYMask23
private noncomputable def m30 : Nat := certificateQuadGeo3R08PosYMask24
private noncomputable def m31 : Nat := certificateQuadGeo3R08PosYMask25
private noncomputable def m32 : Nat := certificateQuadGeo3R08PosYMask26
private noncomputable def m33 : Nat := certificateQuadGeo3R08PosYMask27
private noncomputable def m34 : Nat := certificateQuadGeo3R08PosYMask28
private noncomputable def m35 : Nat := certificateQuadGeo3R08PosYMask29
private noncomputable def m36 : Nat := certificateQuadGeo3R08PosYMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo3R08PosYMask31
private noncomputable def m37 : Nat := certificateQuadGeo3R08PosYMask32
private noncomputable def m38 : Nat := certificateQuadGeo3R08PosYMask33
private noncomputable def m39 : Nat := certificateQuadGeo3R08PosYMask34
private noncomputable def m40 : Nat := certificateQuadGeo3R08PosYMask35
private noncomputable def m41 : Nat := certificateQuadGeo3R08PosYMask36
private noncomputable def m42 : Nat := certificateQuadGeo3R08PosYMask37
private noncomputable def m43 : Nat := certificateQuadGeo3R08PosYMask38
private noncomputable def m44 : Nat := certificateQuadGeo3R08PosYMask39
private noncomputable def m45 : Nat := certificateQuadGeo3R08PosYMask40
private noncomputable def m46 : Nat := certificateQuadGeo3R08PosYMask41
private noncomputable def m47 : Nat := certificateQuadGeo3R08PosYMask42
private noncomputable def m48 : Nat := certificateQuadGeo3R08PosYMask43
private noncomputable def m49 : Nat := certificateQuadGeo3R08PosYMask44
private noncomputable def m50 : Nat := certificateQuadGeo3R08PosYMask45
private noncomputable def m51 : Nat := certificateQuadGeo3R08PosYMask46
private noncomputable def m52 : Nat := certificateQuadGeo3R08PosYMask47
private noncomputable def m53 : Nat := certificateQuadGeo3R08PosYMask48
private noncomputable def m54 : Nat := certificateQuadGeo3R08PosYMask49
private noncomputable def m55 : Nat := certificateQuadGeo3R08PosYMask50
private noncomputable def m56 : Nat := certificateQuadGeo3R08PosYMask51

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [7, 25256, 58943, 82185, 59014, 59062, 76937, 79223, 59104, 49925, 82737, 51444, 8324, 8351,
    185592, 70025, 74614, 51687, 76677, 69972, 165421, 20318, 31900, 79247, 74649, 51910, 79299,
    76730, 82789, 92340, 32735, 79317, 33269, 28499, 203229, 29103, 35615, 82818, 33472, 31816,
    39401, 129302, 48435, 593, 391, 8655, 33308, 70552, 59453, 36502, 180596, 32352, 79644,
    120010, 231933, 157533, 92709, 70714, 74739, 76858, 60019, 80235, 144183, 131066, 131082,
    85508, 230685, 28586, 76761, 96180, 60373, 36593, 26361, 76875, 60429, 36544, 102907, 1156,
    59604, 129316, 82911, 131097, 229255, 150993, 52340, 102680, 80522, 82928, 131020, 80802,
    276702, 80240, 31961, 36730, 84873, 131132, 82849, 107527, 92420, 216254, 32382, 228254,
    33259, 118198, 39527, 82949, 75076, 9190, 70577, 1003, 74848, 70804, 27680, 131107, 145634,
    31982, 151332, 131382, 145716, 119849, 151933, 223915, 11748, 122096, 77263, 110743, 54492,
    11183, 26618, 110843, 116231, 70693, 142237, 131142, 300546, 83114, 131270, 248343, 146724,
    131402, 131284, 163800, 21773, 77930, 75261, 26472, 83535, 36773, 53465, 131408, 172280, 2300,
    211240, 32520, 223058, 131328, 213131, 129154, 100407, 168834, 108910, 124139, 258750, 77174,
    1918, 32495, 124215, 131254, 83466, 131168, 268318, 261137, 135364, 41214, 50945, 47748,
    224299, 175425, 77488, 116895, 71367, 144503, 189894, 91403, 83449, 197033, 198037, 75269,
    131820, 232004, 263741, 61458, 11325, 130426, 124872, 167143, 54808, 144213, 62159, 83600,
    199243, 131648, 2585, 112318, 93668, 3921, 105207, 83718, 131891, 78124, 120748, 55312, 55348,
    263428, 112362, 61669, 72865, 23581, 279298, 225058, 204941, 26927, 83289, 219492, 169117,
    47690, 121801, 131990, 245646, 131744, 130025, 146515, 76323, 80041, 22836, 26266, 32417,
    12914, 208631, 30639, 112706, 119076, 77939, 40491, 111387, 72698, 180454, 122578, 100802,
    141402, 185139, 132063, 208466, 131628, 124889, 12019, 111447, 37384, 83594, 222644, 184562,
    185195, 206103, 83637, 72751, 29372, 75514, 29814, 33825, 240830, 86539, 34273, 208536, 62260,
    53913, 124406, 103359, 3946, 83702, 80942, 86605, 212178, 131926, 213153, 77622, 81053,
    131669, 175777, 13413, 131708, 22691, 111103, 152331, 13448, 50268, 13954, 77685, 131721,
    26908, 206670, 131962, 138754, 132069, 81116, 12443, 72208, 79722, 83823, 147248, 310594,
    203652, 46477, 51067, 41534, 78256, 12866, 63653, 2965, 77788, 119276, 132021, 146654, 112044,
    27002, 199410, 116760, 261261, 26300, 4753, 232370, 131610, 129978, 26757, 208286, 137854,
    86429, 158541, 120549, 112252, 271079, 212996, 199842, 169385, 13842, 83177, 72759, 222668,
    80730, 53962, 78085, 131881, 40276, 55972, 182183, 80977, 124938, 55342, 194425, 26838, 37066,
    131951, 77702, 151634, 61724, 111130, 224886, 120778, 155313, 97547, 81161, 132117, 112617,
    241274, 63552, 55472, 224975, 71600, 49841, 96897, 75577, 64010, 120842, 132041, 107758,
    41602, 63715, 131785, 125002, 23730, 306615, 291434, 175858, 208683, 103581, 181046, 138040,
    64144, 32601, 91763, 219738, 291905, 30768, 143868, 64232, 132175, 181064, 132197, 108088,
    239539, 164141, 36250, 132230, 199977, 315789, 230314, 109604, 41841, 132271, 105739, 105773,
    245652, 274304, 186286, 64494, 300579, 105786, 5219, 132291, 189990, 200203, 5262, 316532,
    132392, 132400, 132428, 261876, 78393, 50377, 132485, 132508, 326680, 132533, 132546, 322842,
    321303, 200308, 276599, 132617, 65055, 305288]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [280635, 5617, 132697, 317126, 65341, 78437, 225716, 300625, 200534, 65566, 27966, 309982,
    132789, 14996, 164388, 266923, 287649, 132841, 320475, 302327, 98728, 132854, 91883, 200603,
    101171, 65737, 154242, 132867, 139644, 141880, 78453, 27011, 141934, 65865, 198172, 133018,
    308671, 144242, 133107, 133151, 218871, 133193, 117475, 250303, 79509, 308696, 279604, 84280,
    88285, 56264, 233364, 118806, 133248, 312248, 119332, 297068, 266308, 133270, 119358, 263617,
    327735, 269789, 125879, 15700, 133461, 133477, 66639, 308786, 56681, 295316, 238350, 15825,
    113328, 133503, 205474, 201134, 259890, 133504, 133529, 43498, 80101, 122789, 192282, 133574,
    177207, 296251, 133600, 133637, 6853, 66961, 223026, 153272, 120970, 275022, 249028, 88727,
    276935, 16180, 133712, 133734, 195284, 295808, 117659, 273438, 325119, 113572, 190895, 113612,
    133833, 133850, 38152, 126486, 126502, 133872, 133893, 126539, 78688, 31232, 133939, 133974,
    133993, 173179, 165992, 134005, 251051, 215413, 251067, 134016, 134046, 237437, 76493, 89160,
    236428, 187438, 144022, 16654, 134096, 134143, 67824, 78732, 121068, 275248, 89396, 235500,
    67948, 182900, 279839, 137751, 134259, 182973, 314274, 275343, 44155, 180871, 328093, 311894,
    134320, 190199, 153421, 114412, 321950, 259001, 134346, 149297, 114455, 167043, 134355, 50578,
    134386, 44295, 134409, 126947, 244248, 134458, 235505, 68120, 243188, 203992, 134485, 177637,
    223294, 114623, 149456, 243230, 128733, 187755, 78780, 134524, 256210, 251276, 247333, 68277,
    121141, 320148, 247393, 127081, 202006, 231657, 121155, 134582, 134597, 229166, 127126,
    114809, 121184, 134633, 141018, 261469, 149819, 127161, 291245, 121962, 210299, 177921,
    210305, 130263, 130278, 157387, 17812, 115020, 141107, 255719, 117888, 217852, 137111, 74126]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [8082]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 30 m2 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [8082]
private theorem eq3 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [8096, 74523, 75779, 31658, 58966, 32245, 69930, 25370, 28307, 8196, 20169, 25334, 35850, 51696,
    109804, 28357, 69957, 236039, 75862, 226, 345, 8274, 197997, 31878, 175141, 32330, 20480,
    77108, 135305, 8473, 275742, 20541, 129818, 222365, 74596, 80405, 82259, 70093, 49957, 51844,
    76837, 156679, 121701, 20416, 8718, 79208, 32683, 85259, 155083, 52803, 206344, 75070, 26071,
    76004, 110165, 36680, 27537, 50891, 232065, 21535, 110398, 59618, 118246, 84780, 45985, 942,
    9630, 36450, 52418, 36654, 1621, 224220, 60390, 82989, 122343, 71050, 85438, 296843, 150974,
    119091, 8424, 100727, 110000, 82417, 91346, 28768, 26397, 100740, 198651, 141248, 142674,
    197202, 36691, 137123, 289003, 77235, 36861, 9145, 204141, 109973, 9014, 39510, 116037,
    141316, 124207, 32511, 22960, 102876, 207833, 129893, 156900, 120390, 229115, 174899, 34029,
    206084, 217508, 169547, 166664, 22927, 103547, 1474, 59734, 128309, 32784, 72517, 168902,
    137200, 311367, 75201, 10889, 175411, 120671, 116400, 71829, 26197, 61978, 135340, 110901,
    208065, 110528, 211352, 71142, 112211, 117088, 158036, 13234, 185905, 138666, 37472, 97263,
    138953, 26802, 55379, 191390, 168501, 62443, 112337, 304487, 51217, 213721, 83766, 155281,
    117356, 167352, 77315, 124516, 63507, 232295, 34368, 151762, 12681, 77735, 48704, 77765,
    26278, 146702, 129187, 213355, 131368, 45831, 120060, 10440, 29018, 119158, 138412, 306456,
    11983, 63757, 80680, 224587, 118754, 135437, 135450, 120726, 93134, 107835, 96497, 193486,
    3889, 63837, 13324, 13890, 51361, 12291, 2789, 87291, 280391, 26825, 78177, 121763, 37619,
    111693, 191394, 111696, 63914, 37641, 185965, 26943, 62728, 72990, 135487, 175573, 256945,
    156529, 96732, 112530, 26979, 147688, 169496, 116707, 55491, 83888, 203676, 135497, 37163,
    83976, 37856, 228296, 71660, 186253, 159058, 94274, 225309, 258883, 14294, 221873, 225354,
    205224, 98050, 206212, 42111, 64852, 167465, 309409, 293203, 148073, 312413, 42454, 233070,
    73382, 231590, 257995, 203738, 109270, 15138, 73463, 139761, 144258, 66023, 215040, 216613,
    73601, 192009, 130911, 137888, 66618, 81544, 176959, 300804, 323840, 78569, 143353, 315863,
    67174, 226365, 126309, 259938, 121002, 312289, 275940, 247087, 31190, 293444, 16474, 113814,
    84486, 161089, 126607, 283867, 323919, 67682, 123510, 189497, 114006, 233838, 135632, 296710,
    114101, 312632, 134204, 213220, 307185, 67961, 182932, 165603, 287362, 16995, 303230, 314120,
    121904, 7736, 44425, 273076, 44475, 290049, 306489, 173266, 136534, 262645, 275510, 129256,
    174547, 7941, 177948, 164980, 322968, 57984, 135744, 119578, 210356, 135770]
private theorem eq4 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [8082]
private theorem eq5 : m4 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [8082]
private theorem eq6 : m4 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [8082]
private theorem eq7 : m4 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [25267, 28294, 32213, 32289, 135, 76661, 20581, 25805, 58979, 123723, 31675, 141174, 25519,
    26017, 20276, 286, 289, 49482, 115912, 95703, 123733, 29087, 102382, 82213, 70452, 74681,
    70932, 102737, 173681, 25419, 49502, 75947, 70415, 679, 102386, 11766, 38856, 74715, 59170,
    230875, 48724, 80260, 151208, 287522, 85546, 60267, 118188, 28467, 51828, 104596, 249182,
    26321, 9063, 52667, 9342, 224161, 38899, 217485, 110265, 28793, 48602, 142855, 259532, 2411,
    157928, 119107, 29038, 246354, 62011, 171922, 37072, 87114, 12858, 4728, 20951, 32438, 50743,
    203330, 21130, 25967, 118171, 70840, 137790, 165470, 29478, 189048, 85642, 79711, 158504,
    110670, 94617, 136601, 110776, 116470, 80317, 22384, 23349, 157937, 307456, 36976, 93148,
    208503, 124707, 124106, 23515, 27896, 62449, 72168, 232525, 111145, 12640, 87047, 49110,
    146638, 33363, 286088, 78375, 166267, 261905, 137539, 103695, 220160, 130655, 92906, 34662,
    130191, 243073, 113989, 16861, 57432, 329227, 328505, 76622, 210350]
private theorem eq8 : m4 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R08.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo3R08PosY_c9` for the quad geo3r08pos y case. -/
noncomputable def quadGeo3R08PosY_c9 : List Nat :=
  [25267, 28294, 74523, 32213, 75779, 25354, 32245, 94354, 58966, 69930, 115851, 25370, 28307,
    32289, 58979, 20169, 25334, 123723, 25519, 69957, 75862, 20480, 76661, 286, 28357, 345, 49482,
    38856, 26031, 59170, 20541, 129818, 102382, 36512, 80405, 407, 77108, 95703, 50743, 153979,
    82213, 74660, 74681, 39323, 168699, 76837, 71103, 52667, 25542, 28463, 70415, 39426, 230875,
    121701, 236912, 229223, 28467, 32438, 35878, 52803, 206344, 51844, 109923, 116018, 59696,
    76118, 45984, 8424, 679, 232065, 28692, 28768, 224220, 198743, 60267, 75947, 32683, 59689,
    70932, 52418, 76886, 60390, 100740, 11766, 82259, 48724, 104596, 198651, 141248, 145399,
    82419, 217485, 9777, 74874, 156900, 136619, 259532, 166664, 203330, 26321, 21130, 25967,
    39510, 82989, 241848, 165816, 77395, 61874, 10067, 60757, 124207, 32511, 189273, 79711,
    193443, 11135, 261063, 280324, 30095, 146139, 130774, 217508, 80317, 103547, 249182, 85531,
    109973, 137173, 145975, 29478, 72572, 129893, 116400, 110670, 94617, 61053, 35925, 157928,
    208065, 80598, 214202, 29038, 22384, 211352, 71142, 307464, 71561, 93148, 185905, 50246,
    72168, 77663, 165872, 117419, 124516, 237013, 111879, 171922, 37072, 112530, 48704, 77765,
    87114, 79477, 1037, 217976, 118171, 137790, 28793, 124576, 252125, 83436, 75184, 189048,
    75244, 61286, 61946, 136316, 136244, 11784, 75353, 86371, 96932, 158235, 268350, 166738,
    108915, 80680, 118754, 63123, 36976, 75466, 120726, 29354, 86047, 117088, 75501, 224619, 3635,
    184524, 79971, 35719, 78054, 303787, 3752, 63782, 63797, 158347, 124106, 107649, 107835,
    37472, 63251, 63837, 41403, 241956, 46332, 193816, 23515, 27896, 103000, 103415, 26825,
    168501, 62443, 78177, 51217, 274139, 168409, 236177, 63425, 191394, 131982, 136842, 83766,
    232525, 111145, 136346, 130521, 224922, 37668, 132104, 12640, 87047, 86653, 63507, 219412,
    86081, 96732, 112596, 249871, 151762, 12681, 147688, 49110, 26278, 63610, 186253, 179353,
    324239, 75632, 64439, 221873, 33363, 125255, 182435, 132525, 167465, 261905, 106060, 14738,
    272514, 78419, 325974, 220075, 220094, 106253, 252803, 221912, 301247, 233070, 137539, 103695,
    321560, 220160, 73404, 30982, 144258, 300685, 122683, 215040, 264271, 137888, 269854, 215233,
    66854, 299422, 73669, 121002, 31190, 293444, 197518, 130366, 307110, 67590, 318484, 283867,
    67651, 67682, 136911, 211563, 307185, 57432, 44306, 136496, 311959, 251211, 68143, 290593,
    130858, 297335, 256420, 136534, 305745, 202155, 135758, 127231, 119578, 210356, 68527]
private theorem eq9 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 4, 3) (1, 0, 1)
  quadGeo3R08PosY_c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [74544, 35161, 51, 8293, 184931, 25438, 8260, 144391, 275742, 31675, 189179, 39493, 203160,
    51696, 28368, 85167, 20278, 28718, 76031, 793, 25423, 85213, 82448, 49443, 59232, 76821,
    79210, 49553, 52940, 754, 266596, 79350, 79172, 79843, 20436, 33510, 280072, 100727, 49523,
    47427, 59756, 9014, 1652, 235885, 191000, 37463, 198484, 20678, 59838, 110376, 59734, 70822,
    91346, 36654, 76953, 77120, 173681, 77423, 174893, 61484, 55131, 206436, 197109, 40931, 8562,
    1142, 60124, 1185, 151208, 22166, 48064, 79923, 59898, 165470, 70480, 296843, 1971, 2221,
    40524, 75371, 2360, 29001, 85968, 138670, 206168, 107941, 63912, 259671, 73068, 317855, 30799,
    159121, 84169, 66342, 236532, 266380, 84486, 16610, 198332, 7797, 255620, 46805]
private theorem eq10 : m9 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [8082]
private theorem eq11 : m9 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [31658, 20581, 109804, 8293, 135, 184931, 236039, 70132, 144391, 275742, 189178, 222365, 31675,
    8196, 51696, 49502, 25805, 197997, 29087, 102737, 226, 79210, 82448, 36450, 79843, 888, 20276,
    25423, 100727, 287522, 9342, 104479, 224161, 173681, 59933, 85438, 9630, 36691, 31878, 50891,
    47427, 52637, 36654, 204141, 1621, 85546, 142855, 173720, 71761, 235704, 259143, 117079,
    112381, 20951, 8572, 59838, 165491, 26071, 59734, 91346, 84780, 165470, 39882, 296843, 120060,
    40524, 261632, 136601, 2411, 135340, 110778, 119107, 53541, 3540, 155239, 95491, 124707,
    138666, 97263, 206168, 175363, 221785, 12614, 83888, 252159, 82536, 286088, 250088, 155460,
    203738, 190100, 139761, 236532, 34662, 126607, 243073, 296710, 121904, 165679, 290049, 328961,
    57984, 210350, 127261]
private theorem eq12 : m9 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [25462, 35596, 8293, 135, 70132, 144391, 189179, 197997, 203160, 145128, 8196, 25805, 118667,
    8448, 8539, 85167, 49502, 102737, 35536, 25423, 211195, 79843, 82448, 793, 29087, 49553,
    287522, 266596, 888, 20276, 79172, 76821, 280072, 59756, 59642, 191000, 59933, 85438, 85503,
    33510, 50891, 47427, 110376, 1621, 104479, 48064, 10044, 173720, 77423, 174893, 2411, 110778,
    259143, 53541, 55131, 40931, 13984, 95173, 25827, 8562, 59838, 3092, 1142, 26071, 22166,
    100368, 60444, 165470, 48609, 40524, 136601, 129867, 3540, 95491, 40675, 4055, 116662, 175363,
    12614, 173533, 87174, 83948, 22131, 317855, 30799, 82536, 286088, 155460, 233200, 245239,
    66342, 236532, 113213, 303154, 266380, 136473, 126607, 161172, 243073, 296710, 7799, 46805,
    328961]
private theorem eq13 : m9 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [8082]
private theorem eq14 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [79155, 8096, 207106, 25282, 39161, 74533, 20169, 58977, 36323, 25334, 8182, 33415, 84764,
    82187, 109804, 70025, 74614, 8499, 253, 118948, 82751, 109823, 20371, 141174, 28405, 76677,
    79313, 109839, 8524, 20418, 20541, 8428, 25814, 20868, 32330, 39421, 109855, 32385, 39426,
    20827, 129584, 304249, 183646, 142164, 219219, 135791, 109923, 207697, 93009, 156687, 9228,
    109964, 31916, 33240, 71666, 142674, 118237, 52637, 8959, 91346, 1889, 109981, 96068, 110377,
    82951, 36607, 100729, 21676, 28586, 52803, 110048, 109999, 131105, 76970, 76789, 110284,
    36560, 39527, 1033, 21356, 70817, 110025, 100407, 116107, 28641, 38732, 79952, 76004, 85496,
    80240, 288957, 38880, 92722, 197202, 137921, 27409, 144321, 60267, 28906, 83021, 110122,
    116164, 110288, 224146, 26071, 128311, 28630, 110214, 71037, 39626, 110265, 110165, 110065,
    9590, 32456, 80260, 77813, 70661, 82417, 768, 203383, 206508, 84780, 79923, 82662, 221531,
    110042, 110105, 50908, 32412, 110255, 110195, 80541, 110873, 110630, 110422, 116459, 34029,
    301213, 29269, 129355, 271201, 1918, 168090, 1735, 154087, 286539, 29246, 173844, 110762,
    271720, 110778, 123916, 110797, 34036, 301005, 217508, 3540, 110819, 197013, 10800, 219325,
    151824, 72517, 84928, 269358, 11017, 54287, 197005, 110889, 197066, 48123, 110739, 110901,
    110805, 30167, 116264, 146194, 110938, 190604, 22421, 71458, 10623, 29642, 37311, 152193,
    84984, 78005, 71534, 163362, 111418, 91611, 112144, 11428, 2734, 3889, 111049, 87332, 229432,
    111084, 26885, 224882, 112044, 124143, 157683, 91244, 11653, 11033, 137241, 198983, 224299,
    11239, 29602, 10178, 23286, 30245, 111333, 116946, 219602, 172393, 112134, 29714, 11407,
    104720, 86013, 112188, 111445, 110992, 237102, 111481, 112211, 112252, 232398, 2652, 32072,
    53921, 217179, 55173, 103359, 111580, 29879, 152247, 80760, 54082, 78198, 111109, 111674,
    165549, 232525, 13596, 51067, 111228, 29397, 23676, 13669, 41553, 152701, 12870, 118647,
    37797, 41147, 272286, 83888, 112693, 10330, 110677, 246241, 111279, 111286, 22469, 116932,
    86295, 123428, 111305, 230465, 10789, 111315, 112085, 265566, 111381, 11984, 11411, 185860,
    303752, 29749, 36976, 34167, 111500, 142299, 158574, 230754, 86939, 75518, 219403, 112319,
    72757, 30427, 63230, 138932, 3872, 112320, 21965, 96497, 103324, 63293, 111558, 97300, 242167,
    121534, 167352, 83779, 97441, 282770, 117384, 111164, 229460, 111728, 111199, 62720, 169636,
    166126, 111872, 111903, 232295, 145886, 111983, 232178, 4516, 111990, 112662, 63979, 190780,
    112005, 3012, 4684, 172654, 112704, 122670, 12968, 37163, 112063, 217314, 137342, 12108, 2585,
    30361, 34247, 30395, 37046, 23485, 193486, 87291, 224830, 111173, 236984, 111749, 112403,
    112422, 63494, 112453, 112467, 143511, 292562, 36037, 112502, 112512, 112565, 112597, 112617,
    146532, 253393, 112649, 80041, 23649, 37103, 107758, 146654, 77792, 13713, 271540, 143192,
    306293, 296913, 83987, 306760, 236804, 237300, 272463, 14145, 159002, 205193, 266794, 87543,
    218314, 87601, 166840, 324717, 184155, 141812, 300315, 139368, 168218, 168226, 205224, 87780,
    208836, 310679, 216517, 290833, 101147, 125294, 14489, 105901, 98186, 313967, 235143, 181178,
    155421, 323996, 132575, 235782, 132588, 159462, 327219, 132607, 257445, 310795, 5528, 250096,
    176279, 109173, 225565, 145102, 108179, 292920, 141856, 14846, 240653, 125369, 142404, 106423,
    80063, 139676, 141898, 132909, 24093, 273991, 132991, 31000, 160046]
private theorem eq15c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [5921, 233228, 302765, 148450, 125535, 219004, 276029, 209311, 112757, 314796, 325449, 279604,
    174286, 112842, 189391, 112848, 37945, 231092, 252141, 112982, 112992, 193912, 113059, 113081,
    113103, 113119, 113132, 133430, 27999, 133477, 6558, 113168, 130671, 136398, 328935, 229894,
    113270, 15903, 78554, 113305, 113318, 280957, 295713, 292937, 34662, 274887, 78569, 317199,
    80101, 113344, 275816, 160539, 43553, 277716, 16058, 16071, 113413, 329244, 153272, 113434,
    135796, 213775, 277811, 94070, 260836, 130157, 295117, 88912, 261121, 113539, 213202, 144003,
    113589, 113612, 271108, 113765, 113804, 67520, 283867, 134020, 113856, 134046, 113872, 113893,
    167038, 113926, 16581, 113945, 95451, 244686, 161271, 243073, 113989, 290045, 114014, 67725,
    134100, 233838, 73874, 38178, 195492, 114073, 114080, 16793, 38224, 258283, 213220, 161443,
    220783, 114154, 114160, 95096, 238834, 114204, 16947, 114220, 244176, 114245, 114293, 114304,
    262497, 324845, 114367, 114373, 142781, 114412, 114426, 89730, 44238, 222813, 17008, 114490,
    114586, 114604, 220932, 114623, 114624, 74050, 187794, 114661, 256210, 256413, 114751, 210254,
    114757, 177767, 114778, 114799, 247415, 114809, 261350, 234194, 44702, 114874, 281443, 278775,
    114908, 210305, 114921, 121201, 114940, 114950, 24801, 50670, 321090, 279440, 262683, 296375,
    318658, 300055, 115066, 171234, 18055, 18070, 115116, 304418, 68721, 115123, 190307, 115142,
    202411, 115177, 267753, 278911, 18212, 108392, 298254, 90626, 243668, 44998, 58586, 69195,
    90776, 115304, 45117, 162571, 241576, 99597, 115312, 107006, 69291, 115331, 329257, 19028,
    290283, 135022, 115408, 69379, 115487, 115498, 162704, 115504, 115520, 115536, 127800, 39120,
    292542, 328809, 248094, 115596, 299232, 268488, 118504, 115653, 121630, 115673, 328514, 19848,
    115680, 25138, 115706, 271005, 196317, 153949, 100119, 184840]
private theorem eq15c450 : m15c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [74523, 25242, 31658, 20144, 69930, 69957, 173479, 168020, 69972, 35166, 226, 168000, 345,
    28307, 79223, 82259, 49925, 8274, 8196, 118188, 70093, 197997, 51887, 20480, 483, 32438,
    79589, 32731, 31878, 28467, 236039, 74720, 49957, 211149, 20951, 92340, 198009, 108779, 8718,
    45959, 82789, 74637, 154545, 79208, 76030, 241333, 51975, 93380, 59599, 151208, 85576, 32924,
    151020, 76730, 82753, 8785, 110398, 92709, 218183, 76761, 296843, 102702, 95127, 101686,
    22954, 283219, 217124, 145473, 224161, 80802, 21062, 33591, 118206, 76911, 33269, 188994,
    59604, 32784, 75076, 168076, 82989, 118680, 21223, 1055, 50891, 22166, 9852, 36731, 103105,
    45831, 137123, 124239, 120451, 175629, 119107, 260661, 118997, 30187, 241413, 116184, 51361,
    111696, 59823, 120357, 52418, 118246, 253533, 131010, 203278, 120338, 142855, 29450, 31961,
    32470, 60678, 142237, 100740, 151400, 168902, 289003, 71823, 27606, 180257, 120698, 229115,
    122379, 212129, 175325, 104702, 54843, 93475, 87022, 4010, 120748, 40330, 169496, 103547,
    39591, 213355, 155083, 21535, 204141, 1621, 110081, 168757, 156461, 85698, 165836, 30051,
    2306, 123903, 61978, 119091, 77263, 40195, 116470, 120495, 146925, 121486, 120537, 146951,
    119030, 173976, 211352, 78021, 116991, 12005, 157956, 117088, 41369, 107835, 62260, 37472,
    228996, 141577, 3946, 118357, 129793, 119243, 191390, 263428, 26825, 168501, 175777, 62465,
    77663, 30534, 105283, 37641, 2879, 185965, 165756, 103028, 74979, 116707, 55472, 139087,
    164019, 123499, 168834, 83466, 37265, 289022, 120300, 120099, 54615, 217293, 147022, 119158,
    138556, 216423, 72698, 199806, 80906, 54852, 135437, 117023, 193828, 86023, 34196, 278044,
    221629, 13234, 182157, 37468, 185391, 80730, 131863, 12232, 123214, 62382, 83227, 129384,
    120764, 22691, 81058, 289067, 61724, 168519, 37668, 13984, 86658, 311403, 62836, 22032, 81161,
    146557, 147305, 151303, 103511, 280269, 97688, 51079, 120842, 232354, 146702, 14049, 83976,
    14073, 73100, 287460, 125045, 129635, 159058, 5262, 206212, 164220, 132428, 298525, 307740,
    264026, 166921, 301879, 98401, 291714, 42317, 125456, 200768, 144258, 261970, 15393, 79509,
    170280, 112865, 323942, 222497, 229821, 120876, 119358, 310290, 140105, 120906, 66618, 192125,
    319523, 78537, 130718, 66820, 272738, 120912, 294189, 294201, 256756, 167596, 154269, 94027,
    120970, 113501, 254996, 143363, 121068, 16768, 73925, 182900, 117751, 119487, 287362, 286894,
    265957, 114479, 44294, 177597, 7736, 68149, 267498, 253433, 198336, 285055, 136527, 17407,
    121120, 302663, 44594, 255552, 164950, 275485, 161847, 228746, 121184, 114858, 127142, 177948,
    260961, 98942, 121283, 121307, 118470, 121312, 78968, 78979, 135001, 241300, 218449, 19180,
    323386, 196174, 121350, 313246, 268222, 123411, 121401, 135191, 74472, 91062, 128138, 120229,
    118102, 115722, 183565, 180251, 303491, 315937]
private theorem eq16 : m15 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [15, 32213, 25370, 85100, 166046, 80366, 58943, 32245, 277982, 31816, 8473, 33308, 75828, 33472,
    59062, 70540, 192670, 59032, 36450, 70552, 70452, 121701, 20983, 203229, 25419, 71064, 35641,
    131132, 287522, 9342, 104596, 70804, 96033, 144308, 156900, 53358, 123942, 59104, 29415,
    25967, 27680, 59734, 59618, 142221, 28768, 3327, 138324, 122096, 75388, 23081, 37237, 197944,
    83766, 77108, 26017, 171793, 33189, 203330, 141248, 70799, 234903, 21693, 26361, 9145, 204642,
    266625, 46240, 190615, 116400, 71392, 260722, 26618, 206084, 229544, 141517, 138912, 172486,
    83608, 184562, 119062, 101799, 41746, 46155, 189958, 124437, 51217, 152331, 63914, 111145,
    81116, 135487, 96751, 112554, 139046, 61799, 241274, 37834, 62988, 199410, 139119, 125068,
    158957, 139333, 238092, 197132, 276599, 98831, 209260, 139761, 126309, 7139, 272040, 121904,
    67974, 89932, 173251, 127081, 74067, 164980, 294941, 240015]
private theorem eq17 : m16 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [15, 81873, 38697, 85100, 166046, 80366, 58943, 25354, 115793, 35615, 115913, 59217, 25401,
    121701, 59457, 59104, 70540, 51784, 109880, 203229, 519, 51921, 36450, 9520, 71064, 100379,
    141302, 144308, 59833, 52705, 70804, 59734, 131132, 52876, 142221, 166605, 9803, 143775,
    143612, 190615, 21797, 123942, 171793, 33189, 59725, 96033, 85358, 123106, 3108, 28768,
    121737, 71234, 266625, 46240, 189883, 172146, 138912, 172486, 117063, 197944, 111651, 63914,
    83766, 237684, 139046, 206674, 55491, 62988, 142325, 139098, 158957, 139333, 238092, 197132,
    276599, 139769, 122245, 295101, 177203]
private theorem eq18 : m16 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [32, 217015, 64, 25462, 38697, 115795, 25354, 85100, 8153, 74695, 8250, 207915, 166046, 76702,
    115932, 80366, 25401, 59032, 70540, 32747, 294344, 115913, 60312, 75828, 96033, 471, 20983,
    52191, 59282, 10044, 224045, 59457, 1108, 59734, 59955, 47249, 23205, 95473, 29415, 21693,
    116361, 79945, 37237, 40586, 100321, 23590, 244573, 192721, 110367, 203330, 70685, 59725,
    85358, 154803, 166605, 190615, 143108, 21797, 194402, 232023, 61947, 10476, 36857, 241358,
    23193, 12122, 117231, 189959, 111636, 263684, 121539, 83766, 63994, 199394, 2986, 75035,
    116319, 31715, 52705, 985, 92494, 123106, 3108, 104211, 145434, 47985, 143775, 143612, 143050,
    179229, 110653, 240423, 260722, 231486, 116499, 116915, 23277, 30271, 141517, 34086, 234945,
    128997, 101799, 197944, 119228, 41744, 55364, 152273, 143174, 155280, 117365, 206674, 95406,
    64014, 2950, 119286, 62988, 36816, 116767, 142325, 219787, 139333, 132530, 219940, 256887,
    65252, 73516, 177203, 315528, 230590, 184978, 309166, 283965, 117807, 175086, 227328, 178213,
    115232, 117996, 123012, 293854, 75747, 183586, 323714]
private theorem eq19 : m16 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [15, 32, 28296, 32213, 38697, 85100, 74695, 64, 25462, 25354, 58935, 135, 8250, 192670, 277982,
    33472, 33308, 70452, 59032, 224045, 8544, 25967, 27680, 287522, 75035, 74848, 59725, 39882,
    207915, 25419, 21332, 104596, 145399, 59642, 143612, 143108, 156900, 23591, 111145, 203229,
    29415, 203330, 141248, 31715, 9145, 104211, 28768, 123813, 204642, 204600, 79711, 3327,
    123942, 116400, 240423, 53520, 2367, 11325, 141517, 83608, 184562, 3717, 119062, 12122,
    124106, 119228, 30522, 191394, 81116, 241274, 95406, 182253, 199410, 216503, 182410, 256887,
    66002, 125603, 88285, 126415, 38121, 184978, 164980, 251329, 121279]
private theorem eq20 : m16 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [32, 25242, 8153, 115795, 59001, 85100, 168016, 173479, 69972, 51784, 74563, 123595, 28307, 186,
    80366, 49460, 184417, 8250, 224045, 25401, 226, 8274, 184392, 115859, 145158, 217032, 95473,
    31776, 115884, 118188, 115932, 116015, 115913, 59217, 28467, 100253, 79589, 49927, 59533,
    76700, 75828, 236039, 70540, 109880, 92340, 95708, 70244, 51921, 237465, 51433, 165433, 96033,
    85576, 59443, 59457, 185057, 151020, 76781, 50028, 985, 82753, 1110, 1318, 123106, 168076,
    118206, 9279, 110367, 75041, 116789, 116064, 154803, 122330, 239915, 59833, 154791, 116348,
    70799, 59734, 85358, 49825, 32924, 70408, 9542, 70685, 116055, 110398, 76030, 166605, 138174,
    28688, 229214, 243860, 116122, 296843, 47985, 47249, 192721, 93380, 118211, 60379, 1398,
    79208, 145613, 131132, 151185, 21414, 116361, 157612, 145473, 168789, 122342, 129688, 21590,
    9203, 47218, 101686, 52705, 3108, 157621, 224161, 9852, 29444, 60678, 143775, 143612, 74910,
    77965, 194402, 261582, 71122, 122384, 116419, 116438, 182270, 1867, 27820, 122379, 198845,
    131471, 100321, 154745, 116176, 116509, 122534, 26757, 36155, 172486, 112204, 254078, 237684,
    152472, 4373, 206674, 117439, 77749, 118626, 2986, 103547, 120357, 244792, 59725, 59599,
    52618, 36484, 204141, 76761, 107527, 26142, 84904, 266625, 46240, 131368, 190615, 165836,
    71823, 232023, 61947, 165843, 219438, 206084, 86254, 119823, 54615, 147524, 180778, 166572,
    30269, 104719, 116517, 122578, 234945, 37350, 12005, 163444, 128997, 120549, 72790, 158383,
    122469, 122630, 117194, 48949, 118357, 158592, 241956, 26825, 4141, 152277, 77659, 13954,
    37641, 2879, 40330, 165756, 76074, 116707, 94728, 63994, 2950, 119286, 94739, 72381, 139087,
    1621, 93416, 79945, 137163, 71234, 124576, 189883, 3217, 165733, 180257, 179229, 118322,
    47748, 116870, 145836, 40195, 122358, 120495, 121486, 41234, 120300, 116915, 121488, 318432,
    196360, 23277, 147022, 173976, 119158, 122556, 72698, 34086, 116991, 22563, 158521, 111019,
    193828, 122598, 116620, 271081, 266088, 100874, 3619, 48893, 224625, 93475, 97218, 12114,
    87236, 92603, 197944, 80730, 119228, 37489, 103285, 228996, 122448, 276750, 119917, 55972,
    204311, 117231, 147584, 111651, 143174, 117310, 107979, 22706, 278104, 123470, 4303, 138432,
    111134, 12437, 168519, 29930, 62904, 95406, 147395, 64014, 199394, 120834, 185207, 232354,
    73074, 14049, 63011, 116767, 122048, 142325, 64037, 73100, 158885, 23744, 219787, 5174,
    139333, 64429, 191572, 30884, 327196, 298525, 238092, 166921, 167493, 291714, 125315, 301703,
    5747, 159917, 153071, 91966, 139769, 144258, 287752, 256381, 261965, 122677, 15393, 122700,
    73540, 112865, 323942, 304633, 117500, 246697, 125730, 120876, 43415, 78537, 177203, 160549,
    238484, 180848, 170812, 174449, 161187, 89152, 144017, 119404, 300322, 161407, 122867, 16890,
    182900, 117759, 309166, 233951, 118447, 134232, 121087, 320211, 122892, 189074, 140860,
    114479, 167043, 149312, 291834, 47878, 39062, 122896, 7771, 251249, 17732, 117878, 161999,
    252595, 268422, 178213, 78873, 90705, 127714, 31578, 122992, 293854, 19297, 230239, 118917,
    307410, 268222, 118051, 166450, 121401, 69727, 178796, 91062, 123704, 115722, 211084, 240555]
private theorem eq21 : m15 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [81873, 74523, 166046, 69930, 31658, 69957, 35166, 74720, 35912, 32731, 8718, 35615, 71064, 345,
    51975, 28965, 151208, 75076, 118602, 70804, 59756, 20328, 471, 70093, 218183, 100616, 52876,
    28759, 8931, 92709, 22166, 142221, 28768, 9743, 288250, 59969, 141302, 39918, 211352, 31878,
    82789, 49911, 21223, 9520, 213355, 155083, 76886, 203278, 110081, 96259, 172146, 120090,
    51202, 146925, 123961, 11325, 116961, 78021, 230945, 54843, 54852, 30295, 117063, 221629,
    186050, 123214, 62382, 147108, 13415, 77670, 63914, 83766, 188504, 280269, 5070, 55472, 81169,
    62988, 146702, 123499, 139098, 206212, 284830, 152854, 257594, 125456, 298436, 314066, 294296,
    267195, 148542, 326570, 98942, 168570, 78968, 306175, 58633, 118003, 123411, 92243, 108529]
private theorem eq22 : m21 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [81873, 20, 69880, 105, 32669, 74523, 69930, 141155, 35615, 45723, 70207, 32747, 32760, 20187,
    471, 70093, 118678, 203208, 59987, 70804, 59756, 817, 35912, 120428, 91310, 8931, 145460,
    60402, 80293, 288250, 141302, 123949, 157907, 110991, 82789, 27691, 168350, 100616, 52876,
    76886, 9743, 96259, 172146, 120090, 46068, 167195, 117055, 163622, 117063, 141565, 221629,
    117327, 63914, 83766, 117356, 5070, 81169, 257594, 176501, 174172, 302011, 314066, 274724,
    267195, 142491, 309574, 295042, 118003, 92242, 256520, 108529]
private theorem eq23 : m21 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20, 203133, 217015, 84746, 32219, 38697, 105, 74722, 198020, 32747, 32760, 20187, 269031,
    33546, 141155, 20783, 25626, 471, 59282, 45723, 21082, 244573, 52721, 204610, 118678, 35166,
    75035, 33269, 1292, 5034, 35912, 1128, 224125, 52876, 188504, 55472, 141187, 31878, 120428,
    9668, 21234, 116230, 8931, 145460, 21693, 253533, 76886, 60402, 130385, 203278, 145434,
    172146, 157907, 168303, 94541, 10476, 36861, 120465, 46068, 22441, 23205, 110991, 123187,
    62546, 21637, 36816, 142395, 284830, 257594, 314066, 130094, 6912, 204013, 156009, 118003,
    178496, 287416, 92242, 118073, 256520, 211088]
private theorem eq24 : m21 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [20144, 217015, 74523, 38697, 69930, 105, 211149, 59032, 69957, 74695, 32438, 25354, 74720,
    47961, 32731, 32747, 35166, 33546, 151208, 52254, 471, 20480, 70093, 51975, 59282, 20983,
    204610, 244573, 1128, 21693, 33591, 241864, 118680, 95127, 31878, 82789, 92709, 217124, 52145,
    2016, 118997, 23205, 33269, 213355, 116319, 1292, 45959, 218183, 103105, 151400, 30051, 61978,
    241358, 110991, 211352, 245147, 83227, 23590, 74979, 55472, 49101, 75001, 123499, 197997,
    79223, 52376, 116231, 224125, 168350, 77131, 253533, 20882, 116144, 203278, 110081, 145434,
    10044, 172146, 289003, 124063, 260722, 10476, 36857, 11231, 120465, 23193, 78021, 54852,
    208503, 221629, 37468, 185391, 47781, 4937, 62382, 191390, 285956, 83766, 185965, 46509,
    36816, 14073, 125045, 129635, 194595, 233287, 56211, 294296, 148542, 121024, 6912, 46629,
    318689, 68149, 175086, 98942, 326583, 227328, 306606, 123411, 50723, 211088, 183586, 323714]
private theorem eq25 : m21 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [204276, 32, 25242, 38697, 20144, 20218, 69956, 8153, 115795, 25462, 35166, 85100, 184417,
    59032, 173479, 51784, 74695, 105, 49460, 8250, 123595, 39190, 211149, 76738, 70014, 47961,
    20480, 70540, 184392, 31776, 33546, 471, 145158, 49925, 115932, 224045, 115859, 31878, 59282,
    75035, 95473, 115913, 236039, 51975, 261477, 20783, 150862, 104211, 52254, 76702, 165433,
    33617, 33218, 95127, 123106, 116122, 32924, 50028, 192715, 168076, 154803, 85576, 104479,
    229214, 296843, 9852, 47985, 103105, 36512, 33280, 154791, 79208, 8931, 116789, 70957, 49825,
    145473, 33269, 9674, 60379, 1292, 20983, 145460, 204610, 21693, 77131, 20882, 123792, 116144,
    9296, 1507, 116319, 1128, 52713, 76030, 85358, 168350, 36484, 116361, 157612, 138174, 60402,
    26379, 79945, 241864, 21590, 2016, 198845, 119823, 100321, 23205, 116509, 54667, 116517,
    122630, 23590, 192721, 1108, 120357, 1398, 101686, 145613, 205883, 31715, 224125, 59725, 1318,
    92494, 52418, 204141, 157621, 129688, 249780, 190615, 199026, 74910, 165836, 156879, 4824,
    119847, 60974, 22316, 116419, 77234, 122379, 120495, 121461, 241358, 23193, 11884, 272397,
    34086, 23399, 83643, 12122, 117164, 245147, 228996, 47781, 117194, 30475, 2811, 107892,
    120764, 13448, 37641, 12437, 93380, 123139, 21660, 155087, 116230, 70685, 985, 1673, 21414,
    165806, 203278, 145434, 145945, 156453, 143775, 206004, 172146, 151400, 85698, 3217, 179229,
    128297, 168106, 61947, 71122, 61389, 116895, 259532, 36857, 119107, 27820, 116470, 231482,
    30196, 121486, 27834, 131471, 54615, 110991, 116915, 121488, 26718, 147022, 173976, 138556,
    214308, 26756, 72698, 100657, 116991, 116533, 142705, 182279, 157952, 86894, 54852, 128997,
    117088, 117109, 266088, 224625, 93475, 208536, 197944, 30375, 37468, 3845, 224647, 119897,
    276750, 117209, 3946, 204311, 105184, 147584, 111651, 121543, 117310, 22706, 116678, 285956,
    4303, 138432, 130589, 111134, 2890, 117365, 142325, 188543, 129635, 307848, 42111, 219940,
    165574, 238092, 249559, 304569, 65230, 65252, 200434, 108284, 289201, 261965, 233287, 33380,
    194824, 245557, 117500, 125728, 119328, 120122, 120876, 295790, 130718, 66820, 167596, 140716,
    79773, 140773, 327907, 16890, 315528, 161505, 117759, 230590, 27103, 46629, 134232, 121087,
    122892, 189074, 265953, 114479, 291834, 47878, 318689, 39062, 171202, 101216, 98942, 313408,
    227328, 173300, 306606, 165325, 38646, 135149]
private theorem eq26 : m15 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [64, 20187, 69930, 31658, 28467, 74720, 25354, 25529, 226, 207915, 175161, 74563, 20959, 32438,
    79589, 151020, 79223, 118188, 1380, 118680, 4141, 80404, 130987, 51433, 118211, 110398, 52653,
    224161, 32470, 60678, 191352, 86958, 48949, 77659, 165756, 9542, 59599, 45959, 218183, 166605,
    289003, 182270, 141517, 12005, 120551, 83649, 208503, 3717, 119062, 34224, 185391, 37472,
    55364, 185965, 168519, 14073, 73100, 125045, 223534, 139333, 166921, 256887, 254334, 291464,
    112865, 323942, 278357, 148542, 294201, 120940, 211563, 161539, 309166, 118447, 106756,
    297830, 299630, 293854]
private theorem eq27 : m26 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [203133, 81901, 137, 20187, 141155, 448, 74722, 186, 226, 80366, 74563, 70150, 118602, 51921,
    8697, 184445, 35912, 109882, 28467, 59533, 27732, 52145, 118678, 51433, 142828, 118211,
    130385, 146230, 4141, 5034, 59833, 52376, 9542, 96033, 59599, 110398, 52618, 26088, 166605,
    224161, 84904, 141502, 165733, 102048, 77965, 182270, 128274, 166572, 30269, 118720, 157983,
    2560, 2668, 62279, 48949, 143174, 237684, 240582, 64037, 73100, 223534, 139333, 165904,
    166921, 167493, 130094, 161539, 309166, 106756, 306538, 118003, 293854, 19297]
private theorem eq28 : m26 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [203133, 81901, 137, 20187, 448, 74722, 226, 175161, 74563, 25529, 70150, 118602, 116016, 25354,
    8697, 184445, 20959, 109882, 27732, 154534, 59073, 20812, 142828, 9328, 224161, 130385,
    146230, 120551, 155037, 5034, 240582, 447, 1523, 228226, 96033, 52618, 52653, 26088, 166605,
    102709, 46241, 165733, 77965, 79377, 10230, 128274, 141517, 118720, 289035, 157983, 208503,
    3717, 34224, 191352, 62279, 86958, 55364, 158613, 143174, 237684, 185965, 14073, 73100,
    223534, 139333, 167493, 130094, 120940, 193393, 164650, 211563, 309166, 106756, 306538,
    299630, 118003, 293854]
private theorem eq29 : m26 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [64, 137, 85112, 448, 49940, 31658, 28467, 25419, 25354, 207915, 25529, 20959, 151020, 32438,
    8196, 79223, 59073, 20812, 118188, 82221, 21332, 1380, 110398, 4141, 80404, 130987, 1523,
    151234, 289035, 3717, 86958, 48949, 447, 29415, 228226, 52653, 27728, 76760, 52539, 46241,
    10494, 79377, 10230, 128274, 141517, 172467, 120551, 83649, 208503, 199860, 34224, 191352,
    185391, 185965, 14073, 73100, 223534, 56244, 130094, 192202, 148542, 120940, 193393, 164650,
    211563, 106756, 318712, 306538, 44915, 299630, 178468]
private theorem eq30 : m26 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [204276, 32, 28296, 25242, 38697, 20144, 31658, 69930, 64, 8153, 25529, 85100, 25354, 184417,
    25462, 59032, 35166, 74695, 8250, 211149, 154017, 207915, 79223, 59051, 49925, 75035, 20488,
    118188, 32438, 80404, 31878, 224045, 28467, 8351, 52007, 8544, 471, 25419, 261477, 185057,
    115913, 150862, 52653, 151020, 8196, 95473, 20959, 32731, 21332, 33269, 82221, 20662, 36512,
    45959, 130987, 21693, 84828, 60312, 51975, 25967, 151208, 218183, 168076, 104211, 287522,
    95127, 20812, 9296, 104596, 1380, 110398, 33591, 103105, 29415, 1108, 203330, 79208, 70685,
    203278, 192721, 21111, 1292, 228226, 59725, 116064, 52418, 22166, 168350, 221578, 224161,
    123792, 26379, 76911, 47985, 32470, 21590, 240423, 119107, 212129, 37468, 12232, 51361, 13358,
    13448, 1055, 120357, 224125, 92494, 283219, 129688, 190615, 143108, 4824, 116400, 53520,
    37237, 54503, 118997, 120495, 119014, 241358, 23193, 40586, 116499, 119030, 141517, 26756,
    34086, 116570, 117088, 3717, 37019, 12122, 30375, 119228, 224647, 37558, 263684, 4141, 77663,
    81058, 111134, 185965, 223099, 110367, 21660, 22954, 21535, 237037, 145434, 124168, 157703,
    206004, 199026, 83466, 3217, 208132, 131168, 130347, 79711, 152010, 30051, 2304, 29569,
    116470, 229546, 37265, 118293, 231486, 79377, 181739, 121486, 61592, 36923, 119158, 119177,
    234945, 199806, 172467, 157952, 80906, 54852, 128997, 83608, 193828, 93132, 120551, 208503,
    119203, 93475, 34238, 124100, 185391, 224658, 48949, 3946, 119243, 213153, 55364, 163696,
    147584, 129015, 121539, 111103, 100962, 12496, 142325, 14073, 75593, 73100, 32121, 125045,
    129635, 307848, 183804, 30870, 186306, 182410, 321494, 293120, 159374, 152808, 179418, 256887,
    254334, 200434, 289201, 261965, 73516, 125728, 119354, 119366, 130718, 66820, 148542, 37994,
    155620, 327067, 211563, 73925, 230590, 184978, 118433, 244225, 119487, 128684, 315053, 318689,
    308973, 308350, 44450, 326583, 202431, 318712, 327677, 227328, 121307, 119689, 196075, 38582,
    269228, 19180, 38624, 38646]
private theorem eq31 : m15 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [20200, 74523, 135, 69957, 197997, 173479, 70452, 8719, 204541, 49797, 145473, 52171, 168000,
    36380, 1523, 33280, 59642, 92709, 9145, 32784, 296843, 260661, 54843, 37472, 224744, 30511,
    37575, 78177, 34321, 111145, 165756, 76730, 50891, 213355, 100347, 145399, 74848, 21414,
    123813, 131020, 119779, 203291, 27606, 156900, 61978, 2426, 30156, 146925, 10230, 10682,
    147022, 173976, 30271, 78021, 13846, 118357, 129793, 191390, 108974, 105257, 30522, 120764,
    168519, 5262, 42111, 81362, 278357, 140105, 195062, 161539, 117751, 265953, 126890, 178213,
    44915, 196122, 115370]
private theorem eq32 : m31 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [226, 69957, 76738, 115932, 236039, 31776, 74720, 173479, 47961, 76702, 38754, 59282, 52254,
    168000, 197997, 123106, 52705, 76030, 92709, 145473, 152273, 70329, 165433, 36441, 33280,
    101686, 116319, 31715, 32784, 3108, 154803, 131010, 296843, 119779, 194402, 260661, 122379,
    119823, 117164, 37472, 158383, 4127, 78177, 301844, 165756, 50891, 213355, 50028, 154791,
    60379, 1673, 116361, 77131, 165806, 156453, 279281, 147446, 165836, 156879, 119847, 27606,
    179229, 146963, 116915, 147022, 272397, 214308, 78021, 197944, 53877, 80730, 131863, 189959,
    37575, 191390, 120764, 22691, 105293, 2890, 168519, 42111, 132530, 304569, 233287, 304633,
    117500, 120876, 278357, 140105, 294201, 315528, 161539, 117751, 309166, 265953, 44915, 119974,
    196122, 299630]
private theorem eq33 : m31 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [137, 69956, 76738, 236039, 115932, 173479, 47961, 8719, 76702, 31776, 38754, 20470, 59282,
    52254, 36380, 207938, 138166, 618, 1015, 52705, 1523, 76030, 145473, 152273, 109778, 70329,
    165433, 36441, 101686, 116319, 31715, 59642, 116361, 77131, 123813, 296843, 74910, 156879,
    122371, 224744, 34321, 33280, 50028, 154791, 100347, 145399, 192715, 118246, 1673, 154803,
    21414, 165806, 46241, 279281, 147446, 165836, 119847, 179229, 2426, 30156, 10230, 147022,
    272397, 72698, 289035, 199860, 117164, 86958, 189959, 4127, 30522, 120764, 208589, 2890,
    301844, 280636, 233287, 117500, 120876, 278357, 315528, 161505, 117751, 17296, 171202, 306538,
    44915, 119974, 188123, 275552, 115370, 178468]
private theorem eq34 : m31 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [8124, 20200, 94354, 25542, 135, 69956, 76738, 115932, 206980, 20470, 76702, 217560, 109950,
    197997, 1523, 52254, 168000, 36380, 618, 59642, 20300, 228196, 70329, 36441, 192715, 217579,
    123813, 185641, 52171, 94513, 224744, 37575, 50891, 100347, 145399, 74848, 38866, 1673, 21416,
    185695, 165806, 131020, 119779, 203291, 46241, 248343, 86808, 11679, 119849, 269287, 27606,
    179229, 138244, 219549, 30156, 10550, 10230, 197098, 272397, 78021, 289035, 199860, 13846,
    117164, 4127, 12345, 105257, 30522, 34321, 322376, 7567, 119958, 44915, 119974, 234423,
    196122, 115370, 178468]
private theorem eq35 : m31 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [7, 74523, 31658, 28294, 58935, 69930, 25462, 25370, 123717, 25334, 8196, 25805, 70132, 28357,
    189178, 165423, 197997, 123733, 286, 75035, 59032, 69974, 70452, 25419, 20480, 33269, 79313,
    28467, 32438, 36544, 26017, 49502, 20951, 123756, 36502, 82818, 123760, 142189, 52007, 222365,
    121701, 20416, 196920, 82213, 8673, 138132, 175141, 74715, 8473, 1003, 104596, 9063, 166500,
    22954, 71666, 21693, 151208, 45959, 110398, 22157, 21535, 8959, 33205, 9342, 29415, 1033,
    110050, 74848, 25967, 110309, 287522, 123813, 185625, 60267, 222189, 120322, 26361, 118246,
    9145, 22166, 102737, 157595, 224220, 888, 31961, 104479, 224161, 82989, 229245, 116037,
    142855, 29450, 145399, 82949, 32784, 243860, 131020, 110214, 39626, 110265, 145592, 38880,
    218183, 38899, 80802, 36680, 1220, 50891, 26071, 107562, 79681, 77825, 213355, 173790, 229307,
    248343, 268318, 154087, 11679, 116400, 143792, 110418, 120698, 123903, 129154, 116470, 61508,
    168834, 32470, 142237, 71761, 300546, 35689, 124239, 124021, 77919, 110873, 156900, 123942,
    240423, 83535, 36773, 30051, 47750, 136601, 146139, 2411, 123916, 157928, 123920, 80598,
    29018, 26618, 217508, 96180, 80260, 151332, 173720, 100740, 253938, 216306, 75244, 27606,
    77206, 110778, 72650, 77524, 80317, 77840, 124143, 72469, 206600, 198892, 46024, 124255,
    11017, 38975, 110709, 37212, 3540, 62011, 138557, 141517, 78021, 36958, 31857, 248802, 30287,
    29712, 11393, 214429, 138577, 80906, 232216, 37384, 116570, 36976, 83608, 158283, 119062,
    249419, 80977, 83227, 105257, 129015, 30522, 100962, 62653, 124516, 30570, 92773, 224922,
    37668, 96690, 124535, 124550, 124821, 199736, 142578, 121658, 32106, 37753, 287547, 41553,
    30613, 4641, 124211, 2270, 2300, 22384, 30271, 116961, 111387, 213569, 208466, 124889, 112188,
    80680, 137342, 53790, 86465, 93132, 208503, 13846, 30361, 124677, 124707, 124106, 101799,
    287112, 144661, 37046, 124368, 37510, 96497, 224658, 13324, 182183, 260429, 236079, 111593,
    30511, 4010, 37575, 211266, 117262, 124938, 80997, 124761, 55364, 55379, 111084, 72168, 77663,
    63421, 81058, 180981, 111134, 111145, 104846, 39035, 118793, 144585, 124794, 62720, 13984,
    260794, 175581, 97547, 156804, 37072, 96732, 112512, 112554, 46479, 151303, 253837, 117439,
    169496, 51067, 97688, 22892, 23676, 138882, 199410, 228296, 4728, 26300, 131268, 124594,
    138352, 163362, 111433, 224587, 112211, 124298, 34196, 75514, 124735, 276382, 55307, 46155,
    119243, 263684, 30534, 191394, 242216, 232525, 12496, 72230, 29904, 152701, 14044, 79757,
    5123, 37855, 123499, 124124, 12977, 124560, 30676, 143192, 75593, 132133, 298659, 32601,
    237857, 125045, 125068, 272449, 214657, 125114, 244065, 216503, 105739, 314674, 290142,
    125210, 325563, 125247, 98109, 33363, 208894, 125253, 271564, 125290, 286088, 14456, 64641,
    194548, 310174, 225389, 46536, 232746, 281725, 254269, 167465, 152808, 256088, 296984, 257445,
    14673, 249559, 65094, 304366, 106060, 232865, 232888, 98401, 220075, 316107, 232930, 81362,
    256465, 125315, 125369, 200486, 310950, 65532, 323742, 24047, 233070, 76355, 320959, 320961,
    274069, 106423, 320287, 189781, 125402, 76373, 125456, 31000, 172861, 42658, 144258, 125510,
    133151, 125578, 79509, 325453, 112823, 137024, 186661, 84280, 129531, 245239, 125728, 226115,
    125759, 308753, 125776, 317143, 119354, 125855, 125877, 280808, 15644, 143528, 259809, 125907,
    15700, 6513, 207053, 125989, 259883, 78537, 78554, 113318, 126022]
private theorem eq36c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [317602, 292937, 34662, 126074, 78569, 15932, 296243, 113401, 88642, 126188, 94027, 126220,
    226365, 38061, 126309, 259938, 126335, 126336, 24522, 240975, 126371, 279351, 279364, 126415,
    247052, 126419, 328624, 126444, 31190, 67377, 293444, 113660, 16474, 126486, 126502, 226592,
    135815, 288365, 56980, 126607, 130366, 16513, 182782, 89101, 236497, 173179, 307110, 165992,
    67590, 262398, 216692, 215415, 126677, 243073, 290045, 89175, 266168, 313583, 121068, 262474,
    118433, 259371, 119487, 177490, 89730, 89753, 155870, 275407, 315053, 119498, 126890, 245070,
    268513, 126924, 34798, 239742, 189598, 75728, 84602, 322143, 68181, 127018, 155915, 260241,
    327644, 74050, 44450, 304075, 290049, 68242, 17376, 264766, 187769, 17407, 234127, 302663,
    292351, 127056, 127081, 31301, 277618, 127126, 301414, 129256, 114858, 127142, 261469, 127161,
    329181, 260340, 130263, 328961, 130276, 164980, 127231, 76622, 119578, 210350, 17827, 204046,
    127239, 17885]
private theorem eq36c450 : m36c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 2, 1) (1, 0, 1)
  c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 2, 1) (1, 0, 1) (c36c0
  ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [75779, 32237, 69957, 32213, 20169, 115851, 58966, 28307, 145128, 135, 32289, 32245, 82737,
    118667, 82187, 115912, 51444, 28432, 75862, 25494, 25354, 38856, 33218, 20318, 25519, 192670,
    20276, 345, 277982, 20268, 79223, 50743, 8224, 211195, 29087, 76745, 76661, 70415, 76730,
    8448, 8572, 129818, 31818, 51844, 198552, 102382, 679, 118548, 25542, 80405, 77108, 36396,
    135780, 129302, 206344, 28692, 79843, 20541, 33308, 74660, 230875, 70552, 280072, 59689,
    70693, 131132, 28768, 82259, 153979, 52637, 60042, 165470, 74596, 25827, 8539, 77372, 48724,
    21130, 70932, 217976, 59642, 70714, 52342, 70577, 60390, 145314, 181824, 85438, 39882, 110122,
    80240, 36730, 28463, 52679, 80235, 232065, 100336, 204141, 76761, 1621, 82911, 59807, 28793,
    129881, 136619, 29038, 198651, 203330, 249182, 26325, 141248, 27680, 52418, 59604, 52667,
    70840, 100368, 92420, 60444, 32511, 145716, 53160, 29204, 129833, 259143, 279298, 52803,
    85531, 36593, 118171, 9190, 923, 137123, 29478, 83466, 131284, 53369, 11748, 11766, 74938,
    157780, 11784, 214087, 40524, 11372, 224619, 35719, 297988, 12386, 77311, 23581, 81116,
    130005, 221785, 33942, 34393, 116760, 22131, 100407, 59838, 74828, 75084, 33259, 151803,
    235704, 29497, 189048, 77930, 79711, 61286, 203531, 77998, 237588, 188311, 124872, 72698,
    180454, 306456, 157937, 29734, 167143, 137007, 166738, 62159, 189259, 86023, 117063, 62180,
    29372, 228983, 222668, 122623, 23515, 41772, 232571, 12345, 78177, 50246, 51217, 77685,
    168409, 23591, 132069, 12614, 12640, 171922, 203652, 12781, 41130, 77765, 49110, 95406, 96897,
    63653, 3004, 3044, 41603, 63680, 30639, 103547, 214248, 186253, 237939, 252159, 92883, 324743,
    232659, 327182, 64580, 214841, 78393, 166267, 157029, 276599, 280635, 139474, 284846, 237206,
    155460, 266923, 103695, 302327, 98728, 15052, 220160, 301333, 190100, 308696, 323940, 88401,
    133240, 42971, 264271, 125929, 125972, 324925, 269854, 308796, 136384, 192282, 203869, 261113,
    170565, 189445, 73669, 38069, 121002, 76436, 318484, 73849, 187438, 224006, 7297, 188714,
    187479, 211563, 244993, 212404, 235505, 264668, 7799, 177637, 325671, 130236, 305714, 149762,
    68431, 328505, 177982, 17900]
private theorem eq37 : m36 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 4, 3) (1, 0, 1) c37 =
  m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [25267, 27276, 20202, 25256, 35115, 82789, 94354, 49927, 92340, 49482, 35878, 51687, 130377,
    191000, 52088, 76858, 35536, 223812, 76837, 28759, 198743, 128237, 407, 31706, 224146, 47427,
    59697, 110376, 150993, 131344, 3327, 71142, 132104, 87114, 146654, 228196, 82448, 82419,
    48064, 77165, 130394, 10044, 252125, 60985, 11728, 110670, 75353, 174893, 129867, 208065,
    119042, 63103, 83575, 75501, 78054, 158347, 103250, 158587, 40675, 27896, 185823, 47507,
    274139, 130521, 63507, 73033, 63610, 12914, 179442, 290896, 137539, 65737, 93944, 198172,
    253726, 236532, 186931, 133504, 303154, 130463, 136990, 46805, 57984, 215832]
private theorem eq38 : m37 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 8, 7) (1, 0, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [25242, 25256, 20144, 236039, 82789, 59104, 49925, 92340, 49957, 51687, 189802, 36512, 35878,
    59062, 31878, 102386, 76837, 76858, 70093, 100727, 79210, 203229, 129584, 39527, 82448, 85642,
    3327, 110889, 119107, 78054, 124437, 22691, 132104, 87114, 146654, 142674, 165491, 128309,
    84780, 77165, 150993, 163800, 110670, 131408, 2304, 48639, 174895, 71142, 93148, 169385,
    158587, 245475, 83718, 27896, 191390, 81077, 111696, 136842, 61724, 63507, 55472, 22910,
    83976, 221873, 132392, 108179, 220094, 221912, 65737, 203738, 236532, 295713, 133504, 136990,
    68143]
private theorem eq39 : m37 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 8, 5) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [25246, 207106, 27276, 20200, 20144, 129776, 59015, 8173, 165455, 49925, 82789, 94354, 8250,
    31878, 59104, 26047, 1055, 76839, 21111, 51975, 108595, 26379, 36380, 483, 203229, 39421,
    36560, 60004, 39591, 50908, 84780, 27409, 38926, 236562, 110889, 2304, 119107, 13202, 207915,
    129584, 9203, 144456, 31916, 165491, 207714, 128309, 77165, 128237, 150993, 36705, 131344,
    92833, 60985, 11728, 30119, 48639, 174895, 12108, 34238, 124336, 245475, 158102, 55472, 4556,
    83976, 125164, 30831, 30870, 280596, 290896, 108179, 323811, 325432, 65737, 113213, 295713]
private theorem eq40 : m37 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 8, 5) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [25242, 207106, 27276, 20200, 35115, 20218, 59015, 8173, 80357, 94354, 8250, 51687, 26047, 1055,
    191000, 31764, 189802, 76839, 21111, 51617, 236562, 51887, 483, 31706, 39421, 224146, 60004,
    120357, 165699, 47427, 59697, 110376, 26379, 38926, 228196, 31792, 82448, 207714, 77165,
    36707, 80829, 131360, 10911, 60985, 11728, 11164, 2304, 30119, 174895, 83575, 75501, 12108,
    34224, 40675, 245475, 27896, 130521, 158102, 96788, 4556, 4568, 50321, 83976, 30831, 30870,
    280596, 290896, 108179, 323811, 198172, 250392, 278366, 170456, 113213, 177089, 311150, 7940]
private theorem eq41 : m37 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 8, 7) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25242, 20144, 75779, 32237, 69957, 32213, 20169, 58977, 28307, 129776, 32245, 165455, 82185,
    345, 277982, 82737, 20276, 51444, 59104, 20371, 31878, 82789, 49925, 79223, 76730, 31818,
    32330, 49957, 36512, 129584, 33472, 142164, 70552, 483, 77108, 192670, 82259, 203229, 188994,
    70093, 8718, 51975, 33308, 52637, 120338, 207915, 224146, 39527, 79208, 33232, 36654, 28906,
    21332, 21223, 141248, 76761, 1621, 28768, 128229, 71050, 36730, 158154, 20541, 59618, 59604,
    75076, 38800, 27409, 39882, 80240, 51887, 74596, 50908, 80235, 70932, 82417, 52418, 110191,
    197202, 110165, 137123, 29478, 110889, 83052, 119107, 85912, 118188, 100727, 142674, 145550,
    131105, 84780, 83466, 131284, 163800, 110570, 129893, 3327, 207350, 2306, 130575, 54512,
    13202, 86023, 37468, 223438, 96897, 36560, 100407, 203330, 52803, 165491, 91346, 128309,
    204141, 92420, 216254, 85642, 137241, 236562, 172280, 229115, 61978, 23081, 169547, 62180,
    12108, 37472, 3889, 111049, 124437, 206670, 131962, 23591, 97441, 132069, 81116, 112403,
    158102, 143094, 111903, 81161, 76321, 77735, 77765, 4556, 103547, 129187, 155083, 85531,
    109999, 28586, 45831, 175411, 242114, 130553, 26197, 48639, 156755, 237588, 180454, 100802,
    111445, 184562, 117088, 185195, 34167, 212996, 158574, 222668, 142730, 55240, 41746, 12291,
    4048, 191390, 263428, 168501, 131669, 78177, 244600, 61638, 51217, 168409, 111696, 61724,
    112649, 55472, 41534, 12858, 30601, 49841, 107758, 146654, 272286, 83888, 13713, 112704,
    12968, 135497, 83976, 87601, 186264, 221873, 168218, 30870, 5262, 42111, 78393, 166267,
    197132, 65112, 280635, 108179, 98449, 292920, 84239, 284846, 249463, 42454, 291009, 220160,
    65737, 203738, 98831, 279604, 66156, 73601, 130655, 112982, 113081, 140105, 6307, 33407,
    229866, 143313, 136384, 246813, 15903, 130714, 295713, 294201, 195062, 275793, 192282, 299422,
    261113, 275041, 323458, 38075, 126364, 121002, 43912, 128595, 195359, 325918, 140679, 136164,
    38224, 307185, 292276, 80351, 130220, 314120, 134409, 168328, 269183, 130751, 187794, 255552,
    275485, 295968, 121184, 177948, 115004, 127261]
private theorem eq42 : m36 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 4, 1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [25256, 59014, 35166, 8295, 32289, 145128, 25494, 135, 289, 8274, 51687, 20268, 236039, 75862,
    59062, 58966, 25519, 115912, 226, 38856, 76837, 206344, 31916, 70714, 33218, 92340, 679,
    82867, 52342, 8572, 156679, 249182, 52667, 173681, 145314, 38926, 29087, 102382, 36450, 51844,
    131132, 59642, 48602, 77930, 11766, 36396, 8539, 82755, 21130, 232065, 52653, 9190, 82928,
    82911, 70577, 28793, 296843, 32495, 235704, 53242, 120060, 259143, 204748, 97263, 22691,
    171922, 49110, 95406, 116760, 80405, 230875, 198651, 1055, 59838, 26321, 70804, 76004, 118171,
    100368, 120037, 150993, 110122, 137173, 189048, 79711, 158504, 110670, 53518, 174895, 2367,
    208065, 61991, 29038, 166589, 23515, 279298, 151634, 77315, 221785, 12614, 147248, 249871,
    186253, 204377, 225716, 164388, 15279, 312248, 192011, 209499, 133504, 296264, 6853, 211563,
    264668]
private theorem eq43 : m42 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 8, 3) (1, 0, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [79155, 207106, 25256, 35166, 8096, 33415, 135, 38856, 25494, 8274, 236039, 59062, 20662, 8499,
    226, 109823, 156687, 32385, 206344, 31916, 39421, 82753, 93380, 52342, 145314, 296843, 130509,
    92340, 36450, 171793, 70817, 70714, 206508, 54287, 1055, 76004, 59734, 203383, 156663, 110255,
    82662, 110105, 150974, 77930, 206084, 122379, 22691, 102382, 198651, 70804, 82928, 53358,
    122096, 112134, 142299, 138666, 2734, 151634, 225058, 72990, 135487, 112597, 112617, 249871,
    103028, 241274, 51079, 112693, 4684, 37163, 116760, 186253, 139368, 5528, 225716, 254523,
    73382, 132964, 15279, 66639, 193058, 275816, 43790, 247235, 117751, 121904, 264668, 253433,
    220932, 121120, 306489, 173251, 114778, 266185]
private theorem eq44 : m42 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 8, 1) (1, 0, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [79155, 207106, 64, 85100, 35166, 74695, 8096, 8182, 33415, 8295, 118948, 25354, 135, 8250,
    236039, 25494, 32385, 25542, 20662, 93284, 8499, 226, 156687, 39421, 36705, 33218, 8572,
    82753, 31916, 296843, 36396, 26047, 110288, 1055, 9786, 110255, 33320, 20868, 8544, 192715,
    59642, 203383, 171841, 26409, 82662, 269358, 54287, 230754, 22691, 95406, 36380, 8539, 59725,
    52653, 70817, 60444, 157683, 248775, 110449, 79711, 199469, 197005, 11135, 2367, 260661,
    112134, 169352, 232398, 32072, 62260, 129384, 12557, 72990, 111872, 112617, 103028, 104258,
    51079, 4684, 256887, 291714, 323811, 325432, 303060, 87915, 15279, 252141, 43790, 211563,
    325009, 184978, 253433, 220932, 81641, 114778, 114878, 121279]
private theorem eq45 : m42 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 8, 1) (1, 0, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [207106, 20200, 59015, 35166, 32289, 8182, 145128, 25494, 135, 25354, 20268, 26047, 76745,
    115912, 38856, 20662, 679, 8224, 8448, 211195, 206344, 31916, 8250, 102382, 198552, 145314,
    29087, 25827, 82755, 118548, 39421, 25519, 143022, 33218, 1055, 70714, 38926, 168766, 8539,
    230875, 9036, 21111, 21128, 232065, 192715, 59642, 38866, 108595, 156663, 82662, 28793, 36705,
    53242, 61479, 41130, 49110, 34393, 104258, 95406, 36380, 20812, 198651, 59838, 26321, 217213,
    52653, 118171, 82928, 77165, 150993, 157683, 248775, 235704, 77930, 60985, 174895, 2367,
    259143, 29038, 29734, 297988, 12122, 34238, 166589, 245475, 23515, 279298, 151634, 12614,
    35742, 249871, 103028, 224978, 116760, 186253, 125164, 30831, 139368, 214841, 280596, 256887,
    290896, 139474, 237206, 323811, 225716, 87850, 325432, 303060, 15279, 170132, 312248, 94863,
    7268, 7297, 211563, 81641, 114697, 114778, 121279]
private theorem eq46 : m42 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 8, 3) (1, 0, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [79155, 25246, 207106, 20144, 8096, 28307, 85100, 32237, 20200, 20169, 64, 74695, 135, 94354,
    82185, 32245, 35166, 8182, 32289, 8250, 51444, 8351, 25354, 219211, 49925, 25494, 8499, 20371,
    79223, 143022, 33218, 26047, 483, 95473, 31878, 74614, 8544, 129584, 20662, 51975, 20276,
    109950, 39421, 207915, 32385, 33472, 21332, 25542, 51887, 20812, 33308, 38866, 36380, 1055,
    1523, 52637, 60444, 80404, 31916, 36181, 118188, 224146, 52418, 71037, 9786, 110165, 38926,
    82662, 198874, 20531, 60004, 21111, 70685, 109999, 131105, 203383, 128237, 21310, 110081,
    39882, 151803, 131344, 29478, 269358, 2304, 95127, 1292, 224125, 192715, 92494, 59642, 91346,
    84828, 26379, 80274, 27409, 33259, 165470, 185641, 203291, 110042, 80240, 128323, 3327,
    119107, 37258, 8539, 1108, 39591, 120357, 203330, 26321, 82417, 283219, 84780, 185695, 26409,
    120338, 110122, 75159, 248775, 83466, 110449, 11692, 3304, 236562, 110889, 11135, 2322,
    130575, 37468, 37558, 78177, 12557, 95406, 100407, 36607, 207714, 52653, 128309, 28586,
    100368, 36705, 124168, 110476, 259143, 111333, 112085, 29734, 111445, 63124, 169352, 34167,
    158574, 297988, 32072, 63230, 213153, 4048, 232571, 244600, 111103, 72948, 62638, 37653,
    158100, 12533, 13536, 112453, 12614, 41472, 138786, 111903, 112617, 223438, 112662, 104258,
    37139, 12870, 112704, 164019, 112063, 139099, 73100, 296913, 30870, 218806, 286595, 269539,
    326939, 256887, 292920, 237206, 323811, 306395, 325432, 303060, 87915, 254528, 287701, 139607,
    176507, 15279, 15280, 268685, 176605, 261965, 250317, 279604, 226132, 33407, 143313, 15907,
    130714, 308165, 195137, 133656, 283127, 266348, 133853, 278593, 7268, 211563, 16934, 184978,
    89511, 7567, 308973, 190939, 283319, 114697, 255552, 114778, 177948, 121279]
private theorem eq47 : m36 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 4, 1) (1, 0, 1) c47 =
  m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [27276, 69957, 75779, 32213, 82737, 277982, 198552, 145128, 20268, 82259, 679, 38856, 345,
    70093, 118548, 192670, 29087, 77108, 51864, 8448, 142164, 197202, 168766, 29497, 8224, 25519,
    203229, 59838, 70932, 28793, 29459, 296862, 13225, 25827, 211195, 82755, 230875, 59604, 28768,
    9260, 11728, 3519, 86023, 184562, 2522, 122623, 30453, 3889, 129793, 77622, 120763, 13529,
    49110, 71600, 34393, 83074, 135497, 284846, 87850, 220160, 112982, 6612, 277716, 43608, 34684,
    43912, 7297, 277108, 128710, 275485]
private theorem eq48 : m47 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 8, 3) (1, 0, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 32213, 69957, 8153, 58977, 25401, 118948, 25529, 277982, 192670, 36512, 345, 82259, 93284,
    82751, 70093, 20868, 77108, 156687, 142164, 142674, 197202, 32330, 110288, 21223, 36654,
    104211, 54287, 12232, 51079, 27680, 70817, 28768, 82674, 296862, 260661, 3519, 129355, 54503,
    110819, 219602, 112134, 199518, 303752, 193828, 13202, 230754, 232398, 37472, 224647, 129793,
    96897, 112005, 135497, 87601, 42111, 214987, 112982, 119366, 140105, 15903, 277716, 128710]
private theorem eq49 : m47 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 8, 1) (1, 0, 1) c49 =
  m49 := by decide +kernel
private theorem sp49 : fastSparse 18 30 m49 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [204276, 32, 27266, 38697, 69892, 81901, 32213, 8124, 8153, 118948, 76738, 25529, 82751, 36512,
    8277, 9296, 59250, 217560, 58977, 20868, 156687, 100347, 118237, 21590, 20470, 110288, 110377,
    70817, 104211, 46241, 190615, 199026, 29497, 54285, 94513, 116946, 219602, 303752, 230754,
    232398, 199860, 117164, 12218, 224647, 224830, 223099, 87601, 119366, 15903, 37994]
private theorem eq50 : m47 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 8, 1) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [8124, 75789, 8153, 69957, 81901, 32213, 8277, 69892, 25401, 51687, 20268, 198552, 145128,
    277982, 118948, 679, 93284, 345, 25519, 8442, 8224, 29087, 280072, 197202, 29497, 51864,
    20648, 82755, 9296, 80432, 237472, 9801, 168766, 9881, 29459, 296862, 8448, 211195, 110290,
    198651, 70817, 9260, 156663, 28793, 10026, 82674, 46241, 10911, 54285, 30119, 138244, 13225,
    230754, 30453, 77622, 120763, 13529, 171922, 249871, 87850, 220160, 6612, 15903, 192282,
    43608, 43643, 24505, 34684]
private theorem eq51 : m47 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 8, 3) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [25246, 20144, 75789, 207106, 32213, 59015, 20200, 69957, 32237, 27276, 20169, 8173, 64, 94354,
    28307, 32245, 135, 145128, 32289, 165455, 8182, 25494, 51444, 82185, 277982, 25354, 20276,
    51687, 345, 8224, 8250, 20268, 76661, 25519, 33218, 143022, 38856, 79223, 20318, 192670,
    29087, 8448, 211195, 198552, 207915, 25827, 26047, 51975, 95256, 483, 77108, 20707, 31764,
    39421, 51617, 25542, 679, 32385, 26325, 32330, 230875, 129302, 1055, 70932, 28692, 28768,
    70415, 8539, 21111, 217976, 203383, 191000, 8407, 51864, 33308, 280072, 21332, 198651, 141248,
    38866, 33259, 38926, 168766, 28793, 110122, 53384, 51887, 20531, 36380, 80404, 60004, 203330,
    21128, 192715, 108595, 100368, 9260, 26379, 27409, 110081, 165470, 110042, 131142, 29459,
    60949, 2304, 29038, 52679, 36560, 48724, 224146, 39591, 120357, 144456, 35249, 232065, 224125,
    36593, 131105, 52653, 52418, 128309, 118171, 128237, 156663, 21296, 39882, 185703, 131344,
    248775, 83436, 29478, 29497, 236562, 29204, 11728, 30119, 2522, 13225, 62180, 224619, 97195,
    230754, 297988, 279298, 4556, 95406, 29973, 83074, 59838, 165491, 85531, 165699, 217213,
    59697, 27680, 207714, 77165, 92420, 36705, 120338, 151803, 45831, 29155, 235704, 31998, 10911,
    110449, 11692, 50198, 137241, 26576, 61098, 174895, 259143, 86023, 185195, 34167, 12108,
    29372, 228983, 94701, 30453, 245475, 129793, 194314, 213153, 232571, 12345, 151618, 244600,
    120763, 62546, 23581, 197118, 168409, 120778, 158102, 156707, 12614, 297724, 22812, 96686,
    147271, 182236, 12781, 77765, 71600, 34393, 4568, 104258, 29966, 12870, 83976, 125164, 324743,
    30831, 30870, 64580, 280596, 108179, 139474, 284846, 323811, 155460, 325432, 287701, 220160,
    15279, 133240, 113213, 6612, 15907, 130714, 295713, 294201, 275823, 192282, 187103, 195137,
    43608, 198288, 275095, 129228, 149144, 187479, 211563, 244993, 212404, 190939, 130236, 46683,
    31353, 68431, 141126, 17900]
private theorem eq52 : m36 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 4, 3) (1, 0, 1) c52 =
  m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [8124, 58966, 35115, 115851, 20218, 80357, 59073, 76839, 79843, 39263, 31818, 136619, 76745,
    118667, 82259, 74660, 102382, 70552, 31916, 26347, 60042, 82911, 59807, 80240, 261063, 52803,
    31792, 110376, 151080, 28752, 77928, 77059, 304932, 182019, 30095, 75501, 122623, 62566,
    77685, 96788, 49110, 37164, 166267, 278366, 7940]
private theorem eq53 : m52 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [35166, 129776, 74695, 219211, 49925, 82737, 76839, 8096, 74660, 59104, 31878, 82259, 135780,
    92494, 93553, 20371, 129584, 52637, 110165, 80240, 110889, 119107, 49110, 20812, 203229,
    102382, 52803, 84780, 83466, 53369, 261063, 256540, 37258, 122623, 77685, 132069, 37139,
    103547, 135497, 256887, 226041, 112982, 33407, 308973, 128710, 177948]
private theorem eq54 : m52 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 8, 5) (1, 0, 1) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 18 30 m54 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [8124, 8153, 35166, 69892, 25401, 20218, 129776, 49925, 219211, 74695, 85100, 31878, 1523,
    110376, 93553, 8096, 109950, 1292, 80240, 199026, 20371, 20812, 110290, 786, 20908, 71037,
    10026, 9881, 46241, 96105, 83466, 128323, 37258, 30307, 158574, 37164, 87915, 226041, 278366,
    42837, 33407, 308165, 43643, 308973, 268929, 177948]
private theorem eq55 : m52 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 8, 5) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [8124, 69892, 35115, 20218, 219211, 59073, 74695, 39263, 109950, 48367, 76839, 82259, 74660,
    135780, 93553, 136619, 1523, 110376, 199026, 77059, 304932, 222715, 182019, 49110, 20812,
    198520, 102382, 31916, 31792, 110007, 151080, 786, 9881, 46241, 96105, 77928, 129724, 261063,
    30307, 11472, 232322, 37164, 33033, 226041, 278366, 42837, 308165, 43643, 212029, 7940]
private theorem eq56 : m52 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 8, 7) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R08.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,4,3) (1,0,1) R08.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,4,1) (1,0,1) R08.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,4,1) (1,0,1) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,4,3) (1,0,1) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,2,-1) (1,0,1) R08.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,2,-1) (1,0,1) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 29 dirs17 dirs29 (4,0,4) (0,1,0) (1,0,1) R08.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 29 dirs17 dirs29 (4,0,4) (0,1,0) (1,0,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo3.R08.PosY
