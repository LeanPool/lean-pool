/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R08Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R08.PosY
/-- Packed bitset 0 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask0 : Nat := sunMask% [
  "98888a888afaffffff999bff88a8fa9ff99b8888aaffffffc8f89af8a8bacfccceaafbafffffffa888cb8c",
  "89dafcccceg30/988f8f9aa9899d9f99ddcdefbabbfad8c998f889f8988988bafbafbfc98fb889c8ffffff",
  "fc898cd88b88fffffffccccfeeccffffffffeeeeeffdffdffddddffcceefdfdddfccdfdffcccefefeeefee",
  "feefefcdcfeccfdfcccddffcccefccfedfffffff98889a9999ffffffffaaaaaf88a8889d9d9bc888aa9888",
  "cac888bafa88a88888f8bffaaaaf8d8g14/c8888c88a8affffffd888888888f8ffffff999bdf88a988fdf9",
  "998898aa9988efdff999f8a9a8c88888aafaaaaff9afa88fc8888998ffffffd99bf9g114/9f8888988af8f",
  "fffffaaaaafaaaaae9d99998888aafeabfad88898fbbbbbffffffaafaaaaf898fa888f8b999ddfc8889c88",
  "aa8fffffff89ba8f88bf8fffffff98bcff8a988ff9999fccfeefccdccf99999fa89a8f889f8fbfbafff898",
  "fff89c8f88998fcf988f88b8afffffff8f88ff8f8f8fffffff8fbfff8ff9cfdf9f9f8f8aaf8fac8f8f898f",
  "ffffff8faf8fffffffff98ffffeeef8f9b8fcf88ffcffccffffff9f8f8ac889faffffffa88a9f88a88afff",
  "fffcffcee98ccaac8889af88fae88898beefeeeffffffa888eab8899afc888ag12/99f8d8f8f9f8ffffff9",
  "8fa8fbafaaa9df99bffffff98f888f9f898fff8a898f898ffffffbffbafb9f8c898f998fef88af8fa88fff",
  "fff998c8a8f88f8ffffff8a9a8fccecfc9d9999cffcee988a88c8af98f8c8a988888fffffffaf8fcfa888c",
  "899d999ffffffc88f8affffff98f8f888fcf8ffffffccfeff88f8f8bdf9fb8cf8fa98f8f8c8f9f8f8f8f88",
  "8f8f8abfffaaff9ffaefafa88g10/cffbfcffffffb8a8f8efecfcffffffbaafffb9b9f9bdb9fde8a8fab8b",
  "8f8e8e8f8f8b8f8a8fff8aafaffbfb9ffb9b9fbf8e9f8fef8f8eaeaf8fffffffeeeefdfddfdffffffabaaa",
  "f88a89cbd999d8f88aebaaaafccccfcf999bd98888cffffffaf898fecdecc88899cff88ccc88a8cfffffff",
  "d9fb9a88af9ffffffaa8aafa8aaa8bf9bb9a99aeabf8aa8ecfebaf88ea8fd9bb9aafaaaff8bafffffffa88",
  "bb8ffffffec8aacfffffff8f898f8fafcfffffff8fa8ff8f888fff9dff8f8faf8f88ffcf8f8f8f8a8fcf8c",
  "8fafaaffff98ff8f8c8f8f99ffefaaag12/d9ba8afbbafaffffffc99a8fd9b88bdd999fff98aafb9f8acfd",
  "fdeffbabfd998aaebfaeaef998feffaeacddd9affdccff99fbbffffff9888f8g12/b88affbbfffbbffbfbf",
  "999g16/99f99988fabefafabf89ffbf88f8f989f8fc8ff8d88bf8fffffffeafag13/8eff8f8cbf8ffd9fbf",
  "8c8faf9c8fcfcc8f9ffcffff8c8f8faeffbfefaf8fed8fcfaeaffffccfcfdd9f9g13/ccccfcffffffcccfd",
  "fcceccdddddddcccceefeeeeefedcdcfeeeeeccdccfeeffeeffcdcfffeeecfdcddcfcccfcdccedcffffffd",
  "ccdfcecccfcffffffccceefccfcecddddffccceeefcccecg12/ccceeeeefeeeefcdffedccecccfdfffddff",
  "dcceeecffffffd88a88cf8af8ffffffca8a8fccaa88fd9b99d9dbfbffffffe88ad8f98ea8c88a88eafafae",
  "fafafeaaaeafffffffc9f88c88a98ffffff988f8888aff8g12/8caf889ddf9b888fae988f88c88ff8fffff",
  "fc88f88aeffaaafffcfa89fca888f98fc8fa8d99f99ffffff"]

/-- Packed bitset 1 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask1 : Nat := sunMask% [
  "98888a888afaffffff999bff88a8fa9f999b8888aaffffffc8f89af8a8bacfccceaafbafffffffa888cb88",
  "899afcccceg30/988f8f98a9899d9f99ddcdefbabbfad88998f889f8988988bafbafbf898fb889c8ffffff",
  "fc8988d88b88ffffffdccccfccccffffffffeeeeeffdffdffddddffcceefdfdddfccdfdffcccefefeeefee",
  "feefefcdcfeccfdfcccddffcccefccfedfffffff98889a9999ffffffffaaaaaf88a8889d999b8888aa9888",
  "8ac888baf888a88888f8bbfaaaaf898g14/c8888c88a8affffff9888888888f8ffffff999b9f88a988fdf9",
  "998898aa9988afdff999f8a9a8888888aafaaaaff9afa88fc8888998ffffffd99bf9g114/9f8888988af8f",
  "fffffaaaaafaaaaaa9d99998888aafaabfad88898fbbbbbffffffaafaaaaf898fa888f8999999fc8889c88",
  "aa8fffffff89ba8f88bf8fffffff98b8ff8a988fd9999fccfeefccdccf99999f889a8f889f8fbfbafff898",
  "fff89c8f88998fcf988f88b8afffffff8f88ff8f8f8fffffff8fbfff8ff98fdf9b9f8f8aaf8fa88f8f898f",
  "ffffff8faf8fffffffff98ffffeeef8f9b8fcf88ffcffccffffff9f8f8a8889faffffff888a9f88a88afff",
  "fffcffcee9888aac8889af88faa88898beefeeeffffffa888ea98899afc888ag12/99f898f8f9f8ffffff9",
  "8fa8fbafaaa9df99bffffff98f888f9f898fff8a898f898ffffffbffbafb9f8c898f998fcf88af8fa88fff",
  "fff99888a8f88f8ffffff889a8fccecfc9d9999cffcee988a88c88f98f888a988888fffffffaf8f8fa888c",
  "8999999ffffffc88f8affffff98f8f888f8f8ffffffccfeff88f8f89df9fb88f8fa98f8f8c8f9f8f8f8f88",
  "8f8f8abfffaaff9ffaafafa88g10/cffbf8ffffffb8a8f8efecfcffffffb8afffb9b9f9bdb9f9a8a8fab8b",
  "8f8e8a8f8f8b8f8a8fff8aafaffbfb9ffb9b9fbf8a9f8fcb8f8e8aaf8fffffffeeeefdfddfdffffffabaaa",
  "f88a89c9d999d8f88aebaaaafccccfcf999bd98888cffffffaf898fecdecc88899cff888cc88a8cfffffff",
  "99fb9a88af9ffffffa88aafa8aaa8bd9bb9a99aaabf8aa8e8fabaf88aa8f99bb9aafaaaff8bafffffffa88",
  "bb8ffffffe88aa8fffffff8f898f8faf8fffffff8fa8ff8f888fff99ff8f8faf8f88ff8f8f8f8f8a8f8f88",
  "8fafaaffff98ff8f8c8f8f99ffefaaag12/d99a8afbbafaffffffc99a8fd9b88bdd999fff98aad99f8acfd",
  "fdefbbabfd998aaebfaaaef998fefbaeac9999affdccff99fbbffffff9888f8g12/988affbbfffbbffbfbf",
  "999g16/99f99988fabafafabf89ffbf88f8f989f8fc8ff8d88bf8ffffffbeafag13/8cff8f8cbf8ffd9fbf",
  "8c8faf9c8f8fcc8f9ffcffbf8c8f8faeffbfafaf8fad8fcfaeaffffccfcfdd9f9g13/ccccfcffffffcccfd",
  "fcceccdddddddcccceefeeeeefcdcdcfeeeeeccdccfeeffeeffcdcfffeeecfdcddcfcccfcdccedcffffffd",
  "ccdfcccccfcffffffccceefccfcecddddffccceeefcccecg12/ccceeeeefeeeefcdffedccecccfdfffddff",
  "dcceeecffffffd88a88cf8af8ffffffc88a8fc8aa88fd9b99d99bfbffffffc88a98f98aa8c88a88eafafae",
  "fabafeaaaeafffffffc9f88c88a98ffffff988f88888ff8g12/88af889d9f9b888faa988f88c88ff8fffff",
  "f888f88aaffaaafff8fa89fca888f98fc8fa8d99f99ffffff"]

/-- Packed bitset 2 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask2 : Nat := sunMask% [
  "988ffb99fbg14/bbfbfbfffb9bf9ffbfffffffeafabbffffffcfcceffafbafffffffaac8cbfffffffccccg",
  "33/bfeffffdcfff9fdbffffefffbbfbffebfbffffffffebeffffbg10/d9dbfffffffffdcfff8bcbg15/dff",
  "ffffffeg13/ddffffffffdfddffeg14/effeg11/efdg15/eg18/dfdg15/cfcfdfdfddffcffeffccceffeeg",
  "10/dccfdfffeeg20/ccccdffefffffffffdfcfc9bbfbfbffffffbbbbg11/9d998ffef9f8ceg14/de8fdeef",
  "eeg254/a9fadfffbfdffffffffbbeffaf98fffbbbffffffffecdeffbbbbffffffffbc9fdfbfbg10/c9cdff",
  "fffffefdcfffcfcffffffff8ff9ff9f9f9fffffffbfbfff8ff9dfffbfbf8fffff8fad9fafabffffffff9fa",
  "fdg15/eg11/cdfffffdfffffff9f9ffbdbfdfbffffffaebeff99ff9bg12/98dcabeebebfffffff9ffd9fee",
  "feeg20/cdccg13/9ffff9g12/befaafbafaab9df99fffffff9ffa99fbfafbffffff9ff89g16/ccdfffffff",
  "efffffffb8bffffffbfafabbffbfbg13/efeffbffffbffffffbbaafbfaafbbffffffbbeaag13/baeaeg17/",
  "abfffffff9fffdf9fdfdg13/bfffffdfdfbfdfffff9fdfffbfffbfffffff9fdfffbfffbg36/bbbg16/abff",
  "fbfffffbfbbfffaffffbabaffeaeafffffffffbffffeefag21/efeffefebfffffffffeffefdffffdffffff",
  "abbfaf88fffdg10/afbaafafeeefffffffffbbeg15/eedfedffffffffcfedcfcfaffffffffdbffdfdfffdf",
  "fffffaabeffa8faadfffffdb9ffefbfabadfefebffffffffdfbfdaafeag25/efabag116/9fffbg12/ebfaf",
  "fd9f9fbddfdfffffffffbfffbeg11/d9f8g14/effafbg24/9cfff9g12/bffbffbffffbbffbfbfdg22/9dfc",
  "ffbefafbffffffbffff9g12/dffffbfffffffeefag13/afffffcffffffddfff9cffeffdefcfeeeg10/dcff",
  "feeg10/efcfcffffffffccfcfffdg15/dffffdffffffefffffccfdcddddfdddcfffffeefeffeg10/cdddcf",
  "eeffeg21/cdffdfcfdg115/d8ffc9fffbfbffffffeafbafccfbf9ffffffd9g11/bfbfbffffffe9fb8deffb",
  "fbffffffeffbebfffffffdffcdcffffbfffffff9ffdff9g23/ddf9ffdfffff88f89faaffbg13/effabffff",
  "fffadfcbfffffffccffdff9f9bffffff"]

/-- Packed bitset 3 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask3 : Nat := sunMask% [
  "fecffffbg29/bg11/afeg15/ag11/acfcbfffffffecfcg40/ddg51/dfdg57/dg33/eg68/dfdg10/effffff",
  "fffeg41/cfcdg12/dfefdg28/ddffag28/eefeg255/edffffffffdg10/effeffeg51/cfddfffffffeffcg1",
  "40/eg28/efbebg38/effeg13/9g18/efeefffffff9ffd9g14/bfefbg28/eg17/afffffffffafaffffffbg1",
  "3/efffffffffbg13/aafbbg25/eg20/affffffffdfffff9fdg39/bfffbg13/bfffbg55/eg10/bfbffffag1",
  "0/eaeeg14/effeg165/efeg15/bg11/efebg16/eg28/bfbg139/dfffffddg51/bg24/beg28/bffffbg30/b",
  "efeffffffffbffff9g25/eefag31/beffefffffffeeeg15/eeg10/efcfcffffffffccfcg41/efdfdfdg57/",
  "cg123/d8ffcffffffbfffffffeffffdffffdfffffffbg11/bg16/effffbffffffefffeffffffffdffeg14/",
  "9ffdff9g24/df9g14/aeffbg17/bfffffffadfcffffffffddffdg12/"]

/-- Packed bitset 4 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask4 : Nat := sunMask% [
  "fecffbffdg16/bfffbfffffffbfeeffffffffafefffbbdfbfffffffaffeffffffffecfcffffffffecfcg37",
  "/dffddg23/bg13/bfffffbfffffbffddg15/bfbffffffffcffffffdg10/eg11/ddffffefeffffffffeffff",
  "ffeg10/eefeg27/efeffffffffdg23/effdeddfffdg15/efffffdffdg12/efcfeg15/cffdfffeffffffffd",
  "c8fdbg27/ddbeefeg15/aadfbffffffeefefbeffdfffb9fdg15/bg117/df9f999fdff9g12/bbffbfffffff",
  "bbbfbg14/bbfbbg12/bf9ffffb9ff9fffffffddfdbffbfbffffffff8bff9fffff9g10/effbffabffbfbbfe",
  "ffeffffffffbbfbffaefag15/efefffafdffffffffcffcffeafag117/afabg22/abffffffeffeffffffffe",
  "faebfffag21/aeaefbfffffffeefebg12/dffff9fbfdf9fffffffefeefffffff9ffd9bg13/bfefbfffcbdg",
  "16/effffecdg16/afffffffffafabbffffbg12/efffffbfffbbg12/eaafbffaefbbg12/afefefaebfeg14/",
  "effaffffffff8fff9f9fdfbfffffffefefffbg11/efefffffffffafffbfffcf9fffffffbfffbfffdfffefe",
  "fbg33/dfdfffffffeffffbbfdffbfbdfdfafeffffffffeaeefffabcf9ffffffeafeffbfbffffffdfffffff",
  "ffeg143/efefffbffbfffffffbbg11/efebffeefeffffffffafeag26/eeeeffffffffcffddfdfffdffffff",
  "feffeg11/dffag11/efffbfefffdg10/afffffeffbffd9g31/bg17/bfffbddddg22/bg26/bffffffffdg15",
  "/dccffdg13/efeffbbfffbbffffbfbg18/9df9ffffffbefeffbf8dffff9cf9g14/ag10/eefbg14/effeg13",
  "/aeffafffffffeeefbg13/aeffbfffffffefcfcffffffffccfcg43/dfddddffefeg15/efefffffffefffef",
  "ffcfffffefefffffffffcffdg121/88fa9fffffbfffffffeffffffffb9ff9ffbfbg11/bbffbfb9fb9fffff",
  "ffefffbffafeffbafeffffffffcdfebfeafbffffffff8ffcffdg20/89fddf9bfbbfbffffffffaaffbg16/b",
  "bfffffffa9fcbfffffffddff9g12/"]

/-- Packed bitset 5 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask5 : Nat := sunMask% [
  "ffdg22/bfffbfffffffbffeffffffffefeg15/bg11/edg10/ecfeg37/dfffdg37/bg107/effeg38/dg23/e",
  "fffeddg19/efffffdffdg14/cfeg15/eg17/bffbg27/ddbfeg18/adfbffffffeefefbfffffffb9g135/dfd",
  "fdffffffdg62/dfffffdffdg268/eg21/eeffffeg34/eefeg18/bfbfdfdfffffffefeg11/dg17/efbfffcg",
  "163/bfdfdfffffffffefffffbg23/efffbg13/bfffbfffffffeg47/effffbfffffbfbffffag10/eeeeffff",
  "feffffffffeffeg21/eg143/efffffbffbg20/effbfffefeffffffffag59/effeg30/bg61/bg22/dffdg93",
  "/efeffbbg11/bg18/bg17/9g37/bg17/eg13/bg15/bg13/eg11/efeg11/efcg43/dfdffdg38/dg143/9g16",
  "/efffffffffdg20/bfffff9ff9fffffffefffbffffffffag10/cdg46/ddf9bfbbg40/ebffbg24/"]

/-- Packed bitset 6 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask6 : Nat := sunMask% [
  "fecg34/bffeffffffffafeffffbffbfffffffag11/ecfcffffffffecfcg37/dffddg37/bg11/bfffdg15/b",
  "g41/dg33/effeg29/eg35/dedg20/efffffdffdg32/cffdfffeffffffffdcefdg28/ddbfeg18/affbfffff",
  "feefefbfffffffbdfdg242/efffffffffdg44/eg23/eg10/eg172/efbebfffbg34/effeg20/bfdfbffffff",
  "fefeffffffff9ffd9g16/efbfffcg24/cg17/afffffffffefeg44/eefffffeg22/effeg17/effffffffdff",
  "fff9fdfbg37/bfffbfffdf9fffffffbfffbg55/efffffffdffbfbdfdfag10/eaeefffffcffffffffebfeg1",
  "65/efeg14/bbg11/efebfffeg12/eg39/eg17/eg29/efffbg29/bg54/ddfdg49/bg54/bffffbg20/9df9ff",
  "ffffbefeg10/dff9g25/effbg31/beffafffffffeeefbg13/aeg10/efcfcffffffffccfcg43/dfdfdg21/e",
  "g23/efefffffffffcg124/89ffffffffbfffffffefffffffffdfffffffbg11/bffffff9ff9fffffffefffb",
  "ffffffffeg10/cdffffeag10/9g29/ddf9bfbg11/aeffbg17/bfffffffedfcg25/"]

/-- Packed bitset 7 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask7 : Nat := sunMask% [
  "fedg34/bfeeffffffffefeffffbdfbfffffffbg11/ecfcffffffffecfcg37/dffddg37/bg15/dg26/dg17/",
  "eg11/ddffffefeg26/eg41/dg23/effdefdg19/efffffdffdg14/cfeg15/eg17/bg30/ddbg20/affbfffff",
  "feefffbfffffffb9g244/dfffffffffdg62/efffffeg250/bfdf9fffffffefeg11/dg17/efbfffcfdg22/c",
  "dg139/9fdfbfffffffeg29/efffbfffdf9fffffffbfffbfffffffeg37/dfdfffffffefffffffdffbfbdfdf",
  "ag10/eeeefffffcffffffffebg167/eg16/bg12/effbg17/ag38/cffdffdfffdfffffffeg14/dg18/bffff",
  "fdg10/afffffefffffd9g31/bg22/dfddg22/bg35/dg45/bg25/9dffffffffbeffffff8fffff9ffdg28/bg",
  "17/eg13/bg11/efffbg13/afffbfffffffefcfcfffffffffcfcg43/dffdddg34/efffffffffefeffffffff",
  "feg124/89ffffffffbfffffffefffffffffdg20/bfffff9ff9fffffffefffbffeffffbag10/cdg16/8g26/",
  "cdfdff9bfbg11/eeg19/bffffffffeffeg25/"]

/-- Packed bitset 8 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask8 : Nat := sunMask% [
  "ffffff1d20821d7092bf22af1d20a35d3193fdf0a23f22a25da4c2ffffff3d20f2ffffff1f31bf5d6cc71d",
  "33d31f60f23f23a25f74ceg12/2f5fd0abf2ef2901c9795fd1fdf5d52b2fe239f0cfffffff2920cfffffff",
  "3f11ff7d44c42900c82d40f42b63e26d5cc4ffffff1900f82b72faab62fff908f9d911f9fff0f82b22fa19",
  "04ffffffff2f20f8ffffff1f51ff4d4efcab32ff0950f82bf3fa4f5ffcffffff19048f1950b0bb22af1902",
  "a559119119f1803b2fa23b22f2g18/3f11bf5dc4fc19008019c0f23b27a27f7ff6g12/0f509faf22afff23",
  "afffffff0ff0af2f6faf1f00cfffffff2f22afffffff1f11bf4f4fcfff2faf1ff1ff2f23ffcf54cfffffff",
  "190082595098bf22af1f0081ffffff19f5993ba2a2fb22f2ffffff3911d1ffffff1f11bf5dc4cc7d64c41b",
  "40f03b23a25d54c4ffffff5d46ff5d56dfef66ffffffff5dd5df4df4dfefefff5d66dfffffff7d44dfffff",
  "ff5fddff4d44ff5d55df4f45ff6f67ff4dd4dfffffff1fffb0ffffffafafbf0f8f91599ff109ff902bafba",
  "198fd0ffffff2b8fb0ffffff1f9fff6dcfdc0daf9289cff02bafbf4ddff4ffffff9df88809f390aff2af19",
  "f089f9f1d919f0802bf2b219f9d3ffffff3bf2a6ffffff1ff1bf5df5d50bf08009f0f02bf3e24df4ccffff",
  "ff5ff4c51d5090bbf2af0934f159119119f0902b32af7f74ccffffff291180ffffff1f9bbf4d54c4095484",
  "0950f02b33a34d54e4ffffff3b22a32b76f3ef66ef3f22a3fb33b3fff3a3ffffff3b22e3ffffff2b22a3ff",
  "ffff3f33bf6f66ef2b22a36b63f32b23a36f76e7ffffffbfaaeaabfabfffffffabbaabfbfbbbeffeeeafaa",
  "aabbbffaffffffabfaeag12/efeeefbbbbbbabeafeababbafffefeg115/920caaff6faab22ef8920c9df31",
  "f98ff0c9ab62ebd9a8c8fffffff928c8ffffff9f31ffdd75dd8960d8a960f8ab23efddf7dfffffff191f95",
  "f95391abaaaf0902815f139f0bf280ffffff1902c0ffffffa98a8fffffffff13bf6d46c40902f0f942f02b",
  "23a37d56c6fffffff988a8fbfafffbaefff9f88df9d9f9fdf8aafbaaaff998c8fffffff9c888ffffffff99",
  "bffffffff98888fdc8fffbbbfbg12/d9ac8ac9f8f8abaaaf89a889dffdddc9fa88ffffff9da8c8ffffffb9",
  "bfb9ffffff9fb9bfcdffcc89a8898be8f8ffffffcffcccg14/55d5bf33bf1911f159159119f1913f33f35f",
  "55dfffffff391191ffffff1f11bf5f55d51d159199d9f93b33b35d57d7ffffff7f66e64d54dcef6fef6d44",
  "d5fd75d5fdf4df6f66e65d44cg19/5f55ff4d44cf6f66feffffff7f77f74d54c4fffffff98a889f53b1fff",
  "fffb91391d9f39199f2c0abfab2f98af8ffffffa982f0ffffff9f33bffffffffb06808942f0ab23b2cd76d",
  "4g12/99d999bf33bf191199ffffff19f1913b33b35d57d5ffffff391191ffffff9f99bf5d55d5199991195",
  "9f1bbbbbb5d55f5ffffff1fa0f2dff8f8ffa3ff1ff0f9ff9ff93ff2f2bfa2f31f91ffffffff7f80f0g12/5",
  "fc4f4ffffff5ffcf43ff3f2ffd4f4ffffff19f08009ff90abffaf49f88159f19189f084fbf2a219f8c0fff",
  "ffff9f080g12/4ff4c40bf2c009fff0abfbaa5dfdd5g108/"]

/-- Packed bitset 9 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask9 : Nat := sunMask% [
  "ffffff1d20821d7092bf22af1d20a35d3193fdf0a23f22a21d24c2ffffff3d20f2ffffff1f31bf5d64c71d",
  "33d31f60f23f23a25f74c6g12/2f5fd0abf2ef2901c1795fd17df5d52b2fe239f0cfffffff2920cfffffff",
  "3f11ff7d44c42900c02940f42b63e26d54c4ffffff1900f82b72faab62fff900f95911f9fff0f82b22fa19",
  "04ffffffff2f20f8ffffff1f51ff4d46fc2b32ff0950f82bf3fa4f5ffcffffff19048f1950b0bb22af1902",
  "a559119119f1803b2fa23b22f2g18/3f11bf5d44f41900801940f23b27a27f7ff6g12/0f509faf22afff23",
  "afffffff0ff0af2f6faf1f00cfffffff2f22afffffff1f11bf4f4fcfff2faf1ff1ff2f23ff4f54cfffffff",
  "190082195090bb22af1f0081ffffff19f5913b22a2fb22f2ffffff3911d1ffffff1f11bf5d44c47d64c41b",
  "40f03b23a25d54c4ffffff5d46ff5d56dfef66ffffffff5d55df4df4dfefefff5d66dfffffff7d44dfffff",
  "ff5f55ff4d44ff5d55df4f45ff6f67ff4d54dfffffff1fffb0ffffffabafbf0f8f91599ff109ff902bafb2",
  "198fd0ffffff2b8fb0ffffff1f9fff6dcfd409af9209cff02bafbf4ddff4ffffff99f88809f390abf2af19",
  "f081f9f1d119f0802bf2b219f1d3ffffff3bf2a6ffffff1ff1bf5df5d50bf08009f0f02bf3e24df4c4ffff",
  "ff5ff4c5195090bbf2af0934f159119119f0902b32af7f74c4ffffff291180ffffff1f13bf4d54c4095484",
  "0950f02b33a34d54e4ffffff3b22a32b76f3ef66ef3b22a37b33b3fff3a3ffffff3b22e3ffffff2b22a3ff",
  "ffff3f33bf6f66ef2b22a32b63f32b23a36f76e7ffffffbfaaeaabfabfffffffabbaabfbfbbbeffeeeabaa",
  "aabbbffaffffffabfaeag12/efeeefbbbbbbabeafeababbafffefeg115/920caaff6faab22ef8920c9df31",
  "f98ff0c9ab62eb99a8c8fffffff920c8ffffff9f31ffdd75dd8960d8a960f8ab23efddf7dfffffff191f95",
  "f95391abaaaf0902815f139f0bf280ffffff1902c0ffffffa98a8fffffffff13bf6d46c40902f0f942f02b",
  "23a37d56c6fffffff988a8fbfafffbaefff9f88df9d9f9f9f8aafbaaaff998c8fffffff9c888ffffffff99",
  "bffffffff98888fdc8fffbbbfbg12/99ac8a89f8f8abaaaf89a889dffddd89fa88ffffff99a8c8ffffffb9",
  "bfb9ffffff9fb9bfcdffcc89a8898be8f8ffffffcffcccg14/55d5bb33bf1911f159159119f1913f33f35f",
  "55dfffffff391191ffffff1f11bf5f55d519159199d9f93b33b35d57d7ffffff7f66e64d54d4ef67ef6d44",
  "d5fd75d5fdf4df6f66e65d44cg19/5f55ff4d44cf6f66f6ffffff7f77f74d54c4fffffff98a889f53b1fff",
  "fffb91391d9f39199f2c0abf2b2f98af8ffffffa902f0ffffff9f33bffffffffb06808942f0ab23b2cd76d",
  "4g12/99d999bf33bf191191ffffff19f1913b33b35d57d5ffffff391191ffffff9f99bf5d55d5191191195",
  "1f1bbbbbb5d55f5ffffff1fa0f29ff8f8ffa3ff1ff0f1ff9ff93ff2f23fa2f31f91ffffffff3f80f0g12/5",
  "fc4f4ffffff5ff4f43ff3f2ffd4f4ffffff19f08009ff90abffaf09f08159f19109f084fbf2a219f0c0fff",
  "ffff9f080g12/4ff4c40bf2c009fff0abfbaa5df5d5g108/"]

/-- Packed bitset 10 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask10 : Nat := sunMask% [
  "ffffff3ff3dffff7f7bf37ffbffbf7df3fb7ffffff7f33b75ff5d7ffffff3f73g14/5f7dd7g11/73fffb77",
  "ff7dg25/6ff3ff795ff7ffffff2b2fe6b9f8cfffffff2b62eg13/7f55dffffffffdc5ff2b63e66ddcc6fff",
  "fff79f3fdff77feebfafffffffff911fdffffff6b22fedb8cffffffff6f60fcg12/4d4efcfffffffff7ffe",
  "bfbfe6fdffcg122/5cffff3aag21/6fafff19dfffffffff6aag28/dffff2bffffdccfffffff3bfbb7ff7ef",
  "eff7eeg19/7ffee6g12/bbfbg17/eeeg11/7bbfbaf7ffee6g119/5g23/7g11/eg14/cff4g13/dcfdcfffff",
  "ffdcff5fffffffddffeffffffbdfb9dfff7f5bff3bf3bffbff9f1fdffffff2bf2b719f9d7ffffff3bf2b7g",
  "25/dfff52bf3ff7dffddffffff7ff7d5fff4ffbbf2fffbf6f75ff1bfffffffeff6ef7ff4cdffffff3bf195",
  "g15/4cdfffffffdf5fd2bf3af6df6f5fffffffff3bfff76f7ff76effff2a7fb33b7g13/b2ff7ffffffff62",
  "b7g15/6efffffffffe7f7fb2fa7g15/bg17/eg16/aafffbbffeg26/eeg15/baffefffefeg115/bfbg11/bf",
  "fbbfffffffbffffffffabfafffbfafefffffffbfafeg30/ebfbg14/b9fffdfffffdbbbfffbbffffff5g28/",
  "9dg17/7ffefffffffdefffbbg17/9fbbdfffffffbbefffbfaaffdfdfdfffffffbaaaffbbaeffffffffde9a",
  "dg25/dedfffbbbg134/bf33bf3bfbf7d91fb5ffffff3f33f75f55dfffffff395195g12/5f55ddg19/dd7d7",
  "ffffff7ff7f7ffd4fcff7fff6ffef7ff77f7g42/6f44g14/7ff7f76fdcf4g10/9dffdffdffffffbg17/aff",
  "fbg13/eddffcg25/dcffdffefbeedfffcg14/ddfdffffff7ff7g14/7f7ff75d57d5ffffff7d5fd7g12/5d7",
  "5dfffffffffddf7g126/39f395fffffcabffaf6ffba7g13/bffa699fbf5fffffffff394g12/cfffccfffff",
  "ffdfff5affbaefdffd5g108/"]

/-- Packed bitset 11 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask11 : Nat := sunMask% [
  "g10/dg128/9dg10/bbffefbfefffffffffbfeeg15/ddfffffffffdcdffffefeeg13/9g23/9dg10/bbffffb",
  "bg12/eg16/dg16/bg162/efffffbg11/eeg34/affffffeg229/dg35/eg14/effeg14/dffdfffffffdg26/b",
  "g14/bffbffbg10/ebfffffbg11/bfebg31/ebg28/bffeffffffffdffdffffffffeffeeffffeffffffffbff",
  "fbg16/dfffffffffdfdg24/bg10/eeffffeag20/bg12/eebg27/effffbeg36/eg16/aefffbbg46/baffeff",
  "feg134/bbg16/abfefffbfefefffffffbfefeg30/ebg16/b9fffdffffffbbbfffbbg66/eg22/9ffbdfffff",
  "ffbbefffffebffdfdfdg15/eg10/efag33/bg135/bfffffbbffffdddffdffffffbg17/bbg70/effeg52/dd",
  "g23/eg12/9dg30/afffbg45/cg96/dg11/dg140/abffafeg18/bffaefbg15/eg17/dfffffffdffffeffffe",
  "g114/"]

/-- Packed bitset 12 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask12 : Nat := sunMask% [
  "g52/dg86/dg14/efffffcg11/eg15/dg10/defffffefeeg17/dg23/dffffffffeffeffeg11/effeg35/eg1",
  "64/dg79/eg22/eeeg57/eeeg119/dg35/eg14/effeg14/dffdfffffffdcg14/efffffffdfffdg19/dfffdg",
  "13/dffdg10/eg65/eg23/eefffffedg37/dfffdffffffeg140/eg16/eeg52/effefffffeg153/efffffffe",
  "fffffffffeg51/dg84/eg26/dg23/dg312/eg77/effefeg10/ddg48/eg31/cffdffffffeg228/dffddg10/",
  "eg30/dg11/eg17/dfffffffdfffdfffffeg114/"]

/-- Packed bitset 13 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask13 : Nat := sunMask% [
  "g10/dffff7f7fff7fffffff7ff7g11/77fffff7d7ffffffff77g16/7fd7g17/7g33/3ffff5ff7ffffffff6",
  "fe6fffecfffffffff73g16/57dfffffffffc7fffff7g19/dfff7fffffbg10/13fdffffffff3fffff9g11/7",
  "3g16/5ffdfffffffff7fffffbg230/bfffffff7efeff7feg19/7ffee6g12/bffbg43/7g119/5g23/7g11/e",
  "g17/7g17/dffffffffeg14/effffffbffbfdfff7f5bff3g11/3fdffffff3ff2f73ffbd7ffffffbff3g35/3",
  "g23/effbff2ffffffff5ff3g11/eef7ffeefffffffbfffbg16/7g14/7ff3bf7ff7g11/3bfff7fffff76g10",
  "/bg17/2g11/73bg27/e7ffffffbg16/bg17/eg17/eg61/eg132/bg17/bg71/bg11/bfffffbfffffff5g47/",
  "7g11/eg24/bbdffffffffbefffffaaffffffdg14/baeg11/bg27/effffffbg235/7ffdffcff7ffffffff7f",
  "f7ff7g44/5g20/7fffff6g10/9dffdfffffffffbg17/bfffbg45/cfffffffbg229/7ff7dfffffffbfffef7",
  "ffff7g16/a7g34/ddg12/bfffbefffff7g108/"]

/-- Packed bitset 14 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask14 : Nat := sunMask% [
  "g10/dg41/dg29/dg23/dg33/dg19/dg27/dfdfffffffffcfffffffefffdecg33/dg15/df9g27/dfdg23/dg",
  "446/dg71/dffffffffeg21/bg11/bg29/bg11/bg65/bffefffffeffdfffbg16/effffffffbfffbg53/bg10",
  "/eg12/bg29/bg27/efffffffag34/eg22/bffeg47/efffeg161/eg44/eg17/bg11/bg13/dg59/eg25/bdff",
  "ffffffbefffffeeffffffdg15/eg12/bdg168/bfbfffffffffdfdffdg14/dg11/dffdg12/dfdffdg51/eg7",
  "7/eg12/bdg50/dg29/cg77/dfdg13/dfffdg139/bfff9fffffffafffffeg23/bg15/9dg12/dfffddg12/ef",
  "ffaeg114/"]

/-- Packed bitset 15 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask15 : Nat := sunMask% [
  "ffffff3ff7f3fff3f7ff33bf7f7ff7g14/33b37fffd3ffffff7ff7g16/7fd77ffff7fffbfb3fffb75ff5dg",
  "25/7f33fb7f7fd3ffffff7f7fff7fffdfffffff7ff7ffffffff7ff5ffff55dg10/7fffff3f77f5ddg10/bf",
  "bfffbfffffbg10/dffdffffffffabfaff8g11/effefffffffffdffffdffdfffbfffff9f8fffbffffdfffff",
  "ffff7ff7fffff2b0fff6ef3ff2f7dfffd1ffffff7fffa23g23/3fffbfffffff7ff6affff3fabffff7fffff",
  "eg14/db9ffffbg24/bfff9g24/bbg11/bffffdg11/ddfffffff7ffff3ff509aff76ffffffa3g15/3e2ffff",
  "fag26/d5df7ff6e7fff5faffffffff54c6g14/7fffeg23/efffff7g11/7g11/7g23/6g17/7ffff7g12/6ff",
  "fff7ffff7ffffff6ffffeffdfddffffff7feff6g14/dffd6ffff6ffefffffffffcfdffeffffffbffffffff",
  "39faff2bffff2ffffffdfffffff3fffffbfffdfffffff7ff6ffffffff3ff1bfffffff2ffbbg10/3ffcffeg",
  "17/abbbff2bg12/9ffffff2ffbef7fffefffffffefffefffffffbffbfffff5ff6ffffffff1f92fffff4ff6",
"g119/bfffffeg11/aag17/eeg15/eeeg21/bbffffbfffffbfefffffeg125/abfffffbffffbfffff9g16/quadGeo2R08PosY_c8",
  "fffffffffeefffffffbffdfffffddfaffefafffdf8g10/dfffffffbfffbfffffffafffafaf7fffff5fdg25",
  "/efffeg15/7fdfefffffffefffafffag16/bfbfffaffffaefffffaeffffff9g14/bfeaffffffffefeeffff",
  "fffff9g11/afaffe9fffffbg38/dffffdg47/dg11/dffffffdffffdg119/7ffdfdcff6fff6f7ff7ff7ff7g",
  "12/7fdfdg19/7fffffff7fdf6ffffeffffff7ffff74f5fc4g10/bbff5fb1ffffffbf3fbbffffd9g10/bbg1",
  "2/effff7g10/bg11/afffeff9ffffffeffffdg114/3ff7fffff8ffffa3ff3ff2g20/7fdfffffffff7fe6g1",
  "7/5g11/dff3ff3ffffdcg11/7f7ffffffafffafeffaf7g15/bb7fffff5g27/5d5eff2e6fffffcaffbaedff",
  "dd5g108/"]

/-- Packed bitset 16 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask16 : Nat := sunMask% [
  "ffffff7ff7fffff7f7ff77ff7ffff7g17/77fffd7ffffff7ff7g32/7ffff77ff7g29/7ffff7ff7ffffffff",
  "7fffffffdg10/7g16/55dg10/7fffff7f7g41/dffffffffeffeffeg11/effeg27/dfcg134/dfdg76/dg20/",
  "7ffff7ff5ddfff7fffffffe7g17/7fffffeg26/dddg10/dfefffffffffee6g14/7g33/7g11/7g35/6g17/7",
  "ffff7g12/6g10/7ffffff7ffffeg12/7feff6g14/dffdffffffffefffffffffeffffeg15/7dffff6g30/dg",
  "10/6g35/7g29/6g20/7fffff7fffeg28/5g11/5fdefffff6g140/eeg34/eeeg35/efffffeg160/eg10/eeg",
  "30/eg34/eg41/eg35/eg28/efffffefffffffdg16/efffffffffefeg27/edg254/6ffff7ff7ff7g44/7fdg",
  "13/7ffff7ffffe6g14/dffdg42/eg31/effdffffffeg128/dg11/eg34/eeg17/dg23/eg11/7f7g17/7g17/",
  "7fffff5g27/dddg11/cfffffefffff7g108/"]

/-- Packed bitset 17 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask17 : Nat := sunMask% [
  "g134/7fffff7g19/dg27/5fdg21/dfdg45/efffffeg11/eg275/7fffff7g59/dfdg21/dg135/7fffff7g11",
  "/7g17/7g41/cfdg37/dg17/dg335/eg215/eg103/efffeg31/efffeg59/efffffffffefeg283/7f7fffff7",
  "g39/7fffffff7fdg13/7fffffffdg17/5g11/7fffffffdg25/eg41/eg163/dg11/eg41/dg85/dg133/"]

/-- Packed bitset 18 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask18 : Nat := sunMask% [
  "ffffff3g41/7fffdfffffff7g21/df7g11/3fffffdfffdg27/3fffff7fdg45/5fdg21/dfdg33/dg11/bfff",
  "ff9g29/dg23/dg18/eg14/dfffdg13/bg23/bg14/eeg142/eg71/eeg15/dg213/dfdfffffffffbg27/dg13",
  "/bfffdfffffff7g11/3g297/eg187/bg33/dg19/bfffffffffdg31/bg11/bg45/eg17/dg40/effffbg29/b",
  "fefffffffffefeg22/eg50/dg199/dfffffffff7f7fffff7g17/dg21/7fffffff7fdg13/7fffffffdfdg15",
  "/dfffffffffbfbg61/eg133/3ffffffffeffffbfff3g23/7fdg11/eeg32/3fffffffdg21/bg63/dffffeef",
  "ffffffbg119/"]

/-- Packed bitset 19 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask19 : Nat := sunMask% [
  "ffffff3ffffffff7f7ff7fff7ffff7g14/73b77fffd7ffffff7ff7g16/7fd7fffffffffbff3fffb75fffdg",
  "27/33ffff7ff7g16/dg10/7g11/7ffff57dg10/7fffff7ffffdfdg16/bg16/dffdffffffffbbffff9g29/d",
  "ffdfffffffffbfffffbffffdg225/7ffff7ff5afeff7fffffffa7g15/bf7g56/dfd7g119/7g23/7g11/eg1",
  "7/7g14/dffdffffffffeg11/dffeffffffbffffffff3ffbg29/bfffdfffffff7ff7ffffffffbffbg23/3g2",
  "33/bg17/eeg18/eg45/bg13/eg132/bg47/bg41/bg11/bfffffbf7fffff5g47/7g11/eg24/bg10/bffffff",
  "aeffffffdg14/bfeg39/ebfffffbg235/7ffdffcff7fff7f7ff7ff7ff7g36/7fffffff7fdg13/7ffff7ffd",
  "fd4g10/bfffdfffffffffbg21/bg29/bg15/eg14/dg225/7f7ffffffbg10/7g15/bb7fffffdg28/ddg12/b",
  "ffbbefffff7g108/"]

/-- Packed bitset 20 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask20 : Nat := sunMask% [
  "g11/7fffff7ff7ffffffff7ff7g11/6ffffffff6g26/7g11/7ffffffff6fffffeg14/dffdffffffff33fff",
  "f7ff5g26/bg12/7ffff57d5fffffffff3fffff7g23/bg16/dbg10/bfffff9g11/bg17/dffffffbffffdfff",
  "fffbg17/6effff6fdfffffffff7e7fff7g13/7fffff7g21/7fffffffdfff6cffff6fffffff7fffff7g117/",
  "ae7ffdafeg10/bg33/dfdg22/ecfffdeg10/dff6g140/dff5g11/eg35/dfffff6ffeg11/dffefffffffffa",
  "fffff3f6fffffffff2fffff3fdg16/dg22/3g12/d5fffffffff3feg122/62a7ff7ff7ff7g11/7fbg15/3fe",
  "7ffffffffbg24/ee7ff63fffff3b7ff7ff7fffffffffag18/eg16/efeg39/bbffffbg13/eg143/dg16/ddg",
  "10/dg17/ddfffffdg26/7fbg11/bfffffefff5fbg27/dfdg10/7bfff57dffff6ffff42g22/eaaffffaffff",
  "bffffffaaffffbfdg14/bfeg11/9dg10/bg10/efcffeffffffbg16/eefffffefeg35/cg29/dfffefdffeeg",
  "13/eg116/6fe7fffffcff7fffff6ff7ff7ff5g16/dg27/7fdffffffeg11/7ff7fd4ffffffffefbfffdg13/",
  "bfffffbg30/dg10/bg11/8fffcfffffffbffffffdg15/bg10/b3g16/bff7ff7ff7ffffffffbg12/bbfff77",
  "f7ffffbg15/7g11/e2fffffeffffbffffff2g16/a2ffffdg11/9g17/d7g11/eg10/dg12/6g19/7fff7fdff",
  "fffffffef7fffffdg27/7d5fff6c4g17/7g108/"]

/-- Packed bitset 21 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask21 : Nat := sunMask% [
  "g11/7fffff7g11/7ff7g11/6ffffffff6g26/7g20/6fffffeg14/dg11/33ffff7ff7g44/57d7fffffffff7",
  "fffff7g23/bg16/dg11/bg35/dffffffbg11/bg17/6effff6fdfffffffff7f7fff7g13/7fffff7g29/dfff",
  "6effff6fffffff7g123/ae7ffdafeg10/bg33/dfdg22/eeffffeg10/dff7g143/7g11/eg35/dfffff6ffeg",
  "11/dffefffffffffefffff7g17/7g18/dg46/7g125/2afff7fffff7g31/eg34/eefffe3ffffffbg16/ag37",
  "/eg39/bbffffbg13/eg143/dg17/dg29/dfffffdg28/bg11/bfffffffff7g29/dfdg15/77fffff6ffffe2g",
  "23/ag10/bffffffaaffffffdg16/eg11/ddg21/efcffeffffffbg61/dg29/dfffffdg136/e7fffffcff7ff",
  "ffffff7ff7ff7g16/dg27/7fdffffffeg11/7ffffd4g10/bfffdg77/efffffffbffffffdg225/6g19/7fff",
  "7g11/ef7fffffdg27/7d5fff6e4g17/7g108/"]

/-- Packed bitset 22 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask22 : Nat := sunMask% [
  "g134/7fffff7ff7g44/5fdg10/bg29/bg16/dg11/bfffff9g29/dffffffbg11/bg17/eeffffeg13/7g17/7",
  "g39/ecffffefffffff7g123/ee7ffdbg71/ecffffeg10/dff6g143/7g11/eg41/6ffeg11/dffefffffffff",
  "eg42/dg35/dg141/7ff7ff7g11/7fbg15/bfeg34/eefff7bfffffbb7g15/eg37/eg39/bbffffbg13/eg160",
  "/dg29/dg35/bg11/bg53/bfff5fdfffffffffeag23/efffffeffffbg31/eg23/bg10/efeffeffffffbg234",
  "/e7fffffeffffffff7ff7ff7ff7g16/dg27/7fdffffffeg11/7ffffd6g14/dg73/dfffeg132/efffffefff",
  "fbg23/baffffdg29/dg12/eg10/dg32/7g17/7g34/d7fffec6g17/7g108/"]

/-- Packed bitset 23 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask23 : Nat := sunMask% [
  "g32/7g11/7ffffffffeg26/7g11/7ffffffffefffffeg14/dg17/7ff7g44/5fd7fffffffffbg29/bg16/dg",
  "11/bg35/dffffffbg11/bg17/eeffffeg13/7g17/7fffff7g33/ecffffefffffff7g123/eefffdbg71/eef",
  "fffeg10/dffeg143/7g11/eg41/6ffeg11/dffefffffffffeg42/dg35/dg141/7fffff7g31/eg34/eefff7",
  "ffffffbbg16/eg18/eg58/bbffffbg174/dg11/dg53/bg11/bg39/dfdg15/5fdfffffffff6ag23/efffffe",
  "ffffbffffffeeg23/eg11/dg22/efeffeffffffbg234/e7g14/6ff7ff7ff7g16/dg27/7fdffffffeg11/7f",
  "fffd6g236/bg23/bbg16/dg17/dg23/dg32/7g15/ef7g34/d7ffffc6g17/7g108/"]

/-- Packed bitset 24 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask24 : Nat := sunMask% [
  "g11/7fffff7g14/7g11/6ffffffff6g26/7g11/7ffffffff6fffffeg14/dffdfffffffff7ffff7ff5g26/b",
  "g17/d7d5g15/7g23/bg16/dbg10/bg35/dffffffbg11/bg17/6effff7fdfffffffff7f7fff7g13/7g35/df",
  "ff6effff6fffffff7fffff7g117/aefffdbg71/eefffdeg10/dffeg140/dff7g11/eg35/dfffff6ffeg11/",
  "dffefffffffffefffff7g17/7fdg16/dg36/5fffffffff7g124/73bfff7fffff7g31/efffffffffbg24/ee",
  "fff6fffffffbg16/ag77/bbg162/dg17/dg35/dg28/bg11/bfffffeg33/dfdg15/57dfffffffff66g22/ea",
  "g10/bfffffffeffffbfdg16/eg11/9dg21/efcffeffffffbg17/eg43/eg29/dfffefdffeeg130/6fe7g17/",
  "7ff7ff7g44/7ffffffffeg11/7ff7ff7g107/dg44/bff7fffff7ffffffffbg17/77ffffffbg15/7g120/6g",
  "19/7fff7g11/ef7fffffdg28/d5fff7e4g17/7g108/"]

/-- Packed bitset 25 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask25 : Nat := sunMask% [
  "g10/d7ff7ef6fffeeffffff7ff7g18/ec6ffffffff7ff7g14/7fd7ffffffff7effffffe6ffffceg14/dffc",
  "ffffffff03cfff5ff5g15/7g10/37dg15/57d5ffffffff46fffff7eg18/dfffbg16/9bfdg26/bffdg14/df",
  "fdg15/bffffdffdffffffff66cfff76fcff66efff67f7fffffdg15/6f6g27/7fdfff6effff6fffffff6ff7",
  "ff6g116/db9fffdbffffbg41/9fdg27/dffffffbbfffdg122/dg14/efdffffff7g29/7g17/dffffffffeg1",
  "4/6fffffffffecdfff7fffff6efffffcffff7fdg16/dg10/7g24/e5fffffffff7efffffdcfffffffff7g11",
  "/7fffff7fffff3bg16/7g29/7g11/7g22/62afff76ffff66g10/bfbg17/efffffffff37bg15/77fffff6ef",
  "ff67ffffffag16/ag24/bg70/efeg116/7bg10/3fffff7fffff3bfdg15/bfdffffffffbffdg14/7ffdffff",
  "fdff7g23/5ffffff3g11/3ffff3g18/6g10/9g17/77fffff6ffff66g10/56g10/caadffffffffaefffffb8",
  "fffdbfdg15/aefffffffffdf9dg21/eecffcffffffbg23/efeffeeg13/dg15/eecg11/dg17/dfffeedffeg",
  "12/eeg21/3fbfff3ff7ff1fb5g16/dfffffffff1f95g14/5fddfffff7g11/7ff5fd7ffffffff6ff7fffffc",
  "ff7ffffffff7ff7ff5g44/7ffffffffeg11/7ff7ff4ffffffffcfadffdg11/dg35/dg29/cfffffffbfffff",
  "fdg20/77ffffbbbg24/7ffffffff3ff7g14/77fffffff7ff7ffffffbbfff7g120/69ffffff5g10/87fff7b",
  "7g15/ecg10/795g16/d5fff6ecg10/aefffff7g108/"]

/-- Packed bitset 26 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask26 : Nat := sunMask% [
  "g10/dffffef6fffefffffff7ff7g18/ec6ffffffff7g17/7fd7ffffffff7fffffffe6ffffceg26/67ffff5",
  "ff7g44/d7d7ffffffff46ffffffeg18/dg20/dbfdg26/bffdg14/dffdg15/bg16/76dfff76fcffffffff67",
  "f7fffffdg15/6f6g27/7g11/6fffffff6ff7ff6g335/dg14/eg38/7g17/dffffffffeg14/efffffffffeg1",
  "1/7g11/7g29/7g35/7fffffffefffffffff7g11/7fffff7fffff3bg16/7g29/7g34/72afff76fffff6g12/",
  "bg29/bg15/77g10/67ffffffag16/ag95/eg119/bg23/bg17/bg64/5g23/3g29/bg17/7g11/eg11/5g12/e",
  "adffffffffbeffffffeffffffdg15/eeg11/9dg63/eg29/eecg29/dffffffffeg12/eeg27/7ff7ff1ff5g2",
  "6/5ff5g14/5ffdg23/7g11/7fffffeg11/7fffff7g71/6g10/adffdg47/dg29/dfffffffbffffffdg62/7f",
  "f7g14/77g10/7g11/7g120/69ffffff5g10/eg34/795g16/ddg16/aefffff7g108/"]

/-- Packed bitset 27 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask27 : Nat := sunMask% [
  "g10/dffffff6ffffeffffff7ff7g19/c6ffffffff7g17/7fdfffffffff7ffffffff6ffffceg14/dg11/33f",
  "fff5ff7g26/37g16/57d7ffffffff57fffff7g19/dg20/dbfdg26/bffdg14/dffdg15/bffffdg12/6cffff",
  "6fdffffeffff7f7fffffdg15/6f7g33/eeffff6fffffff7fffff7g117/bg217/dg23/7g47/dffffffffeg1",
  "4/efffffffffefdfff7g17/7fdg16/dg10/7g25/5fffffffff7g125/2afff7fffff6g41/37bg22/6efff67",
  "ffffffbg16/ag346/7g29/dg17/7g11/6g24/aadffffffffaffffffbaffffbfdg15/eeg11/9dg21/efcffe",
  "ffffffbg25/effeg14/dg15/efcg29/dfffefdffeg134/7ffffffff7ffffffff7ff7ff5g44/7ffffffffeg",
  "11/7fffff4g10/adffdg47/dg29/cfffffffbffffffdg53/7ffffffff3g17/77g143/6dg18/7g52/ddfff6",
  "ecg17/7g108/"]

/-- Packed bitset 28 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask28 : Nat := sunMask% [
  "g10/d7fffff6ffffeffffff7ff7g19/c6ffffffff7g17/7fdfffffffff7ffffffff6ffffceg14/dffdg14/",
  "5ff5g15/7g10/37g16/d7d5ffffffff57g25/dg20/dbfdg29/dg14/dffdg15/bg17/6cffff7fdfffffffff",
  "7f7g21/6g31/dfff6fffff6fffffff7fffff7g117/bdfffdfffffbg41/bg29/dg11/dg122/dg23/7g47/df",
  "fffffffeg14/6fffffffffefdfff7g17/7fdg16/dg10/7g25/5fffffffff7g124/73bfff7fffff7g31/eff",
  "fffffff37bg22/6efff67ffffffbg16/ag241/dg53/dg26/dg72/7fffff6ffffe6g22/cefdffffffffbfff",
  "ffffefffdffdg15/eeg11/9dg21/eecffcg66/efcg29/dfffefdffeg131/6ff7ffffffff7ffffffff7ff7f",
  "f7g44/7ffffffffeg14/7ff6ffffffffcffdffdg47/dg29/dg14/dg53/7ffffffff3g17/77g22/7g120/6g",
  "18/effff7g17/ecg29/d5fff6ecg17/7g108/"]

/-- Packed bitset 29 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask29 : Nat := sunMask% [
  "g10/dffffffeffffeffffff7g21/ec6ffffffff7g19/dg23/ceg26/7fcg52/7d5ffffffff77ffffffeg18/",
  "dg71/dg15/bg16/6edffff7fdffffffff6g24/7g29/7fffff6fffff6g10/7g338/dg16/dg54/dffffffffe",
  "g14/6g224/6aafff77fffff7g30/eg11/bg15/77fffff6efff67ffffffag16/bg215/bg41/bg10/bffdg23",
  "/dg26/dg72/7fffff6ffffeeg10/dg11/eeadg16/cg22/eeg11/9dg21/eecg69/eecg29/dfffefdffeg13/",
  "eg63/7g17/7ffffffff7g11/7g14/eff7g17/7g77/6g11/dffdg11/dg35/dg29/dg14/dg21/7g40/3g17/7",
  "7g10/7g11/7g120/edffffff5g10/cg22/ecg29/ddfff6ecg17/7g108/"]

/-- Packed bitset 30 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask30 : Nat := sunMask% [
  "f88ffff999dffffffffafeeff9f9d9f899c8faaaeafffffffafaeeff8af8f988f8f898ccfffffffacdc9ff",
  "fffffccccff8f8c8ff8fc8ff9fcffffaeaffffffaffeeacfcdccaffbc8afeaeeffffffbfaeeaffffffafaa",
  "ea8f98ccffffff9fddd9ffffffffcccf8fc8c8ff8cc8dcffcfccdeccffffffeeffeeeddfccccdfeceefeee",
  "g14/dffccdffcccfdeccffffffcedeccg12/ccfeccccdeccfcffcffdccdcg13/ccdccfcddecfeeeeffffff",
  "ffeefeeffccfcfdccccfdddddfffffffefefefffffffccccffcfcccfeeefe9caf8f888888ffffffbbbfbbf",
  "fffff889988fafaaaffffffbbbbbfffaafaabeaaaaefeaaffffff8bfcfcfffffffccccf8888f8c88c88g21",
  "6/dccfffcdfeecffffffeeeeefcdcdccfedddeeefeeeffffffefefefffeefeefeeeeccdcfcffffffcfccdc",
  "fffffffccccfdddddfccccfcfeefefaaaaaaffffffbbbfbbaaabbeaabbaabaaaaaffffffaaaaaaffabfaab",
  "aaabaabaaaffffffabeeeafffffffeeeefaabaaafaaeaaffffff88888fffffffaaaeffc889ff8f998faaaa",
  "afffffffaaaaafff8fff89888g13/8acdfffffffffecccfcccccfc88f8fffffff9aa88fffffffbaaeaf9aa",
  "99f9eb98fbbbfbfffffffbbbaafffa8ff9fe89f9ab8afffffffdeecefffffffffeecfbaa88fdffddfff8f8",
  "ffca888g13/88df8f89988g13/aaaaaff88f8f98888f89888fffffffacccffffffffddddfffaf9af88c98f",
  "88f8ff88889fffffffaeeaffaabaffc99c9fefeeffffffffaafabff88f9f988a9f99999fffffffaccc9fff",
  "ffffdcccff88c8fff8c8f988fff8888fcffffffaaaefe899dfc8f99fcbaabfeffffffeaaaffffa8ff89acf",
  "c8898fcffffff8bccfcfffffffdddffc8caffffffff9c8fff9888f8ffffffbaaffa9899f8b899f8ffbafaf",
  "fffffbaaafaff88f89989fa9c98f8ffffffbafefaffffffffecff9888f9d88cf8ffffff88ac89ffffffaaa",
  "efa88fd8898bd89aaaeaaffffffaabeaaffacf889ad888fbc88g24/9dbd9dcffc88dcefcfddfdddfffffff",
  "aaeba98ad8898b98fbeaaaaffffffbaaaaaffa8f899a89899b889ffffff9bfcd8fffffffeeccfffffffd8a",
  "c89999fff9f9bffffffffbbbffb999ff99999f9g13/bfbffff9bf9ddddfdg12/9bddf9fffffffdddfff99f",
  "f9ffbffbbaafff888cf8ffffffbbbffb88f9f88899f8g12/aaaefaff99f98f88f8989af9ffffff8accf8g1",
  "2/9988f8c88cf8fccf8f89ff88g12/dfdfddaafffaaaffaaffffffaaefaaffdff9f9cf8faaffbaffffffce",
  "cfccfffffffccfcf88cf88c8ef88ffffffbfafaaffffffbbaefb9989889f998fbbaafaffffffbbaaaaff88",
  "f8999fc8999ca8ffffff9beccffffffffdcccf998888d98c89g108/998f8f888888ffffffaabefa888988a",
  "abbaaaaaaafffffffaaaaafff99f98d8898889898ffffff8accc8fffffffccfcf8a8888c89c9998cf9fc9c",
  "8f8ffffffaafeaa88fd888adf88eaeaeeffffffaaeeaaffeaff8bc8c898d988ffffffaedecefffffffdddf",
  "f88c888c8cc88"]

/-- Packed bitset 31 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask31 : Nat := sunMask% [
  "fag31/ddbfbaeeffffffffefeffff8efbff8ffbfafddffffffffacfcbfffffffecfcfffffffff8fdg25/df",
  "fdddbg19/bg15/bg11/bfffddg12/dffdddffbfdfddffcfdddg10/effefffffffdddffffefeeg25/effecg",
  "11/dg16/edffddg30/dcdffdg17/efffffccfdfffffdffffddg20/cffffffcfdfffffffdg28/dffddbfbfe",
  "g10/bfffffaffbffffffeefefbffffffebg16/decdfffecg219/deffffdffffdfffffffeffffcdg10/eeg1",
  "0/efefffffefffefeg15/efeffdfffffffcffffddfffffceg226/bfdbffffffffefeffffffff9ffd9g16/e",
  "fffffcffbfff9g14/effeg16/ccg11/eg51/efffffefeg17/eg21/eg10/99ff9fffffffefefffffffffdbf",
  "fbfefeg10/bffbff9ef9ff9ff9f9fff9fffffffefffbg13/cdfffff9fffffffffbffdfdfffffffefefffdf",
  "dffbfbdfdfag10/eeeeffffacffafaffde9fcffffffffabeffdfffffffdg22/ddfdfdg12/ddfffffdfdfdf",
  "ffeg11/efffffeffffffffdffdfdg24/ddfcfdg14/bdbdfffffffefefffdfdedfdfdfdfbbg10/efebfffff",
  "ffffaffdfffcadg25/dfffdfffffffdffcffdfffdfffffffefeg10/bd9fffaeaffffffffeaefbffedfdffe",
  "ffdfffc8ffffffffbffd9g19/8ef9fffffffdf9g21/ddddg22/bfffffdg15/bbg11/ddg45/bffffbg20/bf",
  "fbafaffbbefeffffffffbffffbg19/aafffffff8g31/afffafffffffefefbfffffffffcf8fafffbfffffff",
  "efcfcfffffffffcfcfdfcfffffef9g31/dffddfffeg17/effdffffcfdfffedffffffffefefffffffffefff",
  "dfddeg115/9dffffbfbffbfffffffeffffcdfffdbfbffbaeefffffffffeeafffff9ff9af9ff98cfff9ffff",
  "ffbfeg10/cdfffdecffffdbffff8ffdg20/dffcdffff99fbg11/eeeg10/efcbffff89fffffffeffcg18/df",
  "8ff9f"]

/-- Packed bitset 32 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask32 : Nat := sunMask% [
  "feg37/eeffffffffefefffffffbfffffffag11/ecfcffffffffecfcg37/dfffddg36/bg15/dg13/dffdddf",
  "ffffffdffcfffdg10/effefffffffdddffffffeg26/efffcg28/edg35/cfffdg17/efffffcffdg32/effff",
  "ffcfdg36/dffddbg20/effbffffffeefffbffffffebg16/dfddg224/dfffffdffffdg12/ddg22/efeg27/e",
  "feg10/dffffddg233/bg71/effeg17/eg122/9fffbfffffffefefffffffffdfffbfffeg13/bfffff9fffff",
  "ffbfffbfffffffefffbg35/dfffffffefffffdffffbffffdfag10/eeeefffffeffffffffebg10/effffdg1",
  "51/eg29/effbg17/ag38/dffcffdfffdfffffffeg14/dfffffag12/bfffffdg10/8g11/d9g32/dg21/dddd",
  "g58/dg45/bg35/beg76/bg11/efffbg13/afffbfffffffefcfcfffffffffcfcg43/dffddfffeg17/eg13/e",
  "fffffffffefefffffffffefffdfddeg116/dfffffffffbfffffffefffffdfffdfffffffeeg10/eefffffdf",
  "f9fffffffefffbg19/cdffffecg10/8g27/dfffffbfbg11/eeeg27/eg21/dffffff"]

/-- Packed bitset 33 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask33 : Nat := sunMask% [
  "feg47/efeffffeeffffdffffefddffffffffecfcffffffffecfcg40/dddg52/dg16/dddfffffffdffffffd",
  "g10/eg11/ddg33/effeg29/eg35/dedg20/efffffcffdfffffdg26/cffffffcfffffffffdg31/ddg21/aff",
  "fffffffeefefffffffffbg16/decdg225/efffffffffdg13/dg30/eg23/effdfffffffcfffffdg233/bfdf",
  "ffffffffefeffffffff9ffd9g16/efffffcffbfff9g17/eg17/cg11/eg77/eg32/9fffdfffffffefefffff",
  "ffffdg25/efdfffffdf9fffdfffffffeg17/cg19/dfdg13/dfdffbfbdfdg13/eeeffffacffaffffde9fcg2",
  "1/dg143/efeg27/efebg16/eag38/dffcffdfffdfffffffefeg11/ddg14/efefffffdfdfffffdfffc8g11/",
  "ddg32/dg21/dddg23/bfffffdg75/bg25/bfffffffffbefeg42/8g45/efbfffffffffdfffafffbfffffffe",
  "fcfcfffffffffcfcg43/dffddg21/efffffffcfdfffedffffffffefefffffffffefffdfddg116/ddg17/ef",
  "fffddfffdg20/bfffff9ffdefdffdccfffdffffffffeg10/cdfffdecg10/9ffdg20/dffcdffff9dg13/eeg",
  "13/cfffffbdfffffffeffcg18/dffffff"]

/-- Packed bitset 34 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask34 : Nat := sunMask% [
  "g49/efeffffeefffffffffeg11/ecfcffffffffecfcfffffffffcfdg28/ddg21/bg48/dddffbfdffffffff",
  "dg11/eg11/dg34/effeg29/efffdg33/dg20/efffffeefffffffdg33/efdg56/bfffffefffffffffeefeff",
  "ffffffebg16/defdfffecg230/dfffffffefffffdg30/efffffeg17/effdfffffffdfffffdfffffcg227/b",
  "ffbg23/bg16/efffffeffbfffbg17/eg17/eg89/eg21/eg117/bffffdfffffffffefffdffffffbffdg13/e",
  "eeffffaeffbffffdeffeffffffffefeffdfffffffdg22/ddfffdg12/ddfffffffffdg60/ddfffdg14/bdbd",
  "fffffffefefffdfdedfdfdfdg13/efebfffffffffaffffffeeg26/dg17/dfffdfffffffefeg11/dbg14/ef",
  "effffefffffeffdfffeeffffffffbffddg19/8ef9fffffffdf9g21/dddg29/dg15/bbg88/efeg15/bg24/a",
  "ag53/efbfffffffffdf8feg11/efcfcfffffffffcfcg43/dffdg22/efffffffcfffffefffffffffefeffff",
  "fffffefffffffeg121/bfbg10/efffffdfffdffbg16/eafffffbfffaf9ffdeeg10/bfeg10/cdfffdefffff",
  "dbg111/"]

/-- Packed bitset 35 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask35 : Nat := sunMask% [
  "g49/efeffffcefffffffffeg11/ecfcffffffffecfcfffffffffefdg29/dg70/dddffffdffffffffdg11/e",
  "ffefffffffddg34/effeeg11/dg16/efffdg32/cg30/dg39/efdg62/effbffffffeefefbffffffebg16/de",
  "fdfffecg230/dg13/dg54/effdg13/dfffffcg227/bg52/bfffbg17/eg17/eg229/bffffdfffffffffefff",
  "dfffffffffdg12/eeeefffffeffafffffebfeffffffffabfffdfffffffdg143/efeg27/efebg16/eag44/d",
  "fffdfffffffefeg11/d9g14/efefbfffdfdg22/d9g19/8ff9fffffffdfdg21/dddg45/bbg12/dg50/bg30/",
  "bg16/bg19/aeg51/efffbg11/bfafffbfffffffefcfcfffffffffcfcg11/9g31/dffddg21/effdg10/efff",
  "ffffffefefffffffffefffdfffeg121/bffffbfffffffefffffdfffdfffffbg12/eeefffffdff9afffffae",
  "fffbg19/cdfffdefffffdg112/"]

/-- Packed bitset 36 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask36 : Nat := sunMask% [
  "fccffffdffdg38/efeffffeefffdddfffcdccffffffffecfcffffffffccccffeffefffdfcg22/eeffffdcd",
  "fffffdg14/aeg10/efefffdcddffffffffdfddffffffffcccfffeeefff9ccfdcfffffddfffffffffeeffff",
  "fdfffffddg33/cfdfffffffffeedg15/eefeffffdefffffffffddddg14/cfffdfdg17/eefffffeefffdccf",
  "dfdddfdg19/ccccffefefffffeff9cafcfddddddffffffbbbg11/9dfdg14/bfffffaeffafeeefeefeeg25/",
  "eaaffffc9ccg218/edffffffffdfffffffefefffdfddg27/eeffffeeg16/cfddfffffffcfcdffffffffcdc",
  "fffeefffbfffbfffffffbfbfffaaffbfbbbg16/aaebfffafffabeebg13/efeg10/eeeffeabefffeg10/dfd",
  "d9fffffffbabefff8ffff9f9dbg14/abebfffbfff9ffd9g13/aadg10/edccg19/bbfd9ffffffffefeef9af",
  "d9f9ffdbg14/bfeffffeeff9fec9g17/efffffffffeeeffaefafffffffffafafffffbg14/efffffbffbg14",
  "/aafbg26/aeg17/afbffabebg115/9ffdfdffffffffbeffd9fdfd9fbdfdg13/aaeffffaefff9ecfdcdfcff",
  "ffffffefeg10/dfdffefeeffffffffbebfff99dffdffffffbbbfffdcffffbf9ffdg13/eefffffafffbbeff",
  "fdcdffdffffffbg13/eg11/bg10/9fdbdfffffffabefff8fdadfdfdfdg13/afebfffaffffdedbdfffcedg2",
  "6/bfbffffffffdefcffdffddfffffffabebff8fd8fffbdbg14/aaebfffaefffffdfdfdfccffffffffbffdd",
  "fffffffeedcffffffff8bd8ff99fff9fdg15/99fffddddffdg13/bffffffbfffddddfdg12/bbg24/bfffbf",
  "afff9dddfdffffffbfbfffaeffff9d9dfdg20/bfff8fecffdcdefdffffffafdffdg19/c9cfffccf8f9fff9",
  "dg17/dg19/aeg10/9cffffeg10/efcfcdfffffffccfcffaeffff9g28/ddfdcddfdg23/efffdddfcddddfed",
  "ffffffffefcffffffffdedffffefeg115/9dafcfbfffbfffffffaebfffccfd8dg20/bfbfffbfffadfd9dee",
  "g10/afefcdfffffffcffcfeeafaffcbd9g109/"]

/-- Packed bitset 37 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask37 : Nat := sunMask% [
  "fedg46/efeffffefffffdffffeffeffffffffecfcffffffffecdcg40/dddg50/dfddg25/cg17/eg11/ddg3",
  "3/eg11/eedg16/eg39/dg20/efffffeefffffefdg26/cddg13/dcefcg28/dg22/afffffeeffeefeeg26/ee",
  "g226/efffffffffdg13/dg30/efffffeg17/effdfffffffcg130/dffdfffffffffefefffcg24/bebfffbff",
  "f9fff9g13/aadg10/eddcg20/bfdfffffffffefeefffffff9ffdbg16/efffffeff9ffe9g17/eg17/efffff",
  "ffffefeg45/eg186/effffffffbfbg16/aaeffffaeffffffffeffeg28/eg10/effffddfffdg12/dcg23/ee",
  "fffffeg35/eg24/dfdfffffffefefffcfdedfffdfdg13/afebfffafffffeffdfffeeg38/dffcffdfffdfff",
  "ffffefefffdfddffffdg15/afebg16/eeffffffffbffddg25/bg23/dffffdddg27/dfdg45/bfag22/effff",
  "bfbg23/bfff9feefffefeffffffffbfdffdg25/ccf8fdg42/eeg11/cffffeg10/efcfcffffffffccfcg41/",
  "efdg25/efffdfffcfffffefffffffffefefffffffffedffffffeg115/9dffffbg12/effffddfffdg30/aff",
  "ffdeeg23/cfffffeg118/"]

/-- Packed bitset 38 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask38 : Nat := sunMask% [
  "g10/dg82/dg36/effffddg33/efeg15/dg11/cdffffefeg25/eefffffdfffffddg45/eedg15/eeg136/bfb",
  "g39/efeeeg33/ag236/dfffffffefffffdfddg33/eg17/cffdfffffffcfdg24/bg14/efffffbg17/bg11/b",
  "febg32/eg16/dfff9fffffffbafefffcg23/efeffffffff9ffd9g13/eeg11/efdg20/bbffbg10/eeffefff",
  "fffffbg14/bfeffffffffbffebg17/eg14/affag32/efffffbg17/abg28/eeg19/bg135/beg10/bg16/aae",
  "fffffffffbg34/efeg15/dffffdffffffbbbfffdcg34/bbeg29/eg22/9fdbdfffffffabefffcfdfffdfdfd",
  "g13/afefffffffffdedbdg32/bfbg139/ddffffdddffdg24/dddffdg67/eg36/ecg16/dg33/9fffbg50/dd",
  "g28/ccg39/ddfdcfdfdg27/dddfcg15/efefffffffffedffffefeg121/bfffbfffffffaeffffccg34/adff",
  "9dg12/efffeffffffffdffffeg119/"]

/-- Packed bitset 39 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask39 : Nat := sunMask% [
  "g10/dg52/dg18/dg23/dg28/dcg51/dfdfffffffffcfffffffefffdcdffffffffdg17/dfffffddg47/dg23",
  "/dg10/dfddg14/efffffdg18/eg40/cfffffefffffffeg337/dfffffffefeffffffdg53/ddfffffffdg11/",
  "cfeg116/dffd9fffffffbbfffffdfffffffdbg80/bffbg10/eg12/bg16/effffffffbfffbg27/effffaffa",
  "g32/efffffbffbg15/bg49/bffefeg131/eg10/bg16/aaefffffffffbg34/eg17/99fffdffffffbbffffdc",
  "ffffff9ffdg56/eg24/dbdfffffffafefffcfdeffdfdfdg13/afefffffffffdfdbdg174/ddffffdddffdg2",
  "4/dddffdg67/eg77/efeg12/bdg37/eeg10/ddg28/ccffffefffffdg28/ddfddg31/dddfdg157/bfffbfff",
  "ffffaeffffccfdcg34/d9dg16/dffffffffdffffefffaffdfddg109/"]

/-- Packed bitset 40 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask40 : Nat := sunMask% [
  "fffffffdg41/efeffffeg10/effeffffffffecfcffffffffccdcfffffffffdfdg28/ddg21/bg55/dffffff",
  "ffdg23/ddg47/dg52/eg24/efffffeefffffffdg25/efddffefeg64/efffefefefeefeeg26/efffffedg23",
  "0/dfffffffefffffdfdg28/efffffeg17/effdfffffffdfdfffffffffeg118/dfffbg14/dg68/dg20/bffb",
  "g23/bg16/efffffeffbfffbg17/eg17/eg17/bg23/bg15/bfbg27/eg141/bffffdfffffffffefffdffffff",
  "bffdg13/aaeffffaefffffffdeffeffffffffefeg10/dfffffffeg14/dddffdg12/dcg23/eefffffeg35/e",
  "g24/dbdfffffffefefffcfdeffdfdfdg13/afebfffafffffeffdffffeg44/dfffdfffffffefeg11/dbg14/",
  "efebfffeffffffffdfffeeffffffffbffddfffffffeedcffffffffeffdfffffff9fdg21/dddg23/bfffdfd",
  "g15/bbg52/eeg34/efeg40/eg10/dfffbdg37/aeg11/dg15/efcfcdfffffffccfcffeg34/dffdcg31/dfff",
  "cfffffefffffffffefcfffffffffedffffffeg121/bg12/efffffcfdg22/bfffffffffaffffdeeg10/afeg",
  "10/cfffffefffffeg112/"]

/-- Packed bitset 41 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask41 : Nat := sunMask% [
  "g10/dffffffffefefffdfffffddffdg13/efefefffffffdfdfdg16/ddfffffffcddg10/dfdcg27/ddfffff",
  "fdg14/bg31/ddfffffffffdfffffddffffdddg25/ddffffddg45/dg17/ddg19/ddg14/eeffefffdfdg14/e",
  "ffeg37/efcfffefffcfeeefeg335/dfffffffefeffffeddffffdg48/ddfffffffdecfffdffdffcfcfeg114",
  "/9ffb9g13/ddfffffffbbg61/ddffdg15/bbbg21/bbbg13/bfbaffffffffbffbbg27/eefffaffag16/bbg1",
  "4/efffefbffbg18/eg25/bg20/befeeefeg114/9fdbffffffffeffefffdfffeff9bfdg13/eaaffffffff9f",
  "bffdg12/9ffffdfffffffddfffcffeg14/9f9bfdg12/dcg23/eeeg10/bbg14/bg13/eeffdcfefdffcefdff",
  "ffffffbdbdfffffffefefffcfdcefdfdfdg13/abefffffffffdbf9dg48/dfffddfffffffefeffdfedfedbf",
  "dbg14/efafeffffffdfffddg13/bffddfffffffeedffffffffdceccfffffff9f9g21/db9ffdg13/bg10/dd",
  "dffdg12/9bfffdg13/bfffdg31/efffeg19/eeeg50/eeeefeg10/bdg14/dg22/beffefffffff9df9g13/df",
  "ffddfffffffddffffdff9cddfffdg61/bbg15/bg18/bfbbg121/9ffdffffffffeefffffccdfeg19/eeefff",
  "fffffbfddfdg12/9g12/cdfffcefcfffdddg110/"]

/-- Packed bitset 42 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask42 : Nat := sunMask% [
  "g49/efeg30/dffffffffcddg10/dfdg28/ddg21/bg42/dfffffddffffddg32/dg46/dg54/eg24/eg42/dff",
  "fefffdfffeg337/dfffffffefefffffdg55/dfffffffdedfffdfffffcfcg228/bg23/bg13/bffeffffffff",
  "bfffbg27/efffffffeg17/bg23/bg187/9g14/efffdfffffffffdg13/eaeffffffff9fbffdg12/dffffdff",
  "fffffdg22/9fdffdg12/dcg23/eeg27/bg13/efffdcfffdffdg11/bdbdfffffffefefffcfdcffdfdfdg13/",
  "afeg12/9g49/dffffdfffffffefeffffffffdbfdbg14/efeffffffffdfffddg13/bffddfffffffeedfffff",
  "ffffcffdfffffff9f9g21/dfdg16/bg10/dfdg15/bbg53/eg23/eeeg51/efeg52/eg11/df9g13/dfffddff",
  "ffffffdg237/bg12/efffffcfdg21/eefffffffffbfdffdg12/9g12/cdfffdefdfffdddg110/"]

/-- Packed bitset 43 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask43 : Nat := sunMask% [
  "g10/dg40/efefffffffffdg18/dg23/dg28/ddffffffdg46/ddg22/dg33/dg84/ddg18/efffffdg17/eg39",
  "/efffffffefffeg337/dfffffffffeffffffdg53/ddffffffffeeg11/eg116/9fffbg23/bg83/bg23/bg16",
  "/eg12/bg27/efffffffag36/effffbg18/eg46/befffeg142/bg29/bg51/9fdg15/dg37/bg29/eg11/dg12",
  "/dbdfffffffffefffffdcefffdfdg15/eg12/9dg48/dg14/effdffdfedffdg17/efeffffffdffffdg17/df",
  "fffffffeg12/cefffffff9fdg21/dfdffdg24/dfdffdg17/dg53/eg75/eg12/bdg50/dg29/dg237/9ffdff",
  "ffffffeffffffffdfeg33/dfdg30/effffffffdg110/"]

/-- Packed bitset 44 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask44 : Nat := sunMask% [
  "g10/dg40/efeg28/dg23/deg28/dg53/dg23/dg27/dg91/dg18/eg63/efffffffefffffeg352/dg53/dg10",
  "/eg13/eg226/bg40/eg12/bg35/eg285/bg53/dg53/bg30/eg10/dg13/bg17/ceg21/eg12/9g72/eg21/ef",
  "eg52/efffffffffdg53/dg74/eg21/eg55/eg26/dg35/dg29/dg77/bg37/bg144/eg21/eg164/"]

/-- Packed bitset 45 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask45 : Nat := sunMask% [
  "g25/dg23/efeg30/dffffffffeg14/dg28/ddg21/bg48/ddffffddg206/efffffffeg658/bg39/bfbfffff",
  "ffffbg39/eg32/eg53/bg161/dg36/bg28/dg22/9f9g15/ddg36/bg33/ddffffffdg11/bdfffffffffefef",
  "ffcfdcg20/ebeg10/bf9g49/dg12/efeg27/efeffffffffdg18/bg11/eg11/cg10/9f9g53/dg16/bg53/eg",
  "23/efeg51/efeg64/dg29/dg237/dffdfffffffffefffffffdg21/efeg39/cffffdefcfffdfdg110/"]

/-- Packed bitset 46 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask46 : Nat := sunMask% [
  "fffffffdg17/dfdfffdfffdg13/efeffffeefffffffffefefffffffffecfcdfffffffccfcg11/dg28/ddg2",
  "1/bg48/dddfffddffffffffdg14/efefffcdddfffdg30/efffefffffffcedfcdg15/eedfcfedg29/cdg20/",
  "efffffeeffffffdg29/dffffeddfffeffffffffddddfdg44/eeffefefffeefeefffffffcffffdfffffffec",
  "ffffefdfffeccg225/dfffdfffffffefefffdfdfffffdg22/eeffffeg17/effdffffffffeffffdfdfffcfe",
  "g225/bg52/bfffbg17/eg17/eg16/dfdg15/dfffffdfdg34/efffffffffdfeg21/cdg116/9fbffdfffffff",
  "ffefffdffffdfbffdg20/aeff8fafffaffeffffffff8feffdfffffffdg22/99fffdg12/ddfffffffffdg24",
  "/bg17/bg17/ddfffdfdg12/bdfdfffffffefefffcfdcdfdfdfdg13/ebeg10/bffffffeag43/ddfdfdfffff",
  "ffefeffffffffddfdg14/befeffffefffdfefffbbfefffffffffbfffdfffffffeeg10/cefffffffff9f9g2",
  "1/dddg27/dfdg15/9bdg10/ddg23/bg16/eg22/afaeffffffffefefffbbg10/bg24/eeeg31/dg18/afeg11",
  "/df9fafffbfffffffcfcfcdffffffffcfcg11/dg31/dfbdg26/dfbfdfbg11/bfeg11/eg129/9f9ffdfffff",
  "ffefffffcfffdffbg15/aeafffffbfff8f8fffaeg10/8ecg10/cdfffdefffffdg112/"]

/-- Packed bitset 47 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask47 : Nat := sunMask% [
  "g27/dg21/efeffffeefffffffffeg11/ecfcdfffffffecfcg11/dg100/dddffffdffffffffdg14/eg43/ef",
  "ffefffffffeedfcg16/eeffdg32/eg65/dffffeddg62/efffffffffeefeffffffffeg20/dffffcg550/bg5",
  "2/bfffbg35/eg77/eg11/eg21/eg117/bffffdfffffffffefffdg31/effafffffeffeffffffffafeffdfff",
  "ffffdg22/99fffdg12/ddg34/bg17/bg17/ddfffdg15/dfdfffffffefefffdfdfdg19/efeg17/eag44/dff",
  "fdfffffffefeg27/efeg27/bfffdg19/cg10/9fdg69/bbg11/ddg63/efeeffffffffefefffbg36/eeg67/b",
  "fafffbfffffffefcfcfffffffffcfcg11/dg67/bg11/bfeg11/eg129/bg12/efffffdfffdg18/eeeffffff",
  "fffafffffaeg23/cdfffdefffffdg112/"]

/-- Packed bitset 48 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask48 : Nat := sunMask% [
  "g31/dfffdg13/efeg15/eg11/ecfcdfffffffccfcg11/dg28/ddg70/dddfffddg32/dg46/dfdg22/dg33/d",
  "g64/dffffefdfffeffffffffdfddg56/eefeeg20/ecffffefffffeccg229/dfffffffefffffdg54/effdff",
  "ffffffeffffdfffffcg280/bfffbg17/eg17/eg77/eg11/eg21/eg117/bg14/efffdffffffbffdg24/bfbf",
  "ffeffeffffffffafeffdfffffffdg22/9ffffdg12/ddg34/bg17/bg17/ddfffdg14/bdfdfffffffefefffd",
  "fdcdfdfdfdg13/efeg10/bfffffffeg43/dffffdfffffffefeg11/dg15/efeg17/efffffffffbfffdg19/c",
  "efffffffff9f9g21/dfdg29/dg15/bbg78/eeg51/eeeg31/dg18/bfeg11/df9feg11/cfcfcdffffffffcfc",
  "g77/dg157/bfbg10/efffffdfffdffbg16/eefffffffffbf9fffeeg10/9fdg10/cdfffdefffffdg112/"]

/-- Packed bitset 49 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask49 : Nat := sunMask% [
  "g25/dg23/efeg17/eg12/ddfffffffeffeg11/dg29/dg70/dddfffddg138/dg64/dffffeddfffeffffffff",
  "dfddfdg54/eefeg21/efffffeffffffdcg642/eg18/dg15/dg213/dg36/bg20/dfffffffdg22/9ffffdg12",
  "/ddg34/bg35/ddfffdg14/bdfdfffffffefefffcfdcdg19/ebeg62/dffffdfffffffefeg27/efeffffffff",
  "dg18/bfffdfffffffeg11/dg10/9f9g51/dfdg16/bg53/eg25/eg51/efeg64/dg29/dg250/eg29/eg17/eg",
  "23/efffffeg118/"]

/-- Packed bitset 50 in the quad geo2r08pos y certificate. -/
noncomputable def certificateQuadGeo2R08PosYMask50 : Nat := sunMask% [
  "g27/dg21/efeg15/eg11/effcdfffffffeffeg11/dg100/dddfffddg79/dfffddg17/dg35/dg34/dg29/df",
  "fffeddfffeffffffffdfddg68/cg12/eg12/dcg642/eg18/dg15/dg42/eg11/eg21/ddg116/9g14/efffdg",
  "34/bfffffaffeffffffff8ffffdfffffffdg22/9ffffdg12/ddg34/bg17/bg17/ddfffdfdg13/dfdffffff",
  "fefefffdfdfdg19/efeg18/eg46/dfdfffffffefeg27/efeg27/bfffdg19/dg10/9fdg53/dg15/9g77/eff",
  "eg51/efeg31/dg32/dfffag11/cffffdffffffffdg79/dfbg11/bg143/bg12/eg28/eeg10/bfffffbeg23/",
  "efffffeg118/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R08PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R08PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R08PosYMask2
private noncomputable def m5 : Nat := (sunMask% ["g2592/"])
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := (sunMask% ["g2592/"])
private noncomputable def m8 : Nat := certificateQuadGeo2R08PosYMask3
private noncomputable def m9 : Nat := certificateQuadGeo2R08PosYMask4
private noncomputable def m10 : Nat := certificateQuadGeo2R08PosYMask5
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := certificateQuadGeo2R08PosYMask6
private noncomputable def m13 : Nat := certificateQuadGeo2R08PosYMask7
private noncomputable def m14 : Nat := (sunMask% ["g2592/"])
private noncomputable def m15 : Nat := certificateQuadGeo2R08PosYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo2R08PosYMask9
private noncomputable def m16 : Nat := certificateQuadGeo2R08PosYMask10
private noncomputable def m17 : Nat := certificateQuadGeo2R08PosYMask11
private noncomputable def m18 : Nat := certificateQuadGeo2R08PosYMask12
private noncomputable def m19 : Nat := certificateQuadGeo2R08PosYMask13
private noncomputable def m20 : Nat := certificateQuadGeo2R08PosYMask14
private noncomputable def m21 : Nat := certificateQuadGeo2R08PosYMask15
private noncomputable def m22 : Nat := certificateQuadGeo2R08PosYMask16
private noncomputable def m23 : Nat := certificateQuadGeo2R08PosYMask17
private noncomputable def m24 : Nat := certificateQuadGeo2R08PosYMask18
private noncomputable def m25 : Nat := certificateQuadGeo2R08PosYMask19
private noncomputable def m26 : Nat := certificateQuadGeo2R08PosYMask20
private noncomputable def m27 : Nat := certificateQuadGeo2R08PosYMask21
private noncomputable def m28 : Nat := certificateQuadGeo2R08PosYMask22
private noncomputable def m29 : Nat := certificateQuadGeo2R08PosYMask23
private noncomputable def m30 : Nat := certificateQuadGeo2R08PosYMask24
private noncomputable def m31 : Nat := certificateQuadGeo2R08PosYMask25
private noncomputable def m32 : Nat := certificateQuadGeo2R08PosYMask26
private noncomputable def m33 : Nat := certificateQuadGeo2R08PosYMask27
private noncomputable def m34 : Nat := certificateQuadGeo2R08PosYMask28
private noncomputable def m35 : Nat := certificateQuadGeo2R08PosYMask29
private noncomputable def m36 : Nat := certificateQuadGeo2R08PosYMask30
private noncomputable def m37 : Nat := certificateQuadGeo2R08PosYMask31
private noncomputable def m38 : Nat := certificateQuadGeo2R08PosYMask32
private noncomputable def m39 : Nat := certificateQuadGeo2R08PosYMask33
private noncomputable def m40 : Nat := certificateQuadGeo2R08PosYMask34
private noncomputable def m41 : Nat := certificateQuadGeo2R08PosYMask35
private noncomputable def m42 : Nat := certificateQuadGeo2R08PosYMask36
private noncomputable def m43 : Nat := certificateQuadGeo2R08PosYMask37
private noncomputable def m44 : Nat := certificateQuadGeo2R08PosYMask38
private noncomputable def m45 : Nat := certificateQuadGeo2R08PosYMask39
private noncomputable def m46 : Nat := certificateQuadGeo2R08PosYMask40
private noncomputable def m47 : Nat := certificateQuadGeo2R08PosYMask41
private noncomputable def m48 : Nat := certificateQuadGeo2R08PosYMask42
private noncomputable def m49 : Nat := certificateQuadGeo2R08PosYMask43
private noncomputable def m50 : Nat := certificateQuadGeo2R08PosYMask44
private noncomputable def m51 : Nat := certificateQuadGeo2R08PosYMask45
private noncomputable def m52 : Nat := certificateQuadGeo2R08PosYMask46
private noncomputable def m53 : Nat := certificateQuadGeo2R08PosYMask47
private noncomputable def m54 : Nat := certificateQuadGeo2R08PosYMask48
private noncomputable def m55 : Nat := certificateQuadGeo2R08PosYMask49
private noncomputable def m56 : Nat := certificateQuadGeo2R08PosYMask50

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [7, 22232, 50287, 118209, 70569, 50326, 168385, 44204, 168354, 59177, 64006, 44327, 65781,
    59140, 135885, 68787, 22727, 107651, 7090, 40878, 489, 64053, 29571, 7122, 67999, 105814,
    40229, 50478, 16974, 95943, 40931, 609, 146660, 28464, 68316, 7551, 29196, 31375, 70962,
    189757, 129277, 59848, 50797, 34185, 106614, 98938, 64124, 41328, 18024, 24509, 7623, 50726,
    118427, 25712, 28088, 66003, 24315, 68084, 86482, 65963, 31814, 29408, 120834, 108803, 18217,
    17734, 31353, 84518, 7907, 91816, 115159, 108778, 72464, 51321, 1256, 44786, 60227, 60128,
    22829, 34541, 120763, 98973, 50992, 43810, 65994, 108837, 162939, 176621, 31513, 71048, 22837,
    25390, 136734, 180193, 91734, 34443, 108851, 70748, 66141, 51269, 22991, 120747, 65946, 2674,
    25920, 225671, 193604, 108876, 66320, 112385, 23305, 169896, 43650, 45825, 138535, 107722,
    175592, 9768, 244158, 183768, 86286, 121144, 52428, 1888, 64352, 209249, 28736, 108922,
    119984, 151587, 8706, 2842, 107938, 70872, 101055, 120970, 170232, 61002, 107738, 66189,
    92195, 61318, 79620, 117719, 109046, 52406, 69408, 109209, 60808, 227336, 218685, 66713,
    19037, 175053, 64210, 113828, 51545, 9721, 66098, 216059, 151926, 108892, 61482, 108959,
    174011, 52060, 24392, 92101, 216894, 78413, 195211, 34717, 34746, 71260, 129639, 25839, 96489,
    52586, 82161, 192535, 10011, 201774, 93208, 157300, 52777, 73886, 174050, 147799, 109316,
    127490, 35529, 23514, 71558, 164821, 172984, 183579, 26282, 66579, 109434, 217400, 10425,
    201787, 213198, 108678, 35610, 109478, 109494, 106810, 32692, 239724, 127924, 60791, 219127,
    134301, 35300, 66831, 201160, 81216, 53637, 77982, 107306, 69500, 68389, 47360, 66442, 2346,
    140498, 30053, 147652, 234087, 80976, 190203, 114529, 134749, 246363, 33839, 136654, 98345,
    20202, 81934, 53845, 92799, 125709, 28980, 9499, 92465, 74011, 92926, 66570, 42753, 157077,
    159099, 163389, 88146, 102572, 109471, 102589, 175979, 157378, 11606, 73675, 115780, 66597,
    127954, 68193, 67084, 35691, 127460, 11785, 10803, 93446, 109548, 60729, 109187, 88059, 81801,
    192571, 53694, 97637, 109292, 86744, 40086, 108966, 24675, 109379, 71536, 99066, 66197,
    201346, 175899, 85112, 82436, 107831, 113240, 194785, 93007, 32186, 19497, 108056, 182338,
    26306, 77112, 47201, 108166, 130143, 29027, 73738, 109532, 53460, 93105, 47677, 142347,
    216859, 12168, 71756, 109622, 264312, 115961, 198965, 251859, 79106, 243210, 109653, 109670,
    193791, 109680, 109711, 64645, 54849, 116112, 265156, 109715, 180301, 54984, 4308, 238925,
    109770, 28806, 181104, 202156, 232065, 213399, 109852, 130660, 109882, 125975, 109929, 181154,
    249445, 155972, 109958, 109977, 55231, 72570, 157681, 254632, 255488, 27189, 83069, 147072,
    110051, 55349, 221553, 235332, 169618, 20635, 229917, 72585, 67232, 259492, 202216, 110112,
    13145, 130880, 87506, 165440, 209364, 203876, 36438, 110191, 127236, 165484, 69850, 64677,
    110224, 264128, 185863, 67269, 110272, 185889, 255966, 264376, 55633, 83518, 237709, 110326,
    206058, 222520, 110358, 261309, 110383, 110396, 99099, 108239, 110447, 110458, 131133, 110486,
    107408, 195115, 110511, 262670, 245120, 107976, 110521, 225894, 244318, 158676, 99276, 103815,
    36751, 238931, 118628, 110563, 110586, 262034, 256848, 110634, 110643, 186126, 13915, 256873,
    258242, 175632, 110720, 231100, 110736, 21107, 118111, 202439, 99904, 93842, 100585, 110771,
    244630, 108390, 110837, 93935, 224633, 110896]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [43767, 110940, 211526, 108698, 199380, 68728, 169988, 111023, 56507, 72086, 111027, 62711,
    104120, 202490, 261154, 111071, 21450, 69961, 162536, 214555, 48445, 23734, 100349, 144148,
    104200, 111152, 111183, 166088, 99114, 264478, 99134, 227048, 156931, 137183, 14632, 151722,
    227233, 212233, 219799, 80434, 216653, 214580, 68496, 94421, 254418, 56889, 5840, 80515,
    111359, 189152, 67587, 111360, 171860, 178886, 111404, 156988, 250247, 98485, 194567, 70030,
    111453, 211766, 148688, 111494, 166302, 211806, 21547, 132490, 112792, 49138, 57048, 108479,
    111532, 68928, 63137, 108751, 57136, 224360, 211911, 24920, 112802, 107561, 128309, 174353,
    23792, 260856, 111580, 172033, 225528, 57356, 252833, 245067, 123963, 205089, 23835, 212391,
    208387, 21642, 250661, 100106, 108003, 15478, 57529, 111658, 221294, 111683, 179634, 111724,
    98677, 63415]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [6786]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6786]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [63739, 64931, 6800, 29123, 27930, 33545, 56, 22490, 31303, 25107, 43923, 22310, 31434, 44336,
    91516, 25125, 6884, 441, 59292, 120333, 102083, 29390, 33636, 31471, 25192, 306, 164014,
    22613, 141781, 59244, 1010, 7673, 112329, 63883, 28044, 28555, 96005, 7079, 72779, 184590,
    60301, 7694, 223582, 107178, 42341, 115168, 44862, 128743, 183005, 78640, 25331, 141272,
    28203, 73028, 61282, 81442, 59814, 34488, 108826, 200852, 68451, 189723, 28608, 42065, 100373,
    25939, 128620, 101682, 78673, 98997, 207352, 32022, 107596, 7964, 50880, 206275, 92133,
    222635, 122279, 98183, 203979, 106669, 50969, 91686, 194039, 23276, 102485, 1512, 73165,
    122270, 71174, 19101, 45385, 99482, 71452, 107952, 64503, 69220, 213041, 32588, 42519, 170631,
    138251, 102639, 60189, 45141, 114281, 18950, 114313, 119360, 81516, 86308, 120376, 61376,
    77205, 60866, 9171, 31699, 214382, 2274, 8880, 52218, 114996, 226605, 61660, 61665, 46856,
    102416, 46916, 3194, 32549, 28234, 64242, 26744, 141986, 42727, 88167, 112537, 71624, 99499,
    211007, 60628, 185249, 99705, 73685, 241523, 86119, 108069, 79075, 112579, 119576, 92527,
    134402, 38711, 989, 213163, 167764, 51759, 115472, 73404, 93183, 117810, 241218, 154701,
    32481, 197611, 102528, 10047, 10053, 102831, 102837, 99036, 185158, 9487, 52909, 92488,
    256244, 108115, 2538, 100315, 60677, 198836, 23573, 112566, 10652, 100559, 118842, 108220,
    265508, 4280, 265218, 214918, 199102, 194326, 215078, 135181, 251747, 169648, 171221, 110209,
    204349, 177355, 112607, 13781, 137109, 265097, 131329, 67384, 198087, 219686, 108380, 5403,
    158123, 116806, 166023, 177534, 223147, 202536, 146511, 141696, 104384, 139569, 117151,
    112703, 179892, 132227, 248462, 33859, 223953, 104568, 98521, 112725, 112742, 171919, 211143,
    117301, 106246, 75774, 94623, 108734, 108655, 224980, 208359, 226911, 212025, 195028, 72280,
    6596, 166481, 49356]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [6786]
private theorem eq5 : m4 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [6786]
private theorem eq6 : m4 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [6786]
private theorem eq7 : m4 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R08.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo2R08PosY_c8` for the quad geo2r08pos y case. -/
noncomputable def quadGeo2R08PosY_c8 : List Nat :=
  [25014, 22275, 28373, 63801, 22326, 135, 28417, 22589, 102059, 50291, 59376, 27947, 7038, 65797,
    16916, 25369, 193, 7111, 188779, 70580, 120504, 81143, 17099, 33610, 70645, 79765, 28457,
    18227, 90709, 98164, 91704, 29905, 519, 78770, 65039, 41223, 65923, 98159, 1352, 7257, 59802,
    63897, 117560, 28024, 168407, 34622, 73278, 1417, 51674, 180119, 35274, 92032, 23124, 195444,
    78557, 41040, 38564, 100413, 89693, 66654, 60085, 17914, 64330, 112932, 59905, 117602, 151900,
    103014, 31563, 102464, 157227, 26492, 35000, 29794, 19980, 9910, 211252, 109592, 68647,
    134782, 99051, 96819, 53926, 176895, 96845, 43973, 82036, 74049, 39231, 116067, 103349,
    228890, 265535, 119698, 152549, 36372, 74974, 188958, 224492, 103834, 183175, 157900, 236404,
    111041, 68926, 100056, 72227, 206941, 153998, 112826]
private theorem eq8 : m4 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 8, 3) (1, 0, 1)
  quadGeo2R08PosY_c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22275, 63739, 25014, 28373, 64931, 63801, 22490, 56, 50291, 102059, 22326, 28417, 25107, 22310,
    31301, 59254, 43923, 193, 25125, 441, 28457, 59376, 59292, 65797, 102083, 7111, 70580, 64084,
    63897, 120333, 28044, 124840, 63813, 25369, 137723, 120504, 63840, 38899, 7675, 100373, 81143,
    31920, 22662, 70645, 194688, 107178, 96066, 91704, 29905, 91539, 34267, 31471, 42227, 188779,
    25331, 32022, 69066, 29486, 117560, 34488, 194039, 175838, 68451, 168407, 125019, 41040, 1352,
    519, 34130, 31446, 108826, 25728, 59905, 7257, 162773, 60085, 51420, 117602, 163693, 157234,
    99482, 182372, 26536, 18198, 40532, 7964, 65923, 167259, 66277, 31985, 90709, 98164, 100413,
    17914, 78770, 1417, 18463, 2728, 164369, 169410, 81516, 157227, 98179, 71199, 146555, 52483,
    35000, 106735, 88167, 195444, 41223, 964, 28608, 1191, 141745, 989, 60301, 2712, 86353,
    155450, 119360, 180119, 102485, 155383, 45685, 222635, 35274, 164422, 71174, 9171, 26492,
    66787, 106669, 8880, 71452, 99560, 73404, 60549, 232897, 114996, 226605, 214407, 53727,
    114527, 134782, 32588, 99627, 141996, 4004, 113466, 39195, 78869, 152092, 10652, 67071, 64604,
    108082, 17952, 38711, 38564, 27972, 19589, 89693, 51674, 119201, 206420, 61420, 19101, 113359,
    113388, 51759, 26021, 3036, 107750, 29794, 93183, 19980, 10956, 78944, 20026, 102751, 211252,
    188855, 197611, 46856, 102796, 69539, 10047, 10053, 102837, 68655, 26744, 185158, 189259,
    113434, 52818, 40102, 3305, 115569, 66995, 71529, 96819, 53926, 52909, 96845, 43973, 103041,
    85742, 119934, 108115, 2542, 82036, 100315, 88189, 67045, 39231, 54207, 102949, 60677, 53337,
    100559, 241523, 113488, 41573, 54572, 77465, 103349, 42143, 242005, 245205, 155509, 177038,
    265323, 152383, 214918, 228890, 265535, 118879, 119702, 244253, 165420, 152549, 167469,
    248843, 245290, 130939, 143026, 13448, 222861, 74974, 113507, 103764, 247137, 165672, 188958,
    263755, 157900, 93632, 199332, 113546, 62768, 104300, 150709, 232787, 104386, 94404, 174843,
    156499, 223953, 250171, 123784, 221837, 72227, 206941, 156080, 263949, 94882, 212050, 100662,
    112826, 257021, 6596, 95006, 263457]
private theorem eq9 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [22387, 25037, 28497, 6996, 63760, 41987, 63986, 155307, 29390, 27947, 79686, 16918, 44336,
    7157, 120523, 29494, 227112, 167144, 173947, 44862, 17494, 120728, 59244, 64070, 18319, 50559,
    42403, 67972, 50495, 7079, 1010, 38590, 72921, 61280, 223582, 65861, 25230, 51465, 45666,
    190062, 52467, 59971, 18009, 72861, 72687, 167220, 8699, 216110, 152063, 28997, 35639, 91030,
    25056, 355, 44831, 193598, 120827, 65884, 65198, 136066, 113048, 200852, 218671, 19651,
    102464, 173719, 52030, 69440, 192347, 140418, 31699, 52111, 107765, 66851, 9912, 185362,
    35363, 26714, 102831, 35464, 152041, 213041, 91005, 99499, 73651, 243723, 113670, 87466,
    198836, 138593, 109740, 90279, 36372, 27219, 198087, 188471, 202534, 70003, 135457, 104451,
    163967, 41740, 224980, 113683, 238846, 67676, 105069]
private theorem eq10 : m9 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [6786]
private theorem eq11 : m9 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [29123, 27930, 135, 17413, 7038, 22589, 155306, 63883, 79686, 27947, 64981, 59244, 1010, 7157,
    16916, 44336, 18009, 64070, 59802, 183005, 34620, 59220, 7079, 33610, 22613, 61282, 44862,
    223582, 25947, 66654, 6884, 91516, 306, 33686, 1390, 78640, 28203, 73278, 120376, 1512,
    114412, 42282, 23124, 35639, 102180, 114281, 120827, 28024, 112932, 103014, 102464, 115199,
    52030, 115472, 9910, 109592, 102831, 92707, 35473, 152063, 54502, 90995, 53040, 32683, 99499,
    73651, 102613, 140582, 20649, 55414, 36372, 183175, 191015, 198087, 236404, 68926, 202536,
    70003, 104480, 108655, 41740, 262088, 153998]
private theorem eq12 : m9 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [29123, 25037, 24014, 135, 7038, 31260, 22589, 155307, 64981, 120488, 120523, 16916, 7157,
    227112, 31216, 167144, 18009, 64070, 29494, 52467, 59220, 67972, 175853, 61280, 86162, 65884,
    78339, 51457, 112932, 50495, 59636, 65861, 72687, 34319, 19651, 120376, 216110, 114402,
    182283, 152063, 23132, 35639, 91030, 6884, 60047, 193598, 34591, 102180, 120827, 113048,
    28203, 103014, 189902, 102464, 149324, 173719, 115199, 52030, 192347, 115472, 172942, 10982,
    101194, 217442, 102831, 152041, 35473, 91005, 201917, 73651, 170699, 243723, 113670, 87466,
    138593, 109740, 140582, 109947, 4721, 36372, 36580, 27219, 116371, 71993, 171527, 122983,
    68926, 202534, 81306, 249164, 70003, 211878, 163967, 41740, 113683]
private theorem eq13 : m9 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [6786]
private theorem eq14 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [67955, 6800, 169378, 6832, 65, 22242, 33945, 63749, 50289, 31763, 22310, 6870, 29351, 72380,
    70571, 91516, 22646, 28496, 43923, 22677, 179031, 28457, 59177, 64006, 7139, 17132, 22464,
    173672, 41047, 33644, 488, 17275, 65781, 17097, 17237, 167826, 28044, 22531, 25259, 91642,
    65963, 128751, 107024, 34205, 91615, 78289, 149230, 118228, 180723, 245561, 91539, 112847,
    28481, 34130, 17547, 68805, 7259, 91686, 44996, 91868, 7189, 1319, 91663, 33759, 34351, 91705,
    29436, 42227, 91765, 25239, 33674, 34454, 68051, 59693, 8020, 41039, 919, 33686, 115040,
    17861, 238960, 91734, 91624, 107192, 91820, 127453, 51193, 22829, 91846, 51124, 51249, 25939,
    64296, 155107, 22908, 28203, 24509, 60301, 7754, 23173, 91875, 23027, 2068, 91989, 2928,
    217121, 107751, 117727, 86286, 189226, 91958, 35293, 2904, 3699, 105920, 170232, 195474,
    138535, 192365, 2306, 1771, 46397, 8643, 125101, 117667, 1825, 194663, 87745, 115350, 119201,
    119988, 91974, 92006, 175592, 60476, 19813, 89761, 241179, 29257, 33788, 10969, 66442, 20202,
    54436, 26798, 39086, 3982, 11705, 151538, 93446, 47677, 92543, 34622, 117708, 109046, 8486,
    86302, 121813, 2024, 9160, 38947, 138040, 77074, 92277, 32128, 92303, 102704, 9797, 8973,
    92357, 92581, 99544, 86620, 173064, 106744, 20043, 176726, 81801, 47382, 61151, 107952, 92684,
    92715, 93274, 147799, 68165, 31728, 29866, 92469, 11338, 92922, 10371, 142210, 85110, 9545,
    3529, 179266, 3601, 2593, 80807, 10797, 11785, 93056, 92527, 138525, 29232, 146439, 190065,
    23086, 79981, 46782, 175937, 9439, 92623, 20143, 2346, 178461, 98321, 141417, 130287, 185313,
    26744, 134597, 96673, 9465, 3805, 2454, 35531, 202032, 211213, 92873, 52963, 66548, 11425,
    187880, 218386, 93007, 112424, 30231, 93391, 102945, 11630, 61244, 78505, 90158, 10652, 28262,
    92506, 108069, 126980, 4085, 93072, 170710, 165095, 126929, 93129, 114369, 93183, 233927,
    3046, 115388, 11061, 11839, 30053, 41409, 10064, 46929, 92726, 141309, 93232, 152152, 85009,
    179553, 137927, 11522, 32668, 165058, 99499, 113240, 60669, 93360, 108058, 113937, 203208,
    32692, 82523, 81277, 68687, 182495, 30255, 185460, 71746, 183810, 221472, 227485, 234922,
    116011, 237549, 103333, 54834, 247759, 130586, 135041, 118371, 4295, 244526, 177039, 103417,
    265228, 12610, 109882, 181154, 223638, 192741, 249445, 69730, 185651, 233083, 231193, 171079,
    230434, 177250, 180575, 265182, 238735, 246500, 83489, 264398, 116369, 13482, 103705, 180347,
    64717, 259516, 90816, 210749, 113974, 29299, 262504, 96968, 93532, 93546, 242696, 259534,
    13857, 55783, 75092, 239624, 143401, 230741, 93610, 143431, 93616, 224554, 93632, 93651,
    93685, 93711, 98439, 157947, 227283, 114816, 36871, 93772, 171501, 194199, 227686, 42929,
    157128, 191025, 207880, 252444, 93852, 21153, 93878, 93891, 93904, 93935, 97010, 5442, 237523,
    122913, 93942, 93961, 263224, 165857, 104095, 231969, 227130, 94044, 94053, 250381, 14316,
    116909, 216514, 30406, 32932, 123266, 94121, 97083, 75378, 123323, 237906, 94138, 48589,
    37347, 119288, 150653, 137183, 94236, 191284, 94277, 243688, 94351, 112655, 94405, 149646,
    225108, 94421, 14910, 191346, 179892, 250247, 196317, 151432, 94518, 111453, 179618, 43247,
    167586, 132477, 236945, 98548, 94623, 94624, 256434, 15203, 235390, 100056, 68942, 94668,
    188535, 94741, 94774, 97220, 206686, 94790, 6413, 244491, 263807]
private theorem eq15c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [250310, 260856, 250856, 23839, 257399, 126482, 132804, 207156, 94918, 72280, 94937, 139719,
    94944, 154036, 105054, 94981, 255426, 258440, 132923, 33187, 6749, 95040, 15590, 257629,
    95078, 67680, 95132, 242120, 95162, 95177, 158856, 198619, 77787, 95210, 33311, 15760, 95225,
    249282, 95244, 95256, 97352, 95289, 148914, 255778, 95308, 180505, 95375, 95391, 16149, 95392,
    16165, 154443, 16201, 70681, 27813, 33417, 21827, 95510, 95529, 58335, 95557, 95571, 21856,
    174988, 16416, 95612, 182142, 145322, 180156, 206980, 198520, 218289, 95728, 58975, 162233]
private theorem eq15c450 : m15c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [63739, 22218, 63826, 27930, 16864, 33545, 56, 29123, 141095, 59140, 25107, 137392, 441, 188251,
    40778, 6884, 137412, 50478, 29390, 44204, 25192, 306, 328, 167207, 17320, 63946, 59359, 7038,
    68820, 22725, 17985, 33610, 17734, 61282, 90891, 17951, 97631, 63952, 172733, 38711, 31353,
    64141, 42341, 95990, 25539, 70913, 7694, 96111, 163657, 7733, 17787, 7637, 98143, 65051,
    44535, 68341, 219119, 29571, 120712, 7297, 127425, 51321, 230376, 97535, 64059, 59466, 96005,
    100155, 25208, 70338, 179230, 59814, 34488, 25321, 32193, 8575, 28568, 60189, 98159, 17840,
    101682, 65994, 18950, 99338, 31713, 96147, 95887, 7673, 98997, 175816, 1888, 99359, 73165,
    222635, 46569, 9770, 26564, 167335, 9285, 127605, 201746, 92805, 115593, 71558, 109143,
    213062, 108083, 45175, 114313, 119374, 64352, 150027, 213163, 107936, 106669, 23334, 127578,
    158546, 101665, 20145, 32549, 99036, 10160, 81895, 3772, 96755, 164968, 99051, 34871, 23531,
    106015, 108575, 93415, 118842, 34127, 7244, 137812, 189149, 32022, 169469, 120376, 140353,
    106547, 45982, 102248, 163765, 61078, 9881, 96515, 232257, 192411, 32481, 222413, 197611,
    101176, 165011, 10053, 69220, 33839, 52777, 136654, 98345, 29713, 35551, 99066, 42282, 217402,
    173147, 99680, 112537, 115761, 60628, 99509, 12043, 108147, 88232, 155886, 39284, 93105,
    12117, 115913, 116075, 103385, 116112, 170990, 130694, 177153, 209187, 255488, 257687, 135987,
    122750, 106105, 99791, 13663, 64739, 249046, 55841, 265496, 56018, 241618, 168382, 99884,
    99930, 110837, 37146, 144024, 116932, 242980, 100015, 75774, 174183, 123963, 100106, 144711,
    6619, 240760, 180439, 100115, 49356, 83606, 76077, 67728, 255247, 57697, 191789, 186840,
    161865, 137391, 187011, 233117, 97781, 21800, 200612, 147286, 238425, 248092, 162151, 159970,
    198536, 223548, 97456, 259723]
private theorem eq16 : m15 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [15, 28373, 22490, 136254, 68974, 50287, 72636, 118209, 7052, 28559, 59500, 95943, 140257,
    170142, 158462, 41328, 59848, 118250, 50376, 117567, 225598, 120333, 120834, 29196, 100373,
    194039, 68451, 198264, 198276, 117748, 19037, 9171, 32123, 102229, 78557, 50572, 65348, 29408,
    8460, 61318, 19160, 61660, 54389, 64503, 172984, 7109, 18892, 18217, 115168, 1390, 84637,
    28088, 172776, 102464, 69408, 28736, 100437, 2233, 100176, 51759, 26021, 247486, 61667,
    101209, 134749, 73886, 72530, 52909, 101263, 100855, 157479, 102572, 185249, 250772, 102639,
    78446, 116175, 225814, 12887, 221553, 171527, 118948, 163256, 23792, 70123, 225421, 195028]
private theorem eq17 : m16 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [70273, 15, 33529, 136254, 72636, 68974, 50287, 95797, 71002, 39813, 50338, 39778, 17044, 63840,
    28555, 140257, 44440, 31375, 59234, 7109, 28674, 43949, 25614, 24283, 8460, 41328, 84637,
    115322, 17158, 17952, 51096, 115168, 50572, 100373, 50913, 106387, 117737, 19675, 29812,
    90943, 29838, 61660, 96331, 64501, 11227, 117872, 11901, 72530, 71536, 32622, 157479, 71624,
    24454, 138233, 54224, 4044, 114612, 85268, 225814, 221553, 47791, 13677, 262146, 251981,
    56255, 264825, 128149, 48607]
private theorem eq18 : m16 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [32, 95797, 22381, 39778, 179079, 33529, 72636, 63911, 7052, 136254, 68974, 50376, 28559, 7109,
    17116, 6986, 167778, 78557, 17044, 41062, 59448, 17592, 1350, 50610, 95854, 931, 23237,
    101969, 187, 22458, 51096, 42381, 84637, 200669, 17158, 50572, 129360, 50913, 65348, 238664,
    28674, 106391, 175838, 1405, 102229, 102265, 26049, 176845, 9910, 138456, 64501, 180974,
    118541, 106079, 96842, 4044, 35735, 22601, 197566, 117737, 2214, 2233, 134276, 101002, 64450,
    92262, 198830, 47422, 88087, 35475, 11227, 164623, 157329, 151191, 118558, 54076, 97686,
    96380, 130405, 155153, 214417, 6032, 6193, 43841, 154017, 98646, 234723, 234759, 97372,
    221209, 98726, 163907, 90574]
private theorem eq19 : m16 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [15, 32, 28373, 25016, 33529, 63911, 72636, 50279, 22381, 158462, 118209, 135, 7052, 17116,
    59500, 6986, 120333, 28559, 78557, 95943, 41328, 72443, 106387, 175838, 50376, 225598, 7109,
    29196, 29408, 95854, 1350, 23215, 198276, 68647, 17158, 18892, 120834, 28674, 117805, 112469,
    92133, 32090, 26496, 51759, 176845, 247486, 9910, 10956, 138456, 87837, 61667, 88087, 64503,
    35475, 109434, 54076, 145731, 35233, 12887, 130959, 195956, 171527, 100339, 163256]
private theorem eq20 : m16 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [32, 22218, 39813, 95797, 39778, 63779, 141095, 72636, 25107, 50313, 44440, 59140, 101931,
    137408, 68974, 150449, 266, 6986, 42004, 198, 63865, 33624, 40778, 31422, 7038, 22601, 135864,
    184567, 17158, 59400, 50338, 25192, 22725, 97631, 167778, 17168, 17320, 17044, 306, 63946,
    59359, 33610, 50787, 50913, 81148, 91791, 70913, 65981, 51096, 17985, 98164, 43913, 187384,
    41062, 96109, 59956, 31353, 84333, 28674, 44724, 71048, 61282, 50572, 25208, 68341, 70338,
    59814, 248487, 97535, 22458, 42381, 17787, 50857, 17592, 129360, 195321, 65348, 43949, 50990,
    820, 97877, 134308, 29150, 41106, 124840, 95887, 17952, 68080, 86465, 18060, 59556, 17840,
    31884, 101682, 106387, 28718, 24134, 164173, 169469, 95990, 7673, 135913, 50845, 64352,
    150027, 32193, 222635, 99462, 23334, 100789, 102229, 9285, 26127, 117832, 3772, 52832, 90987,
    125825, 4044, 34127, 7623, 65051, 84637, 189784, 8178, 119374, 78387, 78413, 115322, 107936,
    121253, 140353, 112358, 8535, 134276, 99247, 96147, 134331, 138552, 52137, 101002, 45982,
    97552, 102309, 73399, 134708, 11006, 61706, 46856, 64501, 28234, 215969, 81895, 146979, 40102,
    72530, 151191, 96380, 54224, 112580, 118364, 35735, 118276, 98997, 799, 117737, 227404,
    128908, 19065, 99417, 32447, 134253, 96260, 66181, 145561, 8605, 219197, 32150, 137904, 92305,
    101072, 129542, 134690, 77255, 29818, 90943, 29838, 32481, 165011, 3087, 88087, 101194, 52235,
    96335, 101209, 96634, 11199, 136906, 11227, 2431, 117880, 179522, 53830, 99621, 180974,
    146995, 19382, 68890, 32630, 118741, 217402, 173147, 87956, 90071, 54076, 101263, 237266,
    209305, 39284, 96931, 71696, 24826, 211339, 115807, 114612, 185447, 30270, 206520, 79133,
    150091, 54984, 109770, 181072, 232343, 130694, 135987, 118031, 136436, 204374, 205737, 106097,
    118885, 110396, 165707, 116611, 216759, 265496, 56018, 259927, 101306, 168382, 262807, 153176,
    131456, 104042, 264825, 21202, 128149, 97066, 48607, 148530, 245412, 242980, 236131, 258300,
    101392, 33859, 194567, 6032, 101424, 101449, 151442, 101465, 97148, 168791, 148759, 148772,
    225021, 206173, 57534, 98646, 6642, 57697, 191789, 101530, 97309, 253105, 16039, 137391,
    111845, 16183, 98726, 97781, 163907, 248092, 223993, 101606, 124679, 33516, 95785, 252996]
private theorem eq21 : m15 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [70273, 63739, 136254, 63826, 27930, 50359, 16984, 29390, 28555, 17951, 441, 33545, 28055,
    40237, 44535, 25321, 167207, 63840, 17734, 7637, 7694, 31375, 63952, 25614, 77042, 114313,
    137976, 167335, 146705, 11901, 71558, 69234, 98159, 34488, 78673, 204024, 223831, 100437,
    24589, 217327, 136763, 96515, 10951, 192411, 197611, 61660, 32549, 201746, 108966, 32622,
    93098, 4125, 115913, 116175, 262146, 249046, 221705, 245782, 235443, 249388]
private theorem eq22 : m21 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [70273, 59096, 20, 63739, 25041, 24014, 105, 63826, 29123, 117523, 28555, 50359, 28055, 40237,
    22381, 28893, 25614, 29390, 38507, 17734, 33545, 63840, 7636, 78673, 77042, 162946, 78850,
    11081, 69234, 42039, 18326, 129312, 7998, 31375, 137976, 9073, 1983, 35265, 76962, 84566,
    61660, 32549, 61870]
private theorem eq23 : m21 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20, 28379, 167117, 72362, 179079, 33529, 24014, 105, 117523, 28559, 6957, 43427, 251629, 29123,
    22381, 28055, 187, 17116, 38507, 200669, 163668, 63954, 167207, 42039, 100155, 7637, 96415,
    50610, 22970, 169982, 9073, 170215, 11081, 69234, 59783, 95964, 98159, 115168, 97541, 129312,
    137812, 137976, 134448, 1983, 162946, 2214, 101632, 168984, 164478, 98026, 76962, 11848,
    96772, 61870, 68193, 107394, 88292, 141133, 130159, 4144, 224539, 190970, 255854]
private theorem eq24 : m21 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [63739, 63826, 24014, 56, 16864, 33529, 179079, 63911, 22381, 50376, 40425, 328, 28559, 172733,
    50478, 33545, 29123, 29390, 17951, 167207, 105, 187, 17116, 17734, 7637, 44535, 63952, 1405,
    9073, 71558, 95964, 1076, 96415, 7244, 95840, 867, 137976, 9770, 167335, 41278, 3388, 69244,
    25539, 98159, 137812, 50610, 32022, 197566, 2214, 60463, 2233, 23411, 76962, 176845, 96515,
    47422, 197611, 32549, 69220, 136654, 96726, 96842, 118558, 32649, 4144, 214417, 104729, 49356,
    97372]
private theorem eq25 : m21 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [167716, 32, 16864, 33529, 22218, 24014, 95797, 22381, 29123, 72636, 63911, 150449, 50376,
    141095, 44440, 105, 42004, 6986, 24075, 33974, 59400, 22727, 101931, 187, 78658, 33624, 40425,
    198, 144, 31422, 65826, 17116, 7013, 31301, 17158, 184567, 167778, 7038, 59359, 59214, 172733,
    167207, 124894, 29150, 213125, 31522, 1350, 31920, 17951, 17471, 41062, 44535, 169982, 22462,
    24331, 50610, 17839, 95840, 867, 101969, 17985, 7637, 96415, 28674, 31884, 95948, 95887,
    95964, 51096, 68080, 95990, 31353, 17592, 18060, 135913, 23215, 98997, 169469, 100170, 7781,
    17787, 129360, 59814, 17840, 8178, 92425, 47163, 96204, 59971, 1076, 42381, 25539, 29481,
    96214, 137812, 32022, 119374, 9073, 32090, 32193, 2214, 60463, 66341, 29982, 46569, 9770,
    23334, 92262, 76962, 9817, 96506, 26127, 20069, 96294, 11081, 11295, 29713, 54465, 157329,
    90987, 106079, 11970, 32649, 19429, 11478, 59783, 18252, 102457, 61301, 197566, 176654, 60781,
    78387, 117737, 134448, 101702, 45685, 192334, 2233, 32447, 96260, 8535, 134276, 99247, 96147,
    45982, 19782, 96419, 23411, 219197, 129542, 84566, 66407, 176845, 46766, 134710, 102518,
    19941, 90943, 96515, 154694, 47422, 138456, 101176, 183155, 3097, 88087, 52235, 33811, 64501,
    11171, 10148, 20186, 179522, 99589, 96726, 118541, 3388, 96842, 96848, 19382, 10330, 118741,
    173147, 87956, 130405, 82763, 4144, 150091, 260201, 109779, 135061, 83007, 235930, 4667,
    106105, 165661, 165707, 224497, 231959, 265496, 190970, 56247, 128149, 97114, 5910, 191371,
    33859, 6032, 161521, 101449, 41683, 94585, 211778, 97148, 41722, 207290, 227879, 234759,
    172244, 255260, 95320, 16185, 133606, 222013, 112189, 173918, 248092]
private theorem eq26 : m15 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [56, 39778, 135864, 27930, 306, 59448, 63865, 211, 22713, 108795, 63779, 43913, 29571, 68341,
    101682, 1244, 7244, 141769, 63952, 99359, 222635, 97637, 248438, 10160, 71558, 82436, 98159,
    1405, 98224, 107936, 99417, 106547, 97552, 247486, 69220, 33839, 28234, 96789, 97686, 54984,
    56327]
private theorem eq27 : m26 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [167117, 70301, 39778, 135864, 117523, 137, 306, 68974, 43427, 118684, 63779, 44216, 97923, 221,
    63865, 81442, 43913, 40770, 115168, 266, 28568, 1908, 248438, 129312, 25208, 91675, 7577,
    63954, 50845, 115136, 115322, 222635, 19155, 97552, 97584, 47588, 96789, 243323, 209790,
    57697, 221907, 95198, 137551]
private theorem eq28 : m26 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [167117, 70301, 39778, 135864, 137, 306, 22713, 59448, 118684, 63779, 44216, 84829, 97923,
    127366, 221, 63865, 115170, 81442, 59316, 70632, 1244, 7577, 96064, 141769, 63954, 17642,
    34517, 1908, 97637, 248438, 44939, 129312, 25702, 91675, 115136, 179793, 222635, 97552, 40680,
    28234, 20247, 47588, 96789, 122037, 54984, 213412, 223893, 209790]
private theorem eq29 : m26 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [56, 27930, 137, 188286, 22713, 59448, 108795, 6884, 44216, 221, 70632, 634, 29571, 115170,
    125232, 59316, 1244, 70653, 17642, 179793, 77334, 248438, 10160, 47588, 82436, 28568, 44939,
    129312, 25702, 7244, 248590, 29785, 1908, 19664, 98224, 189863, 26602, 40680, 32057, 9881,
    101665, 247486, 117839, 164751, 159821, 33839, 28234, 20247, 96789, 71558, 3887, 99651,
    122037, 103098, 213412, 245618, 260011, 202357, 246923, 202829, 58337]
private theorem eq30 : m26 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [167716, 32, 16864, 33529, 22218, 25016, 27930, 22381, 56, 29123, 150449, 72636, 22713, 63911,
    50376, 6986, 59316, 126865, 28163, 78557, 22727, 187, 172733, 144, 7052, 33624, 328, 17158,
    17320, 31301, 167778, 50513, 40509, 17116, 31422, 211, 17526, 108795, 167207, 124894, 98766,
    6884, 44535, 31522, 7038, 59448, 213125, 70653, 64059, 101969, 31920, 1350, 44583, 29571,
    175838, 23225, 68084, 98143, 31884, 158913, 931, 28568, 95990, 7637, 120712, 28674, 106391,
    23215, 11970, 22458, 41330, 65051, 89816, 125336, 26125, 9910, 77334, 92807, 100170, 1076,
    880, 98159, 29481, 7244, 137812, 32022, 117805, 23276, 9073, 32193, 60463, 9770, 23334,
    102265, 26602, 9817, 9881, 176845, 19296, 138456, 69220, 68647, 201746, 20186, 10160, 92425,
    54465, 29276, 82436, 54076, 97686, 106015, 11478, 18892, 60189, 25539, 197566, 176654, 29785,
    117737, 120376, 190031, 19014, 99359, 32090, 2085, 98224, 164422, 32416, 2233, 92101, 219197,
    134710, 102518, 101665, 247486, 198830, 96515, 32480, 47422, 101176, 11073, 46856, 88087,
    33811, 33839, 28234, 11171, 35475, 10148, 97650, 47057, 179522, 11295, 96755, 23113, 157329,
    71558, 120098, 3887, 96842, 118558, 19382, 101245, 99651, 117905, 32649, 90087, 151245,
    103098, 221442, 147476, 140582, 109779, 261441, 219360, 4667, 118031, 140642, 106105, 101762,
    202356, 165707, 195956, 99930, 56327, 148644, 98872, 15046, 6193, 106242, 75774, 98608,
    101814, 63424, 33242, 67732, 234759, 255260, 180462, 166737, 202829, 16394]
private theorem eq31 : m15 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [63739, 118209, 25192, 135, 59359, 141095, 120333, 59500, 68011, 167805, 40469, 29390, 164264,
    59814, 98997, 18146, 188286, 44204, 61282, 7695, 42181, 101682, 198276, 119374, 212343, 26581,
    137392, 38711, 120834, 18252, 72443, 23199, 17642, 18447, 213163, 112469, 66081, 92135, 26496,
    46569, 45982, 160375, 64450, 167335, 158546, 170376, 183242, 8982, 9859, 47360, 159821, 10053,
    136654, 99066, 31376, 163782, 102906, 242831, 170990, 103484, 39358, 265496, 163256, 191789,
    166550, 100141, 67838, 58337, 248092]
private theorem eq32 : m31 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [95797, 306, 25192, 40425, 24014, 59359, 141095, 198, 188251, 59400, 29390, 7013, 59814, 42381,
    17839, 29150, 95964, 50610, 135913, 31977, 63952, 157212, 101682, 98997, 41062, 19729, 137392,
    65826, 96204, 51096, 61282, 129360, 25702, 169469, 119374, 92262, 106079, 95887, 59971, 18252,
    1244, 96214, 33698, 17642, 8178, 61301, 66081, 46569, 45982, 46013, 167335, 96419, 158546,
    46766, 19941, 197611, 10053, 64501, 11227, 31376, 19429, 150091, 118893, 231959, 265496, 6032,
    248092]
private theorem eq33 : m31 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [95797, 40425, 137, 59359, 24014, 59400, 141095, 198, 42381, 59814, 7942, 65826, 634, 17839,
    18146, 188286, 7013, 29150, 95964, 50610, 7695, 170082, 135913, 31977, 41062, 125232, 24069,
    96204, 51096, 17985, 18913, 34547, 212343, 179793, 92262, 74230, 248438, 95887, 44939, 18252,
    1244, 96214, 68011, 25702, 18060, 17642, 8178, 61301, 18447, 92135, 9172, 189863, 46569,
    19795, 96419, 170376, 9859, 46766, 19941, 90943, 117839, 96294, 159821, 11227, 47163, 106079,
    125730, 19429, 116047, 135061, 252294, 165661, 231959, 97052, 6032, 227879, 100141, 58337,
    248092]
private theorem eq34 : m31 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [6828, 22326, 118209, 22662, 135, 24014, 120333, 42381, 72392, 97631, 65826, 164264, 634, 31977,
    17839, 25728, 207239, 7942, 17004, 464, 25520, 18024, 169332, 98997, 18146, 40469, 137392,
    188286, 7013, 45038, 17985, 7477, 68011, 91534, 18265, 61301, 212343, 2012, 43546, 26581,
    170401, 11008, 102906, 120834, 44939, 18252, 72443, 25702, 18060, 17642, 43817, 8178, 18447,
    8505, 9687, 66081, 92135, 26496, 160375, 32223, 167335, 158546, 170376, 8982, 9859, 113646,
    92600, 19941, 10956, 117857, 242393, 103484, 39358, 214918, 12812, 104774, 100141, 16328,
    58337, 105563, 237357]
private theorem eq35 : m31 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 63739, 27930, 25014, 50279, 56, 29123, 118209, 22490, 102053, 22310, 6884, 28457, 7038,
    31301, 168354, 59500, 22589, 59220, 25125, 155306, 135887, 50376, 59142, 64059, 328, 29571,
    22725, 31471, 59448, 78557, 59292, 33610, 7111, 120333, 22613, 7553, 115124, 162744, 70645,
    141781, 100373, 22819, 183005, 7673, 102096, 118317, 44583, 70962, 24509, 102124, 18227,
    59783, 31814, 87436, 194039, 193057, 112932, 32022, 89693, 17753, 59802, 28024, 25321, 22977,
    200852, 28203, 168407, 28608, 102186, 989, 50994, 8010, 172776, 107192, 17903, 141745, 33686,
    60301, 98997, 18146, 17914, 120834, 42227, 7964, 34622, 73278, 1888, 213163, 28736, 1993,
    32090, 2024, 98238, 178324, 3036, 19589, 18950, 102464, 119201, 120376, 102485, 89816, 84558,
    112469, 91875, 156775, 73165, 45685, 71174, 198872, 19125, 26496, 102396, 102457, 1417,
    176654, 31563, 120942, 23276, 99359, 66081, 26021, 8880, 106727, 102275, 103014, 103027,
    155442, 52406, 68367, 156728, 115199, 92032, 53515, 3004, 101665, 93183, 247486, 109592,
    47360, 2346, 33839, 92715, 102438, 98345, 96755, 127490, 34871, 82436, 102921, 126968, 32668,
    32683, 23124, 102949, 93415, 100559, 102639, 237458, 79981, 98300, 61607, 114402, 9910, 87811,
    32502, 188855, 197611, 11061, 102796, 101194, 102416, 92674, 102831, 102837, 68647, 11181,
    26744, 99036, 134782, 32588, 11901, 47057, 86744, 20200, 67023, 230392, 176895, 92488, 102864,
    43973, 32630, 217400, 119934, 82036, 85092, 9545, 32649, 3529, 97686, 102906, 179266, 52337,
    39195, 102572, 170699, 251645, 109496, 151249, 102613, 71333, 77112, 2663, 93098, 93460,
    67114, 69263, 92587, 10956, 102751, 9925, 82203, 102761, 221361, 11839, 102528, 178461,
    121469, 71529, 162987, 120098, 92922, 85009, 99673, 103055, 103068, 185191, 64534, 100315,
    11985, 108676, 60628, 112564, 103002, 103077, 54587, 103098, 182495, 71756, 103173, 91067,
    103187, 103235, 103269, 109655, 103288, 103306, 103333, 201806, 103349, 158610, 54849, 103385,
    219307, 116112, 103395, 103449, 4308, 140582, 103484, 103498, 224316, 36052, 256171, 130695,
    248710, 169355, 190546, 214918, 109947, 155179, 69780, 252556, 254632, 255488, 27189, 177250,
    12887, 20618, 217629, 55370, 103564, 88686, 165420, 207683, 152549, 13134, 222740, 90401,
    126103, 185792, 36438, 135207, 248531, 165527, 13263, 148319, 215177, 210262, 202272, 264510,
    122750, 103600, 255522, 103660, 27263, 103692, 103705, 156646, 251201, 206058, 110383, 13748,
    202356, 103834, 214679, 182614, 101269, 183175, 143464, 157947, 216087, 42851, 42870, 103893,
    179330, 191015, 103941, 165750, 99904, 21167, 158779, 99930, 110837, 197880, 97010, 191075,
    14214, 236404, 161069, 104095, 208018, 104101, 111041, 104120, 256038, 123309, 265352, 104200,
    104213, 242683, 104278, 227048, 68926, 104300, 177652, 193406, 48777, 104358, 227233, 177735,
    104384, 219799, 249617, 28278, 104480, 177818, 98539, 104617, 153668, 229005, 248877, 30582,
    6193, 132498, 104700, 75774, 255159, 119326, 57048, 100056, 183491, 104774, 98607, 6338,
    183687, 104854, 23792, 41740, 132721, 155125, 263949, 104889, 104916, 106273, 70123, 104963,
    228692, 104985, 100662, 144711, 105005, 144759, 94981, 172132, 21702, 198466, 178955]
private theorem eq36 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 2, 1) (1, 0, 1) c36 =
  m36 := by decide +kernel
private noncomputable def c37 : List Nat :=
  [64931, 24014, 22326, 28373, 25107, 120488, 135, 28417, 43923, 188286, 70571, 44204, 25168, 193,
    68979, 17413, 16916, 65833, 7157, 7122, 6960, 158462, 102083, 65797, 120523, 16974, 17099,
    441, 16956, 225598, 25369, 28054, 105814, 67999, 64981, 40878, 91704, 227112, 97892, 59848,
    29196, 64084, 95943, 41040, 25390, 164040, 106614, 193565, 18198, 18024, 17734, 97844, 112836,
    125003, 34319, 25331, 68451, 18217, 69066, 108826, 44786, 91734, 34443, 78770, 105835, 117602,
    22662, 31985, 34591, 29486, 120827, 29909, 184670, 175838, 65035, 120504, 76908, 40532, 18032,
    86482, 519, 188779, 28090, 91816, 25728, 176621, 81516, 157231, 107046, 9171, 7733, 45038,
    108778, 1352, 1256, 50880, 25920, 100413, 18009, 86162, 107178, 117560, 162773, 60085, 193041,
    184919, 51920, 157234, 183668, 51759, 74049, 38711, 65946, 164264, 34541, 7477, 209249, 66713,
    195211, 155472, 35274, 51552, 19101, 26492, 43650, 146555, 106669, 35000, 201160, 35331,
    61665, 46856, 140498, 214407, 53727, 26186, 157300, 189259, 44004, 4004, 88146, 11478, 107366,
    30179, 78869, 53323, 66597, 109187, 25520, 7752, 28568, 64070, 38564, 22837, 72443, 98159,
    25712, 8647, 51638, 169046, 117736, 64352, 149324, 206420, 19037, 34717, 175592, 107231,
    25814, 29794, 19980, 69500, 68389, 26671, 138196, 10053, 35473, 105954, 216909, 160437, 24675,
    96819, 66216, 158584, 43700, 42282, 141996, 172984, 109434, 175899, 69661, 88189, 213198,
    12029, 35639, 60677, 10652, 53337, 77465, 195444, 35247, 10818, 109694, 250417, 213399,
    109852, 4404, 130660, 256176, 125975, 265535, 72570, 119702, 27175, 167469, 36372, 13224,
    130939, 36555, 36580, 20807, 13488, 245301, 64725, 195115, 262670, 108262, 247137, 165672,
    116633, 93583, 263755, 27418, 114031, 251463, 202439, 100585, 197129, 171527, 237298, 173794,
    110863, 116785, 251302, 122983, 215326, 110940, 228481, 241909, 126251, 107154, 107471,
    177534, 241291, 14666, 136200, 182709, 239266, 111404, 223953, 107551, 243579, 211911, 107561,
    174353, 252199, 108518, 172033, 57356, 6596, 154189]
private theorem eq37 : m36 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 4, 3) (1, 0, 1) c37 =
  m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [22275, 22232, 30875, 63801, 63840, 70580, 140241, 31216, 22677, 124840, 44520, 34510, 78339,
    24163, 25037, 107649, 17952, 98164, 184436, 65900, 51457, 81261, 44327, 175853, 146913,
    225671, 169410, 192347, 99482, 71199, 107786, 66995, 201787, 30933, 65923, 1191, 84620, 61280,
    18415, 119817, 189902, 180119, 216110, 64210, 66189, 107765, 60549, 10982, 41450, 2369,
    182283, 26771, 74011, 90995, 122321, 107831, 73651, 243723, 87466, 30224, 24479, 64563, 77416,
    113488, 138593, 91030, 142347, 193832, 67206, 185717, 116369, 110293, 116411, 211374, 110486,
    188958, 36982, 110896, 68728, 214555, 264478, 99134, 81306, 156988, 95006]
private theorem eq38 : m37 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 8, 7) (1, 0, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [22232, 22218, 16864, 63801, 70580, 7090, 155722, 50478, 28044, 108851, 7052, 28559, 107651,
    42341, 17952, 107024, 31920, 107952, 44327, 60189, 1191, 98164, 86286, 119360, 99482, 10160,
    66995, 53451, 68787, 100155, 27972, 61282, 60128, 18463, 86353, 200887, 78413, 51674, 180119,
    1512, 64210, 66189, 99051, 74011, 2538, 113240, 73651, 12043, 113488, 60729, 93105, 142347,
    32396, 193791, 13145, 64677, 110358, 110396, 211370, 139224, 93632, 110896, 214555, 99134,
    156988, 24920]
private theorem eq39 : m37 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 8, 5) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [65, 6832, 22222, 169378, 50327, 16864, 135855, 107136, 22677, 6986, 50478, 25190, 34205, 7052,
    28036, 44535, 28559, 107024, 24163, 60189, 100155, 91846, 25447, 23225, 77014, 73771, 2800,
    99482, 9194, 101176, 28234, 42753, 26852, 26970, 50513, 40995, 25754, 81703, 200887, 200909,
    134526, 10160, 115593, 101245, 35868, 170609, 12043, 118843, 93119, 32396, 106873, 257687,
    36300, 13098, 13145, 232399, 107616, 47880, 27378, 191025, 14057, 98837, 247909, 183927,
    106195]
private theorem eq40 : m37 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 8, 5) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [65, 6832, 22218, 30875, 169378, 63801, 50327, 68965, 70580, 155722, 22677, 6986, 50478, 7052,
    28559, 25037, 91846, 34205, 34510, 24163, 107651, 28634, 28005, 23225, 44257, 44327, 30933,
    98164, 27988, 77014, 2800, 66995, 82465, 26970, 50513, 17952, 40995, 25447, 51269, 25754,
    180119, 9194, 10982, 182283, 26771, 90995, 122321, 151245, 107831, 73651, 12043, 113488,
    32396, 106873, 67206, 152499, 36300, 13145, 64677, 47880, 118071, 177428, 27388, 36982, 14057,
    239245, 247909]
private theorem eq41 : m37 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 8, 7) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [64931, 16864, 6832, 65, 22218, 28373, 50289, 25107, 107136, 43923, 70569, 441, 135855, 44204,
    16916, 225598, 17099, 7052, 28044, 28559, 25192, 29196, 118228, 158462, 105814, 50478, 31920,
    59848, 42341, 44535, 105835, 107596, 18892, 18217, 29905, 7694, 28090, 29408, 59814, 108826,
    24259, 68451, 95943, 31985, 107024, 34488, 25947, 7733, 7754, 25390, 100155, 91734, 91816,
    198276, 162337, 9171, 41328, 96005, 17734, 42065, 25712, 115040, 34443, 51545, 60189, 22837,
    61282, 23199, 50880, 19625, 114313, 92133, 19101, 43650, 51759, 106669, 2306, 101180, 107952,
    69661, 108069, 28568, 38711, 98159, 117667, 81703, 200887, 119374, 19037, 222635, 99482,
    34746, 183668, 92101, 197799, 108099, 61665, 140498, 157300, 28234, 109143, 172984, 11522,
    100855, 100537, 254770, 185249, 108056, 93391, 60677, 12043, 108147, 66597, 82523, 128824,
    60729, 108083, 108220, 7623, 7637, 25754, 64352, 60866, 9770, 201160, 66442, 46856, 10053,
    69220, 73886, 201746, 10160, 81895, 24675, 9487, 69584, 115569, 35531, 99051, 96819, 115593,
    42282, 23531, 43736, 109434, 108115, 2538, 159604, 99499, 213198, 108134, 93007, 157378,
    182338, 10652, 79501, 118842, 129763, 93119, 47677, 32396, 116067, 54912, 168485, 109820,
    4404, 219360, 171033, 72570, 118879, 27175, 128050, 215078, 72585, 110112, 13145, 36374,
    69850, 36555, 237709, 259516, 110396, 245301, 108239, 262670, 232471, 108262, 165672, 226643,
    143401, 198087, 108380, 191025, 202439, 100585, 21175, 171527, 116781, 122881, 110940, 93993,
    107471, 223147, 37347, 104229, 153494, 149646, 63042, 250247, 104568, 217967, 224360, 191521,
    108518, 123963, 208359, 94918, 94944, 132923, 139915, 49356, 111724]
private theorem eq42 : m36 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 4, 1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [22232, 22326, 50326, 28417, 29390, 7157, 193, 135, 44327, 120488, 68979, 16956, 70947, 17413,
    25369, 306, 107651, 41040, 33636, 98973, 86482, 107936, 79765, 40878, 40532, 1352, 91704,
    70915, 519, 67999, 64981, 76908, 38564, 128743, 51269, 44786, 78770, 18024, 115168, 188779,
    175838, 198264, 60128, 117602, 61318, 86286, 51674, 79581, 26492, 44004, 88146, 39231, 53323,
    120504, 70748, 1390, 100413, 60085, 65994, 51321, 66713, 28126, 35274, 51552, 170232, 69500,
    214407, 26186, 109316, 141986, 90059, 42753, 157077, 88189, 113240, 79075, 53479, 142347,
    109187, 248696, 213365, 130660, 256176, 125975, 125988, 265535, 119698, 199167, 64677, 20807,
    103815, 173794, 122983, 62711, 214555, 99134, 156988, 24920, 108655, 262088, 167643, 33200]
private theorem eq43 : m42 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 8, 3) (1, 0, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [67955, 22232, 169378, 33545, 63826, 6800, 29390, 135, 7139, 40778, 22677, 29351, 489, 40229,
    17320, 22646, 44996, 91705, 17526, 33644, 86482, 70913, 140257, 28481, 107936, 115168, 98973,
    91846, 128751, 306, 40878, 59466, 17787, 51269, 127453, 17985, 91686, 34205, 72464, 43810,
    101682, 65994, 51321, 61318, 86286, 8486, 216894, 61660, 64503, 141986, 3982, 67999, 50513,
    1390, 72945, 189149, 66713, 108959, 170232, 195474, 86620, 69500, 109316, 42753, 157077,
    99680, 112537, 71624, 77423, 26306, 11693, 116175, 170990, 257687, 180575, 135181, 195956,
    99884, 48337, 214555, 248462, 196317, 250898, 262181, 221294]
private theorem eq44 : m42 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 8, 1) (1, 0, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [67955, 169378, 33545, 22326, 22381, 72636, 6800, 63911, 188286, 29390, 7139, 135, 6870, 22677,
    6986, 29351, 40778, 40509, 17320, 17526, 17116, 22646, 78596, 880, 22662, 306, 91642, 70913,
    28481, 34205, 127453, 179031, 59466, 44996, 128751, 51321, 17985, 1319, 65051, 91686, 101682,
    188296, 175838, 117805, 101237, 10537, 53323, 126929, 50513, 33644, 22956, 1350, 1390, 8647,
    170232, 29794, 32522, 35475, 3982, 112537, 108575, 65554, 121080, 11628, 77423, 80807, 35233,
    109187, 106835, 180575, 203026, 135181, 13098, 64739, 103817, 195956, 94084, 48596, 196317,
    262088, 240760]
private theorem eq45 : m42 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 8, 1) (1, 0, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [169378, 22326, 50327, 28417, 188286, 193, 6960, 7157, 6870, 135, 65833, 6986, 16956, 40509,
    22677, 17116, 17526, 68979, 17320, 76908, 120488, 22646, 91705, 29486, 97844, 7276, 167176,
    880, 70915, 24163, 71066, 64981, 40878, 38564, 91846, 25447, 164040, 519, 34205, 200679,
    23225, 176621, 2800, 120504, 18024, 22956, 1319, 115168, 7477, 72464, 44786, 175838, 77014,
    32458, 26852, 53323, 26970, 129335, 1350, 100413, 188779, 25728, 184919, 169046, 66713, 35274,
    51552, 146555, 170232, 69500, 26671, 214407, 26186, 154742, 33852, 101237, 90059, 42753,
    44004, 3940, 170609, 88189, 121080, 109187, 248696, 130660, 256176, 125975, 125988, 257687,
    180575, 13098, 184083, 14057, 173794, 98837, 183927, 48596, 23839, 262088, 33200]
private theorem eq46 : m42 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 8, 3) (1, 0, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [67955, 22222, 6832, 22381, 65, 6800, 22326, 169378, 16864, 25107, 63911, 72636, 135, 70569,
    144, 28417, 188286, 43923, 6986, 6870, 40509, 193, 22677, 180715, 179031, 17116, 22646, 7157,
    17097, 7052, 7139, 17526, 17320, 34205, 50478, 16916, 18024, 880, 29196, 91534, 28559, 115170,
    28481, 22662, 95943, 28036, 50513, 7754, 44535, 8020, 64006, 91642, 29408, 24163, 200679, 931,
    25754, 183668, 100155, 72443, 107024, 175838, 23225, 71066, 855, 105839, 8296, 1583, 92101,
    18892, 22956, 1319, 7477, 25447, 7257, 206412, 65085, 25728, 8198, 8643, 212343, 92135,
    106669, 60189, 45038, 164264, 1350, 115040, 117667, 2214, 32458, 107217, 46856, 28218, 28234,
    10160, 179522, 35531, 26852, 69661, 100537, 10537, 19510, 118843, 11738, 26970, 176925,
    126929, 7637, 98159, 65963, 18447, 2233, 155835, 176845, 29794, 106744, 96515, 32480, 138456,
    66442, 101176, 32522, 69220, 136654, 92777, 2454, 164623, 92469, 115593, 11338, 118558,
    101245, 170609, 11978, 10390, 11478, 254770, 108575, 108134, 65554, 234484, 121080, 11628,
    12037, 213060, 126980, 125377, 93119, 35233, 109187, 32396, 103320, 237549, 219360, 39358,
    106873, 204245, 72570, 4667, 180575, 265182, 13098, 69850, 98379, 140642, 106105, 13857,
    93655, 195956, 98447, 191025, 13996, 202439, 98837, 155543, 183927, 14246, 106176, 107164,
    78539, 123266, 223147, 62756, 48596, 37347, 15046, 153687, 106246, 252195, 215435, 15377,
    123963, 23839, 262088, 27644, 240760]
private theorem eq47 : m36 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 4, 1) (1, 0, 1) c47 =
  m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [64931, 28373, 24014, 120488, 441, 16956, 118228, 158462, 25192, 120523, 76908, 44786, 225598,
    64981, 18198, 70915, 97844, 91734, 91816, 198276, 44204, 6960, 29486, 50880, 25920, 188779,
    34488, 8185, 2800, 9171, 51759, 106422, 100413, 164040, 519, 162773, 19037, 222635, 35274,
    51552, 19101, 99482, 61665, 96819, 109434, 159604, 30179, 182338, 129031, 148240, 152847,
    107616, 262670, 247909, 110940, 177534, 94741, 37638]
private theorem eq48 : m47 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 8, 3) (1, 0, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 50289, 28373, 22713, 22601, 158462, 29390, 441, 187, 118228, 78596, 25192, 31920, 158913,
    225598, 33644, 91734, 188296, 127453, 44204, 68820, 44996, 28674, 34488, 107952, 17158, 17734,
    50880, 106391, 198276, 51759, 192365, 61665, 10148, 20165, 96819, 80807, 108069, 108083,
    93129, 265228, 259534, 94741]
private theorem eq49 : m47 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 8, 1) (1, 0, 1) c49 =
  m49 := by decide +kernel
private theorem sp49 : fastSparse 18 24 m49 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [32, 167716, 70301, 33529, 59108, 6828, 28373, 65826, 464, 72392, 22713, 33644, 31920, 17642,
    158921, 24014, 187, 50289, 128751, 28674, 91816, 127453, 44712, 17984, 18366, 1704, 265228,
    94741]
private theorem eq50 : m47 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 8, 1) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [6828, 70301, 64941, 59108, 22387, 28373, 22601, 24014, 120488, 108753, 44327, 17077, 16956,
    185, 464, 29150, 33644, 120523, 78596, 225598, 7013, 6960, 441, 29486, 50880, 70915, 227112,
    91816, 1593, 106422, 18803, 44204, 18333, 100413, 519, 188779, 162773, 34510, 2800, 19382,
    159604, 30179, 13002, 129031, 148240, 141229, 246631, 177534, 187528, 5910]
private theorem eq51 : m47 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 8, 3) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [64941, 16864, 6832, 65, 24014, 22326, 169378, 22222, 28373, 50327, 25107, 188286, 120488,
    28417, 135, 70569, 135855, 193, 6870, 16916, 16956, 6960, 167176, 65797, 28054, 22677, 441,
    7157, 17097, 6986, 29150, 225598, 120523, 76908, 158462, 44327, 25369, 7052, 44257, 64981,
    25190, 40878, 50478, 34205, 227112, 16974, 8134, 28559, 18024, 125003, 7733, 25390, 100155,
    91846, 29196, 106614, 22662, 18198, 72443, 18333, 29486, 164040, 27988, 44535, 34488, 73771,
    79764, 519, 28481, 108826, 162773, 34510, 44786, 117573, 65995, 91816, 175838, 23225, 8198,
    1581, 7752, 45038, 34591, 50880, 25920, 188779, 24163, 25728, 105839, 8296, 184919, 45640,
    31985, 7477, 25447, 7257, 100413, 91757, 44712, 28726, 77014, 206420, 2800, 9194, 183668,
    106669, 61665, 197816, 26186, 106422, 3940, 26852, 30179, 82465, 53323, 11736, 26970, 176925,
    50513, 38711, 38560, 164264, 40995, 8643, 25754, 117667, 193604, 81703, 117736, 92133, 35274,
    19681, 146555, 92101, 51759, 107217, 29794, 81066, 32480, 65483, 52681, 26671, 214407, 41450,
    182283, 69220, 9487, 96819, 115593, 118558, 158584, 52978, 101245, 44004, 35868, 39126,
    175899, 170609, 108115, 151245, 11478, 213198, 254770, 228149, 12043, 250772, 106810, 52369,
    66597, 118843, 11690, 29027, 195444, 35247, 71347, 109187, 32396, 130505, 248696, 4404,
    256176, 106873, 204245, 72570, 119702, 257687, 36300, 129031, 13145, 36372, 152604, 152847,
    106924, 262670, 108262, 247137, 245326, 118071, 93655, 103864, 27378, 191025, 197129, 14057,
    239245, 173794, 98837, 122983, 247909, 110940, 228481, 241909, 211580, 106195, 246631, 177534,
    27644]
private theorem eq52 : m36 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 4, 3) (1, 0, 1) c52 =
  m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [6828, 22387, 30875, 68965, 65833, 30933, 43923, 91704, 59848, 34175, 28090, 24563, 95943,
    18217, 28634, 64084, 78770, 9171, 67999, 18032, 17788, 28005, 209249, 105815, 40532, 117560,
    60085, 176621, 51638, 225671, 120909, 19037, 10982, 66995, 90995, 69661, 126926, 113488,
    116168, 130660, 125975, 27175, 36266, 116633, 36982, 202439, 57356, 6596]
private theorem eq53 : m52 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [6800, 17116, 63911, 107136, 43923, 180715, 41040, 112836, 22646, 95943, 44204, 28036, 96005,
    64084, 107024, 176621, 169539, 9171, 179031, 60189, 40532, 1319, 19037, 19101, 155835, 28234,
    115170, 28005, 60085, 9114, 25679, 101176, 46856, 157300, 33852, 109434, 69661, 125377, 39264,
    93119, 130660, 13857, 202439, 106176, 107164, 252199]
private theorem eq54 : m52 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 8, 5) (1, 0, 1) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [59108, 6828, 22601, 22387, 134052, 17116, 107136, 7013, 180715, 464, 17077, 6800, 72636, 91534,
    63911, 22646, 27936, 95943, 28036, 107024, 1593, 185, 144, 60189, 96087, 193469, 170443,
    28234, 44204, 96005, 29217, 17788, 73252, 212343, 9114, 25679, 157300, 3325, 33852, 66548,
    69661, 126926, 18803, 129763, 125377, 86889, 165570, 13857, 36982, 13996, 202439, 177486,
    252195]
private theorem eq55 : m52 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 8, 5) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [59108, 6828, 30875, 22387, 134052, 17116, 464, 180715, 91534, 6800, 63911, 22646, 105815,
    45015, 34175, 30933, 64084, 112836, 1593, 17199, 28634, 17788, 60085, 212343, 170443, 60189,
    40532, 40911, 78770, 73252, 225671, 120909, 9114, 51552, 247739, 155835, 28234, 33852, 66554,
    126926, 116168, 130660, 165570, 13857, 177486]
private theorem eq56 : m52 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 8, 7) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R08.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,4,3) (1,0,1) R08.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,4,1) (1,0,1) R08.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,4,1) (1,0,1) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,4,3) (1,0,1) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,2,-1) (1,0,1) R08.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,2,-1) (1,0,1) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 23 dirs17 dirs23 (4,0,4) (0,1,0) (1,0,1) R08.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 23 dirs17 dirs23 (4,0,4) (0,1,0) (1,0,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo2.R08.PosY
