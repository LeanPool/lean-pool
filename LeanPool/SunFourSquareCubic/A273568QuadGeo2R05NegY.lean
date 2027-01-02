/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R05Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R05.NegY
/-- Packed bitset 0 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask0 : Nat := sunMask% [
  "f99f99f11f11f19d11fffffff11d11f15d11fd9df9fdfd99f3g11/39d11f31d91ff1d1ff31f91g13/11ddf",
  "f11d11ff5f91f15fd1fdddf5g13/15d91fffffff9fdd9ff7ff7fffffff359f1f179f1ff599ff35991g13/9",
  "d991f17991g108/bd9f99151f11f59dd1ffffff9dfb9d155d19dddb9f1df919373b33ffffff5759f155199",
  "11f1f5f371995g13/51991151911b9ff11f5ff55f5fd11ffffff33f9133ffd1ff9f99939f93177ff77g12/",
  "71f999bff99f33ff91g13/3f99g13/7fff33g12/bbfbbb33ff33fbffbbfbfbbb73fb33ffffff73fb3377fb",
  "b33ffbff33fbb3g13/3ffb333fb33f91f99fffffff1bf91fffffff55ffdf37fb3f999f9f9f995f33bb3fff",
  "ffff75dd5f119b1fff99ff31991g13/51991ffffff991f11315f11f19d11g12/115d31ffffff1ff911bbbf",
  "bbffffff5f9911ffffff1f199f3f3bb3g13/11991111911991f751f1f51f59df3ffffff1119513f7f7fd99",
  "bd93bfb73373b7bffffff5319515119d1ffffff1319d1g13/139df9999dbbf1f1f1f1f1fff9f1fffffff1f",
  "1b5f5f5d3fdf999fdffd5f3f3b3fffffff5f191f5f5ddfffffff1f199g15/599f1f591fdd5f55fffffff3f",
  "ff3ffffff11ddf31f5d1fffffff59f991737bb3ffffff737b33555f911fd95f135991g13/1599171591199",
  "ff591f3f5g13/11395f317f59d9bbd919f959b33ffbffffff5f7d5f51fdd9ffffff9bbfd9g18/113959f99",
  "ffb513f13f19d3bg12/d9df9bdd9d9bd9fd9b733f33g13/91d935f5d1fffdddg19/519d13ddff553f7f3ff",
  "dbd99ffffff5d7d55197d11d9b99919f9117bbb33fffffffbbbbb5979919f391f9f3991g13/9bb993b3b37",
  "fd5f55777f77f5dd5dffffff555d55ffffffdddddd7dfd55f7fff7ffffffdfdddddddddd7f7fff5fddg15/",
  "55ddd555d5799df9f9fdfbff9df9fffffff99df9f99df9fd9df9f99ffdg13/dfdfdfffffff9fdfff9bdf9g",
  "14/9df9f99dfff991f15131f11g12/111f11117f91d9ffbb19ff11g12/531ff9511f9f1f1f1f131f91g13/",
  "11ff11f1f159f1f11111f13f99f11ffffff311b11915f19fddddd19f911777f77ffffff531911555dd51f5",
  "f5f131991g13/11b91f19911bf3f33333f33g12/333b33337f37fbbbbb3bfb3f333b33ffffff7b7b37773b",
  "b3ffffff337bg15/bbbbb333b3399ff1f511f31f5dd55ffffff51191113dd11d999993bfb33337b33fffff",
  "f531d515119953f191f131991g13/11f9ff33b339b9ff99b9ff9f9fdf9ffffff9fd9f99dddf9d999f999fb",
  "f9bfbbfbffffffff9ff9d999f99f99ff9b99f9g13/bbbfbddddfd991f31ffffffff9f33ffffff99ffb9115",
  "f33dddfff99ffbf777ff7ffffffff1f31511ff51f1f3f3b1fb1g13/11ff1f91f39fffffff15f11f7dd5fff",
  "ffff515951195d11d9f99999f911bffbbbffffff5f5d55ffffff5f591f935df1g16/b3337b33g108/"]

/-- Packed bitset 1 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask1 : Nat := sunMask% [
  "fffffffbbffff5fd57fffffff11d55ff7f7g10/dddg14/9d57ff1ff5ffffffff9ffdg14/3g14/1f1fff5fd",
  "ddf5g27/dddg13/bfffbff7bf1ff7ffffbdff9g17/7g114/bdg11/5fdg11/bff7ffd7ffffbffffffffbffb",
  "ffffffff7fffff75fbff3fff7f7g20/bffffffffbbff7g12/bfffffff3ff73g12/bffbffffff7g13/7ffbf",
  "bffffff7bg19/bg33/bfffbfffffffbfffbfffbfff7fffbffffff73ff7ffffbfb3ffbfff7fffbg17/bg11/",
  "9g19/dfffdfffffffbbbfffffbddfbbbg11/ddffbbbf9fff9dffffffdg25/dff71fdffddffbffbg13/ddf7",
  "dg10/dfffbffbffffffff9ff3g10/dfff7ffbg14/3ff3ffffff99ff75ffffffffddf3ffffffff597dfffff",
  "ffffbfbbffbg14/737f7b715bffffffff535fd9g15/bg12/7f9f1fdfff9f5fffffffff1bffdfddffffbfff",
  "ffffffbf3b7fffffffff5d5fff5g11/3g17/7g14/7fffffffbfff3g11/37f7f7g14/b7ffbffffff777f777",
  "f7ff7bg10/bg14/7ff3fffffffbff7bg19/b3bffff7g12/bfffbfffbffffffff7f7ffbg11/bbffbg30/dff",
  "ff7ffddg14/dfdg12/dg26/df7d7fffdg27/ddfff5ff7fffffbg10/d7ff5fffff5ffbbfbfffbffffbbfbff",
  "ffffffbffb7f7bffff7bffff7g17/bbfbg13/77ffff5dd5dfffffff55f55g15/dfdf7g18/dffdffffffffd",
  "g135/ddff7ff7ffdg14/55f557d7fdg25/575fff775fffdfdfdg21/7ff7g16/d7fddffdfffffff5dffffdd",
  "fddfffffffffdddg15/dd775dff57fdfdf77dffdg17/7g122/1ff5ffdd57ffffffff3b77ffdd55ffffffbf",
  "fbffbfff7bffffff5ffd577ffff5ff595f5f1fddg14/3g16/b9ffdfbg16/ddddfffbbbfbffffffbfbbfbff",
  "ffffff9ffbf99ffdfffbffdb9ff9g24/9ffff9ffffffff9f73g11/95f5g17/7g11/df737f5fffff5f7ffff",
  "ffdg31/1ffd5f7df5ffffffff1df55fd5ff5fbffffffffddg12/dfff57ffffffff5f5fd35ffdg132/"]

/-- Packed bitset 2 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask2 : Nat := sunMask% [
  "fffffffbg20/77ffff7g10/dddg14/9d57g14/9ffdg29/7g11/7g43/bfffbfffbf3g29/7g114/bg14/dg11",
  "/bfffffd7g13/bffbffffffff7ffffff5fbffbfff7f7g29/bg16/bg11/3g12/bffbg23/bfbffffff7g74/b",
  "fff7fffbffffff73g10/7g40/bg32/bbfffffbdffbbbg11/ddg263/7g11/7g15/dg15/bg19/dg56/3g11/3",
  "ffff7g18/bg18/bg28/7g10/7g21/bbg17/bg76/ddg29/dg67/5g23/5ffffffffbbfbfffbffffbbg10/bff",
  "bfffbg54/7g11/5g42/dg148/7g29/dg25/57fffff7dg32/7g20/dffdg13/ddffdg11/dg19/dfff57fdfff",
  "f7dffdg143/dg16/7g31/5fff5ffffffdffdf5f5fdfddg32/bffdg18/dfddffffbbffffffffbfbbg10/bff",
  "fff9fffffffffdfdffdg24/dffffdg10/77g11/bdg33/73g17/dg31/dffffffff7g11/dg47/dfd7g136/"]

/-- Packed bitset 3 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask3 : Nat := sunMask% [
  "fffffffbg20/77ff7g35/7ff7g104/7bf1fffffffbfff9g133/dg25/bg11/bffffffffbffbg15/5fbffbff",
  "f7f7g29/bg16/bg11/3g22/7g16/bfbffffff7bg77/7fffbffffff73fffffffbfb7ffbg70/bbfffffffffb",
  "bbg23/bg33/dfff1fdffdffffffbg13/dfffdg40/dffffffbg138/bfffffffff7g13/dfddg14/bf7f7g10/",
  "dffff5g174/bg94/dg60/dg33/dfffdffffffffbg14/dfffffdffbffbffffffffbg11/bg53/7fffffff5ff",
  "fffffff7fdg20/7g21/dg174/7f7fdg25/577ffff75fffdfdfdg45/dffdg13/ddffdg31/dfff57fdfff77g",
  "144/1g65/df5fdfffddg32/9g21/dfddg14/bfbffbffffffffbfffff9ffdg36/dffffdffffffffbf73g11/",
  "bg53/dg31/dffffffff5g11/ddff7ff7g38/dfdfd7fffdg132/"]

/-- Packed bitset 4 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask4 : Nat := sunMask% [
  "fffffffbbffff7ff77fffffff73f77ff7f7g27/bfffff3ff7ffffffffbg17/3g14/3g55/bfffbff7bf1fff",
  "ffffbdff9g17/7g222/bg24/7ff73g22/7g16/bfbffffff7bg65/bfffbfffffff7fffbffffff73ffffffff",
  "fbfffffff7g21/bg11/9g23/dfffffffbbbfffffffffbbbg57/dfff1fdffdffffffbg13/dff7dg29/3g17/",
  "bg17/3ffffff9bfff7ffffffffdff3g21/bfbg18/737ffbf3fbg29/bg14/bfffffffdf5fffffffff5fffdf",
  "ddg14/bf7f7g15/7g11/7g17/7g143/bg53/bg33/dfffffffdg15/dg49/dg27/ddfffdff7fffffbg14/dff",
  "fffdffbffbffffffffbg11/bffbff7g11/7g17/bffbg19/5ff5dfffffff7ff55g19/7g21/dg144/ddg23/7",
  "5fd7fd7fdg25/577ffff75g29/7g22/ddffdfffffff7fffffddffdg29/7g12/77dffdg17/7g122/1fffffd",
  "f77ffffffff3ff7ffff7g17/7g12/7fffff5ffffffff1ffdg14/3g16/b9ffffbg16/ddddfffbbfffffffff",
  "bfbffbffffffffbffbf99g10/bdff9g24/9ffff9ffffffffdf77g11/bg32/dff3g17/dg31/5ffffffffdff",
  "ffffff7ffdffdg46/d7g136/"]

/-- Packed bitset 5 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask5 : Nat := sunMask% [
  "fffffffb3ffff7fd57fffffff13f51fd7dd5fdfdfffdfdd9g13/7bdf3ff3fdffffffff33ff5g13/33g13/d",
  "9f1fffffdddfdg25/9fdd9g13/bfffbf17bfffffffffbdfd9g253/7ff7bfffffff3ff73fffffffbfbfb3bf",
  "b7777ff7g14/3fbffffffff33fff3g13/3fbg14/7g18/bfffbfffffffbfffbfbfffb7bfffbffffff7bff7b",
  "g12/bbfffbg13/bg11/dfff9g19/55ffdff7ff7f9dbfbf9fbd5f37bfbffffffff5fd7f37bfffffffff75ff",
  "5g13/77bg14/31ffdffbbff3g12/ddddfdffffff5ffdd7bbbffbffffff5f9d53g12/7f7ff3g13/3fbf3fff",
  "fff99fff59f9fdff59df3g18/ddfbfbg18/531d5371fbg27/b3bg12/5fffffffff9f7fffffffff1f5fdf5d",
  "ffdffdfffffd5f3f3b7fffffff7f3f7f7f5fdfffffff3f3g17/7g117/bbff7bbfbg16/3bf7g13/3bfffbbf",
  "bffbffffff7fff7f73g10/bbbffbg25/dffff55bfdff5ddg14/dddfdfffffffddfddf773f7g17/dfffffff",
  "ffdfdg25/ddfffd3f7g17/7fffff7dfdd9bdfb1ffdf97bbffbfffffffbbffb797fffffffff9f3ff9g13/bb",
  "ffbfffffffdffddg19/5ff5dffffffdffdff7ffd75f7g20/dg26/7g118/99ffdfbfffdg14/11f55ff7fffd",
  "9fffbg18/571ffb771fdg26/77ff7ffffffdfffdfdddfdffddg10/7ffffdddfdffffffffdffdf77g10/7fd",
  "ddg13/57dfdg140/51ffff5dd77fffffff13ff1dfdd7fd9b9ffbbfb73bb7b7bffffffd31df3f11bfffffff",
  "f931ff1g13/33fffffffff9bfff99b9ffff9fdf9g11/9dddfffdf99fbbbfffbbfbffbg14/9bfffffffffbb",
  "ff9g13/bbbfbffffff99g23/9ffffdddfffdddfff99g18/1fff7f5fffffffff3b9g16/bbg16/1ffdff7ffd",
  "ffffffff1ffdffdffdfd9ffdf99ffdfbg11/5fffdg13/93g136/"]

/-- Packed bitset 6 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask6 : Nat := sunMask% [
  "fffffffb3ffff7ff77fffffff33f7fff7g29/bfffff3g10/bbg17/3g14/bf1g53/bfffff17bg279/3ff73g",
  "19/7ff7g16/bffffffff3bg19/bg33/bfffbfffffffbfffbg11/bffffff7bg51/9g19/dfffdfffffffbfbf",
  "ffffffffbfbg15/bfbg13/dg31/dffdfffbffbg13/ddffdg14/bffbffffffff9g20/bg17/3ffffff9ffff5",
  "ffffffffdffbg21/bg20/777fff73fbg29/bg22/df7fffffffff5fffdfddg14/bf7b7fffffffff7fffff7g",
  "11/7g17/7g118/bg23/bbf7g38/bg12/bg41/dg17/dg47/dg27/ddfffdbg28/dffbffbffffffffbg11/bff",
  "f7f7fffffffffdf7g17/bffbg31/5ff5dg186/99ffffbfffdg14/55fd7ff7g27/573fff771g29/7g19/dff",
  "ddg10/7fffffddfdg25/7g17/77dg143/3fffffdf77ffffffff3ff7fffd7g15/7f7fffffffdffdg16/1ffd",
  "g14/3g16/b9ffff9fffbg12/dddfffffbbffffffffbfbffbg14/9g14/9g17/bffffff99g23/9ffffdddg29",
  "/5fff7f5g11/9g34/1ffdfffffdffffffff1ffdffdffdffbg10/bg11/7g17/93g136/"]

/-- Packed bitset 7 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask7 : Nat := sunMask% [
  "ffffff333fff777f773f3ff3b33f73777f7f77fffbg18/bfbffb333f73ffffff733f73777f77bbfffbb7ff",
  "f3ffffff91fbf9555dfdffffff1f397991195d555d5dg25/bbffbb33bfbffffff999fd9555d7f11d95b37f",
  "bfbg114/d1f9ff5139df513f5f5f395fd9bbdff57d5f73bbffffffff51397fffffff593d7f737b7fffffff",
  "557f5f557d5f51b95f77fbffffffffd1fbff111bd9711f511f1b51b33f7355ff55f3bffbffffff115b71ff",
  "ffff555f77333b73ffffff191f53555f55119b5137fbf3ffffffb3fbff33fbff73ff7b3ffb7bb3fb7bf7ff",
  "7f73fffbffffff33fbfbffffff33ff7bfbfbfbffffff33ffff77ffff33fffbf7fbfbffffff91fbf9f5ffdf",
  "ffffff5f1f71911b51557f5773bbffffffff111b71ffffff171f73337b73ffffff555fd5555f5d119b5b37",
  "fbf3fffffff1fbf1fdffddfb3f73ff1b5ff1fb51f55f55f3bbfbfffffff11b75fffffff99ff3f33bffffff",
  "fff11f51f55ff5f19b5ff7fbf3ffffff9bf9f3ffffff535f535f595b93d95bffffff77fbfbg18/535d7333",
  "fb73g12/775d571fd957bffbfbffffff91fbf191f9d1d9ff519ff95991f951ddfdfdf3fffbffffff95fb71",
  "ffffffb3fd73f7ff77ffffffbfff73ffff77d1f951b7fff3ffffff91f9f111fff151fff91ff951bffb7357",
  "fd557ffbfbffffff51f9f1ffffff11fd7333fb73ffffff11ff5155fdf531f95337fbf3ffffff91fbf11119",
  "d1511fd11f1951f11951555d5573bbfbffffff9999f9ffffff191f733b3b77ffffff9d9fd9d55d55159959",
  "37fbf3g12/1999f1591f713f1979991df15d5d75fbbbffffffff191ff1g12/3b3b73ffffff391ff15f5df5",
  "99b9f9g12/91fff9333fffdf1ff91f1ff9959ff9fffffd73bffbffffff111ffbffffff1f1ffb337ffbffff",
  "ff515ff9f55ffdf19ff9bffffbffffff91f9f11139d155ff55ffffff913b51ffffff73bbfbffffff1f3971",
  "ffffff3b3f7333bb73fffffff9bffdffffff31f95337fbf3fffffffff9f99f99ddd99fd9bffffb9b9bd9dd",
  "ddddfbbbfbfffffffdddfdffffff999dfbbbbbfbffffff999fd9dfdddd9999f9fffbfbffffff91f9f3b119",
  "d351ffd3ff19f3d55dd7757ddf77bbffffffff1119f3ffffff513dfb333bf3ffffff3f1fd3555dd71199d3",
  "37fffbffffffddfdf55ffdd5dddffddfddddf77f7f555d5577g22/555d77777f77ffffff575f55dddddd75",
  "dd5577fff7g120/df5df5f91f739ff9719919f1dd5d75fffffbffffffff7f77ffffff99fd73g13/91f71dd",
  "dd75f99971bffbf3ffffff9bf9f11919f1d99ffb9f19f599f9ff5dddf57bbbffffffff1b1ff1ffffff3b3f",
  "f33b3bf3g12/5d5df51999f13ffbf3ffffff99fff9111ff1531f711f1f71f11f71dddfff73bffbffffff99",
  "9ff9ffffff115f733f3f73ffffff9f1f71dd5f7557df75fffffbffffff9ffffd11ffd55f1f573f1f57911f",
  "55f55f55fbbfffffffff999ffdffffff111f77333f77ffffff111f755f5f55g18/b3fbf799f9dff1ff571f",
  "f95799f9df57fd5773fbffffffff1ff977ffffff19fd7f33fb77ffffff11ff5755fdf7fffb7737fbf7ffff",
  "ff"]

/-- Packed bitset 8 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask8 : Nat := sunMask% [
  "fffffff33ffff7ff77g13/77f7g27/bfffff3f7ffffffff33f77f7ff7g24/df5fdg20/555dddg25/bffffb",
  "37bffffffff9bdfd9f5fd7f55dd7ffffbfbg229/3fffbf7ff77g16/77fbfffbfffffff7ff7g14/3fb7ffff",
  "ffffbff73fffffff7ff77fffbf3fffffff3fffffbfbffffff7bg19/bfffbffffff77fbfbffffff73ffffff",
  "fbfffffffff3g11/7fffffffbfffffffff1fff9g25/77f77fbbg10/1fbf9ffffffff5ffff77b7ffffffff7",
  "5fd5ffff5dfffffffffbf3g13/dffddfbff73g13/5df7dffbffbfffffffdfffdfffffff99g16/b9fd9f5ff",
  "fdf5dffffffbf3ffffff9ffff3fffffffbffdbg42/535dff33fbg15/7fd5f5fddf7g17/b9ff9dbffffdbg1",
  "2/dg10/bffffffbffbfbfffffffffdg14/bffffbffffffdffddg13/91fff99ffffbf3g16/57ff5ffffffbf",
  "fffff51fff9ffffff71ffff3fff7fffffff9fff5df5fffd7dff5ffffffbffffffb7fff3bbbbfbfffff3g12",
  "/77fff7g12/bffffbffffff7fbfffbbff7fffffffbfbffff7g29/99df9fbfff1g13/d5f7dffbg10/9fff9g",
  "13/b3f7fffffffffdff5fffdfffdfdfdg12/d5fffdbbbffffffff9g19/bbffbffffff73fffbffffffdf9ff",
  "f337fffffffff575ff9fffffdg11/bg12/d57fddf7ff55g30/dfff7dffffff7fffff77ff7g12/dffffff75",
  "fd57fffff7g114/99ffffb51fdbg18/777g15/11fffbffffff513fff333g16/5ffdfd5dfd7g12/dffff5g1",
  "1/dg12/d7dfd5g26/ddff7g11/57dfddfffdddf7ddd5fffff7g120/df7dfdfbff77g12/dd5d75g16/7ffff",
  "fffd9fdg15/b1f71fffffffddd75g12/9bfff9bb19f9fbfffbg13/ddffffbbfffffffff3bfffbg12/3b3bg",
  "15/dfffd5ddffdfffbfbffffff9ffff9999ffdf3ff73g12/dddffffbbffbffffff99fff9ffffff5f5g15/9",
  "f1f75fffffd57dffdfffffbffffff9ffffff3ffddffff5g14/55f55fbbfffffffffddfffdffffff7f7g15/",
  "131f75ffff5g19/bbffffb9f9dff3ff7g13/d7fdg14/1ffb7fffffff59fdfff3fb7fffffff33ff7ff5fdg1",
  "1/bffffffff"]

/-- Packed bitset 9 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask9 : Nat := sunMask% [
  "g62/bfffffbg10/bbg88/bffffb37bffffffff9bdfd9g15/bfbg347/bg19/bfffbffffff77fffbffffff73",
  "g17/3g65/bg11/1fff9ffffffff7fffff7bfffffffff75ff7g15/bfbg13/dffdffbfff7g31/dg49/bf7g22",
  "/dbg42/777g51/9ff9dg67/bg143/bbbbg43/bg12/bbg10/bfbg36/dg39/9fff9g13/bff7fffffffffdff5",
  "g41/9g19/bbffbffffff7bfffbffffffffbfffbb7fffffffffdffff9g17/bg54/dfff7dg12/77g154/bfff",
  "dg49/773fff333g117/57dfdg149/77g34/7ffffffffbg17/b5f71g30/bb1dfffbfffbg20/bg14/bg12/3f",
  "3g32/bg59/dffffff7f7g19/75g17/bg13/3g29/bg10/dg11/7g17/93fff7g30/b9f9dffbff7g31/5fff7f",
  "ffffff7bfffffbfbffffffff7fff7g25/"]

/-- Packed bitset 10 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask10 : Nat := sunMask% [
  "fffffffb3ffff7ff77g14/7f7g27/bfffff3g10/33f77g91/37bfffffffffbdff9g15/bfbg235/7ff77g16",
  "/77g16/7g14/3fbfffffffffbff7g16/bfbg22/7bg19/bfffbfffffff7g10/73g17/3g33/9g31/bbg10/bf",
  "bfbg61/dffdffffff3g13/dff7dfffffbg41/bg17/3ffffff9g16/bg42/535dff33fbg44/9fffdg19/dg17",
  "/bffbg26/bg29/9ffff9g24/5fff7g14/7fffbffffff77ffffbg11/9fff7g18/bg86/bg44/9g14/dffdffb",
  "g14/bg26/dff5g24/ddfffdbbg29/bbffbfffffffbg12/bfff3f7g11/7g20/bg222/99ffffbfffdg19/7f7",
  "g27/573fff333g69/dfdfdg43/77g142/df7fffffff77g12/dffd75g16/7g27/1f75g24/9bfff9fb9ffffb",
  "g17/ddffffbg10/bffffbg12/bbbg32/bffffff9ffff9g10/77g44/5g15/bf9f75g31/7g23/dg46/77fff7",
  "g24/bbfffffbfffff3ff7g35/7ffffffffbfffff3g10/7fff7g25/"]

/-- Packed bitset 11 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask11 : Nat := sunMask% [
  "fffffffbg71/bg95/bg11/bdff9ffff7fffff7g245/77g34/7g14/bg11/bff7ffffffff7fff7g19/bfffff",
  "fff7bg19/bfffbg18/73g29/7g53/bbg10/bfbfbg34/ddg35/3g23/bg41/bfdfffdg78/535dg23/d5g25/b",
  "fffffffffdg140/bg11/9g20/dffdg39/7g60/bfbg44/bg31/bg17/b3g11/dff5g30/bbbg28/bbffbfffff",
  "ffbg10/dfbg26/dg283/7g10/557fff333g19/dffffff7g90/77fffffffdddf7fff7g200/dffdg11/7g19/",
  "bbg28/bbg14/bg12/bbbg16/dfffdg34/7g45/dg15/dfdf75fffffdf7g23/7g71/7fff7g30/bbffffffff7",
  "g34/b7ffffffffbfffff3g10/33ff7g25/"]

/-- Packed bitset 12 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask12 : Nat := sunMask% [
  "g174/b3g10/9bdfd9ffff7fdfddg237/3ffffffff77g19/bfffbfffffff7ff7g14/3ff7ffffffffbfffbff",
  "fffff7fff7fffff7g22/7bg19/bfffbg18/73g17/bg11/7g53/bg24/7fffff7g19/5dg34/77g31/dg29/bf",
  "ffffdg38/dbg42/777g24/d5f5fddf7g18/bffbg31/bfffffffffbfbg29/bffffffdffddg62/dg32/dffdf",
  "ffffdffdg19/bfbbfffffffbg44/bg15/bg78/9fffdg13/b3f7fffffffffdffdfffdfffffdg20/bbbfffff",
  "fff9g19/bbffbffffff73fffbffffffffbg20/bg248/7g39/5ffffbffffff773fff373g16/dffdfdddfd7g",
  "99/ddfffdddg200/bdff9ffffffffddfdg19/bbg28/bbg14/bg12/bbbg16/dfffdfddffdg28/77g31/dfff",
  "dg24/dffffdfffffd77g23/7g45/dg60/bbfbffffff7g31/5ffb7fffffff7bfffffbg10/bbfffffdfdg20/"]

/-- Packed bitset 13 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask13 : Nat := sunMask% [
  "ffffffbb7g21/7f7f7g31/3f7ff7fffffff37f77ffff77bg20/bg30/7g34/bfbfffffffbdff9ffff7fffff",
  "7g122/9g29/dfd7ffffbfffffffffbfbffffffff7bffff73fbffffffff77ff7ffdfd7g20/bg46/bffb7g13",
  "/3fbbf3ffffff7bbf7fffffffffbf73g18/bbg29/bfffbfffffff7g10/73fffffbfbfbg23/bg17/9fdg29/",
  "bbbfffffffffbbbfbg34/ddffbffbg13/dfff1fdffdg20/dfffdg47/3fdfff5g19/bf9fbg33/bfbg18/535",
  "dff3bfbg17/d57bfff7g13/b9fbff91ffdg19/ddfdg14/b7ff7ffffffff3fdg30/7g126/7g26/7g17/bg11",
  "/7ffffffff7ffffffffbfffffff77g53/dffbg14/bg14/3ff3ffffffff9ff1ffffffffbffbg12/ddfffdbb",
  "bg26/dfbbffbfffffffbbfffffffff5f9fff3g13/dffffffffdg234/ddg28/7d7fdg25/577ffff77ff7g16",
  "/dg25/dg23/dfdffdg24/dfffff7ffff7ffffff77fffffffffdfffff7g126/df5g21/dfff75g14/7f7g27/",
  "1f75fffff7ffff7g13/9ffdf9ff9g21/dfddg14/bfbffbffffffffbfffbfbffbg15/dfdffbg15/ddfffdg5",
  "6/dg15/df5f75fdfffdg25/7g23/d5f75g43/77ff7ffff75g126/"]

/-- Packed bitset 14 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask14 : Nat := sunMask% [
  "fffffffbg24/7f7g33/7ff7fffffffbg97/bfbfffffffbdff9g241/bg50/7g13/3ffbfbffffff7bff7g62/",
  "bfffbfffffff7g10/73fffffffbg43/9g31/bbbfffffffffbbbg57/dfff1fdffdg20/dfffdg47/bg63/bfb",
  "g18/737fff3bfbg38/bfffff9fffdg19/dg17/bfff7g10/dg184/7g17/bg11/7g17/bg95/7ff7ffffffffd",
  "g27/ddfffdbbg29/bbffbfffffffbbg11/bfff3g257/ddg28/7d7fdg25/577ffff77g45/dg23/dfdffdg42",
  "/77g144/7g21/dfff75g14/7f7g27/1f75g32/9g21/dfddg14/bfbffbffffffffbfffbfbg39/ddfffdg56/",
  "dg17/dffdg31/7g23/d5f75g43/77ff7g132/"]

/-- Packed bitset 15 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask15 : Nat := sunMask% [
  "ffffffbbg22/7f7g35/7g42/bg65/bfbfffffffbfffbg133/dg37/bg11/bg15/7fbffffffff77g76/bffb7",
  "g16/bfbffffff7fff7g62/bg11/7g10/73fffffffbfbg73/bbbfffffffffbbbg57/dfffbfdg23/dg51/3g1",
  "38/bg23/dffdg14/bg14/dg368/ddffffbg30/bbffbfffffffbbg11/bg262/dg28/7d7fdg25/577ffff77g",
  "71/dg38/7ffffff77g144/5g21/dffff7g80/9g21/dfddg14/bfbffbffffffffbfffffbg39/ddg137/d5ff",
  "7g43/7fff7g132/"]

/-- Packed bitset 16 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask16 : Nat := sunMask% [
  "fffffffbg71/bff77g93/bfffffffffbg14/7g160/bfffffffffbfbffffffff7bffff73fbffffffff77fff",
  "ffdff7g71/7g16/bffffffff7fff7g11/77g18/bbg29/bg11/7g10/73fffffbfbg45/dg29/bbbfffffffff",
  "bbbg36/dg26/dg23/dg51/bfdg136/99ffdg19/ddg29/3fdg202/bg20/7g107/7g42/bbbg28/bbffbfffff",
  "ffbbg11/bg291/7g29/57fffff7g70/dfdg33/7ffff7ffffff77g15/7g150/dffff7g80/dg23/ddg14/bff",
  "ffbg12/bg20/dg82/dg15/dffffffdg53/ddff7g43/7fff7fffff7g126/"]

/-- Packed bitset 17 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask17 : Nat := sunMask% [
  "fffffffbg63/7fffffffbff77ffff77g87/bfbfffffffbdff9ffff7fffff7g281/7g15/bbffffffff7bbf7",
  "fffffffffbf73g19/bg29/bfffbfffffff7g10/73g33/bg19/dg29/bbg10/bbbfbg34/ddg25/dg75/bfdff",
  "fdg59/bg18/5b5dg23/d57bfff7g19/9fffdg276/7ffffffffbg65/bg29/3ffbffffffffdff5g30/bbbg28",
  "/bbffbfffffffbbfffffffffdfbg26/dg294/577ffff77ff7g16/dg97/77fffffffffdfffff7g128/7g41/",
  "7g29/dffdg32/9g39/bfbffbffffffffbfffbfbg20/dffbg77/dg15/dfdf75fdfffdg97/7fff7fffff7g12",
  "6/"]

/-- Packed bitset 18 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask18 : Nat := sunMask% [
  "g71/7fffffffbff77ffff77fbg83/bfbfbfffffffbfff9ffff7g253/7g18/7g11/7ff7g14/bbbffffffff7",
  "fff7ffffffff3bf77g30/7g17/7bfffbg18/33fffffbfbg21/3fffbg35/dg13/bg12/bbfbg34/ddffbffbg",
  "49/bg29/3g11/bffd9fdfffdg59/bg18/5bdg25/57bfff7g31/dfffdg38/bg29/bg142/5fdffdg44/bbf7f",
  "fffff9fffddg73/bbff7g13/bbbf3fffffffbfff9g47/dg12/7bfffbffffffbbbfffffffff9fbg26/dg270",
  "/77g10/b7bff3ffffff55fffff3bg19/dfbbbff3g30/dfdfddg13/7g23/7g16/77fff7fffffdf7fff7g173",
  "/7g25/bfffdg11/7g30/dfdffdg24/bfbffbffffffbfbfffffbg18/dfdffbffbg35/dg12/77g24/dg15/df",
  "ff75fffffdf7ff77g30/7g60/7fff7fffff7g126/"]

/-- Packed bitset 19 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask19 : Nat := sunMask% [
  "g79/bfffffffff7g87/bfffffffffbfff9g258/7g18/7g29/bbbg22/bg33/7g17/7bfffbg18/33g33/bg35",
  "/dg13/bg50/ddg55/bg29/3g11/bfffffdfffdg78/5bdg25/d7bg35/dfffdg38/bg222/bg107/bbg13/9g4",
  "7/dg36/dfbg26/dg270/77g22/55fffff3bg19/dg318/dg42/dfdffdg36/bfbfffffbg20/dffbg38/dg38/",
  "dg15/dffffdfffffdg36/7g70/7g126/"]

/-- Packed bitset 20 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask20 : Nat := sunMask% [
  "g79/bff77ffff77g97/bffffffff7g272/7g40/7fff7fffffffffbf7g49/7g23/73g33/bg49/bg50/dfffb",
  "g100/dg82/7bg26/77ffff7g74/bg345/bg61/bfffbg18/dfbg297/77g22/55g26/dg80/7g16/77g15/7g3",
  "15/dfffffffbg90/dfff77g10/7g92/7fff7fffff7g126/"]

/-- Packed bitset 21 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask21 : Nat := sunMask% [
  "g79/bg107/bg281/7g54/bg33/7g17/7bg22/33g33/bg49/bg50/dfffbg183/7bg107/bg430/dg299/77g2",
  "2/55g26/dfbfbg76/7g280/dfdg41/bg24/dffffbffbg90/dg47/7g197/"]

/-- Packed bitset 22 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask22 : Nat := sunMask% [
  "g79/bg11/bg95/bfff9g277/7g54/bg33/7g17/7bfffbg18/33g29/3fffbg49/bg50/dfffbffbg180/7bg2",
  "8/bg35/dfffdg38/bg172/7g220/dg36/dg28/dg270/77g22/55fffff7g20/dg56/7g23/7g29/7g207/dg4",
  "2/dfdg39/bg28/dfffffbg90/dffffdfffffdg36/7g197/"]

/-- Packed bitset 23 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask23 : Nat := sunMask% [
  "g126/1f3g46/7g10/9b9fd95fffff17dg248/7ff1ff1g13/3bffbfffffff77g28/99ffbfdfff7f19ff9g24",
  "/7ffffb3g17/73fffbg18/33g28/b3fffbg35/9g13/bbg11/bbfbffffffffbg25/ddg138/7ffff3df5bfbg",
  "36/535dg23/dd71fdfdg30/b9ffbd9g17/bg18/bg22/bffffffdff9dg62/bg11/9g17/9ffdffdfffff9ffd",
  "g25/7ffff35fffd5g14/bffbg18/9fffffff7fffffffff9fffddfffff79fbbd9g32/1ff9g25/b3g17/7g10",
  "/b9ff9fffffff9f9g31/b5ffffdg24/733ffbffffffdf9g17/dffffffffdf1dg267/77bfffffffff7f3ffb",
  "ffffff557fff777fffffffffbf9fff5dffdf5ddfdg49/77g46/dffddff7fdg201/9dff9ffffffffddfdg32",
  "/9ffdg13/bbg11/bffbffffffbbbg21/ddfffdfb9df9g72/ddg16/dffffddffffdg36/7ffff7g42/777g20",
  "/7g35/7ffffdg13/73g10/7ffbffffffff19fdff77g10/bbffff5dfdf7g18/"]

/-- Packed bitset 24 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask24 : Nat := sunMask% [
  "g126/1g48/7g10/9bdff9ffffff57dg248/7ff3ff7g13/bbg40/bbg10/7g33/b3g18/bfffbg18/33g29/7g",
  "53/bbg49/ddg143/bff7g39/7b7g27/7g39/dg18/bg41/bfffffffffddg62/bg11/9g23/dg39/35fffd5g3",
  "6/9g67/3g28/bg18/7g11/dg12/dg31/b5ffffdg24/73fffbffffffdf9g309/7ffffbffffff557fff777g1",
  "6/dffdfdddfdg101/dff7fdg201/bdff9ffffffffddfdg32/9ffdg13/bbg14/bg31/dfffdffdffdg72/ddg",
  "16/dg10/dg36/7ffff7g42/777g61/dg14/bg10/7g11/19fdg14/bbfffffdfdg20/"]

/-- Packed bitset 25 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask25 : Nat := sunMask% [
  "g128/7g58/bdfd9g257/7g61/bbg10/3bffbg29/b7g18/bfffbg18/33g29/3fffbg35/dg13/bg13/bfbg34",
  "/ddg144/df5g39/5b5dg23/ddfbg34/bdfffdg18/bg41/bfffffffffbg139/77g49/7fffffffffbg49/7g2",
  "8/bg18/7g11/dffdfffffffbfbg37/dg25/bg10/dfbg17/dffffffffdg294/557fff777g19/dg106/ddff7",
  "g203/bdffdg44/dffdg29/bg35/dffbg93/dffffdfffffdg36/7g111/dg14/bg13/bfffffffff9fdff77g1",
  "0/bbfffffdfdg20/"]

/-- Packed bitset 26 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask26 : Nat := sunMask% [
  "g187/bdff9g319/bg11/bg33/b3g17/73fffbg18/33g29/3g39/9g13/bg50/ddg216/bg34/b9fffd9g17/b",
  "g41/bfffffffffbg140/5fffddg104/dff9g56/dffdfffffffffbg37/dg36/dg28/dfbg268/77g22/55fff",
  "f77g20/dg55/77g53/7g203/bdffdg44/dffdg36/bg28/dg96/dffffdfffffdg36/7g47/77g62/dg13/7bg",
  "23/9ffff7g11/bbfffffdg22/"]

/-- Packed bitset 27 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask27 : Nat := sunMask% [
  "g187/bdff9ffffffffdg268/bg41/9dffffdfffffddg32/bg19/bfffbg19/bg135/dg146/7g40/b7g67/dg",
  "287/dg33/5g59/dg12/dg31/bfffffdg29/bg37/ddg292/d7g22/dg115/dg201/9dff9g44/dffdg13/bg15",
  "/bg31/dfffdffddg75/dg27/dg163/bg23/bg17/bg28/"]

/-- Packed bitset 28 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask28 : Nat := sunMask% [
  "ffffff8f8cffcffcf88f8ff88f9afc8f98ffbf88fa9f99f9cff9ff8f88faefbafbafbffa9f99ff8f98f88f",
  "ccf9efeeffaf8ffa8feaffffffff2a2a220a0c200f8fc40a0a800b0800ae888bffffff6af900caf8022baa",
  "22aa2af29f19ff9b19110a8c084e4dc42e8a82g12/0841021f09034f4f660a032288b9aaaca98a99b99b48",
  "f503a8190f2a23262b633fff131f889b8b0b050e4c45c6a80f02g12/6ff22f6ffbff6fff2ffff22f6ff62f",
  "efffbffff33f6ff32f6ffa2f6ff2ff6ffa2ffff37feff66f6fff2f6ff6ef7ff22ffff6fffffffffa0420f8",
  "0c00ff0f00fffffffa2222f8888af99151f8ff00ff0802faff22fa2322ff999ff81f00f844fafc44f4fa42",
  "02f8020fffffff4911000f19000fff0009334f4f1100b9bdaaf9999959f113091d032b3f622b33229f111f",
  "091104ffffffcd55c4a9130a3bf33g13/2a2a224f1f0f3913512f2222a88a8a1d939148f3000f0af2aa22a",
  "22a22229f1f3f0812060f0e08ffffff28030a1b1f1fffffff6c4446280f062f0f26280206a80407a8988f3",
  "991176cf10628080f2aa22e2a2326bf111f2810066c040eff44c66f2286a88a8fffffff3f7333fbfbbb3f7",
  "ff3bbfbbb3b7333bbfbbbg12/3b7b333b7333ffffffbf733f7f77ffff777f7f77f73b7333bbfbbfffffff8",
  "f8888ffffff8f9f988f8a8f8f8888af888a9fb9fdeffbfa8f8faaaffaaaeffeee9f99df8f98889fbf99cfc",
  "eccaf8a9a8f8a8fffffffff3f3ff91ff5ff3f33ff1f19f91ff3f99f9bf99f35f9ff1fff1f13fb3f3bfbff7",
  "3ff1f5ff93f11f91f19fd5fdff91f13f91f3fffffff08100f18080f0f0f1f280a0f28000fbf9b9ff9911f4",
  "cf10f08084faaaaffaaaaafbf113f88300f0814ff4cc6cfff020f8c038ffffffff80401ff888fff0f0ff80",
  "201fa0201fccccff9b111f8ff81fc4e47fffffffa3623ff551ff81803ff44fdffcccdf8f303f9131ffffff",
  "ffaaafa9919510f0f4008024fffffffa888ca39915159f551ffffff6f22e2fa26629f11df59f1714c444f4",
  "c46e428024208024fffffff0842020888021f1f130802020f8002af888a1991134cf1026f4c4faaaaaa3a2",
  "f229f311f88900288fc8f4cf4c628060209020g127/8f8f891d17552e2622ac8c8a1d95114ff588ffffff2",
  "e2e2f2e2622ff773ffc9f880c04994ccfc46c46fe0f060g13/0818ff0f9f8ffc56cf98988faabaaf39911f",
  "48f12f0818ffffffff2fb2ffdf5f5ff9111f0a141f5d55df28124f08f24fffffffa8ff0ca80f00af2f22b9",
  "9f11ec4f46e88f8ab99f11g12/aaaf22aa2fa3ffdfdfa91f20b80f0aec4fccffffffa80f0g13/aabbfa8fb",
  "f88989bca889988ffffffb99b99cffdccdddddfaabbaaaabbaa9f999f98d9888f9d88ccddcca8db9ag13/b",
  "1551880c40ff0f40080640880640a88ccf999df96aff622a2e62ffffff2a66629f155ff81540180c4d6c4c",
  "f428064ff8064fffffff0ff00019f9112fff2208f20008f800a8f98b59f191f8f18008f8062af22fffffff",
  "9ff91f19f1130af5f86cf4c42cf20248fa2ffffffff801010b09002fff220f0f0008011fa889aa9d9f99fa",
  "f988fe2b222f23222e23229f119f88110008850affffff2a23222a232fffffff184004f808041f0f04ffff",
  "ff380044baaaaf199915ffffff3908063b222fbaaaaedf111f181f0c1f15fcffffff38020618820f"]

/-- Packed bitset 29 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask29 : Nat := sunMask% [
  "ffffff8f88ff8ff8f88f8ff88f9af88f98ffbf88fa9f99f9cff9ff8f88faafbafbafbffa9f99ff8f98f88f",
  "8cf9efeeffaf8ffa8f8affffffff2a2a220a08200f0f000a0a000b0800aa888bffffff4af9000af8022b2a",
  "222a2af29f19ff1b19110a0c084e4dc42a0a02g12/0801021f09034f4f660803228899aaa8898a99999b48",
  "f10308190f2a23222b233fff131f889b8b09050a4c45c6280f02g12/6ff22f6ffbff6fff2ffff22f6ff22f",
  "efffbffff33f6ff32f6ffa2f6ff2ff6ff22ffff33f6ff66f6fff2f6ff6ef7ff22ffff2fffffffff80020f8",
  "0800ff0f00fffffffa2222f8888af99111f8ff00ff0802faff22fa2322ff999ff81f00f804fafc44f4f802",
  "02f8020fffffff0911000f19000fff0009130f0f1100b999aaf9999959f1130919032b3f222b33229f111f",
  "091100ffffff4d55c42913023bf33g13/2a2a220f1f0f1913112f2222a88a8a19931148f3000f0af22a222",
  "22a22229f1f3f0812020f0608ffffff280302191f1fffffff6c4446280f062f0f26280206280007a8988f3",
  "9911768f10628080f2a22262a2326bf111f28100628040eff44c62f0206a88a8fffffff3f7333bbfbbb3f7",
  "ff3bbfbbb3b7333bbfbbbg12/3b7b333b7333ffffffbf733f7f777fff777f7f77f73b7333bbfbbfffffff8",
  "f8888ffffff8f9f988f8a8f8f8888af888a9f99f9effbfa8f8faaaffaaaeffeee9f999f8f98889f9f99cfc",
  "eccaf8a9a8f8a8fffffffff3f3ff91ff1ff3f33ff1f11f91ff3f99f9bf99f31f9ff1fff1f13fb3f33fbff3",
  "3ff1f1ff91f11f91f19fd5fdff91f13f91f3fffffff08100f18080f0f0f1f08020f08000fbf9b9ff9911f4",
  "8f10f08080faaaaffaaaaaf9f113f08100f0814ff4c46cfff020f08030ffffffff80001ff888fff0f0ff80",
  "201f80201fccccff99111f8ff01fc4e47fffffffa3223ff111ff81003ff44fdffcccdf8f303f9131ffffff",
  "ffaaafa1919510f0f4008024fffffffa888ca19915159f151ffffff2f2262fa22629f115f19f1714c444f4",
  "c46e428024208024fffffff0802020808021f1f130802020f0002af888a19911348f1024f4c4faaaaaa3a2",
  "f229f111f08100288fc8f4cf4c628020209020g127/8f8f891d17112e2622ac8c8a1d95114ff500ffffff2",
  "e262f2e2622ff373ffc9f880c04194c4fc46c46f60f060g13/0818ff0f1f0ffc564f98988faabaaf19911f",
  "48f12f0818ffffffff2f32ffdf5f5ff9111f08141f5d55df28120f08f20fffffffa8ff00a80f00af2f22b9",
  "1f11ec4f46a88f8ab99f11g12/aa2f22aa2f23ff5f5fa91f20b80f0aec4fc4ffffffa80f0g13/aabbba8f9",
  "f88989b8a889988ffffff999b99cffdccdddddfaabbaaaabbaa9f999f9899888f9d88ccddcca89b9ag13/9",
  "1551080c40ff0f40080640080640a88ccf999df96aff622a2e62ffffff2a26629f155ff815401804494c44",
  "f428064ff8064fffffff0ff00019f9112fff2208f20008f000a8f98b19f111f8f10008f8022af22fffffff",
  "9ff11f19f11308f5f84cf4c428f20208f22ffffffff801010909002fff220f0f0008011fa889aa999f99f8",
  "f100fa2b222f23222a23229f111f08110008050affffff2a23222a232fffffff180004f808041f0f04ffff",
  "ff180004baaaaf199115ffffff1908063b222fbaaaae9f111f181f041f15fcffffff38020618020f"]

/-- Packed bitset 30 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask30 : Nat := sunMask% [
  "ffffffefeeffeffeg14/affaffffeffeg12/afaffaefbfffbfbfffbfbfffeffeg10/effffffffbbg11/6e7",
  "f7f2f2fffffffff3ffffb2f2ffbbfbffbffffff6aff7feffffbabffffabg22/ef6ffffebffbg12/efffffb",
  "fbfffffffff3f3fffafbbfafffbeag10/efff3bef7ff37fffefffffbfffefffef6f676effffffff7feag12",
  "/eg29/eg11/efffffeffeffeffaffeffeffffffffefffffeg14/ag16/ef6fff2g17/22ffffaag12/6fff2a",
  "efffffffff27efffbfffffffefff66ffffefffff72efffafefffffffff7g16/b7fffff33ffffbffbffffff",
  "fbfffffffffbff3ffffbf7fffff7ffff77g11/7fffbfbg20/6a6fffffffffbbffffaf73faaaeaea7g17/aa",
  "72ef2f66efbf7f7f7f77ff6ffe6efffffffef7ee3fff7fffffffeeeeffaeaffeg12/bfbg16/efffeeefeff",
  "afaeg14/eefeffeeeefefffffffffafeg19/bg10/bbfffbffffffbbfbg14/bb7bfbffff7fffffffbf77fff",
  "ff7g10/77fffbfbfbbbg13/eeg13/bfbfffffeffebfaafeg11/effeffebffffffffeffffbg17/efeffffef",
  "eg124/7ffbbg10/bbg18/77f7fff7ffbbbfffbbbfffbffffffff7ffff77f7ff7ff7g13/b7g10/e66fffaeg",
  "16/affffeeeeffff7g11/eeffffffffeb6effff77g15/efeffef3ebg13/effffbb3fffffffff3b3g10/afb",
  "faffffff7bg10/6f2bfffa27ffbfffff7ff7ffffffff6e67feffffff3ab7ffffffff6e766f7g20/2faafbe",
  "ea7ff77fefffeeefefefaabaefbb2feffff77feefffffefeeffffffffa36ea3be7g134/7f7fff7feefffff",
  "eg20/7f7ffffeefffff7g16/efffffe7eg20/3f3g11/7fffbfbfffffffff7ff77fefff6fff3g17/7f7ffff",
  "fffefffff7f7fffffbbfffff76fffffffeeff6feeg16/effffeefffeg37/efff6ffeff7eeeffeffffffffe",
  "ff6g118/77feaaefefffffffbbffbffe6feefbeefffffff6aff6e7aaeeaffffffffe6efffb7fffff76f7fe",
  "e6f6eeffeffbeeffbf76g10/6fffbg11/bfffbfffefefbfbfffff7fffefffefffafefag23/ef7fffff7fef",
  "efffbfag11/e676f2b2ffeffffffbfbfff2fafffbaabfefffffffag10/7f276ffe67efff37ffee776f6fef",
  "fefffffffa33ee3aa76g14/eaffeg14/afffbfbg15/bffffefbaffffbg21/eg12/beafff"]

/-- Packed bitset 31 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask31 : Nat := sunMask% [
  "ffffffeffeffeffeg17/ag20/bffffbffffffbg11/effeg32/6effff6g35/7g41/effffffeg43/bfag27/3",
  "g23/7g357/ag11/bfffffff3g29/2g35/7g129/bg10/bbfffbg24/bbfbfbg33/7fffffbg249/bg19/7g15/",
  "bfbfffbg49/6fffffeg29/7g23/6g27/ef3g15/efffffbg10/7g23/7bg19/7ffffffff7ff7ffffffff7ef7",
  "g21/ef6g23/6feg25/efeg33/ef6g149/eg63/eg22/3g35/eg41/7g246/afffefffffffbfffbg19/afffef",
  "bfffbg57/7g23/efefffffffff7fffffffefffffffbg31/7feg19/ef7ff6bfffeg31/bg19/7ffffffffeff",
  "7g39/efffeg36/bffffffbg46/"]

/-- Packed bitset 32 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask32 : Nat := sunMask% [
  "ffffffefeeffeffeg14/bffefffffffeg12/afaffaffbfffbfbfffffffffeg13/eg21/6e7fff2fag15/bf2",
  "fffffbffbfffffffaffffeffffbbfffffabg22/ef6ffffebg15/efffffbfbfffffffffbfbfffbfbffeffff",
  "fag14/bbfffffbg14/efffff6f77feffffffff7g233/7g17/7g35/7ffffff7g10/7g12/7g27/aeg10/bfff",
  "fff77feffeeeeg20/72eg15/77ffffff6efffffffff7g14/eefeffaeaffeg12/bfbg16/efffeeefeffbfbg",
  "15/effffffeeefefffffffffag21/bg10/bbg11/bg16/bbfbfbg32/7g47/efffffaeg16/eg12/eg29/eg14",
  "1/bbg18/77fffff7ffffffffbbbfffbg13/7g35/6effffeg21/efeeffff7g11/eeffffffffef6eg23/effe",
  "f3g15/effffbfbg22/ag10/7bg12/affffee7ffffffff7g11/6e67g47/efefffeeeg19/efeefffefeg14/e",
  "feeffffffffe76eg139/7f7g12/eg20/7f7ffffeeg22/efffffe7eg20/3fbg11/7g21/efffefffbg33/7f7",
  "g103/7g140/bbg10/bfffbffffffffbfffffffff7bff7ffbbffbg28/7f7fffffffbg18/7g19/bfffefefff",
  "ffffff7fffffffefffefeg27/7fffff7feg19/e67ef2baffeg12/bfaffffaaffefffffffbg10/7f27fffee",
  "7efffffffef77ef7g36/eaffeg14/afffffbg15/bffffefbag26/eg18/"]

/-- Packed bitset 33 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask33 : Nat := sunMask% [
  "ffffffffeeg23/effffeg17/eg11/bg32/bg12/ef7f7faf2g15/bf2fffbfbffbfffffffeff7fffffffabff",
  "ffabg22/ef6ffffefffbg12/efffffbfbg15/bfbbfeffffeag10/efff7feg19/efffefffffeeg10/eag230",
  "/7g17/7fffff3fffffbffbg20/3ffffbg29/bg22/eag16/bf73ffabeeeag18/af72efaff6efbf7f7ffffff",
  "fefffeefffffffff7eeg12/effeffaeaffeg12/bfbg16/efffefeffffafaeg14/eeffffffeefefffffffff",
  "afeg19/bg23/bg26/7fffffffbg24/bfffbg15/eeg21/effeffeefeg11/effeffefffffffffeg22/efefff",
  "fefeg124/7ffbbg30/77fffff7ffffffffbbbfffbffffffff7g39/e66fffag17/affffeeeeffff7g12/eff",
  "ffffffeb6effff77g17/effef3ebg18/bf3g22/efffefffffffbg10/efaffffeefffbg17/ee6g48/efeeff",
  "eeeffffffefffeeffffffeefeefffffeffffffffeg162/7fffffeg29/7ffffeefffff7g16/efffffeg22/b",
  "f3g11/7fffbfbg23/7g35/7ffffffbg233/77ffbbg18/7ffffbg10/bff7g16/7fffff7g41/6g23/efeffff",
  "fffff7fffefffefffffffeg23/ef7fffffffefeg18/676fab2ffeg12/bfag16/ag12/6ffffee7efffffffe",
  "eg42/bg21/bg24/bag26/eg18/"]

/-- Packed bitset 34 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask34 : Nat := sunMask% [
  "fffffffffeg23/eg47/eg32/efff7g38/eff7fffffffeg29/effffffeg43/bfffffffbg207/bfffffbg59/",
  "bg33/bfffffffbfffffffbg25/bg31/bg21/eg11/bg11/bfafag19/af6fffff6g11/7g15/ef7g14/effeff",
  "effffeg42/bg17/eeg19/ag32/bffffbfffffffbfbg24/7fffffffbg30/bg43/bg186/7g14/bg19/77ffff",
  "f7ffffffffbfbg12/7ffff7g35/67g26/efefffff7g23/6fffff77g20/ef3g32/bg24/bg10/effbfffff7f",
  "fbg18/eg11/ag37/afefffefag19/afafffbg11/eg169/efffffeg51/efffffeg58/eg27/7fffffffeg14/",
  "bfffff77fffffffefff7feeg21/eeg48/effffeeg11/eff7g134/bfffbg19/bff7g50/bff7g10/7g23/efe",
  "fffbfffff7fffffffeg41/eg21/77ffffffeg19/afbfefffffffbg19/7ffffffffeef77g14/ef3g21/efff",
  "eg18/bg24/bg41/effff"]

/-- Packed bitset 35 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask35 : Nat := sunMask% [
  "g20/bfffffbfffffbg26/bffbfffffbg11/bg17/bffbg18/1f9f7d3g11/1b1dfdbf9ffbg13/bff5bfbbfff",
  "bb3bffffffff9b99d9ffffffdf5dfdffbbfbg12/5fffdfdfdfd77fff775f5f77g12/dffddfffff7fff5f5f",
  "ffffffff7fffffffffdfdfdf5f7d5f5f5dd7fffff7g229/91fdf3fff51ffff77397f5f7ffff7f9bffbfddf",
  "df79ff5bf95fd33b3f7ffb3bffffffff395bd5fffffffd7fd5fbbbg28/7f7fb95f55bf7ff7b9dffbdddfd5",
  "g12/bf7fffbf7bffffffffdd5f57df5f5dg24/7dffdf399f57bfff77399f57bbbff7bf9fdf7dddd77dffff",
  "fdff5f3fbf7g13/799957fddd5fffddfffffbg17/bfffbfffb7f7ff7bbfffbffffffbbg22/7f7f7g21/7f7",
  "f7f7ff7fbfff7g15/9dfffffffffbfffff9fdfffdffdffbffbfffdfdfffffbg26/bbf9ffffffffdfdg21/b",
  "g11/bf7fffbffffdffffff9ffffddf7ffdff5fffff5fffbf7g14/dbf5ffdff5ffddfdfffbg15/5999dff99",
  "fdf3fbf7ff99f5f39ddffbf9ffffdfd5fddffdff9ffdfbbbfffbbfbffffffff99b95fddddffdddfdfffbbg",
  "16/9ddfffdfdfff7f7ff91f51fb1ff7fffffffdfd55f9ffd9fdg11/b3g11/5d57fffffffffdddfbfbf3g13",
  "/bbfff9d9ff9g19/99ffb7fdffd7bfffbffffffffbffffb3fffffffff7dfffdffffff7f7ffffbbffbg12/5",
  "d7fdf5dff577f7f775dff57g10/df5ffd77dfffdg13/7g12/dffdfddfddg12/7g134/bfff1d1fd73fbfffb",
  "dffdbffffffdfffdbffffff3f3fff3f3g15/5d5fdfdddfd7g24/5ddg11/7fffdddfffffffff7ddfdf5dfff",
  "ffd5g22/d5ddfffdddffd7ddg145/99dffb9dddfdg12/dffffdfdffffbbffffbbbbfffffffff9d9f9dfddf",
  "ffffffffbg17/b1ddf99dfd9ffffff19ff79fddffdb99fdfffffff7bff7bg12/3f7g11/3d595d5f5d7d5df",
  "dfbbg15/5fffff5fff517fff7f7dff515dfff7fdffdb5dffd7fdffd9ffff577fff7g13/5dff535ffffd7df",
  "fd5fffff3g13/95bdf1b9f5fffffff1f9f51191fffb99ffbdddfddfbffd9ffffff3f3f7fff3bffffffff99",
  "1b515fdg27/d9f9dff99f55ff3f77ffffff391df5bfbfff5ddf5ffffffffd5f577b3f7ffbbbffffffff193",
  "f5ddf5dfdfffffffffbf7ffffff"]

/-- Packed bitset 36 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask36 : Nat := sunMask% [
  "g62/bfffffbg32/bg18/3fbg15/3f3fffffbffbg19/bffffbb3g23/7fffffbffbg32/7g41/7g15/7f7g370",
  "/bffffff7ffffbfffbg20/7g17/7fffffff7g31/7fbf7fffffff7bbf7ffbbfffffffff7g17/7fbf7g13/7f",
  "ff7fffff7g10/bg17/bfffbg10/bbg11/bg48/7f7fff7ffffbg48/bg184/bbg16/bbg19/7g14/bbffffbg1",
  "4/7g71/7g52/bfbg13/bbfffbfbg22/bg10/7bg12/bffffb3fffffffff7g11/7f7g39/7fff7g37/7g173/7",
  "f7fff7g29/7f7g21/7f7g33/7g13/7g15/7g49/7g238/bbffffbg10/7bff7bffffffffbfffffffff7bff7g",
  "29/7fffff7f7fffffffbg37/7bg34/7g17/7g18/bg13/b7fff3bbfffffffffbfbfff3f3ffffbbg10/bg10/",
  "7f3g17/7fff7g37/bg16/bbfffffbg22/bbffffbbg30/bffffffff"]

/-- Packed bitset 37 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask37 : Nat := sunMask% [
  "g32/bg29/bfffffbg69/1b5dfdffdffbg19/bffffbb7fffffffffdfdfddffffffff7ffffffbfbg337/bfff",
  "fffffd9fffffffdg11/9fffbffffff7ffffbffffff7bff7g14/dfffdfffffffdffddg37/d5f5dff7ff7f9d",
  "ffbg20/7fffff7g10/d5ff7ffff5dg25/dffdff99fd7g31/dg12/bf7g17/77fdff5fffddfffffbg21/bfff",
  "bg44/7f7g23/7fff7ff7g21/9dg17/dg12/bg11/bg40/dg128/bbbfffbbg15/3bg34/bbg48/9ddfffdg16/",
  "b1g16/9fff9g13/bg12/df57fffffffffdddg19/bffffff9ff9g19/99ffbffffff7bfffbffffffffbffffb",
  "7fffffffff7dfffdg49/dff5g11/dfffffffdg17/7g12/dg21/7g138/dd5ff73fbffffdfffbffffffdffff",
  "bffffff7f3fff3f3g16/dffffdddff7g25/ddg15/dddg46/ddfdffffddffdfddg145/ddffff9dddfdg12/d",
  "ffffdfffffffbg53/b1dfff9fff9ffffffdffffdfddfffff9g10/bfffbg12/3f7g14/dfdfffd7d5dfdg37/",
  "dfffd7dfff7fffffbfffffffdfffdffffff7fff7g13/7fff77fffffd7dfff5fffffbg13/95fffffdffffff",
  "fffdfdff7991ffff99ffbg11/bffffff7f7g15/dd5ff7g30/d9f9dff9bg15/bbbdffffbg22/bbffffbg10/",
  "ddffdffffdg11/bffffffff"]

/-- Packed bitset 38 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask38 : Nat := sunMask% [
  "g149/bg24/bb7fffffffff9bdfd9ffffffdfdg346/bffff3fffd9g19/bfffbg11/bffffff3ffffffbg10/b",
  "9ffddfffffffdfffdg49/bfffbg20/7fffff7g10/ddfdfffff5dg34/77g20/bg10/dg12/bg16/99fdffdff",
  "ffffddg31/bg42/7f7f7g25/7ffff7g21/bg84/dg62/dff7g11/7g17/dffdffffffffdg20/bbbg38/dg12/",
  "bbffffbg10/ddffdfffffffddffdg21/bg40/9fff9g13/b3g11/dfdg10/ddg20/bbfff9ffff9g19/bfffbf",
  "fffff7bfffbffffffffbfffff7g10/dg44/dg31/dg30/dg184/dffffbffffff7f3fff3f3g16/dffdfdddfd",
  "7g100/dffffddg181/bg18/9dff9g31/bbffffffffbg19/bbfffffffff7ffffbg12/3g18/dfffd7dddfdg2",
  "4/5fff51g31/dfff9ffffff7fff7g13/dfffdbfffffd7ffff7g19/bffff1g36/bfff9ffffff7f7g15/bbbf",
  "fbg31/bfbffffff7g43/7bff7ffbg10/99ffdffffdg20/"]

/-- Packed bitset 39 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask39 : Nat := sunMask% [
  "g20/bg11/bg29/bfffffbg51/9fbg15/9f1ffdbfbffbg16/5ffbffffbb3g23/7ffffffffbg22/d7ffff77f",
  "f7f7g16/dg10/5f5g21/dfdffffddg12/7g230/5fdfffffd3ffff77fd7ffffffff7ffbffbfddfdfffff5ff",
  "f7ff7ff3f7ffbg11/ddfddfffffffd7ff5fbg32/7fff5ff7bf7ff7bbfffbfddfd5g12/bf7fffbf7g10/ddf",
  "dg39/bf5fffff7fffff77ffbff7ffbffffffff7fdfffffdff5fffbg17/dddffddddfffddfffffbg25/bg19",
  "/bg24/7f7g32/bg19/ddg24/dfffffffffdfdg35/dg10/dg131/dfffbfdfffbffffdff5g14/dff5fffffdf",
  "fdffdffbbffffbg10/ddffdfffffffddffdg21/dddfffffdfff7f7fffffffff1ff7fffffffffd55fdffd9f",
  "dg12/3g11/dddg10/dddfffbf3g18/9fbffbg19/bfffbffdffdfbg12/bfffff7g10/dfffdffffffff7ffff",
  "bfffbg16/dfffffdg11/dg16/dg190/bfffdd5fffbfbfffbg23/bf7fffbfbg15/ddffffdddg41/7fffdfdg",
  "11/dfdfffffffff5g29/dfdfff7fdg237/ddfffffffbfffffffdfffdfffffffbbg10/bfffbg37/dddfdg24",
  "/dffff3fffffffdfff5dg11/dffffffdfffdg24/dfffffdffffffdfff5g20/5fff9fbfffffffffdfdffd9f",
  "9fffffffffdfdffdfbfffdffffffff7fffff7fffffffffdddfffffdg51/bfffffbg24/bfffffbg40/"]

/-- Packed bitset 40 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask40 : Nat := sunMask% [
  "g44/bg17/bg17/bg41/3ffbffbfddg11/dffbffbg16/5g20/b9ff9ffff7fffdffffffffbg14/5d57ff3f13",
  "ffdf77g21/99bffff33ff5f5g11/7fffffffff9bbbffffdffffddfffff73g122/dff5ff7f77ff1f35g13/b",
  "bffff99ff5fdff75ff5f77fbff3fffff7ffffffff99ffffd7ffffddffffbfb7ffbff3fffffffffdfdfffff",
  "d3ffff51g11/dffbffbf99fdfffff73ff7fdfff3f7g14/ddffdfffffffdfffffbff7ffbff7g17/33ffffbg",
  "14/bbffbfd9f91ffffffff5fffff3fbfffff7ffffffff99fbg14/bfbfbg17/7ffbf7fffbf3g14/bbfbffbb",
  "bf7fffb37ffff7ffbbg16/bbbbg16/bfffbbfbfffffffff7f77ffffbbff7ffbg16/bg20/b7f3g32/bfffbg",
  "15/dddg11/dg11/dfffffffff9fdfffbg12/bg16/bbdg10/dffffbg54/bff9ffbfffffdg20/9ffbffdg17/",
  "bffbfffffffff7f5fff3f9fffbf9g20/9fb9ffffb3ffdffdffbbg23/7ffffdffdffffb7fffbfbfffffffff",
  "5f5fffbfbfff5f7fffffffffdg10/db993fdffb1fdfff7g10/7fffffffffddg11/ddffffb73ff7f7g15/bf",
  "53ffffd5g13/bbffff99fdffbfff3ffffffffbfffffff7ffffffffdffffff7f5ffddffffbff73fbff7ffff",
  "fffffdfdfffff9bff9f9bg14/bfbbff99bbfffbbbfffffffbbfbg15/99bbg17/bfbbg131/9fbg15/bfbbg1",
  "0/bfffffffff3fbg15/9fbffdffdffddfdfffffffff3fbg33/ddfffffffffddg10/d7g31/dffdfddfffff7",
  "fffff7g123/bfffffbfbbffffffffddfdfffffffddffdfffffffdg23/9d9b9fffffffffdg22/ddf5ffbffb",
  "ffdff5ffffffffdffdfbbffff99ff9fffff3g31/dfffdfdddg10/bg14/5g11/3g19/dfffffdfff9fdg27/b",
  "fffffdg29/5ff7ffffffff7g19/ddffdfffffdffffffff7g16/ddffdfdg18/7g17/7f37ff7f3g14/bffbff",
  "bffb7ffffffff7f77fb7f3g14/bffbfff7g21/"]

/-- Packed bitset 41 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask41 : Nat := sunMask% [
  "g62/bg17/bg41/3ffbg20/bffbg16/5g20/b9ff9ffffffffdg29/7fd7ffff77g21/dg10/5f5g21/dg19/77",
  "g130/7g20/bfffffdfffffdff7fffff7fffff7g20/dfffffdffffffff7ffbg21/3ffff77g14/bffbfddfdf",
  "ffff7fff7fffff3f7g26/dffffffff7ffbff7g17/3fffffbg14/bfffbfddfd5ffffffff5fffff7fbg14/9d",
  "fbg39/bf7fffff3g15/bfbffffff7fffff7ffff7ffbbg16/bbbbg20/bbfbg21/7g19/bg21/7f7g88/dfdg3",
  "3/bfdg10/dg135/3fdfffbfbg20/dffdfffff3ffdffdffbbg28/dffdfffffffffbfbg15/bfbfff7f7g22/d",
  "fffdffb5fdg24/ddg11/ddfffff77g20/bffbg25/ddffffbg12/bg16/dg23/bg48/ddg34/dg220/dfffffd",
  "g60/dg11/7g37/dg11/7g164/dg23/9d9b9fffffffffdg28/bffbg19/bbg52/dddg10/bg46/dfffffdfffd",
  "g29/bg38/7g28/ddffdfffffdg25/ddffdg40/37ff7f3g14/bffbg17/77fb7f3g14/bffbg25/"]

/-- Packed bitset 42 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask42 : Nat := sunMask% [
  "g128/bg17/bffbg16/7g20/b9ff9ffffffffdg247/77ff3f77g13/bbffffffff7ffffffff7f77ffff7ffff",
  "f7ffffffffbbg19/7g23/dbffff7g18/bg11/bg25/dg11/dffffffff7g44/bfffbfffff7ffffffff5fffff",
  "7g170/bff7g40/b7f7g94/bg42/dg62/9g29/9fffffdg38/dfffbg30/bg10/bg31/dfffff7g27/7f7g24/7",
  "fdfffdfdg14/7fffffffffdg12/dg31/bg31/bfffbffffffffbg61/dg261/7g17/9ffffdffdffddfdg69/7",
  "g31/dffffddg176/dg23/9dff9fffffffffdg51/bbg14/bg31/dfffdfdddg63/dfffdg35/dg71/dfffffff",
  "f7g22/dg38/77ffff7g14/bg23/bff7g14/bg28/"]

/-- Packed bitset 43 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask43 : Nat := sunMask% [
  "g146/bffbg37/b9ff9ffffffffdg251/1ff5g13/bbffffbbff7ffffffff7ff7g19/ddffffdfffffddg37/d",
  "g18/bg49/dg53/bbffbfffff3ffffffff5fffff3g173/7g41/7g90/bfffffbg42/dg215/dg33/5g28/dfff",
  "dfdg24/dg12/dg10/7g46/bbg17/bg28/ddg316/dfffffdffdg69/7g36/dg177/dg23/bdff9g44/dff5g13",
  "/bbffffbbffbfffffbg31/dfffdffddg10/bg52/dfffdg35/dg71/dg50/7g23/7g16/bfffffbfff7g13/b7",
  "g16/bg28/"]

/-- Packed bitset 44 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask44 : Nat := sunMask% [
  "g62/bg17/bg65/bffbg37/b9ff9ffffffffdg38/7g28/bfffff7g177/3g16/bbg17/5f7fffff3g26/ddg10",
  "/bff3g23/7bg14/bffbg14/7fffff3f7g26/dg11/bff7g23/bg14/bbffbg14/5fffff3fbg15/9fbg45/bf3",
  "g14/bbfbffffff7g10/7ffbbg16/bbfbg20/bbfbg21/7g19/bg21/7g96/bg29/bg12/dg172/bbfffffffff",
  "bg41/bfbg21/7f7g26/dfff5fdg24/ddg11/dg10/7g52/bg12/bg28/ddg10/bff7g39/bffbg38/9ffbg19/",
  "bbg133/bg17/bg11/bg11/bg17/bffffffffdffdg69/7g37/dg11/7g129/bfbbg31/dg23/bd9b9g61/bbg1",
  "4/7g38/ddg10/bg52/dfffdfdg105/dg50/7g23/7f3g14/bffbg20/b7f3g14/bg28/"]

/-- Packed bitset 45 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask45 : Nat := sunMask% [
  "ffffffffeeg16/bfffffbeffffaffbg14/effffffffbg14/befbfffffbg11/bffeg11/7f76g16/91ffcffc",
  "ffbfbbfffffffeff54feff56fbffbag13/b9ff9ffffffff4ff4fefffag16/47g20/bbffffffabfffdfffdf",
  "f8ffe5f4g15/733ffd9bafff8dfffffffffeff4bg122/ef6g21/aafffbaefffddffff9ff2fff7f6ffbff2f",
  "ffe7efffffbffffffff9f4fffd4dfffff26fff8aafffffffff5fdg14/97fffff9ffdffbfbbfddfdfffffbf",
  "ff7ff7ff3ff3g14/bfbffffffffdfffdf9ffdffbffbg26/91ff7ffbbfffbaefafddfddffffffff4ff7ff36",
  "affff6efff7f3ff99eaeg13/8f34eg14/6ff6g14/7ff7ffbffffabffffffff7fffffffeeffffbbg16/abff",
  "eff2ffeg11/efbag11/7f7g17/bffffbfffbffbg21/7g12/bg27/bfbbfffffffffedceg14/9fffffcffcff",
  "eefefffdfdfffffeffcffefffffefffefffffbffffbaacffbffdffcfcefffafeffaag118/7f5g14/b3f1g1",
  "4/df75fffff1ffd7f5ffbbg11/7b3ffbfffffb3ffffdffdffff3fffdbb9fffffffffe66g21/affffeeeeff",
  "ff7ffffffb7feff6ffffffffef6effff77fffbbbbffffffffefeffef36g15/effeg31/ddffffbff7ffffff",
  "fff3fe2feefeffffffffdg11/ccfefffff4af8ff6fffffffffdfdg14/b9ffbffcafeffaebaffdddfffffbe",
  "ffdfdffabebafffffffffbbfff9cbag16/dbfb8ag135/d7fdfffaefffebeeg11/cfffffffff3f7ffeeefff",
  "f77fffffffffcfffffcffdffcf7ffff266g27/7fdfffbbffffbfafffffdfffffffff7g19/7g15/7fdffffb",
  "fffff36g11/4dg28/afffff55g17/3ffffeg11/a9fffffbffffeg11/3g26/bdffbff99fdfffffffddfddff",
  "ffddfddfdffffffbg13/9d9b9fffdfbfffdfdfdffdg15/d5fdg13/9dff1ffdffdfbbffffddffdfbfff7g15",
  "/7fffff7g15/dddf5fffffff9dg12/4f4g13/dfffffffcfefffffffff7f7fcfffcfdfffffef6g11/bfffdf",
  "ffbfef5fafcfdf4fffffffcfeg10/4547g20/89fffaefaefddfddfaff9cg10/66fee7efffffbff899befcc",
  "5fefffffffbf37ffa232g38/eefbfffff7g11/77fb7faffeffefff7fbffaffaeff7ffeg13/eef6f"]

/-- Packed bitset 46 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask46 : Nat := sunMask% [
  "ffffffffeeg23/effffeg42/eg19/bffeg11/7f7g21/eg16/eg42/6ffffeg20/7g22/bffffffbbg10/bg21",
  "/777fffffffffeg13/7bg122/eg23/eaffffeeg28/eg23/eg11/ebg27/bg14/bbg10/bg44/bffffffffbg2",
  "6/b7g10/beefag20/76bffff6ffff7f3ffffeg15/eff7eg14/eg70/eg21/efbeg11/7g19/bffffbfffbffb",
  "g21/7g40/bfbbg33/efffffeefeg11/eg15/eg22/effffffffeg122/7f7g14/b7g18/77fffffbffffffffb",
  "g12/7f3fffffffff7g18/bbg10/67g26/efefffff7ffffffbg16/6fffff77g20/eg59/bg12/7fffffeg23/",
  "effffffffafag36/ebffffeffag11/efffffffag39/bffebg136/7fffffeefffefeg22/7fffffefffff7g2",
  "2/effffffeg29/7g13/bg35/7g15/7g13/7g11/7g35/7g59/7g134/bfffbfffffffbg11/bg19/7fffff7g2",
  "7/bg13/6g23/eg11/7fffefffefffffffef6g21/efffffffffefffffffeg12/677g26/aefbefffffffbffb",
  "g11/7fffe7ffffffbffefffffeeg10/bff7g45/eg22/bg41/eefff"]

/-- Packed bitset 47 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask47 : Nat := sunMask% [
  "g80/bffbg17/bg98/7g25/7g41/bg27/bbbg17/7bg124/7g26/bbg13/7ffffffffbff7g27/7ffffffb7fff",
  "bg41/bffbg20/bg17/bg16/bg36/7g10/bfffbg20/77bffff7fffffffffbffbg16/77g45/bg22/bbg16/bb",
  "g22/bbg11/7g28/bffbg21/7g126/bbg16/bg124/7f7g15/7f7g16/77fffff3ffffffffbbg16/bffffff7g",
  "17/bfbg10/77g34/7ffffffbg16/7g29/37g56/bg12/bg38/bfbg42/bfbbg10/bffffffffbbfbg15/bfbbg",
  "17/bfbbg137/7g35/7g71/7g11/bfbg51/7ffffffbffffff7g226/7g27/bbg10/bg19/7g33/bg13/7g35/7",
  "g17/7g19/bg32/777g38/bg14/7ffff7fffffffffbbbg21/bbf7g62/bg17/bg28/"]

/-- Packed bitset 48 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask48 : Nat := sunMask% [
  "g38/bffbg38/bffbg17/bg166/bg48/bg151/bbg22/bffbg41/bg27/7g11/bg23/3g17/bg22/bg30/7ff7f",
  "ffffffbbffbg20/37bffff7fffffffffbbfbg14/bg39/7fffffffbbffffffff7g13/bbg16/bbg22/bbg40/",
  "bffbg21/7g126/bg160/7f7g16/7ffffffbffffffffbbg41/bfbg46/7ffffffb7g15/7g10/bbbg74/bg12/",
  "bg38/bfbg42/bffbg38/bffbg19/bbg175/7g41/7g27/7g11/bfbg254/bfbbbg61/bbg30/7g33/bg260/bg",
  "20/b7fbg14/bffbg25/"]

/-- Packed bitset 49 in the quad geo2r05neg y certificate. -/
noncomputable def certificateQuadGeo2R05NegYMask49 : Nat := sunMask% [
  "g38/eg50/bg11/bffeg11/7f7g38/efffeg38/6ffffefffeg16/7g41/bg22/33g24/bg122/eg55/bfffeff",
  "fffffbg15/eg13/bg26/bg108/7g11/eefeg20/76fffff6ffffff7g20/efffeg14/6g17/7g10/bg23/bg39",
  "/efbeg11/7g19/bffffffffbffbg21/7g84/efeg11/eg11/efffefffffbg25/eg122/7f7g14/b7fbg16/77",
  "fffffbffffffffbg13/b3ffffffffb7g19/bg10/67g26/efefffff7ffffffbg16/7fffff77g20/eg18/eg4",
  "0/bg15/affeg23/effffffffafag29/bfffbffffffffeffag11/eg50/eg175/7g41/7g27/7g13/bg35/7g1",
  "5/7g256/bg11/bg31/7fffff7g27/bg13/6g35/7fffffffefffffffef6g11/bfffffffffefffbg13/eg41/",
  "bfffefffffffbg15/effeg16/eeg10/bg48/eg22/bg42/efff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2592/"])
private noncomputable def m2 : Nat := certificateQuadGeo2R05NegYMask0
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := (sunMask% ["g2592/"])
private noncomputable def m5 : Nat := certificateQuadGeo2R05NegYMask1
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := certificateQuadGeo2R05NegYMask2
private noncomputable def m8 : Nat := certificateQuadGeo2R05NegYMask3
private noncomputable def m9 : Nat := certificateQuadGeo2R05NegYMask4
private noncomputable def m10 : Nat := certificateQuadGeo2R05NegYMask5
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := (sunMask% ["g2592/"])
private noncomputable def m13 : Nat := certificateQuadGeo2R05NegYMask6
private noncomputable def m14 : Nat := (sunMask% ["g2592/"])
private noncomputable def m15 : Nat := certificateQuadGeo2R05NegYMask7
private noncomputable def m16 : Nat := certificateQuadGeo2R05NegYMask8
private noncomputable def m17 : Nat := certificateQuadGeo2R05NegYMask9
private noncomputable def m18 : Nat := certificateQuadGeo2R05NegYMask10
private noncomputable def m19 : Nat := certificateQuadGeo2R05NegYMask11
private noncomputable def m20 : Nat := certificateQuadGeo2R05NegYMask12
private noncomputable def m21 : Nat := certificateQuadGeo2R05NegYMask13
private noncomputable def m22 : Nat := certificateQuadGeo2R05NegYMask14
private noncomputable def m23 : Nat := certificateQuadGeo2R05NegYMask15
private noncomputable def m24 : Nat := certificateQuadGeo2R05NegYMask16
private noncomputable def m25 : Nat := certificateQuadGeo2R05NegYMask17
private noncomputable def m26 : Nat := certificateQuadGeo2R05NegYMask18
private noncomputable def m27 : Nat := certificateQuadGeo2R05NegYMask19
private noncomputable def m28 : Nat := certificateQuadGeo2R05NegYMask20
private noncomputable def m29 : Nat := certificateQuadGeo2R05NegYMask21
private noncomputable def m30 : Nat := certificateQuadGeo2R05NegYMask22
private noncomputable def m31 : Nat := certificateQuadGeo2R05NegYMask23
private noncomputable def m32 : Nat := certificateQuadGeo2R05NegYMask24
private noncomputable def m33 : Nat := certificateQuadGeo2R05NegYMask25
private noncomputable def m34 : Nat := certificateQuadGeo2R05NegYMask26
private noncomputable def m35 : Nat := certificateQuadGeo2R05NegYMask27
private noncomputable def m36 : Nat := certificateQuadGeo2R05NegYMask28
private noncomputable def m36c0 : Nat := certificateQuadGeo2R05NegYMask29
private noncomputable def m37 : Nat := certificateQuadGeo2R05NegYMask30
private noncomputable def m38 : Nat := certificateQuadGeo2R05NegYMask31
private noncomputable def m39 : Nat := certificateQuadGeo2R05NegYMask32
private noncomputable def m40 : Nat := certificateQuadGeo2R05NegYMask33
private noncomputable def m41 : Nat := certificateQuadGeo2R05NegYMask34
private noncomputable def m42 : Nat := certificateQuadGeo2R05NegYMask35
private noncomputable def m43 : Nat := certificateQuadGeo2R05NegYMask36
private noncomputable def m44 : Nat := certificateQuadGeo2R05NegYMask37
private noncomputable def m45 : Nat := certificateQuadGeo2R05NegYMask38
private noncomputable def m46 : Nat := certificateQuadGeo2R05NegYMask39
private noncomputable def m47 : Nat := certificateQuadGeo2R05NegYMask40
private noncomputable def m48 : Nat := certificateQuadGeo2R05NegYMask41
private noncomputable def m49 : Nat := certificateQuadGeo2R05NegYMask42
private noncomputable def m50 : Nat := certificateQuadGeo2R05NegYMask43
private noncomputable def m51 : Nat := certificateQuadGeo2R05NegYMask44
private noncomputable def m52 : Nat := certificateQuadGeo2R05NegYMask45
private noncomputable def m53 : Nat := certificateQuadGeo2R05NegYMask46
private noncomputable def m54 : Nat := certificateQuadGeo2R05NegYMask47
private noncomputable def m55 : Nat := certificateQuadGeo2R05NegYMask48
private noncomputable def m56 : Nat := certificateQuadGeo2R05NegYMask49

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [6798]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 24 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2 : List Nat :=
  [31755, 22262, 63732, 6811, 77888, 167119, 6847, 97485, 22485, 31191, 68988, 188285, 188254,
    80687, 22469, 59174, 22435, 65786, 16888, 137409, 283, 25130, 78546, 339, 65018, 68377, 28554,
    7106, 64027, 50462, 97835, 22807, 124841, 50494, 31779, 72726, 44605, 100378, 140278, 135912,
    22880, 127407, 141761, 170081, 7585, 17796, 72694, 7609, 59653, 96215, 31870, 167321, 31988,
    65313, 86350, 81443, 28072, 65159, 18912, 44713, 95849, 134430, 60335, 172789, 119194, 18043,
    25463, 60224, 91819, 125018, 31506, 108769, 114272, 115177, 73105, 137815, 95935, 46398,
    38619, 45124, 229279, 862, 198285, 60159, 134127, 24533, 140323, 174245, 164150, 247462,
    156439, 81054, 50534, 25697, 73031, 77125, 34329, 9072, 195468, 122267, 170239, 108045, 71404,
    179431, 1981, 71436, 61453, 52452, 194484, 2922, 25777, 217369, 222667, 46506, 8540, 214375,
    114464, 189588, 80878, 101003, 89762, 23420, 102318, 147589, 92560, 134348, 73768, 61398,
    26010, 1620, 212466, 52085, 60961, 194065, 25678, 92190, 23054, 108102, 41395, 174456, 19227,
    183539, 30010, 173987, 120961, 31716, 73345, 106680, 201332, 129610, 19236, 198213, 207213,
    51886, 159804, 121434, 179884, 9872, 101091, 192388, 201159, 154689, 147893, 207413, 138195,
    157307, 172947, 39938, 42393, 137926, 93400, 60684, 183591, 32693, 71656, 28269, 53359,
    130247, 176439, 220604, 70771, 51590, 128948, 86623, 80013, 211253, 88072, 90756, 82206,
    151175, 81057, 74229, 146684, 101164, 87842, 79650, 87862, 136545, 52229, 10044, 86095,
    211264, 114557, 170515, 141310, 79017, 183806, 125694, 184306, 147800, 151048, 29844, 96758,
    3490, 217405, 35878, 85113, 173195, 122339, 19447, 99691, 108673, 214754, 35596, 88214, 35191,
    60700, 53324, 100825, 145701, 128888, 122142, 74135, 107398, 76969, 194743, 193246, 100472,
    120044, 120063, 96313, 35415, 74259, 99620, 35522, 121500, 162352, 99044, 193269, 208851,
    145665, 26809, 29269, 231883, 82415, 173159, 11490, 24751, 108564, 35155, 175965, 66606,
    142261, 4097, 10808, 125418, 213015, 29298, 20845, 190897, 141533, 107411, 108286, 147436,
    251238, 220756, 205631, 120218, 256857, 110617, 55940, 241461, 191007, 186092, 215263, 195953,
    98444, 5262, 221689, 216088, 48202, 118085, 240571, 263238, 192889, 228412, 108383, 191032,
    56212, 158789, 143817, 225565, 163577, 211541, 241910, 176567, 192929, 144089, 208061, 131692,
    215840, 236888, 262682, 161321, 221074, 211631, 56542, 123459, 216784, 222128, 123600, 106473,
    216879, 21515, 107706, 104261, 148479, 260547, 146048, 111292, 14749, 132025, 94346, 226796,
    247526, 100924, 236126, 67554, 216681, 204940, 56919, 97123, 154898, 188488, 27532, 48950,
    106990, 149656, 100040, 148699, 144332, 111471, 171920, 229678, 228102, 243009, 108485,
    153735, 94720, 57165, 263257, 186499, 228670, 170010, 234590, 252204, 243044, 199674, 57355,
    126432, 174370, 132750, 201100, 104903, 156100, 246108, 21643, 107572, 199702, 219961, 124037,
    15463, 256908, 6481, 132872, 94986, 186756, 218529, 139862, 6707, 132920, 166493, 33205,
    246848, 251680, 148797, 147238, 253572, 253585, 261744, 213969, 189470, 218109, 89009, 87125,
    83708, 178032, 144888, 162664, 238128, 220518, 178084, 141035, 67837, 112047, 58244, 258037,
    133679, 33486, 252255, 199996, 200647, 197434, 205402, 252328, 192067, 206824, 184060, 162045,
    210660, 16595, 262213, 210776, 240224, 237558, 247012, 40396, 253697, 126728, 84258, 198531,
    223539]
private theorem eq2 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -2, -1) (1, 0, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat := [6798]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -4, -1) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [6798]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -4, -3) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [22231, 72361, 102060, 44116, 44131, 95839, 31427, 22672, 95814, 25177, 409, 145446, 43930,
    70667, 31420, 29366, 44378, 16927, 59407, 44253, 120516, 31208, 50475, 29568, 84352, 163924,
    164089, 119838, 119676, 91592, 97889, 22540, 168935, 234077, 25103, 41049, 44557, 100757,
    119814, 50930, 27948, 84800, 146794, 127343, 72782, 151109, 194722, 42352, 33601, 164016,
    28471, 124895, 44891, 102199, 73060, 71053, 18337, 129261, 25231, 69071, 51001, 592, 60110,
    24162, 97870, 187382, 175019, 35267, 102222, 79605, 69405, 24135, 114922, 8295, 41164, 64173,
    92128, 91973, 222654, 125545, 97999, 138530, 96202, 28936, 44904, 918, 45204, 50871, 44913,
    100404, 7854, 60064, 59934, 8097, 190041, 70851, 200168, 156790, 34657, 73526, 19174, 81533,
    85697, 174270, 170397, 84562, 8977, 81231, 20003, 180134, 195182, 118749, 24779, 10575, 11754,
    45109, 45194, 91654, 84463, 91697, 18394, 73162, 66323, 179483, 2224, 99483, 170434, 163108,
    45508, 146709, 155417, 69471, 68494, 137906, 147614, 170357, 246323, 129920, 47363, 189600,
    113396, 82267, 77351, 93207, 176872, 92706, 113452, 115631, 39143, 169035, 106440, 52346,
    164893, 18741, 10500, 102584, 228153, 93020, 102620, 127931, 108179, 92507, 76981, 10799,
    73737, 53463, 96938, 141113, 60259, 125106, 7891, 61411, 19134, 60949, 31706, 120948, 209320,
    201878, 219159, 9216, 195346, 19831, 86631, 81208, 52193, 82184, 81810, 109597, 81853, 3131,
    30048, 10065, 129671, 185316, 77395, 92749, 52791, 185167, 3296, 24672, 109344, 53905, 109140,
    43990, 69342, 122322, 209873, 122031, 240253, 122060, 179271, 74041, 136339, 30212, 157385,
    203215, 122180, 2602, 208834, 176760, 126938, 13788, 225876, 20982, 217793, 182604, 75139,
    36802, 55964, 240555, 251458, 137586, 259625, 126240, 21414, 223085, 116958, 94091, 254181,
    108433, 234717, 163871, 191240, 197175, 94241, 178830, 104331, 147154, 14704, 209725, 219804,
    94365, 155215, 263271, 248892, 27572, 136493, 230165, 256697, 206738, 57402, 182793, 231592,
    253557, 99214, 166559, 234753, 49561, 95222, 188196, 176165, 189499, 174231, 105548, 133681,
    83998, 21927, 105595, 76508, 129230, 187633, 124489, 133854, 238887, 180514, 133998, 63723,
    220289]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -4, -3) (1, 0, 1) c5 =
  m5 := by decide +kernel
private noncomputable def c6 : List Nat := [6798]
private theorem eq6 : m5 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -8, -5) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [23953, 22321, 22390, 22511, 68333, 44223, 163655, 50443, 120495, 167684, 67975, 120503, 98144,
    98931, 26396, 7000, 120328, 174434, 119802, 8365, 193207, 33647, 44944, 44974, 29479, 163679,
    203148, 220834, 187352, 137788, 182369, 7017, 25066, 44409, 42377, 65858, 183208, 248492,
    125470, 19100, 50525, 1074, 65952, 113158, 8019, 107211, 192498, 8860, 170450, 108621, 170402,
    69518, 78076, 7065, 17076, 44821, 23170, 100147, 98131, 120871, 17756, 91617, 18277, 136749,
    86208, 46424, 98229, 221354, 121263, 176716, 2179, 137873, 32135, 170383, 198334, 81770,
    200104, 114393, 10949, 84913, 81242, 35436, 82341, 164982, 74331, 98800, 183354, 92928, 32654,
    179560, 11475, 19467, 216282, 19473, 23604, 119463, 215185, 225257, 107155, 111153, 253363,
    199491, 249741, 173417, 15396, 124011, 257063, 70546, 148868, 258586, 259313, 84144, 67907]
private theorem eq7 : m5 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -8, -7) (1, 0, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [22321, 25017, 39810, 63765, 301, 22511, 50418, 28392, 44266, 44287, 163655, 167684, 17241,
    120503, 98144, 29479, 86004, 31245, 17016, 17148, 45059, 8365, 26396, 44356, 76909, 174444,
    98931, 203148, 879, 7017, 120328, 59283, 50966, 91800, 164209, 25201, 248492, 189765, 91760,
    207010, 98229, 176716, 182369, 84934, 1074, 17576, 65960, 113158, 154576, 91617, 775, 183208,
    68048, 121263, 167761, 108621, 170383, 170402, 78076, 159837, 50525, 7183, 42377, 100147,
    98131, 120871, 136749, 19030, 46424, 34624, 221354, 225682, 97940, 32135, 73366, 10949, 84913,
    193699, 70903, 82341, 73965, 183322, 201912, 92928, 108118, 32640, 138245, 31598, 216165,
    225257, 29314, 122886, 153247, 107155, 252080, 131813, 144177, 140852, 249183, 253363, 215899,
    257063, 148868, 206333, 95595, 146340, 259313, 67907, 112291]
private theorem eq8 : m5 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -8, -7) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [27925, 25017, 39808, 63829, 50418, 28392, 44286, 95987, 17148, 167684, 31245, 50443, 33647,
    44841, 63894, 26386, 17016, 76909, 28619, 7017, 44356, 91800, 25201, 183208, 182369, 16992,
    65960, 7856, 170102, 248492, 91760, 179954, 176716, 120328, 7183, 120871, 45266, 91617,
    164112, 189765, 149971, 68052, 107211, 167761, 170460, 184497, 85038, 50525, 173972, 42377,
    220834, 108584, 51308, 775, 72998, 175033, 2825, 46424, 34624, 221354, 164431, 214396, 138352,
    19744, 164601, 97940, 200104, 10949, 73965, 142218, 92928, 11971, 19545, 228364, 159650,
    162519, 29314, 48455, 120286, 140852, 249183, 249741, 100659, 220430, 230963, 95595, 95625,
    146340, 22058]
private theorem eq9 : m5 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -8, -5) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [22231, 72361, 63829, 27925, 39808, 44116, 50296, 44131, 95839, 43930, 145446, 30920, 44286,
    25177, 409, 70667, 16927, 50443, 184562, 72408, 16992, 29572, 84352, 164016, 95987, 33647,
    44841, 119838, 220834, 914, 151109, 18069, 164089, 119814, 97889, 18337, 129261, 50930,
    170102, 127444, 146794, 96406, 38733, 18063, 84638, 146671, 73060, 124895, 65136, 68048, 7065,
    28619, 45170, 7854, 18413, 60064, 183208, 41069, 118766, 91760, 7826, 149971, 179954, 31485,
    113329, 125545, 19598, 175019, 107211, 45710, 138530, 1116, 78634, 45266, 775, 72998, 190041,
    92128, 66323, 164431, 142108, 2224, 60993, 163108, 97940, 89784, 61854, 85038, 106440, 173208,
    45194, 44913, 2825, 77219, 97999, 34657, 219159, 19786, 45508, 85697, 198332, 92352, 45572,
    19886, 79995, 184497, 92681, 92905, 163377, 183372, 179271, 52346, 18729, 10500, 34918,
    176268, 91317, 108169, 108179, 67088, 125106, 91654, 91843, 19134, 60949, 102399, 69471,
    213143, 86536, 118467, 230415, 109597, 47363, 82267, 30048, 102555, 35403, 10065, 32544,
    203503, 129671, 187957, 154743, 69229, 77395, 92749, 52787, 46994, 71264, 69587, 23118, 29720,
    23509, 109140, 238989, 11971, 118807, 93357, 180920, 109501, 62048, 185264, 53463, 96932,
    126938, 90748, 13788, 20982, 217793, 75139, 36802, 139237, 114798, 143476, 198088, 110834,
    5449, 245944, 56360, 259625, 126240, 252655, 223085, 212587, 187527, 197175, 207273, 14762,
    188131, 15135, 248892, 230165, 194580, 31130, 245060, 140875, 124011, 182793, 144647, 124068,
    105008, 15789, 146759, 226128, 91217, 76281, 141016, 263285, 256557, 253854, 105595, 146353,
    58548, 105661, 89491, 203824, 202930, 208673, 149210]
private theorem eq10 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -4, -1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [6798]
private theorem eq11 : m10 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -8, -1) (1, 0, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [6798]
private theorem eq12 : m10 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, -8, -3) (1, 0, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [25017, 102060, 120516, 44253, 31427, 50418, 44266, 28392, 31245, 127343, 50475, 33601, 168935,
    17016, 22936, 84800, 51001, 26386, 27948, 163924, 102199, 8295, 41049, 59287, 25201, 60110,
    24135, 164112, 248492, 42352, 41164, 64173, 91973, 167761, 19174, 195182, 118749, 31208,
    69071, 69405, 234077, 8097, 2000, 73526, 138092, 146709, 183243, 170397, 86631, 164743, 92706,
    18741, 10711, 19545, 141113, 44356, 79605, 28936, 60259, 84463, 108584, 175033, 34457, 172863,
    222654, 31706, 136097, 19744, 195346, 164601, 137906, 96438, 174270, 96472, 84562, 81208,
    10949, 140469, 82184, 3131, 3253, 24672, 234530, 209873, 142218, 122031, 122060, 244593,
    109468, 136339, 203932, 102620, 127931, 213057, 122180, 253740, 228364, 162519, 29314, 216478,
    163871, 178830, 120286, 14704, 249183, 202554, 209725, 217983, 57128, 256697, 183652, 206936,
    206738, 57402, 104925, 236486, 72310, 220430, 234753, 176165, 76508, 210684]
private theorem eq13 : m10 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -8, -3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [6798]
private theorem eq14 : m10 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, -8, -1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [31753, 22231, 27925, 6811, 25017, 72361, 167119, 44116, 97485, 50296, 50329, 102060, 126870,
    95831, 22469, 188254, 50418, 25177, 40287, 145446, 6980, 31245, 16927, 17016, 44378, 50475,
    169961, 40865, 17316, 64027, 29568, 97839, 124895, 137712, 72694, 229764, 91576, 25589, 31856,
    25103, 164089, 156356, 84352, 97889, 22807, 44356, 96129, 651, 68346, 200636, 18337, 125106,
    84800, 95987, 77001, 65313, 60275, 129261, 25201, 91760, 175019, 24197, 173709, 113028, 8090,
    68052, 64173, 17723, 50966, 115177, 44913, 187382, 7826, 60259, 45194, 168426, 108584, 23216,
    184677, 175033, 7854, 86161, 188299, 775, 28696, 17576, 60224, 170102, 60110, 229279, 183208,
    42352, 24533, 51308, 164112, 164431, 134430, 60064, 10871, 60442, 70877, 92015, 120403,
    167761, 19161, 138092, 169000, 180948, 160339, 51833, 173750, 129610, 164601, 23420, 97940,
    213143, 102705, 162766, 18181, 129831, 190041, 46424, 73162, 125545, 212464, 38944, 34657,
    120975, 25661, 120426, 34754, 45508, 85697, 98282, 92128, 107259, 29987, 163108, 19786,
    195346, 73234, 69471, 137906, 173764, 134348, 241182, 86452, 84562, 73403, 52641, 221364,
    77351, 118749, 238989, 61969, 10416, 20363, 169035, 244593, 73658, 234490, 159155, 54543,
    203932, 203215, 134828, 47616, 103001, 45796, 40565, 246323, 53632, 9453, 197614, 113904,
    54401, 3101, 141310, 23104, 67012, 87932, 122031, 88151, 122060, 127683, 224415, 71623, 54525,
    18712, 173208, 93371, 102948, 228153, 102620, 53324, 99535, 102008, 170562, 169072, 67087,
    19545, 108179, 53463, 96938, 46347, 175373, 35718, 121710, 115800, 216852, 19269, 81789,
    140469, 82184, 47363, 164725, 146684, 147935, 92631, 185135, 100426, 138177, 102423, 10044,
    10058, 154743, 136645, 77395, 204069, 52787, 215977, 9514, 42705, 114599, 85038, 103044,
    106014, 179271, 121556, 109455, 39214, 102584, 159181, 108152, 47187, 195367, 10771, 102652,
    13652, 261304, 113508, 13692, 199222, 165626, 252293, 107411, 201243, 47902, 257801, 253740,
    20982, 114759, 199307, 5161, 255025, 253425, 48093, 216121, 210339, 239737, 196063, 251468,
    191032, 180397, 30354, 235607, 225124, 29314, 225565, 196155, 56379, 263311, 110989, 144029,
    116887, 72089, 111048, 163034, 256406, 30446, 236888, 162847, 131769, 161293, 253899, 104160,
    30490, 108433, 205780, 191240, 131803, 56623, 211658, 202513, 197175, 150663, 179604, 120286,
    147154, 140852, 249183, 151397, 101788, 14815, 216668, 247586, 101443, 227801, 248892, 132468,
    200843, 15173, 136493, 94608, 171974, 57128, 57165, 15282, 67651, 256697, 195252, 210520,
    117384, 63277, 206936, 189404, 226906, 104925, 182793, 107572, 132787, 139729, 72310, 132855,
    256708, 191647, 70175, 186758, 43343, 212119, 63416, 220430, 255224, 189452, 173462, 253572,
    49561, 95222, 196494, 57755, 175097, 220799, 222319, 83698, 172277, 133323, 91209, 76232,
    176165, 156231, 230963, 182016, 189125, 16343, 85508, 33486, 252972, 95625, 95638, 105595,
    242171, 39706, 76508, 133752, 58674, 220264, 85565, 240214, 124491, 33495, 89491, 232226,
    105732, 84095, 50042, 149158, 133922, 198505, 80668, 154540, 159423, 222121, 208729, 149210]
private theorem eq15 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -2, -1) (1, 0, 1) c15
  = m15 := by decide +kernel
private noncomputable def c16 : List Nat :=
  [23972, 77888, 63829, 44141, 6893, 43930, 70667, 68988, 31191, 30912, 44266, 170016, 22718,
    150450, 16888, 225218, 17311, 137409, 25130, 68377, 59287, 101960, 28392, 31427, 234077,
    65018, 17796, 124845, 63939, 100378, 50930, 187713, 81331, 339, 164016, 156707, 167321, 571,
    102069, 18069, 180200, 7106, 80704, 7183, 31988, 73105, 69405, 113047, 33655, 200694, 50947,
    1116, 91683, 170172, 73060, 146794, 179954, 86331, 119194, 25463, 95935, 172863, 52085,
    214375, 138530, 80878, 30978, 138374, 183243, 214754, 88231, 91654, 18413, 17350, 73031,
    173720, 188786, 2058, 45710, 194484, 60961, 19744, 60490, 183539, 102318, 96184, 96472, 45572,
    179884, 192388, 102783, 82283, 87903, 52346, 30193, 31065, 164893, 30212, 10500, 121096,
    74106, 42097, 128888, 122180, 74126, 170640, 81294, 130245, 90748, 64065, 174489, 18043,
    34457, 19070, 198854, 2922, 142108, 19134, 46506, 219159, 86536, 26054, 9872, 118467, 96482,
    230415, 109597, 74229, 82259, 224441, 184286, 102555, 25871, 187957, 92749, 125694, 20221,
    99588, 35522, 121490, 99044, 193269, 69600, 211204, 3490, 32324, 118807, 175965, 93357,
    112404, 176494, 60684, 145724, 69262, 222480, 110508, 251238, 116577, 216395, 241578, 47961,
    241461, 80212, 198088, 216478, 204680, 248314, 131692, 171711, 56630, 72118, 123623, 94241,
    135448, 139453, 207273, 202554, 94381, 262408, 248335, 219850, 144332, 114965, 104812, 263327,
    33115, 132750, 201100, 124003, 172079, 57406, 21637, 239667, 117444, 236486, 98650, 94986,
    218529, 246848, 95068, 202704, 67739, 245018, 166559, 215499, 89079, 95547, 250356, 124417,
    133762, 76663, 259956, 187238, 180512, 133983, 253697, 172719, 223539]
private theorem eq16 : m15 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [6818, 22262, 169390, 63732, 39808, 22382, 68971, 44286, 196879, 45124, 86350, 33647, 2673,
    78634, 18063, 45266, 28091, 44435, 78546, 7165, 17148, 141265, 72408, 68072, 25927, 65952,
    189765, 134127, 92190, 142299, 180129, 106440, 137815, 180164, 44805, 68098, 8540, 185093,
    34814, 192612, 61854, 92969, 91317, 10639, 28619, 124960, 118766, 169393, 81054, 1981, 225140,
    194065, 136097, 102399, 23054, 121381, 89762, 175771, 89871, 80013, 30048, 112558, 108673,
    18729, 24754, 35596, 176258, 176291, 66606, 100825, 65584, 119590, 143476, 209000, 183419,
    161321, 23765, 252204, 245060, 104903, 124037, 247443, 148797, 205173, 182848, 141016, 237558,
    247012, 38418, 135824]
private theorem eq17 : m16 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [22262, 63732, 63792, 22493, 44253, 44287, 283, 38733, 151109, 70693, 7017, 72408, 33601, 27948,
    7165, 17148, 127343, 86350, 168935, 78546, 33647, 120516, 45124, 127407, 29701, 80687, 28554,
    173972, 91800, 140278, 248492, 151014, 72998, 41166, 60159, 134127, 19030, 8540, 92190,
    106440, 76909, 28936, 81443, 91697, 65960, 180164, 203956, 91819, 189765, 1981, 34624, 2000,
    68098, 19174, 170460, 147589, 86631, 81208, 189600, 61854, 142218, 92969, 91317, 127931,
    192646, 107398, 41049, 79605, 28619, 42377, 164260, 108769, 84463, 60335, 18394, 34329, 25721,
    24135, 17907, 66718, 1620, 107211, 182369, 194065, 156764, 46660, 35029, 233928, 10949,
    192555, 79017, 201912, 112558, 136339, 183591, 152113, 93020, 100825, 84773, 141113, 182604,
    143476, 161321, 178830, 94365, 247526, 252204, 245060, 104903, 139829, 156512, 87125, 141016,
    256557, 200051, 202930, 58910]
private theorem eq18 : m16 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [6818, 169390, 127364, 101923, 63765, 22493, 63792, 168386, 196879, 78305, 163660, 44253, 44287,
    115117, 7017, 237573, 70693, 80687, 275, 7165, 17148, 80736, 28091, 27948, 59444, 78546,
    43429, 68819, 28554, 2673, 7798, 120871, 17558, 168935, 102144, 19030, 173972, 84463, 128774,
    66718, 1074, 42377, 91697, 39851, 91819, 248492, 134127, 1981, 183675, 129438, 156764, 19174,
    164587, 86631, 81208, 189600, 35596, 192646, 120516, 76909, 60036, 26372, 28617, 164260,
    22955, 120715, 25927, 24135, 8046, 107211, 102399, 79803, 60526, 46660, 129646, 10949, 130014,
    47416, 197808, 81961, 178468, 69342, 92969, 108673, 234680, 10631, 213056, 18838, 107398,
    11760, 141113, 257845, 182604, 157917, 160922, 199392, 178830, 131920, 94365, 23765, 258431,
    104903, 67725, 87125, 141016, 202890, 200051, 237554]
private theorem eq19 : m16 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [6818, 169390, 101923, 22571, 63792, 68971, 120495, 168386, 163660, 78305, 196879, 44286,
    115117, 7017, 167211, 72408, 24151, 237573, 80687, 59444, 17148, 68819, 80736, 28091, 7165,
    43429, 2673, 79727, 173972, 44805, 141265, 154605, 200094, 66718, 142299, 68072, 76909, 59471,
    42377, 178337, 141691, 8046, 29701, 3029, 34814, 164587, 82469, 243715, 28617, 7798, 164260,
    188640, 65952, 8364, 189765, 118766, 60151, 28757, 1981, 136097, 156764, 102399, 121381,
    175771, 101660, 66431, 192612, 180898, 178468, 92969, 11536, 125367, 24754, 35596, 234680,
    91317, 10631, 100825, 213056, 18838, 208837, 65584, 141117, 110393, 208006, 209000, 153344,
    254180, 131920, 94365, 23765, 104903, 49399, 205173, 210590, 203086, 202890, 76751, 124724]
private theorem eq20 : m16 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [23972, 77888, 50278, 39810, 63792, 63765, 127364, 6847, 44131, 22493, 44253, 31420, 43930,
    150450, 44287, 16940, 31191, 168386, 70667, 44266, 225218, 7017, 80687, 275, 78546, 17148,
    59287, 33601, 65792, 59407, 28554, 27948, 28392, 76909, 120503, 68377, 237573, 151109, 127343,
    127407, 234077, 120328, 100378, 140278, 39851, 17796, 41166, 164016, 42377, 86350, 120871,
    91697, 100404, 18394, 50930, 168935, 248492, 207010, 35267, 41049, 120516, 1074, 167321,
    65960, 168918, 194722, 879, 146794, 59964, 134127, 156764, 50525, 26372, 173972, 7183, 91800,
    34329, 51423, 44891, 91617, 97870, 189765, 95935, 66718, 19030, 182369, 19174, 80878, 164587,
    147589, 147614, 200694, 108806, 8265, 18043, 45124, 84463, 60335, 91592, 113047, 73031, 1971,
    194484, 138530, 232880, 102318, 68494, 98956, 178421, 86631, 81208, 20003, 84934, 113886,
    3490, 209873, 142218, 92969, 18741, 10500, 157385, 127931, 128888, 192646, 141113, 82638,
    60036, 31332, 164260, 91654, 24135, 128770, 218674, 34624, 194073, 46506, 73526, 227433,
    35029, 80936, 129646, 92396, 25828, 81231, 10949, 9930, 109597, 82259, 97646, 87862, 102793,
    109344, 35522, 73965, 193269, 3403, 169529, 69342, 201912, 92928, 82035, 30193, 54174, 24751,
    108673, 32324, 136339, 115777, 53389, 71695, 79481, 107398, 182604, 241461, 263330, 160922,
    199392, 212446, 248314, 161377, 216879, 186389, 178830, 104370, 144332, 132541, 6276, 33133,
    127079, 225180, 196386, 94986, 202704, 67739, 135623, 166559, 215499, 196568, 189503, 140106,
    95547, 163601, 127294, 220991, 187120, 187633, 58812, 202930, 237554, 63721]
private theorem eq21 : m15 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [63732, 22262, 63829, 65018, 31208, 25130, 7106, 51001, 146709, 91973, 19831, 339, 28619,
    140327, 91819, 60159, 214375, 108074, 25463, 198854, 174456, 86331, 170357, 8977, 200104,
    201159, 69600, 100825, 10711, 170640, 216478, 97726, 228513, 14704, 247534, 252204, 132750,
    236486, 246848, 147238]
private theorem eq22 : m21 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [63732, 22321, 22262, 70295, 301, 167684, 65018, 31208, 154576, 51001, 172789, 102199, 146709,
    17241, 44904, 164209, 69026, 176716, 9216, 19831, 189974, 32135, 108074, 339, 100147, 25463,
    203148, 8365, 91819, 60159, 73074, 174620, 174456, 60526, 8977, 201159, 107297, 39143, 108118,
    74041, 10711, 126938, 157944, 131813, 104331, 253363, 252204, 132750, 227085, 216023, 100659,
    246848, 178025, 112291]
private theorem eq23 : m21 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [169390, 22321, 70295, 23953, 301, 31208, 7106, 154576, 119849, 22955, 102144, 17241, 339,
    80736, 164209, 25927, 203148, 64333, 65028, 184707, 45710, 214375, 188816, 19831, 60526,
    108074, 7165, 50947, 91683, 73074, 45763, 174620, 189974, 174456, 101026, 200104, 201159,
    61570, 107297, 147744, 115703, 69600, 170640, 81294, 157944, 106165, 197872, 253363, 238854,
    95145, 218142, 178025, 89367]
private theorem eq24 : m21 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [6818, 169390, 63829, 65018, 7106, 2673, 17558, 102144, 17311, 43429, 28617, 80736, 571, 91819,
    184707, 45763, 52085, 214375, 188816, 60526, 7165, 68072, 50947, 188640, 22955, 91683, 203138,
    107211, 183539, 200104, 61570, 99588, 134786, 11429, 170640, 222480, 157944, 216478, 97726,
    189299, 62870, 131920, 23765, 132750, 238854, 246848, 67725, 240072, 89367, 105639]
private theorem eq25 : m21 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [23972, 16816, 50278, 6818, 169390, 63765, 23953, 127364, 39810, 28430, 22493, 6847, 63829,
    63792, 44141, 44253, 44266, 301, 225218, 17311, 70667, 168386, 7017, 150450, 72816, 80687,
    76909, 72746, 68317, 27948, 28392, 59283, 120579, 237573, 39851, 68377, 7106, 2673, 100378,
    571, 59542, 17148, 120503, 28554, 78546, 50947, 164016, 80736, 42377, 7798, 64333, 7165,
    124845, 108806, 1074, 188640, 168935, 194722, 134127, 156764, 60036, 26372, 28617, 184707,
    102144, 162307, 19030, 45370, 35303, 100837, 45393, 182369, 214375, 29653, 60526, 11760,
    50525, 41049, 43429, 173972, 7183, 18043, 164260, 22955, 33687, 756, 24135, 113047, 248492,
    73060, 128774, 66718, 60896, 99408, 99483, 174620, 183675, 232880, 188816, 60490, 86331,
    164587, 102318, 183784, 201159, 11429, 10500, 35596, 192646, 79481, 18838, 170640, 68675,
    69391, 189765, 95935, 107211, 19117, 66740, 46506, 73526, 102399, 19174, 45991, 189974,
    174456, 183539, 96452, 129646, 25828, 81208, 200104, 61570, 10949, 9930, 69342, 93300, 192450,
    70421, 125811, 31065, 54174, 214754, 70448, 234680, 115777, 24477, 99751, 53379, 213056,
    38688, 107398, 77424, 10800, 176910, 222480, 110393, 181464, 182604, 131399, 160922, 197872,
    5497, 204680, 199392, 203117, 178830, 131920, 104370, 23832, 172079, 196386, 238862, 202890,
    89367, 105639, 187165, 150443, 237554]
private theorem eq26 : m15 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [39792, 22571, 16940, 33946, 43930, 30912, 84335, 151831, 91838, 35315, 50367, 127343, 33601,
    1971, 45763, 68072, 120516, 19594, 164545, 151160, 99588, 118807, 186389, 113117, 144332,
    132750, 33133, 37838]
private theorem eq27 : m26 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [67959, 39792, 77888, 70295, 16940, 59491, 31420, 17796, 43930, 119849, 41166, 97629, 17241,
    17279, 22540, 120516, 127343, 33601, 184173, 65028, 1971, 164545, 178421, 80936, 60546, 11609,
    122103, 86794, 253363, 202704, 67739, 76793]
private theorem eq28 : m26 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [67959, 39792, 70295, 16840, 33946, 16940, 22390, 22569, 33601, 59491, 91838, 151831, 50367,
    68845, 65340, 99017, 17241, 187743, 120516, 1007, 60306, 65028, 2157, 164545, 80936, 11609,
    86794, 253363, 27637]
private theorem eq29 : m26 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [39792, 107138, 16840, 33946, 22390, 22569, 1007, 151831, 35315, 59491, 50367, 68845, 91838,
    2157, 119802, 119851, 99017, 182454, 187743, 120516, 60306, 44795, 45348, 164545, 137629,
    99588, 82449]
private theorem eq30 : m26 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [23972, 16816, 6818, 169390, 33946, 63765, 107138, 63829, 22390, 44153, 22493, 44141, 22571,
    63792, 44266, 44253, 163660, 50367, 78305, 168386, 80687, 196879, 63939, 7017, 170016, 7330,
    59287, 68317, 17311, 76909, 59444, 80704, 30912, 68819, 571, 28091, 227376, 70330, 237573,
    167211, 124845, 81331, 42377, 68377, 7798, 91838, 33687, 84335, 78734, 65018, 50947, 173972,
    18043, 50930, 44795, 51428, 8364, 174242, 194722, 162307, 66718, 35303, 35315, 51811, 43429,
    7106, 26368, 28617, 80736, 188640, 73105, 8046, 173720, 19030, 151831, 156764, 214375, 196925,
    192450, 140397, 7165, 59471, 1074, 2673, 164260, 22955, 24135, 113047, 189765, 200094, 45348,
    99477, 183675, 102399, 60526, 183539, 175771, 183784, 99563, 101660, 179375, 241508, 142299,
    3766, 194781, 70421, 243715, 99751, 10680, 141144, 68072, 64069, 174489, 45243, 118434,
    107211, 176796, 43966, 19744, 138374, 141892, 92396, 25828, 46127, 66872, 9990, 47416, 157452,
    73879, 3268, 99588, 173092, 107821, 134786, 180898, 178468, 30193, 31065, 24750, 234680,
    145724, 44057, 213056, 18838, 176910, 47262, 222480, 100568, 110393, 108328, 233404, 211559,
    208006, 204680, 139287, 254180, 135448, 131920, 202554, 94365, 144403, 15198, 108470, 23765,
    258427, 37655, 250307, 104903, 15433, 37838, 249307, 38155, 202890, 187238, 124724, 124786]
private theorem eq31 : m15 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [6893, 59491, 31191, 22718, 225218, 70667, 25472, 101960, 29208, 1007, 137409, 200694, 108806,
    164016, 1116, 52085, 40426, 24151, 986, 140258, 100378, 64333, 95935, 60875, 60896, 34814,
    102069, 27975, 178337, 180200, 151021, 46506, 121381, 183243, 66431, 47394, 20221, 81905,
    192612, 11536, 164893, 261668, 116499, 104812, 145194, 105639, 259956]
private theorem eq32 : m31 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [127364, 28430, 31191, 22718, 225218, 39810, 43930, 28554, 70667, 120579, 101960, 120503,
    108806, 164016, 167321, 59542, 168935, 124902, 52085, 54292, 200694, 1116, 39851, 248492,
    128774, 60896, 19174, 69391, 102069, 27975, 100378, 180200, 95935, 59964, 134127, 46506,
    129438, 79803, 183243, 81208, 10949, 189600, 214754, 107398, 11760, 77424, 197872, 199392,
    186389, 178830, 196386, 105639]
private theorem eq33 : m31 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [127364, 30865, 39792, 16840, 23953, 225218, 39810, 59491, 28554, 70667, 50380, 120503, 1007,
    7973, 124902, 64333, 54292, 97629, 17065, 40426, 63858, 68786, 108806, 164016, 39851, 248492,
    126841, 11760, 140258, 100378, 19174, 189600, 81905, 192612, 11536, 18690, 214754, 107398,
    77424, 69391, 181464, 197872, 199392, 178830, 202541, 196386, 230345, 211125]
private theorem eq34 : m31 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [167720, 30865, 63758, 6893, 16840, 39810, 59491, 70690, 44179, 31203, 50380, 60306, 50716,
    59887, 25166, 227337, 40426, 63858, 1007, 24151, 60303, 248492, 64333, 80796, 45284, 47394,
    17065, 164016, 1116, 140258, 180198, 151021, 23483, 102764, 81905, 192612, 11536, 212423,
    239897, 261668, 116499, 197872, 201612]
private theorem eq35 : m31 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [169390, 44141, 63758, 72383, 24060, 50329, 68971, 6893, 31191, 158463, 40426, 22718, 59430,
    193028, 59491, 163994, 167211, 17311, 196879, 40287, 59174, 59287, 63939, 167790, 187743,
    72408, 33588, 68819, 78667, 65786, 81331, 59399, 44378, 65018, 59471, 25367, 174489, 120795,
    60054, 1337, 44859, 73113, 120870, 25463, 34060, 120565, 28091, 141691, 180762, 101978,
    184698, 41007, 7674, 91683, 71033, 146671, 28471, 25927, 72782, 34081, 40493, 1116, 42412,
    44563, 72863, 44485, 7431, 80733, 64065, 77001, 80704, 17617, 45243, 59591, 101960, 159746,
    178337, 91748, 42352, 184677, 60736, 7183, 70330, 65313, 17743, 141265, 51192, 87433, 120658,
    216240, 189765, 34493, 196896, 43946, 17851, 43506, 113028, 23236, 84517, 8046, 189148, 72984,
    154605, 8237, 2673, 156601, 189833, 179125, 44805, 189199, 96406, 775, 18337, 79570, 38656,
    149995, 51681, 45710, 174297, 212464, 155334, 46516, 19612, 176778, 89757, 86285, 18953,
    162325, 60803, 76954, 45319, 64217, 188786, 194484, 159779, 92017, 198873, 34749, 120961,
    73777, 102399, 52100, 65236, 120426, 138100, 81613, 34814, 89762, 81634, 121404, 96472, 71080,
    38750, 145621, 237463, 64194, 170429, 9072, 176703, 1599, 125470, 19070, 172881, 141919,
    169060, 113611, 142108, 112870, 136822, 174305, 155821, 167761, 40040, 101003, 45981, 125313,
    121381, 175771, 84877, 99261, 207212, 46697, 98956, 141892, 183243, 192555, 233067, 89893,
    47394, 113904, 224441, 184278, 96589, 66898, 77362, 77393, 121452, 147800, 100516, 3961,
    197590, 47181, 108169, 141144, 130245, 31685, 179433, 45348, 2131, 176798, 184996, 73234,
    70775, 89847, 25808, 192515, 176858, 9402, 61619, 167988, 211253, 164725, 20122, 102764,
    197614, 11832, 79660, 185135, 84974, 47457, 10044, 157307, 182287, 141310, 134755, 73907,
    10181, 196945, 127497, 67012, 3827, 175336, 183334, 42705, 105981, 192612, 208816, 194781,
    62007, 240243, 32684, 185406, 121035, 156636, 31065, 86774, 53237, 109501, 93380, 18801,
    176291, 107076, 9580, 90165, 43563, 11732, 46317, 169099, 208837, 65584, 74153, 53473, 121710,
    141117, 45796, 212323, 155348, 66431, 81789, 175149, 232902, 129966, 142299, 222414, 140505,
    197808, 96604, 35436, 179754, 73879, 93253, 242797, 81892, 66959, 9464, 151048, 52825, 79069,
    179540, 164973, 164982, 3389, 3442, 225450, 256251, 137922, 11536, 82469, 109447, 32326,
    108564, 234490, 203732, 35615, 106797, 243715, 73676, 53283, 69691, 228153, 74106, 159502,
    73456, 53404, 4097, 141130, 93132, 115514, 53597, 190173, 211281, 146982, 23104, 185176,
    88231, 71656, 44049, 35671, 122225, 115855, 185461, 130362, 254656, 103172, 220640, 86826,
    205808, 259370, 260095, 198962, 74504, 170882, 82739, 246401, 254841, 237550, 214858, 118564,
    242389, 150384, 177051, 262611, 160503, 109775, 261116, 4359, 109855, 242851, 177077, 170999,
    229739, 227519, 185625, 254276, 88512, 149952, 130793, 248417, 160607, 201630, 250292, 114692,
    244255, 39431, 229312, 180583, 217642, 263348, 122575, 160139, 248784, 254789, 79168, 219477,
    244137, 88716, 74832, 210971, 208936, 260111, 122756, 137654, 127050, 31605, 152791, 36672,
    219613, 160229, 88890, 190863, 222480, 103755, 100568, 261668, 116507, 119590, 228903, 107842,
    110508, 118060, 186004, 197870, 261680, 186047, 36735, 239308, 216164, 260254, 239325, 255040,
    119512, 245661, 242287, 143457, 216416, 187518, 162495, 215263, 253858, 251772, 159922,
    179594, 171502, 169680, 48269, 171507, 240571, 198088, 103930, 255402]
private theorem eq36c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [239241, 254550, 162511, 171544, 211498, 165820, 237844, 244649, 252627, 158134, 254337, 247907,
    21308, 67437, 123062, 241910, 204680, 99966, 37122, 209000, 140830, 246633, 208057, 131692,
    167571, 253780, 153344, 177573, 48529, 69971, 117010, 212882, 117039, 144151, 5711, 263028,
    216784, 246021, 94170, 62813, 101878, 48766, 120286, 69999, 177689, 117095, 236923, 188131,
    139548, 137197, 262408, 186461, 75563, 112683, 216683, 236130, 204940, 175227, 191345, 204948,
    171869, 153572, 101422, 80531, 28306, 63111, 80557, 94493, 230148, 243563, 208204, 221178,
    123676, 201216, 211813, 43242, 132468, 117330, 132485, 150834, 6234, 104722, 112795, 114965,
    148775, 119332, 118981, 254436, 249727, 114911, 23765, 176455, 94720, 30606, 57181, 254466,
    57293, 15355, 262849, 219928, 249789, 250855, 156085, 72248, 30609, 124003, 172079, 135574,
    208396, 202696, 226922, 166476, 76000, 111622, 72310, 57502, 37838, 124135, 156144, 98660,
    6657, 154161, 212119, 257411, 220091, 246848, 220430, 205173, 191755, 261575, 135614, 154279,
    87072, 173482, 160178, 236604, 144826, 254607, 77808, 57838, 162638, 140086, 148879, 218156,
    223346, 180700, 215520, 262940, 197679, 231271, 186896, 176165, 49718, 30702, 251568, 199918,
    215621, 249811, 16046, 255777, 95303, 114105, 188549, 16107, 235424, 124296, 16174, 67813,
    230290, 49947, 166792, 58246, 105533, 89237, 31635, 174968, 258037, 183115, 230327, 233142,
    33486, 256299, 226241, 201534, 95657, 145194, 259092, 95674, 259113, 254509, 187238, 237558,
    240875, 85597, 263365, 247042, 80668, 263384, 89637, 203841, 95757, 76831, 220349, 208729]
private theorem eq36c450 : m36c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -2, 1) (1, 0,
  1) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -2, 1) (1, 0, 1)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [30841, 72361, 77888, 16847, 29346, 126891, 30862, 117520, 97493, 39808, 38543, 40862, 126870,
    16888, 146628, 6958, 228, 28164, 212454, 30920, 16992, 172721, 38516, 22643, 44435, 44266,
    68786, 25252, 42040, 17268, 167838, 78734, 31415, 29572, 164011, 59237, 29145, 17193, 90673,
    102103, 150476, 170080, 23022, 200664, 187759, 234028, 31789, 115043, 65844, 17448, 70920,
    44620, 65195, 179954, 44286, 18204, 115117, 25489, 118766, 8329, 60175, 140244, 129340, 28643,
    44605, 117537, 69106, 7956, 1166, 96043, 24151, 114280, 167862, 159576, 170116, 60201, 31988,
    44913, 81485, 63961, 8001, 81153, 25644, 189647, 51475, 68085, 28617, 19598, 65143, 128600,
    146444, 18885, 41231, 33754, 1229, 193583, 59887, 91436, 125293, 219159, 51835, 119194, 26372,
    79713, 17978, 187383, 1826, 81670, 77011, 189231, 102320, 115357, 78021, 183040, 136097,
    142138, 29986, 98031, 213245, 92352, 92410, 214739, 193269, 178468, 3622, 203195, 3635, 39295,
    60042, 22940, 1034, 18043, 986, 59652, 77125, 120831, 9640, 81507, 3674, 19134, 46537, 65436,
    134319, 198742, 150032, 195347, 26575, 173750, 125619, 182260, 79592, 85701, 151990, 160087,
    127610, 170372, 73439, 98789, 147691, 180969, 82379, 54449, 69614, 115600, 127896, 145694,
    43990, 173118, 190311, 11421, 26837, 28153, 54034, 4000, 102894, 39165, 122036, 151242,
    147979, 18729, 24754, 35596, 53226, 53256, 176258, 90155, 53359, 38688, 62095, 77464, 93449,
    164018, 31354, 914, 19649, 85693, 78428, 8540, 241186, 141385, 155137, 118467, 115501, 179375,
    66816, 9914, 194745, 81800, 96529, 46847, 47424, 11029, 183292, 61684, 185039, 102793, 194232,
    183269, 187941, 114519, 86710, 109287, 147789, 114569, 3268, 53796, 2447, 88109, 92792, 9479,
    68172, 99044, 53943, 151188, 11938, 96847, 128987, 19385, 92905, 115436, 164634, 34875,
    125727, 10316, 11388, 3490, 115633, 54006, 39176, 69362, 218385, 54120, 125367, 54515, 11567,
    109468, 53215, 54535, 112404, 185063, 35647, 122096, 10639, 12065, 92511, 2602, 78381, 74126,
    216345, 217045, 82602, 81294, 115674, 108200, 35718, 77996, 20480, 96389, 20498, 12131,
    220657, 259981, 54843, 116058, 236706, 207523, 136414, 214903, 122481, 130752, 83023, 135094,
    165330, 135984, 12877, 152490, 110065, 142783, 20621, 260720, 122547, 148217, 178637, 254965,
    110104, 135188, 246455, 219460, 240444, 207735, 20754, 148362, 122783, 88853, 55615, 4938,
    219598, 202554, 250234, 243234, 80437, 224126, 37500, 117271, 176367, 226836, 210467, 259856,
    217274, 182729, 72200, 123782, 254701, 169927, 123831, 6387, 94820, 181816, 153780, 68535,
    75902, 225001, 75983, 75992, 111653, 49238, 106317, 212108, 245463, 91208, 57876, 231136,
    160199, 254609, 21733, 105388, 124184, 186988, 95397, 95415, 16212, 191890, 261828, 70226,
    166827, 178175, 263398, 133709, 148997, 90569, 149045, 221066, 76751, 203089, 124710, 162210,
    162251, 84318, 238706]
private theorem eq37 : m36 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -4, 3) (1, 0, 1) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [44104, 16804, 22217, 22231, 22397, 28401, 33967, 167157, 118213, 76855, 68375, 63825, 126789,
    22382, 44469, 59274, 6923, 27925, 17212, 17051, 68978, 40501, 18177, 29407, 33601, 50703,
    238663, 29668, 40243, 29200, 59989, 51116, 108863, 206488, 117802, 194503, 8933, 140483,
    93357, 29465, 95987, 173983, 91863, 29472, 18912, 78634, 137719, 68442, 41069, 119375, 125180,
    136805, 32419, 19705, 38798, 154638, 134322, 109127, 41294, 41479, 184304, 74053, 198843,
    103230, 241880, 36353, 36617, 252597, 139918, 30624, 58107]
private theorem eq38 : m37 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [22231, 22382, 179035, 27925, 6923, 68375, 68978, 63829, 76851, 17280, 59274, 28047, 7093,
    18181, 571, 84352, 59989, 97540, 72694, 7611, 59188, 44469, 50703, 189702, 72726, 70347,
    29668, 194708, 40243, 29465, 33601, 51116, 73150, 18912, 44649, 141765, 50716, 40634, 119989,
    8933, 29208, 1211, 91863, 87669, 91654, 188667, 84638, 43420, 220844, 194044, 73103, 135981,
    125180, 32419, 19705, 73805, 134322, 183539, 80886, 121412, 32060, 3174, 93357, 47649, 137719,
    41069, 73060, 247462, 119375, 136805, 38798, 172819, 53708, 190191, 41479, 42673, 107335,
    113468, 179271, 74053, 151282, 10688, 225766, 209915, 241880, 128127, 219794, 219850, 234588,
    146156, 139672, 219961, 140979, 252218, 205541]
private theorem eq39 : m37 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [22231, 22382, 197483, 179035, 139, 121, 44116, 68978, 63829, 22571, 44231, 7106, 18181, 81456,
    68072, 571, 6980, 180711, 592, 189702, 136325, 192209, 135880, 124845, 44356, 17723, 45032,
    44649, 182961, 50716, 194708, 73060, 40634, 84528, 119989, 17016, 29208, 1211, 43420, 7374,
    73022, 194044, 51973, 19705, 179497, 45473, 24668, 41273, 3174, 125763, 35120, 93357, 120760,
    97540, 229279, 192285, 180794, 60960, 25673, 179154, 183539, 8933, 121412, 92376, 99563,
    86649, 41479, 145580, 134786, 114599, 71294, 197789, 18678, 179271, 234680, 151282, 10688,
    108179, 47649, 74191, 114660, 83048, 241880, 41631, 128127, 62464, 219850, 186561, 104825,
    225531, 219961, 58107]
private theorem eq40 : m37 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [44104, 187297, 197483, 6812, 179035, 137407, 76855, 167157, 63825, 68375, 126789, 44231, 59274,
    252, 40501, 7107, 180711, 44469, 22638, 59322, 6934, 78213, 91838, 29668, 17051, 38897, 29407,
    137719, 182961, 194708, 50337, 225596, 29208, 7374, 17016, 7635, 44649, 176626, 73103, 136321,
    184834, 135981, 80886, 8933, 29467, 95876, 28070, 95974, 17723, 188667, 73022, 229279, 119375,
    125180, 136805, 119989, 19705, 189867, 19209, 122313, 164489, 24668, 23400, 221019, 179238,
    20108, 120024, 3174, 19343, 109127, 3289, 99612, 234680, 198843, 11651, 47623, 10680, 113502,
    47649, 194282, 74191, 39327, 128127, 252597, 241921, 173836, 104666, 225531, 241363, 205114,
    58107]
private theorem eq41 : m37 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [31753, 72361, 167119, 22231, 27925, 22382, 44116, 126891, 22307, 68978, 168359, 50296, 126870,
    50418, 63829, 145446, 135880, 44286, 228, 16888, 30920, 17016, 44435, 59444, 192209, 44266,
    29572, 22807, 29208, 84375, 31789, 84352, 18926, 7611, 24550, 124895, 141765, 16992, 44649,
    25472, 571, 34154, 50930, 44605, 914, 118766, 30958, 34457, 137795, 59237, 97540, 183208,
    194708, 29701, 169393, 7106, 68085, 24151, 170102, 233188, 170172, 7826, 179954, 44356, 60201,
    164016, 125106, 65952, 91760, 18181, 96043, 31988, 120760, 44913, 129261, 17873, 80791, 66323,
    26368, 129332, 193599, 65844, 115177, 18371, 60013, 108584, 65987, 73060, 45654, 52085, 23054,
    1211, 59831, 141261, 2058, 61453, 113329, 222632, 164431, 19134, 183040, 34657, 80886, 109227,
    74229, 164840, 238989, 77996, 31332, 95991, 33683, 175033, 98197, 2111, 130160, 70877, 2922,
    99477, 136097, 219159, 51833, 173750, 45508, 183539, 85697, 160087, 213143, 86452, 92352,
    182401, 98789, 35878, 34901, 20378, 218385, 151242, 109468, 176494, 10639, 145724, 19545,
    3622, 10771, 81294, 35718, 140397, 212810, 124845, 28619, 229279, 34641, 114459, 61468, 46537,
    125293, 71261, 163108, 185093, 138374, 141385, 155137, 98274, 241182, 118467, 179375, 73403,
    101133, 47363, 170502, 82283, 102793, 192426, 119557, 114559, 190086, 172947, 125694, 99588,
    68154, 23509, 99044, 69600, 151188, 96847, 43696, 92905, 134786, 197789, 3490, 118749, 115633,
    61885, 11971, 216316, 237269, 3526, 179271, 107372, 54515, 18729, 24754, 35596, 93357, 53226,
    54543, 180921, 34918, 112404, 93371, 90155, 151282, 10688, 108179, 74126, 203195, 217045,
    77464, 112461, 103001, 131103, 171378, 107411, 195118, 47961, 193371, 36802, 211382, 171443,
    96994, 256864, 48134, 99909, 179827, 14074, 131481, 211481, 245916, 110834, 242483, 116786,
    143831, 228424, 223003, 211523, 139287, 30446, 254180, 198683, 191267, 62787, 207273, 202554,
    80437, 104442, 219850, 15267, 123831, 209016, 94787, 6387, 197726, 94820, 206693, 194580,
    128336, 209040, 68535, 199700, 161697, 219961, 105008, 111653, 70175, 43343, 49399, 176149,
    196605, 233017, 91225, 189127, 144967, 252972, 148997, 21920, 105595, 259956, 76751, 124615,
    133922, 50233, 84318, 89659]
private theorem eq42 : m36 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [30845, 16847, 29346, 77888, 6811, 146628, 30862, 31415, 97839, 39808, 212454, 42040, 7093,
    72694, 17038, 187759, 115117, 234028, 65143, 23022, 68377, 234073, 804, 149971, 81153, 28047,
    18204, 1229, 170116, 119194, 7956, 167321, 59653, 18063, 120831, 187383, 8329, 128600, 134322,
    79592, 23432, 29465, 97889, 68072, 78734, 79727, 59989, 986, 114280, 78634, 59887, 66066,
    247462, 134319, 107752, 170372, 32060, 194745, 185039, 30048, 33838, 69326, 53943, 145695,
    28153, 4000, 39176, 69362, 147979, 176258, 217186, 38688, 216345, 82602, 219794, 57073,
    146156, 195012, 75983, 75992, 49238, 212108, 140979, 263398, 205541, 124710, 234394]
private theorem eq43 : m42 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [25017, 97485, 6811, 29346, 77888, 139, 43930, 137409, 39808, 146628, 97839, 150450, 225218,
    7165, 64027, 72694, 50475, 59653, 115117, 16927, 31427, 17796, 25589, 60224, 95935, 29145,
    96215, 45266, 6980, 102069, 17316, 78634, 18063, 175019, 200707, 68377, 134430, 17723, 60259,
    114272, 25201, 651, 180164, 51448, 146794, 163698, 1981, 31706, 200694, 167321, 234077,
    180200, 34314, 128600, 169564, 194065, 45900, 73345, 92560, 30048, 96641, 61854, 234680,
    176258, 97889, 68072, 18204, 119194, 50947, 986, 91654, 84800, 9153, 60961, 8540, 19786,
    195346, 129610, 89871, 192388, 109597, 96529, 78075, 10065, 33838, 92749, 100496, 234530,
    190309, 122339, 244593, 60700, 203215, 122180, 88303, 255039, 119485, 80212, 56360, 111048,
    57165, 252204, 132750, 201100, 182793, 166559, 218109, 141016, 95547, 135824, 76801]
private theorem eq44 : m42 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [23972, 6818, 25017, 6811, 77888, 101923, 22571, 97485, 120495, 102060, 170016, 16927, 150450,
    163660, 225218, 97839, 72694, 651, 44227, 115117, 50475, 102069, 64027, 169961, 40865, 25201,
    68346, 66718, 95935, 7165, 17316, 43429, 68377, 17723, 50966, 79727, 17576, 60259, 81456,
    59887, 8329, 200094, 167321, 120715, 175019, 23022, 162307, 60442, 19705, 60960, 54401, 3101,
    234680, 79846, 97889, 78734, 79605, 134430, 200694, 50947, 164260, 986, 84800, 180200, 174242,
    113047, 146824, 125545, 195346, 98031, 96184, 86536, 101660, 194745, 140469, 243798, 93207,
    10065, 92749, 81905, 100496, 180898, 169035, 147816, 244593, 164893, 102929, 53215, 10531,
    13692, 110393, 253740, 255025, 80212, 123554, 233663, 206936, 104903, 182793, 256708, 258586,
    189042, 124724]
private theorem eq45 : m42 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [197483, 29346, 139, 70690, 30862, 39808, 22571, 102060, 97493, 146628, 163660, 167838, 44231,
    38516, 7165, 703, 64027, 59652, 44668, 121, 6980, 118285, 115117, 17932, 112940, 180711,
    17316, 17193, 7956, 18901, 22940, 72798, 118434, 174242, 8329, 804, 189647, 29145, 81456,
    200707, 127800, 17723, 79713, 50922, 182961, 65143, 170116, 23022, 155372, 125256, 78734,
    42040, 79605, 50966, 736, 51364, 792, 59887, 162307, 34960, 19705, 60960, 179154, 69326,
    96641, 121517, 11421, 234680, 68786, 68072, 119194, 986, 120715, 7725, 187383, 194722, 51567,
    8540, 195346, 98031, 45473, 79592, 127610, 102705, 170372, 51600, 66816, 86649, 10958, 251006,
    88072, 194745, 46847, 221364, 243798, 93207, 84983, 92706, 47558, 96658, 147691, 28153, 43757,
    147979, 244607, 53215, 10531, 230858, 122096, 19528, 10680, 74191, 108192, 79846, 96389,
    249020, 81085, 255039, 110566, 126233, 169803, 227155, 99115, 254701, 104767, 233663, 175097,
    176132, 189042, 178175, 133709, 40738]
private theorem eq46 : m42 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [31753, 167720, 23972, 167119, 27925, 44116, 95839, 107138, 97493, 121, 102060, 50296, 126870,
    22571, 38481, 70690, 50406, 7017, 136253, 6980, 17016, 78305, 167838, 145446, 44231, 163660,
    50380, 50418, 44266, 63829, 7165, 64027, 22807, 40920, 40865, 140258, 68072, 59237, 651, 7330,
    124895, 571, 17316, 703, 50716, 30912, 65830, 918, 78734, 68346, 228, 59444, 24151, 38516,
    44356, 50966, 72798, 31281, 118434, 64333, 192228, 112940, 125106, 174242, 51364, 194722,
    194708, 23022, 192209, 28072, 1007, 170102, 65987, 59887, 65143, 7826, 34457, 42472, 180711,
    41231, 118285, 45032, 164260, 108584, 51428, 28696, 52085, 26368, 79727, 7798, 120760, 60259,
    113181, 229279, 175033, 2196, 86452, 26054, 88072, 54350, 70421, 43757, 124845, 95962, 79605,
    60201, 38606, 50947, 17723, 31332, 44965, 129332, 1211, 986, 115177, 65952, 28757, 60442,
    2058, 151831, 129520, 99477, 214375, 71261, 19744, 195346, 51833, 98031, 45473, 51600, 101133,
    130014, 115535, 93207, 192426, 99035, 47558, 152153, 66529, 115633, 35120, 169035, 234680,
    170632, 18181, 31988, 193599, 120715, 151021, 200094, 162307, 98197, 130160, 114354, 26470,
    196925, 248396, 19209, 183539, 97940, 101073, 241182, 118467, 101089, 46127, 86649, 136795,
    23483, 194745, 66872, 194596, 221364, 47416, 147921, 190191, 243798, 157452, 54401, 3101,
    102815, 96622, 35455, 30064, 147789, 114559, 114569, 190086, 96658, 54428, 99588, 81905,
    53821, 89984, 29720, 23509, 68172, 69600, 66233, 134786, 121517, 19423, 85068, 53075, 164840,
    82035, 97685, 106014, 147979, 30193, 244607, 73658, 254776, 93357, 53215, 114219, 10531,
    180921, 93371, 122096, 110393, 165626, 219634, 107411, 195114, 36786, 36802, 253425, 215242,
    48093, 48134, 157982, 207893, 179827, 14074, 263100, 116786, 159684, 37030, 56379, 208006,
    139287, 14779, 202554, 14815, 113130, 153475, 177758, 248339, 183949, 258812, 171877, 219850,
    208229, 15267, 210520, 101822, 107009, 181816, 117399, 29075, 205056, 206739, 104903, 182793,
    49399, 252404, 175097, 249307, 176132, 241759, 196605, 49781, 189127, 189042, 83978, 147287,
    235498, 205417, 149041]
private theorem eq47 : m36 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [16816, 126891, 68978, 22307, 120495, 6826, 339, 39808, 168359, 107658, 29145, 29572, 17268,
    187759, 25472, 44605, 91760, 25166, 44435, 17193, 227376, 68450, 118766, 170217, 66323, 61453,
    7956, 18901, 96012, 91830, 33683, 63961, 170172, 45654, 136097, 127610, 47424, 176272, 189647,
    63858, 18371, 736, 155372, 25661, 193687, 23054, 198742, 150032, 109227, 251006, 182401,
    52209, 170502, 183292, 102793, 187941, 86710, 84983, 187455, 79017, 32561, 115620, 149449,
    216316, 54515, 53226, 176494, 20876, 241475, 256864, 227155, 132289, 148851, 144967, 215741]
private theorem eq48 : m47 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [72361, 97485, 31771, 16816, 126891, 22231, 22390, 22307, 120495, 68978, 6818, 170016, 70667,
    29572, 16927, 97839, 50930, 169961, 173972, 189758, 25472, 76909, 129261, 227376, 91760,
    66718, 168386, 43429, 134430, 200694, 91830, 113047, 118766, 175019, 52527, 50367, 68085,
    27975, 18371, 59831, 33687, 25209, 180200, 31875, 60110, 183208, 183675, 25661, 43966, 150032,
    109227, 213143, 182403, 140469, 11144, 24750, 53226, 131920, 94365, 104812, 210590, 156231]
private theorem eq49 : m47 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 24 m49 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [72361, 33946, 31771, 50278, 16816, 63765, 63792, 22390, 97485, 6818, 107658, 39810, 97839,
    44179, 31203, 16927, 76909, 173972, 227376, 168386, 25166, 43429, 60013, 189758, 50583, 66718,
    9998, 1074, 27975, 91838, 33687, 60303, 180198, 113047, 66740, 174620, 52527, 50367, 63858,
    45612, 188640, 24329, 18371, 60110, 80796, 115196, 25661, 156764, 193687, 10958, 52209,
    140469, 115620, 11435, 24727, 112530, 54525, 24750, 61187, 53226, 108328, 234552, 15135,
    201612, 206768]
private theorem eq50 : m47 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [50278, 31771, 16816, 126891, 120495, 22307, 6826, 39808, 77904, 107658, 187759, 25166, 17268,
    326, 44605, 33572, 43921, 352, 96012, 7289, 227376, 25187, 7635, 189758, 66718, 170217,
    173741, 52527, 168386, 17193, 7956, 1047, 91838, 60303, 45930, 201767, 187455, 82487, 31203,
    50367, 17065, 189647, 63858, 76909, 18901, 27975, 60765, 18371, 59831, 60013, 180198, 60110,
    736, 8144, 80796, 45737, 193687, 127610, 10958, 251006, 182401, 52209, 183292, 187941, 134587,
    99614, 115620, 24750, 61187, 10517, 20876, 234552, 246053, 94455, 206768, 105161]
private theorem eq51 : m47 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [167720, 50278, 77888, 39808, 126891, 107138, 228, 97493, 117520, 6980, 121, 102060, 22571,
    114164, 25166, 63829, 38481, 179035, 120537, 41054, 38516, 64983, 38543, 44435, 17268, 167838,
    70690, 44231, 44358, 164011, 30920, 16992, 189647, 68786, 31909, 17193, 78734, 43398, 50406,
    50418, 68072, 28164, 592, 192209, 180711, 64027, 40920, 45032, 140258, 7956, 24151, 44649,
    571, 50716, 187759, 28110, 63858, 188667, 124895, 72946, 81153, 79605, 118285, 68085, 65175,
    155715, 174242, 51364, 28070, 18901, 50966, 129340, 91830, 97540, 59652, 134154, 44605, 72428,
    69106, 167268, 194708, 164018, 96012, 918, 7657, 120831, 70920, 159576, 112940, 73103, 23022,
    41231, 96043, 176626, 51428, 736, 118434, 187383, 59887, 173686, 60175, 60201, 60042, 17723,
    7374, 73022, 51294, 107187, 229279, 65143, 8307, 152153, 95974, 26368, 79713, 7635, 61297,
    136325, 81670, 189231, 192285, 180794, 119989, 170217, 155372, 197973, 129520, 2196, 198742,
    78057, 20108, 61680, 115420, 53728, 185341, 69600, 115600, 121517, 98214, 122038, 151242,
    100543, 24116, 120760, 986, 1826, 203476, 135971, 129500, 9640, 115357, 1554, 2058, 2077,
    92069, 99477, 60960, 25673, 46574, 142138, 19201, 39012, 51835, 45475, 24668, 41273, 85701,
    127610, 8933, 92292, 99563, 147921, 73439, 187941, 201767, 3223, 147789, 114559, 114569,
    69555, 92706, 69326, 92463, 68172, 193269, 96847, 26261, 102894, 126916, 147979, 254776,
    93357, 17978, 28617, 193599, 41210, 78021, 112478, 134453, 23285, 162307, 146844, 130160,
    122276, 52077, 65436, 138092, 150032, 179154, 98031, 182260, 8598, 79590, 97940, 98288,
    115501, 74207, 86649, 10958, 251006, 182401, 54350, 52209, 101133, 194745, 81800, 115535,
    183292, 61711, 79809, 243798, 157452, 120024, 35360, 194232, 183269, 107957, 114519, 86710,
    84983, 69229, 96641, 47069, 41479, 9479, 180969, 82379, 29712, 53943, 66233, 125727, 114599,
    180898, 71294, 190309, 197789, 178468, 115620, 118745, 28153, 18678, 149449, 115633, 125763,
    125802, 125367, 24754, 102929, 61187, 53215, 54543, 10531, 234680, 24797, 122096, 209625,
    220657, 4154, 114644, 74628, 114660, 74667, 236706, 239877, 165209, 122481, 109968, 83048,
    232379, 263418, 142783, 178637, 135146, 41631, 241054, 171193, 219460, 240444, 245292, 128127,
    83286, 217776, 20876, 131103, 249020, 107411, 81085, 114748, 250068, 188583, 194189, 257510,
    152989, 110566, 48134, 158027, 14074, 242483, 224630, 204662, 228509, 208006, 231479, 238474,
    256040, 262569, 14603, 262694, 80437, 113130, 177756, 183949, 63025, 132152, 235084, 208191,
    135479, 256683, 211773, 224935, 144443, 107552, 104825, 123831, 238790, 6387, 6410, 234588,
    197726, 94820, 181816, 29075, 206739, 114190, 205114, 225001, 206768, 140901, 148851, 135665,
    172290, 231136, 178110, 262825, 160199, 21733, 85468, 58107, 166801, 208599, 89271, 149045]
private theorem eq52 : m36 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, -4, 3) (1, 0, 1) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [30841, 30865, 187297, 29350, 6812, 16847, 50503, 44266, 78213, 126789, 6934, 126870, 17448,
    150476, 146628, 44286, 200664, 29407, 7093, 22638, 182930, 51078, 65098, 68450, 30862, 40862,
    59322, 252, 140244, 25252, 50633, 33572, 167862, 22643, 29145, 18885, 114280, 61285, 81485,
    7925, 25644, 119375, 33838, 119749, 59237, 1166, 38897, 84638, 63961, 184834, 183040, 219159,
    179238, 179375, 11226, 88109, 54120, 112558, 35596, 112404, 136414, 148217, 194673, 236946,
    202629, 77804]
private theorem eq53 : m52 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [31753, 30841, 27925, 16847, 6826, 139, 6812, 126870, 126789, 65830, 44116, 30862, 140244,
    44266, 18181, 44702, 192228, 52085, 31415, 59322, 252, 29568, 68450, 118766, 34457, 146628,
    29145, 17316, 95962, 119194, 113181, 65952, 63961, 183040, 219159, 124845, 125106, 81456,
    214375, 183539, 182332, 54120, 176494, 58063, 250148]
private theorem eq54 : m52 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [31753, 30841, 27925, 16816, 6826, 139, 6812, 7017, 77904, 44266, 126870, 126789, 65830, 44116,
    50503, 107658, 25140, 50367, 6934, 65098, 192228, 31268, 33572, 227376, 7826, 173741, 17316,
    95962, 1047, 113181, 31281, 68346, 214375, 168386, 17258, 1007, 34457, 248396, 19189, 183539,
    25684, 140462, 3736, 164848, 94455, 243569, 104903]
private theorem eq55 : m52 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [30841, 25004, 187297, 30865, 6812, 6826, 16847, 65830, 50503, 25140, 126789, 6934, 28502,
    107658, 1047, 146628, 44286, 29407, 30862, 77904, 22643, 17316, 25252, 78213, 22638, 134107,
    59322, 50380, 42013, 140244, 44399, 124845, 7093, 33572, 44702, 65098, 84417, 17112, 252,
    17258, 95962, 113181, 50633, 51344, 119375, 125200, 125356, 31268, 183038, 43474, 38618,
    25503, 51078, 157203, 7925, 1795, 1488, 214374, 219159, 19189, 183539, 179238, 11226, 173158,
    169035, 54120, 164848, 35897, 244051, 12703, 198370, 13205, 228961, 202629, 104903]
private theorem eq56 : m52 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-2,1) (1,0,1) R05.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done3 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-4,-1) (1,0,1) R05.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-4,-3) (1,0,1) R05.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done6 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-8,-5) (1,0,1) R05.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-8,-7) (1,0,1) R05.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-8,-7) (1,0,1) R05.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-8,-5) (1,0,1) R05.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done5 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-4,-3) (1,0,1) R05.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-8,-1) (1,0,1) R05.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,-8,-3) (1,0,1) R05.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-8,-3) (1,0,1) R05.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-8,-1) (1,0,1) R05.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done10 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-4,-1) (1,0,1) R05.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,-2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-8,-1) (1,0,1) R05.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-8,-3) (1,0,1) R05.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-8,-3) (1,0,1) R05.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-8,-1) (1,0,1) R05.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-4,-1) (1,0,1) R05.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-8,-5) (1,0,1) R05.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-8,-7) (1,0,1) R05.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-8,-7) (1,0,1) R05.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-8,-5) (1,0,1) R05.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-4,-3) (1,0,1) R05.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-8,-5) (1,0,1) R05.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-8,-7) (1,0,1) R05.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-8,-7) (1,0,1) R05.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-8,-5) (1,0,1) R05.union m26 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-4,-3) (1,0,1) R05.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-8,-1) (1,0,1) R05.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-8,-3) (1,0,1) R05.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-8,-3) (1,0,1) R05.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-8,-1) (1,0,1) R05.union m31 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-4,-1) (1,0,1) R05.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-8,7) (1,0,1) R05.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-8,5) (1,0,1) R05.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-8,5) (1,0,1) R05.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-8,7) (1,0,1) R05.union m37 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-4,3) (1,0,1) R05.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-8,3) (1,0,1) R05.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-8,1) (1,0,1) R05.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-8,1) (1,0,1) R05.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-8,3) (1,0,1) R05.union m42 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-4,1) (1,0,1) R05.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-8,3) (1,0,1) R05.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-8,1) (1,0,1) R05.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-8,1) (1,0,1) R05.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-8,3) (1,0,1) R05.union m47 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-4,1) (1,0,1) R05.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-8,7) (1,0,1) R05.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,-8,5) (1,0,1) R05.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-8,5) (1,0,1) R05.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,-8,7) (1,0,1) R05.union m52 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,-4,3) (1,0,1) R05.union m36 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,-2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 23 dirs17 dirs23 (2,5,5) (0,-1,0) (1,0,1) R05.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done36

theorem complete : Certified 17 23 dirs17 dirs23 (2,5,5) (0,-1,0) (1,0,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo2.R05.NegY
