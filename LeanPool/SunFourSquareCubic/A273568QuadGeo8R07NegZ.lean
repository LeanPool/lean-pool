/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R07Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R07.NegZ
/-- Packed bitset 0 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask0 : Nat := sunMask% [
  "fffffffbbfbfd9bfbfffffbffffffff9bffff99fbfffffffdddfffffbfbf999fff99ffbfddbfff999fbf9f",
  "ffbf999fff999fbfb9dfbfffffffb99fbf9dffbfffffffbf9fbf9b9fbffffffff77f7f5d7f7g14/55f7fd5",
  "ff7f575f7fdddffff55fff57g10/555f7fdddfffd5ff7f555f7f5f5f7fffffff55ff7f755f7f55ffff5d5f",
  "7fff5fffdfdg10/33fff153f1fbfffbffffffff11f5f111f1f3b3f3f911fff913fff159fff99ff9f151f1f",
  "111f5f91ff1f111f9f131f9f11ff1f55ff5fb99f9f11ff9fffffff3f1fffff9fbg158/33f3fffffbffffff",
  "ff11f1ff11f1ff19f9fff5f1ff11ffff19g11/1g10/1fffff15f9ff11f1ff15f1ff5ff5ff13f1ff9ff9ff3",
  "9f1fff1f1ffbffbffffffffbbfff113f1fffff9ffffffff33f3f31bf1f555fff999fff55ffdf57dfffffff",
  "ff1d1f1f911f5fffffff99dfff111f1f515f1f55ff5f311f1f11ff9f111f1fffffff9bdfbffffffff33f3f",
  "11bf1fbfff9ffffffff31f1f391f1f115f1fd11f1f915f9f119fff9fff9f1f1fff551f1f91ff1f5d5f5fff",
  "fffff37f3f57ff5f311f1f3bffbf115f1f3f1f3f9bbfbg15/7f1fffffbffffffff33f7ff11f1ff13f1ff11",
  "f1ffffffff9bfffff9f9ff51f1ff1ff5ff7ff3ff95f1ff51f9ffffffff7ff7ffffffff1ff9ff55f5fff9f3",
  "ffb9fbffffffff3ff3g11/9ffffffff1ff9f51ff1f51ff1fd1ff1fdfffffddffffd9ffff77ff3f5fff7fd1",
  "ff1f5fff1f51ff1g13/79g10/51ff1f7fff1fdbffbg13/113f1fffffbffffffff11f1f111f1f111f9fffff",
  "ff111f9f99g10/151f1f151f5f91ffff311f1f511f1fffffff55ff5f311f1f11ffdf113f1f3f1f1fdfdg10",
  "/3ffff11ffffbg12/1ffff31ffff11ffff91ffff11ffff11ffff9bffff15ffff11ffff9ffffff9ffff11ff",
  "ff1g17/91ffff11ffff3fffff9bg155/b3fff593f1fbfff9ffffffff91f3f3f3f3f195f1f991f1f999f9f1",
  "99fffb99f9fffffff591f1fd9ff1f191f1f191f1f1f5f1fffffff393fff19ffbf191f1fffffff9b9fbffff",
  "fffff3f3f317f1fffff9ffffffff55fdf33bf3fb51f1fb11f1f315f9f31ffffb99f9f351f1f311f1fb9fff",
  "f751f1f391f1f315f3f75ff5ffffffff5ff9fb99f9f3f1f9fbb9fbg153/3f3fff3f1g15/9fdfff1f1fff1f",
  "1fff1f1fff3fffffdfffffdf9fff9fdfff1f1fffff1fff1f1fffff1fff7f3fffff5fff1f3fffff9fff1f1f",
  "ffffffff9g10/33f3ff13f1fffffbffffffff11f1ff13f9ff11f1ff33f3ffffffff9dffff99fdffd1ffff5",
  "ff1ff1ff1ff11ffff11f1ff15f1fffff5ff11f1ff9ff9ff11f1fffffffff9fbffffffff33fbf117f1fbfff",
  "9g13/191f1f911f1f911f1f111f9f1f9fff99bf9f151f1f151f1fb1ff1f915fff111f1f115f1f5dff5fb99",
  "f9fffffff511f1f3f1f1g14/33fff53ff3g14/11f3f119f3ff11f3f991f3f111fbf919fffff9fbf151f3f5",
  "57f7f91ff3f111f3f195f3f115f3fffffffb11f3f3fffbf113fff3f1g16/77f7f333f3fbfff9ffffffff11",
  "f1f999f9f111f1fffffff511f9f119fff999fdf151f1f113f1fd5ffff111f1f911f5f135f1fd5ff5f311f1",
  "f55ffdf1f1f1f3f1f1g14/37fbf317fffbfffbffffffff15fff195f1f115f1fb15f1f11df9f11dfff99df9",
  "f555f7f115f1f91ff9f115f9fffffff195f1fffffff315f1f9dff9f915f1fff5f1fdbffbffffffffbffbf1",
  "17f9fbfff9ffffffff15f9f915fff9fdf9ff15f9f115f9f11dfff99df9f755fdf99df9f99ff9f115f9f91d",
  "f9f99df9f55ffdf355fff11ff9f115fff7fdfdg158/33f3f33ff3fffff9fffffffff1f1f111f1f111f1f99",
  "1f1f777fff119fffdddfdfdf1f1f11ff1f91ff1f111f1f111f1f115f1f5fff5f311f1ff9ffdf111f1fff1f",
  "1f9b9g10/bbfff99g18/9fff999fff999fffdddfff9f9fffd99fff999fff9d9fff999ffffdffff999fffdd",
  "dfffb9dfffddffffb99fffdfffffdddfffff9fffbbbg15/193f3fbfffbffffffff91f3f191f3fffffff993",
  "f3f5d5fff199fffffffff5d5f7f591f3fddff7f1d1f3fbbbfbf3bffbf5dff7f391f3f19ffbf3bff3f3fff3",
  "ffb9g15/3f3fffbfff9ffffffff31f1f111f1f113f1fb13f9f1f3f9f119fff999f9f3f5f1f351f1f91ff1f",
  "115f5f555f7f315f1f55ff5f311f1f11ff9f111f3f3f1f1fdfdg15/1fff1fbfff9fffffffff1f1f1f1f1f1",
  "f1fffffffff3f3fbf9fffffffdfdf3f3f3f1f1fffffffff1f1f1f1fff9f1f5f1f5fff5f3f5f1f3fff9f9f1",
  "f1f3f1f1f9f9fbffffffff7bf3fbbff9fbfffbffffffff11f1f111f1f913f1fb3bf3f515f9f119ffffffff",
  "f171f1fff9f9ff1ff5f111f1f111f9f115f1ff5ff5f311f1f15ff9f111f1f3f1f1f9f9fbffffffff33f3f9",
  "13f9fbfff9ffffffff73f3f999f9f111f1f911f1f337fbf119fffffffff3f7f3fffffffb5ff1f111f3f131",
  "f1fff5f5ff5ff5f3f3f3f11ff9f3fbf3f3f1f1fbfffbf"]

/-- Packed bitset 1 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask1 : Nat := sunMask% [
  "fffffffbbfbf99bfbfffffbffffffff9bffff99fbfffffffdddfffbfbfbf999fff99ffbf9dbfff999fbf9f",
  "ffbf999fff999fbfb9dfbfffffffb99fbf99ffbfffffffbf9fbf9b9fbffffffff77f7f557f7g14/55f7f55",
  "ff7f575f7fdddffff55fff57g10/555f7fdddfffd5ff7f555f7f5f5f7fffffff55ff7f755f7f55ffff555f",
  "7fff5fffdfdg10/33fff113f1fbfffbffffffff11f5f111f1f333f3f911fff113fff119fff99ff9f151f1f",
  "111f5f91ff1f111f1f131f1f11ff1f55ff5fb99f9f11ff9fffffff3f1fffff9fbg158/33f3fffffbffffff",
  "ff11f1ff11f1ff11f1fff5f1ff11ffff19g11/1g10/1fffff15f1ff11f1ff15f1ff5ff5ff13f1ff9ff9ff3",
  "1f1fff1f1ffbffbffffffffbbfff113f1fffff9ffffffff33f3f313f1f555fff999fff55ffdf57dfffffff",
  "ff151f1f111f5fffffff99dfff111f1f115f1f55ff5f311f1f11ff9f111f1fffffff9bdfbffffffff33f3f",
  "113f1fbfff9ffffffff31f1f311f1f115f1f911f1f115f9f119fff9fff9f171fff111f1f91ff1f555f5fff",
  "fffff37f3f57ff5f311f1f33ffbf115f1f3f1f3f9bbfbg15/3f1fffffbffffffff33f7ff11f1ff13f1ff11",
  "f1ffffffff9bfffff9f9ff51f1ff1ff5ff3ff3ff15f1ff11f1ffffffff7ff7ffffffff1ff9ff55f5fff1f3",
  "ffb9fbffffffff3ff3g11/9ffffffff1ff1f51ff1f51ff1fd1ff1f5fffffd9ffffd9ffff77ff3f5fff7fd1",
  "ff1f5fff1f51ff1g13/71g10/51ff1f7fff1fdbffbg13/113f1fffffbffffffff11f1f111f1f111f1fffff",
  "ff111f9f99g10/151f1f111f5f91ffff311f1f111f1fffffff55ff5f311f1f11ffdf113f1f3f1f1fdfdg10",
  "/3ffff11ffffbg12/1ffff31ffff11ffff91ffff11ffff11ffff9bffff15ffff11ffff9ffffff9ffff11ff",
  "ff1g17/11ffff11ffff3fffff9bg155/b3fff193f1fbfff9ffffffff91f3f3b3f3f195f1f991f1f999f9f1",
  "99fffb99f9fffffff191f1f99ff1f191f1f191f1f1f5f1fffffff393fff19ffbf191f1fffffff9b9fbffff",
  "fffff3f3f313f1fbfff9ffffffff55f5f333f3f311f1fb11f1f315f9f31ffffb99f9f351f1f311f1fb1fff",
  "f311f1f311f1f315f3f75ff5ffffffff1ff9fb99f9f3f1f1fbb9fbg153/3f3fff3f1g15/9fdfff1f1fff1f",
  "1fff1f1fff3fffffdfffffdf9fff9fdfff1f1fffff1fff1f1fffff1fff7f3fffff5fff1f3fffff9fff1f1f",
  "ffffffff9g10/33f3ff13f1fffffbffffffff11f1ff13f1ff11f1ff33f3ffffffff9dffff99fdff51ffff1",
  "ff1ff1ff1ff11ffff11f1ff15f1fffff5ff11f1ff9ff9ff11f1fffffffff9fbffffffff33f3f117f1fbfff",
  "9g13/111f1f111f1f911f1f111f9f1f9fff99bf9f151f1f111f1fb1ff1f115fff111f1f115f1f55ff5fb99",
  "f9fffffff111f1f3f1f1g14/33fff13ff3g14/11f3f111f3ff11f3f911f3f111fbf119fffff9fbf151f3f5",
  "57f7f91ff3f111f3f115f3f115f3fffffff311f3f3fffbf113fff3f1g16/77f7f333f3fbfff9ffffffff11",
  "f1f999f9f111f1fffffff111f9f119fff999fdf151f1f113f1fd5ffff111f1f111f5f135f1f55ff5f311f1",
  "f55ffdf1f1f1f3f1f1g14/37f3f317fffbfffbffffffff15fff115f1f115f1fb15f1f115f9f11dfff99df9",
  "f555f7f115f1f91ff1f115f1fffffff115f1fffffff315f1f99ff9f115f1fff5f1f9bffbffffffffbffbf1",
  "17f9fbfff9ffffffff15f9f115fff9fdf9ff15f9f115f9f11dfff99df9f755fdf99df9f99ff9f115f9f115",
  "f9f99df9f55ffdf315fff11ff9f115fff3f5fdg158/33f3f33ff3fbfff9fffffffff1f1f111f1f111f1f91",
  "1f1f777fff119fffdddfdf1f1f1f11ff1f91ff1f111f1f111f1f115f1f5fff5f311f1ff9ffdf111f1fff1f",
  "1f9b9g10/bbfff99g18/9fff999fff999fffdddfff9f9fff999fff999fff9d9fff999ffff9ffff999fffdd",
  "dfffb9dfffddffffb99fffdfffffdddfffbf9fffbbbg15/193f3fbfffbffffffff91f3f191f3fffffff993",
  "f3f5d5fff199fffffffff5d5f7f191f3fddff7f191f3fbbbfbf3bff3f5dff7f391f3f19ffbf3bff3f3fff3",
  "ffb9g15/3f3fffbfff9ffffffff31f1f111f1f113f1fb13f1f1f3f9f119fff999f9f3f5f1f311f1f91ff1f",
  "115f5f555f7f315f1f55ff5f311f1f11ff9f111f3f3f1f1fdfdg15/1fff1fbfff9fffffffff1f1f1f1f1f1",
  "f1fffffffff3f3fbf9fffffffdfdf3f3f3f1f1fffffffff1f1f1f1fff1f1f5f1f5fff5f3f5f1f3fff9f1f1",
  "f1f3f1f1f9f9fbffffffff33f3fbbff9fbfffbffffffff11f1f111f1f113f1fb33f3f115f9f119ffffffff",
  "f171f1fff9f9ff1ff5f111f1f111f1f115f1ff5ff5f311f1f11ff9f111f1f3f1f1f9f9fbffffffff33f3f1",
  "13f1fbfff9ffffffff33f3f999f9f111f1f911f1f337fbf119fffffffff3f7f3fffffffb1ff1f111f3f131",
  "f1fff5f5ff5ff5f3f3f3f11ff9f3f3f3f3f1f1fbbffbf"]

/-- Packed bitset 2 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask2 : Nat := sunMask% [
  "fffffffbbg22/bg24/bfffbbffffbbg34/bbg28/bfffffbbbg11/7g33/7ffffffdffffff7fff5g11/5dg11",
  "/dffff7g17/5dg16/5d5g22/b3g22/9g10/7fffffbdffff993fff1ddfff99ffff5dffff991ffff9ffffbg1",
  "1/3bffff5g210/1g11/5dg10/b7ffff1dg40/17g10/3g11/7ffffff5ffffbg46/5ddfffddffffdfffff5fd",
  "fffffffffddffffff7g21/5dfffffdffff7g11/7f7g75/3fffffbfffff3g17/7g17/7g23/bg72/bffffff9",
  "g59/dfffffdg40/1g11/5fffff5g11/dfffff9g17/5g29/bg11/1g11/bg46/5g11/1f3fff9g11/9fffff5f",
  "5fffffffff3g17/7g23/3g42/dg10/5dg10/39g16/5dffff3bg22/3g23/5dg10/bbg156/3g39/bfffffbfb",
  "fffbfffffbg11/7f7fffffffff3g35/bg13/bg442/7g23/5g11/7fffff7g11/ddffffd9ffffdfffffdffff",
  "f5g17/57g22/d9g11/bg10/bbg33/dddfff9g17/99bfff9dffffdd9ffffbffffbg11/9fffffddg16/d99g2",
  "2/bbg22/3g11/7g11/b3ffff7g16/7f7ffff3ffff7g11/7bg11/3g10/7b3fff7f7g40/3g10/55g16/11dff",
  "f9b9fffbdffff19fffff5g16/1bffffddfffff7g10/5f1fffbfdg16/bg23/9g10/ddffffbfffff99ffffd9",
  "dfffffffffddg11/9g16/99g22/dddfffffdffffbg443/bg34/dfffffdfffffdfffffdfdffffbdfffbffff",
  "f9bdfffffffffbg11/bbg11/bg10/dfdfffffdffffbg52/bfffff7g17/7g17/3g17/7g17/3fffff3g53/77",
  "ffffb7ffff3fbg15/3fffffff7ffff3ffff3g11/337fff7ffffffbg12/3g95/dg47/dfffffdfffffbg34/1",
  "g11/5ffffbfffff5f7fff39dg22/1ffff3g11/99fffffdffff7g11/135fff3f7g57/ddg11/ddg81/"]

/-- Packed bitset 3 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask3 : Nat := sunMask% [
  "fffffffbbg22/bg24/bffffbg40/bbg28/bffffffbbg154/bg41/dfffffdg11/bg11/9fffffdg17/bg215/",
  "7g11/7g17/7g41/77g10/7g11/7ffffff7g137/7g75/bfffffbg23/7g17/7g23/bg72/bg113/1g17/dg17/",
  "9g47/bg11/1g58/5g11/1f7fffbg17/dg11/3g17/7g23/3g53/5g11/3g23/3g23/3g23/5g744/7g23/5g11",
  "/7g24/9g10/dfffffdg17/57g23/bg11/bg154/bg23/3g11/7g12/3g21/7ffffff3g17/bg11/3g59/3g28/",
  "b3ffff9f9fffffffff1bg35/7g10/5fdg46/dg10/dg59/ddg22/ddg455/bg34/dg24/bdfffffffffdg11/b",
  "g12/bg22/dfdfffffdffffbg58/7g35/3g35/3fffff3g53/77fffff7ffffffbg28/3ffff3g11/b3g11/bg1",
  "2/3g155/bg34/1g22/5f7ffffbg23/1ffff3g11/99g10/7g11/135fff3f7g58/dg94/"]

/-- Packed bitset 4 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask4 : Nat := sunMask% [
  "fffffffbbg22/bg24/bfffbbfffffbg34/bbg34/bbbg154/bbg46/bg11/bg11/b9ffffbg17/bg215/7g11/",
  "7g17/7g53/7g76/ddffffdg17/ddg35/dffff7g11/7f7g75/bfffffbg23/7g17/7g23/bg72/bffffff9g59",
  "/dfffffdg40/1g17/dg17/9g17/5g29/bg82/9fffffbg11/9fffff5g11/3g17/7g23/3g53/5g11/bg17/5f",
  "ffff3g23/bg23/5g11/bg756/5g11/7g24/9ffffdfffffdfffff5g17/57g23/bg11/bg154/bbg22/3g11/7",
  "g11/bbg21/7ffffff3ffff7g11/7bg11/3g59/7g28/b7ffffbfbfffbfffffbg36/7g10/7f7fffbg42/dg10",
  "/dg29/ddg28/ddg22/dg456/bg60/dfffffffff9bg10/bg12/bg22/dfdfffffdffffbg52/bg23/7g17/3g3",
  "5/3fffff3g53/77fffff7g22/7g12/7ffff7g12/77g214/1g16/bfffffdfffffbbg23/1ffff3g11/99g10/",
  "7g11/1f5fff3f7g57/ddg94/"]

/-- Packed bitset 5 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask5 : Nat := sunMask% [
  "ffffffffbfffffbg23/9g17/bfffffffff9fffffdg25/9fffffdg15/bg11/bf9fff9fbg39/ddffffdfffff",
  "dddffffddg15/dd7g10/dg22/ddfffffddfffffffffdf5fffff5fffdfdg10/bffffbf7g16/9ffff195fff3",
  "bffff995fff9g11/99ffff1d7g10/9ffff3fffff1bdffffdffff5dfffff9dg23/dg160/73g16/5g11/79ff",
  "fff5ffffd9ffff7g12/3g28/ddg10/53g17/9g21/75g22/77fffff7ffffdfffffddfffff7g10/5dg22/57f",
  "fff75ffffddffff75fffff7ffff7g11/dg12/b3fff31bg16/3ffffff1fff13dfffd13fff99dfffffffff9g",
  "18/5ffff7g12/7ffff5ffffff99fffbbffff5f5fffbf1fff9bg18/7g16/3fffff11fffffbffff11g10/bff",
  "ffff9g16/7g23/7g11/bffffff5fffff9fffffdg34/1ffffddffff53fffff9g35/1ffff7fffff51g16/79g",
  "10/5fffff7fffffdbg155/3ffff31g17/1ffff33ffff13g10/d9g16/55g22/11ffff7g18/7ffff1g11/9bg",
  "300/bfff3f7g21/3fffffbf9fffbf1fffbfdfffffffffbf9fff3f3g15/7fffffbf9fff7f7g21/bfbfff3f3",
  "fffbf9g155/bg29/9g11/9fffffbg11/dfffffbg41/dg11/9g11/9g11/3ffff53g16/5fffff5fffff7bfff",
  "f73g16/dbffffd3g10/5g11/5bffff57g10/53g11/3g22/3bfffb57g22/d5fff939fff9f1g15/99bfff9f3",
  "g10/3g10/9b9fffffdfffddg16/df1fffff5g16/33fff73g17/1ffff71bffff79ffff91ffff99ffff3ffff",
  "ffbfff753g10/1ffff7fffff79ffff7dg11/33fffffffff7f7fff7f1g21/bfbg21/bfffffbfbg23/bfffbg",
  "23/bfbg27/bfbfffbfbg16/bffff317g16/1ffff195fff9fdfffb17fff99dffffbffff99ffff557g10/1g1",
  "6/7f5fffffffff75dfffbfffffdf5fffff7g21/3f7g21/bf7fffbfffffff7g15/bfffffff7g15/7g17/7g1",
  "1/bfffff3f7fff7g306/bg28/bbbfffbbbfffdfdfffff9ffffbg10/9fbg15/bfffffdfdfffffdfffdfffff",
  "fbdfffffffffdfdfffff9fffbbbg15/3g23/1f5fffffffff9f7fffdfdg15/5f7g15/3g17/5fffffffdfffb",
  "fffff3fffffbg47/33bfff33fffff33fffffbffffbffffbbbfff3f7g10/3ffff3fffff77ffff777g10/33f",
  "fff7g10/7g47/9fbfff9fbfffffffffbfbg39/bg23/bfffff9fffffbfbfff9fbg11/bfffbg18/3g10/93bf",
  "ffbbbfffd9dffff3g23/1ffff3fffff119ffffddffff5ffff7f1ffff7ffffff1fff3f3fffdf9g39/ddg10/",
  "dddg39/7fffff5fdfffff5fffffffff7f7g15/7f5fffffffff"]

/-- Packed bitset 6 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask6 : Nat := sunMask% [
  "ffffffffbg47/bg77/bfffbfbg52/dfffffddg15/ddg11/dg22/ddfffffdg10/dfdg22/bg23/bg10/7ffff",
  "fbfffffdg11/9fffff9g12/bffffbg17/dffffffbg186/bg16/5g11/7dg11/dffff7g41/dg11/5g76/dfff",
  "ffdg17/ddg35/dffff7dg10/7g24/b3ffff9bg27/5fdfffd5ffffdddfffffffff9g18/5ffff7g12/7ffff7",
  "ffffffdg10/5f5fffbf9g70/bffffff9g59/dfffff9g40/1g10/7ffffffdg35/1ffff7g24/9g10/7fffff7",
  "g197/5g29/5g53/5g11/bg341/bfffffffdfffffffffbg23/7g11/7f7g21/bfffff3f7fffbg301/7fffffb",
  "g16/5g11/7g23/dbffffdg11/5g17/57g10/dg12/bg166/bbffffbg17/3g11/7g28/77g11/3ffff7g11/7g",
  "12/3g16/7f3g23/bg53/bfffbg55/bfffbfbg16/bfffff9g17/9g10/dfffffbfffffdddffffbfffff9ffff",
  "ddg11/bg29/dg10/dfdg454/bg48/dffffbg10/bg17/bg17/dg17/dfdfffffdffffbg52/bg23/7g17/3g35",
  "/3fffffbg53/77fffff7g35/7g17/77g214/3g16/bfffffd9dffffbg23/1ffff7g12/dg10/7g13/5fff3g5",
  "9/ddg84/dfffffffff"]

/-- Packed bitset 7 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask7 : Nat := sunMask% [
  "g38/dg17/bfffffffffbfffffdg47/bg13/9g45/dfffffdfffffdg23/dg53/dg29/bg18/bffff5f5fff3bf",
  "fff9bdg15/bfffffbg24/bdfffffffffdffffffbg203/7g11/7dg11/dffff7g53/7g18/dg63/dg17/5g23/",
  "7fffff7fffffdfffff7g11/7g55/dfff57dfffd7g35/7g17/7ffffdg17/5fdfffffdg40/3fffff7ffffffb",
  "ffff79g10/bffffffbg16/7g35/bg53/3g10/5ffffffbg35/3g11/3g17/bg10/5fffff7ffffffbg179/7ff",
  "ff77ffff53g10/dg17/57g22/73g23/7ffff5g347/bfdfffbf5g15/bg29/bfdfff7f7g21/bfffffbf7g305",
  "/7fffffbg16/7fffff7ffffffbffff73g17/bg16/7g11/7bffff77g10/7g12/3g53/dfffffffffdfdg47/d",
  "fffffffffdg17/dfffffffdg17/7g22/bffff77fffff7bffffbg18/bfff77g11/3g16/7g12/3g16/7g23/b",
  "fbg53/bfffbg23/bfbg27/bfbfffbfbg40/3ffff5f5fffdfffffff7fffdfdffffbfffffbffff77g28/7f7f",
  "ffffffff77g10/df5fffff7g21/bg25/7fffbfffffff7g15/bg53/bfffffbf7g353/dfffffdg71/dfffffd",
  "g21/bg23/7f7fffffffff9f7fffffdg15/5g35/dg11/bfffffbg197/dfffffdg83/dg29/bg29/b3bffffff",
  "fffdbdffffbg23/3g11/39g10/7ffff7ffffff7ffffff9fff3fbfffffbg39/dg11/dfdg45/7fdfffff7fff",
  "ffffff7g17/7f7fffffffff"]

/-- Packed bitset 8 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask8 : Nat := sunMask% [
  "ff2ff23f76361f0f121f01101f00f09f88d8ff08105ff454ffffffff32b29f88b83f26321f0110ffffffff",
  "64d4ffffff1ff0505f445f1f40f01ff1101ff41aff4f925fc0101ff0f05ffff0fffbba5ff1307ff130fff3",
  "f8ffffffdff9305fff34fffffffff1b17ff332ffffff5ff131ffffff5ff5b0ffffff7fff32ffffff7ff1f0",
  "5ff1395ff57adff9bbffffff5ff1303f5ff13f73335f57551f51151ff1f11f5ff91f59113fd5159fd195ff",
  "ffff9fd1313f77333f7333ffffff5f75f5ffffff1fd111ffffff1f51f91ff91f1ff51d5f55df1f51111fd5",
  "11ff9ffaffffffdf8f9a9f8f9a9f9ffbff8f9affff9f9fafbfffbf9eff9f9affffffbfafbadf8fbaffffff",
  "ffaffaffffffff8f9adfcfdfffffff9fffda9fff9f9f8f9bdfcf9adf8f9adf4ffcbf623a9fc11abf623a9f",
  "44f99f481cffffff9fc41f9f483cff70989f51bbbf663a9ff3f8ffffffbf62baffffff9fc018df445f9f40",
  "faffff3c9ffc189f401afff8989fc0189f8ff83f6f321f01105f56745ff5f4ffffff1f0ab11f8410fff814",
  "ff12905f0f303f26321f0311ffffffff2ff0ffffff1f80105f445f5f44f41ff1101ff4183f2e321f40109f",
  "80101f9ff9bfffbb5f9f1f1f9f115fdff11f9f1f1f9f111f9f119fdf15ff9fb11f9fb1g18/7fbff1ffffff",
  "3ffff1dfdf5f1f9ff19fff9fffffff1f9f1f1fff119f9f119f0g11/011f1f0a1f5ff0ff3f08ff1f181fff9",
  "55f9f02ffff119f1f003f3f267f1f011fffffffff719fffffff5fc4df7ff67f9f82ff1ff11f3ff41f1f001",
  "f5f4f1f1f801fdf0fff3f633f1f011f1f015fff01ff1f199fbfabbf3f851f9f919fff119f1f497fffffff9",
  "ffb9fffffff1f2f9fffffff1f811fdf455fffffff1ff13f1ff5ffffffff1fc11f1f8f1f9f8fffbfeaff9f8",
  "bffff89ffdfccffbfafff9f88ffffffff9f88ffffb8ff9ff8ffbfaeff9f89ffffffffdfag11/aaffdfdcff",
  "9f88ff9ff9ff9ffcff9f88ff9fc8ffbfa8ff3f0ff03f62321f01101f0f111f00f81f08ff1f08101f841f9f",
  "889cff10f01f00303f37331f3190ffffff1f20f0ffffff9f80125f455f1f00f01fff921ff5191f00ff3f62",
  "329fc8d8ff8ff9bfeeba9f89989f88df9fc8f89ff8989fa8b89ffdd99fd99dff98989f88b8bfafbag12/df",
  "a998ffffff9f8898dfccdf9f88f89ff9989ffc9a9fac9a9fff989f88981f0ff1bfeafb9f91115f44553f40",
  "f13f0f197f4e571fa4119f1515ff10931f21313f263f1f2151ffffff9ff999ffffff9f88995f665fff1ff1",
  "1ff111ffffff1f041f5f74551f801f1f4ff17fef33bf03111f0a115f45f51f0f1f1f09111f84119f00f5ff",
  "10911f003fbf2f333f3373ffffff1f20f1ffffff3fa2335f557g13/1ff4191f80d39f6011ffffffff0g11/",
  "2f33ff8f30ff9ff1ff2f3aff0f30ffff30ff0f34ff9fb8ff0f3fffffffff4f39ffffffff2fb0ffffffffaf",
  "32ff4f7g11/b8ffff3affffffff4ff0ffcf741f0ff03fe2f2ffffff1f00f01f00f01f0af89f8af81f84f09",
  "f01f4ff12f05f00f03f26f21f01f8ffffff1f20f0ffffffdff4f45fc7ffff00f11ff1f09ffdf81f00ff1f4",
  "8f01f82f0ffffffbf73b39f139f9f11949f11f09f1998df3f90ff95909f1194ffffff9f11f0ff37b29f13b",
  "0ffffff9f3190ffffffff91d0df5fdf9f51f49ff1d09ffd989f91939f5f909fd390ff6ff4bf6a33df45f49",
  "ff0309f00f09f081cff0810ffffff9f0014ffffffdf0030bf26329f01ffffffff9f2098ffffff9f8010df4",
  "f5f9f40f0fff9109ff5199fc89aff40109f80111f4ff83f73fb5f01381f00195f08fcff18381f28181f841",
  "89f001ffff4dc9f88bfbf263a1f111bffffff1f2098g12/5fc47f9f00ff1fff181ff49a1f201a1f40181fc",
  "0181ffff53f6a733f33333f02115f46f51f0e191f0a111f8f11ff2215ff56d79f023fffffff3ff391g20/8",
  "2915f465f1f02f11fff115ff65d5f021f1f46f3ffffff3f0ff0bf62321f2110ff62321f08f0bf7e3aff481",
  "41f94109f0414ff119f9f8ab83f26727f4554ffffff1f6092ffffff1f8010ffffff1f00f01ff5109ffc585",
  "f4476ff633a3fa2321f2ff43fe2f29f31ff1f20f01ff0f81f28fc1f29ff1fb4f09f3ff5ff32f01f20f8fff",
  "fff1f21f0ffffff9fe9f8ffffff9fa8f85f7dff5f6cf4ffffff3ff4f8ff20ff1fe0f0ffb1ff9f8ff8bfeab",
  "aff8998bf8f98ffccfc9f88bc9f88999fac98fff99cffb9b99ff8bcbfaebadf8998ffffffbfaafeffffff9",
  "f889fffffffbffbfaffffff9ffc99ffffff9ff8989f8898g144/9f0ff8bf623adfff5cbf223f9f41f9bf2a",
  "3a9f08189f84989f001cff109fdf447cffffff9f0118ffffffff6098ffffff9f8119df445f9f30f89ff11a",
  "9ff41a9f401a9f4f1f9f80381f0fff7f66761f21109f00101f00f81f08181f0810ffffff9f0214ff54d43f",
  "00307f66f61f4110ffffff1f31f1ffffff3fa2325f445f1f11f1ffffff1ff5199f889ag156/bfaff83f663",
  "21f21103f20141f61f0ffffff1f39119facf8df7117ff30901f21307ff6763f23bg19/3fa0925ff45f3f20",
  "f01ff1101ff4181f619f9fea981fa0101ffff13ff333ffffff1f91111f91f13f99191f99131fb5f1ffffff",
  "fff1bf1ff1b13fb733bfbbbbffffff1fb191ffffffffb3335fd55f1f91f11ff1311fff1bff91f31ff1115f",
  "95135f0fff7f733f5f011f5f041f5f02ff7f2a3f5ff81f5f841fdf8c9fff109f5f003fffffffff899fffff",
  "ff7f229fffffff5fc09f5f445f5f0fff5ff11f5ff41fdf801f5f50ff7fe6ff"]

/-- Packed bitset 9 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask9 : Nat := sunMask% [
  "ff2ff23f62321f0f101f00101f00f09f8898ff08105ff454ffffffff32b29f88b83f26321f0110ffffffff",
  "64d4ffffff1ff0105f445f1f00f01ff1101ff418ff0f121f40101ff0f05ffff0fffbba5ff1305ff130fff1",
  "f0ffffff5ff9305fff30fffffffff1b17ff332ffffff5ff131ffffff5ff1b0ffffff7fff32ffffff5ff1f0",
  "5ff1315ff538dff9bbffffff5ff1301f5ff13f73335f55551f51111ff1f11f5ff91f59111fd5119f5115ff",
  "ffff1f51313f77333f7333ffffff5f75d5ffffff1fd111ffffff1f51f11ff11f1ff5195f55571f51111fd1",
  "11ff8ffaffffff9f8f9a9f8f9a9f9ffbff8f9affff9f9f8f9fff8f9eff9f9affffffbfafba9f8f9affffff",
  "ffaffaffffffff8f9adfcfdfffffff9fff9a9fff9f9f8f9a9fcf9a9f8f9adf4ffcbf623a9f4118bf623a9f",
  "40f89f4818ffffff9fc41f9f401cff50989f5139bf663a9ff1f8ffffffbf62baffffff9fc018df445f9f40",
  "f8ffff189ff4189f401afff8989fc0189f8ff83f6f321f01105f44545ff4f4ffffff1f08101f8410fff014",
  "ff10901f0f303f26321f0110ffffffff2ff0ffffff1f80105f445f5f44f41ff1101ff4183f22321f40101f",
  "80101f9ff1bfffbb1f9f1f1f9f111f9ff11f9f1f1f9f111f9f119f9f15ff9f911f9f31g18/1fbff1ffffff",
  "1ffff15fdf5f1f9ff19fff9fffffff1f9f1f1fdf111f9f111f0g11/011f1f001f1ff0ff1f08ff1f081fff9",
  "51f9f00ffff119f1f003f3f263f1f011fffffffff319fffffff5fc45f7ff67f1f00ff1ff11f1ff41f1f001",
  "f1f4f1f1f801f1f0fff3f633f1f011f1f011fff01ff1f091fbfabbf1f851f9f111fff119f1f013fffffff9",
  "ff99fffffff1f2f9fffffff1f811f5f455fffffff1ff11f1ff5ffffffff1f411f1f8f1f9f8fffbfeaff9f8",
  "9ffff88ffdfccffbfafff9f88ffffffff9f88ffff98ff9ff8ffbfaeff9f89ffffffff9fafffffffffbfaaf",
  "fdfccff9f88ff9ff9ff9ffcff9f88ff9fc8ff9f88ff1f0ff03f62321f01101f0f101f00f01f08ff1f08101",
  "f841f9f889cff10f01f00303f37331f0110ffffff1f20f0ffffff1f80105f445f1f00f01fff101ff5191f0",
  "0ff3f62329f8898ff8ff8bfeaba9f89989f889f9f88f89ff8989f88989ffc989f999dff98989f88b8bfaeb",
  "ag12/9fa898ffffff9f8898dfccdf9f88f89ff9989ffc989f889a9fff989f88981f0ff1bfeabb1f01115f4",
  "4551f00f11f0f195f4c551f84119f1115ff10911f00313f263f1f0111ffffff9ff899ffffff9f88995f445",
  "fff1ff11ff111ffffff1f001f5f44551f801f1f0ff13f6f331f01111f00115f44f51f0f1f1f08111f84119",
  "f00f5ff10911f003f3f2f333f2333ffffff1f20f1ffffff3fa2335f555g13/1ff4191f00131f4011ffffff",
  "ff0g11/2f32ff0f30ff1ff1ff2f3aff0f30ffff30ff0f34ff9fb8ff0f3fffffffff0f30ffffffff2fb0fff",
  "fffffaf32ff4f7g11/b8ffff38ffffffff4ff0ffcf741f0ff03f62f2ffffff1f00f01f00f01f08f89f88f8",
  "1f84f09f00f4ff10f01f00f03f26f21f01f0ffffff1f20f0ffffff5ff4f45f44ffff00f01ff1f09ffcf81f",
  "00ff1f40f01f80f0ffffffbf73b29f119f9f11909f11f09f19989f1f90ff95909f1194ffffff9f11b0bf37",
  "b29f1190ffffff9f3190ffffffff9190df5fdf9f11f09ff1909ff5989f11929f5f909f9190df4ff4bf6232",
  "df45f49ff0109f00f09f0818ff0810ffffff9f0014ffffff9f0030bf26329f01ffffffff9f2090ffffff9f",
  "8010df4f5f9f00f0fff1109ff5199f889aff40109f80101f0ff83f73fb1f01181f00181f00f8ff08181f08",
  "181f84189f001ffff4dc9f88bf3f263a1f1119ffffff1f2098g12/5f445f1f00ff1fff181ff4181f001a1f",
  "40181f80181ffff13f62333f23331f02115f46f51f0a191f0a111f8f11ff0215ff56d51f023fffffff1ff3",
  "11g20/82115f465f1f02f11fff115ff65d1f021f1f42f1ffffff1f0ff03f62321f0110ff22321f00f03f2a",
  "3aff08101f84109f0014ff119f9f88b83f26325f4554ffffff1f2090ffffff1f8010ffffff1f00f01ff110",
  "1ff4185f4456ff62323fa2321f2ff03f62f21f21ff1f20f01ff0f01f28f81f28ff1fa4f09f3ff5ff30f01f",
  "20f0ffffff1f21f0ffffff9fa8f8ffffff9fa8f85f75ff5f64f4ffffff1ff4f8ff20ff1f60f0ffb1ff9f8f",
  "f8bfeabaff89989f8f98dfccfc9f88989f88989f8c98fff89cff99999ff8b8bfaeba9f8998ffffffbfaaba",
  "ffffff9f889fffffffbfaafaffffff9ffc98ffffff9ff8989f8898g144/9f0ff8bf623adfff5cbf223f9f0",
  "0f8bf2a3a9f08189f84189f001cff109fdf447cffffff9f0118ffffffff2098ffffff9f8018df445f9f00f",
  "89ff1189ff4189f001a9f4f1f9f80181f0fff7f66761f01101f00101f00f01f08181f0810ffffff9f0014f",
  "f54d41f00307f66761f0110ffffff1f31f1ffffff3fa2325f445f1f11f1ffffff1ff5199f889ag156/9faf",
  "f83f62321f21101f20101f20f0ffffff1f39119facf89f3115ff30901f20307ff6763f233g19/1fa0105ff",
  "45f1f20f01ff1101ff4181f201f9fe8981fa0101ffff13ff333ffffff1f91111f91f11f99191f99111f95f",
  "1fffffffff19f1ff1313fb733bfbbbbffffff1fb191ffffffffb3335fd55f1f91f11ff1111fff19ff91f31",
  "fd1111f91115f0fff7f733f5f011f5f001f5f00ff7f2a3f5ff81f5f841fdf889fff109f5f003fffffffdf8",
  "99fffffff5f209fffffff5f801f5f445f5f0fff5ff11f5ff41f5f001f5f40ff7fe67f"]

/-- Packed bitset 10 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask10 : Nat := sunMask% [
  "fffffbffffffdffffbg12/dff9f9ffb9f9g14/bbfbff9bfdffbffbfff9g11/dffffffffbffbffffddffdff",
  "dfd9ff9f9bfffffffdffbffd9f9g21/1f1g18/dff9fbdg14/9f9fff3g11/1g11/5g23/dfddff1f9fffffbf",
  "ff9fbffffffdff9f9ffffff7fffff5f5g15/5fffff1f5fff3fffff9fdg11/dg11/7fffffffff5g11/3fdff",
  "fffffffdfffff9fffff7g19/dg147/df7ffdffffffdfdffbg12/dff9fdffffff9fd5ff9f5bfffff9f9ff53",
  "fbfffffffff3f9ffffffbff7g16/ddffdff5fffffffdfffffbbffffbfff9f9dffdfddffffdfffff7ffddf5",
  "g23/5ffddg13/dffdff5g11/5g20/dfffffffffdffdffdffdg13/7ffddfddffdfd5g11/5fdg21/5fdfff5f",
  "dfffdfdg11/dg21/7g23/5g17/7fdfffdfffffdfdg17/1bg14/7ffbff5f3bffffb7ff9f13ffffbbffff1bf",
  "fffbg18/3ffffffff7g11/dff7ff1ffbff3ff7ffffffff5fffff9f9bffdf3ffffffbffdf99g14/7ffdffff",
  "bbff7f95ffdf9bffffb9ffffdg21/5g14/9ffff55ffffffff5ff9ff7g11/5fd1ffdf9g147/bfbff97f7ff3",
  "bfbff9g12/5fffff3f3fff1fbfff9fffffffbff9g14/7fffffffff1g13/bfffff7g15/7fffff3f3fff3f7f",
  "f39ffff9g288/1f7ff17ffff3ff53f1g18/3ffbf3fff5ff9f53fffff9ffff53g10/73f3ffffff9ff9fffff",
  "fffbffbff7f75g20/3fd1f3bf73f3g155/bfffbfbg18/dffff9dfdbfdffddffdfdbfffffbf9fffffdfffff",
  "bfff9g28/dffffffdfddff9f9fffffbffd9ffffffffdfdbfbfffffffff3ffffb3g25/1ffb5ffffbg12/bfb",
  "ffbffbfff3f1fffffffff1g10/bdg13/dfff3f1fffffbffb1f3fffff3fffffbff7ff5ff7ff7df75f5g12/d",
  "ff9ffff7df5ffffff9f33g16/bffffff1ffffffff9ff1ffffffffbfb9ffff7fffdff5fdg15/9fbff71f1ff",
  "ffff3ffff97f73fb7ff1f9g15/9f93f39f9ffffffbf13fffffdfdff9bffffbffbff71fbffffff7ff1g14/7",
  "ff5ffffffffbffff93ff7fbff35fb3fd1f9ffddfdbffffffffbfbbfbbfbg17/bbffffbbfbg18/bg11/bg22",
  "/bbg14/bffffbffffffffbbffbffffbffffffff7ff1fffbfb5ff1g19/bff59f55f95fffff7ffffbbffffbf",
  "ffffbffbff75f5ffffff5ff1g23/5ff5ffff5ffffffff55f7ff73fbffffffbfbffdfff3f3bf31g14/7ff9f",
  "fbf39ffbfb5ffbf3fffffbbf9fffbfbffffffff71f1ffffffbff9g10/bbfffffdff7ffffdffffff3ff7fff",
  "f31fffff5g296/9ffffbff73fbg21/bffbfbbfbbfb7ffdff3ffffb9ffff57fdffffffff71f9fffffffff9f",
  "fffffffbff9ffff55ffdff5fd9ff1fbbff7fbff55ff9f5fff9f99fb9f3fffffffff1g17/7fffff3f1fffff",
  "ffff9f3g47/bg21/3fffffbfbg161/bff97g29/1f3ff19fbfffdf7fffffbffbg14/7g21/3fbfffffffff7f",
  "fffdfffff13ffffb3f7fff9ffff99fbffdffffff7ff3f7g18/7ffbfb5f99f3dfb5g11/9fffff3f1fffffff",
  "ffbfbffffff5ff1g10/bbffffdfff7fffff5ff1f17ffffbff91ff7ff3f1df9dfb5f7fff7f77g38/dfdffff",
  "ffdffffd7g11/dffffffff7ff7ffffffff7fdfff7f5g12/5ff7ff7ffffddff5f55ffffffff"]

/-- Packed bitset 11 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask11 : Nat := sunMask% [
  "g104/dg29/dg51/dg115/7g21/7f7fff7fffffdfdg23/7g21/7fdfffffffffdg223/dfffff5g53/dg177/d",
  "g17/7g23/7fffff5fdfffdfdg57/5g17/7fdg29/7g23/7g11/5g89/dg141/dg191/dfffffdg89/dg299/7f",
  "ffffff7g21/7g11/df5g23/7g27/7f7g23/dg495/dg59/dg43/7g27/7f7g11/5g23/7g27/7g25/7fffffdg",
  "165/7g25/7fffdfdg29/7g53/5g53/7g11/7g23/7g33/7g19/7g407/dg23/dfffffdg21/7g23/7f7g285/7",
  "f7g35/7g21/7g11/7g29/dg11/7g29/7fffffdg61/dg23/dfffffffffdfdg11/7g41/dg47/dg35/dffffff",
  "fff"]

/-- Packed bitset 12 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask12 : Nat := sunMask% [
  "g33/dfdg29/dg21/dg29/dfdg15/dfdg21/df5g24/dg44/dg23/dg46/7g27/7g19/dg21/5g11/7fdg191/7",
  "g41/d5ffff7ffffffffdffd7g40/dffffff7g31/ddg10/7fffff5g27/dg13/dfffff5g11/7g39/dg13/7ff",
  "fffddffdfd5g35/7fffffdfdg39/7g23/5g17/7fdg29/7g23/7g11/77g10/dg24/7g56/df7g12/dg17/dg1",
  "0/ddg11/dg26/5g32/dg16/ddg169/dg24/dg16/dg78/dffffdg288/7fffff7g29/7ffffffffdg11/dg29/",
  "dg14/7ffdg20/7g346/7g35/7g41/dg11/7g45/dg50/dg23/dffdg38/7f7ffffff7fdg15/dfd7f7g11/7g1",
  "1/dg11/7g12/7g14/7ff7g13/dffffffff7fffffddfffffdg148/7g12/7g22/7ff77ff7fffff7g22/7ff7f",
  "fffff7ff7g23/7fffffff7ffffffff7ff7g23/7fffdg17/dffff7ffffffdffff7ffffffffdg45/dff7g26/",
  "dg353/dffffdffdg21/dg16/ddg28/dfffffffffdg35/7f7g287/7ff7ffffffff7g23/7g21/7g11/7g10/5",
  "ffffff7g11/dffffdffffff7ffff7g24/7ffff7dg14/dfffff7f7g18/5ff5g16/dg12/5f7ffffffffdffff",
  "fffffdffdg10/7g48/dg29/7g47/dffffffff"]

/-- Packed bitset 13 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask13 : Nat := sunMask% [
  "g38/bg17/bg39/bg23/bg13/dg45/dfffffdg137/1f5fff3fffff9fdg23/7g23/dfffffffffdg11/7g211/",
  "dfffff5g201/dg71/5fdfff5fdfffdfdg57/dg17/7fdfffdg47/dfbfffffbfffbfbfffffbg11/bg39/dg11",
  "/bg11/dg125/7g17/5g191/7fffff5g77/7fffff7fffff7g335/bg11/bf5g23/7g27/7f7g21/3fffffbf7g",
  "479/7fffffffffdg55/7fffdg25/7g17/7g27/7f3g11/1g17/bfffff7g27/7g17/7fffffff7fff7g23/bfb",
  "g21/bg61/bg29/bfffbg49/5fffdfbg11/bg11/bfffff7g39/7g13/5fffff7g21/bg25/7fffbfffffff7g2",
  "3/7g33/7g11/3fffffff7g431/dfffffdg21/bg23/3f1fffffffff9f3g47/bg21/3fffffbg199/7fffffff",
  "ffdf7g23/7g21/7g11/7g11/7fffffff7fffdg47/5f9fffdfbg53/bg15/7fffff7fffffff9fff7fffffffb",
  "g51/dfdg45/7fdfffff7g27/7f7fffffffff"]

/-- Packed bitset 14 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask14 : Nat := sunMask% [
  "g30/dffdg53/dg20/dffdg23/dg23/9f3g23/bdg14/dfffffbg23/dg23/dffdg43/5g15/dfffff1f5fff3f",
  "ffffbg35/dg11/7fdg15/dg190/bg15/bg10/d5fffffbg10/73fbg11/bg27/dg29/9fbg17/7ffddf7g26/d",
  "dg19/7g32/dfffffffffdffdffdg16/7ffddg22/dg21/5fdfffdfdg83/dfffdg25/5bg14/7ffbffdf3ffff",
  "fb7ffbf33fffffbffff3g24/3g20/dfffff5g17/5g25/99g14/7ffdg10/9dffffbbg32/dg19/75ffffffff",
  "5ffdg14/5fd3g158/7ffff3fffffbg12/5fffff7fffff5g16/bg24/dg41/7g10/3g300/7ffff3fff3f3g18",
  "/bffff3fff5ffbff3fffff9fffff3g13/3fffffffff9g17/5g20/3ffff7bffbf3g335/bg23/bfffffbffff",
  "f3g41/bg11/7fffff3g14/7fffff7ff7g15/9ffff7ff7ffffffffbg17/bg15/9g23/dff5g22/7g15/7f7ff",
  "bfff7g17/dfb3f3ffbffffffbf3ffffffdffffbfffffbffbfffffbfffffffff7g14/7ff5g22/3fff3ff5fb",
  "g15/bfbffbbfbg17/bfffffbg21/bg55/bffffffffbffffffffbg15/bfffff3g19/bff5ff75f9ffffff7ff",
  "fffbg10/bffbff7ff7ffffffdff1g23/dff5g13/5ff7fff3fbg15/bffff3dg14/7ff9ffff3ffffffdffbf3",
  "ffffffbfbfffbfbg21/bg17/dff7g331/73fbg21/bg11/7fffffbfffff9ffff77g10/7ffbfffffffff9g17",
  "/5g11/5g10/5fffff5g39/7fffff3f1g87/bg167/7g31/3ff3ffbfffff7g23/7g21/7g11/7g10/3ffffff3",
  "f7fff9ffffbg12/7ff3f7g18/7ffbfb5f9ff3dfbg18/3f3g11/bffffffdff1g26/5ffff3ffffffff9fff7f",
  "f3f7g12/7f77g47/dg29/7ffffffff7fdg33/7f77ffffffff"]

/-- Packed bitset 15 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask15 : Nat := sunMask% [
  "ff7ff77f7ff7fffff7ffffffdff5f5dffdfdffffff5ff5g20/7f7ff7g15/5fdffffff7ffff5ff75ff5f7ff",
  "ffff5fdffffffff7ff7dffdfdg17/efffff4fffffffffbfcg12/dg14/df5fffbg25/5g11/7fffffffff9ff",
  "dffbg25/6g11/7ff5ff5g11/5bf5ffdffffff3fdg17/dff57f7ff7fffff7g18/7fdff5ffffffffdfffbg23",
  "/3fffffffbg11/bffeffffffbfbfffffbffeg14/bffefffffeffffffffbffffffffeg41/effffffbfbg14/",
  "effdffffff6fffffffeffffffffddfdg14/d5fffffffefff6feffd7fffffefefffffeg20/dffdffdcfffff",
  "cfffffffeg11/efffcfefffffcffffffbffff6ffbff6g26/b6fffffbfefff2f6fffffeffb6f6g17/7g21/7",
  "ffbff7f6g11/6bffefebffff65fdg11/dfffffffffdfdffdg12/dfdg14/7fffff5g23/5ffffff7ffff7ffd",
  "fff5g19/dffffffffdfffff5g14/1fffffffffdff2ffff1ag10/b7ffff33ffff73ffff1g24/3g10/dfffff",
  "f6ff9fffff9g11/bf9fffffdfff9fffffdf1g11/1g11/95ff1f19g10/ddffbfbbffff51ffff7g21/dg13/d",
  "fffff55ffffffff1ff1g14/9g157/9fff7ffff7ff1ff5ffffffdf9fff5f5fffffffff5f9g11/7ff5ff3ff7",
  "7fbff7ff7fffffffffdffffdffffffffdg27/7g11/dg14/efeg15/afe9ff8ffffffff9fffffbffbffffdff",
  "cff9afcffbg15/dg13/dffdffffffdfdcfffff9feffffffbffffeg156/1ffff77ffff7ffbff5fffffffff5",
  "f5g14/b4fffff3fffff0ffffb2ffffbff7fffff7fffffffff0f5g15/5g20/3fbff7bffeg10/bg23/bffdg2",
  "0/bffffffffdg59/cg23/cg150/bfffffffdfffffffff9fdffc9fdffcffffffffdfffbffffeffffffffdff",
  "dfffffefffffeffffffdffffdffffffffdfffffdfffbfdg15/bg10/c9ffffcff7fffff7fffff7ff4ffffff",
  "bfb3f6bfbffdg14/bffeg14/3ff6ff7fffffffff9g16/dffffff9f71fffffbf6g11/eg11/5bfffff7f7g17",
  "/9fffff1dg14/bf3ffffff5ffff9fffffbg18/7g17/7ffbg19/3fffbfddff7fffff7fffff7f7bf7ff3ff7f",
  "ffffffffeffff3eg22/76g46/76ff7fb3ff7ffff7ffffffffbffffffeg10/1fffff7ff6fffff6ffffffff9",
  "ffdfffffeffffff5f9ffffffffeff5ffffffffeffbffeff7ff6ffffffdg11/7ffff7ffffff7f9fff7ffffe",
  "ffffffff5ff7fffffeffffffbfbfff7ffef7ff3fffffffffbffefe3f7ag11/effbf3fffff7af6fffafeg18",
  "/bffbg16/7fff7f7g33/9fffffbffafefffffcg11/c9f98ffffffff9fbffffffbfefff9g11/efefffffeff",
  "ffffbffag10/dfffffffffbg23/dffcfefffffcg146/7fffff72fffffffcfffffffff1fdff7ag10/d5ffff",
  "f3fefff0ffff56fcffffffff7g12/0g10/dffdffd5ffff7ffffff1feffffffff5ffeffdffffffffd9f5fff",
  "7g23/3f3g23/5fffffdfff7g17/bg25/3g15/bg163/bfffbf7ff7ffbffcffffff9ffffcg14/bfffff7ffff",
  "f7ff4ffffff7ffff6ff7g21/7ffff7ffffff7g10/4ffffff3f7fff9ffffeffffff7ffff77ff3f7g12/dfdf",
  "f5ff9bfdffffffdfbg18/3f77fb7f7g12/dff1g13/7ffdfff7ffbff5ff1fdffffffff9fffdffdfd5ffffff",
  "fdfff7f7fffff7g42/6fffff6g23/6ffffffff7fdg11/dg17/dfffffddff7fffff"]

/-- Packed bitset 16 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask16 : Nat := sunMask% [
  "g17/7ffffffdff5f5fffdfdffffff5ff5g41/dffffffff7fffffff75ff5f7ffffffdfdg11/7fffdg25/5g1",
  "1/dg12/dg14/dfdg29/7g21/dffdg28/7g14/7g27/7fdg17/dfff7f7g27/7fdg39/7g310/7g27/7g65/7ff",
  "fff7f7g11/7g11/7g26/dffdg12/dfdg20/5g23/7g18/5g19/dg14/5g14/7fffffffffdff7g22/77g10/dg",
  "42/7ffffffffdg23/dfffffdf7g11/7g11/d5fffffdg10/ddg11/dg26/dg13/dfffff77ffffffff5ff5g14",
  "/dg172/dffffffdg17/dg16/dg78/dg293/dg26/5g17/5fffff7fffffdfffff7g23/dg17/7g20/7g334/df",
  "ffffdg107/dff7g24/7f7fffffdg32/7ff7g38/75g31/5g57/dffffdg42/7g22/7fffffddff7g191/7g31/",
  "7g39/7g13/7g65/7g53/7fff7f7g348/7fdg15/7fffff7g11/7fdg39/7g11/7g26/dg61/dfff7g43/7g201",
  "/dffffdg20/7ffffffffdffffff7g29/7g11/7g10/5ffffff7fffffdg35/dffff7g12/dg20/7f77ffff7g1",
  "2/dffdg16/dfff7fffffdff5g10/dfffdfffff5g101/7g38/dff7fffff"]

/-- Packed bitset 17 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask17 : Nat := sunMask% [
  "g42/7ff7g20/7ffff7g24/7ffffffff7g11/7g115/7g53/7g42/3g23/7g29/7g17/bg23/3g310/7g27/7ff",
  "fffbfffff3f7g29/7g21/7ffbff7f7g11/7bfffffbffff7g59/7g29/7g18/7g34/7g51/bfffffbg29/bg26",
  "/bg56/7g23/bfffff3g47/7ffffffff7ff7g602/bffff7g21/7f7g15/7fffff3fffffbg13/7fffff7fffff",
  "ffffbf7g15/7g20/7ffff7g471/7g83/7fffffff7g24/bg107/bg23/bg122/bg74/7g71/7g29/bg29/7g17",
  "/bg10/7g24/bg23/7g35/bg41/bffffffffbfffffbg29/bg20/bg206/7g17/7fffff7fffffbg29/bg17/7g",
  "11/7g26/bg29/7g35/7g59/bg227/7ffff7g36/7g17/3fffffbg11/7ffff7g23/7g36/7ffff7g36/7fffff",
  "7ff7g20/7g101/7g41/7fffff"]

/-- Packed bitset 18 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask18 : Nat := sunMask% [
  "ffffff7f7ff7fffff7ffffffdffdffdffdg32/7f7ff7g15/dffffffff7fffffff7dff5f7ffffffdg10/7ff",
  "fdffdg25/7g24/dg14/dg53/dffdg28/7g11/7ff5ff7g11/7ff5fffffffff3fdg17/dfff7f7ff7g24/7fdg",
  "11/dfffbg23/3g304/6g45/eg11/ef6g47/6g11/6g11/6g14/dg113/dg14/7g14/5fffffffffdff3ffff3b",
  "g10/b7ffff33fffffbffff1g24/3g17/6ffdfffff9g19/dg23/1g11/9fff5f1dg10/ddffbffffffffbffff",
  "7g21/dg19/75ffffffff1ff5g14/9g179/dfbfffdg11/dfbg17/bg21/dg53/dg14/efeg15/bfffffbg14/b",
  "ffbffffdfffffbaffffbg15/dg13/dfffffffffdfdffffffdfeffffffbffffeg162/7ffff7fffff7ffffff",
  "fff5f7g15/4fffff3fffff8fffff2fffffff7fffff7fffffffff8g17/5g20/3fffffbg305/bg17/9fffffd",
  "g17/bg22/efffffeffffffdg53/9ffffeffffffff7fffff7ff6ffffffbfb3g22/bg17/bfffff7fffffffff",
  "9g23/df75g31/7g152/7ff7ff3ff7g14/3g24/eg47/eff7ff7ff7ffff7ffffffffbg26/eg14/9ffffffffe",
  "ffffff5f9g11/dg17/7ff6ffffffdg29/7ffffeffffffff5ff7g18/7ffef7ff3fffffffffbfffff7f7g12/",
  "effbf3ffffffefffffeg20/bg19/7fff7f7g329/77g17/5ffff7bg11/5g11/9g16/7g12/9g17/7ffff7fff",
  "fff5g10/5ffeffdg39/7f3g33/7g17/bg25/7g15/bg178/effffff9g25/7g23/7g21/7g11/7g10/effffff",
  "3f7fff9g17/7ff3f7g12/dffff7ffbbffffffffdfbg18/3ff7fb7f7g12/dff1g20/7fffff5g13/9fffdfff",
  "ff5g11/7f7g48/efffff6g32/7fdg11/dg27/7fffff"]

/-- Packed bitset 19 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask19 : Nat := sunMask% [
  "g66/7f7ff7g15/7ffffffff7g11/7f7ffffff7g10/7g74/7g83/7g14/5ff7g11/7ff5fffffffff3fdg21/7",
  "ffff7g24/7fdg11/dfffbg23/3g19/bffeffffffffbfffffbffeg14/bg17/bffffffffeg41/effffffbfbg",
  "173/bg29/b6fffffbfffff2f7ffffffffbg45/bff7f7g11/7bfffffbffff7g14/dg44/7g36/7g31/dg14/7",
  "g14/dg17/9ag10/bfffffbbg10/bg24/bg10/dffffffeffbg17/bf9g41/9fffbf9bg10/dfffbffffffffbg",
  "56/bg17/bg169/5ff7ffffffff9fffff5fffffffff7fbg14/7ff3g11/7g51/7g44/afebffag14/bffbffff",
  "dfffffbffeffbg29/dg20/effffffbffffeg173/7fffffffff7f7g15/6g11/2fffff2fffffff7g15/2g17/",
  "7g20/7g136/eg614/3ff7fffffffffeffff3eg22/76g47/7ff7fb7ff7g13/bg41/9g15/7f9g11/5fffffff",
  "feffffffff7ff6g36/7ffffeffffffff5ff7g26/3g12/efe3ffeg11/effbf3fffff7ef6fffeg20/bg23/7f",
  "7g50/eg11/efffeffffffffbfbg32/eg20/dfffffffffbg206/7fffffag23/2g16/7g12/2g22/7ffffff7g",
  "10/dfffffdg39/3f3g33/7g17/bg25/7g15/bg178/eg48/7ffff7g24/7g11/7g17/3g224/6g32/7fdg11/d",
  "g27/7fffff"]

/-- Packed bitset 20 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask20 : Nat := sunMask% [
  "913f13f11d13ffdddfdf991bfffffff3fd53d55fffbffb33911b13ff9bbb99db9b99b917f55ddf9ff913fb",
  "59f3b3bb33f11f17913f9g13/9119f7ffffffd11d17b3bb33557ff7ffddffffffff5ffdf7g12/555df7fff",
  "fffd55ff7fddfffd55df7ffffffd55df75fddfff55dff77fff7ddddfffdfdff555fff55fdff55ddf7555df",
  "7d55df77f7ff7133f13f31d13fb9d9fff9d13fffffff3fd535f5ff733bff3931f93fb9d9f975d131bbd131",
  "31d9f5b9d53f35d1333bf33f31d1713fddf171ff353fd1b531fff131d53ffffff3f3f33f13f13f11913f99",
  "99b3f9bf3fffffffff953ffffff9b9b9fffffffff9f9bfffffff9991311199f599913f1591333bf3ff11d1",
  "7ddfddffd9fff51f9135119ff111b73111d17333b33557fd7f99fdff999db1fd97ffffffff1ff53fdddff7",
  "39953d1fb53fb99db9159531999531139f79f9f53f55dd733fb73111d571139df155ff351f953f119f7f51",
  "95b5f1d57333b7fd5ff57fd5d57fddddfffdd57fffffff7fdf7777ff7ffffffd5dff7fdfdffdf5df75dfff",
  "7d55fd75ddd57f55ff777ff77575d57557dffdddfff55fd57555ff7575d57555d7777ff77557f57f11917f",
  "99f9f1f991ffffffff3fb77df5df713d91f911b57fddfdf935f171ff917ffffff199957f159ff37bb37111",
  "d17333bbf171ff7d1ff17391bf7151b5f999d9ff33b3ffffffffb99fffb9d9bdfdb9bfffffffbfbfbdfdff",
  "fbfbbbb9f9b9bfbd99b9bf99b9b999b9f9f9ffffffffbd99bbbbfbb9b9d9f9fff9f9f9ffbfbfbbb9b99ffb",
  "b99db9b9f9fffffff55ff77ff5917ffd9df1fdb17fffffff1f957555dff1bf91799dbdfffffdff9d99f19d",
  "917115d9f19f917f1df1733fbb7ffffff3179df155ff7d9f9bf337bf711d957135d37337b37ff3f13fff91",
  "fff999b9f9b13fffffffff9735f5df7ffffff9f3b13ff999b9ff9131f9f139f999f1fb91fff79133ffb3b1",
  "ffd971f399f1f1ff35ff9135f5df79f99db1f1d173f3ff3333f33f51f13f9999b5fdd57fffffff5fd57755",
  "df7139913fffffff999fb915913f9991355fdd71b991bff7d57ffffff55fd57b33bbf1f1ffb51f9131119f",
  "7555d57111d17bbbbbb11ffbff3fb3ff9f99f1ff91ffffffff1f95f75fdff17ff1f91fb1ffff9dff1f91ff",
  "9fb1fffffff19f91ff1f91f37fb3fffffff11f9ff15ffff51f91f11f9ff11f95fffffff33fb3g145/777f5",
  "7f75d77ffdddf7ffd57fffffff7fd7ff75df77fdd57f7ff57ffdddff75d577fdd77775dd7fffffff7dddf7",
  "7ff777f5d577f7ddf775ff7ffffff775ff7ffffff775dff777f77f7ff77f11937f9f9bbffd9f7fffffff3f",
  "b73fdddf7f7bfb3f11b33f99dbbf17f33f99933f11fbff999bbf55d77fbbbbbf15f37f139bffffffff3f93",
  "ff119f7f1197ff11d37f3fb33g145/73f37f559f3fd9b9fff9913fffffff5f953f57df7f7bb33ff3b33fdd",
  "ddffdd99bfd9913f519d7fdb993f55d13f7bb33f51d17f57fdff51ff3fdf99bff9ff7f51953f73dfff73bb",
  "3f77f77f7fff7g10/77g13/77ff7f7ff77f77f77g16/7ff77ff7ffff77f77ff7f7fff7f77ff7f7ffffff7f",
  "f7f7ff77f7fff7f77ff7ff7f7fffffff733f33f3fb3ffbbbbf7fbb33fffffff3fbf377ffff73bb33fbfb33",
  "fbbbbbfffbbbfbbb33733fb77bbbb3f37b7373bb3373ff37733fbf773fff73fbb37f7ff7ffffff733f37fb",
  "fbbb133f13f9bb9bf9bbbf1fbb13fffffff1fbd3557ff713fb13913b13ffffff917b139bbb53113b9799bb",
  "bbf57f93ffffff333f3799bbfff53ff375ff57513bf7593f5399bfff737bf3d1ff13f15f13f9db9b1fd933",
  "fffffff1f953555df717d9b3fffffffddddf91591b19d9171159975ddd57f15f33ffffff115d1711799fff",
  "ffff55fd571f59f7515973117f1f337b33113f17f9999bf9999b1f9f93fffffff1f953555df713999f911f",
  "93f9999b917b133bfb339119971ff913f9d99b33bb3f999ddf99b99f151ff3fffb13bfd9ff113973111d17",
  "333b37g288/133ffff3f9f3ff9bfb1ffbf3fffffff3f9f3577df79399f3d75ff7fbd9fb935ffffb9ff3131",
  "9f71bfbf3f359f333bbf3d75df73339ff171ff353f9ff5f5df7575df7131df73b3bf71fff37fffffffffbb",
  "fdffff7fffffffffb7f7ffff7fffb339ffb33fffbbbbffbf3ffffff1ffbb7fffb3ffffb333ffb331fff37f",
  "fffff9ffff35ffb3b1ffbf71ffb731fff77ffffff577f57g12/5fdd77fffffffffdf755fdff57dd57d55f5",
  "7ffffffd55d575ddd5f5f5dd75ddd5ff55d57ffffff575f57d57ddf555ff7f5fd57fffffff55d5755ff57f",
  "7fff7113f13f13f13f9ff9b1fbf13fffffff1ff53557ff71bff139f3f13f9bf9fbf7f13ffffff913fd71db",
  "f13ffff1377ff77333fb7557fdf15bff3f3ffb3113fff113f5399bfbf33bff313ff13f1d9fff9df9b5ffd7",
  "7fffffff1f953555df7bbd9fb99db9bf9d99b9159135fdd5g14/15d5333fb33f15d9799799ff75ff751fb1",
  "35559f711595b115d17337f335f7ff7g12/dfddfffffffffdfdffddfdff7ffff7dd5g11/7ff75fddf75d5d",
  "f75dddf7fd5df77ffff75d5ff7fd7dff5ddff75dfdf7ddddffffffff5d5df77f7ff7"]

/-- Packed bitset 21 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask21 : Nat := sunMask% [
  "913f13f11913fddddf9f9913fffffff1f953d55ff7bffb33911b13ff999b99d99b999913d55ddf9ff913f1",
  "59f3b3bb33f11f17913f9g13/9119f7ffffff911d17b33b33557ff7fdddffffffff5ffdf7g12/555df7fff",
  "fffd55ff7fdddffd55df7ffffff555df75dddfff55df777fff7ddddffddfdff555fff55fdf7555df7555df",
  "7555df7777ff7133f13f31d13fb9d9fff9d13fffffff3fd53575df733bff3931f13fb9d9b935d131b9d131",
  "31d9f1b9d13f35d1333bf33f31d1713fd9f171ff353fd13131dff131d53ffffff3f3f33f13f13f11913f99",
  "99b1f99f3fffffffff953ffffff9b999fffffffff9f9bfffffff99913111997199913f1591333bf3ff11d1",
  "7ddfddffd9fff51f9131119f7111953111d17333b33557f57f99fdff999db1f995ffffffff1ff53ddddff1",
  "3995391fb53f999db9159531999531119f71f9f53f55d5733fb73111d571139df151ff351f953f119f7f11",
  "9531f1d57333b7f557f57f55d57fddddfffdd57fffffff5fdf7777ff7ffffffd55ff7fdfddfd55df75dfff",
  "7555fd75ddd57f55ff777ff77555d57557dffdddfff55fd57555df7555d57555d5777ff77557f57f11917f",
  "99f9f1f9917fffffff3fb775f5df7139917911b17fddddf915f1719f917ffffff199917f159ff33bb37111",
  "d17333bbf151ff751ff171119f711195f999d9ff33b37fffffffb99fffb999b9f999bfffffffbfbfbdfddf",
  "fbbbbbb9b9b9bfb999b9bd99b9b999b9b9f9ffffffffbd99bbbbbbb9b9d9f9bff9f9f9ffbfbfbbb9b99ff9",
  "b99db9b9f9fffffff557f57ff5917ffd99f1fd917fffffff1f957555dff13f91799db9ffdfddff9d99f19d",
  "91711599f19f917f15f1733fb37ffffff11799f155ff7d9f99f337bf7115957115d17337b37ff3f13fff91",
  "fff999b1f9913fffffffff9535f5df7ffffff9f1b13ff999b9ff9131f9f139f999f1f991fff59133ffb331",
  "ffd171f399f1f1ff35ff9135f5df79f99db1f1d173f3ff3333f33f11f13f9999b5fdd57fffffff5fd57555",
  "df7139913fffffff999fb915913f99913555dd7199913ff5d57ffffff55fd57333bbf1f1ff351f9131119f",
  "7555d57111d17bbbbbb11ff1ff3fb3ff9f99f1ff91ffffffff1f95f55fdff13ff1f91fb1ffff99ff1f91ff",
  "9f91fffffff19f91ff1f91f33fb3fffffff11f9ff15ffff51f91f11f9ff11f95fffffff33fb3g145/777f5",
  "7f75d57ffdddf7ffd57fffffff7fd5f775df777dd57f7ff57ffdddff75d577fdd57775dd7fffffff75d5f7",
  "7ff77775d57777ddf775ff7ffffff775ff7ffffff775df7777f77f77f77f11933f9f9bbff99f3fffffff3f",
  "b73f55df7f3bf33f11b33f999bbf15f33f99933f11fb7f999bbf55d77fbbbbbf11d37f139bffffffff1f93",
  "ff119f7f1197ff11d37f3fb33g145/73f33f519f3fd999fff9913fffffff5f953f55df7f7bb33f73b33fdd",
  "ddffdd99bfd9913f51997fd9913f55913f7bb33f51d17f57fdff51ff3fdf99bff1ff7f51953f51dfff73b3",
  "3f77f77f77ff7g10/77g13/77ff7f7ff77f77f77g16/7ff77ff7ffff77f77ff7f7fff7f77f77f77ffff77f",
  "f7f7ff77f7fff7f77f77f77f77ffffff733f33f3fb33fbbbbb7fbb33fffffff3fb7377ffff73bb33f3fb33",
  "fbbbbbfbfbbb7bbb33733bb77bbb33f37b3373bb3373ff37733bbf773fff73fb33777ff7ffffff733f37fb",
  "fbbb113f13f9bb9bf9bb9f1fbb13fffffff1fb53557ff713fb13913b13ffffff917b1319bb13113b9799bb",
  "9bf17b13ffffff333f3799bbfff53ff355ff57113bf7113f5399bfff333bf3117f13f15f13f9d99b1fd913",
  "fffffff1f953555df713d913fffffffddddf91591319d9131159975ddd57f15f13ffffff115d1711799fff",
  "ffff55fd571f59f7115953115d1f337b33113f13f9999bf9999b1f9f13fffffff1f953555df713991f911f",
  "13f9999b9159133bbb331119971ff913f9d99b33bb3f999d9f99b99f151ff3fff9139f99ff111953111d17",
  "333b33g288/133ffff3f9f3fb99fb1ff9f3fffffff3f9f3575df71399f3d75ff7fb99fb935ffffb9ff3131",
  "9f71bf9f3f359f333bbf3575df71339ff171ff353f9ff575df7575df7131df7333bf31fff33fffffffffbb",
  "f5ffff7fffffffffb7f7ffff7fffb339ffb33fffbbb9ffbf3ffffff1ffbb7fffb3ffffb333ffb331fff37f",
  "fffff1ffff35ffb331ffbf71ffb731fff37ffffff557f57g12/5fdd57fffffffffdf755fdf757dd57d55f5",
  "7ffffffd55d575ddd5f5f5dd75ddd57f55d57ffffff555d57557ddf555ff7f5fd57fffffff55d5755fd577",
  "7fff7113f13f13f13f9bf9b1fbf13fffffff1ff53557ff713ff139f3f13f9bf9f9f7f13ffffff113f9719b",
  "f13ff7f1377ff77333f37557fdf153ff373ff33113fff113f5399bf9f333ff311ff13f159f3f9df9b5fdd5",
  "7fffffff1f953555df79bd9fb99db9bf9d99b9159135ddd5g14/1591333fb33f15d1711799ff55ff351f91",
  "31159f7115953115d17337f335d7ff7g12/dfddfffffffffdfdffddfdff7ffff7dd5ff7ffffffff7ff75dd",
  "df75d5df75dddf7fd5df77ffff75d5df7fd7dff5d5ff75dfdf7ddddffffffff5d5df77f7ff7"]

/-- Packed bitset 22 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask22 : Nat := sunMask% [
  "fffffffbbffbg19/bfffbg15/bffffbffbbbfbfffbfbg17/bffbbbbfbffffffbbg34/bbbbfbffffffffdg2",
  "7/ddg10/ddfffffdffffff7fffffffffddfff7fffffffdfdff7g17/5ffffffffdffffffff5d5df7fffffff",
  "f7ff7fffffff3fff7fffdg25/77fffffb7fff7fbffffbffff7dbg10/dbfdfffbfdffbbg10/33ffff1ffff7",
  "73fdffffffff13fdf7g20/bbf3fbbbfbg38/bffbfffffffffbff7bfffffbbbf3fbfbffbbg36/3ff33f7fff",
  "bbbbfbg13/bfffbg13/3fff3fffdfff7fffff7fbf3fbfffbf3fbg11/df7fffff3fffffff3fff3fffffff3f",
  "9fffffff3f3g11/7fffffffdfffbfbfffffffffddff7fddg16/7fff7777ff7ffffffdg13/7ff7ddffffddf",
  "fff7ffff7f5fffff7fff7g13/dffff77fdf7ffffff777ff7ffffff77fff7fffffffddbfffd9g16/7fbffff",
  "5dff5fdfff95fbfffdffffbfffffdff9fffffffffd99fff5fbff7g11/37fbff1g17/7f7fffbfddfff77g11",
  "/9bffffddg17/bfbg15/bfffffffffbfbfbff99g15/bfbfffbbffbg17/bfbfbfbfffffffb99ffffdg17/5f",
  "f7g19/5f9f7555dff5ffff7ddfbfffffffffbfffff9d9ffffffff7ffbf7f5ffff7g12/37g10/bf9fffffff",
  "f51dbf77ffff777fff7g35/b5g22/bbg11/9fffff5g11/3ffffbg12/5ffffbfffffbg14/7g40/7fdfff7g3",
  "1/9ffd7fdffbffbfffffdg14/bffbfffffffff7g10/d7fdffbg306/7fff7g25/7g11/7fff7fffffff7fff7",
  "ffffff77fff7g12/77fff7ffffff7f7fff7ffff7g18/7f7fff777ff7g41/7fffff7g14/7ff7g38/7g23/5f",
  "fffffff7g157/55ff7ff9bg15/5f9fff5fdfff7fff7g15/bfbff99fff5fff7fdfdf7f5ffffffbbfbffffff",
  "f77ffffdfff7fff9fbffffffff3bf3ffffffff3bf3fffffff7fff7g26/7ff7f7fffff7fff7g23/7fffff7f",
  "7fffff7g35/77ff7ff7g16/bfbfffbfbg15/3fbfb7ffffff7fffffffffbfbbffffffffbffffff73ffff7bb",
  "bfbf3fbfff3fbfbffffff7bg11/3fbfbg32/bffffbbg16/3ffff777g21/b37fffdbbfff99ffff99bg34/7g",
  "10/5fbfffbfffff7f7g10/5g23/dfdf755fff7dg18/7fffffdffff55fdf7g24/57fdffffffff77fdf7ffff",
  "ff55fdf7ffffff7ffff7ffffffffdbfbfffffbg17/bg33/bfffffdg11/9fffffbg11/9g11/bfbfffffffff",
  "bg11/bg297/bfbfbffdg20/3577df7dfdff7fffffffbfffbfb7ffffb9fffbbffff1bfffbffffff77bbf3ff",
  "fffff3f9ff3ffff3g12/575df77f5df7fbbbg35/bff7ffff7ffffffbffbf3ffffffbffbf3ffffff7ffff7f",
  "ffbfffffbff3ffbf3g17/37ffbfbffffff3ffbf73ffff7g39/df755ffff57ffffd5fff7fffffff77ff7ddd",
  "dff5ffff7ddfdfff7g17/77fff5ffff7fffdf7fffffff55df77ffff7g13/dfffbf9g41/bfffffffffbffff",
  "fffdfffffdg35/bg11/9g12/bffbfffffffffbg21/1f9f3g12/bffbfbf9ffffbb7bf3dfddg15/3ffff3ffb",
  "f3ffffff9bfdfffffff77ffbf3ffffff1f59ff3f7ff7g37/dffffddg10/ddg12/7ff7dfdg44/7fffff7g23",
  "/7"]

/-- Packed bitset 23 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask23 : Nat := sunMask% [
  "fffffffbbg22/bg24/bffffbfffffbg24/bfffffffffbbg35/bg12/dg39/ddfffffdg52/5g42/7g95/7g21",
  "5/3g11/7fffff7fffffbfffff3g29/3g11/3g11/3g23/bg12/dg39/dg29/7g35/7g60/7g17/7g10/bg24/7",
  "g17/7ffff7g23/bffffff7g65/bg29/bg83/5g17/dg65/bg23/7g64/bg47/7g66/7g46/bg23/bg577/7g19",
  "0/55g22/7g11/7g24/bg10/dfffff7g17/77g35/bg10/7g35/7g41/7fffff7g59/bg23/bg23/bbg21/7fff",
  "fffbfffffbg11/bg11/bg59/3g28/b3ffffdfbfffffffff9bg35/7g16/bg18/5g23/dg10/dg18/7g40/5g1",
  "1/77g467/bg34/dg24/bdfffffffff5g24/3ffff7g30/bg52/bg144/7g11/7g23/7g17/7g180/bg34/1g16",
  "/bffffffbffffbbg23/3g16/9bg10/7g17/3g59/ddg94/"]

/-- Packed bitset 24 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask24 : Nat := sunMask% [
  "fffffffbbg22/bg24/bfffbbfffffbg23/bbg59/dg39/ddfffffdg16/ddg11/dffff7g17/5g17/dddg22/3",
  "g34/7fffffbffffffbffffbfffffdbg10/dffffffbffffbbg10/77ffffdffffffbg185/bg17/7g11/7ffff",
  "f7fffffbfffff3g29/3g23/3g11/7g11/bg52/dg23/dfffff7g35/7g11/7f7g22/ddffffdbg16/7g10/5ff",
  "fffd5fffffdffffbfffffdg12/d9ffff5ffff7g12/7ffff5g17/7f7fffbfdg17/9g52/bffffffbg22/bg35",
  "/b9fffffdg40/5g17/dg17/9g17/5g29/bg11/1g76/bg11/9fffff5g11/3g17/5g25/7g40/7g41/7g41/7g",
  "755/d5fffffbg16/5g11/7g24/9ffffdfffffdfffff5g17/77g23/bg11/bg10/7g35/7g41/7fffff7g35/7",
  "ffffff7g16/bfffffbg17/bg41/bffff7ffffffbfffffbg10/7g12/bg41/bbg16/3g28/b3ffffdbbfffbbf",
  "fffdbbg34/7g10/5fbfffbg42/dg10/dg18/7fffffdffff55g28/5g11/77g10/55g455/bg59/bdffffbfff",
  "f9bg46/dfdfffffdffffbg52/bg23/7g17/3g23/7g11/3fffff7g53/57fffff5g11/7ffffdddg10/dfffff",
  "7g17/77fffdg23/7g186/1g23/bffffbbg23/3ffff3g11/dg11/7g11/1f5fff3f7g57/ddg94/"]

/-- Packed bitset 25 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask25 : Nat := sunMask% [
  "fffffffbbg22/bg29/bfffffbg24/bfffffffffbbg48/dg40/dg12/7g45/7g354/3g17/7g11/3g29/3g11/",
  "3g11/7g90/7g15/7g35/7g36/ddg22/7g17/5g16/dg12/d9ffff7g16/37ffff7g23/bffffff77g11/9g52/",
  "bffffffbg16/bffffffbg454/7g522/7g232/ddg34/7g24/bg10/dfffff7g17/7g36/bg10/7g35/7g41/7g",
  "65/bg23/bg46/7fbffffbfffffbg11/bg71/3g29/37fffdg11/9g36/7g16/bfffffff7g45/dg59/5g11/7g",
  "468/bg34/dg24/bdfffffffff1g12/7g11/3ffff7g30/bg197/5g11/77fffffdg10/dfffff7g137/dg60/b",
  "g34/1g29/b7fffdfdg16/3g16/9bg10/7g17/bg42/dg112/"]

/-- Packed bitset 26 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask26 : Nat := sunMask% [
  "fffffffbfffbg19/bfffbg25/bfbfffbfbg17/bffffbbfbffffffbbg48/dg27/ddg10/ddg12/7fffffffff",
  "ddfff7fffffffdfdg20/5ffffffffdg181/7fbfffbg55/bfffffffff3g48/3ffffffbfffbg13/bfffbg13/",
  "7fff3g13/7fff7fffffff3fbg13/7g13/3fff3fffffffbfbfffffff7f7g39/7g23/777fff7ffffffdg13/7",
  "ff7ffffffdfffff7ffff7f7fffff7fff7g18/77fdg21/7fff7fffffffddbffffbg23/ddff5ffffff5g19/9",
  "fffffffffd9dfff5fbg14/37fbff5g23/bffdfff77g11/9bg23/bfbg25/bfbfbffb9g15/bfbfffbfffbg79",
  "/5f9f7ffffff5fffffddg28/7ffff7f5g17/3g13/dg14/7ffff777fff7g36/dg35/dg22/bg121/7fdg11/d",
  "g17/bg333/7fff7g37/7fff7fffffff7fff7ffffff77fff7g24/7f7fff7ffff7g18/7fffff777ff7g295/5",
  "5ff7ffbbg15/7f9fffffffff7g19/bfbffbffffdfff7fdfdf7f5g17/7fffffffff7fffdg22/3g10/7fff7g",
  "26/7ff7fffffff7g27/7fffff7f7g65/bfffffbg17/bfffbg29/bffffff7bffff7ffffffbfffffbfffbfff",
  "fff7bg48/bffffbg17/3g29/37fffffbfff99ffff9dbg34/7g16/bg44/dff5fffffdg59/5ffdffffffff7f",
  "fdg20/7g13/dbfffffffbg17/bg33/bfffffdg11/9fffffbg11/9g333/bfffbg23/377fff7g25/bbffffbf",
  "fff1ffffbfffffff7bbf3fffffff3f9ff7ffff7g21/df7fbbg36/bff7ffff7g11/7g18/7g14/bfffffbf3g",
  "17/77g62/dfff5g11/5g11/77ffffdddfffffffffdfffff7g31/dg33/dg65/dfffffdg73/bg21/1fbf3g25",
  "/b7fffffddg15/3fffffffbf3ffffff9bfdfffffff77ffff7g12/bg42/dffffddg10/ddg15/7g47/7fffff",
  "7g23/7"]

/-- Packed bitset 27 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask27 : Nat := sunMask% [
  "fffffffbfffbffddg15/bfdfbdfdfffffffffdfffffff9bfbfbfbfffbf9fffffdff9ffffffff9ffbbbbfff",
  "b9fffdg17/9ff9g10/9dg44/ddfdffffffffddfffffdg16/ddfdf7fffffffdfdff7ffffffdfdfffdfdff5d",
  "ffffddfdfffdfdf7dffdfffffdg15/3dff3ffdg20/35f5ff777fff7d75ffffbffffff7ff31ffffb93ffffd",
  "fdffffbffff33fffff35ff777ffffdfdfff57ffffd7g21/bfffffffbfffffbfffbg17/bffffffdg16/bfff",
  "ffff9fffbfbffffd9fffbg13/9ffffddfffffdffffdffffff9ffff9ffffbbg18/b9ffffbbffbg13/5fff3f",
  "dddff77dfffd7fffffb99fbf37bf3ffffff5ff9f7g12/b3fbf7f11dffddfdff5f5ff7d5fff7f9f9fffffbf",
  "bg19/dfff7fdddg20/77fff7ffffffdddffffdffffff7ff75dfff7ddg16/77fff7f75fff5f7dffdddfff55",
  "g10/7f5df7g19/91bfff99g21/df5dff57dffff55ffffddffff37fff1ff9fffffffff99dfff5f9ff77ffff",
  "f11dfff7ffffdfdfffffffffbbfbff5f5fffbf9dg16/dbffffddfbg13/bfbfbdfdfffffffffdfdg10/bfbf",
  "b9f99fbg13/bf9ffbbg10/dfffffdfdg10/bfdffbf99fbbf9g23/d9g15/5fdffffffff5fffffdddg15/59d",
  "dffffffffdffdfff1ffff7g11/757dffffffffddfdffffffff5ff9ff7g44/bfbdffdg16/bbfbfffbfbffff",
  "ff9ff9ff9fbdfffff9ffbffbfffffdffffffffdfdfffdffdffdffdff9fb9ffbf9dffbfbffbfffffff5fff3",
  "fdfdg15/5fff7f7fff7f7fff7fffffff9f9fbf3fbf3fffffff5fdf7fbfffbfffdfffffffff5fdf7f7g25/d",
  "f7fffffffbfbfbg295/75ff7ffddg28/dff7f7fffffffdfff77ff77fddf777fdf7fffffffffdff77fff7ff",
  "ddff7f7dff777ff7fffffff7fff7ffffff7f7g304/ddbfffd9bg15/df9fffdfdg16/dffffffbfbfd99fbfd",
  "f9fffdfdfffdfdg10/9dfffdffffffdffffdfdg10/99fbffffffffbg10/7fff7g26/7ff7ffffffff7g26/7",
  "fffffff7fffff7fffff77ff7f7ffffff7ff7fffffff7fff7fffff7ff7g16/3fffffbbg16/3fff377ffff77",
  "fff7g17/bfbbff373fff7fffffff3ffff73bff7ffffff7g12/7fff7fffff7ffffff7ffff7fbfffbfffffff",
  "bbbfbfbbbg15/3fbf3f77ff7g19/37bf3bbbbf33bfbf7fbbffff7g23/77ff777fff7fffff77f3ff3bfbg17",
  "/dffbf9dbg15/1f9fb5d5dffdg12/ddffff37ffff9dff755fdf7g19/15df7557dffffffff55fdff9ffbff5",
  "f5df3ff7g17/9bffff99g19/3ff5ff7ffdfffff5fffff9bfbfffbf3bffbf3fffdffbffdfffff9ffffbbfff",
  "f9ffffffdffff5ffffffff7bff9ffbf39f3ff5df7g305/7g19/7fff7777ff7d7dff7dfdfffffddg17/dffd",
  "ffffff7fdff77fff7f77fff777dff575ff75ffdffdffdf75f5df77f5ff7g21/bg17/bff7ffff7ffffffdff",
  "ffffffbfbg12/1ffbf7fffffffffbff3ffbf7fffff7ffffffdffff75fffff9ffff73ffbff7ffff7g39/dff",
  "55fdff57fffff57g10/77fff5dddffffffffddfdfff5g11/75ffff57fffdddffff5fdg10/7fff7g18/5fff",
  "ffdg17/5ffff557ff7dfffffdf7g11/7ff7fffffff7fff7ddg10/7ffff7f7fff7ffffff55fffff7fff7f5f",
  "fffdf7ff7g21/bfffdfffbg13/3fbf3ffffffffdfffdddffff9d9fffb7ff35fddg15/3ffff33fbf7f15df7",
  "ddfdfff75ff755fff7d5f9f71f59ff3ffdf7bbfffbg31/dffffddg10/dd5g14/7ffffffddg16/7ffffffd5",
  "ff7ff7fffdfdff77ffff7ddg10/7f7fffffffff"]

/-- Packed bitset 28 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask28 : Nat := sunMask% [
  "fffffffbg23/bg24/bffffbfffffbg29/bbg35/bg45/ddg10/ddfffffdg16/ddg11/dffff7g17/5ffffffd",
  "g10/dg24/3g34/7ffffff7fffffbg10/9g11/dffffffbffffbffffff3ffff77ffffdg192/bg17/7g11/7ff",
  "fff7fffffbfffff3g35/3g17/7g35/dfffffddg33/dffffffdffffff7fffffffffddg23/77g10/dffff75g",
  "10/7f7g22/d5ffffddg23/5fff5fdffff5fffffddfffffffffdg13/dffff5ffff7g12/7ffffdg17/5f5fff",
  "ffdg17/dfffffdg46/bffffff9g16/bg42/9fffff9g40/5g10/5ffffffdg17/dg10/dffffff1ffff7g24/d",
  "g10/5fffff7g186/7fffff7fffff7g29/7g23/7g342/dfffffdg53/dfff7g17/7g11/7f7g27/7f7g304/dg",
  "23/dfffffdg29/dfffffdg11/dg17/dg11/dg35/7g30/7g46/7g17/7g30/7g16/bfffffbg17/3ffff7ffff",
  "ff7g28/73g11/3ffff7g11/7g12/7g36/bffffbbg16/3g29/37fffbbbfff3bfffffbbffff7g28/77g10/7f",
  "bfffbfbg22/dg17/dffff5dffffdg12/dg11/dffff55g28/5dg10/75g10/dg55/7g89/7g359/dg21/dg47/",
  "dfdfffffdg45/7g35/7g17/3g23/7g11/3fffff7g47/55ffff57fffff5g11/77fffdddg16/7g11/77ffff5",
  "7fffddfffffdg16/7g186/3g23/9fffffb7g22/3ffff3ffffff17fffddg10/75g10/1f5fff3fffffbg36/d",
  "ffffddg10/ddg47/d7fffff7g39/"]

/-- Packed bitset 29 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask29 : Nat := sunMask% [
  "g11/bffdg18/dfbffdg17/bbfbfbfbfffbfdfffffdff9ffffffff9g10/9g21/bg13/9dg56/ddfffffdg16/",
  "ddfdfffffffffdfdg21/dfffffdfdfffffff7dffdg25/3ffdg20/b5f5ff77fffffd75g11/7ff3dffffb93f",
  "fffdfdffffbffff3fffffffdfff77ffffdg12/7g21/bg158/bffbg13/7fffbfffffff7dffff7ffffffddff",
  "f77bfbfffffffffbg17/bffffbffffdfdfffffffff5g13/bfbg26/ddg34/dffffdffffff7fffdfffffddg2",
  "4/dfff7f7dffddffff75g10/7f5dg27/ddg23/dfff57fffff5dg10/7ffffdg13/ddfff5fdff7ffffffffdf",
  "ff7ffffdg17/dfdfffffddg22/dg18/bffdg24/bfbffff9g16/bfbffbg17/dg12/bffffff9bffbf9g40/5f",
  "dffffffff5ffffffdg16/ddfdffffffffdffdfff1ffff7g24/dfdffffffff5ff9ff7g168/dg17/5fffff7f",
  "ffff7g11/dfbfbg13/5fff7fffffbg57/bfbg299/7ffdg29/dg17/7fffffdfff7ffff7g20/dfff7f7fff7f",
  "fff7g11/7ffffffff7g310/dfbg15/dfffffdg25/bfbfdfdfbfdf9fffffdfffdfdg11/dfffdg11/dfdg11/",
  "dg25/7g26/7ff7ffffffff7g26/7fffffff7g17/7fffffffff7g17/7ff7g22/bg17/7fffb77ffff77g21/b",
  "ffbffb73g11/7ffff7g11/7g12/7g23/bfffbfffffffffbffffbbg15/7fffbg25/77bf7ffbffb3ffbf7ffb",
  "ffff7g23/7ffff77fff7fffff77f3ff3bfbg22/bdg16/7f9fb5f5dffdg13/dffffbfffffbdfff77fdf7g24",
  "/7f7fffffffff77g10/df5df3ff7g24/9g22/7ff7ffffffff7ffffffbfbfffff7fffffbfffdffbffdfffff",
  "9g17/dg14/bfffffbf7bf7fffdf7g344/dffffffdg29/dg17/dg11/dg10/ddffffdg24/bg17/bff7g11/dg",
  "23/1ffbg11/bff3ffbg20/7fffffbfffff3ffbg50/55fdff57fffff57g10/77fffddddg11/dfff5g12/dff",
  "ff57fffddfffff5fdg14/7g53/dfffffdg29/dg47/dg26/bfffffffbg15/bfbg20/d9fffbfff3g19/3g12/",
  "ddfffdfffff7fff77ffff7f7fff7ffd9ff3ffdf7bffffbg31/dffffddg10/dddg14/7g24/7fffffffdffff",
  "f7ffffffff77ffff7g12/7f7fffffffff"]

/-- Packed bitset 30 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask30 : Nat := sunMask% [
  "fffffffbfffbg19/bfffbg20/bffbfbfbfffffbg17/bffffbbffffbg94/dfffffdg17/dfdf7fffffffdfdg",
  "11/dg15/dfdg11/dg165/bfffffbfffbg41/bg11/bfbfffffffffbg47/bg25/bfffbg13/7fff3g13/7ffff",
  "fbfffbf3fbg13/7g13/3g21/7g37/dfff7g25/7fff7g13/dffffff7ff7fffffffdg17/7fff7ff7g10/dfff",
  "ff5g12/5df7g19/9fbfffbbg23/dg10/5g19/9fffffffffd9dfff5fbg15/7g24/dffffffdg43/bffdg22/b",
  "fffbffbg16/bfffffbg36/9g46/5fdg15/dg31/dfff1g29/dfdg11/9g73/bg68/bg46/7fff7fffff7g17/b",
  "f7fff3fffffff7fff7g23/7g29/7g307/77ff7g37/7g11/77ff7ffdffff7fff7g26/7ffff7fff7g325/dff",
  "ffffbbg15/df9fffdfdg16/dffffffbfbff99fbfdfffffdfdfffdg12/bdg15/dfdg33/7fff7g26/7ff7g35",
  "/7g20/7g32/7g19/bfffffbbg16/3fffbfffffff7g21/bfffffff3g11/7ffffffbg22/7g36/bffffbg17/3",
  "g29/37fffffbffffbffffffbg28/7fffff7g12/bg48/dg65/df7fffdg11/dg11/df7g21/bg25/3g20/dg12",
  "/bfbfffdfffffdfffff9fffffbg11/dg13/7ffffffff7bf7fffff7g325/7fff7f7fff7g14/dg34/7fff7ff",
  "7ffff7fdfff7fff7g14/5df7fffff7g39/bfffffff7g35/7fffffffffbfffffbf7g17/7g15/bg51/5fdfff",
  "ffffff5g11/77fffffddfffffffffdfdfff7g12/7ffff77g10/dfdg10/7g22/dg71/dg29/dg65/3fff3g25",
  "/bfff3g19/3fffffffff7fffff7fffffff7fff7f5fff7g55/dfffffdg11/dg15/7g35/7g11/7fffff7g24/"]

/-- Packed bitset 31 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask31 : Nat := sunMask% [
  "g11/bg23/bg20/bbfbfbfbfffffbg17/bfffffbffffbg94/dfffffdg17/dfdfffffffffdfdg21/dfffffdf",
  "dfffdfdg31/bg23/bfffffff7g27/bfbg11/bg35/7g35/bfffbg41/bg11/bg31/dfffffdg21/bg25/bbffb",
  "g13/7fffbg13/7g11/3fbg29/bffff3g11/7g10/bg33/7g25/7fff7g13/dg15/7fdg21/7ff5fffff7ffffd",
  "dffff5g12/5ff7g50/dffff7fffff5g31/dfff7fdg10/ddg28/dfffffddg76/9g16/bg24/dg17/9fffff9g",
  "24/bg15/5fdg15/dg31/dfff1g17/d7dfffffffffdfdg201/5fffffffff7f7g11/dfffbf7fbfffffffff5f",
  "ff7g23/7g29/7g308/7ff7g32/dffff7g11/7ffffffdff7f7fff7g26/7ffff77ff7fffffff7fff7fffffff",
  "f7g312/bg15/df9fffdfdg23/bfffff9fbfdfffffffdfffdfdg11/dfffdg11/dg39/7g26/7ff7g35/7g32/",
  "7g14/7ffffffff7g22/bg17/7fffbfffffff7fff7g20/bff3fbfff7g17/7g19/7fff7g32/bbg21/7fbfff7",
  "7ff7g19/3ffffffbbf7fbfff7fffffff7g23/77ffff7fff7fffff7ff3ff7g27/bg17/9fbfffdg65/dg11/d",
  "g13/3g20/bfffffbbg22/5ff7ffdg11/9bfbfffbfffffbf3fffdfffffdfffff9fffffbffff9ffffffdffff",
  "dg12/dffff3bf3g311/7g19/7fffff77ff7f7fff7fffffffffdg40/7fffff7dfff77ff7fffffffffdf7ff5",
  "ff7ff5g42/bg23/bg35/bg35/bg51/5fdfffffffff5g11/7ffffffddg15/5g12/5ffffd7g10/5fdg10/7g4",
  "6/7fffffdg35/7g35/5g18/7g190/dfffffdg11/dg48/5fffff7fffffdff7fffff7fdg12/7fffffffff"]

/-- Packed bitset 32 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask32 : Nat := sunMask% [
  "fffffbfbbffbg19/bfffbg25/bfbfbffbbg17/bfbffbbfbfffffffbg42/7fffffddg39/dg11/75dfffffff",
  "ff5fff7fffffff77ffff7ffffffddg10/dffffdfdg172/3ffbf3bbf7g57/bf3f3bfffffbffbf37ff3fffff",
  "ff7fff7g37/33bf3g15/bfbg13/3fff3g13/7fff7fffffff3fbg13/7fffffbfffffff3fbf3f7fff7f3fbff",
  "f7fff3f7g37/df7g23/7f77ff7g20/7ff7fffffff7dg10/7fff7f7fff7f7dg11/dffff7fdf7g19/7fff7ff",
  "7ffffdf9g29/df7fffffff5fff7g15/9f7ffffffffbdfff77bfff7fbfffdfdfff77bfff7fff7g21/dfff73",
  "g10/b99fffbbg18/bfbg25/bf9fbffb9fbg15/bfbffbffbg14/bffbg38/d9g21/5f9f7g11/7fdg12/d9g21",
  "/7fff7f3fbfffffffff779fff7dff7fdfdg19/7f7fff7ffbg35/7ff7g44/7ffffffffbg14/9ff3fffff7g1",
  "7/7ffffffff7ffff75g29/7g22/759ffffdg17/7g18/bfffffffff7fdg321/77ff7g26/7g10/7fff7fffff",
  "ff77ff7fffff7f7fff7g13/7g12/7ffff7fff7g25/77ff7ffffffff5ff7g26/dffffffff7g14/7ff7ff9g1",
  "7/7fffffbffffffff7ff7g185/3ffff55ff7g19/7f9f3fffffff7fff7g14/d9fbffbff3f59ff7fdfdfff77",
  "ff3fffbf3fffffff7ffffff9ff7fdfdg33/7fff7g29/7fffff7f7fff7g19/7fff7fffffff77ff7fffffff7",
  "fffff7g11/7fff7g26/3ffffbfffffbbg16/bfbfbg29/bffbffbffffffffbffbfb7bfffffbfbfffffffbff",
  "ffffbg35/3fffffbg22/7fffff77ffff7fffffdg11/37fffffbffff1bffffdbg16/7g11/7bffff5g24/7g3",
  "6/df7g11/7g51/df7fffdg11/df7g26/bfffff9fffffbg54/bffffbdfffffdg11/bffffdg11/dg29/bbg29",
  "7/bfdfbffbbfbg15/df3f7fdf7fffff7g20/bff3fbbffffffffbfffffff7bbf3f7fff7f3f9fff79ff3g21/",
  "dfffbbbg35/bfffffff7g11/7fffffffffbfbg21/bfbfffbf3g17/3g65/7f5fdfffffffff5fff7fffffff7",
  "5df7ffddffffdff7fdfffff7fff7fffffff7fff7g13/dfdf7g17/7ffffffff7ffffdg30/7g23/7g10/dfff",
  "ffdg69/bfffbg21/1f9f3f5g23/b5fffffddg15/37ffffffbf3f5ddf7fbfdfff7fff7f7fff7g19/bfffbg4",
  "9/dg15/7fffffffdfffffdfffffffff7g23/7fffff7g17/7ffffff"]

/-- Packed bitset 33 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask33 : Nat := sunMask% [
  "fffffffbbg22/bfffbg25/bfbfbfffbg22/bbfbfffffffbg48/ddg39/dg12/5dfffffffffdg12/7g208/7b",
  "bg59/bg10/bffbf77g52/33bf3g15/bg15/3fff3g13/7fff7fffffff3fbg13/7fffffbfffffff3fff3ffff",
  "fff3fbfffffff3g39/dg25/7f7fff7g20/7ff7g19/7fffff7fff7g43/7fff7fffffffdf9g29/df7fffffff",
  "5g19/9g10/bdfff77bfff7g11/7fbfffffff7g21/dfff77g11/99g23/bfbg25/bf9fbffb9g17/bffffbffb",
  "g56/ddg23/9f7g11/7g14/d9g73/7fffff7g41/7g44/7ffffffffbg17/3g23/7g67/7fbg41/bg333/7g41/",
  "7fff7fffffff77ff7fffffff7fff7g26/7ffffffff7g25/77ff7ffffffff5g38/7g14/7ff7g20/7g208/dd",
  "g24/9fffffffff7fff7g14/d9fbffbffff5fff7fdfdfff77ffffffbfbfffffff7g47/7g33/7fffff7f7g23",
  "/7fff7ffffffff7g64/bfffffbg17/bfbfbg29/bg17/bfb7bfffffbfbfffffffbg71/7fffff7fffff7g17/",
  "37g10/bg66/7g36/df7g116/dg60/bg23/bg47/bg297/bfdg25/3f7fdf7fffff7g20/bffffbg17/7bbf3ff",
  "fffff3fbfffffff3g21/dfffbbbg35/bfffffff7g11/7fffffffffbfbg21/bfffffbf3g17/bg65/7f5g11/",
  "5fff7fffffff75df7g13/dfffff7g51/7g13/dg65/dfffffdg95/1fdf3g25/b5fffffdg16/37ffffffff3f",
  "ffffffbg105/7g47/7g30/"]

/-- Packed bitset 34 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask34 : Nat := sunMask% [
  "fffffffbfffbg19/bfffbg25/bfbfffffbg17/bffffbbfffffffffbg89/dg23/dfff7g21/dg17/dg177/3b",
  "ff7g59/bfbffffffbffbf37g10/7fff7g37/33ff3g31/7fff3g13/7fff7fffffff3fbg13/7fffffbffffff",
  "f3fff7f7fffffbfbfffffff3g41/7g23/7f77ff7g20/7ff7g19/7fffff7fff7f7g41/7fff7fffffffdfbg3",
  "1/7fffffff5g19/9g10/bdfff77bfff7g11/7fbg29/dfff77g11/bg52/bfffbffbffbg20/bg20/bg61/5fd",
  "f7g11/7fdg13/bg21/7g17/779g11/dg19/7f7fff7g113/bg91/7fbg41/bg333/77ff7g26/7g10/7fff7ff",
  "fffff77ff7fffffff7fff7g13/7g12/7ffffffff7g25/77ff7g296/7ff7g19/7f9fffffffff7fff7g15/bf",
  "bffbffbfdfff7fdfdfff77ffffffbfffffffff7g13/dg33/7fff7g29/7fffff7f7g23/7fff7ffffffff7g1",
  "0/7g53/bfffffbg17/bfffbg29/bffbffbffffffffbffbfb7g16/bg48/bg22/7fffff77g22/37fffffbfff",
  "f9fffffdbg16/7g42/7g36/dg65/df7fffdg11/dg95/bfffffdg17/bg47/bg325/7f7fff7fffff7g43/7ff",
  "f7f7fffff7fdfffffff7g21/dg41/bfffffff7g11/7fffffffffbfbg21/bfffffbf7g17/3g67/5fdffffff",
  "fff5g11/77fffffddfffffffffdfffff7g11/7g19/dg33/dg30/7g34/dg279/7g47/7g30/"]

/-- Packed bitset 35 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask35 : Nat := sunMask% [
  "fffffffbbg22/bfffbg25/bfbfbfffbg22/bbfbfffffffbg42/7fffffddg52/5dg22/7g23/dg179/7ffff7",
  "g77/77ff7g50/7ff7g15/bg15/bfffbg13/7g11/3fbg19/bfffffff3fffbfffffff3fbfffffffbg39/dg27",
  "/7fff7g20/7ff7fffffff7g11/7fff7f7fff7g14/dg35/7ffffdf9g39/dg19/9g10/bdfffffbfff7g43/df",
  "fff3g11/dg52/bfffbfffffbg17/bfffffbg56/d9g23/9g13/7g14/d9g46/dff7g23/7fffff7ffbg38/7g4",
  "4/7ffffffffbg14/9ff3g38/dg52/7fbg22/7g18/bg375/7fff7fffffff77ff7fffffff7g39/7g26/7ff7f",
  "fffffff5g29/dffffffff7g14/7ff7g20/7fffffbg197/3fffffdg24/9fffffffff7fff7g14/d9fbfffffb",
  "f59ff7fdfdfff77ff3fffbf3fffffff7g47/7g41/7g23/7g12/7g59/3ffffbfffffbg17/bfbfbg29/bg19/",
  "b7bfffffbfbfffffffbffffffbg70/7g23/3g11/9fffffdg97/dg13/7g535/bfdffffbbg17/dfff7fff7ff",
  "fff7g25/bbg16/7bbf7fffffff3fbfffffff7g25/bbbg35/bfffffff7g11/7fffffffffbfbg21/bfbfffbf",
  "3g85/5g11/dg11/75df7g13/dfffff7fff7g47/7ffffffff7g59/7g290/7g47/7g30/"]

/-- Packed bitset 36 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask36 : Nat := sunMask% [
  "fffffffbg23/bfffbg25/bg30/bg10/bg49/dg67/7g21/dg195/7g63/7g14/7g14/7g38/7ff7g35/bg13/7",
  "fff7fffffff3g21/bfffffff3g11/bfffffffff3g39/dg27/77ff7g49/7fff7ffdg52/dfdg39/5g19/dg10",
  "/bdfffffffff7fffffdfdg35/dffff7g10/bbfffffbg56/bg20/bg17/bffbg63/dg70/7g32/7fffff7g38/",
  "7g47/7g23/bff3g37/7g53/7g408/7g10/7fff7fffffff7fffffffff7f7g17/7g12/7ffff7fff7g26/7ff7",
  "g296/7g24/dfbfffffff7g27/3fd9ff7fdfdffff7ffffffff7g97/7g23/7g77/bfffffbbg16/bfffbg50/7",
  "g16/bffffffbg70/7g11/dg11/3g11/9fffffdg29/7g67/dg65/df7g50/bfffffbg59/bffffffdg16/dg41",
  "/bg300/dg23/dfff7fff7g49/7fff7g13/7fff7g21/dg49/7g11/7g41/7g85/5fdfffffffff5g11/7fffff",
  "ffdfffffffffdg102/7g322/dg39/7g23/7ffffff"]

/-- Packed bitset 37 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask37 : Nat := sunMask% [
  "fffffff3ff73g19/7fff3f77fffffff7g14/bfbffffbb77ff7g10/b7bfff7bb77ff7fffff7g17/3bf7g10/",
  "77g15/dg39/dfff7g19/dfdf7fffffffdfdfffffff7fffdfffffdfffdfffffdfdfffdfdfffffdfffdfdg15",
  "9/9bddffbbffbg15/ddbffffffffdg23/9fdbf99ffffd9dfbg14/ddfffffdg11/dfffbbffffb9ffbf99fdg",
  "20/bfbfbg13/7fff3g10/7ff7fff7fffffff3fb7fffff77fbfff7fffffff7fffff3fb7g18/7fffffff3fbf",
  "7f7ff7g11/7ffffffffdfd57g21/df7f77ff7g11/7g17/7fd5fdg14/7ff77ff5fffff7ffffddffff5ff77f",
  "ffffff75d57f55d77f7ff77fffffff9f9fffbbg23/5ffff7ffdff5ffdffffffffbfffffff9g10/9dfff759",
  "fff7bfffff5dg22/3ffff71fdfff9ddff77g10/bfffffbg24/dg22/bffffff9g17/dfdfffbg13/dfffdg17",
  "/dfdffb9fdg22/bg15/5fd57g10/7ffdffdg10/bfffffffff5fdfffdfddff1df7ff3fbf7ffffffff7ddffd",
  "5ffffdfdfffb7bf7f3d977f3ff77f7ff77g34/7fff7ff7g26/9f53ff9fdfffffdfff7fffffff7g11/dfff5",
  "ff7ffff7fff7ff7ff9fdg20/5ffdg28/df7f7ff7g14/7fb7fffff53f5fdf7fffffffffddg12/7g13/5fd77",
  "fffffff7fd57f5fd57g43/7g23/7fbfffffbdg11/dff5fbdffffbg21/5g11/7fbdffffffff7g155/77f77g",
  "25/75ff7ffdffff7ff57fffffff7ffffffdf77f75fd7ffffffffdfdg15/7fdff77ff7fffffff77ff7fffff",
  "ff7fffff77f77g297/dffffbbg15/df9dbg27/bffff99dbfd9fdffdfdfffdddg10/dfffffffdfffdffffdf",
  "dg16/bg20/7g29/7ffff7ff7ff77g16/7ff77ff7g20/7g11/7g10/7fff7ffffffff7f7g14/3ff7ffbg17/7",
  "fff3fffffff7ffffffff77g14/bf73ffffffffbffbf77fffffbf77g14/7ffff7fff7ff7g28/bbbg21/7fbf",
  "7f77ff7g10/77fffffff3fbffffbbf7fb3ff7ffbffff7g23/77ff7f7ff77ff7ff7fb3f77ffffffff7ff7g3",
  "3/d57g28/7g34/df7fffddg10/d7ffffdfffffd77ffffdfffff7fffffffffb9ffffbg20/3ff5ff7ffffdff",
  "fffd7fffffffffb7ffffb73ffbddffffddfffd9dfffbb7fffddg10/dff7ffff77fff9ffff3b73g307/7fdf",
  "7g19/7fdf7f7fff7f7dg28/75ff7g13/7fff7ff7dffff7dfff75ff7g11/7f75df7f75df7g39/b7g11/7fff",
  "ff7g10/bg29/b7g34/b7g46/dfff5fdffffffdff5ff7ffffffff7ff7fffdd5g14/55g11/5fffff7dffffff",
  "fff5fd7ffffffff77f7ff5ff5ff7g11/57f5g20/5ff5fff7g13/5g11/7ffffffff57fdfffffdg26/5g11/d",
  "7ffff77f7g20/3fffffffffbg13/7fff3f5g23/bffffffffdg14/3fffffffff7fffff7ffffdff7fff7f7ff",
  "fff5fff7ffffdff7ffd7f7fff7g49/dg23/dfffffdfdg13/7g13/dfff7fdfdfffdfdg19/7"]

/-- Packed bitset 38 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask38 : Nat := sunMask% [
  "fffffffbfffbg23/bg25/bfbfffffbg17/bffffbbg99/dg23/dfdfffffffffdfdg11/dg15/dfdg11/dg315",
  "/bfffbg13/7fff3g13/7g11/3fbg13/7g13/3fbg19/7g13/7g23/dfff7g21/df7f7fff7g29/7fdg17/7fff",
  "7ffdg10/ddffff5g11/75df7fffffff7fff7fffffff9fbfffbg35/5g11/bfffffff9g10/bdfff779fff7g3",
  "5/77ffffffdfff77g41/dg29/bg17/dfffffbg17/dg17/dg48/df7g27/bg17/dffffdffffffff7ffffffff",
  "7dffffdffffffdg19/7g116/dg17/bg22/7g33/7g19/7fbfffffff3f7fdf7fffffffffdg13/7g25/7fdf7g",
  "307/77ff7g25/77g10/7g11/7fffffffff7f7fff7ffffffffdg17/7ffff7fff7g25/77ff7g321/9g29/bff",
  "ffbbfbfdbffffdfdfffdddg10/dg11/dffffdfdg75/7g101/3fffffbg17/7fffbfffffff7g24/bffbfffff",
  "fffbffbf77fffffbg22/7g59/7fffff77g22/3ffffffbffffbbfffffbg28/7fffff7g11/bbg11/7g36/dg6",
  "5/df7fffdg11/dg11/df7g20/bbffffbg20/3ff5ff7g27/bf3ffbdfffffdg11/bffffdg11/dffffffff7ff",
  "ffffff3bf3g331/7fdf7f7fff7g49/7fff7fffffffffdfff7dff7g13/7fdf7g45/bg59/bg35/bg51/5fdff",
  "fffffff5g11/7ffffffddg15/5dg28/dfdfffffffff77g10/7g35/7ffffff7g34/7g35/7g17/77g208/dg6",
  "3/7g29/7"]

/-- Packed bitset 39 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask39 : Nat := sunMask% [
  "g193/dg23/dfdfffffffffdfdg27/dfdfffdfdg321/bfffbg13/7fffbg13/7g11/bg29/3g21/7fffffffbg",
  "29/dfdf7g25/7fff7g29/7fd7g16/7fff7ff5fffff7ffffddffff5g12/5ff7g19/dfdg28/dg10/5g19/dg1",
  "1/dfff7ddfff7ffffffddg28/dfffffddg21/bg24/dg29/9g17/dfffffbg17/dg17/dfffff9g42/dg47/df",
  "fffdffffffff7ffffffff7fffff5ffffffdffff7ff7g11/7g116/dg40/5g33/7f7g17/7g11/5fff7g23/7g",
  "29/7g49/7g47/5g29/dg179/77ff7g26/7g10/7g11/7ffffffdff7ff7ff7ffffffffdg17/7ffff77ff7fff",
  "ffff77ff7g315/dg21/dfdg35/dfffdfffffdfdfffdfdg27/dfdg75/7g27/7g20/7g11/7g14/7ffffffff7",
  "g16/3fffffbg17/7fffbfffffff7g24/bff3g11/bff7fffffbff7g14/7ffff7fff7ff7g58/77g22/bfffff",
  "fbff7fbfff7g31/77ffff7fff7fffff7ff3ff7g45/dg65/df7g15/dg13/7g20/bdffffbg23/5ff7g29/3ff",
  "fffffffdg16/dg11/dg12/dg317/df7g19/7fdfff7fff7f7g29/77ff7g13/7fff7ff7fffff7ffff7fff7g1",
  "1/7ffffffff5g190/5fdfffffffff5g11/7ffffffddg15/55g11/5g16/5fdg10/7g46/7g41/77g34/7g12/",
  "7g214/dg59/dfff7fffdfffdfdg20/"]

/-- Packed bitset 40 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask40 : Nat := sunMask% [
  "g193/dg23/dg11/dg29/dg329/bg21/bg13/7fff7fffffff3ff7g26/3ff7g47/7g10/d57g21/dfff7fff7g",
  "11/7g17/7ffdg16/7ff77ffdg43/7ffffffff9fdfffbg35/5ffdffffffffbfffffffdg10/bdffff7ffff7f",
  "ffffffdg28/bffffffddfff7g10/bfffffbg24/dg47/dfdfffbg13/dg21/dg48/ddg11/7fffffdg28/dfff",
  "fdffffffff7ffffffff7fdg21/ddfffffff7ffff77g76/dfffffffff7fffffff7g11/dg21/9g22/7g53/7f",
  "f7g64/dg51/7g23/7ffffffffdg14/dffdg26/dg209/7fff7fffffff7ff77fffffff7ffffffff77g32/7g3",
  "5/7f77g297/dg23/ddbg35/bfddffffdfdfffddg19/dffffffffdg74/7ff7g23/7g77/3ff7ffbg21/bffff",
  "fff7ffffffff7g17/7bg14/7fffffff7g86/7g14/7ffffffff3g11/bg53/bg49/ddg29/7g34/df7ffffdg3",
  "5/7fffffffffbfffffbg20/bffdff7ffffdg24/3ffbdfffffdg12/7fffdg29/bg310/7fdf7g21/dfff7fff",
  "7g31/7dff7g13/7fff7g33/dfffffdg60/7g41/7g82/dfff5fdffffffdff5g11/7ffffffdddg14/dg29/dg",
  "20/dg59/dg11/7g11/dg284/dg69/7"]

/-- Packed bitset 41 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask41 : Nat := sunMask% [
  "g193/dg23/dg11/dfffffffff7g19/dfffffdg11/dg311/bg21/bg35/7fbg17/3g29/3fffff7g53/7fff7g",
  "29/7fd7g16/7fff7ffdg16/5g11/75ff7f55df7g19/bbg34/dg19/dg10/bdfffffdfff7bffffffdg22/bff",
  "ff7bfffffbdg21/bg24/dg47/dfffffbg35/dffffb9g42/dg47/dffffdffffffff7ffffffff7g12/dffff7",
  "g14/7g77/7g56/dg22/7g53/7g11/7g53/7g53/7g23/7g23/dg29/dg11/7g197/7fff7g19/7fffffffff7f",
  "f7g29/7g358/dfdg35/dfffdfffffdfdfffdfdg27/dfdg100/7g46/7g12/7g16/7g27/bfffffff7g27/3g1",
  "1/bffffffffbff7g19/7fff7ff7g58/7g23/bg11/bfff7g49/bfff7g113/7g29/7g20/bfffffbg26/7g29/",
  "3ffbffffffdg16/ddg23/dg315/7fff7g25/7fff7g31/7fff7g13/7fff7fffdffff7g22/7fffff75dg189/",
  "5fdfffffffffdg18/ddg45/5fdfffffffff77ffff5g83/77g286/dfffffdg15/7g19/dfdfffdfdg20/"]

/-- Packed bitset 42 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask42 : Nat := sunMask% [
  "ffffff2f00f3fff5f70421f31090f30400fb802cf3g13/008f3f002f74009f3f020ff8888fb0000ff222af",
  "f6f4ff70f28ff4445ffffffff0004f30f4fff5111f3g12/ef6ffffffdf7f44df744dcffffffff555df7c44",
  "cf7c44ffff54df7f44cfffffffff4fcffccccfff44cff666ef76f4df7446cff6c4cff45fdf7ccccff4f5ff",
  "7555dff5c4cf7ffffff3fd9f3f159f33159f333fbf39f59fb115df33159f399d9ffff59f3f159f3515ff3f",
  "179f3d9d9ff115dff777ff77f5df733fbff575fff99f9fb55ddf71ffff7f3fbf319f9f3ffffffaf89faf88",
  "9fa9889fa8998fbcc88fa888cfa888ffaf8abfff8a8fbff88faf889faf8a8faccedfeg12/efecfeccecffc",
  "ccdfe88f8faccceff8f8ffa9999fbg12/2f08fbf2abf22609f28998f2a66afa311df30008f29399fff4ccf",
  "7f119f34009f2f028f28988fa0008ff222aff6f5cf6113dff4f4ffe04f8f2223ff20f4ff21119f3cd4ef6f",
  "fffff2f08f3ff1dfb0009f3009ff3ffffff22fff3f008f3f009fff0faf3f00af34009f3f82fffaaaafbfff",
  "fff226ff76f4cff0028ffcc4cff00faf3ffffff4f4ff71119f70cf8f3ffffff7ff5f7f4d5f655dff67cf4f",
  "6ffffff54dff655dff7d4d5fff6fef7f6d4f654d5f6f6f4f6dcdcfe56d4ff76fef67fd4f656f4ffffffffd",
  "cfffe76f7feffdfff55d5f7fdd4f6g13/041fa0001f2f891f22400fa8025f62222f2a623fff008f7f000f2",
  "400fffffffff8888fa2000ff22aaf6efccfe0424ff4444fe04f4f31115fb8f8ffa1311f38800f2ffffffbf",
  "9ffbf711f3d555f7f19ff31511ff5117f31f11f79111fff199f3f931f35115f3f131f39999fb5111ff333b",
  "f7fff5f7d575ff5f55ff11f1fb111df3ffffff1113f31911f3ffffffaf21faf023f2f0a1f2c4f5f68421ff",
  "80a5f29ff1f3ff21fff2abf3ff21f2c021f2f8a9fa88abffc061ffa6fbfeef67f680f1ffc465feffffff84",
  "65f28f2ff2ffffff8821f2ffffff6f1ff3f00ff3444ff6409ff2441ffa622fff622ffac88ffff12ff3f22f",
  "f2fffffff42ff2cc8ffa40ffff72fff6ff4ff6d1ffffc44ffec8fffa511ff74f0ff25f3ff3cf0ff2ffffff",
  "2f00f6ff8ff2ffffff01f2f22622ff0004f21400f28001fff00cf3f020f24001f2ffe4ff888ffa1111ff22",
  "6af66f44f60f20ff4544fe88f8fa4444f62f0ffa33fff36c44f6ffffff3f88f2ffffff5fd5f70ff2ff0ff4",
  "fe0f04f20f00f69f15ffff8cffff00f24f11ffff20fbaf8ffa0f00ffff2af66f4cff6f66ff4f44fe0ff0f2",
  "4f4cf60f8ff25f11f30f00f3ffffff6f00f2ff01f24445f604d4f2ffffff9f15f30c00f28401fff4f8fff4",
  "00f2460ff2f621f2bd99fb0480ff262af6ffffff0420ff5555fff5ffff440ff20f0fff9531f30c00f2ffff",
  "ff6f44f6f467f6c445f644d6f6446ffe54f4f6444ffec545ffff4cf7f444f64f45f6f4fcffccccfe4444ff",
  "666ef6ef44f64664ff44f4fe46f4f6444cf64f6ff6ffffff4c44f7g150/bff8fff8fbfa8cf9fa88f8fa8cf",
  "8ffc8fdfaa8f8fa88fffff9fcfbf8f8fac8f9faf8f8fac8f8fa88fcffaafafeeffcffa8ffffccfffe9df9f",
  "bffffffcffffefbfbfb88f8faffffff3f31f3f465f604f1f200b0f20620fa2824f21f3ff38425fff028f3f",
  "fffff4021f6f820f288a9fa0020ff222ef67f75ff22aaff4664fef4f4f61f35f34ffff21133fb8f2ff2fff",
  "fff2f36f2f2f7f62227f26ef6f62626fa2227f22266f2bb37fff6fef7f62ef26227f2f226f2aaeefa6e76f",
  "f622ef6ffffff2266ffe676fea2f6f2afaefaffffff33f7f72a26faffffff6f22f2f223f27223f262b2f26",
  "622fa6366f2ffffffe223fff22ef3f222f66223f2f3f3f7efabfa7222ff622affffffff6222ff7777ff62f",
  "ff26666f66f2ff6f337f36a22f2ffffff2f08f2f281ff8301f2ba98fe0640fa0a04ff1208f6fffffff20af",
  "3f200fafffffff224f2eeeefe0ff0ff222af67f55f70220ff46c4fe02f0fafb9ffb0f0ff2f333f30a00f2f",
  "fffff2f00f2fc05ff0c03f20cf4f20c08ff4c04f60f00f69d1ffffc18f3fc48f24c01f2fca8fb8fb8fa0c0",
  "1ffff6efeefccfe4c20ff4c44feffffff0f04fag24/2f1ff2f8f9fa0001f20090f20400fb1115f32000fa8",
  "001fff4a8f3g13/02af2aaaafa002fff2a2af66f44f70020ff6666fe80f4f2000cf28f8ffa1111f3g12/2f",
  "0ffff24fff000fffc89fffffffff200fff004fffa22ffff12fffffffff414fffff2fff888fff480fff622f",
  "ffef4fff006fffcf4ffff0fffff08fff8f0fff519fff080g11/44f3f241f2f243f2f2d0f2f640fff344f2f",
  "241f2fac9fffff8f3fffffff261f2f371f3ffcefafec8fff26bf6ff75f7f360fff674fef2f0f2f2c4f2ff4",
  "ff2f351fffa44f2ffffffaf8fffffffff0f21fffff0ff0f00ff2f05ff0ff0ffdf13ffff28ffffffff4f01f",
  "fffb1ffaf88ff0f00ff2f2aff6f46ff8fa8ffff55ff4ff4ff0ff4ff0f0fffffffff1f00g15/44ffe4465fe",
  "66f6fe444ffe4564fe44fcfef445fff4ccfff444fe4445feffffffeeeefe666fff666eff6f44fef464ffcc",
  "ccfec4f4fe7444fe6f6ffe5575ff4c44feffffffef45f7f455f680f1f29191fbff0ffaffffff88f1f28201",
  "fff009ffffffffd011fff021f2c889fa8f01ffb62bf6eff7f6c465ffc445feffffff8845fa8f0ff29f91fb",
  "8c01f6ffffff2f80f2ff45f62227f2c4f4f62e32fa0104f288a8fa8081fff008f3f201f25001f2f020f28f",
  "8ffa0100ff226af7ff55f78020ff666eff02fff2400ff21f1fff1111f30800f2ffffff6f00f2ffffff4445",
  "f662b2f2ffffff4004f2c889fad115fff408fbf000f6fffffff020fac888fa6222ff662ff6ff55ff4029ff",
  "f555ff40f8f24004f2ffffff7f33fb4f04f2"]

/-- Packed bitset 43 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask43 : Nat := sunMask% [
  "ffffff2f00f3fff5f70001f30090f30400fb0004f3g13/008f3f000f34001f3f020ff8888fb0000ff222af",
  "76f4ff70f20ff4444ffffffff0004f30f0fff1111f3g12/6f4ff7fffdf7f44df744dcf7ffffff555df7444",
  "cf7c44dfff44cf7f44cf7fffffff4fcf7ccccfff44cff666ef76f4cf7446cff444cff44fcf7ccccff4f4ff",
  "7555df74c4cf7ffffff3f59f3f159f31159f333fbf31559fb115df31159f399d9ffff59f3f159f3515ff3f",
  "179f399d9fb1159ff777ff77f5df7337bff555dff99f9fb555df71ffff3337bf319f9f3ffffffaf88faf88",
  "9fa8889fa8898fa8c88fa888cfa888ffaf889fff888fbff88fac889faf8a8faccccfeg12/efccfeccecffc",
  "cccfe88f8faccccfe8f8ffa9999fbg12/2f08f2f22bf20009f20098f2262afa111df30008f29119fff44cf",
  "7f119f34009f2f028f28888fa0008ff222aff6f4cf61139ff4f4ffe00f8f2222ef20f0ff21119f34c4cf6f",
  "fffff2f08f3ff09f30009f3009ff3ffffff22fef3f008f3f009fff0f8f3f008f34009f3f02fffaaaafbfff",
  "fff222ff76f4cf70028ff444cff00f8f3ffffff4f4ff71119f308f8f3ffffff7fd5f7f4d5f654dff654d4f",
  "6ffffff54dff655dff7d4d5fff6fef7f4d4f654d5f6f4f4f6dcdcfe54d4ff76fef67fd4f654f4ffffffffd",
  "cfffe76f6f65fdfff55d5f75cd4f6g13/001f20001f2f090f20400fa0004f22222f2a223fff008f3f000f2",
  "400fffffffff8888fa0000ff222af6efccfe0020ff4444fe00f0f21115f38f8ffa1111f30800f2ffffffbf",
  "9ffbf111f35555f7f19ff31511fb1115f31f11f39111fff119f3f111f35111f3f131f39999fb1111ff333b",
  "f77ff5f75575ff5f55ff11f1f31115f3ffffff1111f31911f3ffffffaf21f2f021f2f021f2c4f5f68421ff",
  "8025f29ff1f3ff21fff22bf3ff21f2c021f2f8a9fa88a9ff8021ffa2fbf6ef65f680f1ffc465feffffff80",
  "25f28f2ff2ffffff8821f2ffffff6f0ff2f00ff2444ff6409ff2440ffa622fff622ff2c88ffff00ff3f22f",
  "f2fffffff02ff2c88ffa40ffff62fff66f4ff651ffff444ffec8fffa511ff34f0ff25f1ff34f0ff2ffffff",
  "2f00f2ff0ff2ffffff00f0f22622ff0004f20000f28001fff008f3f000f24001f2ff64ff888ffa1111ff22",
  "2af66f44f60f20ff4444fe88f8fa4444f60f0ff233fff34c44f6ffffff2f00f2ffffff5f55f70ff0ff0ff0",
  "fa0f04f20f00f29f11ffff88fbff00f24f01ffff20f28f8ffa0f00ffff2af66f44ff6f66ff4f44fe0ff0f2",
  "4f44f60f0ff21f11f30f00f2ffffff2f00f2ff01f24445f60490f2ffffff1515f30400f28401fff4f8fff4",
  "00f2440ff2f420f29d99fb0400ff262af6ffffff0420ff5555fff5ffff040ff20f0fff1511f30c00f2ffff",
  "ff6f44f6f445f64445f644d4f6444ffe44f4f6444ff6c445ffff4cf7f444f64f45f6f4f4ffccccfe4444ff",
  "666ef66f44f64464ff44f4fe44f4f64444f64f4ff6ffffff4c44f6g150/aff8fff8f9fa88f9fa88f8fa8cf",
  "8ff88fcfa88f8fa88fffff8f8fbf8f8fac8f9faf8f8fa88f8fa88f8ffaafafeeffcfe88ffffccfffe99f9f",
  "bffffffcffffebbfbfb88f8faffffff3f31f3f465f600f1f200b0f20420fa0024f21f3ff38021fff028f3f",
  "fffff4021f2f020f288a8fa0020ff222af67f75f72222ff4464fef4f4f61f35f30ffff21131f30f2ff2fff",
  "fff2f26f2f2f7f22227f266f6f62626fa2226f22226f2b337fff6fef7f226f26227f2f226f2aaaefa6666f",
  "f222ef6ffffff2226ff6666fe22f6f2afaefaffffff33f7f32a26f2ffffff6f22f2f223f26223f262b2f26",
  "622fa6226f2ffffffe223fff22af3f222f26223f2f3f3f3efaafa6222ff622affffffff6222ff7777ff62f",
  "ff26666f66f2ff27333f36a22f2ffffff2f00f2f201ff0201f28a98fa0600fa0204ff0200f2fffffff208f",
  "3f200f2fffffff220f2eeeefe0ff0ff222af67f55f70220ff4644fe02f0f29b9dfb0f0ff23333f30a00f2f",
  "fffff2f00f2fc01ff0c01f20cf0f20c00fa0c04f20c00f29d1ffffc08f3fc00f24c01f2fca8fa8f88fa0c0",
  "0ff6e6ef6efccfe0c20ff4c44feffffff0f04f2g24/2f0ff2f8f9fa0001f20090f20400fa1115f30000f28",
  "001fff008f3g13/020f2aaaafa000fff222af66f44f60020ff6666fe00f0f20004f28f8ffa1111f3g12/2f",
  "0ffff00fff000fff889fffffffff000fff000fffa22ffff00fffffffff400fffff2fff888fff000fff222f",
  "ff6f4fff002fff4f4ffff0fffff00fff0f0fff111fff080g11/40f2f241f2f241f2f2d0f2f640fff244f2f",
  "240f2fac9fffff8f3fffffff241f2f371f3ffc8fafac8fff26af6ff55f7f260fff644fef2f0f2f244f2ff4",
  "ff2f351fffa40f2ffffff2f0fffffffff0f01fffff0ff0f00ff0f04ff0ff0ff9f11ffff08ffffffff4f01f",
  "fff31ff8f88ff0f00ff2f2aff6f44ff8fa8ff5f55ff4ff4ff0ff4ff0f0fffffffff0f00g15/44ffe4445fe",
  "66f6fe444ffe4444fe44f4fec445fff44cfff444fe4445feffffffeeeefe666fff666efe6f44fef464ffcc",
  "ccfe44f4fe4444fe6f6ffe5555ff4c44feffffffef45f6f445f680f1f29191f3ff0ffaffffff80f1f28001",
  "fff009ffffffffc001fff021f28889fa8f01ffa22bf6eff5f6c465ffc445feffffff8005f28f0ff29f11f3",
  "8801f2ffffff2f00f2ff45f62223f244d4f62622fa0004f28888fa8001fff008f3f000f24001f2f020f28f",
  "8ffa0000ff222af67f55f70020ff6666fe00fff2000ff21f1fff1111f30800f2ffffff6f00f2ffffff4445",
  "f662b2f2ffffff4004f2c888fad111fff008f3f000f2fffffff020f2c888fa6222ff622ff67f55f74020ff",
  "5555ff40f0f24004f2ffffff7f33f34f00f2"]

/-- Packed bitset 44 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask44 : Nat := sunMask% [
  "ffffff2f00f3fff5f70421f31090f30400fb002cf3g13/008f3f002f74009f3f020ff8888fb0000ff222af",
  "f6f4ff70f28ff4445ffffffff0004f30f4fff5111f3g12/6f6ffffffdf7f44df744dcffffffff555df7444",
  "cf7c44ffff54df7f44cfffffffff4fcffccccfff44cff666ef76f4df7446cff6c4cff45fdf7ccccff4f5ff",
  "7555dff5c4cf7ffffff3fd9f3f159f33159f333fbf31f59fb115df33159f399d9ffff59f3f159f3515ff3f",
  "179f3d9d9ff115dff777ff77f5df733fbff575fff99f9fb55ddf71ffff7f3fbf319f9f3ffffffaf89faf88",
  "9fa9889fa8998fbcc88fa888cfa888ffaf8abfff8a8fbff88faf889faf8a8faccedfeg12/efecfeccecffc",
  "ccdfe88f8faccceff8f8ffa9999fbg12/2f08fbf2abf22609f20998f2266afa311df30008f29399fff4ccf",
  "7f119f34009f2f028f28988fa0008ff222aff6f5cf6113dff4f4ffe04f8f2223ff20f4ff21119f3cd4ef6f",
  "fffff2f08f3ff1dfb0009f3009ff3ffffff22fff3f008f3f009fff0faf3f00af34009f3f82fffaaaafbfff",
  "fff226ff76f4cff0028ff4c4cff00faf3ffffff4f4ff71119f70cf8f3ffffff7ff5f7f4d5f655dff67cf4f",
  "6ffffff54dff655dff7d4d5fff6fef7f6d4f654d5f6f6f4f6dcdcfe56d4ff76fef67fd4f656f4ffffffffd",
  "cfffe76f7feffdfff55d5f7fdd4f6g13/041fa0001f2f891f22400fa0025f62222f2a623fff008f7f000f2",
  "400fffffffff8888fa2000ff22aaf6efccfe0424ff4444fe04f4f31115fb8f8ffa1311f38800f2ffffffbf",
  "9ffbf711f35555f7f19ff31511ff5117f31f11f79111fff199f3f931f35115f3f131f39999fb5111ff333b",
  "f7fff5f75575ff5f55ff11f1fb111df3ffffff1113f31911f3ffffffaf21faf023f2f0a1f2c4f5f68421ff",
  "80a5f29ff1f3ff21fff2abf3ff21f2c021f2f8a9fa88abffc061ffa6fbfeef67f680f1ffc465feffffff84",
  "65f28f2ff2ffffff8821f2ffffff6f1ff3f00ff3444ff6409ff2441ffa622fff622ffac88ffff12ff3f22f",
  "f2fffffff42ff2cc8ffa40ffff72fff6ff4ff651ffff444ffec8fffa511ff74f0ff25f3ff3cf0ff2ffffff",
  "2f00f6ff8ff2ffffff01f2f22622ff0004f21400f28001fff00cf3f020f24001f2ffe4ff888ffa1111ff22",
  "6af66f44f60f20ff4544fe88f8fa4444f62f0ffa33fff36c44f6ffffff3f88f2ffffff5fd5f70ff2ff0ff4",
  "fe0f04f20f00f69f15ffff8cffff00f24f11ffff20fbaf8ffa0f00ffff2af66f4cff6f66ff4f44fe0ff0f2",
  "4f4cf60f8ff25f11f30f00f3ffffff6f00f2ff01f24445f604d4f2ffffff1f15f30c00f28401fff4f8fff4",
  "00f2460ff2f621f2bd99fb0480ff262af6ffffff0420ff5555fff5ffff440ff20f0fff9531f30c00f2ffff",
  "ff6f44f6f467f64445f644d6f6446ffe54f4f6444ffec545ffff4cf7f444f64f45f6f4fcffccccfe4444ff",
  "666ef66f44f64664ff44f4fe46f4f6444cf64f6ff6ffffff4c44f7g150/bff8fff8fbfa8cf9fa88f8fa8cf",
  "8ffc8fdfaa8f8fa88fffff9fcfbf8f8fac8f9faf8f8fac8f8fa88fcffaafafeeffcffa8ffffccfffe9df9f",
  "bffffffcffffefbfbfb88f8faffffff3f31f3f465f604f1f200b0f20620fa2824f21f3ff38425fff028f3f",
  "fffff4021f6f820f288a9fa0020ff222ef67f75ff22aaff4664fef4f4f61f35f34ffff21133fb8f2ff2fff",
  "fff2f36f2f2f7f62227f26ef6f62626fa2227f22266f2bb37fff6fef7f62ef26227f2f226f2aaeefa6e76f",
  "f622ef6ffffff2266ff6676fe22f6f2afaefaffffff33f7f72a26faffffff6f22f2f223f27223f262b2f26",
  "622fa6366f2ffffffe223fff22ef3f222f66223f2f3f3f7efabfa7222ff622affffffff6222ff7777ff62f",
  "ff26666f66f2ff6f337f36a22f2ffffff2f08f2f281ff0301f2ba98fe0640fa0a04ff1208f6fffffff20af",
  "3f200fafffffff224f2eeeefe0ff0ff222af67f55f70220ff46c4fe02f0fafb9ffb0f0ff2f333f30a00f2f",
  "fffff2f00f2fc05ff0c03f20cf4f20c08ff4c04f60f00f69d1ffffc18f3fc48f24c01f2fca8fb8fb8fa0c0",
  "1ffff6efeefccfe4c20ff4c44feffffff0f04fag24/2f1ff2f8f9fa0001f20090f20400fb1115f32000fa8",
  "001fff4a8f3g13/02af2aaaafa002fff2a2af66f44f70020ff6666fe00f4f2000cf28f8ffa1111f3g12/2f",
  "0ffff24fff000fffc89fffffffff200fff004fffa22ffff12fffffffff414fffff2fff888fff480fff622f",
  "ff6f4fff006fff4f4ffff0fffff08fff8f0fff519fff080g11/44f3f241f2f243f2f2d0f2f640fff344f2f",
  "241f2fac9fffff8f3fffffff261f2f371f3ffcefafec8fff26bf6ff75f7f360fff674fef2f0f2f2c4f2ff4",
  "ff2f351fffa44f2ffffff2f8fffffffff0f21fffff0ff0f00ff2f05ff0ff0ffdf13ffff28ffffffff4f01f",
  "fffb1ffaf88ff0f00ff2f2aff6f46ff8fa8ffff55ff4ff4ff0ff4ff0f0fffffffff1f00g15/44ffe4465fe",
  "66f6fe444ffe4564fe44fcfef445fff4ccfff444fe4445feffffffeeeefe666fff666eff6f44fef464ffcc",
  "ccfe44f4fe7444fe6f6ffe5575ff4c44feffffffef45f7f455f680f1f29191fbff0ffaffffff88f1f28201",
  "fff009ffffffffd011fff021f2c889fa8f01ffb62bf6eff7f6c465ffc445feffffff8845fa8f0ff29f91fb",
  "8c01f6ffffff2f80f2ff45f62227f244f4f62e32fa0104f288a8fa8081fff008f3f201f25001f2f020f28f",
  "8ffa0100ff226af7ff55f70020ff666eff02fff2400ff21f1fff1111f30800f2ffffff6f00f2ffffff4445",
  "f662b2f2ffffff4004f2c889fad115fff408fbf000f6fffffff020fac888fa6222ff662ff67f55ff4029ff",
  "f555ff40f8f24004f2ffffff7f33fb4f04f2"]

/-- Packed bitset 45 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask45 : Nat := sunMask% [
  "g11/3fffff7ffffffff99fff799fb9fbffbg13/bbbfbfbfbfff119f3ffffff9ffdff9bf9ffb33bffff5ff7",
  "ff7dffd55dffffffff9ffdffff7fffdfd9f3g21/df7fffffffffdg14/dfffffddfffffdfdg15/dfdffffff",
  "fffdfdg13/7fffffffdfdffddfdfffdfdffdg28/3f75ff3ffffffbg10/b1f5ff333dff7dfdffffffffbff7",
  "ff3575ff3f37fffffffff13g12/5ff77fffffdfdfffdfffff57fff75g34/bffffff9g17/9bfffffdfffff9",
  "fffbfffffffdfffbfffffbg25/dg10/ddffffddffff9ffffb9g17/7f7ffff3bffbffffff9f9dfff7fbfbff",
  "ffff1399ffd7dffffdddfffb7bfbd999fff179fbffffff33ffffb3fbffffddfffdfdff5f5fff55fffff3ff",
  "fb5ffffbdfd9fbg12/7f7ff7ff5dffffffff5g24/ddffffdffffff7ff757fdf7fd7g15/777fff7f5fff7f7",
  "dffdd5dff55g10/7f5ff75f5df7g19/5dg12/dffffffff5fdfff57dfffd5dg10/7fffffddg12/dff77fdff",
  "77ffffffddff7ffdg14/77ffffffdfffdfddg21/1dbg11/bfff7fbffdfbffff7bbfff7fffff9dbfffffbff",
  "559fffffffff9ffffff1fbff3bfbffffdfff7dffff5ddfff7fffff11ffffbf9fff7fdbg22/59g10/dffff5",
  "ddffffffff5fd9ffdddffffbffffff7fff515dffffffffdbfdff51ffff777ffffffdfffd7dffffffff55fd",
  "ff51fdffffffff5fdbg158/7ffff3f1fff3ffffff5ffffff5fffb7fffff73fffbdffffff9fffbf3fff3fff",
  "ffff5fff7dfffff55g15/7fdg16/55fff75ffffb7ffff3g30/bffbffffffffbfffff9ff9ffddfffff9fdff",
  "f7ffffd9f9ffffffff9fffff95f9ffb7fbg11/dffd7fdffddfdffd5fdffbg167/7f7ff7ff5df7ffffff5ff",
  "dffffffffdf5ff75fddf7d7fffffdfdfff77ffff75ff7f77df7ffffffddfdg14/7d7dff555dfff7ffff55f",
  "ff75fdfffff7g310/9fbfbg13/df9fffffffbfbf9fbfdfffffffffbfbfbfbf9f9fbf9f9fbfffdfff9fdg11",
  "/dfffdg11/dg19/bfbg17/7f5fdf7ffffffdffdfff7fdffff7ff7ffffffd57ffffdfdffffffffd57dffff7",
  "ff7dffdffd5fdffff7ffffffdfffffffff77dffffffffdffdf7dfffffff7g15/7f7ff3f3fff7ffffff7fff",
  "fff7bffb3f3fff37fff3ff7g15/733ff3fffff3ffffff7fffff73bfffffffff7ffffff77ffff7fff7bffff",
  "bffffff3ffff7g14/7bf3ff7ff7g13/7bbfbff7ff3ffffffff7ffffbbffbfb7bf7ff3bf3fbfbf7ffffff77",
  "ffff73fbg14/777fff77fff777fff77f3ff7ff7ff3g15/bfbf39bg10/99fff7fbfb5f5fffdb99fffffffff",
  "b9bfffbg11/37df3ffffff5ff9ff733bff7f7ff77f7fffdfddff57fdfffffffbdf5ff3ff7bf3g12/7fffff",
  "fd3dffffffffbffdfffdffffff3ff73fb9f7fd7ffffdbbfbfffbf37f3bf3ffffffbffdfffdf9ffff7fffff",
  "fdfffdfdff7d7dffffffffbffdfbg175/bg12/9fffffffffbf9fff9bdg21/d9dfffffffff9bffffd9fffff",
  "bbfffffdffffdffffffdg10/dffff9f9fffffdg20/7g15/dfff7fdffff7ff7f7ddf7fffffffffdg16/7df7",
  "fffffffffdfff77fffff7dffff7dfff77dfffffdfff7fdf7ff5ff7ff5g36/bffffdbff3f7fffffffffdf5g",
  "15/5ffffffffbffbfffff1ffbff3f7bffff5g11/5fff5fffff1fffff1fdg39/7fffffffdfff5fffff57fdf",
  "ff57g10/77fff555dg14/77g10/7f5dfffd7dffddddfffffdffffffff7f7fff5g19/7ff7fd7ff7ffffffdg",
  "23/df7g16/d7fffff7ff7g14/7ffffffff7ffffffddg16/df7fffdg161/7f7ff7g12/7g11/dfdfffffffff",
  "dd5ffffdfdfff77ff7fffffffdfdffffffff77ffff777fffff5fff7d7ffff7ddff5ffdf7d5fdffffffff7f",
  "7fffffffff"]

/-- Packed bitset 46 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask46 : Nat := sunMask% [
  "g11/bg21/dfbg19/bbbfbfbfbfffbfdg17/dg20/dg11/9ffdg10/d9g56/dffffffffdg17/dg11/dg26/dff",
  "dfffffdffdg28/3ffdg20/b5f5ff73bfff7dfdg11/7ff3dfdffbf3g11/7g12/dfffffffffdfffffdfffff5",
  "7fff7g35/bg24/dg16/bg11/bg42/dg11/bffffbg29/bg13/7fffbfffffff3d9ffd7dfffffddfffb7bfbff",
  "fffff3fbg14/bffbg11/dffdffffff7fffffbfffbdffffbg20/7ff7ffddg34/dg11/7ff7dffdg20/7fffff",
  "7fdfff7f7dffdfffff57g10/7f7ff7g26/dg21/dfdfff57dffff7dg10/7g23/7fdff7ffffffffdg28/dfff",
  "fffdg22/dg16/7fbffdfffffffbbfff7ffffffdffffffbffff9g16/3fbff3ffbffffdfff7fffff5fffff7f",
  "ffff3bg10/7fdbg23/9g15/7fdffffffffdff9ffdg17/dffdg15/3ffff7ffffffffdfffffdffffffffdffd",
  "g14/7ffbg163/3fffffbg13/7ffff7fffff73fffbg11/bg13/7g46/57fff75fffff7ffff7g305/7ffddg26",
  "/7fddg11/dffff7fffffdffffffdf7fffffffffdg14/7f7dg19/77fffffff7g312/bfbg29/bg15/bfbfffd",
  "fbfffbg11/dg11/dg59/dg17/dffff7ff7ffffffdf7ffffffdg11/dfffffff7fffffff7fdg11/dg26/dfff",
  "ffff7g17/7ffbg23/b7f7fff77ffffff7g16/bbffbg18/7g11/7g12/7fffffffffbffffff7g19/7bf3g19/",
  "7fffbff7ff7g20/7bf7ffbffbfffbf7fffffff7ffff7ffbg15/7ffff77fff77ffff77f3ff7g21/bfbff9bg",
  "15/7fbfb5f5fffdb99g10/dffffbg11/7fdf7fffffffff9g26/57g10/df5ff7ff7bf7g20/bdg22/7fff3fb",
  "9ffff7fffffbbfbfffbf3g21/9g17/dff7g11/bffdg365/dg17/dg11/dg17/dg11/dfffffdffffdfffffdg",
  "42/bff7f7fffffffffdf5g24/bg11/bff3ffbg20/5fffff1fffffbg53/5fffff57fffff77g10/77fffdfdd",
  "g15/7g10/7fddffff7dffdg23/7g59/df7g75/df7g207/dfdffffffdg17/dg14/7fffffffdfffff7ffffff",
  "fff5ffdfffffdffffffff7f7fffffffff"]

/-- Packed bitset 47 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask47 : Nat := sunMask% [
  "g27/dfffff9fbffbffbg13/bbbfbg11/bg15/dg17/dfffffdg11/dg11/9fbg21/df7fffffffffdg29/dg53",
  "/dfffffdfffffdg31/7ff5ff7g20/5ff7fbdff7g19/7fff7f3g11/7g12/dg11/dg50/bg41/bg11/bg80/7g",
  "17/ddfff7fbfffffffff3ddg11/dg15/3g11/7g12/ddfffffdffff7ffff7fffffbg13/9g16/7ff7ff5dg51",
  "/7fff7ff7g23/dffffffdffff5dfff7g12/7ff7ff5df7g20/dg23/dg10/7g35/7g42/dg29/dbg11/bfffff",
  "bffffbfffffbg10/bfbfffffbg23/bg10/dg29/9fffffdg23/59g10/dffff7fdg11/dfffffffffbg29/7g1",
  "3/dffff7dfffffffff7fdfff7fdg11/bg163/3g19/7g11/3fffbg11/bfffffbg19/7g51/3g33/bg17/dfff",
  "ffffffbfdfffffffffbg19/9g17/dfffffdfffffdg181/7ff7df7fffffffffdg13/7fffdf7fffffffffdg1",
  "3/7ff7ff7fffffffffdg17/dg19/7ffffffff7g312/bfbg23/bfffffbg11/bfffffbfffffbg65/bg19/7fd",
  "f7fffffffffdfffffdffff7ff7ffffffff7g16/7ffffff7ff7g21/dfffffffff77dg22/7g161/7ff3ff7ff",
  "7g17/bff7g11/7g12/bg13/7g31/77ffff7fff7fffff7ffbfffff7ff3g15/bfbf7bbg10/9bfff7fbfbffdf",
  "fffb9g10/b9bg15/7fff7fffffffffbg22/dffff7g12/dff7fffbf3g20/3dg11/dg10/3g11/7fffffbffbf",
  "ffffbg33/dfffffdffff7g12/dg319/7g15/dfff7ffffff7ff7f7fdf7fffffffffdg16/7ff7fffffffffdg",
  "11/dfffffdfff77ffffffdfffffdf7ff5ff7ff5g47/7g71/5g227/7g23/7g53/7g216/dg40/dg11/dfffff",
  "fdfffffdg10/7fffffffff"]

/-- Packed bitset 48 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask48 : Nat := sunMask% [
  "g11/bg21/dfbg19/bbffbfffffffffdg15/bfdffffbfffffdg10/ddg12/dg11/dg57/dfffffdg17/dfdfff",
  "ffffffdfdg21/dfffffdfdfffdfdg31/bg23/bfffffff3g27/bf3g11/bg35/7g39/bg25/bg15/bg11/bg31",
  "/dg27/bg25/bbg16/7g11/39ffff7ffffffdg16/97g23/dffffdffffff5ffff5fffffbg33/7g43/dg15/7f",
  "d7g23/5fffff7ffffddffff7g12/5ff7g50/dg10/5g11/7ffffffdg12/dfff7fdg10/ddg28/dfffffddg21",
  "/bg17/7g12/bffff7ffffffdg11/9g16/3g12/dg11/dg17/9fffffdg40/5fdg11/dfffdg18/ddg11/dfff1",
  "g17/d7g10/dfdg181/3fbfffbg13/5fffbfffffff3fffbfffffff9fffbf3g11/5fff7g23/7g99/dg27/5fd",
  "g21/7fffffdfdfffffdg172/7ff7g32/dffff7g11/7ffffffdff7f77ff7g26/7ffff77g10/7fff7ffdffff",
  "f7g314/bg13/dfdg13/bg21/dfffdfdfffffdfffdfdg11/dfffdg11/dg59/7ffffff7ff7fffffff7g24/7f",
  "f7g32/7g14/7ffffffff7g20/bfbg17/7fffbfffffff7fff3g20/bff3g20/bg22/7fff7g62/7g22/bfffff",
  "fbff7fbfff7fffffff7g23/77ffff7fff7fffff7ff3ff7g26/bg20/bffdfffff9dg10/dg20/7g23/7g15/d",
  "fffffffbffdff3g26/bg16/dffffff7ff7ffbffffdffffffbffbg11/3fffffffffdfffdfdg15/dfffffd7g",
  "12/dfbg317/7g19/7ffffff7ffff7fdf7fffffffffdg16/7ff7fffffffffdg10/7fffff7ffff77g12/df7f",
  "f5fffff5g202/5g18/ddg15/7g12/5ffffdg13/dg10/7g89/7ff7g23/7fffffffdg18/7g208/dg23/dg24/",
  "7ffffd7fffffdffffffdf7fdfdg10/7fffffffff"]

/-- Packed bitset 49 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask49 : Nat := sunMask% [
  "g17/7fffffffffdfffffdg37/7g15/dffff7ffffffff7ff7dfff57dg11/dg11/df7g23/7g37/dg29/dg15/",
  "7g13/dfdfffdfdg33/7g29/bg23/7fffffbg87/bg41/bg11/bg31/dg48/7ffff7bg11/9ffff7g11/3fffff",
  "7fffffddg16/17g10/7fffff3ffffffdffffdffffff5ffff5fffff3g30/7fffff5dg39/dg11/7fdf7fd7g1",
  "6/77fffffdffffffdfffd5dfff7g12/5ff7ff5df7g19/ddg12/dg21/7g31/dfff7fdfff7fffffffdg21/7f",
  "fffffdfffffddg21/ddg29/bg10/dg29/dg12/dffffdfffffdg11/9ffffff9fffffdg23/ddg10/dffffddd",
  "g10/ddfffffffffbg11/bfdfffffffffbfdfffdg19/dfffffffffdfdfff9fdg175/3f5fff7g13/5fffbfff",
  "ffff3fffbfffffff9fffbg13/5g27/7fdg33/3g61/dfdg11/dg15/dfdg17/dfffffdfffdfdg178/7ff7ff5",
  "df7fffffffffdg10/7fffffddfff7fffffffdfffffffff7fff7f77df7fffffffffdg17/dg15/7fff7ffdff",
  "fff7g310/dfffbg13/dg11/bfffbg19/bfffff9g11/dg17/dg11/dg45/7g13/7ffffff7g10/7g24/7ff7g1",
  "4/7g17/7g14/7ffffffff7g20/3fffff7g13/7bffbfffffff7fffbg19/3fff3g37/7fffff7g21/7g14/7ff",
  "3g20/bffbff7g16/bbffbg11/7fbfff7g31/77ffff7fffff7fff7ff3ff7g25/7dg11/9g16/b9g11/9g16/3",
  "fff7g13/7fffffffff7g13/7fffffffffbffdff7fffffbg19/d3dg11/dfffdg23/dbffbg21/dfffdfdg11/",
  "dfffdfdfffd7g12/dfbg188/9g16/bdg46/bg18/dg10/dffffffdfffffdg20/7g15/dfff7g11/7fdg11/dg",
  "16/7ff7fffffffffdfff77ffffffdfffffdfff77g10/7fdf7ff5fffff5g47/7g53/7g17/7g65/dg12/dfff",
  "7g17/7fdg15/7g12/dffffdfdfffdddg16/7g28/d7g59/7ff7g14/7ffffffff7g241/dfdg15/dg11/7ffff",
  "f77g10/dfffff7ddfffffdfffdfdg10/7fffffffff"]

/-- Packed bitset 50 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask50 : Nat := sunMask% [
  "fffffffff7fffffff7ffb7f3ffbdfbfc35fbg35/3faf7fffafdfbfffdfffb3ffffffff7ff7dfffc75g10/b",
  "5ffff7ffffff5f3g23/7fffdfffffdg21/efffffffdf7g41/7g13/dfdfffcfdg31/7fd5ff7fdfffffffff7",
  "ff5g10/b5ffffbg21/7f9fffffbg18/dff7ffffffffdffffdg45/af9fffbfffffbfdfffag13/bg15/effff",
  "fbfbfffafffffeg17/eg17/ag11/efdg18/bfffffbfffffbfffff9g16/bffffffbfffffdg10/bfffff8g17",
  "/bbfffffdffffdg11/cfffffbbg10/9dg17/7effff5fffff5df7g20/7dfffefffffffef7fffffffffdf7fc",
  "7g17/7fffffdffffdfcfffc5dfffdfeg13/7ff5df7g19/ddffffddg38/7g38/dg29/dffffdg23/d5ffff99",
  "ffffff7fffc16fffffffffa36ffff37ffff7effffbefffeg11/efefffff7g10/defffef6fffcfffffcf7ff",
  "fd9fffff9ffffb5g17/bg10/dddffff9ffffd9dg10/9dfffbfffffffdfffffffffbfdfff9fdfffbfdfffff",
  "dffffbg12/dfffffffffdfdfff99dfffffffff9g162/3ff7ff5ff7ff5ff7ff9ffffc1ffafffffffe3ffffa",
  "ffffffbff3ffbffbffffffff7ffffefffefffffffbffffffdff7fdg27/eff7ff3g15/efeg17/afefefffff",
  "ffffefcfffabffffffcfbffbefefafffafffffffafffafffdfffbfffffffffefffcffffdcfefcfcfafffff",
  "fffdffeg164/36f7ff1ff3fd5ff7ffd5f7g13/e14ffffb7fffffcffffbefffefff3fefffbfffdfffff4g15",
  "/cf4g15/cdff7ff1fffff77f3g25/dfdfffffffffefffefffffffeg13/cfffffefffffdfefcfcfffefefeg",
  "15/efefffdfffffffffefffefcfcfeg171/efffdfffffffffbfffffffdfefffffffffbfefffbfffffffffb",
  "fffffafffffafffffbfbfefafffeg11/efffdfffffffffeg19/bfffbg14/37fffe7ff6fff7fbffb7fbfebf",
  "feg13/e77ffff3ff3fffffffeffffff77f2fffffaffffffff7g10/eg18/b7f7ffffffff77g160/3ff7ff3f",
  "f3fff7f3fffeffff3ffbg13/a37ffff3efbffbefffffffffbf7f7fffffbfffffffb3g10/e77ffff77fffef",
  "ffbfef6f7ffbffffb77f3g17/6fedffffbfffbff9ffeg13/b9g11/9ffffffffafffffffafff2fefffeg17/",
  "7fffffffedffefefffaffdfffffdff7fbfff7g15/efffd1ffffd9ff7fffcfafc5cg16/3fffff1ef3fffeg1",
  "7/cfffffdg10/dcfffd7dfffc7ffeffffffff9cfeg29/6fcfffef915f3ffb4f2fc54fffffffffb15g10/bg",
  "16/8fef2fffffeffffffff7fffffd4ffff75fffe7ffefffffff89cf7fffffffbfdg16/bg11/dfffff9g16/",
  "bdg11/bg10/bg11/bg11/bbg10/dffffffdffffdfffffd9g10/9dg17/7eg10/57fffff5fffe54fffffffff",
  "af5g11/cg15/b75fffffefffffcfffb7ffffff5fffffdfffe7ffffef4fffad5ffff5ffffb5g17/bg11/3g1",
  "1/1g77/5g17/dg28/c5ffefff5fffff7feff5ffefffffffeffffff77ffffdcfffffefefffdfffffffffefe",
  "feg14/d4fefc74fffcdcfefffefeffffffff7ffefdfdg19/7fcfffefbfff7fffffbfffffafffffffbfffff",
  "bg17/efffffefff3fafffag17/6g11/efffffff8fffeg170/76fffffffffd55g35/cfffffefffffffffdff",
  "fffffefffff6ffff7fffffd7fffcfdffff55fffffcfffcd4g10/77ffffffff"]

/-- Packed bitset 51 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask51 : Nat := sunMask% [
  "g161/7g39/df7g63/dg31/7ff5ff7g14/5g10/bdg26/7fbg24/dg11/dg50/bg17/bg35/bfffffbg41/bg50",
  "/dg16/bg29/bg24/dg53/7fffff7g44/7g11/7ff7g35/7g20/7ff7ff7g20/dg113/dg29/5g12/7ffff37ff",
  "fffffffbb7fffff7ffff7g30/7g10/dffffff7g22/9fffff5g35/9fffff9dg10/9dg59/dg11/dfffbfdg17",
  "2/7ff7ff5ff7ffffffff9fffff5g11/bg11/bff3ffbffbffffffff7g23/dg35/7ff3g51/dg11/dfbffffff",
  "fbfffbg15/dg17/dffffddfffffdfbg179/7fffff3fffffffff5g17/5g11/dg13/3fffffbfffffffffdg17",
  "/5g19/7fffffffff7f3g337/bg15/bfffffbfffffbfffffbg59/bg14/7fffff7ff7ffffffffb7g23/7g22/",
  "7g48/7f7ffffffff7g161/7ff7ff3ff3g14/3ffbg15/7ffff7fffffbg48/7fffffffbfff7f7ffbfffff77f",
  "3g32/9g16/b9g11/9g20/7g50/dff7g26/3g12/dffff7dg22/7ff7g39/dffff7dffff7g12/dg64/bg11/bg",
  "20/bg218/7g18/5ffff55g11/5g11/dg16/7g12/dg11/dg10/7ffffff5fffff5ffff5fffff5g41/3g77/5g",
  "188/7g31/bg252/7g48/dg29/7g10/dg11/5g12/5g10/77ffffffff"]

/-- Packed bitset 52 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask52 : Nat := sunMask% [
  "g31/cg39/7g65/7g23/7g39/df7g41/7g53/7ff5ff7g11/7ff5g10/b5g26/7fbg24/dff7ffffffffdffffd",
  "g45/ag17/ag13/bg21/bfffffeg23/eg17/eg11/eg164/7fffff7g29/7g12/ef7g11/7ff7g30/effff7fff",
  "fffeg13/7fffff7g20/dg44/7g68/dffffdg24/dg16/c9g10/ebeffffbg11/bg35/defffefefffffffffdg",
  "12/9ffffbdg35/9ffffd9dg10/ddfffbfffffffdfffffffffbfffff9fffffbfdg23/dfffffffffdfdg15/d",
  "g162/7ff7ff5ff7ffffffff9ffffd5ffbffffffff3ffffbfffffffff3ffbffbffffffff7g28/dg30/7ff3g",
  "15/efeg17/ag13/efffffbbffffffffbffbffefbfffbfffffffbfffbg17/efffcffffdcfefcfffag11/eg1",
  "65/6f7fffff3fffffffff7f7g13/ef4g11/cfffffefffffff3fefffffffdfffffcg17/7g19/7fffffffff7",
  "f3g37/efffefffffffeg13/cfffffefffffffffcg25/efefffdfffffffffefffefefefeg233/eg41/eg326",
  "/7ff7ff3ff3fffffffffeffff3ffbg20/7effffbeg19/bg19/ef7fffff7fffefffbfef6f7ffbfffff7ff3g",
  "17/6g14/9ffeg13/b9g11/dffffffffafffffffefff6g35/efefffeffffffffdff7fbfff7g20/3g12/efef",
  "eg18/3fffff7ef7fffeg35/eg23/eg31/efefffefffffffffcfefcfdg10/bg28/cfffeg35/efffffffefeg",
  "172/7eg17/5ffff77g23/cg16/7g12/cg11/dg10/7ffffff4fffff7ffffdfffff5g41/3g266/7fefffeg25",
  "/bg23/eg15/bg17/eg11/eg11/eg170/7g54/efffffffffdg24/dffffcfdfffffdfffffffffef6g10/77ff",
  "ffffff"]

/-- Packed bitset 53 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask53 : Nat := sunMask% [
  "g31/dg77/dg91/dg59/dg69/bg29/9g41/dg45/bg13/dg39/bfffffbg55/dg18/bfffffbg11/9g16/bg29/",
  "9g17/bffffffdffffdg11/dg18/dg167/dg113/dffffdg24/dg28/bbg53/dg10/dfffffdg12/9ffffbdg35",
  "/9ffffdddg11/dg21/bfdfffbfffffbfdg10/bg12/dfffffffffdfdg178/bfffffdg11/9ffffd9g11/bg11",
  "/bg46/dg85/dg11/dg29/dg17/dffffddfffdfdg184/dg29/ddg11/dg29/dg15/dfdg22/dg334/dg11/bg3",
  "3/bfbfffbg19/dg29/bfffbg14/bg17/bg32/bg17/bfffffbg212/bg23/bffbg20/bffbg68/bffffffffbg",
  "20/dg11/9g16/b9g11/9g16/bg36/dg17/dffffbg24/9g12/dfffddg23/dg24/dfffffdg10/ddfffdfdfff",
  "dg60/bg16/bbg11/bg16/bfffbg55/bg36/9g16/bdg11/bg34/bbg17/dg22/9dg36/dg29/dg29/dg11/dff",
  "fffdg22/dfffffdg17/bg23/bg125/dg17/dg36/dg33/dfdfffdddg21/dg355/dg15/dg29/dfdfffffdfff",
  "ffdg26/"]

/-- Packed bitset 54 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask54 : Nat := sunMask% [
  "g31/dfffbg35/bg65/bg27/dfffffdg21/efffffffdg59/dg58/dg10/bdg28/9fffffbg30/dffffdg45/af",
  "bfffbg11/eg35/bfbfffeg23/eg29/efdg24/bg11/9g16/bg12/dg16/9g24/dffffdg11/dg17/bdg167/df",
  "ffffdg77/dg29/dffffdg24/dfffffbg10/d9g10/ebg53/dffffefffffcfffffcffffffbfffff9ffffbdg2",
  "8/dddffff9ffffdddg11/dg21/bfdfff9fffffbfdg33/dfdg178/bfffffdfffffdfffff9ffffcfffefffff",
  "ffebffffeg29/efffeg19/dg49/eg39/efffffffcfffffffffefffbfffffffafffbfffdg17/cffffdcfffc",
  "g12/dg178/dg25/dg11/cg15/eg13/cg15/cfcg487/effffffffbffffebffeg13/effffffbffbfffffffeg",
  "15/ag19/eg192/bg23/bffbg13/effffffbefbg13/bfffffffffbg19/eg11/efffffefeffffbffffffffbg",
  "20/dffffbfffbff9g16/b9g11/9g16/afffffefffeg25/efffffeg12/dffffbg24/dffffddffffffcfffcf",
  "cg22/deg23/cfffffdg10/ddfffdfdg17/eg46/befffefeg10/bg11/bg16/efffeg31/efffefffffffefeg",
  "28/bg11/dfffffbg16/bdg11/bg22/bg30/dffffdg17/9dg36/dg29/dg29/dg11/dg28/dfffffdg17/bg11",
  "/bg136/edffefffdg10/dffefffffffeg12/dcg11/dfffffffffefffeg25/cfcfeg19/dfdg21/efffefbg2",
  "3/bg23/eg15/eg17/eg11/efffffffefffeg306/"]

/-- Packed bitset 55 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask55 : Nat := sunMask% [
  "g189/dfffdfffffdg29/dfdfffffff7fffff7fdg11/dfdfffdfdfffffffffdfdg21/bg29/3g17/bg11/3g1",
  "1/bfffff7g29/7g174/3ffffbbffbffffffff9ffff7fffbffdffff3fffff7fffffddg11/5ff7f93fffff9f",
  "fff99ffff37fffff5ffffdffffff5ffffffff7f33ff3ffdff7g20/7fffff7g26/7g13/dg13/df7fd7g16/7",
  "7ff7ff5fffff7ffffdddfff7g12/5ff7f55df7g33/dg21/5g11/7ffffffddfff7ffffffddffffddfff7fff",
  "fffddg15/dfffff7ffffffdffffdddg21/bg12/9g17/bffff7fffffddg11/dg11/9ffff9dfffffbfffffdf",
  "fffdfffffddffff7fffff99fffff9ffffb9g23/7ffbffffffffdffff5fdg11/dfff5fffffbfffbffffffff",
  "fdf3f37ff3f9fdfbf9dffffb7ff7fffffffd7fffff5dfffdfdfff95df3fffffff3fff7g37/7fffffffff7g",
  "29/7g19/7g95/3g11/9fffff3g11/5g115/dg11/dfff7fffffffdfffffdfffffffffdfdfff7g17/7fdfffd",
  "fdfff5fdfffffffff7g48/dfffffddg10/ddg10/dfffff7fffffdffffffdffff7fffff5fffff7g17/5dfff",
  "fdfffff5g17/7ff7ff7g12/dg10/dff7ffddfff7fffffffdfff7ffffff5ff7ff7df7ffffffffddg16/7fff",
  "f77g10/75ff7ffdffffffdg327/dfdfffffffffbfffffdfffffdfdg11/dfff9fffbfdfdfff9fdg11/dfffd",
  "g11/dfdg15/bg41/7g17/7g18/7fffff7ff7g20/7g11/7g11/7ff7ffffffff7g20/3fbg17/7bffbfffffff",
  "3g24/7ff3fffffffbfffbffffffff3ff7g14/7ffff7ffffffbg10/3fff7g32/bfffffbg22/bbffffbfffff",
  "f7ff7fbfff7ffbffffbbg22/77ffff7fffff77ff7ff3ff7g38/9ffffffffbffdfffff9g11/9g17/bff7g17",
  "/7ffdff7ffffffffdg11/9ffbffdff7ffbg17/bfffffbg12/dfffddffffffff7ffdg10/d9dfbffffffff7f",
  "f3ffffffffbdfffd9dg10/ddfffffffffd5dg10/ddfbg170/bg17/9g16/bdg10/9bg17/bg10/bdg23/dg10",
  "/d9fffffdffff99g20/7ff7g12/dfff7g11/7fdg11/dg15/77ff7ffdfffffddfff77ff7ff7df7ff7ffff7f",
  "dfffffffff7ddf7ff5ffff75dg166/7g16/5dg12/dfff5g18/ddg28/5ffffdg13/dg10/7ffff57g23/7g17",
  "/dg16/7g23/57ff7ffdfffffdffff77ff7fffff7ffffffffdg10/ddfffffdg170/bg29/7fffffffdfffffd",
  "fdfff3g11/1fffbf9fffbfffffff7fff7fffdfffdfffff5fdfffdfdfff9fdfbg18/"]

/-- Packed bitset 56 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask56 : Nat := sunMask% [
  "g199/dg29/dg17/dg11/dfffffdg35/bg29/bg29/bg11/bg215/bg29/bg29/bg17/bg29/bg77/dg17/dg24",
  "/dg10/ddg17/dfffffddg76/ddg11/dfffffdg10/ddg28/dfffffddg21/bg30/bg11/dg11/dg23/bg17/dg",
  "17/9fffff9g40/dfdg11/dg23/dg11/dfff9g17/dffffffdffffdfdfffbg221/dg17/dg127/dg27/dfdg27",
  "/dfdfffffdg202/dfffffdg23/dg394/dfdg35/dfffdfffffffdfffdfdg11/dfffdg11/dg185/bg21/bfff",
  "ffffbg27/bg20/bg112/bg11/bg54/bg50/bg116/bfffffbg16/dg12/dg11/9ffbg11/bfffffffffdfffdf",
  "dg10/ddfffffffffdg13/dg353/dg11/dg29/dg35/dffffdfffffdg198/dg22/ddg28/dffffdg13/dg99/d",
  "g287/dg29/dg13/dfffdfdg20/"]

/-- Packed bitset 57 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask57 : Nat := sunMask% [
  "g199/dg59/dg17/dg53/bg29/bg222/bffffbbg11/9g16/bg11/ddg16/9g17/bffffffdffffdffffffdg10",
  "/bg193/dg41/dg11/dfffffdg10/ddg28/dffffdddg21/bg30/bg10/dg36/bfffffdffffdfffffddg10/bf",
  "fffff9ffffb9g35/dffffdfdg11/dfffffffffbg13/dfffbfffffffdg21/dffffffddfffdfdfffbg209/bg",
  "11/9g17/dg127/dg11/dfffffdg11/dg23/dfffdfdg197/dg10/dfffffddg11/dg17/dg11/dg40/dg334/d",
  "g11/bg29/9g29/dg11/dg17/bg186/bffbfffffffbg27/bg61/bg42/bg22/bbg16/bg54/bg41/9g17/9g11",
  "/9g68/bffdfffffbg17/bfffffbg12/dfffddg22/d9ffbg11/bfffffffffdfffffdg10/ddfffffffffdfdg",
  "13/bg170/bg17/9g17/dg10/bbg53/dg17/dffff99g36/dg29/dg29/dg11/dg11/dg16/dfffffdg185/dg1",
  "2/dg23/dg28/dffffdg29/dg353/dfdg15/dg29/dfffffffdfffffdg26/"]

/-- Packed bitset 58 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask58 : Nat := sunMask% [
  "g193/dg35/dg29/dg17/dg23/bg59/bg11/bg215/bg21/bg37/bg17/bg29/bg95/dg24/dg29/dffffdddg5",
  "7/dg19/dg11/dfffffdg11/dg35/dg21/bg72/dfffffbg35/dffffb9g42/dg35/dg11/dffffdg30/dg399/",
  "dg29/dg635/dfdg35/dfffdfffffdfdfffdfdg27/dfdg181/bg23/bg35/bg11/bffffffffbg124/bffffff",
  "bffffbg42/bg190/dg12/dg36/dg16/ddg418/dg12/dg28/dfffffdg202/dg18/ddg28/dg18/dg15/dg371",
  "/9fffffdg35/dfdfffbg22/"]

/-- Packed bitset 59 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask59 : Nat := sunMask% [
  "g301/bg29/bg29/bg11/bg215/bg12/dg16/bg29/9ffffffdffffbfffffbffffffdffffdg17/bffffffdg1",
  "86/dg21/dg19/dg11/dfffffdg10/ddg15/dg12/dffffdddg21/bg12/9g17/bg11/dg23/bg11/bg35/9fff",
  "fb9g26/bffffffffdffffdfdg11/dfffdfffffbfffbfffffffffdfbfbfffbfffdfff9g17/dg11/dfdfffbg",
  "221/bg133/dg11/dg17/dfffffffffdfdg27/dfdg64/dg17/ddg40/dg29/dfffffdg472/dfdfffffffffbg",
  "11/dfdg11/dfff9fffbfffdfff9fdg15/dg11/dg17/bg189/bfffffffbg27/bg11/bg38/bg10/bg36/bg28",
  "/bbg16/bffffffbffffbg42/bg41/9g17/9g11/dg41/dg29/dfffffbg40/dg24/dg24/dfffdfdg10/ddg19",
  "6/bg17/9g28/bbg28/bg36/bfffffdffffbg90/dg47/dfffffdg184/dg17/dg53/dg29/dg83/dg54/dg232",
  "/dg29/dg11/dfdg26/"]

/-- Packed bitset 60 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask60 : Nat := sunMask% [
  "g201/dg59/dg15/dfdg21/bg29/bg23/bfffff9fffffbg35/dg180/bffffbbg11/9g11/bffffbg12/dg10/",
  "dfffff9fffff9g11/bbfffffdffffdbg10/dfffffbbg11/dg173/dffffffdg41/dg11/dfffffdg10/ddg15",
  "/dg12/dffffdddg21/bffffffbfffff9g11/bffffbbg47/bfffffdffffdbffffddffffdfffffbbfffff9ff",
  "ffb9g29/dfffffdffffdddffffdffffffdfffffffffbg11/9fdfff9fdfff9fdfffffdg15/dfdffffddfffd",
  "fdfffbg174/bg11/dfffffdffffdffffffbfffffbg10/bbg16/dg29/dg30/bg53/ddg11/dfbfffffffdfdf",
  "bfffdfffffffbfffdg17/dffffddfffdfdg10/dg35/dg17/dg17/ddg17/dg22/ddg28/dfffffddg28/dg17",
  "/dfffffddg11/dg21/dfffffffdg15/dfdg22/dg316/bfffffffffbfffffffdfdfffffffbfbfdg11/dffff",
  "fffff9fdfff9fdfbf9fdfbfffdg11/dfffdfffffdfffffdg17/bfffbg14/bg17/bfffffbffbffbg28/bfff",
  "ffffffbg44/bffbg170/bg17/bfffffbffbg19/bbffbg13/bg54/bfffffbffbg26/9ffbff9g16/b9g11/9g",
  "16/bg36/dg14/bffdffffbfffbg26/dffffffdfffddg23/dg10/dfdg11/dfffffdg10/ddfffffffffdg42/",
  "bg17/bg14/bfbbg11/bg16/bfffbg13/bg12/bg29/bg17/bg11/9fffff9g11/9fffffdg10/bbg35/bg17/d",
  "g10/bbfffffdffff99g36/dg29/dg29/dg11/dfffffdfffffdg16/dfffffdg17/bg11/bg71/bg11/bg70/d",
  "dg23/dg46/dfffffdg23/dg83/dg234/dg17/dg18/dg15/dfffffdfdg21/dfdfffffdfffffdg26/"]

/-- Packed bitset 61 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask61 : Nat := sunMask% [
  "g331/bg29/bg222/bfffffbg11/9g16/bg12/dg16/9g17/bbfffffdffffdg18/bg192/dg41/dg11/dfffff",
  "dg10/ddg28/dffffdddg34/dg17/bg47/bfffffdg10/ddffffdffffffbfffff9ffffb9g35/dffffdddg11/",
  "dfffffffffbg11/bfdfff9fdfffbfdg28/dffffdfdg178/bg17/dffffdg12/bg10/bbg46/dg30/bg54/dg1",
  "1/dg11/dfffffdg11/dg23/dfffdg216/ddg11/dg29/dg40/dg767/bg22/bbg16/bg54/bfffffbg35/9g16",
  "/b9g11/9g16/bg36/dg17/dffffbfffbg33/dfffddg23/dg12/dg11/dfffffdg10/ddg70/bg29/bg16/bff",
  "fbg74/bg17/9g17/dg10/bbg35/bg17/dg11/bfffffdffff99g137/dfffffdg185/dg70/dg29/dg355/dg1",
  "5/dg29/dfffffffdfffffdg26/"]

/-- Packed bitset 62 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask62 : Nat := sunMask% [
  "g201/dg59/dg93/bfffffbfffffbg222/bg11/9g16/bg12/dg16/9g17/bbfffffdffffdg11/dg18/dg173/",
  "dg77/dg29/dffffdg30/bfffffdg16/bbg47/bfffffdg10/dfffffdffffffbfffff9ffffb9g29/dfffffdf",
  "fffdddg11/dg21/bfdfff9fdfffbfdg28/dffffdfdg178/bg11/dfffffdffffdg12/bg11/bg46/dg30/bg5",
  "3/ddg11/dg13/bfffdfffffffbfffdg17/dffffddfffdg12/dg35/dg35/ddg17/dg23/dg34/ddg28/dg23/",
  "ddg11/dg29/dg15/dfdg22/dg455/bg17/bfffffbg263/bg23/bg23/bg16/bg54/bfffffbg29/dfffff9g1",
  "6/b9g11/9g16/bg36/dg17/dffffbg30/dg10/dg24/dg12/dg11/dfffffdg11/dg70/bg29/bg16/bg78/bg",
  "11/dfffffbg17/dg11/bg35/bg17/dg22/9g138/dfffffdg17/bg11/bg155/dg23/dg52/dg23/dg442/"]

/-- Packed bitset 63 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask63 : Nat := sunMask% [
  "g301/bg59/bg227/bg12/dg16/bg12/dg16/9g17/bffffffdffffdg211/dg41/dg11/dfffffdg10/ddg15/",
  "dg12/dffffdddg21/bg12/dg17/bg47/bfffffdffffdfffffddg11/bfffff9ffffb9g35/dffffdfdg11/df",
  "ffffffffbg11/9fdfff9fdfffffdfffffdg22/ddfffdfdg178/bg17/dg17/bg11/bg77/bg54/dg11/dffff",
  "fffffdfffffffdg11/dg23/dfffdg84/ddg40/dg29/dfffffdg474/dg11/dg11/dg11/dg11/dfffffdg11/",
  "dg358/bg28/bbg16/bg54/bg41/9g17/9g11/bg53/dg14/bffdg42/dfffdg24/dg10/dfdg11/dfffffdg11",
  "/dg52/bg17/bg29/bg16/bfffbg13/bg42/bg17/bg17/bg17/dg10/bbg53/dg17/dffff9g138/dfffffdg1",
  "84/dg101/dg83/dg287/dg29/dfffffffdfffffdg26/"]

/-- Packed bitset 64 in the quad geo8r07neg z certificate. -/
noncomputable def certificateQuadGeo8R07NegZMask64 : Nat := sunMask% [
  "g619/bg29/9fffffbg11/bg11/dg204/dg48/dg17/dg10/ddg28/dffffdddg28/bfffffdg16/bbg47/bfff",
  "ffdg10/ddffffdffffffbfffff9ffffb9g35/dffffdddg21/bg13/dfff9fdfffbfdg28/ddfffdg180/bg11",
  "/dfffffdg17/bg11/bg77/bg53/dg12/dg11/dfbfffdfffffffbfffdg22/ddfffdg12/dg35/dg35/ddg76/",
  "ddg473/dg23/dg11/dg11/dfffffdg11/dg387/bbg16/bg54/bfffffbg29/dfffff9g16/b9g11/bg16/bg3",
  "6/dg17/dffffbg30/dg10/dg24/dg12/dg11/dfffffdg11/dg70/bg29/bg16/bg60/bg29/dfffffbg17/dg",
  "10/bbg35/bg17/dg17/dffff9g138/dfffffdg17/bg11/bg155/dg100/dg83/dg358/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R07NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R07NegZMask1
private noncomputable def m2 : Nat := (sunMask% ["g4320/"])
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R07NegZMask2
private noncomputable def m5 : Nat := (sunMask% ["g4320/"])
private noncomputable def m6 : Nat := (sunMask% ["g4320/"])
private noncomputable def m7 : Nat := certificateQuadGeo8R07NegZMask3
private noncomputable def m8 : Nat := certificateQuadGeo8R07NegZMask4
private noncomputable def m9 : Nat := certificateQuadGeo8R07NegZMask5
private noncomputable def m10 : Nat := (sunMask% ["g4320/"])
private noncomputable def m11 : Nat := (sunMask% ["g4320/"])
private noncomputable def m12 : Nat := certificateQuadGeo8R07NegZMask6
private noncomputable def m13 : Nat := certificateQuadGeo8R07NegZMask7
private noncomputable def m14 : Nat := certificateQuadGeo8R07NegZMask8
private noncomputable def m14c0 : Nat := certificateQuadGeo8R07NegZMask9
private noncomputable def m15 : Nat := (sunMask% ["g4320/"])
private noncomputable def m16 : Nat := (sunMask% ["g4320/"])
private noncomputable def m17 : Nat := certificateQuadGeo8R07NegZMask10
private noncomputable def m18 : Nat := certificateQuadGeo8R07NegZMask11
private noncomputable def m19 : Nat := certificateQuadGeo8R07NegZMask12
private noncomputable def m20 : Nat := certificateQuadGeo8R07NegZMask13
private noncomputable def m21 : Nat := certificateQuadGeo8R07NegZMask14
private noncomputable def m22 : Nat := certificateQuadGeo8R07NegZMask15
private noncomputable def m23 : Nat := certificateQuadGeo8R07NegZMask16
private noncomputable def m24 : Nat := certificateQuadGeo8R07NegZMask17
private noncomputable def m25 : Nat := certificateQuadGeo8R07NegZMask18
private noncomputable def m26 : Nat := certificateQuadGeo8R07NegZMask19
private noncomputable def m27 : Nat := certificateQuadGeo8R07NegZMask20
private noncomputable def m27c0 : Nat := certificateQuadGeo8R07NegZMask21
private noncomputable def m28 : Nat := certificateQuadGeo8R07NegZMask22
private noncomputable def m29 : Nat := certificateQuadGeo8R07NegZMask23
private noncomputable def m30 : Nat := certificateQuadGeo8R07NegZMask24
private noncomputable def m31 : Nat := certificateQuadGeo8R07NegZMask25
private noncomputable def m32 : Nat := certificateQuadGeo8R07NegZMask26
private noncomputable def m33 : Nat := certificateQuadGeo8R07NegZMask27
private noncomputable def m34 : Nat := certificateQuadGeo8R07NegZMask28
private noncomputable def m35 : Nat := certificateQuadGeo8R07NegZMask29
private noncomputable def m36 : Nat := certificateQuadGeo8R07NegZMask30
private noncomputable def m37 : Nat := certificateQuadGeo8R07NegZMask31
private noncomputable def m38 : Nat := certificateQuadGeo8R07NegZMask32
private noncomputable def m39 : Nat := certificateQuadGeo8R07NegZMask33
private noncomputable def m40 : Nat := certificateQuadGeo8R07NegZMask34
private noncomputable def m41 : Nat := certificateQuadGeo8R07NegZMask35
private noncomputable def m42 : Nat := certificateQuadGeo8R07NegZMask36
private noncomputable def m43 : Nat := certificateQuadGeo8R07NegZMask37
private noncomputable def m44 : Nat := certificateQuadGeo8R07NegZMask38
private noncomputable def m45 : Nat := certificateQuadGeo8R07NegZMask39
private noncomputable def m46 : Nat := certificateQuadGeo8R07NegZMask40
private noncomputable def m47 : Nat := certificateQuadGeo8R07NegZMask41
private noncomputable def m48 : Nat := certificateQuadGeo8R07NegZMask42
private noncomputable def m48c0 : Nat := certificateQuadGeo8R07NegZMask43
private noncomputable def m48c450 : Nat := certificateQuadGeo8R07NegZMask44
private noncomputable def m49 : Nat := certificateQuadGeo8R07NegZMask45
private noncomputable def m50 : Nat := certificateQuadGeo8R07NegZMask46
private noncomputable def m51 : Nat := certificateQuadGeo8R07NegZMask47
private noncomputable def m52 : Nat := certificateQuadGeo8R07NegZMask48
private noncomputable def m53 : Nat := certificateQuadGeo8R07NegZMask49
private noncomputable def m54 : Nat := certificateQuadGeo8R07NegZMask50
private noncomputable def m55 : Nat := certificateQuadGeo8R07NegZMask51
private noncomputable def m56 : Nat := certificateQuadGeo8R07NegZMask52
private noncomputable def m57 : Nat := certificateQuadGeo8R07NegZMask53
private noncomputable def m58 : Nat := certificateQuadGeo8R07NegZMask54
private noncomputable def m59 : Nat := certificateQuadGeo8R07NegZMask55
private noncomputable def m60 : Nat := certificateQuadGeo8R07NegZMask56
private noncomputable def m61 : Nat := certificateQuadGeo8R07NegZMask57
private noncomputable def m62 : Nat := certificateQuadGeo8R07NegZMask58
private noncomputable def m63 : Nat := certificateQuadGeo8R07NegZMask59
private noncomputable def m64 : Nat := certificateQuadGeo8R07NegZMask60
private noncomputable def m65 : Nat := certificateQuadGeo8R07NegZMask61
private noncomputable def m66 : Nat := certificateQuadGeo8R07NegZMask62
private noncomputable def m67 : Nat := certificateQuadGeo8R07NegZMask63
private noncomputable def m68 : Nat := certificateQuadGeo8R07NegZMask64

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49215, 20, 93896, 34349, 38769, 48220, 157772, 48165, 69653, 107769, 34624, 235253, 279232,
    10109, 242096, 279567, 42545, 42935, 64655, 64039, 37636, 38815, 69953, 34920, 142052, 94013,
    107808, 10351, 44632, 34588, 45791, 94280, 38928, 260702, 43625, 53460, 39214, 258481, 317001,
    103192, 249577, 115624, 27514, 303800, 161282, 48199, 160693, 210769, 879, 80114, 70350,
    252758, 150466, 94825, 220766, 53922, 39486, 52828, 114888, 314931, 142094, 80539, 39844,
    158088, 35930, 101202, 129972, 80390, 169586, 112528, 95661, 112284, 29265, 39149, 30693,
    49864, 35071, 150746, 80518, 136405, 150823, 123190, 150886, 158114, 11497, 35250, 61723,
    101644, 108753, 70913, 136445, 94621, 70618, 80482, 53964, 103503, 12177, 267663, 69445,
    79722, 62101, 205860, 266495, 286175, 205878, 53939, 43906, 268243, 11683, 1613, 54034, 64788,
    63209, 266927, 179358, 226754, 29590, 29612, 222616, 250267, 12922, 268285, 2078, 12431,
    39730, 359978, 272780, 228186, 40050, 240429, 241313, 198540, 236414, 82399, 40116, 175899,
    201224, 46419, 29865, 35674, 130515, 206237, 250200, 36217, 250622, 327151, 200935, 46329,
    303948, 45474, 71276, 220777, 107991, 400872, 198196, 255525, 108008, 166808, 178929, 101773,
    360416, 316119, 2826, 217789, 221158, 82085, 164447, 199873, 209513, 103350, 163606, 223257,
    137003, 277888, 96584, 14263, 209196, 136588, 168573, 236641, 116908, 279365, 45534, 40894,
    84650, 96849, 137256, 347854, 83446, 223401, 335606, 171163, 392785, 124764, 396679, 110208,
    304513, 300667, 4874, 47004, 136876, 360537, 31660, 97009, 178211, 273568, 54689, 144369,
    83992, 244139, 199937, 242913, 325301, 286280, 378423, 56247, 39633, 80784, 1940, 124650,
    81196, 261521, 158451, 209473, 316672, 339634, 116711, 72006, 371272, 111428, 243678, 226845,
    142297, 209201, 196545, 65390, 325280, 74394, 354423, 170064, 84680, 125289, 5403, 4162,
    82631, 4257, 129205, 302641, 193629, 73667, 130836, 285743, 239733, 365460, 162316, 334349,
    55989, 63453, 164364, 181101, 212593, 344257, 167585, 300711, 50257, 14579, 85169, 326699,
    63773, 343441, 17345, 51102, 212668, 45578, 233953, 149323, 281698, 132459, 51124, 206760,
    15969, 291631, 220853, 288264, 325244, 252959, 97127, 281081, 16143, 3552, 40477, 30493,
    105218, 270991, 171120, 131404, 147880, 111621, 124793, 346818, 30582, 194347, 299121, 321394,
    74305, 96332, 209075, 360453, 343385, 293519, 39613, 167322, 201179, 248917, 153090, 61921,
    280093, 13309, 127599, 4118, 126142, 311592, 96905, 218061, 107526, 261439, 117095, 55310,
    319352, 259413, 118146, 144384, 124898, 200698, 97201, 271424, 206212, 196917, 393046, 119096,
    318161, 291793, 387746, 75081, 183012, 154094, 352702, 258748, 424365, 251664, 172479, 154252,
    386422, 433025, 287088, 283498, 245492, 168714, 401368, 7729, 287146, 387822, 255216, 385141,
    334394, 7778, 360650, 21790, 328030, 359614, 210157, 263953, 379150, 187659, 166558, 372942,
    41793, 51467, 411009, 319773, 340823, 245640, 22108, 343543, 415712, 389304, 264087, 214772,
    176420, 264136, 44495, 390984, 403362, 332760, 415758, 415847, 214969, 173253, 192406, 258926,
    283704, 302794, 75939, 363181, 75984, 197031, 107646, 173344, 399004, 264339, 343564, 8501,
    22930, 431778, 23070, 339772, 76512, 418973, 283962, 238222, 215458, 163515, 278536, 8686,
    360885, 240605, 421377, 307078, 414868, 195067, 211328, 33528, 215747, 361048, 289577, 376827,
    51753, 357659, 199140, 417482, 203756, 414504, 330588, 361066, 393620, 90883, 346522, 362029,
    160102, 246187]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [163319, 370212, 339355, 361094, 393317, 382302, 278664, 333104, 339422, 193066, 330614, 246309,
    404980, 318777, 361104, 422165, 225414, 184713, 361120, 370265, 193110, 174439, 361148,
    430338, 297652, 121469, 264949, 9524, 264981, 310851, 364260, 257676, 414573, 60598, 225606,
    60616, 179901, 248506, 216196, 287660, 354898, 286779, 121682, 329110, 284185, 271356, 77418,
    405443, 216328, 285279, 315965, 228856, 252332, 301730, 78092, 258969, 53327, 314491, 420957,
    242896, 52073, 342768, 382459, 241998, 280675, 216759, 129085, 392542, 52257, 135224, 357090,
    359646, 416810, 106845, 138970, 425393, 62912, 108232, 351443, 25882, 384433, 122466, 321681,
    246902, 135638, 252633, 357409, 370563, 333556, 42471, 42480, 388155, 334844, 405640, 324841,
    252656, 404801, 282076, 243112, 329484, 93573, 162980, 162994, 168289, 396359, 146982, 26314,
    353673, 234990, 205236, 335378, 325592, 371374, 235645, 185654, 138702, 302966, 239508,
    354936, 26514, 378729]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9938]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 3, -4) (1, 1, 0) c2 =
  m2 := by decide +kernel
private theorem sp2 : fastSparse 24 30 m2 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9938]
private theorem eq3 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 1, -4) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [26591, 45167, 52559, 78799, 34409, 157745, 63058, 34475, 161221, 111546, 10274, 208642, 10062,
    269586, 52568, 536, 112081, 208112, 260708, 198428, 252743, 49298, 94028, 37607, 311015,
    241176, 293773, 10312, 26635, 94191, 111819, 139296, 53626, 743, 317039, 107110, 100869,
    53676, 37838, 100626, 148641, 266411, 11235, 259216, 27761, 104078, 26788, 48230, 175761,
    163738, 149898, 260969, 409794, 94066, 112173, 160878, 211491, 70236, 11836, 27196, 317529,
    150673, 125484, 68502, 147422, 108877, 45390, 220133, 109208, 217477, 35403, 108800, 266476,
    109403, 236381, 287238, 70876, 151071, 158908, 61789, 64894, 64908, 299082, 158306, 13718,
    2880, 169755, 98341, 43893, 261020, 158232, 199746, 129914, 288106, 13780, 14839, 226769,
    108844, 12963, 63347, 222854, 54496, 329628, 143084, 221403, 400900, 242343, 239654, 46507,
    218346, 309149, 36691, 55334, 123799, 175839, 123839, 294353, 201437, 97140, 38516, 103843,
    5075, 131447, 79693, 261036, 112518, 266589, 39381, 53997, 1523, 70515, 158253, 300286,
    286837, 38119, 28285, 28141, 178066, 254905, 326663, 95724, 72852, 206350, 330282, 46807,
    304215, 300400, 313161, 67162, 187685, 311511, 127795, 65298, 104711, 13152, 221370, 72047,
    304060, 268561, 254930, 73062, 82444, 49820, 255324, 101884, 270098, 201342, 31504, 30168,
    200547, 85763, 397886, 304591, 197508, 209679, 83856, 361430, 397864, 244158, 199982, 131349,
    113496, 56217, 181734, 193644, 201455, 29184, 153555, 97182, 84218, 37112, 361481, 58593,
    417202, 340481, 89056, 214687, 172939, 172998, 345315, 345345, 198014, 361504, 313897, 338958,
    225103, 363194, 59274, 364332, 163542, 319838, 184486, 174268, 368027, 345615, 398139, 324424,
    225503, 396646, 287158, 276759, 114725, 404578, 246400, 68119, 25619, 233076, 233144, 387065,
    25964, 26010, 405250, 204901, 411800, 351524, 389089]
private theorem eq4 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 3, -4) (1, 1, 0) c4 =
  m4 := by decide +kernel
private noncomputable def c5 : List Nat := [9938]
private theorem eq5 : m4 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 7, -8) (1, 1, 0) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9938]
private theorem eq6 : m4 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 5, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [65, 34484, 34501, 157843, 383, 80, 150258, 129137, 551, 112122, 125567, 287970, 63597, 101049,
    34700, 330956, 115748, 94777, 37767, 158275, 317043, 320048, 35155, 150591, 194334, 68252,
    294005, 11989, 208822, 163714, 160883, 180355, 71838, 56225, 1296, 112289, 161529, 335558,
    211090, 285507, 29831, 123638, 12520, 131068, 218092, 309215, 294930, 132552, 205760, 69256,
    132712, 84141, 18141, 117309, 144495, 98356, 312943, 131485, 287248, 275262, 364656, 119763,
    296748, 276315, 184536, 342398, 62764, 400283, 420145, 364343, 314710, 350219, 337369, 100511,
    308753, 383441]
private theorem eq7 : m4 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 7, -8) (1, 1, 0) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [34484, 34501, 157843, 383, 78955, 80, 150258, 27278, 107022, 129137, 34546, 361584, 38796,
    125567, 330956, 115637, 101049, 37767, 115748, 96110, 161529, 317043, 35155, 163714, 68252,
    294005, 28184, 158275, 1193, 180355, 130449, 194334, 239546, 12115, 64169, 112289, 160883,
    320471, 28862, 211090, 285507, 189340, 151155, 82249, 67193, 355360, 123638, 12520, 218092,
    190442, 294930, 17484, 144495, 312929, 287256, 364656, 119763, 119891, 376664, 276315, 184536,
    412811, 425966, 350219, 398250, 333642, 100511, 363792]
private theorem eq8 : m4 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 5, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26591, 34367, 78799, 26687, 80, 34484, 34475, 161221, 208642, 27278, 34546, 241176, 49318,
    78955, 277820, 260675, 252739, 233538, 293773, 108724, 145, 94191, 125484, 10312, 48152,
    104343, 259216, 94832, 125567, 70087, 107110, 53626, 317039, 112173, 27761, 100630, 147208,
    68295, 287974, 10562, 158166, 53666, 211491, 409794, 169445, 124526, 115637, 160878, 317043,
    205568, 139885, 66940, 210908, 285480, 108800, 45390, 208714, 166947, 28184, 12005, 64908,
    272422, 64169, 261036, 136940, 34859, 288045, 64935, 61789, 300562, 299086, 35605, 158615,
    169755, 123797, 244144, 124776, 43893, 158216, 11975, 53997, 70876, 70515, 108867, 168465,
    44780, 44787, 29298, 222179, 81832, 28862, 201006, 226769, 237045, 338076, 201659, 303147,
    223295, 201188, 67193, 373566, 130449, 140186, 149948, 65352, 125751, 304843, 30168, 200547,
    143566, 132328, 361430, 175839, 175984, 424251, 62451, 331703, 334357, 294353, 17552, 129367,
    287256, 138872, 16320, 66476, 261020, 158232, 12161, 38119, 150916, 28275, 222775, 124639,
    71156, 229436, 361619, 206350, 125793, 39958, 343926, 272746, 211694, 82919, 197407, 67162,
    40034, 36298, 311511, 162056, 322318, 54899, 151476, 304060, 261381, 127000, 43109, 270815,
    222655, 63747, 101884, 12520, 396478, 3349, 364437, 144179, 132177, 137491, 83769, 309049,
    177425, 229855, 109920, 322669, 209387, 199982, 139164, 181734, 193644, 62517, 131415, 131466,
    56224, 62016, 74100, 278389, 283484, 172708, 253387, 58581, 162577, 356024, 89056, 126658,
    361756, 172998, 365266, 214893, 59104, 220686, 385266, 361804, 328702, 163542, 411956, 361011,
    368991, 174216, 328826, 111024, 320373, 423793, 184810, 343653, 321851, 77081, 396646, 121567,
    364950, 121579, 397291, 276759, 174638, 350340, 259553, 314667, 168849, 185425, 394099,
    217091, 280730, 425966, 389528, 405250, 398250, 343145, 157445, 324899, 236001, 395559]
private theorem eq9 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 1, -4) (1, 1, 0) c9 =
  m9 := by decide +kernel
private noncomputable def c10 : List Nat := [9938]
private theorem eq10 : m9 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9938]
private theorem eq11 : m9 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [45167, 52559, 536, 10062, 52568, 111546, 10274, 111819, 157843, 63058, 94028, 107022, 150258,
    198428, 26788, 361584, 34409, 239546, 100869, 26635, 266411, 37607, 104078, 169532, 163714,
    310729, 35155, 150673, 109403, 149898, 260969, 311015, 220133, 70236, 208112, 12115, 115748,
    96110, 35986, 284671, 108883, 211540, 30898, 239654, 137664, 27196, 109208, 39381, 300286,
    64913, 317529, 254905, 330282, 304223, 2710, 211090, 12963, 68442, 293261, 65298, 128834,
    136677, 54496, 13152, 143084, 71412, 72047, 376124, 38346, 267037, 268561, 208256, 82444,
    123638, 72116, 132101, 362003, 17484, 140990, 131349, 103843, 312929, 291862, 417202, 119763,
    348360, 291906, 345345, 293019, 292351, 195757, 225103, 376664, 363194, 59274, 364332, 368027,
    367187, 398514, 324424, 225503, 412811, 287158, 247579, 25619, 25964, 204901, 350219, 333634,
    100511, 363792, 205272]
private theorem eq12 : m9 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [126912, 26640, 52568, 43594, 69809, 150258, 111544, 10274, 111819, 10206, 26812, 239546, 26635,
    248594, 169532, 69336, 37607, 266411, 260969, 43788, 79058, 196038, 63221, 270386, 42683,
    157985, 268095, 11023, 205701, 193872, 378797, 28149, 83652, 313015, 310729, 95004, 115748,
    42651, 35986, 158275, 95401, 53772, 228346, 194056, 4756, 144158, 144218, 132443, 132618,
    17484, 140520, 72708, 144497, 64668, 150730, 52863, 70545, 71005, 284671, 158432, 177316,
    286947, 96398, 35350, 293261, 104711, 128834, 54918, 376124, 151527, 38350, 123638, 177940,
    107543, 305052, 132588, 62536, 294750, 200759, 322683, 153627, 210102, 417202, 283620, 183531,
    125042, 225039, 364332, 398514, 324424, 418050, 412811, 25794, 204901, 279118, 239338, 175517,
    333634, 363792, 205272, 424760]
private theorem eq13 : m9 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [47, 298898, 285609, 69633, 34367, 26640, 78799, 69336, 107769, 233538, 37627, 42545, 111544,
    39079, 44573, 270373, 298923, 42521, 94346, 69930, 27306, 43721, 100796, 69791, 125490, 45171,
    79058, 114843, 64449, 285628, 49269, 150275, 69871, 150296, 303757, 27244, 123058, 291500,
    736, 157985, 327118, 303811, 272395, 235446, 39370, 211454, 310716, 249562, 104117, 69357,
    211432, 147208, 53626, 210783, 280329, 115624, 45866, 28046, 272254, 280761, 217629, 369106,
    221085, 35442, 222298, 147186, 205568, 188173, 28203, 114910, 70260, 316030, 39599, 46022,
    850, 64014, 66386, 42788, 66476, 61757, 317043, 158166, 268095, 68295, 284625, 53772, 270386,
    64668, 42643, 1613, 168465, 95661, 12161, 217565, 150470, 80482, 95401, 28545, 35943, 28225,
    272422, 95564, 150924, 268234, 104540, 45390, 70700, 35930, 196124, 11497, 193872, 129960,
    28497, 28184, 71093, 52807, 79722, 95503, 12005, 150973, 70545, 45224, 158371, 205838, 38127,
    286175, 49989, 1360, 293912, 150821, 52870, 300562, 80373, 300357, 28674, 206227, 1193, 1737,
    128705, 136445, 1754, 310457, 222775, 178768, 179361, 200935, 71192, 104845, 14803, 286947,
    151081, 82877, 294233, 104674, 209075, 108844, 235703, 116711, 127795, 228200, 200261, 16423,
    268325, 35629, 266751, 54918, 222655, 169662, 72185, 80784, 158306, 161846, 2591, 49154,
    198352, 46329, 71276, 187084, 400872, 178929, 294434, 28952, 197473, 97571, 169711, 29664,
    35350, 199877, 2220, 228186, 162056, 30908, 161929, 268314, 261202, 14056, 109723, 201683,
    95858, 136475, 243653, 71412, 72062, 153090, 13271, 140186, 228208, 124671, 123638, 12510,
    322589, 396478, 74345, 181312, 176106, 43150, 101977, 16536, 115070, 304727, 110139, 117657,
    163461, 41044, 175936, 310759, 16906, 113237, 126246, 197689, 159382, 105060, 96953, 144179,
    313024, 83769, 362131, 159532, 113435, 80966, 351569, 189659, 12676, 116665, 170700, 190005,
    39911, 254696, 226561, 272611, 223576, 197600, 208893, 2049, 316117, 236584, 4100, 54899,
    158615, 142233, 63747, 130056, 65352, 12590, 206614, 36392, 71503, 268576, 311146, 142327,
    117475, 131622, 73189, 357157, 362105, 50651, 178129, 29928, 268619, 131736, 181657, 304413,
    280105, 239864, 261992, 181664, 113162, 240583, 83313, 83356, 65394, 116487, 236661, 140750,
    335606, 170344, 5413, 55029, 164581, 101462, 222407, 143987, 84761, 109860, 206629, 360516,
    158744, 31302, 151729, 125940, 309119, 243946, 280505, 273184, 18027, 280431, 244342, 144158,
    167554, 335422, 312994, 212607, 151969, 218124, 190463, 137516, 47032, 229802, 152795, 17248,
    149968, 124776, 85834, 38535, 313051, 304997, 143655, 348152, 17640, 347870, 128964, 194347,
    152079, 249603, 74165, 136457, 68551, 321274, 13444, 84339, 267855, 12641, 45435, 197465,
    193976, 148765, 139077, 117958, 196511, 272607, 67351, 362086, 198221, 217677, 235482, 35365,
    125245, 272902, 262325, 278056, 223340, 40199, 14402, 152288, 311604, 143246, 97770, 179088,
    17904, 320175, 152424, 84648, 97883, 74431, 50175, 181376, 262372, 392785, 126217, 73667,
    185997, 206009, 285757, 239892, 365505, 84864, 3270, 249532, 181034, 43257, 15513, 55895,
    362172, 62343, 144132, 316568, 300667, 206062, 140912, 252901, 170499, 179582, 147515, 362176,
    266824, 55272, 3566, 181734, 143634, 105187, 16179, 72708, 229103, 262243, 147880, 17662,
    38555, 362207, 141061, 200759, 131536, 5122, 74100, 168951, 38568, 189946, 108110, 97201,
    309253, 74265, 117348, 84329, 46716, 193944, 130101, 149058, 111570, 170119, 199837, 127056]
private theorem eq14c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [209045, 308942, 167322, 72260, 180929, 139454, 226940, 130836, 31389, 17103, 311692, 201460,
    220566, 196250, 181790, 362217, 319552, 194381, 362230, 362261, 362304, 212921, 102404,
    414061, 113701, 362426, 292829, 331098, 305156, 317079, 362437, 293049, 362453, 432086,
    259807, 5922, 365618, 417827, 311731, 5996, 417736, 407028, 413432, 372451, 213358, 86643,
    429293, 234067, 274265, 56933, 244704, 6223, 19155, 404163, 376248, 234118, 64262, 425144,
    191112, 374731, 6370, 145564, 357521, 145666, 19506, 426785, 19594, 253849, 349014, 171873,
    114119, 424283, 311300, 316761, 118949, 74620, 229167, 364478, 323437, 403246, 194743, 227181,
    87815, 412039, 283296, 53201, 182876, 119024, 362828, 377348, 365112, 199310, 422201, 274902,
    248367, 352589, 288919, 426626, 251583, 254143, 258718, 343943, 427794, 362867, 387746, 88150,
    191727, 423880, 75198, 362927, 390599, 405936, 365373, 214420, 106265, 343973, 376484, 191863,
    154239, 362949, 415182, 110689, 401248, 355918, 311838, 397481, 405673, 376538, 111762,
    360621, 183263, 67821, 21285, 415828, 286317, 355065, 267437, 249839, 388540, 109084, 275240,
    323841, 7523, 281530, 416511, 378474, 335321, 415880, 253368, 263864, 346975, 283484, 281164,
    334277, 287088, 275270, 45667, 176389, 374952, 363007, 258863, 363030, 363049, 361500, 221304,
    275356, 359614, 231502, 178498, 363072, 356024, 379150, 430424, 275401, 427533, 361967,
    348211, 109095, 356194, 59104, 125042, 7968, 363141, 214969, 316461, 225039, 361504, 275826,
    407323, 296973, 278464, 249884, 33402, 8194, 363205, 431073, 22569, 374353, 427498, 385688,
    348267, 8376, 399838, 363221, 357048, 402836, 173464, 306849, 428267, 173536, 238027, 412199,
    363285, 363299, 366160, 99399, 168761, 192545, 332882, 186236, 283903, 22923, 215331, 120655,
    187964, 417960, 249149, 309989, 178639, 245874, 41908, 421194, 413667, 120782, 411898, 403499,
    431864, 76554, 59592, 165278, 421377, 289326, 289332, 110967, 120894, 238403, 280598, 23354,
    278550, 23370, 334039, 8940, 361365, 269255, 76911, 413804, 174061, 293383, 412616, 121096,
    430805, 162723, 347604, 385266, 270327, 163542, 336592, 44500, 366320, 9135, 47690, 312682,
    102822, 289555, 405163, 333070, 156082, 395612, 328738, 347659, 430215, 381441, 429164,
    392669, 417749, 163677, 271919, 409204, 328864, 160076, 393295, 281902, 321813, 301229, 77081,
    285211, 77145, 247562, 412811, 287158, 165946, 51802, 33786, 366438, 234604, 204284, 9754,
    91562, 68141, 216244, 91629, 363378, 44538, 77418, 156631, 174694, 363434, 387409, 225726,
    125075, 363456, 47846, 232682, 299815, 354361, 302433, 228831, 100184, 232702, 149704, 42155,
    363513, 235863, 363532, 174920, 363541, 282026, 252332, 425757, 301730, 321908, 363558,
    228886, 249474, 285309, 42306, 227602, 226014, 148436, 403869, 280675, 156925, 188062, 156949,
    156964, 342892, 409611, 148479, 366620, 92618, 405389, 265656, 291185, 301445, 308318, 254283,
    216955, 111162, 52257, 413716, 277354, 357090, 135246, 287409, 135299, 403970, 289813, 265830,
    397422, 25794, 346027, 93097, 346041, 335135, 414690, 363696, 280730, 150226, 135982, 175517,
    363743, 226366, 61469, 333650, 106894, 34287, 217348, 220044, 429937, 240365, 329946, 398262,
    26522, 333703, 93837, 26534, 363840, 205333, 281405, 157705, 217452]
private theorem eq14c450 : m14c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [9938]
private theorem eq15 : m14 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -1, -4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9938]
private theorem eq16 : m14 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [49215, 26591, 100630, 34341, 80, 48165, 48220, 26687, 34624, 157772, 145, 66932, 38815, 293773,
    161221, 108724, 260675, 69653, 94059, 279232, 303684, 38884, 27010, 157864, 128486, 27278,
    61577, 235253, 260702, 129713, 69809, 79157, 78955, 42931, 100748, 94009, 241176, 100675,
    169445, 79420, 716, 208685, 70148, 267950, 248594, 199456, 27785, 646, 104343, 175761, 10754,
    39247, 1080, 11635, 208714, 112058, 220766, 45837, 885, 210908, 42662, 285480, 150491, 169532,
    196038, 151048, 205630, 95295, 79747, 139885, 103503, 150730, 64894, 166005, 95004, 267663,
    66996, 44780, 35403, 261036, 43916, 129972, 11057, 108867, 299086, 185747, 34859, 205878,
    1330, 64386, 201006, 107991, 53939, 70583, 80539, 35071, 64788, 261016, 124580, 288045,
    199746, 226555, 70640, 124639, 81157, 28862, 206474, 199854, 108927, 101773, 35605, 229113,
    220819, 125751, 277875, 81615, 95610, 277974, 351067, 137175, 113208, 35733, 220185, 140936,
    14579, 69427, 14694, 178405, 268243, 80518, 123190, 61789, 80390, 70618, 48953, 284671, 44787,
    151411, 104859, 272746, 49692, 338076, 343385, 104921, 137003, 130449, 279894, 280083, 140358,
    147470, 195398, 103788, 167429, 159219, 221384, 228361, 97747, 212511, 178983, 188484, 229526,
    270211, 137302, 268200, 4580, 4756, 30168, 179560, 140465, 82718, 309049, 56079, 43291, 69087,
    281081, 85854, 40467, 40508, 30493, 18141, 105823, 62517, 44746, 70515, 44752, 177008, 250200,
    195663, 267963, 45474, 233618, 250267, 39958, 201659, 67162, 211878, 151476, 167343, 40116,
    38346, 110039, 43109, 243678, 12520, 80853, 38396, 228234, 168580, 317830, 83087, 158723,
    153147, 292513, 50703, 303262, 260291, 286261, 149964, 56405, 130999, 240725, 209270, 239733,
    200551, 153352, 331727, 132328, 85062, 18067, 198758, 178158, 147566, 36817, 363967, 84145,
    149368, 62536, 141019, 55544, 153059, 138872, 322683, 153627, 340532, 153072, 278263, 361302,
    118966, 224312, 379926, 127991, 74966, 334993, 346347, 32733, 183229, 256796, 316384, 172587,
    172708, 362982, 32948, 328030, 252117, 183531, 88898, 324008, 364005, 283669, 363181, 364022,
    8157, 183925, 330538, 177167, 382115, 76088, 369430, 299703, 366121, 306911, 235101, 283833,
    225273, 248777, 413276, 203411, 400269, 210320, 192769, 379737, 425305, 373128, 386332,
    203756, 111024, 405182, 121579, 77161, 329077, 350667, 77461, 216328, 361219, 285910, 232870,
    160334, 141610, 60914, 146649, 175118, 216918, 239007, 66171, 366890, 239111, 185484, 108232,
    412481, 425966, 324899, 162994, 396355, 363792, 138702, 175639, 354936, 157649]
private theorem eq17 : m14 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -1, -4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [111265, 93896, 20, 38769, 94191, 94168, 205415, 63164, 64039, 34484, 38843, 63058, 70087,
    45791, 10351, 39214, 37636, 37607, 37582, 258405, 44632, 27514, 94832, 48199, 45248, 107808,
    39381, 61723, 268106, 53964, 108753, 63209, 1940, 409986, 266927, 81196, 236414, 149950,
    239644, 201333, 143441, 56221, 105218, 50362, 55553, 74200, 433025, 110861, 220686, 162980,
    411204, 128460, 266291]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -1, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [111265, 205415, 38843, 94311, 34661, 220096, 63058, 26635, 37607, 94387, 37636, 63164, 94168,
    26794, 64039, 34763, 42635, 268020, 272129, 37582, 150381, 39214, 95079, 10351, 222025,
    208769, 108821, 94832, 44632, 27514, 150744, 11357, 279845, 270732, 80474, 45248, 104172,
    409986, 48199, 12116, 158003, 196101, 205701, 150909, 63313, 70625, 280342, 166028, 81192,
    381192, 335595, 53980, 12200, 268208, 52863, 39381, 43693, 28242, 268100, 63209, 364382,
    52959, 206369, 187088, 72036, 72116, 270101, 136510, 239644, 269684, 13405, 372231, 43124,
    36417, 193702, 268380, 316708, 111655, 374439, 43197, 326680, 125916, 201272, 206651, 159447,
    152555, 5546, 143441, 167574, 36660, 56221, 31887, 338187, 50362, 30626, 357495, 249981,
    274844, 269139, 278346, 41706, 269171, 432167, 275168, 410191, 21416, 108617, 188026, 366673,
    265929, 102979, 48086]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -3, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [93896, 20, 38769, 94191, 111819, 64039, 45791, 239546, 34588, 10206, 34484, 52568, 303800,
    70087, 26635, 43627, 114888, 63221, 37636, 478, 44632, 39214, 150258, 266411, 107110, 103340,
    317039, 160878, 94832, 42683, 48199, 158275, 378797, 158432, 71680, 226769, 144497, 30626,
    123174, 108753, 70913, 37885, 64908, 28275, 52828, 229436, 81192, 82919, 151527, 151554,
    149950, 381192, 83652, 365460, 63453, 105218, 270991, 30582, 50362, 417202, 220686, 370212,
    361195, 217091, 162980, 233401, 424762]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -1, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [111283, 9963, 38769, 63058, 220096, 34661, 26635, 48830, 94311, 280291, 26788, 26907, 42635,
    34484, 34588, 160692, 42683, 44632, 11751, 266411, 100917, 39496, 63221, 95079, 478, 205479,
    107110, 104172, 279845, 270732, 196101, 268100, 108789, 158432, 316708, 125916, 30626, 268208,
    158003, 158216, 158397, 39381, 142800, 280342, 11349, 62246, 304010, 101822, 151554, 381192,
    36417, 270145, 365436, 43197, 340083, 132037, 367380, 171184, 338187, 50362, 68488, 123174,
    95141, 28242, 210951, 158275, 71005, 222179, 220132, 52959, 206371, 125793, 200175, 209473,
    209108, 72036, 107366, 73048, 261115, 72116, 270101, 136510, 84439, 193702, 294529, 159353,
    326680, 201272, 206651, 262140, 83652, 365460, 167574, 108334, 38515, 105218, 31887, 101517,
    357495, 191900, 418402, 278346, 432167, 275168, 364617, 410191, 278488, 8169, 155119, 311900,
    332947, 289456, 379253, 307200, 343750, 370212, 9685, 361195, 279679, 375124, 426241, 33812,
    146681, 185413, 185429, 409411, 386413, 160544, 372400, 424762, 314870, 43520]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -3, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [26591, 26659, 93909, 100630, 45156, 26635, 80, 63058, 26687, 94311, 34661, 108740, 48830,
    108724, 38843, 220096, 241, 94059, 26788, 268020, 128488, 38884, 344, 157864, 160759, 103047,
    129713, 42931, 34418, 272129, 100748, 106976, 220088, 78947, 61577, 280291, 94326, 241176,
    69809, 38796, 79420, 42635, 205599, 243553, 330325, 136215, 150381, 199456, 39496, 94708,
    211530, 63221, 267950, 248594, 63970, 104343, 10754, 39247, 160692, 301781, 199613, 150643,
    103069, 196038, 142784, 222025, 270732, 127384, 64894, 280342, 166005, 95079, 79747, 139934,
    596, 885, 11357, 208714, 107908, 104312, 45248, 282338, 11751, 108789, 11635, 44632, 272083,
    299086, 66996, 1080, 250120, 279845, 103341, 139885, 64788, 39381, 11057, 35106, 63313, 1330,
    70640, 220132, 104172, 142826, 95004, 28059, 158003, 3698, 95141, 36001, 80390, 48953, 11513,
    104604, 79802, 177967, 43197, 70583, 53980, 68488, 35403, 80539, 43916, 196101, 43745, 268100,
    44752, 284671, 49940, 124639, 81157, 222825, 196461, 223308, 277883, 81615, 159353, 125916,
    132037, 3237, 105650, 178321, 29058, 14579, 69425, 18141, 178405, 12281, 268208, 261016,
    37881, 158275, 269919, 54022, 150934, 64386, 409986, 111363, 344033, 126980, 104859, 101318,
    228346, 253642, 163388, 261345, 101822, 101392, 169743, 164134, 104921, 13172, 38346, 151554,
    72116, 381192, 72128, 200337, 269684, 13405, 284824, 36417, 130639, 282513, 221384, 228361,
    83197, 83200, 346753, 65513, 137302, 248962, 272938, 161610, 201272, 84855, 137435, 170923,
    151865, 365460, 194284, 102212, 82718, 56427, 96967, 140936, 113408, 56079, 206732, 270610,
    126369, 137601, 67324, 85854, 51189, 4999, 30493, 338187, 50362, 153072, 357495, 160791,
    139352, 288035, 95372, 11054, 169216, 260208, 330339, 255861, 209011, 97401, 249519, 3843,
    195663, 304206, 206371, 373828, 111418, 233618, 56272, 209473, 325205, 280450, 206466, 209108,
    177041, 116333, 127785, 304010, 201132, 180828, 54474, 29770, 40116, 127000, 348667, 284721,
    12520, 270101, 272103, 211890, 273002, 195398, 193702, 177066, 340965, 170237, 278069, 73290,
    40821, 168617, 159205, 95610, 159217, 14417, 312968, 292513, 50703, 178279, 72384, 152342,
    35718, 316708, 43214, 286261, 4481, 73813, 56405, 206651, 84895, 159447, 5546, 240725, 4706,
    385076, 167533, 30168, 200551, 261687, 167574, 105759, 108334, 209654, 36668, 15616, 220185,
    143580, 166400, 43291, 15772, 144259, 56221, 294987, 36817, 38515, 31887, 62517, 62536, 55544,
    101517, 364112, 74082, 138872, 85573, 74579, 278263, 244363, 408436, 392695, 368350, 132969,
    320219, 98550, 86189, 267238, 251101, 410897, 413778, 111724, 280863, 249981, 51264, 374765,
    383124, 274844, 429874, 41629, 87934, 182964, 191900, 278346, 41706, 433054, 296561, 432167,
    275168, 108585, 231320, 245487, 154436, 335013, 345145, 358482, 108617, 183464, 183477,
    280572, 306659, 367019, 222143, 356765, 89446, 8169, 313930, 8327, 417996, 289456, 307200,
    220298, 373147, 367160, 289544, 197151, 349615, 90879, 210386, 41997, 349642, 276666, 281433,
    197449, 336840, 199173, 424236, 363417, 361219, 254235, 279679, 377448, 415536, 342533,
    377464, 401740, 426729, 185166, 426241, 188026, 141610, 25363, 373737, 398174, 25511, 175118,
    204665, 37353, 25669, 185403, 37364, 185413, 185429, 366890, 409411, 409527, 239135, 100260,
    185484, 280713, 412481, 425966, 162994, 396355, 175639, 371886, 142017, 43520, 357425, 157649]
private theorem eq22 : m14 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -3, -4) (1, 1, 0) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [111265, 49215, 27070, 27278, 161221, 43580, 48165, 48220, 303684, 147105, 63164, 34763, 94387,
    260675, 79157, 64039, 478, 272287, 255588, 285677, 39214, 208685, 157772, 287326, 208769,
    70625, 80474, 42662, 35308, 357150, 208276, 61676, 175761, 48199, 185747, 378301, 150143,
    34872, 150730, 261036, 69442, 52863, 129973, 39844, 43693, 136405, 28242, 27533, 44780,
    151048, 44787, 97515, 38046, 239644, 161959, 273386, 360493, 137417, 181482, 4756, 143441,
    15710, 178158, 303087, 361302, 379926, 334993, 323762, 362982, 32948, 328093, 283669, 385891,
    366673, 25633, 363655, 239111, 265929, 226374, 277802]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -5, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [48103, 69612, 49215, 108717, 27050, 129703, 260675, 63164, 39104, 272287, 37648, 26924, 104079,
    79157, 205479, 100731, 220766, 357150, 43580, 195235, 126938, 10299, 61676, 52737, 291473,
    185731, 164207, 258508, 69653, 100900, 38090, 150730, 69442, 52863, 11167, 129973, 39844,
    210951, 27533, 70625, 28028, 103345, 210984, 38328, 36328, 130019, 124963, 367318, 123682,
    242424, 35387, 217723, 96661, 124730, 189788, 360493, 137417, 117818, 14694, 159536, 184343,
    339508, 216498, 233419, 277802]
private theorem eq24 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, -7, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [111283, 38769, 48220, 43580, 43564, 27278, 69653, 63164, 78802, 34624, 293773, 478, 63090,
    303684, 708, 205479, 100679, 79300, 314921, 42662, 169532, 157772, 27010, 111296, 266411,
    80235, 70618, 291473, 205630, 52737, 150730, 357213, 199585, 242096, 100900, 261036, 158397,
    147423, 163897, 158432, 125793, 261161, 101858, 36328, 258508, 14975, 125751, 273022, 137175,
    365436, 273130, 290201, 325042, 51262, 129973, 61789, 199746, 44780, 44787, 101142, 189723,
    2561, 272746, 198196, 280113, 103345, 304243, 4076, 4087, 38328, 38046, 107366, 279894, 50564,
    261115, 140358, 29900, 96661, 84439, 151638, 327366, 97747, 5529, 84972, 179560, 140465,
    300696, 132314, 162329, 35754, 261719, 141019, 200702, 303087, 319550, 334993, 191933, 32948,
    210134, 328093, 366262, 373128, 184343, 77028, 264712, 370212, 216498, 302105, 185217, 60914,
    279227]
private theorem eq25 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -5, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [111283, 66865, 108717, 52540, 38769, 127251, 9997, 43580, 43564, 45743, 104079, 63090, 478,
    302157, 26924, 443, 39104, 94132, 34484, 100679, 169532, 242096, 27010, 123102, 27391, 291473,
    100731, 266411, 205479, 52737, 235406, 69442, 61789, 80235, 151220, 196415, 259178, 210951,
    1822, 63711, 158271, 70618, 357213, 164207, 258508, 137175, 290201, 117792, 322022, 117818,
    300696, 301846, 100900, 293944, 38090, 158397, 129973, 38111, 46123, 147423, 109986, 163897,
    158143, 267666, 44780, 29416, 270865, 158432, 72871, 2088, 176949, 210984, 4076, 247751,
    38328, 317615, 217687, 291599, 29900, 96661, 325783, 14445, 97747, 189788, 273130, 111585,
    15462, 206026, 4758, 84972, 45558, 132266, 321420, 132314, 273530, 83798, 261719, 363951,
    159536, 51262, 337908, 218546, 56860, 254028, 210102, 343728, 366262, 184343, 370212, 339508,
    307898, 302105, 329898, 247630, 185217, 382535, 377281]
private theorem eq26 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, -7, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [49215, 111293, 266317, 34349, 78799, 48222, 26635, 80, 43594, 241176, 107022, 150258, 78899,
    293773, 242096, 111819, 111507, 27278, 52568, 198428, 157843, 104078, 100808, 100796, 111546,
    161221, 38936, 94191, 64039, 43627, 10312, 49298, 42844, 27196, 79043, 94009, 69871, 64482,
    114841, 267986, 37627, 44611, 45171, 26788, 157866, 286012, 78993, 646, 148663, 330956,
    286883, 53618, 322206, 217477, 10819, 37767, 210783, 266411, 208685, 125567, 115601, 221355,
    115678, 364355, 112173, 70481, 199628, 109403, 314931, 107139, 53666, 108770, 317529, 361584,
    94695, 308860, 607, 115437, 107110, 80122, 217565, 80246, 70260, 211491, 298968, 298991,
    115565, 112156, 178762, 317043, 179057, 52830, 160878, 205568, 236357, 10898, 317039, 108753,
    28184, 80373, 64908, 268477, 35403, 46123, 70962, 108800, 70569, 1193, 158216, 158253, 28059,
    269894, 158232, 10937, 1523, 196124, 115748, 69445, 45240, 53997, 196006, 94621, 161529,
    205688, 205862, 66476, 123174, 12294, 1330, 35930, 291518, 206227, 64913, 226769, 261020,
    28275, 54034, 12863, 101763, 12963, 272476, 40034, 161882, 311511, 53003, 116339, 162056,
    103350, 200272, 128834, 217956, 136469, 266751, 329628, 13152, 236414, 142233, 103503, 64894,
    38119, 64935, 178082, 72852, 179358, 2003, 285692, 233618, 250267, 250276, 343926, 316672,
    67162, 82041, 178949, 72957, 82102, 158549, 293261, 291538, 65298, 294487, 16406, 71951,
    82316, 217677, 221368, 105340, 376124, 373566, 270083, 125733, 267037, 153090, 123638, 280093,
    243678, 169648, 101884, 12520, 72116, 67446, 130230, 209201, 151585, 50613, 286837, 39149,
    44780, 29298, 229436, 151399, 14748, 361619, 235528, 220777, 54853, 13780, 159033, 218212,
    402519, 321163, 355308, 4031, 217781, 160838, 293519, 104711, 314999, 304259, 72047, 137003,
    101858, 254497, 233698, 12467, 355360, 73060, 29865, 396478, 258523, 74431, 176147, 337607,
    177421, 83545, 315100, 144218, 177425, 138837, 341035, 56118, 310285, 218462, 62416, 164744,
    16016, 201437, 370699, 363967, 105218, 117309, 72708, 262247, 144497, 97178, 131446, 315573,
    35806, 38069, 227874, 247216, 138894, 117348, 67372, 348651, 362086, 198198, 197278, 30992,
    331084, 237097, 40777, 84435, 44877, 362109, 167124, 162137, 73299, 72315, 117569, 226888,
    82550, 365444, 162173, 159255, 147696, 343685, 304422, 83313, 406974, 105463, 16674, 50175,
    222952, 3128, 236690, 262372, 82629, 55029, 4278, 212042, 166295, 98016, 73692, 305032,
    188503, 130896, 326680, 313091, 125940, 140455, 84840, 15401, 252790, 181688, 117012, 50985,
    197671, 53121, 84888, 51010, 152541, 243958, 159426, 67046, 311637, 50192, 280512, 304847,
    162316, 364437, 212753, 218092, 131121, 364403, 334341, 212593, 313015, 83751, 62358, 167607,
    31607, 309215, 319352, 236930, 299976, 48658, 273568, 293521, 327322, 109055, 149323, 47104,
    294672, 144398, 112844, 334357, 294353, 84095, 56217, 97140, 193644, 30452, 152979, 270989,
    129367, 153019, 65782, 271424, 194056, 71789, 310751, 294503, 278058, 116820, 15018, 40787,
    109807, 131686, 226865, 72332, 117557, 151638, 159219, 143838, 130681, 327366, 178266, 311604,
    83161, 83175, 15107, 97770, 317116, 303276, 110133, 152327, 15173, 72384, 212326, 288301,
    45534, 123411, 335606, 152495, 379432, 339690, 118067, 175940, 66812, 294801, 285747, 50959,
    30041, 126246, 15408, 181473, 159380, 127126, 46981, 212577, 131016, 209266, 284892, 316568,
    189893, 29078, 255853, 85791, 321412, 344257, 304577, 197508, 229781, 362176, 83769, 85029,
    3526, 351669, 55272]
private theorem eq27c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [312926, 36728, 281063, 229989, 30312, 259413, 31660, 325191, 29168, 293681, 331703, 38480,
    236962, 149343, 335668, 69427, 63675, 124793, 374808, 397601, 364524, 129250, 254143, 254150,
    343943, 166501, 75111, 255370, 253231, 364550, 166889, 408917, 129543, 251664, 318254, 172479,
    166126, 428795, 253256, 364585, 354086, 271178, 428696, 251723, 326007, 38655, 187247, 315347,
    75317, 75331, 32733, 21086, 187567, 408142, 258809, 75485, 251779, 254606, 317161, 254396,
    251807, 364604, 254191, 365928, 251903, 380582, 390275, 416511, 296630, 385521, 364617,
    335321, 313776, 245487, 398503, 283534, 283550, 172747, 364656, 363007, 361280, 386204,
    275316, 21717, 364678, 255216, 364700, 69528, 379150, 259861, 332698, 58733, 125012, 415437,
    119763, 41793, 347106, 361756, 427442, 326076, 58835, 306622, 345315, 346473, 432123, 343543,
    229186, 345345, 398957, 183689, 119978, 214838, 328252, 59053, 354717, 109103, 210235, 75767,
    332764, 259913, 306780, 354477, 275826, 364332, 155059, 430192, 75984, 396187, 364773, 231874,
    425352, 198279, 283818, 22794, 22860, 276003, 311900, 248777, 326136, 320339, 314093, 215341,
    76428, 106549, 90256, 76464, 238172, 339772, 90282, 372048, 238222, 307059, 387900, 163515,
    364874, 245926, 90435, 245985, 173953, 173995, 76849, 280627, 203471, 336528, 336550, 241784,
    161716, 342310, 162723, 364899, 394907, 174184, 178883, 203732, 421819, 361831, 362019,
    350626, 297429, 358807, 68059, 367187, 49049, 91097, 361094, 51775, 174345, 307477, 364934,
    121254, 362045, 324424, 193110, 418050, 184810, 60426, 99795, 197239, 331445, 9491, 267559,
    412811, 121567, 287154, 364950, 361907, 199156, 394033, 196395, 47807, 372106, 384216, 168824,
    168145, 189431, 430542, 225731, 421230, 216381, 329139, 383239, 408392, 234631, 125075,
    396277, 290583, 342518, 301267, 330668, 299814, 246565, 398417, 279973, 149695, 299828,
    280647, 400299, 329198, 229227, 121980, 375144, 392506, 399395, 216582, 228856, 252332,
    216654, 372125, 308019, 394261, 176616, 146434, 125096, 388207, 371048, 226010, 146472, 78184,
    122085, 406913, 25218, 342805, 269435, 146568, 421876, 279793, 317265, 333420, 345940, 37352,
    25671, 185425, 165692, 426880, 370483, 234855, 265897, 135435, 384447, 217091, 431740, 135539,
    62969, 321681, 135638, 277505, 370563, 26053, 331574, 252656, 350219, 208443, 93425, 337369,
    248174, 308719, 127230, 411800, 333642, 233424, 100511, 363792, 314805, 333672, 401944,
    391163, 324967, 407568, 308771, 26477, 424760, 168309, 93837, 384528, 138714, 239529]
private theorem eq27c450 : m27c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1,
  0) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1, 0)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [26591, 63058, 52559, 38769, 100630, 48165, 10048, 34484, 10274, 260688, 196415, 64655, 125484,
    69827, 42935, 205599, 536, 27010, 129137, 279232, 311015, 49289, 49318, 44632, 34588, 487,
    272001, 310422, 38815, 70211, 112122, 27316, 161796, 208112, 10351, 68252, 27514, 11235,
    303800, 109208, 270739, 186665, 743, 361420, 107169, 189231, 163738, 220766, 39457, 64471,
    27785, 27306, 175761, 402487, 331610, 124526, 35155, 259568, 163714, 39599, 79871, 409794,
    70236, 70255, 317001, 100869, 79693, 125217, 115444, 70515, 293026, 114892, 10754, 100984,
    49864, 35904, 1572, 96110, 68502, 129958, 79722, 101202, 35103, 158088, 151071, 80390, 208822,
    95564, 150673, 13718, 53964, 1630, 158908, 28367, 150886, 62101, 108877, 169586, 158275,
    36019, 199730, 101644, 160883, 30816, 158306, 71626, 313161, 197407, 39730, 161897, 129169,
    268325, 211721, 54890, 268561, 17778, 149948, 38392, 143590, 199982, 85499, 199717, 70883,
    294005, 12177, 261036, 64788, 1296, 70876, 29290, 35260, 293878, 140322, 72788, 52900, 178066,
    29508, 280991, 193656, 178830, 68588, 288106, 330282, 222616, 127428, 211090, 63347, 55635,
    101359, 187685, 222854, 136677, 29818, 400900, 82444, 250415, 261115, 128677, 206609, 291016,
    261956, 97747, 360516, 158744, 170878, 143417, 268414, 35733, 334851, 36719, 360537, 123799,
    140496, 294930, 132457, 84006, 331417, 288264, 244165, 281081, 218159, 186722, 144495, 30664,
    39381, 136445, 52877, 112311, 299082, 112289, 95661, 48953, 54022, 28141, 205878, 252827,
    326663, 206350, 45474, 180355, 176867, 39958, 331657, 151081, 300400, 255525, 178929, 107317,
    249728, 197473, 303147, 164447, 228186, 151201, 82262, 304060, 158629, 169755, 243802, 209196,
    239654, 284819, 286677, 303245, 142327, 105381, 143178, 164503, 270143, 16508, 340982, 153167,
    181657, 29946, 137128, 166846, 127286, 280097, 294549, 102028, 294326, 300459, 31221, 226904,
    72371, 65495, 107222, 144063, 180727, 288215, 125994, 159360, 73806, 370708, 56405, 408616,
    55155, 83641, 15541, 218061, 137442, 46507, 200547, 3349, 4851, 65649, 63453, 181101, 170512,
    132328, 15658, 167585, 18067, 144248, 117112, 55310, 96022, 65685, 131227, 312161, 175825,
    97009, 178211, 29156, 45578, 54689, 175984, 206760, 62436, 397864, 84020, 140990, 210811,
    299992, 65268, 325301, 209387, 137570, 131349, 65755, 3552, 98341, 29184, 29210, 30493, 18141,
    103843, 194334, 54720, 218484, 137664, 56247, 309830, 325991, 275112, 433068, 417915, 313701,
    88477, 21349, 283498, 423252, 210157, 422650, 366009, 89056, 326783, 231589, 119891, 341901,
    293019, 198014, 361789, 376664, 363194, 197031, 328394, 328406, 155166, 220691, 306849,
    155299, 283833, 324236, 306928, 402881, 382265, 413559, 184278, 121071, 247517, 413586,
    361804, 163542, 184420, 249949, 174270, 184536, 365182, 370212, 203881, 187474, 102857,
    398139, 207715, 373807, 225503, 400221, 42008, 9524, 193274, 361573, 234604, 287660, 307820,
    385842, 350692, 121839, 77693, 425362, 121884, 307962, 382823, 77800, 240552, 413716, 364343,
    185422, 108232, 392017, 359239, 260059, 428983, 308570, 240692, 25964, 373407, 405250, 42471,
    204901, 330778, 404801, 125111, 108700, 308753, 111258, 407557, 239465, 351524]
private theorem eq28 : m27 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [20, 93896, 58, 45167, 65, 69653, 260710, 157745, 157782, 26811, 252743, 48199, 269596, 34700,
    383, 139296, 52612, 34920, 150591, 64106, 260969, 45791, 211432, 208511, 103027, 39214, 79343,
    220133, 34624, 61757, 150744, 150823, 123190, 300569, 71838, 359978, 171120, 338199, 34409,
    48230, 281606, 43893, 104535, 43906, 112284, 266589, 11989, 147422, 158114, 199746, 163896,
    129914, 320048, 95724, 314990, 400872, 127793, 294079, 139422, 244337, 131068, 385186, 309149,
    343441, 102273, 261821, 291631, 244158, 69256, 58905, 220956, 318777, 400283, 420145, 329110,
    252633, 176769, 407522, 379394]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20, 93896, 45167, 69653, 157745, 233538, 235253, 37636, 34920, 139296, 48199, 150591, 64106,
    45791, 39214, 80539, 260969, 64156, 64169, 157772, 34624, 95004, 220133, 281606, 150823,
    123190, 111858, 320048, 359978, 30898, 71412, 40116, 34409, 239546, 112284, 150746, 161509,
    158114, 199746, 80235, 129914, 28862, 400872, 96398, 378812, 143084, 67193, 38346, 130449,
    208256, 242343, 162366, 343441, 291631, 244158, 171120, 5075, 17668, 332639, 58905, 258926,
    361504, 75939, 289577, 318777, 370265, 297613, 276759, 317013, 60625, 329110, 387467, 330725,
    252633, 388155, 407522, 398250]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20, 93896, 58, 45167, 65, 93972, 69653, 157745, 66320, 26811, 37534, 63599, 34521, 269596,
    52612, 243497, 103027, 108724, 139296, 64106, 260969, 208511, 69688, 45791, 64156, 303053,
    11000, 79343, 95004, 150591, 220133, 53731, 34624, 312787, 281606, 61757, 1473, 1455, 80235,
    14978, 34409, 281592, 408045, 104535, 150823, 158114, 115939, 63209, 320048, 314990, 304026,
    73019, 294079, 222876, 139422, 142156, 105135, 411342, 385186, 162366, 369551, 102273, 244158,
    97062, 152972, 332639, 358551, 220956, 8124, 204062, 400283, 66151, 141827, 379394]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 7, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [58, 93972, 69688, 37534, 189, 26811, 103027, 243497, 34521, 52612, 34624, 71005, 236171,
    157772, 108724, 150275, 11751, 64106, 239546, 303827, 95004, 300569, 150591, 101051, 27215,
    64156, 64612, 11000, 70505, 270373, 128486, 45791, 61757, 161509, 199746, 1779, 35674, 312787,
    281606, 1473, 1415, 29265, 80235, 284671, 314990, 201006, 199854, 359978, 201160, 73019,
    72218, 186406, 73790, 53939, 43916, 1118, 35972, 1455, 115911, 222179, 28862, 2970, 130449,
    222876, 149167, 139422, 233717, 103788, 170279, 97732, 270145, 205999, 83607, 65610, 105135,
    85062, 162366, 144285, 343441, 102273, 179119, 309236, 288247, 97062, 97074, 137618, 158845,
    152972, 17668, 340689, 108585, 283607, 332639, 220956, 311868, 319816, 8830, 345464, 77028,
    289577, 90962, 400283, 370265, 297613, 285215, 232496, 216348, 279679, 100121, 284278, 66151,
    289859, 157283, 388155, 141827]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 5, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [26591, 38769, 100630, 157772, 48165, 10062, 235253, 34484, 189, 10206, 42545, 233538, 239546,
    64655, 34546, 42935, 175724, 103047, 69688, 27010, 49318, 160723, 34624, 27215, 38815, 34588,
    270373, 78955, 150275, 64156, 298923, 79058, 27514, 100675, 94602, 270739, 104343, 10562,
    108724, 61577, 62101, 27785, 308872, 64612, 331610, 68295, 94346, 39300, 11751, 236171,
    409794, 124526, 37713, 285480, 220766, 199456, 80539, 71005, 28149, 12115, 294021, 79722,
    70515, 61789, 95004, 49864, 44746, 139352, 29265, 150886, 35260, 199730, 12137, 43916, 136940,
    150821, 81860, 13718, 211694, 199854, 38350, 53939, 64758, 70913, 268243, 42651, 70876,
    158088, 129951, 199746, 158275, 284671, 12161, 222179, 209473, 249728, 211540, 197407, 39730,
    359978, 116711, 30898, 4078, 67193, 151527, 130449, 17778, 149950, 125751, 30168, 132443,
    132459, 199982, 137664, 12177, 261036, 101202, 161509, 1110, 136405, 35972, 151071, 288045,
    12005, 80235, 80390, 299082, 48953, 124639, 280991, 258437, 250622, 195663, 178830, 46329,
    35516, 344099, 201006, 107989, 39958, 272746, 211090, 108927, 316119, 101359, 161897, 378812,
    339634, 196528, 71412, 201179, 43109, 140186, 261115, 322589, 38392, 159360, 143417, 132101,
    83652, 162366, 144285, 361432, 105789, 54689, 273613, 105807, 3552, 84112, 85499, 312929,
    169586, 95661, 44787, 266495, 158432, 178782, 250200, 36217, 13621, 266733, 206350, 288106,
    45474, 151081, 223576, 164007, 107317, 96398, 201659, 72006, 158615, 304060, 169755, 279894,
    243802, 14263, 72218, 268595, 143772, 195398, 103788, 143178, 371600, 270139, 320693, 340982,
    162157, 167149, 299528, 294529, 153147, 181657, 280105, 97732, 102028, 97747, 304727, 137175,
    212511, 270145, 178983, 205999, 117760, 158744, 343708, 149964, 65538, 151768, 83607, 56405,
    201311, 367301, 65610, 35733, 177940, 105700, 200547, 3349, 304513, 63453, 82718, 107543,
    235555, 85062, 261439, 18067, 15883, 362003, 343441, 17345, 212649, 152885, 178211, 45578,
    175984, 206760, 62436, 244144, 179119, 309242, 209387, 137570, 281081, 55508, 29210, 302553,
    171120, 17668, 62018, 376519, 275112, 412862, 408555, 183229, 21287, 172587, 286307, 283498,
    210102, 207359, 360650, 21776, 88877, 417202, 422650, 231556, 89056, 413232, 365136, 388571,
    126746, 214893, 44495, 120040, 311868, 328406, 237889, 186202, 283833, 319816, 188964, 353136,
    414447, 366233, 379737, 289577, 370212, 91002, 423793, 398514, 370265, 297613, 406555, 342499,
    397295, 317013, 297733, 234604, 270349, 24592, 279679, 269367, 138228, 77657, 350692, 51916,
    121884, 382823, 423441, 284278, 413718, 185484, 108232, 425966, 122509, 405250, 122636,
    405640, 204901, 282076, 243116, 226289, 343145, 162980, 371356, 337090, 217403, 205272,
    239508, 302993]
private theorem eq33 : m27 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [93896, 20, 63058, 37636, 26687, 69653, 260688, 536, 101051, 208642, 125484, 68252, 69809, 478,
    311015, 10351, 112122, 303800, 279232, 178040, 487, 34920, 208112, 158166, 35155, 114892,
    129137, 277820, 44632, 150746, 293026, 163714, 70211, 205533, 96110, 39844, 150673, 70236,
    34475, 45791, 109208, 129972, 28367, 123190, 158114, 222616, 28862, 129169, 40116, 127000,
    250415, 35674, 136508, 30664, 53964, 294005, 64169, 136445, 11975, 108867, 293878, 95564,
    28141, 205878, 158306, 326663, 68588, 331657, 2202, 164447, 151192, 136677, 261381, 175899,
    268561, 222655, 239654, 181101, 179573, 14579, 117095, 312161, 97009, 84006, 140990, 244165,
    30493, 103843, 132781, 56247, 359614, 293019, 192406, 376664, 220686, 363194, 197031, 225503,
    276759, 52257, 364343, 280730, 25964, 252633, 404801, 37431, 125111, 162994]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [26687, 37636, 69653, 142039, 125484, 145, 69809, 260702, 43788, 208642, 279232, 478, 44632,
    147208, 100748, 303800, 158166, 166231, 280761, 80268, 303684, 39191, 402510, 188151, 114888,
    39599, 69928, 34920, 277820, 42683, 169445, 303811, 272393, 150746, 108867, 115639, 49527,
    46022, 270386, 10754, 104434, 1080, 287974, 128486, 45791, 205533, 123190, 193872, 272422,
    63308, 163714, 62246, 35674, 124776, 34475, 157985, 35071, 136445, 129972, 1417, 28367,
    101644, 53772, 139885, 206324, 228346, 71680, 280113, 40116, 222655, 136510, 284863, 4580,
    123797, 123828, 294005, 64169, 52807, 11975, 168465, 111858, 286175, 196038, 158977, 299356,
    330282, 71276, 28862, 200175, 116333, 151192, 228186, 163628, 175899, 63747, 73189, 277974,
    131738, 351067, 50703, 17932, 188484, 137302, 267881, 309098, 66585, 5515, 268421, 273184,
    206062, 96967, 159519, 14579, 117095, 109934, 97009, 62451, 140520, 322669, 170572, 30493,
    18141, 200759, 194347, 110710, 183263, 253658, 433075, 359614, 183531, 296728, 365264, 292351,
    59104, 125040, 192406, 225039, 394769, 220686, 75972, 197031, 155166, 363279, 89892, 422338,
    420126, 360996, 342418, 276759, 216414, 52257, 280730, 404801, 157445, 175517, 162994, 236112]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [267828, 63058, 93972, 142039, 34521, 260702, 125484, 52612, 243497, 49287, 101051, 536, 409,
    68252, 66905, 123075, 27110, 178040, 310422, 39457, 311015, 94439, 39599, 107169, 487, 186665,
    114888, 129137, 39191, 80268, 259568, 270386, 279232, 281606, 11000, 28141, 188151, 128486,
    115444, 150746, 29290, 72788, 35155, 280113, 205599, 312787, 96110, 39844, 1417, 35103, 70505,
    63308, 163714, 160883, 116230, 228346, 63347, 129169, 35674, 140496, 271582, 424251, 123828,
    61757, 129958, 35904, 61698, 136445, 95130, 266635, 299117, 28367, 140326, 115911, 28545,
    36019, 95564, 54022, 101644, 205878, 29508, 158985, 68588, 330282, 222616, 116333, 236546,
    228186, 151201, 2970, 163628, 73019, 139422, 128677, 239654, 291016, 164503, 140381, 46898,
    131706, 31221, 288215, 31408, 408616, 309098, 268414, 312981, 152842, 96044, 312161, 175825,
    97009, 294930, 84006, 84020, 140990, 210803, 244165, 433068, 313701, 345082, 332639, 155166,
    341926, 155299, 184278, 184536, 90962, 33639, 225503, 185047, 425362, 364343, 185422, 289859,
    25964, 42471, 141827, 248177]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 3, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [267828, 9997, 26687, 34521, 142039, 43788, 101051, 94118, 243497, 536, 69809, 208642, 68252,
    478, 311015, 123075, 27110, 64527, 100748, 27359, 112126, 280761, 243130, 66905, 80268,
    302311, 205533, 69928, 39191, 303811, 115444, 402510, 68488, 188151, 259568, 46022, 136353,
    270386, 62246, 34475, 11000, 11523, 94205, 61698, 136445, 129972, 35103, 70505, 63308, 163714,
    116230, 228346, 280113, 63347, 127000, 13375, 284859, 62394, 161493, 294005, 129958, 268226,
    150707, 70942, 35904, 52807, 158397, 37885, 1417, 266635, 299117, 28367, 147423, 115911,
    54022, 111858, 205878, 151412, 211769, 237058, 116333, 2170, 163628, 243653, 167343, 40116,
    217687, 250415, 261296, 139422, 229660, 311146, 73210, 164503, 131674, 277974, 239892, 230042,
    125983, 288215, 270400, 309098, 66585, 96967, 159519, 14579, 96044, 179940, 205790, 62451,
    84006, 346345, 253658, 45667, 58602, 183531, 343520, 413231, 406120, 366160, 168002, 369224,
    360996, 177196, 216414, 141431, 366563, 395990, 52402, 208609, 135711, 141827, 248177]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 1, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [26591, 267828, 58, 63058, 93972, 100630, 37534, 48165, 10048, 52612, 208511, 64655, 189, 94156,
    34521, 69688, 243497, 272001, 38815, 49318, 101051, 205599, 536, 27293, 27316, 311015, 49287,
    161481, 48830, 161796, 69827, 68252, 27306, 487, 129137, 123075, 94602, 52681, 147203, 39457,
    160723, 239546, 64612, 64106, 312787, 39599, 11606, 186665, 317001, 259568, 64471, 107169,
    281592, 331610, 168425, 163738, 27724, 34987, 311060, 300300, 115444, 11000, 35103, 35155,
    281606, 70515, 1779, 71005, 150591, 100984, 95004, 150886, 300569, 80235, 28599, 163714,
    61698, 1473, 96110, 1118, 62101, 284671, 36019, 179383, 69462, 107317, 206474, 185777, 229330,
    304026, 250415, 38392, 206609, 199717, 49864, 129958, 35904, 1494, 209420, 136936, 70876,
    1437, 299117, 151057, 70505, 70835, 28108, 288035, 72788, 95564, 11523, 199730, 250055, 71626,
    13718, 330282, 314990, 126063, 39958, 211090, 199854, 161897, 151331, 287793, 163628, 211721,
    158615, 286876, 272660, 222876, 175907, 17778, 261115, 209196, 139422, 128677, 200373, 130639,
    96734, 186406, 153167, 85642, 73790, 83607, 143417, 152572, 201368, 162366, 69087, 309216,
    140496, 132459, 288264, 199982, 244165, 70887, 61757, 12177, 12115, 107065, 64788, 300357,
    44746, 136445, 294039, 1304, 68502, 1455, 158908, 158114, 112311, 169586, 299082, 95661,
    293878, 140326, 44752, 48953, 54022, 52900, 101644, 111858, 205878, 29508, 280991, 250622,
    97480, 81157, 124650, 228088, 28614, 123576, 104859, 222616, 180607, 127428, 50455, 331657,
    300400, 255525, 197473, 55635, 73006, 66490, 73019, 294065, 14137, 304060, 169755, 116000,
    279894, 223308, 36339, 284721, 316692, 14975, 126093, 233717, 291016, 293483, 140381, 280811,
    223351, 270139, 31178, 261928, 340982, 130642, 294529, 212234, 261956, 280097, 85626, 97732,
    31221, 317666, 152352, 65495, 107222, 149964, 288215, 125994, 267885, 370708, 130989, 408616,
    65610, 268414, 15526, 15541, 137442, 38446, 200547, 105135, 102212, 236280, 132140, 152632,
    385187, 4851, 65663, 152842, 62380, 241408, 178158, 369551, 190503, 312161, 97009, 212668,
    271582, 343466, 102273, 325069, 45578, 416302, 84006, 84020, 179115, 140990, 210811, 65268,
    309236, 288247, 331417, 97062, 97074, 335002, 183229, 340689, 88477, 345076, 380632, 380651,
    327978, 283605, 332639, 58754, 220956, 306849, 155299, 319816, 413559, 192785, 307178, 345464,
    413586, 77028, 337556, 184420, 316660, 328767, 316964, 384050, 178697, 102857, 204062, 398139,
    370265, 373807, 225503, 347704, 385842, 216348, 219596, 185047, 138228, 257759, 24740, 232668,
    100121, 425362, 121884, 307962, 259135, 240544, 66151, 185422, 62867, 373324, 289859, 363678,
    157283, 260059, 100330, 25964, 337033, 126872, 204901, 204978, 141827]
private theorem eq38 : m27 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [52559, 38769, 266343, 260688, 27010, 66320, 100700, 10274, 34679, 34588, 109208, 279240,
    402487, 300224, 78819, 11235, 409794, 320048, 180274, 114892, 53731, 268325, 196415, 79693,
    150744, 124526, 117400, 142156, 14978, 179939, 10376, 53833, 52856, 1415, 150773, 158088,
    1630, 28367, 129951, 300286, 52877, 115939, 28141, 101320, 151081, 211540, 101359, 39730,
    2873, 82262, 136677, 168537, 29818, 400900, 82444, 149950, 308996, 152272, 170279, 17864,
    97747, 31246, 84831, 411342, 3349, 55981, 63453, 164364, 144248, 175825, 35763, 325301,
    137570, 332448, 21349, 424650, 184278, 365182, 370212, 42008, 134146]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 7, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [9987, 10206, 38769, 157772, 27010, 260688, 34484, 266343, 10274, 27110, 39300, 34588, 109208,
    236171, 279232, 270373, 270739, 39191, 11235, 409794, 150275, 79058, 11751, 114888, 178040,
    39844, 101359, 97747, 31822, 43916, 158397, 158088, 1630, 28367, 115939, 80390, 158275,
    150609, 28141, 222179, 13665, 201006, 151081, 211540, 39730, 196528, 136677, 168537, 130449,
    29818, 400900, 149167, 149950, 308996, 17864, 31246, 117760, 309098, 35733, 3349, 63453,
    164364, 144285, 175825, 178211, 35763, 325301, 137570, 283833, 184278, 365182, 370212, 297613,
    269367, 77657, 276920, 284278, 388155, 405640]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 5, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [9987, 52559, 78913, 34409, 266343, 94212, 34446, 61612, 66320, 100700, 27110, 34679, 293635,
    187503, 279232, 49238, 300224, 39349, 235397, 217495, 150511, 46017, 78819, 34927, 11235,
    317560, 150773, 150850, 129951, 101320, 29008, 103725, 14978, 304289, 167390, 164333, 10376,
    70663, 260923, 52856, 1415, 34883, 11989, 158088, 28367, 115939, 150609, 326663, 117400,
    201006, 104887, 101793, 101359, 39730, 236611, 136677, 272841, 400900, 149167, 12540, 308996,
    97747, 31246, 309098, 294876, 175825, 35763, 294692, 325301, 31822, 137570, 21349, 318387,
    316827, 328501, 360920, 184278, 365182, 134089, 134146, 225761, 260025, 188107]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 7, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [43536, 9987, 10206, 38769, 157772, 78913, 64527, 266343, 94212, 27010, 94118, 66334, 301758,
    34679, 34446, 293635, 39300, 10792, 34484, 100700, 61612, 39191, 139865, 128488, 243130,
    27785, 217495, 236171, 78819, 34588, 34927, 11235, 39349, 27110, 79058, 150850, 304293, 31822,
    260923, 158397, 266635, 158088, 129951, 12005, 158111, 158275, 150609, 222179, 201006, 211540,
    116333, 168537, 272841, 29008, 400900, 149167, 308996, 46898, 316134, 236812, 31246, 84831,
    309098, 164333, 294876, 144285, 361432, 261826, 325301, 317729, 316827, 328501, 297613,
    134089, 134146, 269367, 77657, 225761, 388155, 405640]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 5, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [267828, 114812, 93972, 157772, 38769, 100630, 37534, 101051, 34484, 34521, 66905, 103047,
    10062, 189, 298923, 243497, 69688, 311015, 49318, 10206, 27010, 142039, 233538, 94118, 160723,
    34588, 45214, 78955, 239546, 536, 49287, 68252, 94439, 487, 79058, 409, 34624, 123075, 312787,
    128488, 27110, 243130, 129137, 27293, 100748, 272298, 64612, 70299, 409794, 27785, 187423,
    186665, 80268, 242135, 258423, 402510, 236171, 115690, 64527, 39191, 293980, 69379, 48830,
    64471, 39300, 11000, 68486, 11751, 294005, 260923, 294021, 1214, 222179, 49473, 115444, 35972,
    28371, 71005, 259568, 12139, 61698, 35103, 136405, 129951, 147423, 158291, 211769, 13718,
    53939, 95004, 261036, 158397, 37885, 1417, 299117, 70505, 288045, 151006, 169586, 168479,
    63308, 11523, 52900, 111858, 258437, 160883, 116230, 280113, 360427, 316117, 243653, 161493,
    12115, 150707, 35912, 44746, 1490, 139352, 95130, 161509, 1118, 34883, 266635, 150821, 12005,
    158275, 1779, 44752, 48945, 284671, 199740, 11101, 266495, 163714, 158432, 280991, 123325,
    178830, 81860, 222616, 180607, 272746, 63347, 161897, 2896, 163628, 211721, 152164, 261115,
    139422, 85642, 284859, 419467, 96839, 96849, 65456, 50919, 73790, 143417, 294629, 167552,
    152842, 144285, 15854, 143590, 325744, 181528, 15883, 140496, 271582, 84006, 210803, 288247,
    293944, 61757, 368546, 11678, 42651, 70797, 136936, 1304, 151057, 158908, 80235, 115911,
    150609, 54022, 205878, 177008, 158985, 97480, 13621, 151412, 28614, 71680, 72873, 201006,
    193691, 50455, 107317, 322228, 116333, 196528, 71412, 72006, 167343, 304278, 158615, 303637,
    96544, 279894, 111428, 250415, 322589, 233717, 195398, 73210, 304310, 346744, 291016, 164503,
    159196, 229876, 46898, 16527, 294529, 193725, 131706, 85626, 97732, 304735, 31221, 270145,
    55759, 83369, 388290, 123756, 44260, 194181, 65443, 65131, 185971, 96891, 288195, 143380,
    84675, 222941, 65139, 179496, 113177, 50844, 16750, 317791, 67492, 195889, 68719, 48648,
    117760, 270210, 310489, 230046, 125983, 288215, 367301, 408616, 309098, 163232, 137442,
    200547, 236280, 3349, 304513, 312981, 235555, 170512, 159519, 14579, 162366, 117112, 309216,
    369551, 96044, 190503, 31681, 361432, 325069, 304938, 153467, 416302, 179119, 179616, 97074,
    317729, 372829, 214293, 376465, 164910, 256730, 318217, 358358, 75218, 365369, 289063, 179259,
    355041, 75454, 7320, 88457, 43431, 256821, 210102, 380632, 224812, 334004, 343520, 58754,
    323931, 406740, 413231, 231714, 237889, 186202, 319816, 366233, 343750, 177196, 370212, 91002,
    300043, 393307, 204062, 33639, 423793, 340292, 370265, 406555, 234615, 216348, 270349, 77573,
    279679, 269367, 185047, 138228, 77657, 24704, 232668, 92212, 420207, 325434, 382426, 45099,
    176671, 358948, 175175, 413718, 277355, 316895, 395990, 432441, 289859, 363678, 374548,
    122509, 249446, 308620, 61231, 204735, 122636, 405640, 374635, 329427, 204901, 204978, 141827,
    243116, 343145]
private theorem eq43 : m27 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 1, -4) (1, 1, 0) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [26591, 63058, 9987, 66334, 78913, 38815, 48165, 52612, 64655, 39457, 100675, 270739, 52681,
    27215, 94602, 270373, 150275, 104343, 147203, 34987, 107169, 268226, 43916, 10960, 39599,
    294039, 150886, 10987, 39349, 281606, 49864, 1473, 158088, 129917, 35155, 250622, 314990,
    287793, 17778, 128677, 84988, 129958, 96110, 136445, 39844, 70876, 28367, 70515, 62101,
    199746, 158111, 140326, 101644, 178782, 228088, 107989, 39958, 197407, 101359, 39730, 272808,
    294065, 268595, 103788, 371600, 270139, 340982, 277974, 102028, 97747, 343708, 267885, 35733,
    152632, 63453, 85062, 18067, 312161, 294934, 45578, 175984, 132459, 84020, 140990, 325301,
    137570, 376519, 183229, 345082, 283498, 291863, 332639, 89056, 220956, 328767, 316964, 284278,
    364343, 185422, 62867, 157283, 25964, 384498]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 3, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [26591, 43536, 69650, 260654, 9997, 66334, 9963, 64655, 69809, 34546, 478, 270373, 100675,
    280761, 38884, 79169, 27359, 10960, 270386, 52703, 104343, 49864, 268208, 94205, 43916,
    281606, 268226, 294039, 158088, 196101, 61789, 63214, 129917, 201179, 84988, 144179, 129958,
    52807, 70876, 28367, 70515, 62101, 163897, 188384, 12161, 286175, 152131, 226570, 223552,
    107989, 269612, 206512, 36352, 311146, 268595, 212478, 103788, 371600, 270139, 340982, 316134,
    277974, 187778, 102028, 97747, 343708, 66585, 240725, 131067, 152632, 190421, 85062, 326699,
    294934, 175984, 132459, 205790, 309242, 376519, 412862, 183229, 283498, 45667, 99329, 366160,
    216414, 276971, 426255, 308351, 421003, 52402, 208609, 308652, 277585, 135808, 303613, 226289]
private theorem eq45 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 1, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [43536, 69650, 63058, 78869, 260654, 9987, 94212, 266343, 103018, 66334, 301758, 52612, 64655,
    161796, 61612, 303843, 268002, 34679, 27316, 300224, 139865, 150886, 34927, 109477, 240708,
    147203, 94602, 217495, 34987, 39457, 79169, 10692, 175789, 39349, 304293, 10920, 28108, 63214,
    150591, 39599, 123126, 314990, 49864, 195829, 294039, 158088, 150850, 62101, 158271, 140326,
    35155, 107908, 170480, 293751, 128631, 1473, 96110, 70515, 61789, 158111, 95661, 129917,
    250622, 228088, 179383, 186359, 39958, 294065, 209196, 270139, 340982, 316134, 277974, 262343,
    236812, 31246, 102066, 127296, 237128, 97889, 83446, 226674, 83464, 4180, 17954, 236841,
    107222, 152572, 84988, 152632, 143515, 132459, 261826, 140990, 306243, 119352, 253283, 183229,
    380651, 332639, 220956, 316660, 328767, 316964, 134089, 225761, 308064, 403117, 185422,
    308652]
private theorem eq46 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 3, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [26591, 43536, 69650, 260654, 9997, 66334, 103018, 9963, 94212, 301758, 107768, 69707, 61612,
    100675, 27316, 478, 303843, 48501, 160759, 38884, 300224, 34987, 161796, 147203, 53554, 52703,
    64562, 268208, 79169, 27359, 104343, 10960, 35155, 39349, 304293, 10920, 268226, 71509,
    193501, 294039, 158271, 63214, 270386, 269612, 84988, 299069, 52807, 43916, 1473, 96110,
    95141, 158111, 140326, 163897, 12161, 39886, 228088, 71647, 303948, 13090, 329645, 143060,
    304044, 206512, 46098, 311146, 212478, 316134, 277974, 235011, 187778, 236812, 97747, 31246,
    30069, 66585, 152632, 98125, 294883, 15816, 83974, 261826, 172619, 99329, 366160, 366389,
    307898, 403694, 225761, 77883, 356568, 34132, 374515, 308652, 135822]
private theorem eq47 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 1, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [26591, 111283, 38769, 26635, 63090, 34624, 48830, 160723, 111507, 34661, 111544, 34546, 43788,
    94059, 108724, 45171, 26788, 266360, 285628, 103047, 298923, 107008, 196415, 69809, 242096,
    142039, 69897, 38884, 78955, 198428, 114843, 27010, 100675, 10312, 148643, 42683, 478, 100748,
    128505, 94708, 221957, 266411, 104343, 248594, 34846, 210769, 111296, 259178, 139934, 369535,
    69347, 45837, 280761, 233552, 10522, 217495, 10754, 39300, 303811, 45840, 402510, 112250,
    220132, 68295, 270386, 70618, 885, 361400, 53666, 166231, 205630, 70478, 285654, 279845,
    95459, 53939, 95004, 188384, 208185, 302157, 357213, 11334, 11751, 27989, 28001, 150821,
    49606, 44752, 48953, 109441, 94550, 236171, 49565, 12137, 147423, 211530, 53696, 108789,
    63221, 148962, 136405, 36001, 12161, 35442, 64758, 158216, 288035, 61789, 11057, 64894,
    168479, 158275, 44780, 286175, 70942, 52807, 254487, 80235, 70569, 68488, 260923, 35972,
    268208, 206237, 10958, 38119, 123174, 11678, 158397, 37885, 284671, 311099, 61757, 12281,
    115748, 1110, 129951, 205860, 268226, 139352, 42643, 199746, 63682, 54022, 101259, 321272,
    325694, 382681, 260208, 112578, 304151, 12710, 208878, 38179, 30802, 185841, 199854, 161882,
    2170, 201132, 236584, 96487, 72006, 13223, 404893, 72116, 13444, 28738, 69405, 149120, 29352,
    116089, 68572, 130112, 109632, 211620, 14728, 12684, 114934, 414027, 62193, 158432, 72804,
    71156, 36221, 196056, 81157, 161846, 206342, 68587, 211769, 163998, 13718, 71680, 233618,
    343926, 272746, 261161, 200175, 116256, 97524, 294208, 97539, 322228, 237058, 282503, 178949,
    101795, 272476, 50518, 62246, 351867, 30935, 223604, 200261, 112712, 304243, 35629, 128834,
    4087, 167343, 206512, 158615, 67195, 142233, 73048, 73060, 211890, 125824, 200373, 365408,
    365436, 117792, 113318, 69046, 209270, 115151, 158807, 267902, 107543, 344257, 304577, 288231,
    209325, 309168, 117162, 83909, 218462, 281702, 123818, 310301, 212697, 141004, 286280, 16168,
    138872, 295023, 322818, 142114, 80966, 40601, 223123, 218193, 193976, 67084, 269986, 1914,
    29462, 194029, 222775, 177008, 43038, 266733, 81860, 228346, 308944, 72871, 39958, 209473,
    163388, 316117, 48970, 201659, 71313, 331632, 113056, 116333, 30898, 200272, 130009, 29768,
    292319, 40116, 136734, 46390, 152164, 261115, 29900, 273022, 14402, 131706, 97732, 351067,
    190085, 304735, 137175, 185997, 294801, 206011, 4376, 285747, 50959, 377576, 46972, 30089,
    15408, 365509, 50966, 159380, 212742, 127126, 389182, 309098, 255819, 66585, 105640, 325042,
    181054, 163232, 177940, 96953, 236280, 304513, 188531, 189893, 96967, 235555, 15658, 85062,
    159532, 113408, 14579, 167261, 43291, 131205, 98201, 305052, 132359, 179394, 40408, 63773,
    361432, 132443, 233953, 346303, 164722, 255990, 291631, 126032, 62451, 179119, 201407, 17484,
    331410, 322669, 117235, 327329, 236972, 105191, 270969, 302553, 357852, 55544, 102349, 200759,
    131536, 159574, 249603, 97215, 152121, 142196, 69009, 148765, 136657, 258437, 311114, 101318,
    344099, 280113, 166245, 226845, 12510, 261304, 159159, 311146, 195398, 278056, 96661, 243809,
    14367, 15047, 46898, 72315, 188453, 406664, 294529, 159219, 178266, 228361, 292513, 97747,
    83200, 85642, 178983, 109860, 188503, 229526, 340083, 253928, 201258, 65538, 73806, 268200,
    113291, 55187, 64225, 151865, 240725, 201333, 83652, 362168, 31533, 102212, 140465, 144179,
    98097, 344175, 147515, 209679, 320111, 229800, 189907, 365482, 46590, 236930, 31660, 17328,
    262194, 293529, 171042]
private theorem eq48c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [220853, 309242, 273613, 56221, 3552, 17552, 38515, 84103, 30489, 18141, 149368, 170581, 38065,
    62018, 189723, 361619, 254696, 223340, 229876, 177066, 40804, 277974, 221384, 190351, 29025,
    247130, 65592, 261719, 152842, 147833, 67324, 72708, 62536, 423067, 365520, 32027, 355392,
    262470, 364304, 18287, 273858, 375325, 273924, 144766, 365568, 311232, 320218, 98550, 365594,
    32097, 220891, 234039, 375869, 365653, 407011, 359369, 365681, 417738, 335160, 392965, 240831,
    372635, 268945, 365702, 417767, 413778, 310636, 69112, 397909, 256284, 425778, 254028, 399684,
    369486, 334248, 191112, 86887, 202076, 67691, 65900, 182342, 295740, 372679, 209893, 87097,
    254553, 431745, 267924, 305614, 148204, 368644, 393474, 305673, 331429, 373974, 87258, 274567,
    405845, 416870, 260320, 118686, 376342, 405857, 389213, 274588, 202462, 213827, 207116,
    422272, 312356, 202508, 67701, 57557, 98854, 332144, 6720, 349097, 296068, 6744, 253119,
    263470, 392171, 172109, 383857, 68879, 420903, 379913, 323403, 269147, 20996, 191900, 412862,
    179259, 418402, 231229, 408142, 340133, 37071, 21241, 251779, 172587, 286307, 355065, 231265,
    332502, 245465, 306399, 365936, 251903, 312499, 335321, 58279, 253368, 338721, 281164, 365983,
    287705, 45667, 210102, 214522, 179693, 401352, 259854, 283607, 210134, 108617, 423630, 315386,
    363030, 183464, 41789, 275356, 359614, 210169, 183531, 88898, 58695, 328093, 259882, 154616,
    207381, 275415, 333996, 224854, 89040, 415427, 172919, 214687, 258888, 275448, 413231, 421729,
    245640, 345328, 99141, 432123, 328147, 365136, 275540, 275621, 59015, 343190, 403350, 351233,
    285822, 125040, 7946, 210254, 8034, 395587, 89520, 51564, 155046, 296973, 364022, 120224,
    183903, 396187, 8204, 313930, 366060, 366073, 245753, 76088, 366083, 361263, 109114, 22667,
    128147, 314051, 299703, 366121, 330093, 89892, 283833, 257311, 89992, 400518, 366147, 339940,
    391870, 414337, 366160, 428600, 319800, 354103, 311900, 394971, 8800, 8830, 280598, 33427,
    373048, 413687, 162694, 360928, 203471, 276238, 345443, 373080, 366233, 356354, 307194, 45035,
    384040, 361365, 307200, 76911, 370117, 220298, 343623, 215692, 343750, 264589, 77028, 90672,
    366320, 203620, 314246, 176514, 433096, 267548, 9208, 376827, 215763, 366389, 366403, 264644,
    328836, 207611, 111024, 163677, 189077, 234519, 68088, 370212, 187672, 342356, 343802, 23893,
    232209, 365193, 51775, 208408, 339428, 204037, 404980, 184697, 99761, 324424, 246337, 207745,
    91257, 418050, 99795, 225504, 414978, 184862, 307633, 165474, 174507, 366419, 412811, 310861,
    364950, 427647, 179871, 204224, 91460, 204268, 51802, 197449, 24353, 160155, 47807, 103974,
    361195, 216244, 24472, 24485, 347796, 363434, 134066, 270349, 134124, 225741, 77573, 146294,
    366499, 53295, 100076, 366527, 279679, 219611, 185047, 138228, 406286, 290583, 232668, 286565,
    398417, 91894, 366550, 280015, 366563, 219732, 232694, 324602, 302105, 77860, 92099, 277016,
    342873, 165606, 345812, 210516, 424037, 141610, 134843, 52177, 185217, 326296, 216813, 252467,
    160396, 146649, 366665, 285949, 425985, 366710, 141631, 377062, 366735, 48424, 286617, 314665,
    366785, 316895, 308320, 234758, 185403, 185429, 330138, 366851, 426880, 366890, 188082,
    233144, 368257, 430973, 260034, 314710, 138974, 386413, 392016, 286631, 108242, 308554,
    366952, 335135, 384433, 366969, 366991, 425966, 374550, 303588, 258257, 148567, 325544,
    208609, 374515, 405640, 26081, 252670, 208443, 93425, 282076, 243116, 148950, 426994, 210625,
    298641, 100429, 135965, 61389, 350259, 314758, 26216, 175517, 78549]
private theorem eq48c450 : m48c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1,
  0) c48c450 = m48c450 := by decide +kernel
private noncomputable def c48c900 : List Nat :=
  [420876, 308735, 396355, 217341, 61469, 383020, 147000, 233432, 363792, 106894, 26278, 26293,
    239397, 124402, 424762, 314870, 386669, 281391, 43520, 433113, 266264, 106946, 157607, 160653,
    227788, 78760]
private theorem eq48c900 : m48c450 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1,
  1, 0) c48c900 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1, 0)
  ((c48c0 ++ c48c450) ++ c48c900) = m48 := (fastChain (fastChain eq48c0 eq48c450) eq48c900)
private noncomputable def c49 : List Nat :=
  [49215, 266317, 100630, 9963, 9997, 48222, 80, 26687, 157772, 150258, 189, 293773, 27278,
    107883, 78899, 38923, 69688, 42931, 64655, 34484, 239546, 42545, 233538, 241176, 64039, 79043,
    34588, 63168, 27147, 10206, 150275, 61577, 27215, 94205, 94346, 79058, 44611, 169445, 243130,
    205533, 26907, 69928, 157864, 94009, 272150, 39191, 125553, 205568, 128583, 270739, 280313,
    80246, 1080, 107139, 70148, 53626, 46022, 236357, 646, 27785, 317043, 158166, 285480, 139885,
    64612, 157985, 378797, 199456, 361584, 409794, 736, 317039, 70515, 70535, 272422, 166957,
    196038, 11601, 79722, 29265, 44787, 220766, 196006, 261036, 196101, 12005, 95661, 161529,
    71005, 64935, 151468, 64788, 1417, 10937, 28666, 48909, 299086, 205688, 266654, 198352,
    285692, 125793, 71276, 359978, 38350, 267037, 348667, 123638, 169662, 149950, 29865, 125751,
    15883, 35403, 129960, 43916, 300357, 44746, 136445, 161509, 158088, 151057, 28184, 95393,
    63308, 158291, 208202, 124639, 354411, 195663, 126980, 177316, 12863, 82877, 198196, 101359,
    82085, 161897, 189162, 54899, 107366, 137003, 101858, 130449, 315022, 279894, 140186, 149016,
    222655, 12520, 14263, 136510, 317830, 151638, 83161, 270145, 125940, 143417, 30168, 169290,
    29078, 190231, 85791, 83751, 362131, 326699, 55352, 181544, 227968, 179940, 294954, 205790,
    56147, 294353, 117261, 363967, 348152, 302580, 347870, 208305, 28059, 49899, 1613, 291518,
    196124, 80373, 210951, 178782, 101305, 299356, 179321, 13736, 158478, 46333, 250251, 194056,
    201006, 193691, 177967, 338076, 158549, 82150, 378812, 311511, 163628, 54474, 243653, 71412,
    105340, 304060, 127000, 153098, 50564, 95934, 322589, 322724, 239832, 206614, 303245, 142327,
    72260, 84435, 103788, 162157, 167149, 327366, 153147, 268619, 131736, 101979, 280105, 311604,
    72384, 163644, 41044, 158744, 270211, 149964, 239892, 241362, 56405, 15449, 201311, 35733,
    273184, 50192, 304843, 200551, 190220, 82718, 56431, 220185, 62358, 98170, 166400, 255952,
    152795, 50257, 144285, 62394, 56118, 362003, 343441, 105789, 405723, 153467, 211153, 144435,
    179616, 16016, 84095, 16143, 181734, 38543, 193644, 17580, 5011, 62517, 141019, 144497, 85499,
    200702, 131466, 44359, 303087, 189946, 271178, 346345, 32733, 253658, 21287, 367280, 364617,
    154408, 21776, 291878, 172787, 89056, 406740, 427450, 296728, 275505, 183689, 367018, 354709,
    214893, 44495, 120040, 412166, 316461, 173279, 183855, 275809, 33389, 186202, 235101, 238027,
    168002, 192769, 379737, 379253, 373128, 293383, 360996, 162723, 90639, 289577, 361831, 417749,
    210386, 343914, 174345, 279466, 396245, 361879, 207715, 398514, 370265, 193110, 343653,
    307524, 297652, 77145, 267559, 267805, 42025, 9685, 350667, 421230, 324507, 378016, 269367,
    280647, 413716, 277354, 278978, 287409, 37352, 25669, 33987, 370521, 319114, 25899, 414690,
    217091, 371863, 333558, 330928, 122636, 135759, 277585, 331574, 135808, 210849, 343040,
    204978, 298687, 324899, 162994, 233401, 217403, 354936, 302993, 399614, 279227, 266291]
private theorem eq49 : m48 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -1, -4) (1, 1, 0)
  c49 = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [126912, 34349, 279232, 48165, 78799, 52568, 94191, 260702, 37636, 34367, 208642, 43594, 34475,
    267986, 38815, 45791, 27514, 43627, 94602, 161221, 277820, 298968, 11023, 147208, 62101,
    52828, 303684, 112156, 49864, 70913, 112173, 39599, 272395, 108867, 211491, 28203, 42521,
    12115, 150730, 35071, 115639, 160878, 293261, 64169, 80539, 1360, 95503, 53997, 70876, 150973,
    226555, 268095, 250200, 206324, 28862, 235703, 162056, 176949, 169743, 329628, 376124, 4580,
    63453, 160791, 69445, 268243, 35943, 293912, 129972, 94621, 70545, 80390, 64908, 64913, 28275,
    229436, 158306, 179358, 200935, 250267, 107991, 151081, 71748, 108844, 35350, 116711, 151192,
    291538, 293519, 201683, 54918, 201179, 63747, 381192, 50613, 73189, 228234, 168580, 178129,
    95610, 226888, 170295, 102011, 115070, 102028, 212511, 84761, 113223, 188484, 326680, 343708,
    5515, 17103, 206062, 144158, 334349, 18067, 273568, 132588, 294672, 244144, 331703, 40467,
    55508, 16179, 270991, 171120, 194347, 183229, 376538, 183263, 191955, 67843, 428847, 75731,
    356194, 59104, 37179, 394769, 311868, 155059, 22794, 184057, 420126, 360990, 9037, 161716,
    342310, 276759, 384216, 426241, 185484, 108232, 280730, 122509, 389528, 135638, 404801,
    239338, 258300, 146982, 168309]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -1, -8) (1, 1, 0)
  c50 = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [267828, 126912, 69633, 43564, 34446, 26640, 78799, 38815, 220096, 37677, 34367, 69336, 94311,
    64527, 44586, 235446, 361419, 175797, 277820, 272395, 199498, 52741, 147208, 303684, 161221,
    43721, 11023, 189521, 280342, 111835, 35144, 11349, 44573, 129713, 100917, 112156, 291473,
    268095, 112173, 211491, 162056, 42521, 35071, 294017, 242850, 35943, 266635, 150973, 71093,
    300562, 163897, 194080, 13172, 200337, 229113, 72781, 1360, 28225, 11054, 45390, 268100,
    226555, 28275, 115639, 250200, 158306, 200935, 52959, 151081, 235703, 116711, 329645, 169743,
    2958, 4076, 14956, 63747, 36375, 228234, 168580, 178129, 95610, 115070, 212511, 84761, 175936,
    16906, 43197, 286261, 31403, 4517, 5515, 5529, 385076, 17103, 62343, 194284, 268689, 206062,
    335422, 167574, 162329, 170523, 229781, 18067, 378136, 205760, 132588, 244144, 199941, 344205,
    144467, 209387, 433054, 345145, 183477, 361500, 427533, 184057, 22923, 249202, 215955, 411606,
    204125, 409250, 376959, 278776, 426241, 403955, 185413, 108232, 280730, 93183, 122509, 334429,
    404801, 258300]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -3, -8) (1, 1, 0)
  c51 = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [267828, 43536, 123075, 52568, 78799, 34521, 208642, 34349, 536, 38815, 157843, 94118, 267986,
    79169, 112126, 148663, 43594, 243497, 286883, 64527, 161221, 44586, 293782, 27186, 136353,
    111835, 298968, 108770, 317529, 112173, 112156, 49864, 80268, 259568, 211491, 294021, 161493,
    150707, 61698, 268243, 70876, 62101, 286837, 163897, 28275, 63214, 129917, 178082, 162056,
    63453, 325744, 273568, 47104, 294672, 294005, 12115, 1360, 35904, 35934, 69445, 46123, 53997,
    1304, 266635, 158908, 11054, 151006, 268477, 115919, 111858, 280991, 180485, 13621, 72852,
    220777, 13780, 107991, 321163, 329645, 293261, 291538, 293519, 176949, 143060, 201179, 376124,
    373566, 125733, 243802, 36352, 139422, 50613, 310751, 212478, 226888, 102011, 281674, 102028,
    152325, 343708, 125983, 126260, 4519, 304863, 131067, 162329, 229781, 83769, 309215, 162366,
    303294, 54689, 83974, 117190, 84006, 331703, 21086, 183229, 88457, 258809, 21178, 254396,
    191955, 395895, 172619, 248438, 343520, 415696, 345345, 183993, 99329, 22794, 22860, 203732,
    215955, 156756, 278776, 121980, 426241, 108232, 93183, 122509, 249446, 374635, 303613]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -1, -8) (1, 1, 0)
  c52 = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [267828, 43536, 34446, 94311, 280289, 79154, 157843, 37677, 34823, 45743, 112126, 94118, 536,
    293782, 11023, 147208, 35144, 175797, 43594, 64527, 44586, 160767, 199498, 111835, 37737,
    95449, 35943, 11349, 69728, 44573, 112156, 293835, 108770, 100917, 161493, 294021, 42521,
    72781, 158232, 95372, 150973, 163897, 158143, 11523, 63214, 49473, 152131, 82959, 52987,
    338272, 273568, 294672, 12306, 12115, 108753, 242850, 35912, 35934, 69445, 1172, 46123, 28214,
    266635, 70718, 158908, 115919, 28275, 111858, 180485, 179358, 103646, 71748, 272780, 160899,
    2896, 291538, 176949, 101822, 169743, 4076, 269612, 304267, 14956, 175907, 243802, 242336,
    217687, 36328, 139422, 36375, 294503, 212478, 95610, 95986, 43197, 286261, 125983, 73813,
    4517, 29058, 194284, 131067, 268689, 206062, 55925, 162329, 68758, 294883, 309215, 131228,
    303290, 271582, 102273, 205760, 344207, 16060, 30400, 345020, 21086, 433054, 88457, 254396,
    395895, 172619, 248438, 183477, 343520, 415696, 22024, 178871, 207451, 428540, 99329, 68017,
    257533, 204062, 121326, 225724, 307898, 429241, 228838, 426241, 77883, 403955, 185413, 404801,
    210614]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -3, -8) (1, 1, 0)
  c53 = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [267828, 93909, 100618, 43536, 45156, 9963, 9997, 26687, 43564, 80, 38927, 112226, 94311,
    103112, 42931, 34446, 63964, 34484, 128488, 124447, 43852, 44586, 129713, 107768, 136215,
    45743, 160767, 44573, 94205, 123102, 293773, 43721, 241176, 157864, 443, 37677, 69928, 293782,
    150275, 233538, 27215, 157843, 79058, 27244, 241, 205533, 125553, 34823, 42521, 147208, 1080,
    63168, 94346, 736, 199456, 11023, 34728, 344016, 35144, 361419, 61577, 79778, 280313, 217619,
    199613, 111835, 142784, 103168, 66386, 317545, 104172, 158371, 104312, 11349, 100917, 298980,
    196006, 369106, 353855, 72781, 250120, 294017, 12302, 35943, 64788, 196101, 150973, 71093,
    43745, 261036, 43916, 107065, 12005, 158143, 79802, 70700, 242850, 136445, 95372, 70545,
    299086, 208202, 44787, 317615, 95610, 178279, 43197, 178321, 170523, 15883, 27934, 28059,
    35403, 129960, 3698, 79722, 300357, 44746, 95356, 1417, 28225, 320586, 101062, 151057, 196126,
    268100, 1822, 136608, 95401, 11513, 49940, 1737, 196571, 84339, 109624, 288088, 29416, 124952,
    308896, 101142, 117958, 124639, 152131, 179321, 28817, 159053, 3974, 404018, 82959, 115008,
    261202, 4076, 54503, 13172, 140186, 217687, 63747, 72128, 258508, 262316, 142327, 160961,
    327366, 325783, 14417, 101979, 110139, 270145, 41044, 200407, 43214, 286261, 159353, 149964,
    15462, 67269, 4517, 5514, 5529, 55895, 15583, 194284, 56427, 300696, 132249, 321420, 151969,
    162329, 190463, 338272, 362131, 319393, 244276, 301846, 53165, 15854, 326699, 55352, 131228,
    304957, 175984, 378136, 205760, 132593, 294353, 299595, 31792, 117890, 293944, 45224, 35030,
    35934, 95503, 80637, 46123, 28214, 161509, 28666, 266635, 29265, 28184, 11054, 163897, 63313,
    158416, 330339, 200832, 12641, 116665, 81731, 62154, 116133, 236478, 320602, 148770, 158306,
    195663, 180485, 200935, 126980, 67351, 71231, 46333, 96309, 14811, 104684, 321397, 209073,
    108844, 39993, 82148, 199877, 72963, 329645, 65018, 176949, 71366, 169743, 14056, 5346,
    164134, 54474, 54918, 243653, 71412, 226591, 254527, 38346, 14956, 127000, 267037, 50564,
    149016, 14263, 244020, 200337, 206614, 72260, 317830, 50650, 101961, 43150, 131736, 83197,
    170786, 244319, 312737, 170804, 181664, 163644, 95986, 175936, 43243, 239892, 136862, 31389,
    73813, 31403, 201311, 206026, 3270, 137435, 4677, 385076, 17103, 304863, 268689, 316568,
    167537, 105759, 108334, 331727, 132314, 166400, 237168, 343441, 312166, 405723, 178209,
    228294, 83934, 132552, 171246, 199941, 84032, 344205, 206103, 222700, 212088, 144467, 117261,
    408436, 319550, 362217, 194381, 287912, 408654, 392695, 418685, 69095, 5941, 251101, 56860,
    201879, 241460, 6223, 19155, 394302, 292655, 393864, 256505, 288812, 57452, 114215, 65946,
    345020, 32733, 338589, 402165, 88457, 21287, 281530, 418422, 345145, 345162, 183477, 154529,
    280572, 411424, 88961, 343520, 89056, 406740, 404432, 178871, 425913, 173025, 203175, 275600,
    292696, 225159, 399100, 44998, 99399, 332882, 311397, 307248, 367160, 9082, 380897, 361040,
    289579, 430215, 195123, 210386, 156175, 203851, 281902, 257533, 90976, 278650, 343914, 393317,
    411606, 384122, 204062, 394442, 186634, 396266, 99789, 207715, 398514, 337313, 307609, 66086,
    91322, 375095, 324511, 307898, 403694, 125075, 232611, 426729, 228831, 216498, 185166, 174869,
    426241, 77883, 430410, 247630, 308318, 254283, 428106, 52284, 403955, 185413, 93002, 269527,
    280713, 301550, 321750, 175313, 414690, 165790]
private theorem eq54 : m48 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -3, -4) (1, 1, 0)
  c54 = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [49215, 126912, 100630, 26640, 69633, 34367, 42545, 189, 38815, 39079, 78799, 329, 348, 27147,
    175744, 111560, 157985, 280291, 220096, 303684, 53626, 157772, 536, 45390, 158166, 280342,
    169532, 95079, 10206, 37776, 39247, 300562, 268095, 116711, 151206, 162056, 101858, 178129,
    176106, 16906, 27785, 158003, 70515, 63711, 28545, 115639, 2561, 52959, 125793, 198196, 67162,
    189162, 268314, 279894, 125751, 159205, 153147, 316708, 346753, 270211, 125940, 159447, 18027,
    62343, 365460, 206062, 35754, 62394, 171000, 179940, 278346, 191933, 7523, 275270, 361500,
    281189, 427533, 184057, 23735, 41997, 204125, 225726, 111162, 37364]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -5, -8) (1, 1, 0)
  c55 = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [100630, 26640, 127251, 154, 43580, 124, 78799, 69633, 106976, 348, 39079, 104079, 111560,
    26924, 280291, 49233, 220096, 314921, 381643, 169532, 103069, 112155, 39496, 80390, 95079,
    10206, 42545, 42635, 157832, 157985, 199646, 280342, 37776, 196031, 69336, 69707, 205599,
    10268, 34944, 44001, 39247, 158003, 1265, 38111, 158271, 28545, 115639, 267855, 255861, 28796,
    151080, 268314, 273115, 377896, 117818, 3237, 84895, 159447, 38416, 195332, 128705, 129973,
    63292, 95141, 80373, 63711, 169216, 205838, 158291, 267666, 272519, 223108, 46736, 29449,
    209011, 170119, 170700, 242030, 2561, 71209, 286947, 253642, 82900, 67162, 177041, 116711,
    151206, 162056, 290866, 101392, 247747, 243778, 228234, 256091, 178129, 159205, 196617,
    140803, 144026, 290201, 161610, 322022, 84855, 280431, 5570, 365460, 206062, 83798, 62394,
    282130, 304936, 282257, 179940, 170556, 254666, 410897, 401119, 202327, 355650, 278346,
    191933, 172639, 7523, 275270, 427533, 414381, 41997, 307530, 329898, 156994, 37364]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, -7, -8) (1, 1, 0)
  c56 = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [49215, 12, 100630, 154, 189, 26694, 333, 280289, 78899, 239546, 42545, 111560, 381643, 157772,
    10206, 27147, 112126, 69688, 64527, 27316, 69728, 44611, 44001, 115639, 49473, 94118, 12306,
    1379, 11523, 303948, 285692, 151080, 198196, 151206, 229783, 35912, 49899, 38111, 158232,
    10937, 70718, 291518, 222179, 71209, 125793, 28857, 103646, 71804, 378812, 272780, 291538,
    196528, 162157, 125983, 143417, 206062, 29078, 35754, 98170, 255952, 31639, 282130, 179940,
    271178, 172639, 275270, 21530, 248438, 361500, 114420, 22024, 375888, 99329, 168002, 23783,
    204127]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -5, -8) (1, 1, 0)
  c57 = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [12, 157772, 154, 26694, 63084, 93933, 329, 189, 69633, 27147, 293728, 10361, 78899, 111560,
    381643, 28290, 42635, 27110, 10219, 34944, 112155, 44001, 280342, 69688, 157832, 1473, 1379,
    37776, 69728, 10206, 220096, 43861, 1265, 158908, 70376, 38822, 100700, 12306, 70535, 28545,
    158291, 40557, 39867, 11523, 241202, 151080, 273115, 84895, 229783, 344065, 170530, 304936,
    206127, 35912, 38111, 95141, 158271, 266654, 1803, 222179, 303860, 380096, 272519, 13499,
    46736, 130375, 253941, 242030, 286926, 2561, 378301, 71209, 125793, 294233, 54376, 272780,
    359710, 166273, 196528, 340892, 168523, 104921, 322561, 14331, 228234, 83080, 117551, 176106,
    113223, 377896, 16943, 311184, 132266, 83798, 18062, 282130, 211152, 170556, 179616, 16035,
    254666, 30400, 295170, 379465, 305369, 401115, 191933, 172639, 315992, 58443, 44464, 332673,
    114420, 22024, 196987, 346134, 343890, 168002, 90039, 314235, 169040, 169056, 333096, 210416,
    204127, 307530]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -7, -8) (1, 1, 0)
  c58 = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [49215, 267828, 266317, 43536, 100630, 9963, 9997, 48222, 260654, 69650, 157772, 536, 27278,
    107883, 123075, 38923, 64527, 34521, 79043, 150258, 34588, 69707, 128488, 27147, 94118,
    312787, 34484, 107768, 293773, 27186, 69688, 52703, 239546, 78899, 157843, 79058, 63168,
    112126, 243497, 43594, 79154, 243130, 10206, 79169, 27316, 45194, 26907, 44611, 233538, 646,
    210894, 107139, 125553, 300224, 272158, 69728, 38999, 53618, 189, 69928, 157864, 27110,
    293782, 61577, 108770, 160759, 49287, 12115, 128538, 27785, 266663, 259568, 111835, 409794,
    28371, 361584, 49473, 378797, 10920, 161493, 196006, 298968, 158232, 70704, 196101, 150609,
    294021, 299069, 35912, 61698, 11683, 95130, 1417, 12005, 161529, 11523, 111858, 129917,
    285692, 125793, 35403, 261036, 44746, 1490, 70797, 46123, 10937, 291518, 151057, 95372,
    158253, 210951, 151006, 163897, 71005, 1214, 63214, 280991, 13621, 152131, 303948, 12863,
    108846, 161897, 291538, 176949, 287807, 269612, 221368, 304267, 304278, 267037, 209201,
    316134, 164659, 85791, 338272, 309215, 55352, 96044, 131228, 48658, 271582, 211153, 327326,
    205790, 84006, 331703, 293944, 49899, 35934, 43916, 1172, 269892, 161509, 34883, 299117,
    64908, 115919, 28267, 63308, 158291, 208202, 49940, 199740, 266495, 222179, 14748, 72852,
    151412, 226570, 52975, 113010, 13780, 201006, 36244, 82873, 103646, 63347, 158549, 378812,
    2896, 329645, 101822, 14914, 272786, 13160, 243653, 236414, 71412, 304044, 105340, 226591,
    376124, 304060, 373566, 38350, 101858, 130449, 123638, 139422, 130230, 158688, 310751, 212478,
    16527, 327366, 228250, 281674, 187778, 270145, 72384, 15270, 73733, 149960, 125940, 30069,
    125983, 288215, 73775, 31361, 126277, 4519, 143417, 243946, 294629, 3327, 131067, 200551,
    55925, 233935, 255853, 166397, 98125, 162329, 229783, 294883, 139128, 166414, 255952, 177425,
    30312, 15816, 31681, 303294, 334594, 304938, 153467, 416302, 83974, 47104, 139140, 179616,
    271176, 245396, 21086, 88457, 254396, 172619, 220935, 291878, 21874, 415696, 323931, 406740,
    22024, 207451, 165119, 428540, 186202, 375888, 99329, 231931, 68017, 394907, 51753, 197529,
    395612, 210386, 343914, 63894, 204062, 165438, 370265, 307654, 421230, 307898, 429241, 403694,
    77661, 276971, 426255, 77883, 413718, 359646, 25669, 421003, 359123, 404763, 92983, 308534,
    319114, 217091, 258238, 249446, 371863, 266014, 333558, 122636, 308652, 374635, 277585,
    331574, 135808, 210849, 343040, 204978, 303613]
private theorem eq59 : m48 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -1, -4) (1, 1, 0)
  c59 = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [12, 78799, 68252, 80, 101051, 42931, 34349, 241176, 94205, 64655, 94311, 267994, 258423,
    115678, 161221, 80268, 303843, 317529, 268088, 44586, 205533, 112173, 163714, 298991, 11000,
    150707, 286837, 317043, 178090, 162056, 112156, 136936, 196124, 70515, 112551, 195663, 321163,
    101359, 160838, 359978, 293519, 41044, 343708, 181473, 201311, 62394, 325744, 326699, 325069,
    117190, 56147, 294353, 346345, 32733, 258809, 21287, 395895, 269190, 418422, 89056, 326136,
    364934]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -1, -8) (1, 1, 0)
  c60 = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [12, 154, 63964, 42931, 80, 26694, 94205, 241176, 35144, 94311, 94346, 42545, 34446, 303843,
    37677, 44586, 205533, 199456, 317043, 11000, 362131, 100700, 112156, 12306, 69445, 136445,
    66991, 272422, 158143, 266654, 39886, 124639, 195663, 126980, 46329, 29612, 28857, 52987,
    359978, 41044, 30168, 326699, 178209, 56147, 294353, 345020, 32733, 21287, 395895, 418422,
    183477, 58632, 89056, 401594, 297652]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -3, -8) (1, 1, 0)
  c61 = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [12, 37534, 154, 301758, 34349, 78799, 66334, 80, 161796, 101051, 68252, 10062, 10219, 34987,
    268088, 64471, 161221, 186665, 115678, 37677, 293980, 48501, 294039, 303843, 317043, 112173,
    112156, 11000, 150707, 1523, 325069, 10898, 136936, 95141, 158143, 39886, 28285, 10960, 35155,
    360427, 321163, 160838, 180873, 31246, 190411, 181473, 218092, 36755, 261826, 294353, 376519,
    32733, 355041, 334004, 58754, 228679]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -1, -8) (1, 1, 0)
  c62 = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [12, 154, 301758, 42931, 161796, 26694, 241176, 10219, 104325, 293639, 268088, 34446, 161221,
    303843, 63084, 48501, 205533, 311573, 317529, 44586, 199456, 11000, 150707, 198157, 193458,
    35155, 116699, 29590, 100700, 12306, 1379, 136936, 63271, 66991, 158143, 39886, 13665, 29612,
    52987, 293253, 161593, 170932, 301952, 50228, 83784, 178209, 325069, 117190, 123868, 346345,
    32733, 355041, 258809, 21287, 390024, 426024, 58632, 417235, 154757, 228679, 89839, 9082,
    401594]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -3, -8) (1, 1, 0)
  c63 = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [49215, 12, 267828, 43536, 9963, 63084, 69650, 9997, 260654, 26694, 26687, 154, 94311, 34521,
    241176, 43564, 157772, 329, 239546, 94205, 107768, 10206, 42931, 107883, 38923, 34446, 63964,
    189, 78899, 38928, 69688, 69728, 157843, 10219, 45194, 26907, 44586, 109362, 224, 79154,
    293782, 125567, 107139, 27316, 94346, 157864, 27110, 69928, 160759, 79058, 335476, 61577,
    311573, 235466, 112126, 199456, 443, 27147, 49473, 128488, 100700, 100917, 12306, 35943,
    150609, 11523, 3974, 54376, 35590, 294017, 11683, 136445, 269894, 158232, 95130, 70704,
    151057, 196101, 95372, 95141, 299086, 193458, 66991, 281641, 158143, 1807, 39867, 152131,
    346529, 125793, 28857, 151080, 71804, 82959, 115008, 64993, 160899, 291538, 176949, 222391,
    340892, 272786, 4076, 178321, 338276, 344065, 211153, 28059, 35912, 49899, 35934, 43906,
    44738, 95503, 1379, 1172, 38111, 46123, 161509, 10937, 299117, 158253, 12005, 95401, 163897,
    28267, 11438, 158416, 255883, 179358, 126980, 226570, 71231, 158478, 14811, 54303, 201006,
    71701, 2726, 103646, 294233, 96332, 400379, 108846, 272780, 2896, 239793, 2958, 239809,
    101828, 262316, 162157, 117551, 14417, 101979, 131748, 83197, 110139, 143271, 41044, 286261,
    161593, 16943, 125983, 359346, 31361, 4517, 262140, 408430, 286848, 267095, 300696, 132249,
    229783, 301989, 294883, 166400, 255952, 374459, 15816, 56119, 326699, 55352, 282130, 131228,
    48658, 178209, 304938, 416302, 175984, 294656, 15968, 110329, 7275, 346345, 32733, 88457,
    21287, 367280, 306373, 75578, 172639, 159825, 21530, 315992, 418422, 172695, 345145, 248438,
    88834, 183477, 58632, 114420, 89056, 406740, 22024, 306590, 119887, 99329, 90039, 307248,
    68017, 9082, 370160, 195123, 333096, 63894, 204062, 401594, 337313]
private theorem eq64 : m48 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, -3, -4) (1, 1, 0)
  c64 = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [100630, 34944, 45156, 80, 150258, 35144, 104325, 233538, 79169, 205533, 34823, 44001, 10361,
    44611, 79043, 11023, 303843, 259568, 361584, 166957, 82210, 298980, 12115, 129960, 61698,
    1265, 29265, 266654, 129917, 108770, 195663, 71209, 46333, 285692, 378812, 210984, 337874,
    55895, 53165, 96044, 378136, 331703, 294353, 420712, 338589, 178871, 425913, 384122, 398514]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -5, -8) (1, 1, 0)
  c65 = m65 := by decide +kernel
private theorem sp65 : fastSparse 24 30 m65 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [34944, 45156, 93933, 35144, 104325, 43721, 10268, 103112, 10361, 34823, 44001, 205533, 11023,
    259568, 298980, 112155, 129960, 361584, 378301, 82210, 222048, 301952, 115402, 115790, 1265,
    1473, 95356, 168454, 29265, 49721, 266654, 195663, 71209, 46333, 201016, 359710, 210984,
    322561, 273115, 337874, 31389, 55895, 15583, 311184, 48307, 194284, 67539, 31546, 83798,
    53165, 378136, 294353, 251952, 425913, 225159, 99399, 314235, 203845, 99789]
private theorem eq66 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, -7, -8) (1, 1, 0)
  c66 = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [100630, 34944, 161796, 150258, 268088, 104325, 43594, 161221, 139343, 37737, 44001, 79169,
    10361, 44611, 27186, 79043, 243497, 205533, 11000, 303843, 259568, 361584, 82210, 301952,
    293639, 298968, 161493, 12115, 61698, 1265, 1473, 49723, 129917, 14748, 378301, 35522, 29590,
    285692, 201016, 210984, 15270, 73733, 30069, 288215, 73775, 311184, 137459, 316568, 67539,
    55925, 96044, 331703, 420712, 258809, 58561, 398514]
private theorem eq67 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -5, -8) (1, 1, 0)
  c67 = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [34944, 45156, 487, 93933, 161796, 150258, 104325, 10361, 139343, 34823, 44001, 10268, 308867,
    11023, 303843, 259568, 79169, 115402, 205523, 361584, 82210, 222048, 301952, 293639, 298980,
    112155, 115790, 61698, 1265, 1473, 168454, 112539, 49721, 28688, 129917, 195663, 378301,
    71209, 96309, 285692, 201016, 378812, 359710, 210984, 164114, 112818, 311184, 67539, 31546,
    83798, 53165, 96044, 420712, 119515, 428719, 58561, 426645, 425913, 264087, 225159, 428137,
    197153, 203845, 174376, 348044, 398514]
private theorem eq68 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, -7, -8) (1, 1, 0)
  c68 = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R07.flagTab = true := by decide +kernel

private theorem done2 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,3,-4) (1,1,0) R07.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq2
    sp2
private theorem done3 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,1,-4) (1,1,0) R07.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done5 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,7,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,5,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,7,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq7
    sp7
private theorem done8 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,5,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done4 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,3,-4) (1,1,0) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,3,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,1,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,3,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done13 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,1,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done9 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,1,-4) (1,1,0) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-1,-4) (1,1,0) R07.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-3,-4) (1,1,0) R07.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done18 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-1,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-3,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-1,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-3,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-1,-4) (1,1,0) R07.union m14 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-5,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,-7,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-5,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-7,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done22 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-3,-4) (1,1,0) R07.union m14 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,-1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,7,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,5,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,7,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,5,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,3,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,3,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,1,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,3,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,1,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,1,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,7,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,5,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,7,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,5,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,3,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,3,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done45 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,1,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,3,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,1,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done43 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,1,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-1,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-3,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-1,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-3,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-1,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-5,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-7,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-5,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-7,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-3,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-1,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-3,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-1,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-3,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-1,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-5,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq65
    sp65
private theorem done66 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,-7,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-5,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,-7,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done64 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,-3,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,-1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 23 29 dirs23 dirs29 (3,3,5) (0,0,-1) (1,1,0) R07.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 23 29 dirs23 dirs29 (3,3,5) (0,0,-1) (1,1,0) R07.union 0 :=
  done0

end Sun273568.Quad.Geo8.R07.NegZ
