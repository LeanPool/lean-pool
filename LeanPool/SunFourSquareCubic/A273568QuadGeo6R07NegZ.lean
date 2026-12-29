/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R07Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R07.NegZ
/-- Packed bitset 0 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask0 : Nat := sunMask% [
  "99ffbf99bfbf9b9fbfffffffbbbfbfd9dfbfbf9fbf99bfbfffffff9f9fbffddfff999fbf99ffbfffdfffff",
  "ffff9bbfffbbffbf999fbf99dfbf99ffbf55ff7fd57f7f5d5f7f755f7ff77f7f55df7fffdfff5d7f7f777f",
  "7ffddfffdddfff555f7f555f7ffddfff5d5f7f557ffff55f7f5d7f7fffffffdddfff1fff3ffffffff99f9f",
  "3f3f3f777f7f737f3f371f1f193fff77ff7f999fffffffff111f5f555fffffffff333f3f119f9fb9ff9f19",
  "1f5f155f3f9f9f9g122/1fffff93f1ffd1f1ff11f3ff3bf3ff55f1fff1f3ffb3f3ff77f7ff99f9ffddf9ff",
  "77g11/dfdff15f1ffddfdff19f1ffffffff37f3fff9fbf11ff3f917f1f191f1ff11f3f333f3f515f1f771f",
  "1f193f3fffffffbbffbffddf9f113f1fffffffffdfdff11f1f1f1fff311fff5f1f1f99dfbf999f9f99ffbf",
  "d57f5f1f5f1f111fff333f3f515f9g13/77ff7fffffff9ddf9f115f1f911f1ffddfff11ffff555fdf311ff",
  "f991f3g14/1ff3ff13f1ff91f1ff11f3ff33f3ff15f1ff71f1ffffffff77f7ff99f9ffddfbffb3f3ff75f5",
  "ffdffdff11ffff11fdff11f1ff91f1ff15f3ffddf9f59ff3fd1ff1f5dffdf71ff3fffffff51ff1ffffffff",
  "9ff3f77ff7fddff9fddff9fd9ff9f51ff1ffdffdf51ff1f55ff9f71ff1f5fff5f71ffbfd9ff9f33ff3fd57",
  "f5f5d5f5f111f3f33bf3f515f1f371f1f1d3f3ffffffffb9f9f9fdf9f111f9ffd9f1ffddfdf111fbf13ffd",
  "f311f1f5d5f5f11dfbf99ff9f11ffff9dffff1fffff11g10/5fffff37fffff9ffff77ffff99ffffbdfffff",
  "3ffff11g10/11ffff11fffff1ffff59ffff51ffffb9g124/19fffff93f1f5d5f5f1f9f3f3b3f3ffd5f5fbf",
  "1f1f3d3f3fff7f7f999fbfbfffbfffffffdd5f5ffddfdf1f1f1f1b9f9f391f3f991f1f595f3f999fffb9ff",
  "bfff3f1f3fff1f3f1f3ff33f3f715f3f371f1f393f3ff77f7fbb9fbfbddf9f311f1f311f1ffddfdf311f1f",
  "b99f9fffffff3b3f3f715fbg131/3fff7f5fff1f1fff3fbfff3f3fff5f1fff3f1fff3f3fffff7fffffbfff",
  "df9fff1f3fff1f9fffdfdg11/9fff5f1fff1f1fff5f3fff9fffffff3ff1ff1ff99f9ffffffff33f3ff15f1",
  "ff73f3ff93f3fff7f7ff9df9ffddfdff19f1ff11fffffdfdffffffff11f9ff15f1ffffffff1ff3ffd9fbf3",
  "3ffff913f1f191fffffffff3b7fff555f1f371f1f193fbf77ff7fb99fffffffff99df9f999f9ffddfdf191",
  "f1f111f9f311f1fffffff115f3fffffff11ffff917fbf3b7f3f111fff333f3f51ff3fffffff193fff777f7",
  "f999fbfffffff111f3f111f3fffffff111f3f333fbf3f1f3f5d5f7fffffff999fff11ff3g13/999fbf333f",
  "3f515f1f373f1f5f3f3f7f7f7fffffbf9ddf9ff13f1f33bf7ffddfdf1f1f1f191f9f311f1ff9ff1f915f3f",
  "dddfdf11ff3fb77fffffffff395f3fffffff515f1f375f1f197f3f77ff7f99df9f9ddf9f11df1f1f5f1ffd",
  "dfdfb37f3g13/1fdf1f15df3fbdffff11ffbf91ff9f195f9f115fbf337fbf737fff375fdf9d7fbf77ffff9",
  "fdfbf9ddf9f115f9f515f9fffffff115f9f115f9f315fbf5b5f9f9fdfbf99ff9g121/55ff7f99bf9f191f1",
  "f191f3f333f3f515f1fbf9f1f5d7f7ff77f7fbbbfbf9ddfdf111f1f13ff1ffddfdf111f5f111f9f331f1f9",
  "91f9f115fbfbb9fdf99ffff9dbfff999fffb99ffffbbfffd9ffffbfbfff9dbfffffffffb99ffffddfffd99",
  "fff999fffffffff999fff999ffff99fffffffff99dfffb99fff19ff3fdf7f7f391f3f5d5f7f3b3f3f597f3",
  "fbf1f3f193fff7f7f7fd9bfbf9ddfff5d5fff191f3ffddfff191fff195fbf39ff3f99dfbf195fbf999fbf5",
  "9ff3f9f3g15/333f3f777f3ff71f1f1f3f3f777f7f999f9f9ddf9f333f3f99ff9fffffff111f1f111fffb9",
  "1f1fffffff11dfbfbbbfbfffffff9f3f1f1f1f1f5f9f3f7fff3f7f7f3fff1f1f1f3fff7f7f7f9f9f9f9fdf",
  "9f1f9f1f9f1f1fffdfdf5f5f5f5f5fdf3f1f1f1f1fff1f5fff9f9f9fffffff913f5f3b3f3f111f3fb33f3f",
  "5f5f1f373f1ffb3f3f777g15/1f1f1f111f1fffffff11ff1fddffdf311f1f991fff115f3ffffffff1ffbf9",
  "33f1f3b3f3f511fff333f3ffddf9f371f1f193f3fffffffbfbfbf9dff9f311fff999f9ffddfdf13ff1f111",
  "f9ff11f1ff91f1f11df3f999f9f"]

/-- Packed bitset 1 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask1 : Nat := sunMask% [
  "99ffbf99bfbf9b9fbfffffffbbbfbfd9dfbfbf9fbf99bfbfffffff9f9fbffddfff999fbf99ffbfffdfffff",
  "ffff9bbfffbbffbf999fbf99dfbf99ffbf55ff7fd57f7f5d5f7f755f7f777f7f555f7fffdfff5d7f7f777f",
  "7ffddfffdddfff555f7f555f7ffddfff555f7f557ffff55f7f5d7f7fffffffdddfff1fff3ffffffff99f9f",
  "3f3f3f777f7f737f3f371f1f193fff777f7f999fffffffff111f5f555fffffffff333f3f111f9fb9ff9f19",
  "1f5f155f3f9f9f9g122/1fffff13f1ffd1f1ff11f3ff33f3ff55f1ff71f3ffb3f3ff77f7ff99f9ffddf9ff",
  "77g11/dfdff15f1ffddfdff11f1ffffffff37f3fff9fbf11ff3f917f1f191f1ff11f3f333f3f515f1f771f",
  "1f193f3fffffffbbffbffddf9f113f1fffffffffdfdff11f1f1f1fff311fff5f1f1f99dfbf999f9f99ffbf",
  "d57f5f1f5f1f111fff333f3f515f1g13/77ff7fffffff9ddf9f115f1f111f1ffddfff11ffff555fdf311ff",
  "f191f3g14/1ff3ff13f1ff91f1ff11f3ff33f3ff15f1ff71f1ffffffff77f7ff99f9ffddfbff33f3ff75f5",
  "ffdffdff11ffff11fdff11f1ff91f1ff15f3ffddf9f51ff3fd1ff1f5dff5f71ff3fffffff51ff1ffffffff",
  "9ff3f77ff7fddff9fddff9fd9ff9f51ff1ffdffdf51ff1f55ff9f71ff1f5fff5f71ff3fd9ff9f33ff3fd57",
  "f5f5d5f5f111f3f333f3f515f1f371f1f1d3f3ffffffffb9f9f9fdf9f111f1ff51f1ffddfdf111f3f13ffd",
  "f311f1f5d5f5f115f3f99ff9f11ffff95ffff1fffff11g10/5fffff37fffff9ffff77ffff99ffffbdfffff",
  "3ffff11g10/11ffff11fffff1ffff59ffff51ffffb9g124/19ff7ff93f1f5d5f5f1f1f3f3b3f3ffd5f5f3f",
  "1f1f3d3f3f7f7f7f999fbfbfffbfffffff5d5f5ffddfdf1f1f1f1b1f9f391f3f191f1f595f3f999fffb9ff",
  "bfff3f1f3fff1f3f1f3ff33f3f715f3f371f1f393f3f777f7fbb9fbfbddf9f311f1f311f1ffddfdf311f1f",
  "b99f9fffffff3b3f3f715f3g131/3fff7f5fff1f1fff3f3fff3f3fff5f1fff3f1fff3f3fffff7fffffbfff",
  "df9fff1f3fff1f1fffdfdg11/9fff5f1fff1f1fff5f3fff9fffffff3ff1ff1ff91f1ffffffff33f3ff15f1",
  "ff73f3ff93f3fff7f7ff9df9ffddfdff11f1ff11fffffdfdffffffff11f9ff15f1ffffffff1ff3ffd9fbf3",
  "3ffff913f1f191fffffffff337fff555f1f371f1f193f3f777f7fb99fffffffff99df9f999f9ffddfdf111",
  "f1f111f9f311f1fffffff115f3fffffff11ffff917f3f3b7f3f111fff333f3f517f3fffffff193fff777f7",
  "f999fbfffffff111f3f111f3fffffff111f3f333fbf3f1f3f5d5f7fffffff999fff11ff3g13/999fbf333f",
  "3f515f1f373f1f5f3f3f7f7f7fffffbf9ddf9ff13f1f333f7ffddfdf1f1f1f111f9f311f1ff9ff1f115f3f",
  "dddfdf11ff3fb77fffffffff315f3fffffff515f1f375f1f197f3f777f7f99df9f9ddf9f115f1f1f5f1ffd",
  "dfdf337f3g13/1f5f1f155f3fbdffff11ffbf91ff9f195f9f115fbf337fbf737fff375fdf1d7fbf777fff9",
  "fdfbf9ddf9f115f9f515f9fffffff115f9f115f9f315fbf5b5f9f9fdfbf99ff9g121/55ff7f99bf9f191f1",
  "f111f3f333f3f515f1f371f1f5d7f7ff77f7fbbbfbf9ddfdf111f1f13ff1ffddfdf111f5f111f9f331f1f1",
  "91f1f115f3fbb9fdf99ffff9dbfff999fffb99ffffbbfffd9ffffbfbfff9dbfffffffffb99ffffddfffd99",
  "fff999fffffffff999fff999ffff99fffffffff99dfffb99fff19ff3fdf7f7f391f3f5d5f7f3b3f3f597f3",
  "f3f1f3f193fff7f7f7fd9bfbf9ddfff5d5f7f191f3ffddfff191fff195fbf39ff3f99dfbf195f3f999fbf1",
  "1ff3f9f3g15/333f3f777f3ff71f1f1f3f3f777f7f999f9f9ddf9f333f3f99ff9fffffff111f1f111fff31",
  "1f1fffffff115f3fbbbfbfffffff9f3f1f1f1f1f5f1f3f7fff3f7f7f3fff1f1f1f3fff7f7f7f9f9f9f9fdf",
  "9f1f1f1f1f1f1fffdfdf5f5f5f5f5fdf3f1f1f1f1fff1f5fff9f9f9fffffff913f5f3b3f3f111f3f333f3f",
  "5f5f1f373f1ffb3f3f777f7g13/1f1f1f111f1fffffff11ff1fddffdf311f1f191fff115f3ffffffff1ff3",
  "f933f1f3b3f3f511fff333f3ffddf9f371f1f193f3fffffffbfbfbf9dff9f311fff999f9ffddfdf13ff1f1",
  "11f9ff11f1ff91f1f115f3f999f9f"]

/-- Packed bitset 2 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask2 : Nat := sunMask% [
  "bbffffbbg28/bfbg17/bg15/bbg17/bffffbffffffbffffbbffffbfffff7dffffddg11/d5fffff7fffffdf",
  "ffffdfffffffff7g11/dfdfffdf5fff5d5ffffddfffffdffffd7fffff5g41/3fff7f7fffffffff3f3fff99",
  "ffff7fffff99g10/df7fff7f7fffffffff7ffffff99fffbdg10/9dffff9f9g142/bbg17/1g22/ddffff7g1",
  "8/dg29/9fffffffffddg11/d5g17/7ffffdg17/dffffdf7g27/7dffffffdfffdfffffdfffffbg47/7g11/b",
  "g11/bg23/bg30/bg17/bffffffdg41/dg11/dffffb9fffff9ffffbdg11/dffffbfffff9g11/3g29/7fffff",
  "dfffffdg11/1g35/bg10/3fffffdg13/5fff3fffffffdfff3fdg17/bg11/7fffffdfffffffff3fdg11/9ff",
  "fffdfffdfffffdfffff39ffff9dg11/9g16/3g17/dfffffbg23/7ffffffdg16/dfffffbg125/3g19/bg29/",
  "7fffbfbfffbg13/7fffffffffbfffffffbfff7f7fffffffff7f7g376/5g24/dg17/7g11/dffff7dffff59g",
  "16/51ffff55g17/bfffbbg40/bbg11/99g23/dfffbfdffffb9g28/3fffff3g11/3bg29/7ffffbbg11/7fff",
  "73bfffffffff7g31/bfff33g17/99fff3b7fffffffff37g10/7g18/7ffff73g12/dffffb1fff755ffffbff",
  "ff9f7g28/9dg15/bfdfff9dg10/9fffff9fffffdfdg11/dfffbg23/ddffffbg371/dg12/bdg15/bfffff9g",
  "13/dfffffdfffffdfffdbdfffffffffbfdfffffdfffffdfffffffff9bg10/7g41/bfffff7g23/3g11/3g11",
  "/3fffffbfffffbfffffbg11/bg17/3b7g15/bg17/bffffff77g15/7ffffff33fffbf3fffffffffbbffffff",
  "bg23/9g17/bg35/9g11/dfffffdfffffbg17/bfffffffff91g16/bb7fffffffff777ffffbg28/19g10/3ff",
  "ffffdffff35dfffbfdfff99g11/dffffdg12/d5fffff7g11/dg21/ddg11/ddffffdg12/5ffffd5fffffdff",
  "fdfffffdfffff"]

/-- Packed bitset 3 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask3 : Nat := sunMask% [
  "fbg34/bg36/bg17/bg191/9g47/bg186/7g119/7g29/7g51/bg47/7g78/bg83/bg11/bg17/bfffff9g112/",
  "bfffffdg13/5fff7fffffffdfffffdg29/7fffffdg11/dg11/bg21/7g35/3g690/5g24/dg35/dffff7g18/",
  "3ffff57g142/3fffff3g11/3bg29/7g17/7ffff7bg45/7g18/b9fff7f7fffffffff3g54/b3g46/dg46/dg4",
  "19/dg12/bdg21/dg25/dffffbdg93/7g53/bg43/7g41/7g22/b3fffff7g95/bg51/d1g35/bg53/dg23/dff",
  "ffdg12/d5g17/dg34/ddg17/7ffffd7g21/"]

/-- Packed bitset 4 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask4 : Nat := sunMask% [
  "fbffffbbg48/bg16/bg17/bg168/3fffff7g11/3ffffbg11/bg18/7g41/bg161/7g87/ddg30/7g29/7g28/",
  "dg16/dg53/7g23/bg54/bg17/bffffffdg53/dffffbbfffffbffffbg12/dffffbfffff9g47/dg17/1g46/b",
  "fffffdg17/3fffffffdfff3fdg17/bg11/7fffffdg11/dg11/bg15/dfffff7fffffbg29/3g690/5g42/7g1",
  "7/dffff7g17/51ffff57g17/bg124/3fffff3g11/3bg29/7g21/77bg41/bfff3g19/bfff3f7fffffffff37",
  "g10/7g23/77g18/3fffff7g63/ddg22/dg419/dg12/bg22/dg13/dg11/dffffbdg17/dg75/7g23/7g29/bg",
  "41/7f7g41/7g23/7fffff7g147/b1g16/bb7fffffffff777ffffbg28/99g17/dg29/dffffdg13/7g17/dg3",
  "4/ddffffdg12/5ffffd7g15/dfffff"]

/-- Packed bitset 5 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask5 : Nat := sunMask% [
  "ffffff9fbg27/bg17/9f9g23/dfffffffff9fbfffffffff9fdfffdfdfffdffffffdffffddg12/7fffff7g1",
  "1/dfffddg16/dfdfffdf5ffffd7ffffddffffd5fffdd7fffff7fffdf7g35/7fffff7fff7fffff3f7ffffff",
  "fff7fffffbbg12/5fff5f5fffffffff3b7fff5fdffff9g10/5ddfffdfdg124/5ffffff7g16/7fffff7ffff",
  "ff1fffffbg16/ddg22/d5g29/bfff77fffff5g11/7ffff77ffff77fffff7g47/5ffffdffffff5ffff5ffff",
  "fddffffddfffffdffffd57g10/33fffff7fff77g16/77g10/dddfffdfffffb3bffffddfffffffff555ffff",
  "93fff9f1g16/1fffff17g10/33ffff37g11/5g10/77g22/75ffffdfffff55ffff11ffff13ffff95g10/ddf",
  "fffbffffd9g11/3g23/bffff77fffffdfffffdg10/51g10/79ffff55g10/5fffff75ffffdg125/75ffff9g",
  "29/37fffff9g10/99g16/99g11/1fffff1g10/5dfffffdfffffdg244/bfffffff3g11/bfffff7fff7fffff",
  "3f9g11/7fffbf9fffffdfffff7fff3f3fffffdfff7f1g15/3f3fff7f5g149/bg17/bg23/dfffffdfffffbf",
  "ffffdg23/9fffffdfffffbg10/5g29/73ffffdbfffff7ffffdg17/53g16/5bffff57g10/dfffffdbfffb3g",
  "23/b7ffff7ffffb71g33/999g11/7fff919ffff1bfffffffffdddg10/1fffff57g10/33fff737fff77g12/",
  "bfffff7ffffddg11/dfff711g15/733fffff3ffffdg16/bg19/bfffbg11/bfffffffbg27/bg19/bfffffbg",
  "21/31ffffb7g11/b7fffffffff77ffff375fff99fffff7ffff99ffffdfffffdfdfff1f5ffffddfffbb7g15",
  "/3fffff55dffffdffff3g19/7fff3f7fff7g11/bfffff7fffffbg13/7fff7f7fffffffff3f7fff3f7fffff",
  "ffff7f7g256/bffff9fbg16/bg10/bfbfff9fbfffffffffbb9fffffdfffffffffdbdg22/bbg21/3fffffdf",
  "7g11/7fff3f7fff7fffffff5fff9g11/dfffffdfdfffff5fff5f5fffffdfff3fdfff1f5g11/dfff5f5fffd",
  "fdfffffffffbfbg15/337ffff7ffffffbfffbfbfffffffffbfbg11/7fffbbg10/7f7fff3f3ffffbbffffff",
  "fff77ffffffbfffffffffbfbg11/bg17/bfffdfbfffffffffbfbfffffffffdfffff9g17/dfffffffbfff9f",
  "bfffdfffffffbfffffffffb13g15/b37fff7ffffff73ffffbbfff7g17/df5fff11g10/3dffffddfffff5ff",
  "ff9d9fff555g10/dffffdf7g11/7fff7f7fffffffff7f5fffddg16/ddg10/dddffffddfff7fffff5f5g10/",
  "d5fff5dffffddffff"]

/-- Packed bitset 6 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask6 : Nat := sunMask% [
  "ffffffbg49/bg64/dffffddg12/7fffff7g11/dg21/dfdfffdf5ffffd7fffffdffffdfffffd7fffff7g41/",
  "7fffff7fffffffff3f7fffffffff7ffffffbg12/dfff7f7g10/bg155/dg29/7ffffff3g22/ddg64/dg16/7",
  "g72/dg16/dffffffdffffd5g11/bbfffff7ffff7g16/77g10/ddffffdfffffbfbg22/dffffbfbg22/bg11/",
  "bg18/dg35/dg16/bbfffffbffffbg12/dffffbfffff9g40/77fffffdfffffdg10/71g11/9g154/7fffffbg",
  "29/3g359/3fdg11/7g11/dg17/dg21/bg264/7g36/bfffff7g22/5g17/5bffff57g17/bg124/3fffff7g11",
  "/33g10/7g12/bfffff7g21/73bg45/bg19/bfffbg11/bg35/bg19/bg27/b9g17/bg16/bfdfffd9g11/9fff",
  "fdfffffdfdg11/dffffbg400/dg35/dg13/dfffffdfffffffffdbdg45/3g23/3g47/7g71/7f7ffff7g36/7",
  "g23/7g153/b1g16/bf7g11/7ffffbg22/df5fff99g11/dfffffdg10/bg18/dg24/7g11/5g22/dg11/ddfff",
  "fdg12/5g21/dfffff"]

/-- Packed bitset 7 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask7 : Nat := sunMask% [
  "ffffffdg49/9g45/dfdg75/dfffffdg23/dg11/dg37/7fffff7fffffffffbg31/5fff5g11/3bg11/bg143/",
  "7ffffff7g16/7g36/dg23/dg33/7g23/7g65/dg11/5g83/dffffff7g28/dg18/7fffff3g11/3g18/dg34/7",
  "g17/bfffff3bfffffdg11/dfffffffffdg12/bg52/53g10/7bffff57g10/5g137/77g53/bg16/dbg17/7g2",
  "68/bg25/7fffffffffbfdg23/dg21/7fdg15/3g264/7g30/bg34/7g17/7fffff7g18/bg41/dg51/dg36/77",
  "g10/33fff777g41/dffff3g16/737g27/bg19/bg15/bg35/bg25/bg21/77fffff7g12/7g21/dg12/bffffd",
  "fffffdfdfff5g12/bg34/bg25/7g41/7g35/7g311/dfffffdg57/3fffffdf7g11/7fff7f7g11/dfff9g19/",
  "dfffff5fff5g11/7fdfffff5g11/dg201/dfffffdg17/dg54/7g12/bg29/dfff9bg10/3fffffdg11/9f9g3",
  "9/7f7g15/dg29/dg17/df7g27/"]

/-- Packed bitset 8 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask8 : Nat := sunMask% [
  "9f82145f4f547f637fffffffff8898fff45f3ff3331f01101f00f01f085fff4cdg13/bff8bc3f0017ff4cf",
  "09f80901f0f16ff4674ffd9db5ff130ffff307ff37fdfff30fff9b87ff57f7ff3325ff1b05ff1785ffd7f5",
  "ffdg17/9bc7ff1345ff9f0dff1b07fff365fff74ffffff1fd1111f5fffff737fff5f31fffbbb7ff55f3f73",
  "33ffffff1fd1f1ffffff5f7ddg13/bff99d3f51157f7ff79f5191g14/d99b9f8f9a9f9f9bbfafffbf8f9af",
  "f8f9affffdfbfffbaffffff9f8fdaffffffdfcfdg13/bfff9ebf8f9edfeffe9fcf9b9f8f9edfcffeff8f9e",
  "9fc098df5f5dbf627f9fff1dffc898fffcdfff723a9f45f8bff0589fff5fdf4cg20/bf505c9f48f89f4098",
  "9fff1edffe7cffc89f1f8014ff0f143f227fdf1f1fff9898ffffff7f323affffff5f005g31/bf22365f48f",
  "09f80901f0f14ff4474ff9d9b9f9f991fdf117fffff9f9f11ff9f997fff5fffbff39f9f713fbf731f9f5g1",
  "9/bfff9dffffff5ffff1ffffff1f9f355fdf75ff9f9bff901f1f0f1fff22ffbf2f3fff8cdfffffff3f723f",
  "3f019f1f025f1f08ff5f4cdg13/bff89fffffff3f48ff9f229f1f0f1fdfcdffff889fdf811fdf8f9f3f63f",
  "f9f0f1ffff99f7ff75ffff33fff233f9f89dfbf0b5f5f4ddg13/bffdff3f051f1f4dff9ff19f1f1f1f7f67",
  "7fff899f9f8aff9f8fffbfaaffff9fffff88fffffcffbffaffbf8fff9f88ffffa8ffdfcdg14/bff8ffbff8",
  "ff9fc8ffdfddffdfdfffdfccffff88ff1f90141f0f123f227f9f8f1fff88b8ffffff3f32321f0510df46d4",
  "1f0c5f5f4cdg13/bffd9dbff014ffc8f0df00905f4ff4ff4c74ff889e9f88989f8f98bfaag10/89d9fffcd",
  "fbfbaba9ff9f89facd89f88dfffeeg22/889cffccfadfdddf9f8f9cffeefeffccde9f98993f0f113f22ffb",
  "f1f11ffccddfff45f3f33333f2f333f22731f0c5f7f4cg14/bff8fd3f00153f6af3df0f919f0f155ff475f",
  "fffff9f88f9ffffff3f227f9f0f11ff899b7ff45f3f3333ffffff1f00513f2fffdfccdg13/bffc9d3f4415",
  "ffffff9f00913f2f3f5f6475ff889bffffffff0f30ff2f7fff0f30ff8fb8ffff7fff3f3aff1f32ff0ff0ff",
  "0f7fff4g19/bcff0f34ffcffcff0fb0ff4f34ff4ff4ff8fba3fa0f03f0ff03f33ffbf0ff2ff88f8fff6ff3",
  "ff2f2ffffff1f40f01f08ff5f4cg14/bff8fe3ff0ff1fc8f09f00f0df5ff45f55f5ff9afa9f91949f3f9fb",
  "f37ff9f7f90ff999ffffddfbf33b29f91bf9f15d0bf19g20/bff99dff319fdfddf4df11909f1fb4dff5fcf",
  "f999a9f88f19fff91bf76g10/a898fff45fbf323a9f01109f9dd9g24/bff99dbf06749f48f0bfa2bfbf2f3",
  "6dfccfeffff9a1fc0985f4f5c3f2aff9f0ff8ffaaba7ff77fbfbabaffffff1f02583f2a7fffcfdg13/bff8",
  "9cffffff3f6afe9f0098df4f5cffffffff8ffa9f8ab9ff9fdfffffff9f1f11ff8f99ffffff3ff6335f8311",
  "1f0a513f2a7f5f5edg19/3ff2551fcaff9f029b1f0f155f4675ff8a9b1f90109f0f1fff6f7fdf4f5cfff89",
  "8ffffff3f32321f1910ff00509ff8df5ffcdg13/bff89d3f0f143f6cf09f08941f8f14fff474ffa8fa1ff0",
  "f03f2ff03f22ff9f2ff0ffa8f87ff4ff3f32f21f31f11f20f01f28ff5f7dg14/bff8fc3f2ff43f68f0bffa",
  "fa5f6fffdfecfcfff8fa9f9898df8f98bfaaff9f8ff8ff8898fffddfbfbbbbbf89989f89d9bf88ffdfcedg",
  "13/bff89ebff89cffd8f8dfffdc9f8ffcdfcefcffdddg121/9f80399f0f18ff667f9f0f58ff8898fff45fb",
  "f337bffffffdf00589f1fdfdf4cdg31/bf08b8bf2f3effffffff88fa1f9f111f4f107f7f7fff6ff2ff8899",
  "7ffd5f3f32361f01f01f1ff01f085f5f5cdg16/89f7f00149f48f0dff091ff1f3f5f44f4ff8a9ag122/af1",
  "09f2f123f3a7f9f6ffffff8987ff45fbf3233ff2f105f21501f285fffecdg16/8bc3f26141f68f0ff28b01",
  "f2f14ffffffffbb9b1f91111f9f113fb77f9f9f11fffb997ff55fbfbbbb1f93131f91515ffdg24/9dff911",
  "59ffdf99ff7911f9f1f5fd577ffffff5f8f9fff0f1fff227fdf0f1fff98ff7ff45f7f333f5f091fdf115f5",
  "f085f5fccdg16/8ffff08ffdfe8ffdf089fffffff7ff6ffffa89f"]

/-- Packed bitset 9 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask9 : Nat := sunMask% [
  "1f80105f4f543f237fffffffff88987ff45f3ff3331f01101f00f01f085fff4cdg13/bff89c3f0017ff48f",
  "09f00901f0f16ff4474ff999b5ff130ffff307ff37fdfff30fff9b87ff57f7ff3325ff1305ff1705ffd7f5",
  "ffdg17/9bc7ff1345ff9f0dff1b07fff365fff74ffffff1fd1111f5fffff737fff5f11fffbbb7ff55f3f73",
  "33ffffff1f51f1ffffff5f5ddg13/bff99d3f51157f7ff79f5191g14/d99b9f8f9a9f9f9bbfafff9f8f9af",
  "f8f9affffdfbfbfbaffffff9f8fdaffffffdfcfdg13/bfff9ebf8f9edfcffe9f8f9b9f8f9edfcffeff8f9a",
  "9fc018df5f5dbf627f9fff19ffc898fffcdfbf723a9f41f89ff0589fff5fdf4cdg19/bf501c9f48f89f409",
  "89fff1edff47cffc89f1f8010ff0f103f227f9f1f1fff9898ffffff3f3232ffffff1f005g31/3f22361f48",
  "f09f00901f0f14ff4474ff999b9f9f991f9f117fffff9f9f11ff9f997fff5fffbff31f9f113fbf731f9f5g",
  "19/bfff9dffffff1fdff1ffffff1f9f155fdf75ff9f9bff901f1f0f1fff22ffbf2f3fff889fffffff3f323",
  "f1f011f1f005f1f08ff5f4cdg13/bff89fffffff1f48ff9f009f1f0f1fdfcdffff889f1f811f9f8f9f3f23",
  "ff9f0f1ffff99f7ff55ffff33fff233f9f89df1f095f5f4ddg13/bff9ff3f011f1f49ff9ff19f1f1f1f7f6",
  "77fff899f9f88ff9f8fffbfaaffff9fffff88fffffcffbffaff9f8fff9f88ffff88ffdfcdg14/bff8ffbff",
  "8ff9fc8ffdfddffdfdfffdfccffff88ff1f90101f0f103f227f9f0f1fff8898ffffff3f32321f01105f445",
  "41f085f5f4cdg13/bff99d3ff014ff48f09f00905f4ff4ff4474ff889a9f88989f8f98bfaag10/8999fffc",
  "dfbfbaba9ff9f89f88d89f88dfffeeg22/889cffc8fadfdddf9f8f9cffeefeffccde9f98991f0f113f22ff",
  "9f1f11ffccddfff45f3f33333f2f333f22731f085f5f4cdg13/bff8fd3f00153f6af39f0f911f0f155ff47",
  "5ffffff9f88f9ffffff3f227f9f0f11ff89997ff45f3f3333ffffff1f00513f2fffdfccdg13/bff89d3f00",
  "15ffffff9f00913f2f3f5f4475ff889bffffffff0f30ff2f7fff0f30ff8fb8ffff7fff3f32ff1f32ff0ff0",
  "ff0f7fff4g19/bcff0f34ffcff8ff0fb0ff0f34ff4f74ff8fba1f80f01f0ff03f33ff9f0ff0ff88f8fff4f",
  "f3ff2f2ffffff1f00f01f08ff5f4cg14/bff8fe3ff0ff1f48f09f00f05f5ff45f55f5ff98fa9f91909f1f9",
  "fbf33ff9f1f90ff999ffffddfbf33b29f119f9f11d09f19dg19/bff99dbf119fdf5df49f11909f1f94dff5",
  "f4ff999a9f80f19fff11bf32g10/8898fff45fbf32329f01109f99d9g24/bff99dbf00149f48f0bf22bfbf",
  "2f36dfccfeffff9a1f80185f4f5c3f22ff9f0ff8ffaaba7ff55fbfbabaffffff1f00583f2a7fff4fdg13/b",
  "ff89cffffff3f6afa9f00985f4f5cffffffff8ffa9f8a99ff9f9fffffff9f1f11ff8f99ffffff3ff2331f0",
  "3111f02513f2a7f5f5edg19/3ff2151f4aff9f02931f0f155f4675ff8a9b1f90101f0f1fff6f7fdf4f54ff",
  "f898ffffff3f32321f1110ff00509ff8df5ffcdg13/bff89d3f0f141f48f09f00901f0f14fff474ff88fa1",
  "ff0f01f2ff03f22ff9f2ff0ffa8f87ff4ff3f32f21f31f11f20f01f28ff5f7dg14/bff8fc3f2ff41f68f0b",
  "ffafa1f2fffdfecfcfff8fa9f98989f8f98bfaaff9f8ff8ff8898fffddfbfbbbb9f89989f89d99f88ffdfc",
  "cdg13/bff89ebff89cffd8f8dfffdc9f8ffcdfccfcffdddg121/9f80199f0f18ff667f9f0f18ff8898fff4",
  "5fbf333bffffff9f00589f1f5fdf4cdg31/9f0098bf2f3effffffff88fa1f9f111f0f107f7f7fbf2ff2ff8",
  "8997ff55f3f32321f01f01f1ff01f085f5f5cdg13/bff89f3f00141f48f09ff091ff1f1f5f44f4ff889ag1",
  "22/af101f2f103f327f9f2ffffff8987ff45f3f3233ff2f101f21501f285fffecdg16/89c3f20141f68f0f",
  "f20901f2f14ffffffffb99b1f91111f9f113fb37f9f9f11fff9997ff55fbfbbbb1f91131f91515ffdg24/9",
  "dff91159fd9f99ff1911f9f1f5fd577ffffff5f8f1fff0f1f7f227fdf0f1fff98ff7ff45f7f333f5f011f5",
  "f115f5f085f5f4cdg16/8ff7f00ff5f48ffdf009fffffff7ff67fff889f"]

/-- Packed bitset 10 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask10 : Nat := sunMask% [
  "fffbfddfdffdg27/bfbg12/df99g25/dbf99ffffdffbfff9f99f9fffffdffdffd9fbdff9f9g17/3g15/bfb",
  "dff7g14/dffdg17/dfdfff1f5dffff7fff1f1fffff7g18/9f5g11/7g15/bg23/dg23/3f7fff7f7g147/9ff",
  "5f9df5ffdg27/bfbdf77g14/dffdg22/55g11/1fdg15/9ffdffdfdffdff7g77/7dfdffffffdf7dfdff5fff",
  "ff7ffddffdfffffdfdg81/5g11/5fdg11/dffffff3ffbf1fffffffffbfbg23/77ffffffffdf9bg32/3f5ff",
  "fff33ff1f1fffdfffffff9bffdff1ffdf9g11/7g18/bffff77g10/9bffdffdg17/dff7ff5ff7f7ffffff7f",
  "f5f1fff7f7fffff99g122/5ffffd9ffff3ffffffbfbg15/bfbffb5f7fffffffffdfbfffdg22/dbg10/7ff7",
  "ff1ff7ffffffffdffbg243/9ff9fdg12/bg17/bffbfbg18/dffdg17/dfd3f5ff5ffffffff79f13fffff5f7",
  "5f5g129/9f9ffdffdg11/bg15/bg14/dfd9ffdg20/dffffffffdfdffbfffbf9dfdffddfddfdffdbfbfff1f",
  "dffbg29/bbfbfff7g10/bdg23/dfdg11/7fff5f5fffffffffdfdffbbfbbffbfbg27/dffbfbg47/77f59fff",
  "f3ffb3ffbf3ff7dg14/1f9ff5g11/3ffbg12/bfbffbg48/3f7fffffb1fdg18/bffbfbg12/bfbffbg12/bff",
  "ffbg42/bffbffbfffffffbffbg14/bbfb5ff9f9dfdg11/7g21/5g11/dff9ffdg20/dfd7f1ff57f7ff3ffff",
  "fd5f9ff5fff5f7ffb9fb3ff1fbbfbff1g11/3fffffffffdffffffff7f77g10/b9g26/3f3ff53f7ff3fffff",
  "f7f7ffffffdfdfff9fbg240/9ff1f99f1ff9ffffffbfbffbg14/bbfbg12/df9ffffffdg34/bbfbbf3g11/9",
  "9fbffffffdf5g11/7g15/bfffff5f7fffffffffdfbg27/7f9fff9f5g11/9fff5f5g134/9bf3ff3g26/bg15",
  "/dfbg26/d7f7ff51f7ff3ff3ff11f3g11/bffbdffdfdg14/bff3fffffffffdffffbbfb5ff7g40/91ffdfff",
  "fbfff7f5df9fff7fd7g16/7g24/dffffffff5f7g15/dffdg17/dfffffdffdg17/7ff7fffffdff"]

/-- Packed bitset 11 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask11 : Nat := sunMask% [
  "ffffffdg47/dfdg47/dfffffdg69/dg65/dg13/7g63/7f7fff7g235/5g33/dg89/dg29/dg89/5g13/dg107",
  "/5g11/5g11/dfffdfffffdg77/7fffff7g17/7g131/dfffffdg353/dg59/dg23/7f5g21/7g461/dg17/dg3",
  "1/7g69/7f7g147/5fffffdg13/7g33/dfffffdg23/7f7fff7f7g11/dg15/7g83/7f7fff7f7g11/7g311/dg",
  "69/dg47/dg29/7fdfffdf5g11/dfff5f5g183/dg29/7f7fff5f7g11/7g101/dfffdg13/dfff7fdg129/"]

/-- Packed bitset 12 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask12 : Nat := sunMask% [
  "fffffddg47/dffdg41/dfdg11/dfffdg25/7g36/dg20/dfdfffff5fffff7fffdfdfffff7g20/5g11/7g63/",
  "7f7g161/5g36/7g40/57g11/dfdg15/dfffffdfdg83/7dffffffffdfffffff5fffff7g96/5g13/dg23/5g3",
  "5/77g10/dg35/dg11/5g11/dfffdff5g16/7g23/7g39/7ff7ff7f7g11/5fff7f7g134/ddg53/dg22/dg17/",
  "dg258/dffdg56/dffdg17/dff7g14/dffffffff7ffdg253/dg77/dg11/7fffffdg11/dg114/dg14/5ffffd",
  "g11/7g69/7f7ffffffdfdg138/7g19/7g63/7f7ff77f7g14/7fff7ffffffff7ffdfffffff7g11/7fffffff",
  "ffdg10/7g12/dg26/7f7ff57f7ff7ffffffff7g12/dg245/dfdffdg47/dg59/ddffffffffdf5g33/7f7fff",
  "ffffffdg29/7fdfffdf5g11/dfff5f5g183/dg28/d7f7fff5f7ff7fffffdff7g38/7g62/dfffdg17/7fdg1",
  "7/7g24/dg10/7g18/dg17/dg38/"]

/-- Packed bitset 13 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask13 : Nat := sunMask% [
  "ffffffdfdg47/bg53/dg69/dg29/dg37/5g11/7g15/bg47/3f7g161/5g77/5g123/dg11/dg119/dg23/bfd",
  "g81/bfffffffbfff9fdfffdfffffffdg87/7fffff7g11/5fffff7g131/7fffffdg53/dg299/bg35/bg47/7",
  "f5g11/7fff3fffff7f7g455/7fffdg13/7fffdg19/5g11/3g17/bg51/7f7g27/bg19/bg77/bg21/7ffffff",
  "fdg11/7g39/dg23/7f1fff7f7g11/bg11/bfff3g83/3f7fff3f7fffffffff7f7g263/dg47/dg69/df5g27/",
  "bg19/bg27/7f9fffff5g11/dfff5f5g137/7g75/7f7fff5f7fffff7fff5f7g53/bg47/9fffdg11/df9fff7",
  "fdg99/dg17/7g11/"]

/-- Packed bitset 14 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask14 : Nat := sunMask% [
  "ffffffdg50/dg59/dg62/dffdg17/dfffffff7dffff7fffff3g26/5g11/7g15/bg23/dg23/7f7g156/5fff",
  "f5g30/bfffff7g40/57g11/3g17/bfffffdffffdff7g77/7dfdffffffff7dfdff7fffff7ffddffffffffdf",
  "dg81/5g11/dg13/dffffff7ffbf5g35/77g10/9bg34/7fffff33ff3f7fffdfffffff9bfffffdg16/7g18/b",
  "ffff7g11/dffffffdg20/7fffff7f7fffffffff7f3fff7f7fffffdbg122/7fffffdffff3g30/7g17/dg34/",
  "7fffff3g258/dffdg32/bffbg20/dg20/dff7ffff7fffffffffbf33fffff5ff5f7g341/7fffff7g17/bg33",
  "/dffbfbg47/77f7dffff7ffffffbf3ff7dg14/dffffdg11/3g15/bfbg51/3f7ffffff7g121/bg14/bbffff",
  "fdffdfdg33/7g14/9ffdg20/dff7f1ff77f7fffffffffdf9ff7fff5ffffbffb7ffdffbfbff3g21/dg23/dg",
  "26/3f3ff73f7ff3ffffffff7g12/9fbg243/dffff5ffbg27/bg16/dffffffdg35/bfbff7g11/d9fbffffff",
  "df5g27/bfffff7f7g11/bg27/7fdfff9f5g11/9fff5f5g137/7ff7g26/bg17/bg27/7f7fff1f7ff3fffff3",
  "1f3g11/bffbdffdg29/dffffbbg46/93ffdffffbffffffdfffffffd7g50/7f7g15/dffdg17/dffffffffdg",
  "17/7ff7ffffffff"]

/-- Packed bitset 15 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask15 : Nat := sunMask% [
  "fff7f7ff7ff7g21/dg20/dffdg28/7ff7ff7df5dff5f57f7ffffff7f5fffdg41/bg14/dffdffdffdg17/9f",
  "cfffff5dffff5dffff5ffffffdffff4g12/3f7g11/7ff7g36/7g17/bfffff7f7ffd7f7ff7ff5ff5g18/bff",
  "ffeg14/bg15/bg46/ebg17/bffffefffffeffbffffff6feg33/efffff7g41/7g11/6fefffffefffefcffdc",
  "fffff6f6ffbff6ffffffffbg65/b3f7fffeffffb2f6fffff7fff6f6ffbg14/7g11/7g30/dfdg26/dffffff",
  "5ffffdffffff5fdfff7ffff7ffdfffffbaffbf7g11/7g24/7ffffffff9f9afffffeg17/effffffffbf5aff",
  "df33ff9f1fffdfdfffff9bffffb3g14/bf3g18/bffff7g15/5ffdg20/7f57ff3f7fffffffff1f1fff7f7ff",
  "ffffbg122/7fbff77ffff7ffffffffbg17/bg21/5g22/dfffff7fffff5df5ff5ff5ff5g14/bafeffbg24/c",
  "ffbg17/9ff8fffffeg22/dbfdffddffdfddff9f9ffffffefeffdcg122/bfbag32/bfbbg20/dffeg17/cfd7",
  "ff7f7ffffffdff0f53fffff5ff4g16/bffeg71/cffbffffffffdffbffcfffffcfffffdffbffeg120/bffff",
  "eg30/bg17/bfdg21/bg11/dffffddffffcdfdffcdffffcffdfffbfbbf7g27/dffbfbbffff7g41/77f7ff79",
  "f5ffb3ffbf3ff6dffffefffffe3ff7g16/3g17/bg15/bfbg21/bg11/3f7ffffff5g40/bg18/efffff7g10/",
  "baff7g29/7ffafffff2g11/6f7fffaffffbff7g14/7g21/7g11/dfffff5g22/d7f1ff57f7fffdffffc5f9f",
  "f4ffffffffbffe3ffaf63fbff6g11/7fffffffffeffbfbbff7f7fffffffffbffbff7g23/3f3ff7ff7ff7ff",
  "ffffff7g12/bffbfbbg14/bg14/dffbfbbg14/bfbbfffffeg14/bffafebffbfdffd9fffffffcffdffcffdg",
  "132/affff7ffeg11/eg15/bg16/dffffffcg35/afeff7ffeffffffffd8feffbfffff7g27/bfbfff7f7ffff",
  "fffff9fbfff7g23/7f9fff9f5fffdfffffff1fff5f5fffffdg125/bff6bg11/bg19/bg15/9fbg27/7f7fff",
  "1f7ff5fffff41f3g11/bg23/bff7fffffffffdffffbbg46/9fffdffffddff7f55fffffffd5g16/7g11/7g2",
  "1/7f7g12/cffdffcg17/cffffffffdffcg26/"]

/-- Packed bitset 16 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask16 : Nat := sunMask% [
  "fff7f7g27/dg20/dffdg28/7ff7ff7df7fffdfdff7ffffff7fdfffdg62/dg20/dfdfffff5fffff7fffffdg",
  "26/7g11/7g69/7f7g270/7f7g81/7f7g17/7fffff7g29/7g30/dg35/5g13/dg11/dg11/7g36/7ffffffffd",
  "g37/dg11/5g11/dffffff7g16/7g23/7g39/7f57ff7f7g11/7fff7f7g189/dg22/dg17/dfffffdg333/dff",
  "7g14/dffffffff5ff5g349/dg11/dg39/dg52/77f7fffff7ffffffff7g15/7ff7g16/7g69/7f7ffffffdg1",
  "60/7g63/7f7fff7f7g27/7ffff7fffff7g11/7g18/7f7g39/7f7ff7ff7ff7g392/7g33/7f7fffffffffdg2",
  "9/7fdfffdf5g11/dfff5f5g134/7g78/7f7fff5f7ff7fffffdff7g38/7g62/dfffdg37/7g35/7g12/dffdf",
  "fdg17/dffffffffdffdg26/"]

/-- Packed bitset 17 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask17 : Nat := sunMask% [
  "fff7f7fffff7g83/7g15/7g134/bg71/bg284/7f7fffff7g75/bg23/7g134/bg47/bg62/bg110/7fffffff",
  "fbg590/7ff7g463/7g78/bg23/bg281/7ffff7fffff7g11/7g60/bg10/7g78/bg23/bffbffbffbfffffbg2",
  "63/bg44/7g11/bg35/bg17/7g136/7g84/bffff7g47/7g216/"]

/-- Packed bitset 18 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask18 : Nat := sunMask% [
  "fff7f7g27/dg23/dg28/7ff7ff7ff7fffdff7f7ffffffff7fffdg59/dffdffdg17/dfffffff7dffff7ffff",
  "f7g11/7g12/bf7g75/7f7g276/ef6fffff6g77/7fffffffffef6fffff7fffff6g29/7g66/5g11/5g13/dff",
  "ffffeffbf7g36/7g10/bafffffeg17/eg10/7fffff77ffbf7fffdfdfffff9bfffff7g16/7g18/bffff7g15",
  "/dffdg20/7fffff3f7fffffffff3f3g12/bg160/bg21/dg62/efeffbg27/bg20/8g28/dbffffdfffffddg1",
  "1/efeffddg125/eg32/bffbg20/dg20/cff7ff7f7fffffffffcf73fffff5ff4g253/eg30/bg53/dg10/eff",
  "fffedffffeg11/7g27/dffbfbg47/77f7g12/bf3ff6dffffeg165/efffff7g44/7ffffffff6g11/6f7fffa",
  "fffffff7g36/7g17/dg23/7f1ff77f7fffffffff5f9ff6ffffffffbffe7ffff6bfbff7g21/eg50/3f3ff7f",
  "f7ff7ffffffff7g263/7ffeg11/eg15/bg23/dg37/eff7ffeffffffffd9feffffffff7g27/bfffff7f7g11",
  "/bg27/7fdfff9f5g11/1fff5f5g134/6g32/bg17/bg27/7f7fff1f7ff7fffff61f3g11/bg26/7fffffffff",
  "dffffbbg46/9fffdg11/dfffffffd7g50/7f7g15/dffcg17/cffffffffdg29/"]

/-- Packed bitset 19 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask19 : Nat := sunMask% [
  "ffffffff7ff7g80/7ff7ffffff7f7ffffffff7g95/7g11/7g11/7g12/3f7g51/7g23/7f7g116/ebg22/eff",
  "ffffffbg131/bff7g74/b3f7fffffffff6f7fffff7fff6g19/7g90/7g10/7ffdfffffffffbg49/bffffffe",
  "g17/eg22/dg11/9bg88/dfffbg11/bfbg12/bg160/bg21/7g34/7ff5ff7g26/bg24/eg23/ag28/dbffffdf",
  "ffffdg12/efeffdg159/bg44/eff7ff7f7fffffffff6f73fffff7ff6g19/eg71/eg17/efffffeg245/eg30",
  "6/7g38/7g17/ag44/7g17/7g23/7f1ff7ff7g11/9ff6g11/effffffbfbff6g24/bfbg21/7g23/3f3ff7ff7",
  "ff7g60/bfbg17/bbg20/bffafebffbffffdbfffffffeffffffffdg137/7g95/7g11/dag10/7g33/7f7g11/",
  "bfff7g23/7f9fffff5g11/1fff7f5fffffdg213/bffff7ffffff3g181/7g12/eg23/eg38/"]

/-- Packed bitset 20 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask20 : Nat := sunMask% [
  "f1193f911993g12/d5dd5ff77f77955b7fdf195bb33f33fd9bdb999ffbd7ddf791591bfd5d57939913d91f",
  "f391bb93b33f33ffffff91d993755ff7d5ddf7fffffff55df7d55df7777ff7f5ddfff55dff777ff7ffffff",
  "d5ddf7575df7555dffdf5df757ddf7f57df75f7ff7777ff7ffffff55ddf7bf9d33b31f93ffffffbb3f73f3",
  "5d13ffffff175d3fdb9dbb333f33fbfd9bb31d1357dd5713ff1bdf5d5f33ff3b539ff3133f13g12/33ffb7",
  "391933959993ffffffb33bb711591b5f5f5f15193f551d9b33bb73f9999b951f13dfdddf37fb3bdf7d5717",
  "991351191f113b13337f33ffffff11f993b999ffbf19d3ffffff9399539dd9db777ff715197f555d5f3f3b",
  "73fdffdf91595bf7dd57f1595fffffff5fdd57f51957333f733f3ff3ffffff1ff9d3ffffffd55dd7ffffff",
  "f5dd57555d5777ff77ff5d7ff55ddf777f77ffffffd55f57d75d5755dd5fffffff57dd57d55d57757f5777",
  "7f77ffffff5dfddf755d7fd55dd7ffffff9f999f51593755ff571519ff7f191f333b37f9999f9119175f5d",
  "f7115d5fdf5d57g12/113b17b33f37ffffff11d997bb99bb9bdd9fffffff9b999b9bd99bdfdfdf9f99bfff",
  "ffffbbbbbbfbf99bdfdddfdfdfdf9bd99bdfdddfdb99fbfbbbbfdbbbdbbbffbfffffff9bd99b315937bbfb",
  "fffffffff97917ff7b37575ff7fffffff1595f3f7b37f9d9ffb37f37ffffff555d5fdd5d571bd917535d97",
  "197b17737f37ffffff1fd997bf99bbg12/9f19931f5f13ff5f573f9f3fff191b3f3b33ff9f9bff19135f5d",
  "d79fd99fdf5d571f9bf35f5d575f3b773fff33ffffff9ff993755d77b199f3ffffff911f33115913555f77",
  "15193f511b1b333b33fd999b999f9bf75d771f7d1bdf5d571f9913559f17f1fb13777f7fffffff31d99775",
  "fd7fb3ffbfffffffb9f99f19f99f77ff7f17f93f51f91ffffffff9f99f91f95f57fd5f33fb3fddfddf13f9",
  "1f51f91f11ffff33ff3fffffff31f99g121/77fd77f75fd7g13/75d57ffdf57775dfff75d5f777f77ffddd",
  "fffdddf77ff77777f7fff5d577fdd57775d577f7f57777f77ffffff77dfd7fffffff119bbfffffff33b33f",
  "17933f55f7ff5193ff1193bf33b33f999fbf11f33fffffff1793bfddd77fb993fff1933f57f77f33ff3fff",
  "ffff1d9b3g121/51933f51993ffffffff19fffdf99bf55f57f5193ff55d5ff73b33fdddfff71913f75d57f",
  "5f91bfd7d57f79f1bf51973f57f77ff3f33fffffffdf99bf7ff77g13/77f77f77f77f7ff77f77f7ff77f7f",
  "f77f77fffffff7ff77fffffff77f7fff7f77f7ff77f77f77f7ff77f77f77fffffff7fff7737b33f33bb3ff",
  "fffff33bf3777f77777f77773b3f733b7b7f3bb3fbbbfbfbbbbb777f7773fb3bffffff73bb33733b33ffff",
  "ff733f33fffffff3fbb33f3b33913bd3ffffff91bf1f117b1355ff5715fb3ff1fb1b33fb33ffbb9b913b13",
  "57ff57117b1fdd7f5f57fb13f93b13g18/51fb93315f73d55dd7ffffffb159131159f3555f5715ff3f5159",
  "1bf37ff3f9d9fb915df3575d7735791bdf5d571bff33ffffff99fb9bf37f33ffffff19f9d3311973g12/b3",
  "3b33337f33777f7f5d5d7ff33b3b333b3bfd9d9b913b33575d57555d5fffffff57dd57ffffff1f3ff3333f",
  "33ffffff31d9d3g240/3339f39319f3ffffff9319f35359f3d75ff7f739ff5319fbfffffffb99fb931df35",
  "75df7135bffdf5dff13fdf35f19ff333bf33f3ff3ffffff13d9f33fff33dffff7ffffff9ffb371fff335ff",
  "f775fff7fdffbbb3ffb33fffbfb9ffbfb5ffff71ffbbbdfff771ffbf3ffff331fff33bfffbbffffff1ffbb",
  "3fffffff5fdd7ffffffd55d57555d5f555f57ffffff575d5ff77ff7fddddfff7f77575d5f555dffdd5ff75",
  "7dd575d5d57557fd77fff77ffffff55dfd73f3ff3f77ff7ffffff913f1bf37f33ff7f77153f3f553f1b733",
  "f33fbbffb913f13577ff7337f3bfd7f57f3bf13d9bf9b113g15/1fff93f55d77b35993g12/15591355ff77",
  "ffffff515f3b33fb33f9d99bffffff575d5799dd9bdd5fd713dd135d7d57ffffffbfffbbffffff11d99b7d",
  "5df7dd5df7fffffffdddff5fddffdddfff5d5dff5d7dff7f7ff7fffdffddddffffffff5d5ffffd5dff5fdd",
  "f75d5ff75d7fffff7ff7ffffff5dfff7"]

/-- Packed bitset 21 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask21 : Nat := sunMask% [
  "b1193f911993g12/d55d57f77f77951b3fdf191bb33b33f99b9b999ffbd75df791591bfd5d57939913d11f",
  "f3913b13b33f33ffffff91d993755ff7d55df7fffffff55df7555df7777ff7f55dfff55dff777ff7ffffff",
  "d55df7575df7555dffdf5df757ddf7f57df75f7ff7777ff7ffffff55ddf73f1d33931f93ffffffb33f33f3",
  "5d13ffffff171d3fdb9dbb333f33fbfd9bb31d13575d5713ff1bdf5d5733ff33531ff3133f13g12/33ffb3",
  "311933911993ffffffb33b331159135f5f5f15193f51191b333b33f9999b911f13dfdddf33fb3bdf7d5713",
  "991351191f113b13333f33ffffff11f993b999fb9f19d3ffffff93195399d9db777f7715197f555d5f3f3b",
  "73fdffdf911953f75d57f1595fffffff57dd57f11953333f733f3ff3ffffff1ff9d3ffffffd55dd7ffffff",
  "f55d57555d57777f77ff5d7ff55d5f777f77ffffffd55f57575d57555d5fffffff57dd57555d57757f5777",
  "7f77ffffff55fdd7755d77d55dd7ffffff9f999f11593755ff571519ff7f191f333b37f9999f911917575d",
  "f711591fdf5d57g12/113b17333f37ffffff11d997bb99bb9b999fffffff9b999b9bd99bdfdfdf9f99bfff",
  "ffffbbbbbbfbf99bdfdddfdfdfdf9bd99bdfdddf9b99fbfbbbbb9bbb9bbbbfbfffffff9bd99b315937bbfb",
  "fffffffff17917ff7b37575ff7fffffff1591f3f7b37f9d9ffb37f37ffffff555d5fdd5d5713d917535917",
  "117b17337f37ffffff1fd997bf99bbg12/9f19131f5f13ff5f573f1f3fff191b3f3b33ff9f9bff19135f5d",
  "579fd99fdf5d571f9bf35f5d571f3b333fff33ffffff1ff993755d779119f3ffffff911f33115913555f77",
  "15193f511b1b333b33f9999b999f9bf75d771f791bdf5d571f9913511f13f1fb13777f7fffffff31d99375",
  "fd7fb3fbbfffffffb1f91f11f91f77ff7f17f93f51f91ffffffff9f99f91f91f57fd5f33fb3fddfddf13f9",
  "1f51f91f11fbff33ff3fffffff31f99g121/77fd77f75fd7g13/75d577f5f57775dfff75d5f777f77ffddd",
  "fffdddf77ff77777f7fff5d577fdd57775d577f7f57777f77ffffff77dfd7fffffff119b3fffffff33b33f",
  "17933f55f7ff5193ff1193bf33b33f999bbf11f33fffffff1793bfd5d77f3993fff1933f57f77f33ff3fff",
  "ffff1d9b3g121/51933f51993ffffffff19fffdf99bf55f57f5193ff55d5ff73b33fdddfff71913f75d57f",
  "5f91bfd7d57f79f13f51933f57f77ff3f33fffffffdf99bf7ff77g13/77f77f77f77f77f77f77f7ff77f7f",
  "f77f77fffffff77f77fffffff77f7fff7f77f7ff77f77f77f77f77f77f77fffffff7fff7733b33f33bb3ff",
  "fffff33bf3777f77777f77773b3f733b3b7f3b33fbbbfbfbbbbb777f77737b3bffffff73bb33733b33ffff",
  "ff733f33ffffff73fbb33f3b33913b93ffffff913f1f117b1355ff5715fb3ff1fb1b33fb33ffbb9b913b13",
  "577f57117b1fdd7f5713fb13f13b13g18/11fb93315f33d55dd7ffffffb159131159f3555f5715ff3f5159",
  "1bf37bf3f9d9fb9159f3575d7731791bdf5d5713ff33ffffff99fb9bf37f33ffffff11f993311933g12/b3",
  "3b33337b33777f7f555d7f733b3b333b33f9999b913b33575d57555d5fffffff57dd57ffffff1f3bf3333f",
  "33ffffff31d993g240/3339f39319f3ffffff9319f31359f3575ff7f739ff5319fbfffffffb99fb9319f35",
  "75df7135bffdf5df713f9f35f19ff333bf33f3ff3ffffff13d9f33fff33dffff7ffffff9ffb331fff335ff",
  "f775fff7fdffbbb3ffb33fffbbb9ffbfb5ffff71ffb3bdfff771ffbf3ffff331fff33bfffbbffffff1ffbb",
  "3ffffffd5fdd7ffffffd55d57555d5f555f57ffffff575d5f777f77fddddff77f77575d5f555dffdd5ff75",
  "7dd57555d57557f577f7f77ffffff55dfd73f3ff3f77ff7ffffff913f13f37f33f77f77153f3f513f1b333",
  "f33fbbffb913f13577ff7337f3bfd7f57f3bf13d9bf9b113g15/1fff93755d77935993g12/115913557f77",
  "ffffff515b3b33fb33f9d99bffffff575d5799d99bdd5f5713d913557d57ffffffbbffbbffffff11d9937d",
  "5df7dd5df7fffffffd5dff5f5dffdddfff5d5dff5d7dff7f7ff7fffdffddddffffffff5d5ffffd5df75fdd",
  "f75d5ff75d7ff77f7ff7ffffff5dfff7"]

/-- Packed bitset 22 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask22 : Nat := sunMask% [
  "fbfffffbfbg26/bffbg16/bbfbg12/bbfbfbg13/bffffbbbbfbg12/bffbfffdffffddfdfffffffffd5ff7d",
  "f5dff7f7ff7ffdfffffffff7ffff7g12/df5ff75d5dffff5fffffdfffff7ff7ff7g15/5g12/3fff7g11/7f",
  "ffdffffffff3fffffdbg11/bg11/7fff777g17/3fff793g16/3fffff7ffffffffbfffffffffbbg15/3f3bf",
  "ffffffb7ffff7fbbbfbg12/3ffbfbff7g21/bbfffbffffff7ffffffbfffffff9f7fffffffbfffbfffffff7",
  "fff7fff9g27/7fff7g15/dg29/bffffffffd5g16/5fffff77fff7ff5ffffddg21/d75ff7g19/77ff77dg16",
  "/5ffffffdfdffd5fdg10/9fffff5dff57ffff1f1dffffffff77g16/df5fff1fddfffffdg14/1d3bffbfbg1",
  "6/bfbfffbfdfffffffffbfffbffddffffdg22/bf9fbg13/bd9fbffdfffffdffffbbbfffffffffbg17/bfdf",
  "ffbfbg13/7g20/dg10/dd9g14/555g12/dfff37fffdf7bg14/5fdbffbg19/1fff7fffffffdfffffdfffffb",
  "ffb7f7fffff9g11/5fffdfdfffff5fffffdfffffffffdfbg15/9ffffff7fdfff7f9fffffffff7g10/dffff",
  "f9ffbg17/9fffffffff7ffffdffdfffffdfffffbfff7fffff7fbg14/bffbg249/7fff7g24/7f7fffffffff",
  "777ff7g18/777fffff7g59/7ff7ff7fffff5g11/dffffffff7ffdg17/7fffffdfffffdfffff7ff7ff7g17/",
  "dg124/5fdfff5f9f7ffffffff1ffffffdffff5ff7g31/7dffff5f9fbfd7dg10/3bf3f57g18/bfff7g17/77",
  "ff7ff7g22/7fff7g26/7g10/7fff7g24/73fbfff3fbfffffffff3bfff7f7fff777g10/bbffb7f7ffffbbbg",
  "10/7fff77g13/bfff3fbfffffffffbfffbg12/3ffffff1g11/9bfff7f7fffdfffff1g30/7ffff53g17/b3g",
  "21/5fffff7ffffff7fdf7fffffffdfff7g12/5fffffddfffff7fff7fffdffffffffdffff777fffffffdg32",
  "/7ffffffff9g52/ddfbffffffffdffffffdg10/ddg13/bfffffbfffffffffbg242/b3f9ffdffff7fffffff",
  "b9ffb5f5dffd75ff7ff39ffdf9ffbfffffffb99fffffffff75ff733dbg11/dffff3bff333bfbg41/7fffff",
  "f7ffff7g11/b7ffff7fffffbg11/73g14/bfffffff3bffffbbffffbffffffbg14/df7ffffffffdffffffff",
  "f777ff7ffffffdfdg11/ddffffffffd77g17/ddffff7ff7d57g15/dg25/bg17/bffffdbffbfffffffbbffb",
  "g13/bfffbfdg17/dbg22/5fffff3f9f7g18/7ffff7fffffffbfffbfffffffdf9fbffffffdf5fff9dfdfffd",
  "5fffffdfffff7g14/bg13/dffffddfff7fffffffddfffffdfffffffffdf5fffddffffff7ff7g18/dd5ffff",
  "d7g11/7ff7dd7g15/dfffff"]

/-- Packed bitset 23 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask23 : Nat := sunMask% [
  "fbg54/bg16/bg17/bffffbg24/dffffddg11/d5fffff7g21/7g17/df5fffffdfffffdfffffdfffff7g100/",
  "7g17/7g167/bg106/dg31/7g27/df7g27/7g30/7g40/7g47/3g30/bg83/bg11/bg17/bfffffbg47/dg64/b",
  "g19/5fff7fffffffdfffffdg17/9g11/7fffffdg11/dg11/bg28/7g11/7g16/bg54/7g408/7fffff7g29/d",
  "g17/7fffffdg17/7g148/5g24/dg35/dffff7g23/57g40/77fffff7g64/7g29/bfffffbg40/7f7fffffbg6",
  "3/3ffffff3g11/bbfff7f7fffffffff3g36/3g17/b3g34/7g11/dg22/dg23/dg419/dg12/bdfff7f7g11/7",
  "fffdg13/dg11/5ffff3dg17/7ffff77g69/7g47/bfffffbg85/7g23/7fffff7g142/dfffff3g35/bg11/dg",
  "10/df5g10/ddg11/7g28/dffffddg11/dg53/dg46/"]

/-- Packed bitset 24 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask24 : Nat := sunMask% [
  "fbfffffbg48/bg15/bbg17/bffffbg17/bffffffdffffddg11/d5fffdf5g11/dfffffffff7g17/df5fff5d",
  "5fffffdfffffdfffff7fffff7g57/3fffffdbg11/bg16/77g22/bg17/bg126/bg124/dg17/5g13/5g27/df",
  "7g23/7fff7g17/dffffffdffffd5g12/9fffff5g21/77g16/df5fff1fdg21/3dg23/bfffffbg11/bffffff",
  "dfffffdg22/bg30/dffffbbg10/bg17/bfffffbg47/dg64/bg19/5fff7fffffffdfffffdg17/9g11/5ffff",
  "fdg11/dg11/bg15/dffffff7g17/7g71/7g635/7g60/dffff5fffffdg17/57g22/7g17/77fffff7g22/7g4",
  "1/7g29/bfffffbg11/bbg27/7f7g21/7g47/3g18/bbfff7f7fffffffff3g35/73g17/b3g27/7ffffff7g11",
  "/dg16/7fffffddfffff7g16/dg414/bg17/bdfffdfdg15/dg13/dg11/dfffbbdg93/7g23/7g23/bfffffbg",
  "11/bg47/dg25/7g23/7fffff7g142/5fffff3g35/bg22/df5fff9dg18/7g28/dffffddg11/ddfffffdg11/",
  "5g33/dddffffdg12/7ffffd7g15/dfffff"]

/-- Packed bitset 25 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask25 : Nat := sunMask% [
  "fbfffffbg48/bg16/bg17/bffffffbg22/dfffffdg16/df5g21/7g17/df5fffffdfffff5fffffdg292/bg1",
  "24/dg13/7fffffdg21/df7g27/7g24/dfffff5g12/dfffff5fffffffff3g11/7g17/dfdfffffdg21/3g24/",
  "bfffffbg24/dg41/dfffffdg10/bbg147/bg19/5fff7g13/dg17/9g11/5fffffdg11/dg11/bg28/7g11/7g",
  "77/7g402/7g23/dg11/dg23/dg17/7g142/dfffff7g24/dg35/dffff5ffffff7g16/5g41/7ffffff7g53/7",
  "g40/bfffffbg16/7f7g16/bffff7fffffffbg63/bffffff3g11/bffffff7fffdg42/3g17/bg28/7g35/7ff",
  "fffdg23/dg414/bg17/bdfffdfdg11/7fffdg13/dg11/5ffff3dg23/7g123/bg37/dg23/dg23/7g29/7g64",
  "/dg29/bfffffdg17/dg23/dg41/bg11/dg10/df5g10/d5g40/dfffffdg28/dg36/dg46/"]

/-- Packed bitset 26 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask26 : Nat := sunMask% [
  "fffffffbfbg46/bbg15/bfbg15/bffffffbffbg19/dfffffdfdg14/df5fff7f7ff7ffdfffffffff7ffff7g",
  "12/df5ff7fdfdffff5fffffdg153/7g18/bg16/3g22/bg17/bg24/bbg25/bfffffffffbg11/7fff7g91/7g",
  "16/5fffff77fff7ff7fffffdg21/d75ff7g24/7g24/dfdfff5fdg10/9fffff7ffff7g16/77g16/dfdfffff",
  "fdg20/1ffbffbfbg18/bfffbg11/bfffbffffffffdg24/9fbg15/bfbg13/bbg34/bg47/df9g33/bfffffff",
  "bg20/bg19/9g17/dfffffbg11/9g11/dg11/dfffffdfffffffffdfbg24/dfff7f9fffffffff7g19/bg17/9",
  "fffffffff7fffffffdfffffdfffffbfffffffff7fbg267/7g28/7f7fffffffff777ff7g19/7ffffff7g286",
  "/7g12/3ffffffdffff5ff7g31/7dffff5fffbff7dg13/bf5g41/7ffffff7g22/7fff7g26/7g46/bg16/7f7",
  "fffff7g14/b7g71/3ffffff1g11/9bfff7f7g40/7fffff3g17/bbg27/7g35/7fffffdg10/7g12/dffff7ff",
  "fffffffdg41/9g52/ddg10/dffffffdg10/ddg19/bg252/bff9g15/b9ffbdfddfff75ff7ff39ffdf9ffbff",
  "ffffff99fffffffff75ff7f3fbg11/dffffbfff3f3bfbg41/7ffffff7ffff7g11/bg11/bg11/7g15/bffff",
  "fffbfffffbfffffbg21/dg10/dg23/dg22/77g17/dg10/d7g64/dg35/dg17/dg23/dg28/7ffff7fffffffb",
  "fffbfffffffdf9fbffffffdf5g17/dg20/bg13/dfffffdg35/dfffffffff7g19/dg22/ddg22/"]

/-- Packed bitset 27 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask27 : Nat := sunMask% [
  "ffd9ff9b99fbg12/dfddg11/bg16/bbffffffffdfddffdbffffffdfffffffffdb9ffb9bbbfbg13/bd9fffd",
  "ffffddfdf7fffffffdfffffdfdf77ffff7fffdfffdg16/dffdffdffdf77dfffffffdfffffff7fdfff7ffff",
  "f77ffff7fffffffdfdfffffffff75ff3ffffffbf7ff3f77fffffffff377g16/bfffbffffffdfdff757g11/",
  "3fffbffffff9bfffbg13/bffffbdfffb9dfffbffffffbbffffdg11/bdffffddg11/9fffbdg11/bffffbg11",
  "/bddffffd9fffbbbg11/9ffffbdddffff5df7ffffffb3bff7fdfdff777ff73f3bffdddg15/dfddg22/ddf7",
  "ffffff7b3fffbfbff3fffffffff9ffffffffd55dfffffffff5dff7555df777fff7ff5dfffddg21/d75df7g",
  "13/7dff7d55ff775ffff7f7ff7fffffffdfdfff5ddffd55dffffffff9f9fffff7fff77g28/dffdffdf5dff",
  "11ffffff5dg14/19fbffbf3g17/dbfbbbddffffffff9bfffbdfdfffffdfffffdg16/bf9fbffffffdfdfffd",
  "bfffbg13/bbfffdbbbfbbbg12/d9ffffddfffbfbfffffffff9ffffff7fff777g10/bfbfffffffff9d9g14/",
  "55g11/bffff535fffff7fff737g11/d9ffbffbfbg12/9f9ffbffffffffdfffbfbfffff9bg10/9fffffdfff",
  "ffddg10/ddffff9bfbdfffffdfbbg17/9fff5fdf7fff9f3g15/df7fffffff7fbfff9g11/df9fbg11/7ffff",
  "fffffdfffff9fff5fff7f1fbf3f7g11/9f9g245/dfff75ff7g14/7df7ffdff7775fffffdg17/ddfffffff7",
  "77ffffff5dfffffff7fffff77f7ff7777g256/dddffffbg11/bffffdfdfffffffffdfdfffddg10/dddffff",
  "ddfffffffffdfffbfdfdfffffffffd9ffbfdg17/dfbfff7fff7g13/77ffff77ff7f7fffff77g34/7ffffff",
  "7ffffffff7f7fff7f7fff7g25/33ff3fffffff33ff3777ff7777ff77f3fffffbg28/3g11/3bff7733ff7ff",
  "fffff3fff7g12/3f7bf3g12/b3bfff777ff7fffffff7fffffbfbg21/7fff733g11/7fbf3fb3ff7g21/bff3",
  "55ff3f5dff7ffffffb15ff3f55df777fff73fffffd9dg10/9d9fbdffdffdf5df775fffbfffdfffbfff3g13",
  "/37ff3g12/bf59f3g20/7ff7ff7g23/9dfbffffffff5dg16/ddf7ffffffbf3ff3ff3ff3fffffffff9g242/",
  "77fdf7f77ff7ffffffffdfff777ff7f75ff7ff7fffdfdg11/ddffffddfff75df757ffffffdffffffdff5f5",
  "fff7f7ff77f7ff7ffffffffddff3ffff3dg11/9fffff5ffff77ffff77fffffdffbg11/bfbdg10/75ffffbf",
  "ffffffffbf3fffff31ffff3fffffbfffffffffbg11/dffffffffdf5fff555dff777fffffffffdfdg11/ddf",
  "fffffffd77g16/7ddff5d5fff5d7g16/dffff7f7ff7f77ff7ffffffd77ffff77ff7fffffff77fffddg22/d",
  "ffff777fffffd7ffff7fff7dfffff5d7g22/55df7g18/d55fff7ffff7fffffffbg22/df5df79dg11/bddff",
  "5d7fffffffffbffffbg13/d5ff7g14/dfff5fdfffffdfff7d5ffffdg28/ddfffffd5ffffffff75d5ff75d7",
  "fffff7g10/dffff"]

/-- Packed bitset 28 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask28 : Nat := sunMask% [
  "ffffffbbbg47/bg16/bg17/bfffffbbg22/dffffddg58/dfffff7dg17/dg64/37g17/bg10/dfffff77g23/",
  "bg268/d57g15/5g13/5g29/7g22/55ffffdg23/dffffd57g17/7g39/dfffff55g23/dg29/bg11/bffffffd",
  "g11/dg34/bg17/bbffffbbffffbg23/bg47/dg16/55g17/3g149/7g35/7g53/7fffff7g270/7g27/7f5g33",
  "/7fffffffdg352/dg17/dg29/7g24/7g46/7g17/7fffff7g29/37g10/33fff7f7g17/bg28/7g12/bg16/bg",
  "16/bg18/bbfff7f7g10/7g34/33g17/b3g27/75fffff7g28/7fffffddg11/dg10/dg79/7g41/7g29/7g303",
  "/dg13/dg11/dfffdg19/dg23/dfff3g23/7g47/7g89/dg13/dfffffffffdf7g17/dffffd5ffffdg166/df5",
  "g16/bg22/df5fff9dg17/d7fffffffffbg18/dg22/dfdg11/5ffffdg28/ddfffffdg11/d5ffffd7g21/"]

/-- Packed bitset 29 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask29 : Nat := sunMask% [
  "fffbffdfdg15/dfddg28/bbg15/bg16/dbdffbfbbbfbg14/d9fffdffffddfff7g13/dfdf7fffffffffdg20",
  "/dffdffdffdg11/dfffffff7fdfffffffff7fffff7g20/5g11/7ff3f77fffffffffbg29/dfdfff57g15/bf",
  "ffffffbfffbg139/dffffff5g16/dfdg10/bbg22/ddg22/dg30/9fffffffff55g10/7ffff755dg10/ddg28",
  "/5dg16/dfffdddffff5ffff7f7g12/dfff5fdffd5dg51/dfffffdffdffd5g23/dg25/bffbbdg15/dg13/dg",
  "18/bg14/dbg17/bfffffbbbffbg13/dbfffffdg15/bg23/bfbfffffffffdf9g14/55g16/dbg10/73g13/9g",
  "123/5fff7fffff7g17/7fffffffffbg15/dg31/bfffdfffff5fbf3f7g13/bg268/7ff7ffffffffdg23/dff",
  "fffffff7g16/7ffffffff7ff7g259/dfdg21/dg29/dfdg15/dfffbfffdfffffffffdg25/bfff7g23/77ff7",
  "g43/7g15/7fffffff7fff7g25/37g10/33ffb777g17/bg28/3g12/bffffbg11/3g16/bffbf3g18/777ff7g",
  "42/37g15/7g27/bff77fff3f7dg10/bg23/bg11/bd9ffdfffffdfddg11/dfffffff3g14/7ff3g12/bff9f3",
  "g20/7ff7g27/dg10/7dg19/7g14/7ffbfffffffff9g245/dg52/dfffffddffffddg47/dff3fffffdg17/5g",
  "20/bg11/bffdg11/5g14/bg29/bg26/555dg28/ddffffffffdf7g17/dfffdfdffffdg112/dg53/d5dg16/b",
  "g24/dfff9dg16/ddg10/bffffbg13/dg22/5fdg11/dg33/ddfffffdfffffffff7g30/"]

/-- Packed bitset 30 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask30 : Nat := sunMask% [
  "fffbfffbfbg46/bbg15/bg17/bfffbffbbfbg15/bfffdfffffdfdg17/dfffffff7g35/7fdg185/bg35/bff",
  "fbg17/bg25/bg35/3fff7fffffff7fff7fffbg87/5g17/7fffff7fff7ff7g28/75ff7g25/dg23/dfdfff5f",
  "dg10/9g10/7g36/dffff1g25/bffffbg20/bfbg11/bfffbffdfffffdg22/bfffbffffffffdffffbfffbg13",
  "/bbg30/dg39/bg11/df9g33/bffffff7g17/dbfffffffbg14/9g23/bg11/9g11/dg11/dfffff9g11/bg26/",
  "7fffbg27/7fbg17/bfbg11/7g15/bfffffffff7fbg17/bg249/7g18/7ffffffff7f77g34/7ffffff5g299/",
  "bffffffdg27/dg17/dfffbfffdg35/bg21/77fffff7ffff7g41/7g23/7g29/3g11/3bffbf77ffff77g40/7",
  "g12/bg58/77g10/7g29/7fffff3g17/bbg32/7g29/7g21/dg13/7fffffffffdg41/9f3g20/7fffff7g23/d",
  "dg10/5g17/dg11/7ffbfffffbfffffffffbg245/df7g14/dg10/75ff7ff7g17/ddfffffffff75ff7f7ffff",
  "ffdg17/7g17/dg38/7g23/bg11/7fffffbfffffffffbfffffffbfffffbfffffbfffffffffbg11/dg10/5g3",
  "5/ddfffffffff77g17/dg10/d7g100/dg17/dg23/dg23/7fffffffff7fffffffbg29/dg33/bg13/dg71/dg",
  "23/dg22/"]

/-- Packed bitset 31 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask31 : Nat := sunMask% [
  "g56/bbg15/bg17/bfffbffbbfbg19/dfffffdg17/dfdf7g33/dfffffdfffdfffffffdfffffff7fdg15/7ff",
  "fffffffdfffffffff7g15/bf7g47/7g15/bg31/dfffffdg11/bg35/bfffbg17/bg11/bfdfffff9fffbfbg1",
  "13/b7fffffbffbg19/5g11/7fff7f55df7g38/5df7g14/dff7fddffff5ffffff7ff7fffffffffdfffddfff",
  "f5ddg58/ddfff5g23/dg29/bdg23/dg22/bg12/dffffbg17/bg24/dfffffdg23/7g16/bg11/9f9g33/bdff",
  "fff7ffff37g11/ddg123/dfff7g23/7fffffffffbg15/dfffbg11/7g15/bfffdfffff5fbfbf7g263/77g17",
  "/7ff7g32/dg10/7g15/7ffffffff7g286/dg29/dfffffffdfffffffffdfffffdfdg57/77fffff7ff7g43/7",
  "g15/7fffffff7g29/33g10/33ff3f77ff7ffffffffbg34/3g12/bff7fbg53/77g16/bg23/7fffff3g15/7f",
  "bg33/3g23/7g27/9fbfffffffffdf7fffffffffdfffffff3g17/3g14/dff3g20/7ff7g26/ddg10/5dg16/d",
  "g17/3ffbfffffffffdg249/77g23/dg23/dfffffddfff75df7f7g30/7ff7ffffffffddg59/bg29/bg41/dg",
  "10/7g35/ddfffffffff77g17/dfffffdffffdg29/77g10/7fffff77g46/7fffffdg17/d7g142/dg71/dg15",
  "/7fddg27/"]

/-- Packed bitset 32 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask32 : Nat := sunMask% [
  "fffbfffbfbg40/bfffffbffbfbfffbfffffffbfbg11/bfbfbfffbffbffbg19/ddffff5fdg16/5ffff77ff7",
  "f7g15/7fffffff7fffff75ff7f7fdffff5fffffdg160/7fbfffffffffbbbg15/73bfffffffff7bbffffbff",
  "bff3ff3fffffff7fbfbff7ffffffbf3fffffff37bfbfbg19/bfffffbfffffffff3fbf7fffffff7fff7g15/",
  "bf7g19/3fbg51/7g17/7fffff7fff7ff7fffffdg22/75ff7f7fdg10/ddf7g31/dfdfff5fdg10/b9fff77ff",
  "ff7fff7g13/73bfffdbffff7fbf7fffff7fdfdg23/bffffbg17/bbfffbg11/bfffbffffffffdg17/bfffff",
  "fffbffffffffdffffbfbfbffdg10/bbg34/bg13/9fffffffff75g10/9dg10/dfffff3fff7g14/7ffffffff",
  "7fbffffff7bg22/9ffbg14/1ffbff5ffffffff7ffbfffffbfffff3ff7ff9ffbffffffff5ff7ffffffffdff",
  "fffdff3ffffffff3g23/5dfff7f9fffffffff75g16/77bg10/7bffffdg10/77ffffffdffff7fffffdbffff",
  "fffff7fbg267/7g27/7f77g10/77ff7g19/7ffffff7ffffffff7g50/3ff7ff7g17/dffffffff7ffffffff3",
  "ff7g14/dfffffdfffffbfffff7fffffbg137/ddfff7g12/19fffdfdffffdff7ffffffffdffff77ff7fdfff",
  "ff73bfff7dffff5fbfbff7dffffdffffffffbf5g41/7fff7ff7g22/7fff7g19/7ffffff7g41/7bfffbfbg1",
  "6/7fffff7fffff3bfffbfffbffbbfffffffffbbbg13/bg44/3ffff1g17/5g35/73ffff7fffff3fffffdg11",
  "/bbg62/7g17/7g17/7fffffffffdfffffff7g32/99g46/bbffffdffffffbffffdffffffdg10/ddg10/bg26",
  "3/39fbf3g11/b9ffbffddfff75ff7ff3bffff9ffbffffffff9ffbf37ff3f75ff7f3fbffff5dfffffdf3ffb",
  "fffff3bfbg39/bf7g23/bg11/bfffffbfffff7fffbfbfffffffffbfffffffbfffffbg27/dfffffffff5ddf",
  "7g11/7ffffffffdg20/7f75g17/dff7fffffff57g23/7g16/d7g17/7ffffdffffff7g11/7g16/d7g16/dg2",
  "3/dddg31/7fffffff9dffbfffffffdfffbfffffff7dffffdfdg10/ddf3g17/bg13/dfffffdg35/dfffffff",
  "ff7g19/dg23/dg22/"]

/-- Packed bitset 33 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask33 : Nat := sunMask% [
  "fffffffbfbg46/bffbg13/bfbg11/bfffbffffffbffbg19/ddffffdfdg16/5fffff7g35/dffffffdffff5f",
  "ffffdg160/7fbfffffffffbbg17/7bfffffffff7ffffffbffbfffff7fffffff7fbfbff7ffffffbffffffff",
  "f77ffffbg25/bg21/7fff7g91/7g23/7fff7ff7fffffdg22/75ff7g49/dfdfff5fdg10/bdffff7ffff7fff",
  "7g13/73bfffffffff7fffffffff7fffdg23/bg27/bg11/bg12/dg17/bffffffffbg15/bfbffdg10/bbg59/",
  "dg11/dg20/7g32/7bg22/9g17/1g14/7g14/3ff7ff9ffbffffffff5ff7g14/dg11/bg24/dfff7f9fffffff",
  "ff7g19/bg11/bg23/dg11/bfffffffff7fbg267/7g30/7g10/77ff7g19/7ffffff7g59/7g23/dffffffff7",
  "g11/7g14/dg17/7g143/ddfff7g12/1dfffffdffffdff7g25/7fffff7dg11/7dffffdffffffffbf5g41/7f",
  "fffff7g22/7fff7g26/7g41/7bfffbfbg16/7fffff7fffff7ffffbfffbffbg71/7ffff3g59/7fffff3g17/",
  "bg81/7g17/7fffffffffdg41/bg47/bffffdg11/dffffffdg10/ddg274/39g15/b9fffffddfff75ff7ff7b",
  "g16/9ffbf7fff7f75ff7f3fbg11/dffffbfffff3ffbg65/bg11/bg11/7fffffbfffffffffbfffffffbffff",
  "fbg27/dg10/ddg13/7ffffffffdg20/7g20/dg10/57g23/7g17/7g17/7ffffdffffff7g28/d7g16/dg23/d",
  "dg32/7fffffffbfffbfffffffdfffbfffffff7dg17/dg20/bg13/dfffffdg35/dfffffffff7g19/dg46/"]

/-- Packed bitset 34 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask34 : Nat := sunMask% [
  "fffffffbfbg46/bffbg13/bfbg11/bfbfbfffbffbffbg19/dfffffdfdg25/7g39/dg171/7g11/bbg17/3g1",
  "7/bffbfffff7fffffff7fffbff7ffffffffbfffffff77ffffbg25/bfffffffff7fff7fffffff7fff7g91/7",
  "g23/7fff7ff7fffffdg22/75ff7g49/dfdfff5fdg10/bdffff7ffff7fff7g25/7fff7fffff7fdfdg23/bff",
  "ffbg22/bg11/bfffbffffffffdg26/bffffffffdffffffffbffdg10/bbg34/bg13/dg10/dg10/bg11/dfff",
  "ffffff7g25/bffffff7bg22/9ffbg14/9g23/bg11/9ffbffffffffdg11/dfffffdffbffffffffbg24/dfff",
  "7f9fffffffff7g19/bg27/7fffffffdg11/bfffffffff7fbg267/7g30/7g34/7ffffff7g286/7g12/3dfff",
  "ffdffffdff7g19/dfffff7fffff7dffff5fffbff7dffffdg10/5g41/7ffffff7g46/7g53/bg18/7g11/7ff",
  "ffbg78/3ffff1g53/7fffff7fffff3fffffdg11/bbg98/7fffffffffdg41/bg52/dg11/dffffffdg10/dg2",
  "75/7dg16/dfffffdffff75ff7ff7fffffdg11/dffff7fff7f75ff7f7ffffff5g17/7g44/7g35/bg11/7fff",
  "bfbfffffffffbfffffffbfffffbg27/dg10/ddg22/dg22/77g17/dg10/57g23/7g17/7g17/7ffffdg35/d7",
  "g16/dg143/dfffffdg35/dg29/dg23/dg22/"]

/-- Packed bitset 35 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask35 : Nat := sunMask% [
  "fffffffbfbg51/bfffbfffffffbfbg11/bfffbfffbffbffbg20/dffffffdg16/5fffff7g35/dffffffdfff",
  "f5fffffdg160/7g41/7g15/7fffffff7ffffff7g16/77g30/bg21/7g41/3fbg75/7fff7ffffffffdg22/75",
  "ff7fffdg10/dg34/dfdfff5fdg10/bdffff7ffff7g19/bfffdbffff7g11/dfdg23/bg27/bg11/bg12/dg26",
  "/bffffffffdffffffffbffdg10/bg60/dg11/dg20/7g14/7g17/7bg22/9g17/1fffff5ffffffff7g17/7ff",
  "9ffbffffffff5ff7ffffffffdfffffdg11/3g23/5dfff7f9fffffffff7g19/bg11/bffffdg11/7ffffffdf",
  "fff7fffffdbfffffffff7fbg267/7g41/7fff7g19/7ffffff7g59/3g23/dg35/dg17/7g148/7g12/3dffff",
  "fdffffdff7g19/dfffff7fbffffdg11/7dffffdg10/5g41/7ffffff7g22/7g30/7g41/7bfffbfbg16/7g16",
  "/bfffffffbfffffffffbfbg63/1g53/7fffff7fffff3g17/bg99/7fffffffffdg400/39fff3g11/b9fffff",
  "dffff75ff7ffffffff9g11/9ffff3fff7f75ff7f3fbffff5dg10/bfffffbg80/bfffffbfffffffffbfbfff",
  "ffffffbfffffffbfffffbg27/dg11/dg22/dg52/77g23/7g17/7g59/7g160/dfffffdg35/dfffffffff7g1",
  "9/dg46/"]

/-- Packed bitset 36 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask36 : Nat := sunMask% [
  "fffffffbg65/bg15/bfbfffbffbffbg27/dg65/dg171/7g30/7g10/7g12/7ff7fffffff7ffffff7fffffff",
  "f7fffffff77g40/7g11/7fff7g91/7g17/7fffff7fff7ff7g28/75ff7fffdg10/dff7g31/dfffff5fdg10/",
  "bdfff77ffff7g29/7g11/dfdg51/bg11/bfffbffffffffdg26/bffffffffdffffffffbg13/bbg59/7g32/7",
  "g14/7ffffffff7ffffffff7g23/9ffbg14/1ffbffdffffffff7ffbfffffbffffffff7ff9ffbffffffff5ff",
  "7g14/dff7ffffffff3g28/7fdfffffffff7g17/7g37/dg21/7g269/7g29/77g10/7fff7g19/7ffffff7fff",
  "fffff7g277/7g12/3ffffdffffffdff7g19/dfffff77fffffdffff5fffbff7dffffdg10/5g41/7ffffff7g",
  "22/7g23/7g53/bg18/7g11/3ffffbg17/bbg14/bg49/1g17/5g35/7fffff7fffff3g17/bg63/7g35/7ffff",
  "fffffdfffffff7g86/dg11/dffffffdg10/dg11/bg263/7ffff7g12/dfffffdffff75ff7ff7g17/dffff77",
  "ff7f75ff7f7ffffff7ffffffff7ffffffff7g44/7g35/bfffffbg11/bg17/bfffffbg27/dg11/dg45/75g1",
  "7/dg10/77g23/7g17/7g17/7g23/7g17/7g160/dfffffdg45/7g19/dg23/dg22/"]

/-- Packed bitset 37 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask37 : Nat := sunMask% [
  "fffffff77g16/7ff7ff77g16/7ff73g13/7fffff3fbffff7f77fffffffbfffbffbbfbg13/3fbfbfdfffffd",
  "g17/dfdfffffff7g27/dfffffffffdfdg13/7fdg15/7fffffffdfdf7g121/ddffffdfdfffffffffbbfffff",
  "dddg26/bbffbffbffbffdfdffffffbffffdfffdffbfffffff9bffbfbg35/3fb77fffffff7fff7g15/bf3g1",
  "0/7g32/3g21/7fffffff5g17/55ddff7fff7ff7f7g26/75fd7f5fd5fffffffffdf57fffffff57ffff77f77",
  "fffffffdfdfffd5ffff55dg10/99fff77ffff5ffdfff3bffffbg16/3f9ffff5ffff1fdffff7g18/bfff33g",
  "17/bffbfbdg10/bfffbffffdfffdfdg18/bfbfffbffffdfffdffffbffdbffffdffffffffbbg34/bg18/7f7",
  "ff77g10/bg11/9f9ffff7f77fffffffffdfffd5d57ffff57fbdfdfff7ffff37f7fffffffffd9f7ff9ffbg1",
  "4/1ffbffdf5fffff57ffbf7fffbffffffffbff9g11/5ff7ffffdfffdfdfffdff7ffffdfff3fffffff77g11",
  "/3fdfff7f5f9g12/77f7fd5ffffffff7fbg11/bfbg10/dffffff7fffd5fffff57fffbdffdffdff5fbfbf7f",
  "f7g10/bfffdg17/dfbfffdffdff7g23/dfbdff7ffdg14/dffdffffbdfffffdff5g17/5g131/77g17/7f5ff",
  "ffffff77g10/7ff77ffffffffdg10/7ff7fff5ff7ffff57ffffffff7g269/bg11/b9fffdffdffddfffffbb",
  "g11/bfbfddfffffdddffffffffdf9dbfffddfffdfdg15/bffbfffffffdfbfbg19/77fffff7f7ff7g17/7ff",
  "f7g10/7ffffffff7fffffffff7ffff77fffffff7fffff77f77g19/37g10/33ff7f77f7ff7ff7fff3ffffbg",
  "17/bbg10/7ff7bg13/bfffbg19/7fff7ff3ffffbbbg15/77f7ff7ff7ff7fb7ffbg13/bfff73b77f7fffff3",
  "ffffff7f7fffff7ffbbg22/3fff7fffff7g15/dg12/57ffff7g16/dfffffdfffffff7fffffffffd57ffff7",
  "7g16/77g11/7ff1ff3g20/7f7fff7f7g16/b7bffddffff3bf3ff5fdffffd5fffffffffdf5fffffffff3fff",
  "ff3f73fffffffff9f3g242/7ff7f77g11/ddfffffffff75ff7ff7g17/ddfff75df7f75ff7f7ffffff5ffff",
  "ffff7ffdfffff7fffff7ff7ffffffffddf7g21/b7fffff7fffff7fffff7g16/bfffffbg11/bffffff7ffff",
  "bg29/bfffffffff5fdg10/5d7ffffffffdff5g21/dddfff7f7ff75fdff7g12/df5ffddffff77g16/5dffff",
  "f7ffff77g10/57ffff77f7ffffffff77f7ffffffff7g12/7f5ffffffff7fffffd7f7fffffdfffffdffdg23",
  "/dg23/5ffdff7g11/bg11/9ffdbfffffff7ffdffdffdbg10/d7fdg15/bfffffff1fffbfdg25/dg25/7ffff",
  "fffffdfffffffffdfffffffdfffffff7fdfffffdg17/dfff7"]

/-- Packed bitset 38 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask38 : Nat := sunMask% [
  "g73/bfbg15/bfffbffbbfbg15/bfffdfffffdg27/7g37/dfdg303/7fbf7fffffff7fff7g91/5g17/5fffff",
  "7fff7ff7g28/75ff7f5fdg10/dg10/dg23/dfffff5fdg10/b9fff77ffff7g36/7ffff1fdg23/bfffbbg17/",
  "bffbfbg11/bfffbffffffffdg22/bfffbffffffffdffffbfffbg13/bbg59/7g65/7g18/bffff9ffbg14/9f",
  "fbg14/bfffffbg11/dg11/dg11/dfffffdg11/bg26/7f7f9g27/7fbg31/7fffdg11/bfffffffff7fbg17/b",
  "g249/7g18/7g10/77g34/7ffffff5g299/b9fffdffffffdg22/ddg16/dfbfbfffdffffdg30/bg21/77ffff",
  "f7ffff7g41/7g23/7g29/3g11/3bffff77ffff7ffffff3ffffbg29/7fffbg44/3ffffbg17/7g41/7fffff3",
  "g17/bbg32/7g15/dg13/7g35/7fffffffffdg40/1ff3g20/7fffff7g23/dg11/5ffffffdg10/dg11/3ffff",
  "fbffbfffffffffbg249/7g12/dg10/75ff7ff7g17/dg10/75ff7f7ffffff5g17/7g42/bg53/bg11/bg29/b",
  "g11/dg10/5dg34/dg10/77g17/dg10/77g23/7ffff7g11/77g16/77g34/7ffffff7g160/dg71/dg23/dg22",
  "/"]

/-- Packed bitset 39 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask39 : Nat := sunMask% [
  "g121/dfffffdg17/dfffffffff7g27/dfffffffffdfdg13/7fdg15/7fffffffffdf7g259/3fff7g95/7fff",
  "ffff5g17/55ffff7fff7g31/75ff7f5fdg10/dg10/57g18/dfffddffff5fdg21/5g31/dffffdffff5fdg46",
  "/bffbfbdg23/dg22/bfffbffffffffdffffbfffbg13/bg54/7fffff7g24/dg17/dfffffff7ffffffffdg11",
  "/7g11/ddf7g20/dg35/dg64/dfff7g31/7g33/7g11/7fffffffdfffff5fffff7g17/dg17/dg35/dg41/5g1",
  "49/77g17/7g10/77g23/dg10/7g15/7ffffffff7g286/dfffffdg23/dfffffffdfffffffffdfdfffffdg25",
  "/bg11/bg19/77fffff7g46/7fffffffff7fffff7fffffff7g41/33ffff77ffff7ffffff3g34/7fffbg13/b",
  "fffbg23/7ff3g22/77ffff7g11/bg23/7fffff3g17/bg27/7fffff7g29/7g21/dfffffdfffffff7fffffff",
  "ffdf7fffff7g17/7g11/7fffff3g20/7fffff7g23/ddg10/5ffffffdg10/dg17/3ff3fffffffffdf3g247/",
  "77g11/dg10/75ff7ff7g17/dfffffddfff75ff7f7g15/7ffffffff7fffff7ff7ffffffffddg129/5fdg10/",
  "5g10/dg24/ddfffffffff77g17/dfffffdg23/dfffff7ffff77g10/7g17/77g34/7g167/dg61/dffffffff",
  "fdfffffffdfffffff7fdfffffdg21/7"]

/-- Packed bitset 40 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask40 : Nat := sunMask% [
  "g121/dfffffdg27/7g37/dg15/7g17/7g271/7ff77fffffff7fff7g17/3g10/7g62/7g17/7dffff7fff7ff",
  "ff7g26/75fd7ffff7fffffffffdf7g14/77ff7g13/dfffff5fdg11/dfff77ffff7g29/3ffffff7ffff1fdf",
  "fff7g22/77g22/bg11/bfffbffffdfffdg20/bfffffbffffffffdffffbffdbffffdffffffffbbg59/7g31/",
  "77g14/7f7fffff77ffffffff7fffff7g17/9ffbg14/1ffbffdf5ffffff7ffbfffffbffffffffbffdg11/7f",
  "f7g10/dfffdff7ffffffff7ffffffff7g19/7fdg12/7g14/7g37/d7fffff7g14/7fffff7g17/dg17/dg41/",
  "7g20/dg14/5g149/7g20/7ffffffff77g10/7ff77g19/7ff7fff7ffffffff7g295/dffdfffdg22/ddg19/d",
  "bfffddfffdg52/77fffff7f7g20/7g23/7g14/7ffffffff7g29/7g11/3bffff77f7fffffffff3ffffbg17/",
  "bbg10/7ff7bg49/bg17/7ff7g32/7ff7ff7fffff3ffffffff7fffff7ffbg33/7g29/7g35/7fffffffffd5f",
  "ffff77g17/7g17/3g20/7f7fff7g23/dffffffff7ff5fdffffd5fffffffffdf7g273/7g17/dg10/75ff7ff",
  "7g17/dffff77ff7f75ff7f7ffffff7ffffffff7ffffffff7ffffffff7g34/7fffff7g11/7g41/7g44/5fdg",
  "11/dg34/dfffff7ffff75g17/dg10/77g23/7g17/7g17/7g23/7f7g15/7g160/dg51/7g19/dg23/dg22/"]

/-- Packed bitset 41 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask41 : Nat := sunMask% [
  "g121/dfffffdg27/7g53/7g29/7g259/7fff7g103/5g17/55ffff7fff7g31/75ff7g14/dg10/57g18/dfff",
  "dfffff5fdg15/7fffff7g29/3fdg11/dg49/bfbg24/dg26/bffffffffdffffffffbg13/bg90/7ff7ffffff",
  "fffdfffffdf7fffff7g14/7g14/7ffdg17/5fffffdffffffff7g20/dg11/7g20/7ffffffff7g46/7g11/7g",
  "59/7fffff7g17/dg17/dg77/5g17/7g131/7g18/7g10/77g59/7g286/dg29/dfffffffdg17/dg37/bg19/7",
  "7fffff7g76/77g34/3bffff77g11/3ffffbg17/bbg14/bg37/7fff7fffffffbg17/7fffff7g29/7fff7f7g",
  "47/3fff7fffff7g29/7g35/7g11/7fffff7g29/7fffff3g20/7fffff7g23/dfffff3ff7ff5g17/dg30/df3",
  "g260/dg10/75ff7ff7g17/dg10/75ff7g17/7ffffffff7g148/5fdg46/dfffff7ffff75g17/dg28/7fffff",
  "f7ffff7g11/77g16/77g23/7g178/dg61/dg17/dfffffff7fffffffdg21/7"]

/-- Packed bitset 42 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask42 : Nat := sunMask% [
  "f080f34c54f70300ff00ffff0401f35755ffffffff6f66g10/88ffffffff0005f344f4f726f2f7ffffff18",
  "4ff38888fb0108f3f44ff7f645f744ccf7444ef7676eff444eff644cf7555df7efeeffe66efffffffffdcc",
  "ff4eecff444cf7644cf746fcf76f7ef7444ff7444cf7444cf744cff7f64cf7ffffff9559f31159ff115bf3",
  "377bf7555df7bbfbfff3fbg14/5379fb515df31159f355fdff1f7bfbffffff5179f3f37bfffffffffbd9fb",
  "8888fa8ff8faffffff888afa8c88faccccfeaafaffeeeefffffffff99bfbefaafbaabffa888bfaecffff8f",
  "8afa8ccffa8889fa89c8faccccfeffa8fa0088f20018f2011cff00faf65519fbfffffffaaaff222affffff",
  "fffcccfe5f08ff0f0cf2ffffff4ffff60f0af20f4fff080cf20808f244ccf6f2f8fa1199f3f088f3ff08ff",
  "008af30408f344ccf7faaag15/9f9fbffffff000cf30008ff1ff9ff0f0af3444ff71008f31119f3446ff7f",
  "e4cf754d4f654dcf657d4ff5fdef654dcf6d4d4f6ffffff77f6fffffffffcdcfe56dcfed5d4f654d4f654f",
  "6f65ff6f654dff654dcf656fcf676f6f6fedcfe0f80f22040f21110ffffffff0f2ff24f44f6feeeff3222f",
  "ffffffff888fa52c0fa0004fa0100f2f4f0f6ffffff226ff20011f22f62f2444ff6f200ff1191f31399f3f",
  "555ff1113f31515f37777fffffffff333fffffffff9b9fb5319fbffffff5555f715f5f71ffff3115ff3fff",
  "fff1111f35555f7ff11f3a2a3f2ffffff8323fff523f28421f2f465f6aaabffaaag10/8a9fee22ffea227f",
  "2f021f2c4f5fe8ff3f3c4fff6c465f780f1f6ee67f6f221f6608ff26f0ff2430fff4f0ff2461ff2ffffffe",
  "aafff622g10/88ffa420ffa504ff2410fff55fff7cfcfff604ff2404ff2f00ff2eccffefa8ffa0180fa000",
  "1f22104ff0082f64f00fb7444f6aaaaff2222fffffffff8f8fa7664fe0f14f20000f2ffffffff02f2004ff",
  "20004f22222fffcccfef755f70f88ff0f00ff4f44ff0f02f20f80f2ff4cf6affaff2f2ag14/6f22ff0f84f",
  "20ff0f28ff8fe0f02f20f4ff25f11f38f00f24f44f6ff3af21c88f62622f2fd88ffffffff0500f2ffffffa",
  "eaag20/4600fa0c04f20422f20ff0fe0f02f204fff20400f28c9cfa4444f6ffffff4fc4f64444fef544fff",
  "fffff5444f64f44f6fffffff676fffffffffccefeff44fe4446f645f4f644f4f64f46f6fc4ff64444f6cc5",
  "4f6ccccfff777f7g120/88f8fab9f9fbabf8ffffffff8cfafbcffcfeaafaffaefafffffffff8fcfecefcfe",
  "aafeffecfcfefdf9ffffffffccfffe8af8fa88fcfacffcfefafafa20f2f388f8fa4574ffc022ff04f2f2cc",
  "ecfebaaaff2a2g10/cecfe5ff0fa0026f20020ff15f1f74f66f600fff20020f20130f24464fef230f2aaae",
  "ffbaaefaf726ff3337f36627fa6667f6aaafff22f6g14/6227fef226f2f226f22ffff62f27f2226ff266f6",
  "f6f226f2g12/62f2f2g18/7733f36666f6fbaeff6222g11/afa7333fb6227f26322ff66f2f66fe6f6627ff",
  "26226f2eafafb66e6f6f222f2439ff24644ff5744ff8a8aff2600f3g12/2226fffffffffa88fa4201fa16c",
  "4f2ffffff07f4f60f12f2226fffffffff8200f24644f6f22ff20c80f20d00f2fd00ffffffff2e22f26c44f",
  "6aeaaff2e22fffffffffc88fa4f02fa0d14f2fc44f6ffffff0f02f22e6ff2ffffff0c09f24cc4f6fef0f21",
  "191f311f1ff8988ff0056f24f04f34464f6baabff232g10/888fe6210faf004f2040ff6a6f2f62f02f2337",
  "ff7004ff2ffffffcc45ffff00ff11ffff10fffff10fff22ffff0fffff555fffeeffff666g10/a8fff42fff",
  "f000fff20ffff04ffff0f0ffff86fff402ffff01fff544ffff21ffff3f0f3f240f2f35ffffacafaff62f2f",
  "645f6faeafff373fffffffffacafafac8faf355f3f642f6f6f0f7ff5ff2fffffff640f2f240f2fffffff24",
  "0f20f90ff1f50ffffccff0f02ff1f1fff4fcfffefeeff2f22g10/a8ffdfcaff0f44ff0ff0ff0ff0ff4f02f",
  "fff4fff4f04ffff00ff4f44ffff02ff55d5ff64f4feffffffc45fff5444fe4444fefffffff666fffffffff",
  "cccfe564ffe5f55ff6444fe44f4fe4f46fe4e4fffccccfeccccfe6445feffc4fe81a3f2c547f68301ff80c",
  "3f38403f2fe67f6aaabg15/889fad241faffffff8001f294f1f68f43fa804ff28001f28409ffd4c5f6f281",
  "f24080fa88a8fa0150ff1113f31511f34445f6ffffff22f2g14/c6f0fa0014fa0002f2ccfcff0f02f2cccf",
  "fe0f02f20084faf465feff0ff2f8f0f3ffffff4100ff4002ff4620f2454ff6fbbbff6222fffffffffaaefa",
  "4200fa632ff25002f264f0ffcf8ff244cff650f0f2ffffff4444f6f208f2"]

/-- Packed bitset 43 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask43 : Nat := sunMask% [
  "f080f34444f70100ff00ffff0400f35555ffffffff6f66g10/88fbffffff0004f344f4f726f2f7ffffff00",
  "4ff38888fb0000f3f44ff7f644f744ccf7444cf7676eff444eff444cf7555df7efeeff666efffffffffccc",
  "ff464cff444cf7444cf744fcf76f6ef7444ff7444cf7444cf7444ff7f64cf7ffffff1159f31159ff115bf3",
  "377bf3555df7bbfbfff3fbg14/5359fb115df31159f355fdf71f5bf3ffffff1159f3f37bfffffffffbd9fb",
  "8888fa8ff8faffffff888afa8c88faccccfeaaaaffeeeefffffffff999fbefaafaaaaffa8888faccfffe8f",
  "8afa88cffa8888fa8888faccccfeff88fa0088f20008f20108ff00faf21519f3fffffffaaaff222affffff",
  "fffcccfe4f08ff0f0cf2ffffff0ffff60f0af20f4fff0008f20008f2444cf6f2f8f21199f3f008f3ff08ff",
  "000af30408f3444cf7faaag15/9f9fbffffff000cf30008ff1ff9ff0f0af3444ff70008f31119f3444ff7f",
  "64cf754d4f654d4f655d4ff5fd6f654d4f654d4f6ffffff76f6fffffffffcdcfe56d4fe54d4f654d4f654f",
  "4f65ff6f654dff654d4f654f4f676f6f6fedcfe0f80f20000f20100ffffffff0f0ff24f44f6feeeff2222f",
  "ffffffff888fa4200fa0004f20000f2f4f0f6ffffff226ff20000f22f22f2444ff6f200ff1191f31111f3f",
  "555ff1113f31511f37777f7fffffff333fffffffff999fb5311fbffffff5555f715f1f71ffff3115ff3fff",
  "fff1111f35555f7ff11f3a2a3f2ffffff8121fff023f28421f2f465f6aaabffaaag10/8a9fac22ffaa227f",
  "2f021f2c4f5f68ff3f2c4fff6c465f680f1f2e667f6f221f2408ff24f0ff2410fff4f0ff2440ff2ffffffe",
  "aafff622g10/88ffa420ffa400ff2400fff55fff7cfcfff404ff2400ff2f00ff2cccffefa8ffa0080f2000",
  "0f20100ff0002f20f00f24444f6aaaaff2222fffffffff8f8fa4644fe0f04f20000f2ffffffff02f2004ff",
  "20000f22222fffcccfef755f70f80ff0f00ff4f44ff0f02f20f00f2ff44f6affaff2f22g14/6f22ff0f04f",
  "20ff0f28ff8fe0f02f20f4ff21f11f30f00f24f44f6ff22f20480f22622f2fd88ffffffff0400f2ffffffa",
  "eaag20/4600fa0404f20400f20ff0f60f02f204fff20400f28c88fa4444f6ffffff4fc4f64444f6f544fff",
  "fffff4444f64f44f6fffffff666fffffffffcccfeff44fe4444f644f4f644f4f64f46f6f44ff64444f6444",
  "4f6ccccfff777f7g120/88f8fa99f9fb89f8ffffffff8cf8facffcfeaafaffaafafffffffff8f8facefcfe",
  "aafeffccfcfefdf9ffffffffccfffe88f8fa88f8facffcfefaf8fa00f0f288f8fa4564ff0022ff04f0f2cc",
  "ecfeaaaaff222g10/cecfe4ff0fa0024f20020ff15f1f74f66f600fff20020f20020f24464f6f220f2aaae",
  "ffaaaefaf326ff3337f32626f26666f6aaafff22f6g14/6226faf226f2f226f22ffff62f26f2226ff266f6",
  "f6f226f2g12/62f2f2g18/7733f36666f6faaaff6222g11/afa7333fb6226f26222ff66f2f66f66f6626ff",
  "26222f2eafafb6666f6f222f2028ff24644ff4744ff8a8aff0600f2g12/2222fffffffffa88fa4200fa020",
  "4f2ffffff06f0f60f02f2226fffffffff0200f24644f6f22ff20c80f20c00f2fd00ffffffff2e22f24c44f",
  "6aeaaff2e22fffffffffc88fa4f00fa0c04f2fc44f6ffffff0f02f22e6ff2ffffff0c00f24c44f6fef0f21",
  "191f311f1ff8988ff0002f20f00f24444f6aaaaff222g10/888fa4200faf004f2000ff226f2f60f02f2337",
  "ff3000ff2ffffff4444ffff00ff11ffff00fffff10fff22ffff0fffff555fffeeefff666g10/88fff42fff",
  "f000fff00ffff04ffff0f0ffff04fff000ffff00fff444ffff20ffff2f0f2f240f2f34ffffacafaff62f2f",
  "644f6faeafff373fffffffffac8fafac8faf355f3f240f2f6f0f6ff4ff2fffffff240f2f240f2fffffff24",
  "0f20f80ff0f00ffffccff0f02ff1f1fff4f4fffefeeff2f22g10/88ffcf88ff0f04ff0ff0ff0ff0ff0f02f",
  "fff4fff0f00ffff00ff4f44ffff00ff55d5ff44f4feffffff444ffe4444fe4444fefffffff666fffffffff",
  "cccfe464ffe5f55ff4444fe44f4fe4f46fe444fffccccfeccccfe4444feff44fe8081f2c445f68101ff800",
  "3f28401f2f667f6aaabg15/889fac201faffffff8001f284f1f68f03f2804ff28001f28001ffc445f6f201",
  "f20080f28888fa0100ff1113f31511f34444f6ffffff22f2g14/42f0fa0004f20000f2ccfcff0f02f2cccf",
  "fe0f00f20000f2f444f6ff0ff2f0f0f2ffffff4100ff4002ff4400f2444ff6fbbbff6222fffffffffaaafa",
  "4200fa622ff24000f244f0ff4f0ff2444ff640f0f2ffffff4444f6f200f2"]

/-- Packed bitset 44 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask44 : Nat := sunMask% [
  "f5dff7dd5df7ffffffbbffffd5ddf7ffddg22/b9ffffffff9b9fffffffffbffbf7ffffff995ff3d9bbfbb3",
  "3bf3f55ff7ffddfffdfffffdfff7g13/dfdf7g30/dffdffdffdg11/dfffffff7ddfff7dffff7ddfff7ddff",
  "fffffdfffffffff75ff3ffffff7f7ff3f77fffffffffbg23/dfffff5fdfffffffffdfffff3f7ffbg25/bff",
  "fbfdfffb9ffffbffffffbbfffbg31/9fffbffffffbbg22/9dffffd9fffb99ffffddfffffffffbfddffbf55",
  "g16/dddg11/bfff7g16/dfddg20/7f5fffffffff593fff1f19fbfffffffbf9fbf5dff7f5ddf7ffffff7fff",
  "f7755df7g38/5dg11/dff7f5ff7555ffff57ff75f5ff7d57ff7ffddfff5dfffd5ddg14/7fffffffddfffff",
  "fff7g17/dfddffdffdffffffffddg10/d5ffff75fffffffdff77ffffffddffffffffb1dbg14/5fffffffdf",
  "ffffffff33bbfffffffffb9bffffffff3f9g10/dfbffffffff33fffff1bbff3fffff55dfffffdbfff5dfff",
  "dfd9ffffffff737ffff75dg15/37bfffffffff9f9ffffddg14/ddfdff7fffff515fffffffff5159ff555df",
  "fffdbg123/5fff7fffff3ffffff7ffffff7fff7g12/73g11/9fffbdg17/dffff7fffffff1fff7f1fff3f1f",
  "ffffdfffffbfffff7ffffd1f9ffffffffb3ffffdffdfffdfdffffffffb3fbfffffffff9f9fffffdff9ffdg",
  "17/bff91ffffddg11/dfdfffffdg123/dfffff77ff7g12/557df7g30/dfddff7g11/dffdff7f7ff7ffffff",
  "557ff7ffffff575df7g247/dfffbfbg17/dg13/bfffffbfffffffff9fdfffffffffbg11/df9fffffffffdg",
  "13/dfbfffdfffbfbfbf5g23/5fff7fdfdg29/dffff7g17/7ff7d5fff7ffffffd57df7ddg16/bbbffbfffff",
  "f733ff3777fffffffffbfbfff3g24/bbfffffffffbffff73f3ff3337ff3fffffff3g21/3g18/777ff7g12/",
  "73bbg11/bffffffff7b3g12/bff7ffff77b7ff7733ffbffffff77fff7fffbfbf7dff3d7dg10/bbfff775df",
  "7g12/73g11/b99fbdffdff5fddffffffffdffdf77ffff37f7fffffffffd31df3f75df7fffffbfdfff3g18/",
  "7f7ff7fdfdg21/dbdfbffffff3f3dg14/3f3bf73f7ff3ffffff3d39fbfdfdf7fff9fbg126/99g10/bbffff",
  "dffffffddg23/9fffdfffff9b9fffffffff9dffffbffffff9ffffd9bfffff9fffdddffffbfffff7fffff75",
  "df7g14/7ff7ffddfffffffff77g11/dfffffddffffddg13/7g19/75df7ffffffffddffffdfff9f5fffffff",
  "ff3f7fff5f7fffffdfffffffff3f7bg11/bffdfdfffff5fffffffff9ffbff7fdbffff5fff5f7fffffdfff5",
  "f5fffffdbfffffffff5fdg10/7fff555dfffdfdg21/dddffdfdfff5f7g17/dfff5f5fffddffffddddff755",
  "dffffddfffffff7ff7ff7g17/7g25/dg22/ddffffff7fffdf7ff7fd7ff7dd7g136/dg16/7fffff57fdf7ff",
  "dg29/ddg15/dfdfffffff775fff755fff7ffffff55fdfffffdff"]

/-- Packed bitset 45 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask45 : Nat := sunMask% [
  "ffffffdfdfffffffffbbg36/b9g33/bdffbfbfbfbbbbbg10/ddg13/7g48/dffdffdffdg11/dfffffff7fff",
  "ff7fffff7g26/5ffbffffffff7ff3g12/bg23/dfffffdfdg15/3ffffbg25/bfffffffffb9ffffbffffffbb",
  "g70/9g11/bbg15/bffffffff5g30/bg20/dfddg22/dg10/b7fffbf7bg11/9fff7fff7f7fff7g56/5dg19/7",
  "df5ffff7ffff7f7ff7ffffffffddfff7ffffd7dg24/dg32/dffdg56/b3dg34/bbbg11/bg32/33fffff3bbf",
  "f3g13/dbfff7ffffdg36/bg11/bf9g23/dff7fffff53g10/73g13/bg123/7fff7fffff3g31/bg11/bffffd",
  "g30/3fff7f3fff3g13/bg306/ddg17/dff7ffff7ffffffff7ff7g263/bg33/bg17/dg23/dg35/bfbf7g31/",
  "dg55/7d7fff7fffffff77ff7g31/33ffbg14/bg51/737ffbfffffff7g21/bg62/7g15/7ffff77g26/bfbf7",
  "fff3f7dg10/bbg22/bg11/bf9ffdfffffdfddg11/dff7ffff37f7g11/3ff7g11/bfffff3g27/dg23/dg10/",
  "7dg14/7ffff7g12/7f3bg11/9fbg273/dg22/dfffffddffffddg46/ddffffffffdf5g48/bffdfdfffff5g1",
  "5/7fdbffff5g24/bfffffffff7g25/dg22/ddffffffffdf7g21/5f5g23/dffffffff7ff7ff7g78/dffffff",
  "f7g204/dg17/dg35/dff"]

/-- Packed bitset 46 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask46 : Nat := sunMask% [
  "g33/dg22/b9g33/bfffbfffffffbbbg11/dg13/7g51/dg17/dfffffff7fffff7fffff7g26/5g14/7g62/7g",
  "28/bfffffffffbfffffbg91/bg15/bffffffff5g30/bfff7g19/dg22/7g11/7fffff59g11/bfff7fff7f7d",
  "ff7g77/7ff5ffff7fff7ff5ff7ff7ff7ffddfff7fffff7g108/dg10/bdg47/9bg33/bg18/dfffffdbfff7g",
  "41/77g10/bffffffddg27/35g10/37g11/dbg123/7fff7fffff3g31/7g47/3fff7f7fff7g13/bg11/bg47/",
  "bf9g29/bfffbg25/dg203/dffff7ff7g11/7ffffffff7df7g285/bg77/bfbf7g31/dg34/7g17/7ff7g13/7",
  "7ff7g137/bg37/7g24/3g20/7fffffff77g10/7fff7fffbfff7fff3f7dg34/7g11/bfbg31/3g14/9ff7f7f",
  "ffffffffbfffff3g27/dg23/dg10/7g17/3ff7ff7ff3ffffffff7g12/dfbg247/75ff7g50/ddg39/77ff7f",
  "fffffffddg10/5g35/7g17/dfffff7g17/dfffff5fffff7fffffdfffff5fffffdg128/7ff7ff7g74/7ffff",
  "f7ff7fffff7ff7g197/ddg17/dg38/"]

/-- Packed bitset 47 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask47 : Nat := sunMask% [
  "fddffffddg10/bfffffdddg63/9dffbfdfffffbbffbffffffffddfffdfffffdfff7g13/dfdf7g33/dfffff",
  "dg19/7fdg15/7fffffffffdfffffffff7fffbg11/bf7g63/bg25/bfffffdfffbfffffbfffffffbg35/9fff",
  "bg31/dfffffdfffffbg15/bfddfffffdg16/ddg59/dg11/7fffff3g16/5dff7f5fff7g11/7f55df7g38/5d",
  "g19/7fddffff57fffff7ff7fffffffffdfff5dffff7g25/dg29/dfffffdg27/dg18/ddfffffffff3dg23/d",
  "g35/dg22/bg24/dffff5dg23/5dg15/bg11/9fdg33/bdg10/37g11/dg124/5fff7fffff3g13/7fff7g25/9",
  "fffbg23/7fffffff9fffff5fffff7g11/bg31/dg27/dfdfffffdfffffdg27/dg19/dg148/7ff7g32/dg26/",
  "7ffffffff7g266/bg19/dg29/dfdg21/dfdg25/bg11/bf7g27/7g59/7g13/77ff7g19/bbffbfffffff33ff",
  "ff77g11/bg47/bff3fbfffbg49/77ff7g13/bg24/7g20/7fbg30/dff3ffdg11/bfffffdff7g26/ddfbffff",
  "ffffddg11/df7fffff3g14/bff3g11/bfdfff3g20/7ff7g25/dfdg10/7dg34/3ffbfffffffffdfbg241/7f",
  "ffff77ff7g20/ddg28/ddffffddg13/7g19/77ff7ffffffffddg129/5fdg10/7ffff55dfffdfdg21/dddg1",
  "0/7g17/dfffffdg23/dffffffff7ff7ff7g17/7g49/dg17/dg143/dg25/dffffdg30/dg17/dfffffff7fdf",
  "ffffdg22/"]

/-- Packed bitset 48 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask48 : Nat := sunMask% [
  "f7fffffd7ff7g45/dg39/dg19/dfffffffffdfff7g51/dg25/7fdg25/dfffffffff7g107/bfffffffffbff",
  "fffbg79/dfffffdfffffbg15/bfffffff55g34/7g53/d7fffff3g10/bfffff7fff7f5fff7g56/7dg11/dff",
  "fffff7fddffff57fffff7ff7ffffffffddfff7dffff7g24/ddg35/dg21/dfffffdg18/ddfffffffff9dg23",
  "/dg22/bdg22/dg11/bfffffdg18/dfffffdg52/9fdg21/dfdfffffffff9dg10/bg137/7g41/7g11/dfffbg",
  "31/9fffff5fffff3g11/bg11/dg23/dfdg21/dfdg11/dg27/dg19/dg184/dg18/dfffffff7g277/bg47/dg",
  "23/dg39/bf7g66/7g20/7g13/77ff7g19/bbffbffffffff7g17/bg47/bffbfbfffbg29/bg37/7g24/7g20/",
  "7g31/7dff3f7dg34/7g11/bfffbg29/3g14/bff7g11/bfffff3g51/dg10/7dg34/3g12/dfbg176/dg34/9g",
  "12/bg10/bg11/77ff7g20/dg29/ddfffffdg33/77ff7ffffffffddg10/7g89/7g28/5g12/7g10/dfdg21/d",
  "ddg10/7g23/dg23/ddg10/7ff7g67/dg17/dg174/dg29/ddg17/dfffffffffdfffff5g22/"]

/-- Packed bitset 49 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask49 : Nat := sunMask% [
  "fffffffe7ff7fffffffeg13/dg22/bdfffffffff83g10/eg11/b7ff3fefffffb3ffffdfff7fffdffffffff",
  "fefff7fffffffeg35/dfdfffffdg17/dfffffff7fdfff7fcfff7fffffffdfff7g14/7ff7g11/7g37/b7fff",
  "fd7g17/7g28/bg83/dg11/dfffffdfffefffffefdfffeg13/ebg28/afffffeg11/eg36/dffffcdffff99ff",
  "ffcfffffag91/ef7fd5ffffc5cf7ff7ff7fc7ff7feddg13/7g43/ddg10/dg23/dfffffffff7fffff7fffff",
  "7ffdg10/a7g24/efffefffffef7fffffffffa9ffffafefffcg11/cfefffffffffb7ffffc77fffffffffddf",
  "fffa9g60/dffffddg27/9dg10/9bg11/bg146/6g14/bffffe7g10/dfffbfffffffa7g22/9dff3fc5ff6f81",
  "ff6fddffefa9ffefffffffabg22/cfcg21/8fcfbfefeffffbg17/9efbf9dffffcdcfefabffffcfcfeffddg",
  "160/bg22/e9efffeg13/cffff56f7fffffffff4f7febffffed4f7g17/eg21/dfffffffffeg19/dfffeg11/",
  "dfcfefffefffdfffffcfdfefefffefcg137/bg31/eg15/dg23/dg11/dfffffffefef9fffefffefefbfffbg",
  "31/eg12/7g22/a7g17/77f7fbfffbfffffffb37f6fefffefafffag151/efffffbfefffe77g15/b3ffffa3g",
  "12/efffff6f7ffffffff77f7fffffffef6f7fafefffffffffeg11/eg35/afffbfabg23/bff3g14/9ff6fed",
  "ffffebffaffffffffbffag19/effffffbfffff7g10/efdfbff1efffd7g17/1ff3ff7ff3fffffffc1g12/df",
  "bg19/e7g12/dfffbbfffff7g11/bffffb1dfffcg11/efefefff7f3fb7ffffcfff6fffffffc57g63/b9ffff",
  "bfffff9bg22/9g11/99ffffddffffbg11/b7g28/afeg15/bffffffddg15/efcg17/efffa5g10/adcg10/7g",
  "35/7g11/bfffffdfffff7g17/1fffff5fffff5fffff1fffff5fffffdg22/e7g10/dfcg21/cdcg10/7g23/7",
  "ffffefffefcfdfefc55feffddg13/6fffffffefff7fffffffefffffag17/afffffag17/dfffefffffffbff",
  "f3fcfff7fcg11/afffbg151/dg12/7g10/efeffffdcg15/cfcfffffffffdfffffdf5g15/effff"]

/-- Packed bitset 50 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask50 : Nat := sunMask% [
  "g131/7g45/dfffffdg17/dfffffff7g11/7g11/7g14/7ff7g11/7g62/7g190/bg65/bdg10/bg93/7ff7fff",
  "fffff7ff7ff7ff7ff7g122/dg10/b7g36/7g10/dg34/b7fffff77g10/dffffb9g65/ddg39/bbg173/bffff",
  "f7g46/bdff3ff7ff7ff5g22/bbg24/dg21/bfdg28/dffbfbdg23/ddg203/dfffff7f7fffffffff7f7fffff",
  "ffff5f7g253/bg107/bfffbg86/77f7fbfffbfffffffb37f7g177/7g41/7f7ffffffff77g11/7f7g61/bg3",
  "0/bff3g14/9ff7ffffffffbffbffffffffbffbg45/dg28/3ff7ff7ff3ffffffff7g12/dfbg38/bg50/bg15",
  "8/7g53/ddg40/7g11/ddg10/7g35/7g17/dg23/9fffff5fffff7fffff1fffff5fffffdg134/7g43/bg39/3",
  "fffff7g13/bfffbg182/ddg17/dg17/7g20/"]

/-- Packed bitset 51 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask51 : Nat := sunMask% [
  "g11/7g67/eg15/7feg11/dfff7g61/dfdfffffdg17/dfffffff7g11/7fffffffdfff7g17/7g50/7g23/7g1",
  "40/eg221/7ff7ffffefef7ff7ff7fe7g20/7g43/ddg34/dg15/7fffff7ffdg10/ag25/efffffffffeg11/a",
  "dffffefeg15/cfefffffffffbfffffcg12/dffffa9g65/ddg39/bbg173/bg52/9fff3fddffffddg22/abg2",
  "2/cfcg27/efeg22/dffbf9dffffddcfffabffffffefeffddg183/efeg17/cfffff7f7fffffffff4f7fefff",
  "ffefcg19/eg31/eg35/dfcfefffffffdfffffcfdfefffffefcg231/eg11/eg285/eg22/7g36/7g15/efeff",
  "fffffffeg47/afffffeg24/bff3g14/9ff6fedffffefffaffffffffbffag19/effffffbg16/effffff7eg2",
  "2/3ff3ff7ff3fffffffe7g14/bg33/dffffbg24/dg15/efefefffffbfffffffcfffefffffffdg138/7g54/",
  "dg40/7g11/dcg10/7g35/7g17/dg23/9fffff5fffff5fffff1fffff5fffffdg154/eg23/ag23/dfffeg11/",
  "3fcfff7fcg11/afffbg175/efeffffddg15/cfcg15/df5g15/effff"]

/-- Packed bitset 52 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask52 : Nat := sunMask% [
  "g67/dg41/dg65/dfdfffffdg17/dg27/dg71/bfffffdg47/bg83/dg11/dfffffdg11/dg18/bg83/dg11/9f",
  "fffdfffffbg191/dg48/dg10/bg47/bdg22/dg11/bfffffdg11/ddfffffdg60/dg33/9dg185/bg16/dg35/",
  "9dffffdfffff99ffffdfffffbdg34/dfdg21/dfdg28/dfffffdffffdg11/dfdffffddg184/dg18/dffffdg",
  "23/ddg255/bg47/dg23/dg35/bfffbg67/bg23/bfffbfffffffbg11/bfffbg182/bfffffbg106/bfffbfbg",
  "27/bg14/9fffffdffffffffbg57/dffffbffffdg18/9ffffffffbfffffffd9g12/dfbg38/bg23/bg26/bg9",
  "7/9bg22/9g11/99ffffddffffbg67/dg40/dg11/ddg88/bg17/bg46/dfdg21/dfdg45/dfdfffdddffffddg",
  "81/dg17/dg204/ddg17/dg15/dg22/"]

/-- Packed bitset 53 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask53 : Nat := sunMask% [
  "fffffffeg71/eg29/dg65/dg25/dg27/dg71/bg137/dg11/dfffffdfffffffffeg20/bg83/dg10/99ffffd",
  "fffffbg240/dg10/ag35/eg11/adg22/cg11/bfffffcg11/dfffffadg266/eg14/bffffeg47/9dffffdfff",
  "ef89ffefffffeg13/abg22/cfcg52/9ffff9dffffcfcfffabffffffcffffdg204/cg17/cfffefffffefcg3",
  "99/eg59/bfffbfffffffbfffffefffefbfffag159/efffeg17/bbg52/afefffffffffeg47/afffbfbbg26/",
  "bg14/9ffefefffffffffag11/eg19/eg54/dg30/dg40/bg23/bg16/efefefffffbfffffffefffeg109/9g1",
  "1/99ffffdfffffbg85/dg22/dg11/ddg88/bg17/bg46/dfcg21/dg47/dfffefcfdg39/eg23/bfffffbg17/",
  "dfffefffffffbfffffcfffffdg11/ag244/"]

/-- Packed bitset 54 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask54 : Nat := sunMask% [
  "g121/dfffffdfff7fffffffdfffffdfffffffdf7g21/dfffffdfffdfdg19/7fdg15/7fffffffffdf7fffff",
  "ff7g17/7fffff7g11/7g17/bfffff7g47/bg125/d9ffff99fffff3ffff7fff7fddg16/7g42/dff7ffdffff",
  "d7fffff3ff3fffffff3fffbfffffff5fff7g11/7f55ff7f7fff7g31/55ffffffdfffffdffffdff7fffffff",
  "57ffff77ff7ffffffff7df7fddffff7ffffffdg10/7fffff7fdg28/ddfffdddfffffdg21/dfffff7g12/dd",
  "ffffbffff3dfffffdg17/dg10/3bg10/9g12/dg10/dg11/bfffffdg18/dffffddffbfbdfffff5g11/5ff7f",
  "77g10/37g10/9fdfbfffffbfffffffffdfffdfdf7fffff3fbdffbfffffff37g11/7ff3g14/7fffff7ffff7",
  "fff7f77ff7g31/77g20/7fffffff77ffff7fff7fffffff77ff7fdg23/7g35/bg29/9fffff5fffff7g11/bf",
  "ffffdfffffdfdfffffffffdg13/dfffffffff7g11/dfdg11/dg27/dg17/7fdffffdfffff5fffff5dg17/dg",
  "10/7g23/ddg11/dffffdg17/7g11/7fffffdffff77ff7fffdg10/7ff7g32/dffffffdf7fffffffffdfffff",
  "ff7ffffffff7g266/bfbg17/dfffffffdg21/dfdfffffdg11/dfffdfdg25/bg11/bg14/7ffff77ffffffff",
  "7g37/77ff7g11/7fffff7g13/77ff7g26/3fffff7ffff77g11/bffff3g17/bbg14/bfffff7fffff3fbfffb",
  "f7g47/77ff7f77fffffbffff3g17/bfffff77g14/7fffff7fbg11/bg11/37ff7fffffbffdfffffdfffffdf",
  "ffffdg29/dffbffffffffdff7g11/7fffff3g14/bff3g11/3fdfffbg20/7ff7ff7g23/ddffffbffbfd5dff",
  "fffdg10/dg17/3ff3fffffffffdf3g127/9ffffffbg52/ddg10/dg11/9fffffdfffffbbg10/bg11/77ff7f",
  "fdfffffdg11/5df7fffffff77g17/ddffffddg11/df7fffff7ffffffff7ffff77ff7fffffff7ddg129/5fd",
  "g10/5ffff55ffff57dfffffffff7g11/dddg10/5dg11/dffffdfffffdg23/ddfffffffff55ff7ff5ffff5d",
  "ffff55ff7g26/dg22/dfff7g13/dg18/dff7g121/dfffbfffffffffdfffffffff7fffff5fff7g23/bfbfdf",
  "bg15/dfffffffbfdfffff5g17/3fff3"]

/-- Packed bitset 55 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask55 : Nat := sunMask% [
  "g121/dfffffdg17/dg65/dg143/bg251/dg17/ddg41/dg17/dg10/dg19/dfffddg30/dg29/dffffddg46/d",
  "dfffffffffbdg23/dg22/bg12/dg22/bg24/dg29/dg16/bg11/9fdg21/dfdfffffffffbdg10/bg137/dg89",
  "/dfffffdg23/dg17/dg35/dfdg11/dg27/dg19/dg184/dg302/bg19/dg29/dfdfffffdg15/dfdg25/bg11/",
  "bg158/bffffbg33/bg11/bfbfffbg67/bg47/bg33/bg53/bg29/bg17/bg11/bfdfffbg50/ddg10/ddg16/d",
  "g17/bffbfffffffffdfbg260/dg11/ddg28/ddffffddg46/ddg129/dfdg10/dg10/dfdg21/dddg10/ddg16",
  "/dfffffdg23/dg22/dg59/dg17/dg143/dg61/dg17/dfffffffffdfffffdg22/"]

/-- Packed bitset 56 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask56 : Nat := sunMask% [
  "g139/dg71/dg89/bg53/bg131/ddg83/dffffdffffffbg10/bg157/dg28/ddfffdfdg46/dg46/bg11/9g35",
  "/bfffffdg18/dg11/dg46/9fdg23/dfffffffffbdg208/bg29/9fffffdg17/bg11/dfdfffffffffdg13/dg",
  "21/dfdg11/dg27/dg204/dg18/dg333/dg51/bg170/bg22/bg27/bfbfffbg67/bg17/bg29/bg23/bg12/dg",
  "11/dg35/dffbg29/bg14/bffbg11/bg56/ddffffbffffdfdg16/dg17/bffbfffffffffdfbg187/dg23/9ff",
  "fffdfffffbbg10/bg24/dg11/ddg28/ddg52/ddg129/dfdg10/dg10/dfdg21/dfdg11/dg11/dg10/dg23/d",
  "dg99/dg205/dg17/dg15/dg22/"]

/-- Packed bitset 57 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask57 : Nat := sunMask% [
  "g145/dg41/dg23/dg89/bg53/bg131/bg137/ddg40/dg18/dg10/dg19/dg35/dg29/dfffdfffffffdg51/b",
  "ffffffdg17/dg58/bg24/dg29/dg48/dfffffdg10/dg286/dg77/dg527/dfffffffdg21/dfffffffdg17/d",
  "g172/bg23/bffffbg17/bg15/bg13/bfffbg139/bg93/bg29/bg56/dg10/dg18/dg30/dg256/dfffffdg11",
  "/dg29/ddg52/ddg129/dfdg45/dg25/dffffdfffffdg23/dg302/bfbfdfbg15/dfffffffbfdfffffdg21/b"]

/-- Packed bitset 58 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask58 : Nat := sunMask% [
  "g301/bg53/bg149/ddg70/dg17/bg157/dg29/dfffdfdg93/bg47/bg54/dg28/9fffbg21/dfffffffbfbdg",
  "208/bg29/bg23/bg23/dg13/dg21/dg13/dg27/dg91/dg11/dg423/dfffffffdg21/dg25/dg196/bffffbg",
  "17/bg27/bfbfffbg85/bg53/bg24/dfffffdg62/bg29/bg56/dg10/dfdg16/dg30/dg189/dg23/9fffffdg",
  "42/dg11/dg29/dg232/dg30/dfffffdg47/dg35/dg40/dg205/dg17/dg15/dg22/"]

/-- Packed bitset 59 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask59 : Nat := sunMask% [
  "g183/dg17/dfffffffffdg17/dfffffffdg33/dg29/bfffff9g47/bg216/dffffdffffff9ffffdfffffbg1",
  "57/dg28/ddfffdfdg35/dg10/ddg45/bg11/9g11/dg11/dg11/bfffffdg11/dffffffdg58/9fffffbg17/d",
  "fdfffffffff9dg185/bg22/bg17/dg11/9dffffdfffff99ffffdfffffbdg22/ddg10/dfdg21/dfffbfffff",
  "ffffdg16/dffffddffffdfdfffffffffdfdffffdg72/dg11/dg17/dffffddg76/dffffdfdg11/dffffdg12",
  "/dfffffffffdfdg281/dg21/dfffffffdfffbg11/dfdg17/dfff9fdfbfffdfffbg71/bbg22/bfffbffffff",
  "fbfffbfffffffbfffbg158/bffffbbg16/bfffffbbg26/bg19/bg24/dg22/bg11/bdffbfbg27/bg13/b9ff",
  "bg11/bg56/dg10/dfdg16/dg22/dfffffffdg40/bffffbbg16/bbfffffbg17/bffbg97/9bg22/9fffffdff",
  "fff99ffffdfffffbg24/dg12/dg28/ddg17/dg22/dg11/ddg88/bg17/bg34/ddg10/dg23/dg23/dg23/dff",
  "fffdffffffdg82/dg17/dfffffdg167/dg30/ddg17/dffffdg10/dfdg20/"]

/-- Packed bitset 60 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask60 : Nat := sunMask% [
  "g211/dg17/dg71/bg53/bg216/dffffdffffff9ffffdfffffbg157/dg28/ddfffdg37/dg11/dg45/bg11/9",
  "g23/dg11/bfffffdg11/dg65/9g23/dfdfffffffff9dg185/bg52/9dffffdfffff99ffffdfffffbg35/dfd",
  "g21/dg41/dg11/dfdg190/dg18/dg676/bffffbbg16/bg53/bg24/dg22/bg17/bg27/bg13/b9ffbg11/bg6",
  "7/dg18/dg22/dfffffffdg40/bffffbbg17/bg23/bffbg97/dg23/9g11/99ffffdfffffbg24/dg41/dg41/",
  "dg155/dg10/dg23/dg47/dfffffdg89/dg17/dg173/dg30/ddg17/dg15/dg22/"]

/-- Packed bitset 61 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask61 : Nat := sunMask% [
  "g201/dg99/bg53/bg216/dg16/dfffffbg191/dg107/bg11/dg23/bfffffdg11/dg91/dfffffffff9dg185",
  "/bg52/ddffffdfffff99ffffdfffffbg35/dfdg52/dffffddffffdg11/dfdg89/dg22/dg77/dffffdg13/d",
  "ffffdg22/dfdg435/bg23/bfffbfffffffbfffbfffffffbfffbg158/bg22/bfffffbbg46/bg24/dg40/bg2",
  "7/bg13/b9ffbg11/bg67/dg18/dg30/dg40/bg22/bbg26/bg97/9bg22/9g11/99g10/bg24/dg83/dg101/b",
  "g52/ddg10/dg23/dg47/dfffffdg107/dfffffdg256/"]

/-- Packed bitset 62 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask62 : Nat := sunMask% [
  "g301/bg53/bg216/dffffdffffffdffffdfffffbg186/ddfffdfdg93/bg47/bfffffdg11/dg65/9g25/dff",
  "fffffff9dg185/bg53/dg60/dg35/dg27/dg11/dfdg77/dg11/dg22/dg408/dg47/dg29/dg363/bg24/dg6",
  "8/bg14/dg14/bg67/dfdg16/dg22/dfffffffdg40/bffffbbg17/bg26/bg97/dg23/9fffffdfffffddg10/",
  "bg24/dg41/dg208/dg23/dg47/dfffffdg107/dg205/dg17/dg15/dg22/"]

/-- Packed bitset 63 in the quad geo6r07neg z certificate. -/
noncomputable def certificateQuadGeo6R07NegZMask63 : Nat := sunMask% [
  "g301/bg53/bg221/dg17/bg186/dffffdg95/bg23/dg29/dg114/dg185/bg53/dg60/dg52/dfffffdg18/d",
  "g112/dg408/dg77/dg363/bg24/dg22/bg17/bg27/bg14/dg14/bg67/dg18/dg30/dg45/bbg17/bg26/bg9",
  "7/dg35/ddg35/dg83/dg101/bg64/dg23/dg47/dg113/dfffffdg256/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R07NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R07NegZMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R07NegZMask2
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := certificateQuadGeo6R07NegZMask3
private noncomputable def m8 : Nat := certificateQuadGeo6R07NegZMask4
private noncomputable def m9 : Nat := certificateQuadGeo6R07NegZMask5
private noncomputable def m10 : Nat := (sunMask% ["g3600/"])
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R07NegZMask6
private noncomputable def m13 : Nat := certificateQuadGeo6R07NegZMask7
private noncomputable def m14 : Nat := certificateQuadGeo6R07NegZMask8
private noncomputable def m14c0 : Nat := certificateQuadGeo6R07NegZMask9
private noncomputable def m15 : Nat := (sunMask% ["g3600/"])
private noncomputable def m16 : Nat := (sunMask% ["g3600/"])
private noncomputable def m17 : Nat := certificateQuadGeo6R07NegZMask10
private noncomputable def m18 : Nat := certificateQuadGeo6R07NegZMask11
private noncomputable def m19 : Nat := certificateQuadGeo6R07NegZMask12
private noncomputable def m20 : Nat := certificateQuadGeo6R07NegZMask13
private noncomputable def m21 : Nat := certificateQuadGeo6R07NegZMask14
private noncomputable def m22 : Nat := certificateQuadGeo6R07NegZMask15
private noncomputable def m23 : Nat := certificateQuadGeo6R07NegZMask16
private noncomputable def m24 : Nat := certificateQuadGeo6R07NegZMask17
private noncomputable def m25 : Nat := certificateQuadGeo6R07NegZMask18
private noncomputable def m26 : Nat := certificateQuadGeo6R07NegZMask19
private noncomputable def m27 : Nat := certificateQuadGeo6R07NegZMask20
private noncomputable def m27c0 : Nat := certificateQuadGeo6R07NegZMask21
private noncomputable def m28 : Nat := certificateQuadGeo6R07NegZMask22
private noncomputable def m29 : Nat := certificateQuadGeo6R07NegZMask23
private noncomputable def m30 : Nat := certificateQuadGeo6R07NegZMask24
private noncomputable def m31 : Nat := certificateQuadGeo6R07NegZMask25
private noncomputable def m32 : Nat := certificateQuadGeo6R07NegZMask26
private noncomputable def m33 : Nat := certificateQuadGeo6R07NegZMask27
private noncomputable def m34 : Nat := certificateQuadGeo6R07NegZMask28
private noncomputable def m35 : Nat := certificateQuadGeo6R07NegZMask29
private noncomputable def m36 : Nat := certificateQuadGeo6R07NegZMask30
private noncomputable def m37 : Nat := certificateQuadGeo6R07NegZMask31
private noncomputable def m38 : Nat := certificateQuadGeo6R07NegZMask32
private noncomputable def m39 : Nat := certificateQuadGeo6R07NegZMask33
private noncomputable def m40 : Nat := certificateQuadGeo6R07NegZMask34
private noncomputable def m41 : Nat := certificateQuadGeo6R07NegZMask35
private noncomputable def m42 : Nat := certificateQuadGeo6R07NegZMask36
private noncomputable def m43 : Nat := certificateQuadGeo6R07NegZMask37
private noncomputable def m44 : Nat := certificateQuadGeo6R07NegZMask38
private noncomputable def m45 : Nat := certificateQuadGeo6R07NegZMask39
private noncomputable def m46 : Nat := certificateQuadGeo6R07NegZMask40
private noncomputable def m47 : Nat := certificateQuadGeo6R07NegZMask41
private noncomputable def m48 : Nat := certificateQuadGeo6R07NegZMask42
private noncomputable def m48c0 : Nat := certificateQuadGeo6R07NegZMask43
private noncomputable def m49 : Nat := certificateQuadGeo6R07NegZMask44
private noncomputable def m50 : Nat := certificateQuadGeo6R07NegZMask45
private noncomputable def m51 : Nat := certificateQuadGeo6R07NegZMask46
private noncomputable def m52 : Nat := certificateQuadGeo6R07NegZMask47
private noncomputable def m53 : Nat := certificateQuadGeo6R07NegZMask48
private noncomputable def m54 : Nat := certificateQuadGeo6R07NegZMask49
private noncomputable def m55 : Nat := certificateQuadGeo6R07NegZMask50
private noncomputable def m56 : Nat := certificateQuadGeo6R07NegZMask51
private noncomputable def m57 : Nat := certificateQuadGeo6R07NegZMask52
private noncomputable def m58 : Nat := certificateQuadGeo6R07NegZMask53
private noncomputable def m59 : Nat := certificateQuadGeo6R07NegZMask54
private noncomputable def m60 : Nat := certificateQuadGeo6R07NegZMask55
private noncomputable def m61 : Nat := certificateQuadGeo6R07NegZMask56
private noncomputable def m62 : Nat := certificateQuadGeo6R07NegZMask57
private noncomputable def m63 : Nat := certificateQuadGeo6R07NegZMask58
private noncomputable def m64 : Nat := certificateQuadGeo6R07NegZMask59
private noncomputable def m65 : Nat := certificateQuadGeo6R07NegZMask60
private noncomputable def m66 : Nat := certificateQuadGeo6R07NegZMask61
private noncomputable def m67 : Nat := certificateQuadGeo6R07NegZMask62
private noncomputable def m68 : Nat := certificateQuadGeo6R07NegZMask63

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [38271, 20, 75384, 37276, 127020, 37301, 54805, 40818, 219439, 75543, 129946, 134806, 22410,
    164277, 131340, 219449, 202224, 30004, 31023, 55073, 27944, 113780, 75661, 86272, 9439, 34792,
    27644, 35519, 226067, 185083, 535, 131065, 232368, 224019, 164379, 215019, 35566, 313806,
    170046, 275219, 63598, 9887, 29933, 55215, 111831, 271103, 173131, 576, 129896, 991, 183518,
    40348, 113838, 64082, 55454, 209126, 120482, 76489, 134104, 260739, 41170, 31406, 114342,
    1639, 10148, 185215, 23678, 1501, 170366, 170375, 10871, 40408, 28356, 56099, 41105, 88692,
    31446, 89709, 104957, 127434, 1073, 144861, 1114, 131717, 104921, 54543, 1650, 75888, 64483,
    136917, 104466, 1304, 224962, 82329, 22887, 64173, 236618, 31295, 10123, 101119, 111552,
    129562, 1170, 22840, 55692, 10228, 219658, 215431, 53103, 53311, 131159, 210079, 236211,
    100372, 252990, 131376, 82273, 12298, 289145, 42104, 1900, 144324, 131924, 261845, 102880,
    51763, 164959, 290644, 28232, 138016, 56898, 155589, 56427, 235523, 56974, 65995, 272983,
    137804, 56554, 24483, 24496, 100017, 137003, 316379, 340148, 39342, 127825, 121994, 38702,
    275350, 77196, 48389, 130284, 64697, 210100, 215979, 57672, 31707, 188923, 162656, 12332,
    271311, 28954, 136985, 314500, 302560, 11771, 224438, 109824, 42257, 197766, 121111, 111602,
    102658, 54527, 57199, 98919, 247557, 185680, 102225, 78304, 39455, 31779, 251787, 66133,
    202614, 156202, 78405, 148133, 278041, 110253, 290673, 207499, 173582, 301693, 156359, 93263,
    66315, 276425, 270304, 42905, 41952, 320268, 257394, 12855, 225195, 138815, 166620, 59060,
    32581, 68434, 39716, 159281, 84016, 185415, 165939, 118467, 283161, 89394, 215627, 23646,
    243310, 297617, 87402, 207127, 162736, 188967, 121068, 191863, 296733, 88487, 231488, 58191,
    110045, 260773, 58201, 84203, 191375, 106117, 222461, 191905, 235119, 3671, 144031, 110143,
    36359, 176952, 58324, 98745, 216183, 58399, 210884, 54176, 159572, 121746, 78461, 192004,
    131869, 42798, 131231, 177642, 252473, 342086, 161828, 188737, 256943, 113900, 242051, 85976,
    13918, 114846, 81021, 175850, 165886, 154407, 48904, 190055, 68411, 24951, 128635, 4257,
    303330, 283054, 81621, 133854, 251551, 164085, 247675, 159650, 65330, 143127, 2482, 235011,
    236304, 51948, 128311, 101738, 78524, 171492, 89820, 90297, 51588, 248727, 305913, 87650,
    203818, 190335, 171644, 247632, 230744, 115562, 191802, 3180, 77828, 102568, 29422, 14167,
    302656, 186911, 337534, 247928, 257751, 84691, 270512, 354339, 45003, 264188, 309545, 135456,
    228133, 302799, 350430, 45558, 144633, 196426, 193673, 167906, 144041, 71800, 236950, 157774,
    273633, 167977, 130144, 273663, 280535, 172052, 274951, 275471, 79320, 316926, 320056, 140602,
    270730, 179046, 124161, 152399, 288054, 220869, 307995, 245000, 302851, 176018, 168277,
    172184, 271829, 315636, 264281, 133895, 341969, 306049, 235283, 228634, 103236, 7612, 263131,
    84906, 60154, 332696, 251396, 305140, 168487, 299458, 343032, 214264, 271938, 60697, 231849,
    308119, 249000, 231274, 315757, 204889, 232051, 60926, 302969, 319672, 61124, 18989, 309375,
    46690, 320333, 298836, 179782, 46804, 303050, 34682, 316978, 350284, 221108, 325060, 330338,
    141441, 324629, 286269, 182637, 264605, 141470, 141486, 19763, 277438, 277462, 241888, 303103,
    357118, 179999, 333129, 275738, 286387, 141630, 49246, 317222, 255108, 180059, 35485, 61596,
    321150, 284019, 277533, 33161, 331762, 277562, 61752, 88122, 187826, 83056, 180117, 73696,
    194466, 362136]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [224995, 341615, 342257, 325780, 229461, 203087, 235392, 103334, 327486, 143886, 321254, 188244,
    142122, 40095, 218900, 304806, 180594, 21034, 205899, 310405, 363654, 108771, 260570, 363226,
    224771, 108796, 129177, 52685, 184557, 180815, 117487, 246583, 342663, 255625, 229747, 47710,
    231974, 275038, 151748, 118800, 47721, 345426, 223390, 126687, 237254, 266663, 327987, 37122,
    189907, 333695, 210735, 209939, 277907, 278977, 275679, 297159, 195086, 299350, 201276, 21888,
    272444, 335484, 98187, 21923, 278577, 360849, 181254, 126795, 325344, 325495, 338612, 230590,
    133570, 322901, 275686, 98294, 126943, 234794, 343967]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9058]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9058]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22271, 257020, 63135, 27481, 126977, 91401, 136150, 48237, 91371, 40857, 232480, 201528, 89201,
    38338, 163388, 214868, 257559, 22668, 172720, 242813, 9480, 22363, 127084, 209095, 29895,
    83150, 22424, 48177, 75692, 111536, 275232, 257339, 41356, 120177, 236549, 111864, 263241,
    29880, 54875, 37254, 184820, 127217, 224837, 10105, 275274, 85331, 129502, 119530, 9892,
    176323, 342882, 118881, 9857, 98468, 182997, 89389, 29998, 100652, 33654, 236698, 247053,
    215129, 22977, 131626, 1331, 51692, 101079, 76596, 10546, 51143, 1427, 23134, 86955, 55372,
    89916, 56124, 91679, 89336, 109716, 82351, 88927, 243011, 173188, 55657, 163079, 52962, 76652,
    170618, 195299, 86081, 85965, 183548, 93993, 58599, 1013, 28726, 1669, 1124, 51106, 155458,
    23233, 27873, 76038, 50954, 175462, 30165, 202557, 55668, 202454, 262535, 64742, 112106, 1535,
    219999, 185505, 77337, 220050, 229988, 11632, 155083, 188802, 11216, 274873, 184234, 66046,
    131549, 225157, 156578, 115345, 303411, 316408, 68256, 177125, 24771, 176677, 89087, 106610,
    14989, 106751, 128596, 202743, 67516, 207375, 80400, 101412, 101101, 27861, 120432, 64630,
    30180, 112066, 1611, 55765, 104414, 53272, 41542, 162390, 81164, 130307, 209152, 56728, 92103,
    128046, 266341, 281769, 247097, 120664, 153324, 303269, 154116, 152729, 38636, 170452, 81263,
    48527, 3424, 197821, 121021, 121032, 42181, 171262, 185550, 302588, 93633, 191848, 87230,
    200197, 121426, 121960, 29074, 236190, 258640, 13650, 39580, 4085, 219872, 128571, 68231,
    249123, 207303, 123161, 24807, 175451, 166542, 134674, 24875, 172908, 110330, 171718, 154430,
    155985, 132618, 135344, 198124, 211855, 165973, 7011, 217356, 228381, 233769, 209721, 276957,
    280469, 220827, 259548, 358815, 299921, 124033, 193742, 124064, 221685, 172070, 32949, 303484,
    152377, 36750, 338788, 326337, 303507, 242451, 283506, 220942, 328914, 124358, 317815, 262080,
    231294, 19396, 265645, 280912, 172328, 206273, 310285, 46971, 152672, 286410, 158757, 298951,
    234249, 305721, 221176, 234299, 303215, 160412, 314269, 145343, 281183, 61981, 302381, 357166,
    362537, 360328, 126631, 50141, 21568, 357803, 136022, 342034, 237152, 196141, 62824, 341482,
    293088, 342711]
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [9058]
private theorem eq5 : m4 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9058]
private theorem eq6 : m4 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [27589, 90904, 9099, 9086, 80272, 54818, 127029, 214856, 40807, 64, 40833, 89242, 27676, 383,
    119826, 144385, 248672, 155144, 53932, 63653, 31260, 230634, 120367, 164339, 129451, 279011,
    28163, 303844, 326558, 127107, 80537, 103761, 439, 203231, 164738, 131682, 249466, 30245,
    225054, 29295, 240270, 114939, 113025, 40919, 143055, 100810, 260707, 75884, 98516, 41242,
    55842, 265744, 290402, 11784, 122848, 205666, 175724, 129531, 24657, 53471, 128582, 136780,
    315139, 112497, 273725, 348769, 60265, 143781, 189740, 224747, 146357, 302475, 278640, 277824]
private theorem eq7 : m4 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [27589, 90896, 80272, 383, 170065, 64, 85326, 40807, 127029, 119826, 144385, 103761, 91877,
    248672, 127107, 200154, 30972, 230628, 303600, 63227, 80537, 53932, 40997, 279011, 28163,
    155144, 127129, 63653, 265795, 131682, 132245, 29203, 225054, 240270, 100810, 75884, 23832,
    76355, 109642, 129466, 56054, 164738, 207090, 303622, 11784, 25309, 122871, 203328, 175724,
    24657, 171513, 29279, 114939, 133836, 77070, 136780, 59141, 112497, 348769, 279330, 72523,
    60265, 143781, 160888, 146357, 130912, 302475, 355278, 278640]
private theorem eq8 : m4 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22271, 257020, 63135, 22399, 64, 91371, 170065, 201528, 38310, 145403, 54875, 242813, 229980,
    9480, 63227, 214803, 209091, 232480, 22432, 127029, 37320, 75984, 100652, 144385, 257339,
    41346, 9893, 175634, 98468, 127217, 275274, 230628, 279011, 10105, 40997, 235496, 155144,
    29878, 52956, 127382, 176323, 342882, 51692, 130293, 237910, 22977, 170320, 23134, 175580,
    173098, 53959, 91877, 89389, 129502, 112029, 134899, 151946, 120628, 1124, 222239, 131122,
    80400, 234842, 1464, 247053, 54636, 1013, 76596, 64154, 1427, 202557, 56672, 112094, 207206,
    90017, 3424, 78151, 183548, 225157, 249123, 68256, 29367, 28119, 103441, 1669, 27738, 23233,
    27873, 49654, 50954, 98599, 1442, 109642, 266020, 262535, 1535, 130307, 28890, 92103, 146451,
    200306, 2580, 132245, 153598, 11784, 25309, 166234, 87230, 11801, 29069, 29074, 42361, 236190,
    165728, 128531, 156578, 171511, 34031, 156385, 175451, 24875, 285226, 305930, 300241, 224473,
    133836, 159646, 207375, 57641, 27861, 55757, 28402, 230683, 127450, 129466, 104507, 53272,
    170602, 2406, 13022, 56331, 128046, 120773, 101564, 101036, 154116, 81263, 185550, 302588,
    137378, 56496, 170731, 30424, 57862, 183600, 203328, 128174, 285144, 25390, 258640, 92851,
    118110, 153362, 53471, 134312, 289155, 42734, 66982, 67041, 166923, 303411, 83977, 207303,
    275299, 29279, 67233, 36471, 30276, 12827, 122641, 166542, 134674, 176700, 181815, 106751,
    87671, 159630, 106777, 128596, 77803, 154430, 77070, 34419, 99798, 53017, 211855, 210240,
    93486, 165973, 49012, 7021, 306624, 176012, 329505, 326096, 360131, 172135, 277017, 338788,
    303507, 328914, 258069, 349573, 259776, 72523, 268759, 262080, 231294, 53730, 265645, 90825,
    206273, 252413, 282700, 125940, 160888, 303211, 303705, 153098, 299151, 313684, 129834, 47635,
    250250, 197230, 50141, 357803, 337627, 194878, 250761, 341440, 275835, 328655, 196116, 74956,
    248589, 191241, 318202, 342711, 357362]
private theorem eq9 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 1, -4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [9058]
private theorem eq10 : m9 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9058]
private theorem eq11 : m9 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [90896, 136150, 248672, 27481, 83150, 85326, 22668, 75692, 200154, 119826, 27526, 80272, 127084,
    127129, 22363, 22424, 215129, 224837, 163388, 127107, 29895, 28163, 263241, 120177, 137324,
    131682, 48177, 257559, 275232, 153126, 111864, 10546, 127398, 182997, 119530, 172720, 63653,
    91679, 31302, 243011, 86675, 86955, 265795, 56124, 175462, 30165, 55657, 55372, 207090,
    170618, 122871, 127651, 68770, 225054, 177125, 24795, 240270, 58599, 101412, 37614, 76038,
    55796, 64630, 188698, 64742, 104414, 112106, 303600, 303622, 131738, 147268, 229988, 155083,
    42181, 191848, 85965, 51876, 12045, 68078, 29203, 111322, 123161, 14942, 111361, 14989, 78670,
    110330, 171718, 136780, 59141, 209721, 7086, 303494, 225492, 124358, 349174, 60265, 19396,
    172328, 281183, 277591, 362537, 130912, 199833]
private theorem eq12 : m9 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [102192, 90896, 22336, 48249, 100626, 91399, 9262, 29834, 200154, 119826, 63298, 127129, 22363,
    54913, 40833, 184820, 161254, 104127, 232090, 137324, 317421, 224050, 215129, 23077, 170153,
    41251, 152982, 29895, 185091, 127398, 33851, 154157, 222191, 49621, 15041, 1374, 56124,
    321726, 56231, 31302, 171015, 188698, 23282, 41164, 80916, 122871, 13854, 115540, 236346,
    265795, 249247, 55796, 1244, 51022, 223597, 81041, 248708, 207090, 303622, 131804, 131738,
    30369, 51431, 56444, 121499, 56669, 135290, 29187, 28598, 210122, 105575, 14837, 173266,
    177049, 13801, 105724, 106694, 181826, 110330, 33823, 59141, 115012, 322358, 344526, 95823,
    332899, 349174, 351099, 184444, 60265, 172328, 46971, 347563, 284106, 305173, 343642, 199833,
    296397, 304918, 293074]
private theorem eq13 : m9 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [47, 50686, 82041, 246882, 235625, 22336, 63135, 82069, 75531, 22440, 155144, 29878, 134806,
    22410, 63141, 83132, 54907, 91465, 27577, 100664, 230858, 119855, 75595, 104127, 145403,
    31575, 34765, 224037, 246939, 63298, 232088, 50770, 22794, 34233, 33641, 75738, 55002, 50737,
    235644, 119976, 252541, 55023, 38325, 119955, 22780, 98434, 9893, 29933, 175634, 170153,
    226077, 50821, 76011, 34437, 281748, 229953, 188599, 55274, 226088, 104225, 312647, 91640,
    252573, 91604, 181290, 252555, 55174, 127204, 230892, 223597, 1442, 109642, 234842, 130293,
    1464, 112318, 127450, 248708, 181373, 183869, 802, 50414, 52562, 181389, 120486, 279011,
    127382, 120628, 64154, 56231, 170358, 236618, 55572, 222191, 28178, 184858, 41164, 224050,
    170320, 154013, 23195, 28119, 40408, 183520, 34500, 53959, 234849, 24263, 222239, 309378,
    35654, 51684, 188673, 64012, 51291, 1374, 89327, 1124, 109707, 63977, 10879, 1314, 117842,
    89402, 55961, 80781, 27861, 10840, 31391, 1114, 111552, 261710, 51106, 86871, 112069, 37946,
    1275, 152020, 1013, 101119, 111952, 91849, 81189, 236272, 143150, 38950, 65867, 171015,
    137421, 101016, 3352, 210100, 215977, 31548, 54413, 98677, 159208, 137359, 256270, 66517,
    120773, 183266, 155549, 120789, 43139, 2016, 129587, 181494, 56440, 56496, 80916, 224438,
    166234, 29046, 128174, 215361, 303855, 130041, 29102, 53434, 54527, 211808, 153612, 66075,
    36245, 93070, 121654, 186185, 66726, 90254, 267603, 191944, 67965, 68036, 115317, 177373,
    148133, 68758, 53471, 106385, 257646, 66982, 34865, 154082, 64754, 137590, 80638, 88970,
    156032, 42031, 12103, 81164, 39182, 131376, 146962, 261845, 81263, 103844, 90093, 200314,
    2674, 12374, 134977, 53362, 170731, 104668, 258642, 57199, 13150, 111649, 105105, 67636,
    78267, 90129, 153776, 181742, 94169, 235119, 112472, 118263, 176952, 105450, 216183, 262582,
    232737, 177540, 260905, 49722, 122410, 211893, 303769, 68711, 165754, 106378, 118327, 42734,
    238229, 166923, 131207, 221858, 67097, 195377, 300241, 29367, 236346, 53017, 25002, 88589,
    48985, 181638, 76879, 35877, 185865, 232576, 28831, 272466, 164898, 191659, 54642, 215306,
    161735, 65219, 15161, 81246, 102880, 198157, 31565, 42257, 49692, 121978, 33938, 99663, 36214,
    242315, 98849, 190146, 226405, 58172, 88487, 235019, 279816, 32351, 147599, 105312, 198231,
    222442, 303750, 135220, 122246, 279832, 176615, 183298, 315207, 58828, 240296, 122323, 66904,
    171329, 119190, 223696, 121703, 220203, 215559, 166865, 68630, 68647, 253225, 118110, 159574,
    153362, 68749, 289214, 303411, 133782, 106468, 171511, 144557, 42784, 122520, 270225, 87667,
    14996, 78758, 14014, 175870, 183695, 303859, 237333, 3180, 4257, 303330, 82472, 127967,
    186121, 170971, 128666, 247675, 128674, 25045, 115012, 35894, 234973, 65633, 114289, 117973,
    2298, 3309, 160572, 34953, 231735, 296885, 57984, 181675, 43287, 130532, 110069, 201671,
    36045, 66133, 105421, 185781, 88535, 114554, 215918, 278619, 276366, 101834, 145739, 34419,
    185825, 133854, 121919, 279120, 291044, 258942, 303910, 303930, 115752, 110412, 119625,
    115818, 106992, 335540, 5127, 118547, 250555, 336198, 307719, 148733, 238623, 204222, 44195,
    313755, 227369, 294925, 16316, 304080, 225943, 306476, 244353, 192848, 148955, 343745, 91196,
    70157, 116541, 70175, 318773, 358167, 351345, 116593, 167347, 5623, 5645, 333834, 355016,
    139784, 149024, 233422, 217031, 264023, 186787, 59237, 59260, 339380, 257491, 204385, 193247,
    298161, 296768]
private theorem eq14c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [59394, 79293, 274584, 145624, 358187, 285809, 337534, 208350, 251339, 304256, 360295, 327416,
    178853, 360932, 294232, 143588, 59684, 238927, 268285, 304282, 123680, 291905, 45210, 348731,
    289079, 140300, 204532, 143610, 324914, 220637, 302730, 327769, 352296, 45418, 276834, 302761,
    361769, 334845, 271727, 193555, 320926, 154792, 212600, 26413, 7011, 350430, 228330, 17797,
    322358, 144633, 324954, 34654, 304313, 17833, 318699, 7128, 34666, 300491, 326286, 352226,
    278212, 306158, 7455, 7466, 72460, 18318, 259801, 174649, 46163, 303715, 187300, 7723, 237460,
    273859, 18383, 18411, 304403, 72532, 32968, 187372, 258175, 326798, 195853, 304435, 33000,
    279184, 346091, 72792, 141043, 153522, 153710, 18789, 232117, 198902, 323821, 304486, 125098,
    304550, 89178, 8039, 309357, 154899, 213019, 224128, 199045, 154954, 237707, 234184, 289005,
    29576, 308177, 30716, 332508, 280797, 241442, 200605, 242550, 52321, 96697, 231883, 96718,
    19263, 363322, 287087, 314715, 179740, 174715, 61502, 194245, 326412, 260092, 150761, 8508,
    348911, 314607, 125489, 239575, 344865, 73258, 144671, 277363, 35469, 223181, 205098, 73345,
    277533, 134532, 324589, 73563, 224916, 304588, 174985, 284106, 187821, 97222, 324280, 237715,
    61842, 187826, 83056, 361358, 97409, 20232, 362856, 155441, 175029, 73788, 231321, 276045,
    318407, 74032, 234412, 335968, 74050, 304735, 350925, 304796, 361716, 40109, 231619, 296226,
    310405, 304825, 288650, 50088, 286579, 356249, 335420, 360729, 324291, 288725, 88184, 255513,
    194795, 317356, 206691, 199693, 357659, 108796, 313684, 304845, 232073, 180765, 21437, 47635,
    40144, 133938, 199790, 110979, 275038, 180901, 108913, 341677, 304895, 185040, 278577, 304918,
    50170, 293074, 129276, 129295, 248884, 151879, 169882, 205638, 117729, 335209, 358962, 175367,
    63018, 63086, 353303]
private theorem eq14c450 : m14c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [9058]
private theorem eq15 : m14 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -1, -4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9058]
private theorem eq16 : m14 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [38271, 22271, 29834, 22276, 257020, 64, 37276, 100626, 246907, 127020, 37301, 22399, 170065,
    219449, 127029, 54805, 119922, 131340, 75543, 31023, 52948, 91399, 113770, 164277, 80252,
    63227, 242813, 31108, 214803, 23001, 104145, 90950, 48265, 63381, 201528, 127306, 144385,
    75657, 22975, 232368, 127288, 54913, 152864, 206983, 129896, 41251, 680, 33686, 235496,
    137324, 161254, 89146, 64707, 112029, 54543, 1669, 104957, 23134, 120379, 133973, 224970,
    183518, 170254, 42195, 54636, 28356, 131122, 81041, 104466, 1535, 693, 175580, 173098, 10307,
    100372, 87402, 303287, 155937, 111301, 112506, 260707, 1650, 103441, 57641, 10115, 130284,
    34856, 27738, 75888, 104458, 249247, 64483, 50954, 76687, 215627, 134211, 1853, 144864, 78151,
    28976, 302588, 220089, 87230, 104686, 25390, 92845, 198188, 226753, 159218, 122063, 260889,
    224364, 135290, 165728, 290673, 177049, 115540, 283161, 165973, 49012, 131717, 77196, 41363,
    230683, 1244, 202557, 129466, 31333, 266924, 112094, 31446, 207090, 207380, 53311, 92103,
    236631, 343845, 25181, 101564, 146451, 35746, 65995, 191848, 191863, 11784, 30424, 109824,
    39283, 24483, 12495, 236245, 48713, 66604, 177246, 226736, 93041, 78281, 190263, 57431,
    253025, 101751, 148035, 128488, 156252, 68078, 359013, 130012, 78461, 28598, 130123, 24951,
    106836, 283040, 153632, 353869, 153492, 70911, 236367, 35102, 308719, 59460, 355607, 314006,
    312982, 6628, 6693, 276876, 220773, 153655, 157774, 254442, 7345, 351099, 88031, 336445,
    140859, 305805, 311575, 212895, 306778, 306796, 125205, 168687, 54311, 274105, 125391, 125476,
    168954, 85034, 221167, 262106, 141830, 362136, 348914, 73837, 313730, 325241, 305173, 308526,
    250250, 199833, 126687, 332652, 250761, 357294, 98187]
private theorem eq17 : m14 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -1, -4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [88353, 75384, 20, 127084, 27653, 54875, 91354, 35519, 213701, 54850, 86272, 75984, 29870, 9439,
    34792, 35376, 29895, 49484, 30004, 104921, 1595, 22887, 249227, 129562, 76127, 23282, 1304,
    54005, 53103, 56308, 215452, 54176, 201696, 156578, 306624, 193673, 18210, 184557]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -1, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [88353, 22363, 54850, 75667, 27653, 27755, 33595, 10925, 91354, 29895, 49484, 83284, 75984,
    29870, 55231, 76652, 30004, 9439, 1305, 54005, 35376, 34792, 234872, 154157, 23282, 83612,
    231045, 76519, 56308, 147283, 42342, 114393, 289241, 34456, 37889, 10207, 129562, 111128,
    76127, 219658, 164646, 64250, 231382, 86693, 171087, 152036, 256909, 28890, 171143, 215452,
    78085, 53145, 130049, 242116, 105980, 200933, 13348, 93802, 3778, 102249, 195360, 112763,
    121737, 283116, 15070, 173318, 82489, 328314, 157542, 259468, 18210, 236645, 62577, 208913,
    331149, 224802, 322901]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -3, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [75384, 20, 54875, 35519, 22363, 9262, 98468, 200154, 91354, 127129, 119826, 27644, 232480, 334,
    75984, 317421, 34792, 22887, 134104, 49621, 30004, 127398, 154157, 23282, 40348, 129502,
    82268, 130307, 293937, 30369, 156578, 15041, 173318, 33851, 159313, 104921, 56124, 129562,
    247053, 23687, 188698, 104507, 303622, 147283, 51227, 54176, 29187, 67117, 78796, 306624,
    193673, 316504, 349174, 259776, 214264, 309373, 46690, 262080, 90825, 303347, 125940, 98192,
    360849]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -1, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [88371, 169956, 22363, 231395, 33595, 144818, 91354, 127129, 27644, 10917, 182996, 55113, 83284,
    103791, 33851, 334, 86709, 49621, 34792, 101084, 51022, 231045, 76519, 137789, 265795, 154157,
    247053, 23687, 54005, 81175, 147283, 42342, 105980, 93197, 283116, 129530, 106793, 173318,
    106858, 234872, 55712, 77179, 37889, 10207, 1507, 11117, 55885, 188698, 164646, 231382, 85391,
    10359, 83612, 293937, 303622, 66574, 51227, 162724, 68480, 262672, 130049, 191355, 56669,
    132311, 242116, 289241, 242349, 93802, 13544, 112763, 119222, 29187, 112836, 136292, 67117,
    118399, 137918, 209390, 82489, 328314, 59801, 311663, 321691, 95826, 259776, 236645, 345272,
    351142, 357212, 330710, 158582, 262080, 81926, 133057, 90825, 8845, 125940, 302443, 224802,
    169856, 98192, 360849]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -3, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [22271, 29834, 75413, 22307, 22276, 257020, 22363, 64, 127046, 100626, 91354, 33520, 22399,
    170065, 246907, 104145, 131330, 31108, 31004, 129415, 27904, 91399, 113770, 127288, 33595,
    231395, 80252, 232, 85344, 201528, 48265, 296680, 131040, 63219, 109527, 144818, 54913, 30972,
    170271, 82215, 75702, 83284, 164621, 182996, 86020, 161254, 207016, 10925, 86709, 49621,
    112029, 82093, 34792, 1305, 176314, 250421, 83432, 680, 10359, 120307, 64707, 224962, 103441,
    1669, 133973, 76519, 82269, 260707, 77179, 28135, 130284, 27742, 54005, 114128, 34456, 127540,
    57641, 111579, 202557, 114162, 55885, 41251, 1535, 693, 231045, 10307, 131889, 1853, 231420,
    144864, 165019, 221572, 242112, 198190, 359013, 112836, 77161, 54636, 224306, 234872, 37889,
    10207, 75892, 55796, 32189, 31333, 266924, 104466, 30204, 127706, 23134, 109968, 226047,
    231382, 35376, 232562, 83612, 197778, 30336, 65237, 152036, 172850, 171143, 131823, 25224,
    136985, 78151, 128086, 243451, 302588, 56954, 87230, 42342, 240359, 275346, 114393, 130049,
    12535, 305011, 161655, 105980, 159218, 289241, 14241, 242349, 93802, 266951, 106211, 220183,
    119222, 166882, 121737, 283116, 129530, 4025, 290673, 130102, 177049, 77603, 137918, 115540,
    39649, 15070, 112506, 230683, 1244, 81041, 35572, 76127, 31446, 173098, 64782, 185450, 114199,
    11499, 302188, 102824, 100587, 207090, 293937, 28890, 11596, 171132, 92103, 31872, 231446,
    39222, 162724, 68480, 51246, 28997, 322988, 295137, 65995, 191848, 34553, 109778, 39283,
    104686, 109793, 12495, 121592, 191355, 251675, 135108, 66604, 12522, 207407, 284327, 132347,
    122065, 115041, 153199, 289249, 156158, 32314, 57431, 253025, 306008, 68004, 112763, 226937,
    171433, 226624, 78421, 130369, 114674, 136292, 67022, 130121, 129537, 145712, 118399, 4199,
    35049, 29342, 181629, 165100, 121875, 283040, 59132, 153632, 201739, 247245, 106858, 34596,
    330360, 238324, 227174, 210282, 178053, 167037, 263651, 356013, 362032, 238596, 348228,
    233480, 305097, 328314, 312340, 34065, 311663, 167893, 45580, 363079, 157774, 168359, 351099,
    322521, 217993, 46592, 254934, 355154, 316947, 312830, 274105, 158605, 168862, 8719, 194300,
    90825, 298942, 331762, 305152, 255191, 348914, 332791, 277618, 229340, 73837, 252496, 208913,
    250250, 126687, 332652, 250761, 169856, 129321, 142997, 22233]
private theorem eq22 : m14 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -3, -4) (1, 1, 0) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [88353, 38271, 54850, 27653, 37301, 127029, 49484, 127306, 37276, 75667, 34188, 164277, 127020,
    214803, 63381, 117777, 27755, 334, 51663, 82329, 300126, 209110, 129896, 80400, 28356, 28052,
    50954, 211764, 33686, 28092, 56308, 35795, 48316, 38579, 104961, 40450, 131122, 111128, 23282,
    10070, 64250, 225743, 256909, 109824, 53145, 236245, 200933, 101751, 224364, 135290, 28598,
    173659, 29516, 157540, 321691, 329638, 79941, 362609, 331149, 199833, 363413]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -5, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [37175, 54780, 38271, 48146, 54850, 80237, 169956, 27653, 164277, 281736, 154, 49484, 126997,
    29952, 214803, 34188, 22508, 63381, 129896, 28356, 241153, 300126, 54805, 83151, 109578, 9467,
    159313, 51663, 82329, 77951, 104459, 51020, 117874, 23282, 10070, 88685, 151955, 183518,
    23580, 137789, 53145, 249489, 115284, 3883, 106793, 173659, 156006, 82301, 292559, 286437,
    329638, 79941, 182725, 230450, 363413]
private theorem eq24 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -7, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [88371, 37276, 169956, 34188, 127129, 34172, 119922, 49484, 154, 127029, 54805, 127020, 126997,
    164277, 242813, 209110, 105076, 164593, 170254, 38579, 154157, 104458, 241153, 202224, 334,
    129896, 82316, 28356, 265795, 51020, 184877, 33686, 81175, 42195, 121487, 129998, 35795,
    111301, 131719, 56109, 101084, 131122, 1507, 23687, 188698, 137324, 232653, 236828, 221546,
    165265, 134211, 225735, 303622, 100372, 12315, 66574, 120968, 137789, 262672, 232629, 238080,
    101751, 201684, 13544, 135290, 29187, 106793, 115592, 308935, 184349, 359223, 314006, 321691,
    95826, 168687, 262080, 125476, 313730, 199833, 260648, 98187]
private theorem eq25 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -5, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [27438, 52897, 88371, 40284, 102355, 35503, 9133, 34188, 34172, 154, 126997, 136881, 127129,
    83151, 299, 98462, 281736, 105, 209110, 161551, 38570, 105076, 38579, 104459, 250797, 22508,
    334, 104775, 154157, 22886, 51020, 37952, 184877, 241153, 170701, 185550, 136232, 121487,
    325559, 3883, 202224, 80400, 88866, 56109, 77951, 50932, 40450, 134929, 1507, 117874, 188698,
    137324, 214609, 232653, 92044, 159055, 196988, 53052, 154210, 25136, 299524, 303630, 197905,
    243437, 120968, 137789, 11286, 30264, 262672, 201684, 132044, 249489, 152167, 223451, 29187,
    13958, 110330, 106793, 156703, 106916, 308935, 97171, 158822, 286437, 20311, 230450, 362609,
    199833, 363413, 200132]
private theorem eq26 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -7, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [38271, 88381, 219405, 90896, 257020, 63135, 37278, 22363, 64, 75543, 91371, 29878, 248672,
    40818, 131340, 201528, 85326, 119826, 63251, 242813, 202224, 83150, 163388, 127107, 33836,
    22668, 63283, 9480, 38338, 75657, 55023, 144818, 127129, 235932, 63329, 127290, 34883, 136630,
    240147, 55113, 146727, 230844, 184820, 35541, 50268, 297367, 252569, 129896, 144385, 27801,
    10105, 98468, 99584, 9555, 134131, 131065, 54901, 41038, 256230, 257339, 275219, 9920, 63653,
    176323, 321726, 41105, 127398, 101119, 247053, 236618, 279011, 145505, 55313, 265795, 129451,
    1124, 104507, 64090, 181389, 64534, 55572, 41346, 86658, 263241, 303600, 40350, 91870, 164572,
    89389, 170320, 197685, 41384, 55692, 1314, 305251, 129502, 76822, 260739, 86035, 28726,
    260707, 51692, 56124, 55757, 76349, 1170, 130274, 80781, 27861, 82351, 23474, 262535, 112106,
    86955, 120616, 55885, 23233, 120578, 51431, 262172, 11784, 258106, 56748, 56319, 127745, 2434,
    209182, 258192, 2505, 147281, 81263, 76955, 28978, 267520, 137378, 137789, 191848, 137804,
    220089, 25309, 57862, 104672, 51480, 11902, 147788, 12045, 27873, 183520, 207090, 303622,
    53311, 327377, 289145, 226349, 303269, 226362, 162656, 137688, 303287, 51763, 12349, 134669,
    128127, 41664, 91987, 42181, 42195, 183216, 65995, 2112, 122871, 101053, 33938, 101602,
    129624, 112278, 236190, 127651, 175724, 34856, 50954, 23134, 231419, 225858, 2406, 13022,
    188923, 12315, 25181, 145390, 251148, 101564, 185550, 109824, 278841, 38702, 258640, 93698,
    93727, 4402, 106071, 236304, 248927, 147606, 98954, 4577, 122604, 83977, 177642, 253094,
    28639, 24771, 243831, 165071, 106751, 118420, 114939, 68411, 15095, 162569, 136780, 210240,
    128046, 42241, 109793, 50385, 137828, 177251, 58002, 15231, 132347, 307538, 77529, 115141,
    251083, 84203, 78304, 112659, 43375, 251682, 291009, 198242, 226589, 250470, 138142, 134267,
    183298, 148297, 176954, 2845, 122967, 58417, 13505, 191946, 170782, 119202, 115276, 146007,
    147629, 110195, 68030, 148062, 155344, 243906, 59023, 181793, 191973, 24657, 225054, 318966,
    156578, 115345, 219874, 14837, 66247, 303411, 118375, 12776, 88774, 270208, 156616, 207303,
    78631, 13854, 171644, 166542, 166549, 134674, 211616, 122765, 105698, 25873, 106694, 166620,
    110330, 15041, 106777, 198097, 176713, 84030, 3144, 305271, 53017, 148252, 202743, 303330,
    198124, 271235, 211855, 99041, 4793, 165118, 103634, 261746, 1853, 185326, 226767, 181538,
    253180, 94159, 57216, 192268, 251059, 25602, 34995, 110017, 252887, 215767, 98890, 137862,
    36289, 3633, 101738, 118210, 43397, 143346, 138540, 112697, 224880, 231796, 148026, 58866,
    200281, 119190, 219825, 201391, 3858, 260905, 58526, 53182, 177363, 225789, 210884, 68078,
    220228, 243666, 53471, 106402, 4054, 210122, 238229, 67041, 128571, 42817, 338088, 173221,
    80976, 68286, 123161, 305915, 14942, 14955, 190335, 287363, 262282, 145739, 25941, 202644,
    128645, 251537, 118465, 93469, 263036, 103651, 362472, 128754, 358488, 44954, 146145, 305359,
    123600, 305366, 187012, 261573, 305385, 6434, 362254, 249871, 258038, 6597, 59812, 261333,
    272421, 59865, 6822, 334845, 299800, 256643, 341947, 45486, 329063, 7021, 350430, 217356,
    144633, 196426, 276957, 210676, 359993, 7102, 208635, 167948, 363079, 149956, 167977, 276975,
    45668, 301124, 150021, 7288, 225432, 228530, 326337, 220881, 152787, 280661, 99325, 305491,
    124316, 45933, 195827, 235283, 305131, 7557, 245254, 314120, 354428, 251644, 305140, 259836]
private theorem eq27c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [72523, 316520, 60265, 60280, 311678, 258175, 292113, 150370, 305805, 262488, 72636, 96220,
    124864, 124903, 158316, 212908, 223058, 239293, 242191, 201309, 304508, 249964, 350897,
    363668, 289874, 335783, 361970, 198953, 274043, 204913, 154899, 179644, 362284, 235885,
    324381, 234186, 254853, 298673, 160324, 288276, 264373, 184080, 8303, 351142, 213035, 234230,
    96745, 96758, 345286, 277346, 168746, 262080, 312830, 283925, 349191, 46942, 90825, 73345,
    206273, 46971, 305648, 189681, 245794, 278928, 133085, 19919, 333498, 83040, 264679, 187698,
    255087, 218334, 311693, 277507, 275083, 317330, 305721, 79869, 304593, 305734, 324280, 73696,
    281145, 146357, 277642, 199236, 223186, 246113, 252496, 349733, 103306, 117099, 141909,
    110772, 130887, 110831, 188064, 194510, 251030, 338444, 194541, 197177, 20629, 223273, 274329,
    188244, 180502, 33395, 352801, 180557, 342989, 250896, 20903, 199530, 288602, 263087, 313680,
    232073, 133938, 184557, 339600, 362537, 199729, 126631, 50141, 130912, 352452, 318445, 196570,
    21588, 342034, 180944, 119499, 359676, 344967, 279232, 302475, 362005, 199833, 117541, 200734,
    199877, 357294, 250287, 341440, 109055, 286655, 213606, 300099, 196094, 278640, 37122, 191556,
    196116, 74918, 74956, 248589, 266810, 50593, 113568, 319891, 98076, 30873, 296397, 142829,
    355285, 363685, 75153, 129246, 360849, 318202, 281682, 75258, 322901, 353906, 352110, 343967,
    63031, 293138]
private theorem eq27c450 : m27c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1,
  0) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1, 0)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [22271, 37301, 129946, 155144, 22424, 40807, 54818, 54873, 40833, 164277, 80272, 48177, 127084,
    219449, 98420, 27555, 257559, 170271, 100652, 161551, 54947, 22685, 40919, 100725, 91465,
    27644, 232480, 103761, 31023, 48237, 343, 91420, 120065, 89242, 225681, 9439, 34792, 232003,
    130260, 53932, 134857, 111864, 23036, 23204, 29933, 127217, 136150, 172720, 170105, 155203,
    120177, 85521, 38377, 55331, 275274, 31260, 127975, 342882, 22794, 38310, 85331, 155458,
    276314, 55372, 55391, 114342, 64483, 266020, 28163, 303388, 31391, 1114, 104925, 24281,
    127434, 243011, 55842, 164725, 134108, 31649, 64463, 23001, 75884, 136917, 112066, 164738,
    131682, 100353, 82615, 127825, 31295, 76596, 1669, 48397, 89402, 76038, 134155, 76355, 23256,
    64630, 64173, 155183, 131626, 183518, 209152, 143127, 271311, 130484, 197764, 183548, 205666,
    341793, 12481, 81540, 134581, 54543, 56109, 101412, 51106, 236698, 37614, 104458, 41242,
    219594, 1073, 202557, 56672, 83331, 30180, 1611, 1095, 143111, 1535, 127626, 170662, 120664,
    12298, 102880, 28232, 302588, 25312, 184234, 269943, 173813, 66046, 202513, 54527, 92851,
    57199, 87544, 54168, 220211, 43585, 291037, 176654, 68256, 24795, 14989, 15498, 240270, 12855,
    114907, 263456, 191802, 113025, 207361, 112497, 1650, 101079, 104957, 87372, 22887, 88927,
    10228, 55765, 214368, 41542, 170618, 12246, 57672, 282964, 120762, 153324, 82402, 154116,
    251725, 197821, 87189, 42233, 51860, 11812, 165493, 29074, 38020, 51876, 275350, 48713,
    138426, 66625, 121621, 100046, 159439, 80716, 101248, 131402, 257869, 200941, 155937, 58403,
    276496, 220188, 67884, 114582, 58920, 41834, 66957, 84273, 235826, 2975, 253229, 42654,
    165728, 131549, 290673, 111309, 215910, 177037, 90297, 171526, 188737, 42905, 156655, 24807,
    176677, 93325, 41952, 320268, 173977, 165872, 68334, 154430, 165939, 4301, 25045, 193433,
    276757, 212534, 45357, 262814, 71638, 295602, 210445, 350621, 209721, 7086, 353110, 280458,
    45596, 299921, 124064, 168157, 157940, 264281, 328914, 306049, 279330, 310059, 245293, 7744,
    214264, 18483, 305834, 319576, 252034, 179388, 302934, 352791, 332509, 46499, 162244, 264448,
    280892, 19396, 258324, 280912, 172328, 182648, 282864, 143781, 133140, 277462, 256999, 160412,
    30788, 199259, 62166, 250095, 201112, 129834, 184539, 266645, 325264, 180815, 197230, 255625,
    231974, 357803, 225838, 237152, 275835, 278572, 277824, 113629, 195086, 75142, 181254, 183793,
    182949, 275686, 62959, 27412]
private theorem eq28 : m27 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [75384, 20, 214856, 9086, 91401, 54805, 214870, 258499, 126977, 40857, 37254, 230634, 209095,
    127142, 219439, 206994, 22410, 35519, 27676, 27944, 182997, 9887, 55215, 50330, 27481, 224837,
    134075, 143055, 104466, 120367, 383, 275232, 127409, 175462, 144861, 55657, 64742, 265744,
    215129, 243477, 39342, 173566, 177125, 115562, 164339, 127546, 10546, 164656, 98516, 101101,
    203231, 91679, 23832, 32186, 89709, 52962, 104414, 76652, 48525, 236877, 93633, 24483, 38006,
    203328, 263355, 129531, 12719, 78461, 207499, 4046, 41887, 114741, 128582, 122634, 278003,
    249123, 270166, 24875, 172908, 138815, 211955, 165973, 280469, 71800, 124033, 174481, 298404,
    348769, 157877, 189740, 357166]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [75384, 20, 91401, 54805, 30004, 127020, 126977, 200154, 35519, 230628, 134806, 22410, 9887,
    144861, 182997, 50236, 50330, 127409, 27481, 224837, 27944, 232368, 55215, 275232, 104466,
    31446, 120367, 129919, 154157, 77196, 91679, 23832, 175462, 55657, 89709, 215129, 48525,
    132245, 39342, 68770, 173566, 278003, 177125, 138815, 111536, 1013, 127546, 10546, 101101,
    75888, 129466, 1501, 112094, 265744, 215431, 219999, 131159, 210079, 137426, 215672, 147268,
    155083, 93647, 24483, 24496, 203328, 340148, 56669, 78461, 207499, 249123, 24875, 115562,
    39716, 59141, 93486, 54269, 167906, 71800, 172052, 234249, 160888, 299350]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [75384, 20, 214856, 9086, 91401, 75583, 75476, 54805, 126977, 258499, 230634, 52528, 206994,
    182997, 29917, 35519, 203545, 9887, 134075, 27481, 50236, 129919, 104466, 103456, 120367,
    50330, 41136, 68154, 82051, 275232, 143055, 101101, 175462, 32186, 41249, 265744, 41299,
    48525, 243477, 39342, 166264, 68770, 278003, 115562, 78796, 164339, 127540, 127348, 56231,
    98516, 203231, 98598, 48377, 76652, 215129, 137434, 131914, 147268, 25239, 236877, 93647,
    51253, 38006, 203328, 92263, 263355, 56669, 78421, 12719, 173566, 207499, 4046, 123044, 41887,
    39606, 114741, 106516, 128582, 122634, 171583, 12784, 248729, 183671, 172908, 15030, 261949,
    203722, 93486, 54269, 71800, 124033, 183719, 157877, 245046, 348070, 347088, 342951, 180871,
    349099]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 7, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [9086, 75583, 214856, 75476, 127020, 48249, 200154, 75553, 258499, 144861, 224037, 185091,
    206994, 29917, 22735, 203545, 10359, 119955, 82051, 55215, 175634, 134075, 103456, 41249,
    50330, 119922, 80539, 35519, 77196, 120367, 127540, 203231, 127409, 89541, 98598, 137434,
    165357, 147268, 2545, 236869, 243477, 166264, 297634, 68770, 171583, 78796, 50236, 127348,
    10544, 56231, 249247, 197403, 288954, 102617, 88904, 65436, 200821, 170717, 203328, 51902,
    56669, 105966, 238078, 99759, 31935, 101658, 289249, 77025, 284420, 13544, 118091, 202542,
    110218, 87325, 78421, 12719, 173566, 42776, 106516, 12784, 316365, 203369, 248729, 183671,
    24875, 138760, 300241, 14020, 261949, 350759, 12934, 203722, 95501, 225341, 167906, 124033,
    183719, 326284, 245046, 124759, 346091, 61186, 351186, 150819, 134532, 342951, 180871, 349099,
    327987, 88335]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 5, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22271, 29834, 127020, 37301, 155144, 232090, 54875, 9262, 80272, 164277, 40833, 246939, 98426,
    27644, 48249, 82215, 200154, 31023, 222125, 91465, 224037, 63227, 22735, 63298, 38310, 50236,
    119955, 119922, 152864, 127217, 29933, 342882, 232003, 113770, 55215, 29969, 175634, 170177,
    120032, 144861, 41251, 75738, 120019, 154157, 31446, 276314, 48265, 275274, 185091, 10359,
    197403, 23077, 23001, 56109, 1669, 56231, 75888, 64483, 1114, 104921, 1507, 188698, 155458,
    114342, 89541, 1464, 202557, 1535, 235496, 165357, 30371, 290836, 170731, 24483, 56669, 10150,
    104957, 77196, 48397, 127434, 104458, 249247, 1073, 56672, 53959, 183518, 209152, 92103,
    143127, 131738, 173751, 215672, 147268, 28232, 302588, 203328, 269943, 12481, 54513, 92851,
    305930, 181815, 54543, 230675, 55796, 51022, 37946, 2326, 82590, 3403, 56331, 120773, 144893,
    77337, 207127, 102880, 65952, 87191, 112201, 48713, 135131, 159218, 122063, 93070, 13544,
    165728, 68770, 257925, 211916, 223734, 220287, 293988, 34031, 68264, 192053, 81021, 173977,
    12855, 14020, 191802, 39716, 78796, 192227, 224970, 1427, 129466, 183261, 288938, 166728,
    155549, 251725, 114400, 147473, 24496, 25444, 105966, 226775, 25518, 159439, 156115, 99759,
    290813, 198216, 122133, 77025, 242349, 66726, 13348, 93197, 224364, 58448, 326530, 66957,
    176964, 118091, 253229, 131549, 28598, 110253, 290673, 111301, 144758, 42734, 111322, 171513,
    291037, 12737, 171526, 314759, 243718, 256943, 171583, 138746, 156655, 152262, 341887, 24875,
    288991, 41952, 285226, 165872, 300241, 159630, 33823, 77803, 154430, 155985, 3152, 34419,
    350759, 283040, 59141, 207375, 115611, 173318, 283161, 355607, 71563, 212534, 6628, 214060,
    208509, 233648, 157588, 264262, 265568, 350621, 322374, 167906, 45596, 236950, 318699, 316504,
    128879, 360131, 208680, 346031, 326286, 349525, 157940, 193892, 145188, 245046, 140725,
    328914, 258069, 341353, 179160, 7744, 302148, 251396, 214264, 88031, 124643, 245371, 304435,
    124718, 189629, 124759, 319576, 346091, 306796, 46585, 19263, 287073, 351186, 280892, 54311,
    286269, 264583, 351527, 282864, 289019, 277533, 20129, 151036, 160888, 338388, 176114, 61723,
    324021, 187941, 199259, 342942, 203063, 250091, 260327, 231150, 21468, 266645, 250761, 357305,
    246636, 327987, 275835, 142604, 277842, 328655, 74903, 189907, 342006, 255849, 109164, 188463,
    278977, 47919, 21938, 311433, 234794, 209060]
private theorem eq33 : m27 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [20, 75384, 54805, 91399, 127029, 22399, 22424, 219449, 170065, 30004, 100652, 136150, 343,
    48237, 257559, 48177, 40807, 53932, 111864, 232480, 170105, 103761, 54913, 334, 35519, 89242,
    9439, 34792, 28163, 22410, 145403, 232368, 224027, 10546, 164725, 120177, 27944, 229980,
    230628, 91679, 136917, 127382, 134108, 80539, 172720, 164379, 88927, 170366, 112094, 1304,
    131682, 55372, 128531, 176654, 55331, 134581, 185215, 76596, 101412, 89402, 76038, 64630,
    1501, 164738, 89709, 170618, 57672, 170662, 183600, 51876, 275350, 57199, 207499, 188737,
    248727, 175451, 14989, 240270, 138815, 77070, 209721, 7086, 71800, 26500, 225492, 228570,
    264281, 19396, 141441, 143781, 277462, 278572, 195086, 275686, 113728]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [91399, 22399, 54805, 75583, 100626, 127029, 91354, 30004, 100652, 170065, 219449, 80252, 27569,
    48229, 104127, 48177, 129391, 54913, 232480, 334, 35519, 83284, 64173, 83132, 153991, 31391,
    145403, 55000, 34792, 155203, 170153, 57641, 91677, 112094, 248708, 1304, 64396, 91879, 38471,
    224050, 230628, 1650, 76596, 49654, 127382, 134199, 80916, 64966, 262672, 27944, 33851,
    164379, 103441, 11117, 170366, 680, 134104, 131682, 161254, 35654, 41164, 112029, 57672,
    51227, 161828, 229980, 1013, 1374, 120628, 120432, 111952, 109707, 136917, 1501, 23687, 92717,
    297617, 90085, 183600, 289249, 186185, 148035, 28307, 128477, 210849, 220211, 207499, 128531,
    13801, 275299, 156385, 248727, 175451, 181826, 192066, 133836, 77070, 30601, 217203, 6754,
    59944, 26413, 306624, 322358, 183719, 26500, 245123, 332899, 268715, 268767, 201961, 141441,
    277462, 129006, 126253, 231943, 62335, 342663, 338612, 113728]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [221764, 75476, 75583, 22424, 100652, 203545, 91354, 127084, 54818, 219449, 40807, 91420, 75553,
    127168, 82069, 48177, 134857, 179, 343, 48237, 257559, 103761, 258499, 53932, 120065, 80539,
    38375, 22742, 153991, 76087, 170105, 206994, 170271, 85521, 83284, 164725, 164738, 11117,
    64396, 28163, 134104, 224050, 82615, 100725, 127975, 10544, 136917, 88927, 214368, 131682,
    31649, 31391, 288954, 2545, 90085, 104891, 166264, 176654, 12784, 326556, 240270, 409, 134581,
    127540, 127348, 1650, 76596, 101412, 87372, 37614, 64630, 63987, 64173, 10228, 103456, 120827,
    65436, 258905, 130484, 25312, 185607, 289249, 112453, 67884, 58920, 235826, 87325, 253323,
    42776, 106516, 188737, 316365, 203369, 248729, 138760, 114907, 181826, 302737, 295602, 135547,
    352576, 26500, 124685, 293342, 352791, 19396, 150819, 280912, 143781, 277462, 187985, 236510,
    20489, 62335, 320170, 237152, 278572, 275679]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 3, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [221764, 22399, 91399, 9133, 75583, 203545, 91354, 100626, 75553, 119885, 80252, 48177, 80539,
    257559, 53932, 82069, 104127, 48237, 287225, 170065, 334, 120065, 153991, 54913, 55000, 22742,
    89246, 164725, 170153, 312647, 206994, 112094, 250935, 224050, 100725, 83284, 313283, 127540,
    57641, 11117, 64396, 166264, 103441, 38579, 28381, 109707, 55832, 214368, 131682, 35654,
    109649, 82615, 65436, 80916, 64966, 289249, 215580, 326556, 1374, 127348, 120628, 91677,
    37614, 63987, 30180, 31333, 63821, 23687, 288954, 98563, 121336, 2545, 82402, 51227, 263438,
    130484, 183600, 39283, 57149, 32260, 15288, 90161, 112453, 148035, 28307, 105525, 67087,
    232939, 53233, 316365, 156385, 203369, 153015, 181826, 6754, 302737, 290614, 59944, 276902,
    135547, 183719, 26500, 52329, 316577, 129006, 136473, 347140, 189816, 62335, 126687, 275679]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 1, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [22271, 221764, 9086, 75476, 37301, 22424, 75583, 82069, 54873, 40807, 127084, 54818, 40833,
    48249, 75553, 203545, 83108, 100725, 200154, 225681, 54947, 257559, 31023, 170271, 80539,
    48237, 23204, 53932, 91420, 232003, 120065, 206983, 103761, 22794, 38375, 343, 262245, 258499,
    179, 130260, 206994, 38310, 10630, 85521, 85331, 28163, 134075, 63860, 185091, 28779, 136185,
    257540, 249276, 50330, 119922, 275274, 103456, 276314, 120367, 214368, 23101, 55842, 164725,
    131682, 31649, 31391, 56231, 109724, 243011, 143111, 11117, 164738, 41249, 131626, 82615,
    243477, 127540, 75884, 76596, 10544, 77196, 48389, 155458, 127409, 10838, 134155, 76355,
    37946, 209152, 88904, 154303, 87189, 130484, 127825, 12481, 202513, 31295, 54543, 24281,
    130302, 37614, 111552, 249247, 98598, 64630, 30165, 202557, 88927, 83331, 55830, 1611, 48377,
    1507, 137434, 165357, 147268, 82402, 2627, 336453, 200821, 263258, 166264, 173813, 51902,
    185607, 135028, 13544, 122361, 3912, 54168, 68770, 111322, 131469, 177037, 68154, 42776,
    106516, 176654, 293988, 171583, 68256, 12784, 190166, 240270, 12855, 160491, 127348, 1650,
    101079, 185215, 120432, 104458, 41242, 51022, 1073, 63987, 160534, 1095, 170506, 64173, 10228,
    288954, 127624, 65330, 120762, 102880, 65436, 258905, 247151, 38658, 81301, 121960, 185574,
    165493, 203328, 315131, 269943, 92851, 57199, 48713, 105966, 122032, 78267, 80716, 207257,
    135180, 105153, 250949, 67674, 31935, 101658, 289249, 13348, 181583, 284420, 84249, 68593,
    67884, 159520, 118091, 235830, 202542, 121722, 110218, 87325, 78421, 131549, 12719, 173566,
    111309, 159608, 340232, 215910, 253323, 106488, 24716, 122565, 188737, 316365, 203369, 248729,
    172840, 211397, 89858, 122670, 93325, 94034, 106647, 41952, 138760, 138813, 193433, 276757,
    193470, 95493, 225341, 295602, 354930, 135547, 259577, 183719, 168157, 157883, 245046, 124620,
    124755, 346091, 61186, 162244, 277279, 184478, 264448, 351186, 280892, 150761, 19396, 318396,
    53751, 150819, 8701, 213131, 143781, 145484, 62166, 307002, 246234, 21468, 111445, 255625,
    342951, 293202, 317051, 180871, 231974, 357803, 240990, 21644, 318663, 246622, 237152, 349099,
    279251, 352051, 278572, 40691, 195048, 109164, 113629, 275679, 47919]
private theorem eq38 : m27 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [155144, 27555, 27644, 246918, 52528, 30999, 163282, 342882, 164339, 40919, 161551, 9416,
    111864, 89394, 127434, 55787, 265744, 134108, 121348, 205666, 22685, 129919, 101412, 203231,
    114342, 64483, 80793, 41299, 143127, 267408, 24421, 291037, 166972, 173977, 114907, 31052,
    170105, 101101, 236698, 28402, 51143, 76038, 99698, 219594, 112066, 63821, 77395, 131177,
    184234, 57149, 38020, 104891, 92263, 159439, 138057, 220188, 297634, 58490, 2975, 39606,
    122634, 183671, 24795, 15498, 210445, 289597, 18483, 72710, 217973, 46499, 325733, 260172,
    269378, 251445, 266645, 208967, 169757]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 7, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [29834, 9262, 9123, 155144, 127020, 27644, 63298, 127168, 224037, 119955, 342882, 30999, 163282,
    40919, 83284, 111864, 127434, 10359, 197403, 113770, 22742, 170105, 114342, 64483, 134104,
    120773, 267408, 2545, 121348, 104891, 173977, 28381, 101412, 219594, 112066, 77395, 57149,
    38020, 56669, 159439, 77025, 58448, 297634, 207485, 2975, 291037, 183671, 173967, 114907,
    45596, 326284, 140725, 352791, 54311, 280912, 260172, 269378, 320170, 266645, 118811]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 5, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [63265, 9123, 27481, 100633, 27555, 119888, 30999, 246918, 52528, 242675, 163282, 153567, 27951,
    9416, 48284, 164339, 111864, 55787, 263208, 129, 113764, 22742, 83284, 170105, 80793, 120399,
    2545, 51788, 205666, 191759, 166972, 200961, 164395, 145491, 28381, 164656, 51106, 236698,
    10265, 41193, 219594, 112066, 63821, 31669, 35649, 236835, 120715, 103563, 77395, 131177,
    39288, 57149, 12417, 38020, 104891, 92263, 341793, 243360, 159439, 138057, 58063, 14295,
    297634, 28307, 207485, 2975, 118133, 122634, 183671, 54269, 289597, 326284, 217973, 255259,
    118811, 195012, 252258, 208967, 255958]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 7, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [34144, 9123, 9262, 127020, 119888, 63265, 27644, 63298, 91354, 242675, 52542, 119885, 48284,
    197403, 23001, 27951, 83284, 261781, 113764, 9833, 127434, 230683, 64483, 31669, 56342, 51788,
    205666, 122520, 173977, 129, 263168, 28381, 10265, 80793, 63821, 236835, 2545, 163480, 164976,
    57149, 53386, 38020, 56669, 105258, 58448, 118139, 183671, 87350, 182431, 260172, 269378,
    255259, 260317, 320170, 118811, 345426, 195012, 252258, 208967, 255958]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 5, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [221764, 90924, 127020, 75476, 91354, 75583, 54873, 9262, 82215, 246939, 257559, 80539, 82069,
    40833, 27644, 203545, 200154, 48249, 75553, 119888, 119885, 38310, 63227, 80252, 119937,
    119922, 53932, 48237, 103761, 22742, 63298, 91420, 249168, 258499, 38375, 76087, 343, 120065,
    91622, 179, 83284, 342882, 104207, 206994, 10359, 38545, 409, 534, 76103, 54595, 113770,
    100725, 23101, 120032, 197403, 23001, 63860, 127540, 75884, 109724, 64483, 164725, 63821,
    214368, 202247, 85331, 185091, 104925, 10840, 1507, 164738, 243100, 131682, 55419, 24281,
    111579, 28381, 22886, 127434, 134155, 41242, 63987, 31333, 37946, 11117, 88685, 64396, 98563,
    64966, 224970, 134581, 38486, 130302, 77196, 48397, 230683, 249247, 88927, 55832, 103456,
    91834, 288954, 165357, 147268, 82615, 164976, 154303, 51788, 80922, 185574, 203328, 29074,
    127825, 12481, 111322, 12784, 1650, 56231, 98583, 120432, 37614, 89541, 55796, 98598, 56672,
    1095, 188698, 89753, 133702, 221966, 127624, 3403, 173740, 173751, 215672, 2545, 251725,
    120827, 53352, 65436, 87191, 130484, 318231, 43175, 247151, 11286, 81301, 39342, 112201,
    166264, 262672, 29102, 56669, 40502, 110059, 272992, 68770, 42776, 106516, 293988, 215580,
    68264, 316365, 326556, 173967, 173977, 305930, 190348, 105076, 127348, 23877, 51022, 30180,
    2326, 236835, 100372, 153324, 121336, 82402, 2016, 51227, 134239, 200821, 29034, 302588,
    240820, 114400, 252838, 57149, 58697, 54513, 48713, 118168, 105966, 135131, 250490, 78267,
    122063, 156115, 15288, 57261, 207257, 135180, 105153, 93685, 31935, 128262, 290813, 189086,
    77025, 112453, 13348, 260773, 250818, 232705, 36304, 37637, 2768, 58269, 36328, 43390, 122236,
    106103, 13409, 51982, 210638, 247222, 138186, 36017, 148285, 189161, 203255, 118256, 37713,
    276399, 13544, 58448, 84249, 145988, 67884, 3825, 138891, 37728, 87325, 105525, 253229,
    257925, 110253, 111309, 249319, 78524, 81488, 171583, 203369, 248729, 256955, 152262, 38122,
    172840, 211403, 78683, 106647, 12836, 268188, 360293, 262005, 59647, 84707, 349443, 355607,
    302737, 290614, 59944, 264262, 276902, 322374, 167906, 135547, 182431, 346031, 183719, 326284,
    7268, 26500, 349525, 26536, 157940, 245032, 145188, 245046, 96019, 152953, 268817, 293342,
    124759, 96093, 319576, 196687, 268968, 346091, 306796, 46567, 182565, 351186, 223136, 73128,
    19396, 150819, 125489, 141450, 8722, 213131, 282864, 143781, 145484, 274231, 136473, 102488,
    187985, 342928, 208732, 255259, 326215, 36936, 307002, 246238, 236510, 189816, 62335, 250662,
    338465, 345610, 344196, 142180, 311807, 320170, 118811, 345426, 363000, 119048, 255958,
    109164, 188463, 47863, 275679]
private theorem eq43 : m27 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 1, -4) (1, 1, 0) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [22271, 29834, 9123, 22424, 37301, 98420, 164277, 63265, 48177, 155144, 127084, 40807, 127168,
    83108, 31023, 52542, 54818, 232003, 224037, 134857, 22735, 75849, 275274, 144861, 28779,
    11008, 28163, 11035, 85521, 119955, 54543, 76596, 10544, 243011, 143111, 276314, 209152,
    323253, 176654, 12855, 241981, 155458, 64630, 1073, 10228, 31391, 25312, 165493, 315131,
    269943, 57199, 93070, 235830, 202542, 122361, 131549, 291037, 314759, 190174, 193470, 261062,
    45596, 124685, 269378, 347140, 21468, 266645, 21644, 237152, 278572]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 3, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [22271, 34144, 54802, 214798, 9133, 164277, 29834, 48177, 104127, 40335, 52542, 224037, 334,
    54913, 224050, 155144, 9846, 9833, 154, 10150, 76625, 11008, 38987, 122520, 31108, 170153,
    164700, 266924, 23687, 31446, 323253, 181815, 57641, 77179, 120628, 55963, 155458, 235672,
    209152, 211798, 207127, 263438, 315131, 276330, 131989, 257862, 93070, 118329, 106500, 291037,
    114756, 68813, 314759, 34031, 24875, 42948, 81021, 285226, 6754, 45596, 168056, 136493,
    250623, 200624, 347140, 126687, 142604]
private theorem eq45 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 1, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [9086, 34144, 54802, 214798, 9123, 40807, 54818, 127238, 127084, 27951, 52542, 76319, 48284,
    104191, 129, 23204, 83108, 232003, 9833, 261781, 120367, 154, 275274, 10150, 143111, 28779,
    28163, 98486, 122520, 120120, 160491, 10544, 63931, 170506, 235672, 10228, 143101, 86020,
    31669, 209152, 127742, 315131, 340232, 68154, 118139, 130260, 263168, 241981, 57641, 185215,
    76596, 155458, 127409, 111552, 64630, 1073, 81041, 276314, 252643, 31649, 31391, 211798,
    56342, 336453, 56507, 269943, 200863, 276330, 25401, 57199, 122032, 181583, 42476, 52578,
    43445, 267577, 258666, 122361, 121722, 223716, 131549, 106500, 114756, 82457, 175440, 42948,
    190166, 254302, 259413, 193470, 348778, 354456, 260172, 269378, 250623, 347140, 293202,
    318663, 21656, 237152, 278572, 195012]
private theorem eq46 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 3, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [22271, 34144, 54802, 214798, 9133, 48223, 29834, 104127, 34207, 127084, 40335, 52542, 54818,
    334, 48284, 153107, 83108, 23204, 9846, 224050, 9833, 129, 75849, 275274, 252643, 28779,
    11008, 28163, 11912, 122520, 154, 129415, 31108, 164700, 10544, 266924, 23687, 76625, 31669,
    163114, 38987, 323253, 118139, 130260, 263168, 170153, 1002, 160491, 57641, 101084, 77179,
    76596, 23041, 64630, 144861, 235672, 207072, 127742, 211798, 263438, 33723, 38821, 315131,
    200863, 276330, 43274, 25401, 131989, 257862, 223716, 118329, 106500, 106539, 114756, 314759,
    34031, 82457, 175440, 42948, 190166, 181815, 321748, 257193, 193470, 354456, 260172, 272039,
    269378, 218654, 250623, 200624, 333359, 347140, 237152]
private theorem eq47 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 1, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [22271, 29834, 88371, 22363, 22440, 29878, 131330, 100626, 91354, 82069, 119922, 104127, 48229,
    232090, 219464, 235644, 113770, 119855, 127129, 82215, 246939, 85312, 161551, 54913, 202224,
    55049, 31108, 9480, 118883, 63227, 163388, 33851, 144818, 334, 80252, 103385, 312647, 100744,
    83284, 9846, 153107, 120032, 38411, 170153, 23231, 226088, 203309, 63889, 153126, 1374,
    104775, 57641, 56109, 91677, 127434, 188698, 76822, 120432, 1507, 55885, 23687, 89306, 41264,
    86849, 10582, 10840, 230683, 184877, 693, 235734, 231045, 11117, 31446, 250797, 176314,
    303368, 10359, 182996, 53959, 170254, 55566, 224050, 119058, 38429, 224962, 77179, 56231,
    112069, 31333, 41346, 49621, 197403, 23313, 22886, 55963, 55757, 266924, 30204, 130284, 1442,
    76662, 28178, 86709, 54636, 75888, 55796, 109634, 37946, 170375, 23905, 1535, 134199, 28119,
    40408, 154157, 1244, 104466, 10879, 23061, 120628, 51291, 164680, 41384, 81041, 63987, 104957,
    249247, 109707, 321447, 11499, 65683, 80841, 165259, 173357, 92666, 24341, 65723, 65237,
    103844, 134669, 320081, 137789, 191848, 80916, 24473, 87209, 275289, 64966, 121487, 276330,
    262672, 243205, 130049, 57176, 82351, 83330, 55692, 214609, 232653, 185450, 159056, 114199,
    35877, 35894, 89639, 41515, 65633, 156089, 155694, 3338, 163443, 131889, 28875, 81175, 127719,
    290467, 192106, 188923, 166728, 2434, 155549, 171188, 121336, 2016, 197905, 230906, 39205,
    78151, 267520, 263438, 134239, 188799, 41664, 200821, 29034, 302588, 53362, 31756, 121068,
    87230, 114400, 183600, 42257, 65000, 12495, 181522, 109869, 56669, 88704, 93197, 171343,
    284606, 58526, 118091, 249507, 59023, 253229, 68078, 289290, 156334, 301693, 115329, 249380,
    293860, 137884, 253357, 195377, 106572, 52096, 92416, 165034, 256955, 165043, 305930, 181815,
    211409, 300241, 32573, 15041, 284609, 276366, 3125, 89874, 66454, 53531, 40564, 219906, 88589,
    49008, 185865, 173339, 104598, 119749, 146894, 237293, 155247, 11573, 89769, 303622, 11596,
    171143, 3403, 211798, 236211, 173740, 100372, 207127, 51763, 90085, 12339, 231446, 51227,
    164976, 56899, 185550, 159117, 235523, 43175, 43188, 171273, 11286, 37989, 50385, 11912,
    243177, 284515, 77469, 198190, 305011, 105980, 25475, 94159, 57204, 156115, 98890, 77025,
    159450, 185649, 271320, 201684, 202683, 54149, 262703, 145988, 50468, 249370, 58980, 68004,
    119222, 138632, 138942, 181793, 257925, 118329, 111301, 123044, 131869, 24104, 130102, 105575,
    67087, 200400, 12776, 230005, 52127, 53233, 77621, 266746, 13801, 190318, 203818, 38122,
    172840, 85976, 278855, 176700, 271225, 106661, 43692, 105724, 106694, 284558, 24883, 231245,
    137918, 78758, 159630, 115540, 221505, 161330, 33823, 39716, 297554, 14080, 133850, 186121,
    293223, 67556, 28691, 283161, 144861, 51423, 166693, 166009, 185488, 183261, 173751, 36166,
    262293, 57787, 221818, 238056, 120968, 12374, 100334, 12522, 112526, 105150, 296445, 144718,
    112439, 122887, 289249, 122153, 132389, 186185, 13348, 101751, 66904, 13544, 48754, 235823,
    257910, 78405, 112836, 28598, 110253, 78524, 171498, 166438, 34865, 314759, 283128, 4199,
    42817, 171541, 83977, 308888, 316403, 36450, 87650, 339798, 32537, 24855, 171644, 165063,
    25856, 105691, 106753, 206414, 115592, 58631, 224900, 303340, 25022, 211855, 136658, 4793,
    77909, 2326, 28997, 283085, 122063, 122065, 200354, 189086, 242349, 203354, 215557, 128488,
    29187, 173582, 29234, 170907, 288991, 78796, 77089, 128645, 34596, 159698]
private theorem eq48c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [197024, 257097, 348558, 69067, 207597, 306265, 258217, 144579, 115818, 274774, 177700, 216304,
    106992, 335540, 279953, 166987, 263625, 287444, 312076, 178053, 69686, 306323, 314838, 259101,
    16146, 192731, 201349, 317528, 227346, 148741, 204222, 107253, 257142, 184367, 235217, 44255,
    330462, 306447, 306448, 300779, 323460, 161016, 279061, 182031, 53594, 291218, 221934, 160839,
    212209, 171866, 116500, 70175, 148963, 304159, 249722, 257980, 70241, 195625, 116628, 5645,
    241015, 237659, 347536, 227474, 26101, 212240, 355016, 356853, 16679, 16708, 149113, 44447,
    273284, 16819, 348683, 201830, 202187, 263924, 332470, 361445, 111419, 116814, 287686, 91249,
    326614, 355059, 16879, 238791, 328604, 301716, 342916, 269989, 167680, 99228, 107679, 184429,
    36657, 261024, 351370, 26216, 139913, 157223, 262423, 295449, 160042, 157252, 157277, 244614,
    110712, 81746, 149480, 322258, 224567, 81782, 256533, 99237, 244653, 101987, 54241, 348731,
    355607, 324914, 30601, 59812, 306554, 261333, 45381, 204583, 344437, 306560, 157519, 59865,
    6754, 350482, 271676, 228276, 281880, 59944, 318314, 95555, 276902, 265845, 306617, 157644,
    146522, 153655, 299858, 220786, 182386, 45580, 306665, 149918, 318699, 315592, 157774, 135547,
    359627, 149988, 183719, 332399, 362235, 26495, 26500, 168056, 228530, 140682, 272747, 99321,
    245032, 328473, 174572, 228616, 287196, 168277, 172184, 187170, 72415, 143708, 270780, 273834,
    150254, 18270, 329805, 60109, 46111, 258069, 197336, 258091, 306693, 153519, 305221, 179192,
    302148, 343860, 46269, 316520, 124503, 60265, 88031, 72553, 236645, 306713, 96019, 182525,
    158234, 305514, 124769, 363646, 187465, 140937, 319576, 135690, 306739, 153070, 346091,
    212887, 282123, 361522, 286983, 19157, 306778, 324381, 306122, 241871, 200605, 199130, 125205,
    46585, 287073, 305607, 278277, 8413, 330049, 61506, 262080, 312830, 306848, 274105, 125391,
    306874, 229050, 218165, 312498, 46869, 239542, 125489, 239575, 8719, 279563, 223181, 90825,
    162296, 303689, 351527, 277404, 47011, 347113, 144687, 73465, 249159, 333143, 289019, 134532,
    61603, 73563, 353592, 284106, 61700, 292561, 169318, 260218, 175017, 262865, 262198, 237238,
    151114, 218654, 141852, 205280, 210537, 189772, 252496, 200624, 99436, 141909, 187985, 333169,
    307002, 307014, 197159, 307034, 251030, 236510, 229451, 288665, 175069, 97799, 21083, 361124,
    266606, 357144, 246455, 279224, 49301, 347896, 250193, 175152, 21320, 50124, 235909, 151579,
    133346, 201243, 180739, 229668, 319243, 229684, 50552, 307157, 180765, 255583, 137113, 342663,
    307187, 339633, 196570, 265020, 279232, 361425, 126687, 307209, 200734, 240799, 126689,
    213606, 255723, 299287, 206174, 337436, 142604, 278640, 199953, 296349, 191556, 255849,
    331211, 255987, 319891, 21883, 270270, 342697, 355877, 98192, 103722, 278591, 293074, 151819,
    278456, 205950, 75318, 321788, 22150, 346654, 22217]
private theorem eq48c450 : m48c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1,
  0) c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1, 0)
  (c48c0 ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [38271, 219405, 50686, 257020, 37278, 9133, 64, 22399, 127020, 40833, 91399, 155144, 258493,
    164277, 170065, 119826, 242813, 134806, 200154, 129391, 119885, 27644, 63283, 201528, 9262,
    63251, 49504, 63298, 75738, 55113, 22735, 9893, 50268, 55000, 119955, 48265, 35541, 75657,
    230628, 129896, 175634, 34883, 10105, 185091, 23001, 144385, 104507, 279011, 342882, 120019,
    275219, 38579, 127382, 35654, 317421, 10625, 170320, 112029, 89541, 680, 134909, 161254,
    103479, 127288, 64534, 86035, 183518, 197685, 91465, 131040, 101084, 64154, 1669, 51022,
    170731, 41038, 105076, 27738, 112094, 235496, 215627, 210100, 293937, 165357, 28976, 42181,
    24263, 260707, 51692, 56124, 234842, 48389, 64483, 1427, 56672, 152020, 23134, 262535, 303600,
    13022, 303287, 39283, 202498, 147788, 243666, 77803, 23233, 222239, 183520, 50954, 1464,
    134929, 92103, 25181, 145390, 144482, 101564, 147268, 166234, 11801, 54459, 236780, 226736,
    226767, 93070, 118110, 106361, 130121, 32480, 173221, 256943, 156616, 156626, 24875, 165872,
    181826, 270225, 15009, 68411, 207320, 185799, 84030, 77070, 164085, 103634, 173318, 131719,
    1124, 27861, 111952, 131122, 202557, 129466, 207090, 164216, 137487, 65867, 29023, 11784,
    109824, 170750, 24054, 203328, 54513, 12045, 48713, 186155, 177246, 105966, 135131, 15229,
    144525, 36245, 66726, 57431, 13482, 191944, 58448, 37458, 4005, 253271, 290673, 210122,
    128531, 42734, 226506, 303411, 297662, 220288, 232937, 42784, 88774, 243718, 34031, 305913,
    14955, 152262, 132153, 13918, 243831, 32559, 122765, 285226, 173977, 118420, 114937, 29367,
    67437, 12885, 3152, 34419, 92511, 176732, 115611, 210240, 115012, 328314, 328834, 45247,
    214060, 59855, 264262, 7021, 322358, 322374, 45596, 316504, 208680, 167985, 346031, 346948,
    328886, 228503, 349525, 168180, 124291, 228580, 275516, 217742, 168370, 245123, 60092, 95871,
    259776, 268715, 60280, 258175, 245371, 305805, 256709, 343342, 189643, 18789, 163924, 353812,
    351142, 277336, 351186, 318378, 286269, 264583, 317035, 158822, 348914, 292653, 332791,
    129006, 276045, 73837, 102488, 203063, 231943, 347140, 62335, 21396, 250250, 130912, 352452,
    180901, 224802, 362005, 199833, 250761, 169591, 37122, 113634, 75045, 354914, 191248, 277957,
    117626, 118844, 173070]
private theorem eq49 : m48 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [102192, 22276, 90896, 37301, 248672, 63135, 54875, 91371, 127029, 31023, 75543, 27577, 30004,
    35519, 29933, 184820, 127217, 252573, 145403, 219449, 188599, 129451, 321712, 130293, 83132,
    129502, 22410, 33641, 171015, 248708, 89389, 51431, 56496, 104921, 127975, 127398, 49654,
    49582, 63821, 222191, 91879, 31391, 176323, 23195, 196807, 51480, 66982, 156578, 161828,
    236346, 229980, 1013, 28726, 55712, 55913, 80781, 27873, 28402, 111552, 104458, 86871, 1501,
    40348, 98677, 56319, 215672, 261845, 81263, 91987, 65995, 242315, 177251, 226775, 67636,
    121654, 224880, 258692, 148035, 135290, 148133, 136292, 14837, 67117, 215576, 177642, 175451,
    106751, 192066, 176713, 106836, 276876, 236950, 214264, 292113, 124864, 124903, 201961,
    218036, 125362, 277525, 97409, 126253, 189816, 304845, 21437, 205926, 275835, 278429, 304918,
    318202, 129295]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [221764, 102192, 22276, 34172, 22336, 154, 246907, 63135, 31023, 27577, 126997, 184, 219449,
    236757, 145403, 75543, 34765, 188599, 155489, 143077, 83132, 34233, 82316, 27992, 10917,
    89389, 22410, 33641, 104145, 229980, 303387, 241153, 223579, 176323, 34842, 49654, 230892,
    63821, 248708, 231382, 91879, 101016, 129998, 258692, 66982, 161828, 1013, 28356, 55712,
    89327, 127398, 80781, 28402, 219709, 23371, 171015, 104458, 86871, 222191, 12103, 64919,
    137421, 3352, 98677, 209154, 147236, 159208, 307388, 12315, 147283, 81263, 144176, 224438,
    191355, 132311, 242112, 67636, 121654, 93802, 156252, 211893, 129530, 130369, 129676, 136292,
    67117, 68803, 177642, 175451, 106751, 192066, 59801, 71533, 311663, 45418, 321691, 287919,
    357415, 141043, 357212, 326412, 83051, 126253, 189816, 304845, 288826, 260648, 316327, 205926,
    278429]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [221764, 90896, 34144, 75583, 248672, 63135, 154, 22658, 91371, 54875, 31023, 203545, 184820,
    127107, 120065, 89246, 38545, 241981, 34842, 242822, 63821, 248708, 64396, 86658, 263241,
    89389, 173395, 127540, 129451, 214368, 109649, 223579, 176323, 209152, 56319, 289145, 12315,
    226362, 215672, 137688, 147281, 326456, 166266, 32260, 257862, 28726, 164700, 321712, 28381,
    127398, 34856, 80781, 27873, 49654, 114149, 231419, 98677, 56748, 128046, 307388, 2545, 81263,
    51431, 65436, 58697, 252887, 93802, 224880, 148035, 105525, 129530, 111322, 156578, 14837,
    118375, 215580, 177642, 80976, 203369, 14942, 175451, 106613, 12836, 105698, 106751, 323663,
    6822, 290614, 6975, 217356, 236950, 357415, 26536, 225432, 292113, 124864, 136473, 189816,
    281360, 275839, 275679, 30873]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -1, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [221764, 22276, 90896, 34144, 75583, 248672, 154, 144844, 91371, 126997, 246907, 54928, 184820,
    35503, 86002, 236757, 231393, 120065, 22410, 63378, 10917, 127107, 34765, 129423, 188599,
    241981, 89246, 86871, 248708, 38545, 143077, 57077, 34842, 242822, 127540, 129451, 171015,
    230892, 28744, 37619, 37952, 27992, 56319, 289145, 173395, 161828, 80977, 33641, 28726, 55712,
    164700, 321712, 28381, 55913, 76790, 49582, 1060, 76127, 223579, 207072, 98677, 146591,
    159208, 307388, 226362, 215672, 101037, 51431, 65436, 128127, 191355, 132311, 257862, 121654,
    12645, 316770, 115141, 93802, 156252, 129530, 130369, 66982, 118399, 215580, 173932, 203369,
    14942, 323663, 311663, 287919, 357415, 131475, 316912, 26536, 179046, 153396, 72135, 141043,
    182637, 83051, 136473, 73859, 189816, 255609, 275835, 331231]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -3, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [221764, 75413, 80218, 34144, 50686, 22276, 27438, 257020, 9133, 64, 22399, 34172, 33520,
    129391, 154, 184, 134806, 91399, 22780, 126997, 105, 22410, 170065, 100664, 27577, 246907,
    104145, 34765, 34842, 299, 236757, 109527, 98462, 129423, 127107, 35503, 55000, 242822,
    145403, 201528, 242813, 119955, 63298, 127288, 119725, 242697, 296431, 230858, 22735, 50984,
    91465, 104225, 188599, 34233, 34456, 234872, 83432, 263225, 287232, 114128, 49504, 55174,
    52562, 27992, 207016, 223579, 248708, 680, 10917, 33641, 75738, 48265, 101084, 48389, 37952,
    77161, 24263, 55712, 55913, 134929, 152020, 23134, 181363, 309378, 82316, 38579, 64154,
    219709, 49582, 91047, 86871, 54053, 88927, 164621, 303387, 197778, 210100, 65300, 236834,
    131809, 106378, 147400, 260707, 127348, 51684, 234842, 76790, 183520, 230892, 202557, 114162,
    32189, 35568, 170366, 188687, 109968, 83612, 77229, 64782, 102579, 92044, 53052, 154210,
    114222, 92633, 114289, 176453, 111109, 207072, 293937, 1853, 257583, 171106, 209154, 236631,
    289145, 39222, 3495, 166234, 39283, 81358, 135108, 242112, 111649, 67636, 153199, 32314,
    93802, 253196, 4005, 68749, 130369, 106361, 210122, 136292, 66982, 128544, 161828, 32498,
    80977, 29322, 77682, 1124, 80781, 23371, 111952, 222239, 28744, 129466, 76127, 117874, 112094,
    37619, 127706, 80638, 104999, 51377, 261402, 261801, 164898, 272831, 93590, 2298, 207090,
    98677, 172850, 146591, 288954, 240315, 13022, 159208, 92103, 307388, 198157, 28976, 144176,
    152051, 29023, 154303, 128127, 129998, 202584, 24054, 320531, 109793, 33938, 243360, 132311,
    284327, 25458, 289241, 121652, 156158, 66726, 258692, 266951, 267603, 177540, 51528, 152167,
    138644, 226937, 122410, 68711, 156312, 129676, 290673, 257646, 122448, 129695, 67022, 129545,
    303411, 297662, 118399, 297726, 171583, 173932, 305913, 111365, 220334, 156655, 317289,
    171609, 173967, 166482, 115434, 93337, 87350, 13924, 201403, 110288, 189182, 105741, 181826,
    148335, 106916, 303910, 210282, 84453, 322052, 90575, 257256, 16035, 361999, 362032, 259172,
    348228, 216747, 287597, 174210, 16637, 186503, 287613, 244468, 356869, 291389, 273307, 208183,
    52279, 253997, 186569, 208195, 360984, 186609, 231067, 140300, 339886, 71533, 162145, 311663,
    7011, 228338, 321691, 17797, 322358, 283378, 34654, 134715, 259544, 160210, 357415, 328886,
    326732, 316912, 349525, 179046, 288047, 150084, 153402, 72135, 168180, 45886, 258175, 343342,
    335753, 189643, 254934, 230345, 303050, 168918, 286265, 347077, 176084, 83051, 286366, 317207,
    162328, 107802, 229340, 73837, 255513, 126464, 21389, 352696, 133938, 288826, 199833, 341677,
    260648]
private theorem eq54 : m48 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [38271, 102192, 82041, 22336, 155144, 63135, 31575, 31023, 236, 9262, 231395, 127020, 83132,
    217, 23001, 144393, 164277, 88728, 55113, 241981, 224306, 127382, 231382, 131719, 105076,
    137324, 222191, 131600, 91879, 81263, 1669, 175469, 51022, 131122, 56672, 76519, 137421,
    152036, 101016, 144864, 12203, 211350, 120694, 31872, 226753, 66061, 36245, 93070, 121737,
    211893, 177125, 175451, 92436, 45418, 256709, 326412, 158605, 150907, 276045, 304845, 250250,
    180901]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [82041, 22336, 102355, 34188, 63135, 82093, 31575, 236, 28016, 85344, 170046, 104493, 27904,
    9262, 231395, 83151, 197618, 35566, 170271, 38570, 164510, 83132, 33595, 88728, 127192,
    241971, 224306, 231382, 28135, 226047, 161231, 137324, 131600, 91879, 137421, 152036, 144864,
    81263, 30442, 136232, 101177, 30264, 207308, 92436, 22508, 88866, 89327, 51106, 1203, 111579,
    175469, 51020, 242213, 91849, 48377, 76519, 137590, 30336, 238005, 173696, 196988, 272466,
    206221, 101016, 299524, 12203, 120694, 240361, 12018, 325559, 114393, 181675, 66061, 36245,
    223451, 121737, 4025, 114674, 249396, 221501, 14875, 177125, 198067, 105668, 114846, 32559,
    156703, 291044, 273255, 342380, 45418, 239129, 32946, 326412, 158605, 150907, 286437, 276045,
    304845, 250250, 360961]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [38271, 12, 127020, 22374, 54928, 221, 200154, 231393, 9262, 41038, 241981, 196746, 91879,
    38545, 63251, 88728, 55113, 144393, 36127, 34883, 23204, 275219, 64483, 104507, 56319, 173221,
    156616, 28726, 3225, 28381, 127396, 28402, 1049, 56672, 231420, 256918, 252988, 262172, 65436,
    58448, 129659, 243670, 42734, 249417, 243718, 198067, 203369, 152262, 266762, 32559, 280394,
    172018, 228503, 32946, 26536, 256709, 317035]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -5, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [12, 82041, 127020, 75453, 22374, 9275, 163215, 83114, 235655, 242768, 31062, 28016, 54928,
    197618, 217, 9262, 241981, 224306, 9401, 275219, 104493, 27904, 219421, 63251, 33595, 144393,
    41038, 36127, 22742, 88728, 184590, 88866, 164700, 111579, 23714, 231382, 252628, 131600,
    82185, 137935, 136647, 144864, 211350, 221501, 207308, 54907, 127192, 10190, 127396, 1049,
    76809, 242213, 226047, 55304, 30336, 31827, 51359, 64819, 335218, 43098, 206221, 152036,
    231420, 256918, 56319, 252988, 120694, 171243, 262172, 66655, 129659, 243670, 249421, 308877,
    177125, 198067, 92436, 226959, 100427, 291044, 149051, 220484, 311139, 287651, 6454, 172018,
    317035]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -7, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [38271, 221764, 219405, 34144, 90896, 37278, 9133, 214798, 127020, 54802, 75583, 48223, 248672,
    91371, 48249, 154, 9235, 40833, 126997, 63152, 164277, 27644, 63283, 22658, 258499, 63298,
    127107, 200154, 119826, 40335, 49504, 120065, 242813, 55113, 119885, 9262, 89246, 203545,
    136630, 63251, 23204, 35541, 35306, 34883, 55000, 9833, 184820, 63378, 22742, 144393, 185091,
    317421, 342882, 23001, 48265, 275219, 103434, 104507, 219543, 86035, 54928, 127288, 129415,
    242822, 127540, 303600, 214368, 223579, 38375, 85331, 63821, 86658, 38545, 155202, 41038,
    241981, 127471, 89541, 64483, 76253, 289145, 226349, 173395, 318231, 24054, 203328, 200863,
    32260, 28726, 51692, 129451, 101084, 127396, 38488, 23233, 111579, 183520, 1427, 175469,
    51022, 28744, 76625, 262535, 207072, 56319, 165357, 78112, 215672, 147268, 101037, 42181,
    247151, 112201, 166266, 147788, 118168, 210122, 42734, 14837, 303814, 122493, 122520, 67153,
    243718, 152262, 132153, 106613, 42948, 105698, 189182, 173977, 105076, 164700, 38579, 321712,
    28381, 27861, 1049, 131122, 56672, 55832, 1824, 221966, 165296, 56748, 256918, 159208, 307388,
    252988, 77337, 2517, 2545, 81263, 51431, 28978, 243324, 262172, 154303, 65436, 128127, 133731,
    121084, 57149, 121242, 136955, 58697, 15288, 207257, 25602, 252887, 263365, 295128, 36245,
    257862, 66748, 93802, 3944, 225137, 156262, 87325, 105525, 166397, 24645, 13638, 48822, 24657,
    106361, 243670, 253430, 249319, 156578, 130121, 118375, 266113, 291037, 114756, 156358,
    215580, 122604, 173221, 156616, 171583, 80977, 203369, 114815, 305915, 14942, 173967, 190335,
    66320, 243831, 147735, 12836, 186089, 165872, 118420, 323663, 220693, 276794, 301757, 311663,
    358557, 258060, 217356, 322374, 193695, 357415, 208680, 346031, 124117, 346948, 228503,
    349525, 26536, 225432, 153396, 72135, 124291, 286839, 362349, 275516, 124903, 182637, 317035,
    335400, 231596, 333636, 136473, 102488, 342928, 333359, 151141, 36936, 246238, 292817, 316307,
    224802, 169591, 281360, 275835, 266810, 275679, 331231, 75045, 277930]
private theorem eq59 : m48 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [12, 257020, 63135, 155144, 80539, 64, 53932, 222125, 201528, 252643, 279011, 91870, 10105,
    263241, 222184, 34842, 164725, 88685, 64396, 131682, 137688, 326456, 120019, 260707, 80781,
    30180, 103456, 89389, 12315, 145390, 101564, 147281, 170731, 224880, 58448, 111322, 303411,
    88774, 177642, 12784, 181826, 6597, 6888, 264583]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -1, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [12, 27438, 257020, 22276, 236757, 22374, 22452, 201528, 50686, 64, 75738, 263168, 252643,
    27992, 279011, 34842, 100664, 260707, 36127, 55913, 76790, 223589, 37619, 13022, 165343,
    101564, 209250, 103533, 153775, 243863, 58448, 181776, 119767, 249421, 129545, 303411, 32559,
    15501, 6454, 324485, 287919, 179033, 32946]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -3, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [12, 27438, 63135, 143, 64, 179, 80539, 236757, 83108, 52542, 279011, 53932, 11008, 91870,
    130260, 9275, 243100, 252643, 28779, 263241, 131682, 1262, 164725, 28163, 222184, 120827,
    326456, 263168, 130302, 80781, 55633, 64630, 30180, 103456, 117999, 89389, 127742, 137688,
    147281, 209250, 103533, 243865, 224888, 58448, 119767, 249421, 118139, 177402, 12784, 82457,
    175440, 324485, 257193, 193470, 193544, 311442, 316632, 248348, 272039, 145484]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -1, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [12, 27438, 33520, 257020, 143, 22374, 236757, 22452, 83108, 201528, 50686, 83317, 146669,
    263168, 242679, 257845, 252643, 130260, 9275, 55633, 164725, 28163, 263241, 100664, 34842,
    41094, 1669, 56150, 64630, 1262, 23468, 196285, 165343, 153775, 243865, 66627, 119767, 111322,
    249421, 129545, 118139, 12784, 175440, 15501, 6454, 324485, 359288, 287919, 140501, 32946,
    353481, 250977, 316632, 272039]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -3, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [38271, 12, 221764, 34144, 27438, 50686, 22276, 257020, 33520, 154, 22374, 54802, 9133, 126997,
    22452, 214798, 22399, 127020, 217, 201528, 127107, 54928, 34172, 200154, 9275, 236549, 236757,
    9262, 129391, 83114, 145403, 144393, 35306, 100664, 41038, 63251, 275219, 299, 241981, 257845,
    127288, 22742, 242822, 48265, 36127, 129415, 63298, 196746, 23204, 75738, 38545, 55000, 34842,
    111579, 136647, 210100, 63378, 89246, 34456, 82316, 260707, 55712, 127396, 76790, 1427,
    131122, 35568, 237117, 63821, 86035, 207072, 257583, 56319, 211350, 289145, 42181, 106361,
    243670, 42732, 147400, 156616, 152262, 51692, 164700, 38579, 3225, 28381, 64154, 55913,
    234842, 56150, 89541, 49582, 1049, 1060, 88927, 55832, 28744, 23468, 117874, 1824, 248935,
    56692, 1853, 172850, 146591, 288954, 256918, 159208, 92103, 307388, 252988, 77337, 121309,
    28976, 262172, 128127, 153775, 132313, 243863, 25458, 66647, 93802, 2883, 253196, 266951,
    181776, 156312, 129659, 13638, 257638, 122448, 253430, 249421, 156578, 130121, 66217, 129545,
    122493, 308877, 243718, 80977, 173932, 203369, 50006, 166482, 66320, 106613, 15501, 165872,
    6454, 311663, 7021, 322358, 283378, 357415, 322008, 228503, 32946, 349525, 153396, 72135,
    124291, 189643, 283925, 347079, 176080, 19869, 317035, 335400]
private theorem eq64 : m48 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -3, -4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [91371, 119826, 146669, 27992, 64, 28016, 184, 83317, 63283, 55113, 55633, 252643, 84049,
    303600, 134909, 9401, 34883, 28726, 188687, 86658, 214368, 290673, 136292, 114815, 305913,
    132153, 266762, 29322, 173967, 173977, 322374, 316912, 26536]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -5, -8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 20 30 m65 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [75453, 246907, 28016, 146669, 27992, 184, 263182, 83317, 34233, 55113, 55633, 242679, 104493,
    188687, 303600, 165754, 77682, 54907, 219421, 9401, 10011, 234872, 160924, 76809, 214368,
    231420, 29023, 106378, 29322, 173967, 231065, 172018, 160210, 316912, 168180, 230345, 303050,
    46960]
private theorem eq66 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -7, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [143, 91371, 130260, 111535, 146669, 263168, 119826, 83317, 55113, 54907, 63283, 203545, 28016,
    252643, 258499, 242679, 85331, 55633, 104493, 64630, 303600, 175440, 28726, 51136, 76809,
    188687, 214368, 25136, 196285, 114629, 118139, 132153, 266762, 173967, 42948, 173977, 324485,
    359288, 161463, 150041, 26536, 316632]
private theorem eq67 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -5, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [40258, 143, 242795, 91371, 10133, 75453, 130260, 146669, 184, 219421, 111535, 54907, 119826,
    28016, 55113, 55633, 83317, 343, 104493, 64630, 188687, 303600, 77682, 175440, 41094, 51136,
    76809, 252643, 214368, 25136, 39192, 114629, 106378, 78554, 118139, 173967, 42948, 173977,
    324485, 172018, 316912, 316632, 19884]
private theorem eq68 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -7, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R07.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,3,-4) (1,1,0) R07.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,1,-4) (1,1,0) R07.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,7,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,5,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,7,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,5,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,3,-4) (1,1,0) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,3,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,1,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,3,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,1,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,1,-4) (1,1,0) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-1,-4) (1,1,0) R07.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-3,-4) (1,1,0) R07.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done18 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-1,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-3,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-1,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-3,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-1,-4) (1,1,0) R07.union m14 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-5,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-7,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-5,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-7,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-3,-4) (1,1,0) R07.union m14 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,7,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,5,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,7,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,5,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,3,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,3,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,1,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,3,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,1,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,1,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,7,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,5,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,7,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,5,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,3,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,3,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,1,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,3,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,1,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done43 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,1,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-1,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-3,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-1,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-3,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-1,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-5,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-7,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-5,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-7,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-3,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-1,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-3,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-1,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-3,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-1,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-5,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq65
    sp65
private theorem done66 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-7,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-5,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-7,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done64 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-3,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 19 29 dirs19 dirs29 (3,3,5) (0,0,-1) (1,1,0) R07.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 19 29 dirs19 dirs29 (3,3,5) (0,0,-1) (1,1,0) R07.union 0 :=
  done0

end Sun273568.Quad.Geo6.R07.NegZ
