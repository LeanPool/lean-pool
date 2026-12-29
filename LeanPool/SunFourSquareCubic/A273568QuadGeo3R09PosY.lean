/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R09Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R09.PosY
/-- Packed bitset 0 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask0 : Nat := sunMask% [
  "b3fb7f3fbfff33bbff3fbbffb3bb7f33bf7fffbfffffffff33bb7ff7ffff33bf7g13/33ff7fffffff33fbf",
  "fbfffff33bf7fd9f97f999fffb91b5fbfd9dffffffff91d5fffbb7fffffff9d195g13/bbbf7fffffff9bff",
  "5fdd7d7f9fd95fbdf9ff9d1fdf9ff97fff9fff1f5b5f5fdd5f9f395f1f1d5fffbb7fffffff1f195f5f7dff",
  "ff3f5fbfbf7fffffff1f5f7fff5d7f1fd95f3f19ff1f1fdg109/91f95f37bfff159f5f5fdd5f91995ff99f",
  "7fffbf7fffffff11997f57ddff999fdf3fbfffffffff9fdfdf5dfd7fffffff3599ff15ff5fb3fb7f119fff",
  "111b5f1f997ff1195f555d5f7fbb7fffffff11195f5d5dff911f5f33bf7fffffff1f5f5f5d5d7f11d95f35",
  "19ff111f5f95f95f9f9fff111b5f1f99df91f95f511d5f7ffb7fffffff511f5f755dff111f5fbg11/99dfd",
  "fdd5d7f31d95f3f1bff135f5fffffff119fff5f1b7f9f99ff911f7f131d7f7fbb7fffffff333b7f555dff1",
  "91f7g13/315f7f5d5d7fb1d97f371fff511f7fd5ff5f519fff311b7f1f995fffffff119d5fffbb7fffffff",
  "11f95fddddff113fdfb3bf7fffffff115f5f5f7d7f11d95f351dff151f5f9fff5f1f9fff555f5f1f9f5fb3",
  "3f7f555f5f7fbf7fffffff591f5f555g10/3bf7fffffff915f5f5d5f7ff9df5f35ffff111f7ff1f95ff19f",
  "fff91f5fffbb7ff11f5ff59d5fffbb7fffffffff595ffffffff11f5fffff7ffffffff55f5ffdfd7ff9d9df",
  "f5f9fff11f5ff3fb7ff3bffffbbffffffb7ffb3f7ffbbfffffbf7ffffffff77f7ff77g22/77fffff7f7ff3",
  "fbfff73bfffb3f7g109/91f97f11bfffd57f7f1fb97f91397g19/51397f55fdff193f7g13/117f7f7d7dff",
  "55fd7ff539ffffffff95f97f159fff171b7f1f997fd5197f151dffffbbffffffff15597f777fff151f7f37",
  "bf7fffffff355f7fdd5d7f35fb7ff51dff97ff7fd1fd5f739fffd11f7f1fdd5f99bddf333f7f7fbfffffff",
  "ff911d5fdd5dfff11f5f3bbf7fffffff9bdfdf5d7f7f11dd5fb51dff111f5g109/91fd5f57dfff11df5f1f",
  "9d5f999d5fffffff7fff7fffffff119f7f55ddff5fff5f33bf7ffffffffbg10/9fdd5ff59fff159f5fffff",
  "ff119fff191bffffffff9f39fff11dff7ffbffffffff1119ff555dff191ffffbbfffffffff115fff5d5dff",
  "ddddffffddfff99fffd7ff5f199fff111b5f1f995f91195f999fdg19/555dff111f5f37ff7fffffff115f5",
  "f5d5dff11f95f3519ff111f5fd5ff5ff5dfff555f5f5fdf5fdddfdf555f5f7fff7fffffff575f5f557fffd",
  "ddfdf77ff7fffffffdddfdffd5f7f55df5ff55fffffffff91f95ff19fff3f9b5f5fd95f99b9df519d5f7fb",
  "b7fffffff9999df77ffff119f5f33bf7fffffff1fdf5f5ddd7f11f95ff59bff999fdff3f97ffffffff35b7",
  "fffb97ff3f9fffb9fffffbbfffffffff3197fff5g23/7f7fff7ffffbd9fff759fff31f7g109/b3fbff31ff",
  "ff391bdf3f9ddfb119dg25/755dff313fdf33bfffffffffbf7fdf7d5dff31dfdf3519fff15fdg109/99f95",
  "f55dfff111bff1f995f9119ff111f5g13/5f195f555dffffffff33bf7g19/55dd5f3519ff111f5fbbfbff3",
  "3bfff373b7f3fbb7fb33b7f333f7f7fbb7fffffff333f7f777fff333f7f3fff7fffffff3f7f7f7fffff33f",
  "bff377fff3b3f7fb1f97f119fffffffff1f99ff91197f3f1d7f7fbb7fffffff333b7f555dff111f7f33bf7",
  "fffffff315fffffffff55dd7f351dg12/7f37bfff773b7f3fbb7fb73b7f373f7fffbfffffffff3f7f7ffff",
  "ffff73f7f37bf7fffffff777f7fffffff37fb7f373bff373fff"]

/-- Packed bitset 1 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask1 : Nat := sunMask% [
  "b3fb7f3fbfff33bbff3fbbffb3bb7f33bf7fffbfffffffff33bb7ff7ffff33bf7g13/33ff7fffffff33fbf",
  "fbfffff33bf7fd9f97f999fffb91b5fbfd9dffffffff91d5fffbb7fffffff9d195g13/bbbf7fffffff9bff",
  "5fdd7d7f9fd95fbdf9ff9d1fdf9ff97fff9fff1f5b5f5fdd5f9f395f1f1d5fffbb7fffffff1f195f5f7dff",
  "ff3f5fbfbf7fffffff1f5f7fff5d7f1fd95f3f19ff1f1fdg109/91f95f37bfff159f5f5fdd5f91995ff99f",
  "7fffbf7fffffff11997f57ddff999fdf3fbfffffffff9fdfdf5dfd7fffffff3599ff15ff5fb3fb7f119fff",
  "111b5f1f997ff1195f555d5f7fbb7fffffff11195f5d5dff911f5f33bf7fffffff1f5f5f5d5d7f11d95f35",
  "19ff111f5f95f95f1f9fff111b5f1f99df91f95f511d5f7ffb7fffffff511f5f755dff111f5fbg11/99dfd",
  "fdd5d7f31d95f3f1bff135f5fffffff119fff5f1b7f9f99ff911f7f131d7f7fbb7fffffff333b7f555dff1",
  "91f7g13/315f7f5d5d7fb1d97f371fff511f7fd5ff5f519fff311b7f1f995fffffff119d5f7fbb7fffffff",
  "11f95fddddff113fdfb3bf7fffffff115f5f5f7d7f11d95f351dff151f5f9fff5f1f9fff555f5f1f9f5fb3",
  "3f7f555f5f7fbf7fffffff591f5f555g10/3bf7fffffff915f5f5d5f7ff9df5f35ffff111f7ff1f95ff19f",
  "fff91f5fffbb7ff11f5ff59d5fffbb7fffffffff595ffffffff11f5fffff7ffffffff55f5ffdfd7ff9d9df",
  "f5f9fff11f5ff3fb7ff3bffffbbffffffb7ffb3f7ffbbfffffbf7ffffffff77f7ff77g22/77fffff7f7ff3",
  "fbfff73bfffb3f7g109/91f97f11bfff557f7f1fb97f91397g19/51397f55fdff193f7g13/117f7f7d7dff",
  "55fd7ff539ffffffff95f97f159fff171b7f1f997fd5197f151dffffbbffffffff15597f777fff151f7f37",
  "bf7fffffff355f7fdd5d7f35fb7ff51dff97ff7fd1fd5f739fff511f7f1fdd5f99bddf333f7f7fbfffffff",
  "ff911d5fdd5dfff11f5f3bbf7fffffff9bdfdf5d7f7f11dd5fb51dff111f5g109/91fd5f57dfff11df5f1f",
  "9d5f999d5fffffff7fff7fffffff119f7f55ddff5fff5f33bf7ffffffffbg10/9fdd5ff59fff159f5fffff",
  "ff119fff191bffffffff9f39fff11dff7ffbffffffff1119ff555dff191ffffbbfffffffff115fff5d5dff",
  "ddddffffddfff99fffd7ff5f199fff111b5f1f995f91195f999fdg19/555dff111f5f37ff7fffffff115f5",
  "f5d5dff11f95f3519ff111f5fd5ff5ff5dfff555f5f5fdf5fdddfdf555f5f7fff7fffffff575f5f557fffd",
  "ddfdf77ff7fffffffdddfdffd5f7f55df5ff55fffffffff91f95ff19fff3f9b5f5fd95f99b9df519d5f7fb",
  "b7fffffff9999df77ffff119f5f33bf7fffffff1fdf5f5ddd7f11f95ff59bff999fdff3f97ffffffff35b7",
  "fffb97ff3f9fffb9fffffbbfffffffff3197fff5g23/7f7fff7ffffbd9fff759fff31f7g109/b3fbff31ff",
  "ff391bdf3f9ddfb119dg25/755dff313fdf33bfffffffffbf7fdf7d5dff31dfdf3519fff15fdg109/99f95",
  "f55dfff111bff1f995f9119ff111f5g13/5f195f555dffffffff33bf7g19/55dd5f3519ff111f5fbbfbff3",
  "3bfff373b7f3fbb7fb33b7f333f7f7fbb7fffffff333f7f777fff333f7f3fff7fffffff3f7f7f7fffff33f",
  "bff377fff3b3f7fb1f97f119fffffffff1f99ff91197f3f1d7f7fbb7fffffff333b7f555dff111f7f33bf7",
  "fffffff315fffffffff55dd7f351dg12/7f37bfff773b7f3fbb7fb73b7f373f7fffbfffffffff3f7f7ffff",
  "ffff73f7f37bf7fffffff777f7fffffff37fb7f373bff373fff"]

/-- Packed bitset 2 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask2 : Nat := sunMask% [
  "g130/dg45/bfffffffff9fffdg10/dg35/dffdffdfffffdfffffbffffffffbffbfffffdg20/9g141/dg16/",
  "ddffff9g23/bffffffff9g23/dg17/dg35/dg29/dg41/dffffffffddg15/b9dffff9dg33/bfdg17/dg23/d",
  "g221/dg17/dg61/dg17/bg332/bg22/bg33/bfbg71/bg35/bg48/dg17/dg216/dffffddg105/bbg11/bfff",
  "fffffbfbbffffffffdfbg15/bg14/dg18/dg25/dg47/dfffdg19/dfffdg112/9dg19/dfb9fffffdfffffbg",
  "10/bg11/bfdg13/dfffdg10/dg233/bg17/dg35/dffbfbfdg41/dg136/bg23/bg59/bg17/bg80/bfffffff",
  "f9g16/b9g17/bg10/bffffffdffffbg30/dg122/"]

/-- Packed bitset 3 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask3 : Nat := sunMask% [
  "g190/dg49/dffffffffdg44/dg141/dg22/dg32/dg77/dg29/dg109/bg19/dg676/bg58/bg107/bg48/dg2",
  "39/ddg106/bg11/bg72/dg25/dg51/dg160/9fffffdg48/dg244/bg53/dffbg45/dg136/bg208/bg195/"]

/-- Packed bitset 4 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask4 : Nat := sunMask% [
  "g176/bfffffffff9fffdg58/dg44/dg141/dg22/9g32/dg23/dg213/dg245/dg97/bg332/bg22/bg107/bg",
  "35/bg48/dg239/ddg105/bbg11/bg22/bg49/dg25/dg47/dfffdg19/dg117/dg77/dg298/dffbg45/dg136",
  "/bg182/bg25/bg195/"]

/-- Packed bitset 5 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask5 : Nat := sunMask% [
  "g130/dg45/bfffffffff9fffdg49/dffdfffffdg44/dg141/dg17/dffffdg32/dg41/dg35/dg29/dg111/d",
  "g17/dg245/dg17/dg79/bg332/bg22/bg107/bg35/bg48/dg239/ddg139/dg17/bg33/dg25/dg51/dg19/d",
  "g177/dg262/bg56/bfbfdg41/dg136/bg83/bg98/bffffffff9g16/bbg35/dffffbg153/"]

/-- Packed bitset 6 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask6 : Nat := sunMask% [
  "g186/bfffdg49/dffdfffffdg23/dg20/9g164/dg32/dg41/dg35/dg29/dg50/dg23/9g34/bg696/bg58/b",
  "g107/bg48/dg239/ddg157/bg33/dg25/dg212/bfffffdg30/dg262/bg53/dffbfbfdg41/dg136/bg83/bg",
  "107/9g53/dg158/"]

/-- Packed bitset 7 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask7 : Nat := sunMask% [
  "g31/7g17/7g11/7g49/dg18/dffffffffdfddffffbg27/bbfffffffff9bffdg19/bfbg21/dfffdfffffffd",
  "ffdg17/dffdg23/dffffffffdg14/dfffdg112/ddfffffff7fffff5fffdfdff9dg19/5ff9ffffffffdfffd",
  "g13/dfffdf5ffdg14/5fffdg127/dfbfdfd3f9df57fddf7g11/533fff777fff57ffdg13/dfffdfdffdg14/",
  "d37fdg19/bffffff3ffff77g16/337bff7f7fff7f7g15/33ffff7g24/7g29/7fffffffbfffffffff3g11/7",
  "3g16/bg23/73fffffffdfffffff7fffff1fffdff3ffff57ffdf7g11/59ffff55g11/bg10/9fffdfddg16/b",
  "bfffff3g23/77ffff7g18/7g28/7g270/3g23/7g11/7g46/5g16/9fffffdf3fff55g16/777fff777fff9db",
  "fffbg11/3fffffdg17/dffffffffdg14/7g11/7fffff7g14/dffff7ffffd7g21/7g17/7f7g114/dg14/bff",
  "fdfffbddg19/bfbg15/bfbg33/bfbg29/3bfff5fdfffffbfffffffff539fffffffffdbg16/5fffffdfdg16",
  "/bffff7ffdg19/dfffdfddg28/df7g15/dfffdg19/dfffdff5ffdfffffff7fffff5g11/57ffdf7g12/77ff",
  "f557fffdfffdg69/bfffffffdf7g11/dfbfff7fffffffbfdg13/7fffdf5g19/bffff7fdg21/7g23/7g167/",
  "7g10/7fffff7ffffffb3bg26/7f7dff3f3fdg19/7ffdg15/37fdg127/bffffffbfbff77g16/7ffbff7g11/",
  "bbg34/3ffffffbg10/7g12/33bffffffff7ffbffffffff333fff777g21/bg23/3b7ffff1g18/bg28/33fff",
  "f5fffff5bg16/1g46/7ffffff7ffff77g29/7g16/77g23/7ffff"]

/-- Packed bitset 8 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask8 : Nat := sunMask% [
  "g176/bfffffffff9g249/dg13/dfffdffff9g32/dg23/dg17/dg195/dg245/dg17/dg435/bg143/bg283/d",
  "ffffddg105/bbg11/bg22/bg49/dg25/dg47/dfffdg19/dfffdfffffdg13/dg11/dg159/dg298/dffbg45/",
  "dg136/bg208/bg41/bg153/"]

/-- Packed bitset 9 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask9 : Nat := sunMask% [
  "g141/dg33/bbfffffffff9bg24/bg223/dg17/dg41/dg41/dg142/dg15/bg14/dg17/dffffdg15/bg161/b",
  "g12/bg16/bg50/dffbg77/bg437/dg22/dfffffddg28/9fffffbg11/bfffffdg74/dg186/dfffbfdg19/bf",
  "bg15/bfbg89/bg11/bg41/bfffffffdg25/ddg28/dg17/dfffdg19/dffffffdffdg13/dg11/dg29/dfffdg",
  "69/bg21/dfbg11/bfdg17/dfdg264/bbbg32/bg42/bffdg326/9g47/bg12/bg153/"]

/-- Packed bitset 10 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask10 : Nat := sunMask% [
  "g130/dg10/dg34/bfffffffff9fffdg245/dg13/dfffdfdffbdg19/dff9ffffffffdg17/dfffdfdffdg14/",
  "dfffdg127/dfffdfdfffdfdfffdg13/dg11/dg17/dfffdfdg17/dfffdg235/dfffdfffffffdg23/dg29/dg",
  "517/bg96/dg182/bfffdfffbfdg19/bfbg15/bfbg33/bfbg53/bg11/bg41/bg33/dg29/dg17/dfffdg19/d",
  "fffdfffffdg13/dg11/dfffdg25/dg73/bfffffffdg13/dfbg11/bg21/dg299/bfbg43/dg211/bg163/bg1",
  "1/bg153/"]

/-- Packed bitset 11 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask11 : Nat := sunMask% [
  "g130/dg45/bfffffffff9fffdg103/dg23/dg117/dg17/dffff9dg22/bffffffffdfffdg19/dg17/dfffdg",
  "131/dfffffdg35/dg17/dg23/dg239/dfffffffdg53/dg17/bg355/bg143/bg283/dffffddg118/bg10/bb",
  "g10/bg49/dg25/dg47/dfffdg19/dfffffffffdg25/dg33/dg69/bg23/bg11/bfdg319/bfbfdg41/dg243/",
  "bg21/bg53/bg25/bg29/bg11/bg153/"]

/-- Packed bitset 12 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask12 : Nat := sunMask% [
  "f3ff7f7fffff77g10/b3bfff37bfffffbfffffffff33bf7ff7ffff37bf7g25/33ffffbffffffbbffff9fff",
  "ff9ffffffff5g14/d7f5fffbf7fffffff9d3b5g15/bfffffffff9bff5fff7f7fdfd95ffff9g228/df7ffff",
  "fffff5fffffffdffb5g11/7fffffff5fff7f7fffffdg17/dfffdf5ffd7fffffff7ff9ff5fff5ffbffff9bg",
  "17/9fbfffdg16/99fbffddffff9ddffffbg17/ddfff99dbffffdfff9bbffff5ffdfbfffff77ff7fffffff9",
  "1ff5f75ff5f7fff7fffffff51ff5ffdffff15ff7fbg11/9bffdfdfff7ff3ff7f3fffffd7ff5g110/7fffff",
  "7g23/7ffffffbg10/3fbfffffffff77ffffbg18/7ffffbfbffff3g13/5f5fffff57ff5fffffffb33f7f755",
  "fffffbg10/9bf5f555g10/bg10/935fffddfffff9df5f3fffff9bdg339/dfff7fffffff9ff97g23/7fdfff",
  "ffdfff7g13/9fff7ffffdffdffd7ffff9fffffffff5fffff5g18/7ffffdffffffbg10/77ffff77ffffdbff",
  "fffbg11/7fffff7ffff5ffffff3ffff7ffffffff7f7bffffffff7ffffffff9bdff3f3f7fffbfffffffffb9",
  "3f7fffffffff5f7ffbbg15/7d7ffff9dd7fbffdff3b9f7g113/dg19/dfdfdg19/9fbfffdfdfffdfffffbg2",
  "5/dddfff9fff9f9fdfffffff33ffffdg11/dffdffff9fff7g11/133bff575fff1f1ffffbbfffffffff137f",
  "ffffffffdffdffffddfffb9ffff7ff7fdfffff7g11/d55f5ffddg21/755fff555f7g13/575f7fffffff5ff",
  "f5f7fdfff57ff5ff5ff5fffffff57ff5fffffffdddfdf7f5f5f7fff7fffffff5fff5ff57fffdfdg22/d7f7",
  "f55dfffff7g10/3ff5ff3ffffffff7fffffffbfbbffff9fff7fbfffffffff9fbbdf77ffffff9fffbbg16/d",
  "fddff33f95fff9bffbbbffff7ff7g20/7fdffffdg16/77f7fff5g23/7f7fff7fffffddg123/7ffff33ffff",
  "7g41/7d5fff353g15/bf7fdffd5dff3bdfdf3f1dfff3dfdg110/bff7f77g16/bbbfff373f7g13/7f3f7f77",
  "7g39/7f7fff3fff7ffbffff33ffff77ff7fffffffb3fbffffffff7g11/337f7f777g27/7fffffbffbff7f7",
  "fff3bfffff3ffff53g22/3f9f7fffbfffffffff333b7f5fdfff151fffbbbfffffffff337g10/5ff7fbf9dg",
  "14/3fffffffff7fffffffbf7f7f7f7f7g15/7f7g11/7fbg11/7f7f7fffffff7fffff3f7fffffffff"]

/-- Packed bitset 13 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask13 : Nat := sunMask% [
  "g50/bg13/7g59/5g23/7g27/bfffffffff9fff5fffff7g239/df7fffffffff5g11/5g11/7g19/dg23/5fff",
  "7g13/5fff5g55/dfffffdg51/dg23/5fffff5g29/7g17/dfffff7g17/dg171/7g57/dfff5g37/dg23/9fff",
  "ffdg17/bg345/7g11/7g35/7g17/7g51/7g23/7fffff7fffffbg49/7g45/7g11/7f7g41/7g113/dg23/dg1",
  "9/bg17/bg35/bfffdg13/dg11/dffdg20/3ffbg26/3g33/7fffffff7g11/df7fdg31/5g21/7g19/5ffffff",
  "fff5g19/dfffff7f7f5f7fff7g19/dg27/7g55/7g75/7g271/bfbg24/dg18/dg113/7f7g23/7fff7g67/3f",
  "ff7g13/7fff7g19/7g11/3f7fffff7g27/7g17/3g55/bg11/bg51/bfffffffff7g11/7f7g35/bg15/7g25/"]

/-- Packed bitset 14 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask14 : Nat := sunMask% [
  "g49/7g11/7g62/dg51/bfffffffffdfffdg245/dg11/5fffffffdffbdg11/7fffffff7g11/dg17/dfffdf5",
  "ffdffffffff7ffdff5fff5g113/dg19/d3ff5f7dff5f7fff7fffffff51fffffdffff55g16/dfffdfdfff7f",
  "ffffff7fffffd7ff5g110/7g47/3g11/77ffffbg30/7g34/3ffff7g18/9ffff55g22/d7ffffddg10/7ffff",
  "ffbg340/dfff7fffffff9ffb7g53/7g26/5g47/77ffff77ffffdbg35/7ffff7ffffffff7g11/7g13/7fff7",
  "g27/7g21/7g17/7fff7g137/dg19/bfbg15/bg35/bfbg52/33bg10/bffffbbg30/dfffbbg112/5ffdg19/d",
  "fffff7fffdf7g11/5ffffff5ffffdg83/7g17/7g29/dg24/7g23/7g23/7g167/7g10/7g41/7f7fff3f3g40",
  "/3ffdg113/7g19/bbffff3fff7g13/7fffff77g40/7fffff3fff7g110/3g32/7g14/33bfffffffff7bg16/",
  "7g19/dg24/7fffffffbfff7f7fff7g31/bg11/7fff7g13/7g11/"]

/-- Packed bitset 15 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask15 : Nat := sunMask% [
  "ffff7g21/bg11/bg10/7bg10/7bg46/9fffff9ffffffffdg21/bg29/bfffffffffdfffdg245/dg35/7ffff",
  "fff7g11/dg17/dfffdf5fff7g10/dff5fff7g26/bg28/ddffffdfdffffbg17/dg12/dg10/dffdg20/3ff7f",
  "ffffff7fff7fffffff71fffffdffff57g16/dfffdfdfff7fffffff7fffffdg246/37fff7g18/9fffff7g22",
  "/d7ffffddg16/dbdg339/dfff7g11/7g25/dg23/dfff7g16/dg120/7g11/7g17/7g15/bg11/7fffffbg17/",
  "7g17/9f7g113/dg55/dg37/9fffdf9g10/3ffffdg49/1ffffbbfffffffffdg20/dfffb9g112/dffdg25/7f",
  "ffdf7g11/7ffffff5ffffdg204/77g31/7fff7g136/bg47/dffffffbg35/bg118/bff7ff7g17/bg29/7g40",
  "/7fffff7fff7ffbfffff7g17/3g22/73fffff7g28/7g11/7f7fff7ffffffbfffff3g30/bg10/bffffdffff",
  "ff79ffffbbg29/ddg24/7g11/7f7fff7g47/7g13/7g11/"]

/-- Packed bitset 16 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask16 : Nat := sunMask% [
  "ffffff7g23/7g19/bf7fffffffffbg46/9fffff9ffffffffdg33/bg17/bfffffffffdbffdg247/7fffffff",
  "ff5g11/5g11/7g11/7fffffffdg17/dfffdfffff7g10/dff5fff5ffbg23/bg28/dfffffdfdg23/dg22/dg1",
  "0/77ff7fffffffd3ff7g19/73ff7ffdffffd7g16/dfffffffff7fffffff7fffffdg162/bfbg62/dg18/33f",
  "ffffdg17/bfffdg23/d3fffffdg16/dbdg343/7g11/7g23/7g29/7g16/bfffffffffdfffffdg54/bg35/bg",
  "13/7ffbffffffff7ffffffffbbfffff7f7g15/3f7fffffffff5fffffbg16/d7g12/dfffbdf7g113/dg21/d",
  "fdg77/dffffffff3ffffdg35/7f3bg10/9fffffbfffffffffd3g19/dffffdg223/7ff7g24/dfff7g18/7ff",
  "ffffdg23/dg25/7g27/dg16/7ff7g170/bg47/dffffffbg23/ddg10/bfffffdg112/bff7g20/bbg23/3f7g",
  "43/7f7fff7fff7g116/3g41/bfbg10/9g36/dg24/7fffffffff7f7f7f7f7g15/7f7g29/7g13/7f7fffffff",
  "ff"]

/-- Packed bitset 17 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask17 : Nat := sunMask% [
  "fbffffffbg25/7g13/b3ff7ff7ffffb3bf7g25/bg12/3ff7fffff7ffbg32/7fffffffff7f7g13/bfbfffff",
  "ffff9bff5ffffdffbg20/9g20/dffdfffffdg14/bffbfffffdg20/9ffffffffdffbg11/9g117/7g22/d5g1",
  "1/7g11/7fdfffffdfffdg23/7g13/dfff5ffbfbg21/bf9ffdffdg14/bbfbffdffdff9bbffffbbg40/dff7g",
  "20/3ff7fffff7g14/bfffff5fffffbg26/7fffff7g125/dfddg22/dfff5g13/bffb7fddfdffdf7fdffbbff",
  "fffffff9bff5ffffd7fbfff7g19/9fbg16/33fffff7g21/dg12/3g17/dg16/b37g112/bfb7ffbbg16/bbg1",
  "3/7ffffffff77f7ff77g22/7g24/7g112/bfb7g20/33g25/7ff7ffffbfbg15/b7ff7g11/7g14/dfd7ff5bg",
  "17/7dg21/77f7ffffffff73f7ff7g14/7ffffd7g20/dfd5g22/dffff7f7g15/7f7fffffffff7f5g17/dffd",
  "ffffffff7ffffffffd7f5g110/9ff5g20/bbd5g11/7fffffffb7ff7ff5g11/7g11/bg14/7fffffffb5ff5f",
  "fffffffbg16/dffdg20/bffbffffffffbbg16/b3g23/bffffffff5fbbbg15/d33bdfdg24/57fffffffffb7",
  "g11/3ff7ffdffffbfff7fffffff99g113/bf97ff3bg17/bbffdffdg14/bfbffff7ffff9bbfffb3bg33/bbf",
  "fffffff7g44/7ff7g166/bffbbg47/dffffbbbfdffbbg18/dffbg12/9ffdg110/9fd5ffdg16/d3f9ffdfff",
  "dg16/b7fdffdg44/9fff5ffbfbg21/33f7g11/7ffffffffb3f7ff77g33/bg11/bf7f7ffff9fff1bg40/33b",
  "fff5fdffff3ffff7g11/3g32/7fbg19/7fffff7f7g15/7f7g13/bg15/7fffffffbg11/bf7fff"]

/-- Packed bitset 18 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask18 : Nat := sunMask% [
  "g48/bg11/bg125/bfffdg28/dg20/dffdfffffdg14/bffbfffffdg20/9g23/9g141/dg31/dg41/dfffdg31",
  "/dg26/dg476/bg332/bg58/bg107/bg48/dg216/dg22/ddg103/dffdg23/bffffffffbg17/bg272/bfffff",
  "dg14/bfbg11/bg39/bg224/bg56/bfbfdfffbg37/dg133/dffdffdg26/dg44/9fffdffffbg98/bffffffff",
  "9g46/bbfffffdffffbg153/"]

/-- Packed bitset 19 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask19 : Nat := sunMask% [
  "g48/bg11/bg115/bfffffffff9fffdg49/dffdfffffdg14/bffbfffffdg20/9g23/9g140/ddg31/dg41/df",
  "ffdg31/dg23/dffdffdg377/dg47/dg47/bg355/bg33/bfbg15/bg91/bg49/dg77/dg23/dg113/dg21/bdd",
  "g19/bg53/bg29/dffdg23/bg26/bg33/dg25/dg71/dg139/bbfffffdg16/bg11/bg321/bfbg43/dg136/bg",
  "23/bg50/bg107/bg55/bffffffdffffbg153/"]

/-- Packed bitset 20 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask20 : Nat := sunMask% [
  "g34/7g17/7g11/7g38/bg11/bg60/bg10/bg79/bg192/5g11/7g11/7fffffffdg27/7g13/dfff5ffbg23/b",
  "f9g21/bfbffdfffffffbfffffbg40/dff7g20/3ff7g20/bfffff5g32/7g131/dfddg26/dg19/ddffffdg17",
  "/dfffdg31/dg18/33fffff7g21/dg30/dg17/bg353/bg26/7fffffffffbg19/7g26/dfffffdg54/bg46/df",
  "f5g22/dffff7f7g15/7f7g32/dg18/7f5g110/bffdg20/bbddg50/bg26/dffffffffbg19/dg23/bg27/3g2",
  "45/bff7ff7g18/bbg22/bfffffffffdfbg40/bffffffff7g44/7ff7g170/bg47/dffffffbfffffbg18/dg1",
  "29/9ff5g19/d3fdffffffdg17/7fdg47/dfff5g116/3g41/3bbg10/bg153/"]

/-- Packed bitset 21 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask21 : Nat := sunMask% [
  "ffffffffbg43/7fffffffbfff7g121/bg273/5g11/7g11/7fdfffffdg27/7g13/dfff5ffffbg26/dg20/bf",
  "fdffdffffbfffffbg67/7g59/7g131/dfdg23/dg21/7fdffdffdf7g15/dfffdg31/bfbg93/bg121/bg31/7",
  "g11/7fff7g47/7g114/bg48/7g63/bg18/dg34/bg265/dg22/d5g11/7g61/bg119/bfbg47/7g186/bfffff",
  "dg16/bfffffffff9fbfffffbg33/bg57/7g382/ddg19/dffdg24/7fdffdg44/9fff5g112/9ffffbg41/bbg",
  "10/bg153/"]

/-- Packed bitset 22 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask22 : Nat := sunMask% [
  "f7bf3ff77f33ff7f77ff3f33f737bbffffbfff3773ffff33f73737fffffff73737ffffffff77ffff7777ff",
  "3733fffffff73733f7ff3f999f99b9f999fddfddff9f99ffffffbff9f9df9f9b99f9b999999d9999999999",
  "99fbbbbb9ff9ffdddfdd9fbdf9g12/9d9f9g217/d3ff117139135d7f577f3f11517f9959f1115f3113f1f9",
  "315171f551319f513f9dfbbbbbdff31f5f755d5f3511ffffff713131513f1fbbbfbbb99f99fddfdd9f9fd9",
  "b9fb9999fb99dfdfdf99fbbf999b9df9bb9999dbd9ffffff9fdb9fffffff9fff99ffffffb99bb999bf9f99",
  "9fd1b99fd9ffffff9f9fd91113511bf1535f115337ff73511155191951111153bbbbfb3f777f7777771f17",
  "51ffffff311171911f5fd1df11315911dd5f559fdfd9115ff11df111df5f1355fd77115115115111117511",
  "bbfbbb3f519f5555551f5513ffffff315f31115f1ff7fff7f33bf3ff7ff7ffbff3fffffffff7f7ff77f7f3",
  "fbf3f333fff333f3f33bf3fbbbfbg14/37f3fffffff333f3f77fffd99ffff91d1f5d5f5fffffff5b179f59",
  "f51fff9d9f59fd3fffffff59171f5d555fffffff5f553f5d555fdf9d9fffffff7f15ff591f1g115/3f9f19",
  "ffffff9fdf991f9391fff3935f97f31fff333fd7155fd75f1f9311bfbbbb1fd35f5fd7551f9719ffffffff",
  "bbb11f9f1f939ff1f33ff75d7fff3f3fff111ff119fff15f5ff711fff1111ff59f9ffb11fff1bfbffb1f5f",
  "ff555ff55f1ff1ffffff311ff1f31fff9f9f51bf1ff1df5fd5bf1ff19f1351ffffffdf1fff9ffd71ff1175",
  "9fb155ff5555bfbbfb9f555fff55559f1555ffffffff15f1ffffff91bff5313ff57f7ff79f3ff55ffff519",
  "fff55f3fff99fffd777ff7333ff7113fffbbbfffffffff7f7ff51f3ff5ffffff313ff5133fffdfff757f5d",
  "755f5f755f5ff55f57775ff577dff5775ffd75dfddfd5f557f5ff575ffffff5f777f5f557f5f55f5g12/5f",
  "5f7fb3bf33f33b33ffffff3f3f73ffffff7ff7777f333333fb33333737b33333337373ffffff3f7b3f7777",
  "773f37f3ffffff333f33333f3f9f9ff9ff9d99ffdffd9f9f9fff9b9f9ff999df999bbffbbb9f9b9d9fb999",
  "9f9999bfbbbbdffddfffffff9f9d9bffffffbf99b9bf9fffb3bf3f311f915d5f551f1f11ffffff19f3f15f",
  "131f11fb31111b9511f315511311fbbbbb5f575f5f77551ff711fffffff95b71311f1fb7bf333199115d5f",
  "551f1f1115f31319ff315ff11711f931111f1d11f111111315bfbbbf3f737f555f5g13/775575119f1ff5f",
  "f55f7df555ddff55fdfd75ddf5f5ff7555ff7575fff7555d75f55d75d55d755g12/55d755fff777ffffff7",
  "fd77555df5g110/19f11ffffffff7f77ff5f55f11b11f9f911ff1913f1f931f11915f11911f11d11ffffff",
  "ff5f1ff77f7fff3d11fffffff15931f11f1fffdf15ff5f1dff5f55ffdf9dffdf9dffff9dff5f37ffff35ff",
  "5f35ffdf9dff5f17ffffbfff5f1fff5f5fff5f9fffffffff5f35ffff3fd7df7f311b1f5f5fff3f1f1f1913",
  "1ff9f11ffff13ff1f93fffffff15111f11111fbfbfbfffffffd5755f3f373fffffff31113f31ff1g109/d1",
  "ff1971ff11g10/9173f77b59f5115ff51359ff3f5ff71557f55551f511fbfffbfffddf55f7555ff5f1ffff",
  "ff71f73f59ff1g109/b19ffff1191g13/95f31fbbff3fdf999fd5fd7f91191f9f953fb3333fbbbbbfffdf5",
  "ff5755fdffd1fffffffb191bfff1f1f9f9f1f3f9f115fdf751f9f11bf9f511ff1135f91131ff931ff931df",
  "f91199f9999bffbbb1fd1ff5fd5551fd511ffffff3f913f3fff3f"]

/-- Packed bitset 23 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask23 : Nat := sunMask% [
  "f7bf3ff73f33ff7f77ff3f33f73733ffffbfff3773f7ff33f73737fffffff73737ffffffff77ffff7777ff",
  "3733fffffff73733f7ff3f999f99b9f999fddfddff9f99ffffffbff9f9df9f9b99f9b999999d9999999999",
  "99bbbbbb9ff9ffdddfdd9fbdf9g12/999f9g217/d3ff117139135d7f577f3f11513f1159f1115f3113f1f9",
  "315131f551311f513f15fbbbbb5ff31f5f75555f3511ffffff713131513f1fbbbfbbb99f99fddfdd9f9fd9",
  "b9fb9999fb99dfdfdf99fbbf999b9df9bb9999dbd9ffffff9fdb9fffffff9fff99ffffffb99bb999bf9f91",
  "9f51b99fd9ffffff9f9fd91113511bf1535f115333ff73111155111151111153bbbbfb3f777f7777771f17",
  "51ffffff311171111f5f91df113159115d5f559fdfd9115ff119f1115f5f1355fd77115115115111117511",
  "bbfbbb3f511f5555551f5513ffffff315f31115f1ff7fff7f33bf3ff7ff7ff3ff3fffffffff7f7ff77f7f3",
  "fbf3f333f7f333f3f333f3fbbbfbg14/37f3fffffff333f3f77fffd99ffff91d1f5d5f5fffffff5b171f59",
  "f51fff9d9f59fd3fffffff59171f5d555fffffff5f553f5d555fdf9d9fffffff7f15ff591f1g115/3f9f11",
  "ffffff9f9f991f9311fff3135f97f31fff333fd7155fd75f1f9311bfbbbb1fd35f5fd7551f9711ffffffff",
  "b3311f9f1f939ff1f33ff75d7fff3f3fff111ff119fff15f5ff711fff1111ff59f9ffb11fff1bbbffb1f5f",
  "ff555ff51f1ff1ffffff311ff1f31fff9f9f51bf1ff1df5f55bf1ff19f1351ffffffdf1fff9ffd71ff1175",
  "9f3155ff5555bfbbfb9f555fff55559f1555ffffffbf1571ffffff91bff5313ff57f7ff71f3ff55ffff519",
  "fff55f3ff799fffd777ff7333ff7113fffbbbfffffffff7f7ff51f3ff5ffffff313ff5133fffdfff757f5d",
  "755f5f755f5ff55f57775ff5775ff5775ffd75dfddfd5f557f5ff575ffffff5f777f5f557f5f5575g12/5f",
  "5f7fb3bf33f33b33ffffff3f3f73ffffff7ff7777f333333fb33333737333333337373ffffff3f733f7777",
  "773f37f3ffffff333f33333f3f9f9ff9ff9d99ffdffd9f9f9fff9b9f9ff999df999bbffbbb9f9b9d9fb999",
  "9f9999bfbbbbdffddfffffff9f9d9bffffffbf99b9bf9fffb3bf3f311f115d5f551f1f11ffffff19f3f15f",
  "131f11fb3111131511f315111311bbbbbb5f575f5f77551ff711fffffff15371311f1fb3bf333119115d5f",
  "551f1f1111f31319ff315ff11711f931111f1511f111111315bbbbbf3f737f555f5g13/775575111f1ff5f",
  "f55f7df555ddff55fdf5755d75f5ff7555ff7575fff7555d75f55d75555d755g12/55d755fff777ffffff7",
  "fd77555df5g110/19f11ffffffff7f77ff5f55f11b11f9f911ff1913f1f931f11915f11911f11d11ffffff",
  "ff5f1ff77f77ff3d11fffffff15931f11f1fffdf15ff5f15ff5f55ffdf9dffdf9dffff9dff5f37ffff35ff",
  "5f35ffdf9dff5f17ffffbfff5f1fff5f5fff5f1fffffffff5f35ffff3fd7df7f311b1f5f5fff3f1f1f1113",
  "1ff9f11ffff13ff1f93fffffff11111f11111fbbbfbfffffff55755f3f373fffffff31113f31ff1g109/d1",
  "ff1171ff11g10/1173f77359f5115ff51351ff3f5ff71557f55551f511fbfffbfffddf55f7555ff5f1ffff",
  "ff71f73f51ff1g109/b19ffff1191g13/91f31fbbff3fdf999fd5fd7f91111f9f153fb3333fbbbbbfbf5f5",
  "ff5755f9ff51fffffffb1113fff1f1f9f9f1f3f9f115fdf751f9f113f9f511ff1135f91131ff931ff9315f",
  "f91119f9999bffbbb1fd1ff5fd5551fd511ffffff3f913f3fff3f"]

/-- Packed bitset 24 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask24 : Nat := sunMask% [
  "g23/7ff7g19/77f77ff7g28/77fffff7g354/7fff7f7ffffbg10/7fffff7bffff7b7fffff7g23/7fff7f7g",
  "11/7fff7b7fff7g114/7g12/9fffdb9ffb575ffd577ffb737fff775ff9f75ffff71g17/7fff77dfff77fff",
  "fff3fff73dfff5ff5ff57ffffffff7f579fdfdb91fff77fff77ff7f7375fd771159f7fd5df7g19/ddddf5f",
  "dff7ffffff37df73dbdffff7fff7ffffffff7ff7fffff3g11/7ff7ff7fffffff3g11/7fffffbg21/7fffff",
  "ff33bf3f77g15/7fff7g13/5fff5g19/5fffff5g17/7fff7fdg11/7g229/bfffffffff7f7fffffffffbf1f",
  "fffffff77f7fff3ffff35f7ff7dfdfff1g17/dfdfff5fdff7ffffff3f1ff3ff1fffffbff7ffffffff7fdfb",
  "f9ff39ffb57g12/bffd73ff7ff7fffff7ffdg17/dd57fffff7ffffffff1ff3fffffff5fff7g12/9ffff7df",
  "ffff5dfff77f7fffffffff777ff7777ff79dffffbg11/7fffff5ffff7fffffff57ff7d7ffffffff77fffff",
  "fff7f7fdfdfffffffff7fff77fffff7fffd77dfddffff7g21/5fff7f5ffff7g12/dfdffff3ff77g12/7fff",
  "77g12/7f7f737bff73fffffff77ffff7g16/77ff777g18/bg26/dfffffdg19/9fffffdffdff9g38/dg22/7",
  "ff7g13/dfff7ffff7ffbff73f55ff7f5fff7f5bffffbbg13/7fffff7ffffffffddffffb9ffff7ff77g12/5",
  "ffff7ffffff5dff7fffffff75fff77fffff75fdf75ddg16/5df5g13/77dd77dfdfdff5ff5fffffff7ffff7",
  "5ffff7ffffff5fff577fff777fff7f55ffff55ffffdg18/7ff7fffff77g12/57g113/1fff7ffffffff7f77",
  "ffff77f1fb7ffdffffffbbfbfbfb7bf919f7f5ddf7g29/7fffffff159f3g11/7ffffffff7fffffdfffffdg",
  "11/7ff7fffff7ffdff7ffdg23/dfffffdg14/7g20/7fffff9fffff1b5fffff5g21/7fffffbg18/d5fffff7",
  "fffffffff5f7fffff5g110/3ff7g18/bfbffff7fff77ffffff7bff7fffffff77ffff77fffffbg10/7fff77",
  "g12/73ff7ffbg113/9bg21/9fff7fffff7fffbffffdff7fb93fffffffffbfbg21/dfff7fffffffb99fffff",
  "9f7fffffdg11/7f1fff5bbfff5f7fff7fffff7b3fff7bg18/bg11/5ffd5g16/d7fffffff"]

/-- Packed bitset 25 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask25 : Nat := sunMask% [
  "g450/7g65/7g17/7g141/df5g11/7fffffdfffff5fffff9g41/dfffdg19/bffffff3g16/77g12/7g52/7g4",
  "7/bg53/77g33/5g23/5g395/bfffffdg17/bg66/5g16/9fffffdfffff5dg22/777fff9fffffbg17/dg17/d",
  "7g22/dg11/7g14/dfffffdg26/dg23/dg135/dfffffdg19/bg90/dg17/dfffffdffffffbg41/bffff7g28/",
  "ddg11/5g13/dffdg21/dg19/dffffff5ffdg13/5g11/5g17/dfffff5fffffdg41/d7g113/7g240/3g29/7f",
  "ffffbg19/dg23/dg326/9g48/bg11/bg153/"]

/-- Packed bitset 26 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask26 : Nat := sunMask% [
  "g26/7g19/77g41/7g360/7ffffbg16/7bffffff7g35/7g17/7fff7g133/bfff57g10/777fff777ffdff5ff",
  "fffbg27/7g13/dfff5g24/bd3g12/7ff377fff7ffffffff7g27/7g17/dbfffff7g21/bg14/7ff7fffffffb",
  "g17/bg21/7g13/77g57/dg295/bg11/7ffffffffb7f7ff7g50/3g23/bfff9fff5g13/bfff77g41/7g19/5g",
  "22/dg13/7fffffffff777ff7777fffffffffbg17/dg17/d7g45/7fffdf7fffdg26/dg23/dffffff7ff7g17",
  "/7g19/7fff73fffffff77g27/7g51/dg19/bg11/bg38/dg51/bff7ffdfffff5ffffffbffffbbg19/7fffff",
  "fffdfffffbbg46/5g11/5g46/dffffff5g16/7g29/7fffff5g34/7g12/57g134/7g15/bffffbff7bf93ff7",
  "fdg33/7g56/7ffffffff7g116/7fffffbg18/ddfffff7g17/5g326/9g22/bg25/7fffffffffbg23/dg12/d",
  "g118/"]

/-- Packed bitset 27 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask27 : Nat := sunMask% [
  "g26/7g19/7g35/7g367/7g21/7fffffff7g29/7fff7f7g17/7fff7g133/bfff5g11/7f7fff7f7fffff5fff",
  "ffbg23/dfff7g13/dfff5ffdffdg11/dfffffffddg19/dfffddffffddg22/ddddfdfdg11/dfffdfdg165/d",
  "g27/7g243/bg23/3g11/7fff7fffff7f7fffdfdg21/dfdg17/7fffff9g27/9fff5g13/bfff7g34/d5g178/",
  "dg32/5g23/dfdg41/7g17/7g21/7fffff7g71/bg11/bg96/55ffff5ffffffbffffbbg28/ddffffb9g112/5",
  "g16/7g29/7dffff5g47/57g134/7g15/bfffffff7ff91fffffdg185/dfdg27/7fffffbg18/ddg15/5fffff",
  "ffdg110/3ff7g20/bg16/7fff7fffffff77g11/bg35/bg113/9g22/9g24/d7fffffffffbg23/dg12/ddg11",
  "7/"]

/-- Packed bitset 28 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask28 : Nat := sunMask% [
  "g46/7ff7g32/7g361/7fff7f7g15/7fffff7fffff7f7g29/7fff7f7g11/7fff7f7fff7g127/bfffff9fff5",
  "f7fff5f7fff7f7fff7f5fffff5fffff3g23/dfff7fffffff7fffffdfff5g19/bfffffbbg22/bbg53/bffff",
  "f7g47/3g11/7g35/77ffff7g34/7fff7g19/5g27/7g13/7g353/bfffff9ffb7g13/bfff7g35/7g26/5g16/",
  "bfffffdfffff7fffff7g11/777fff777fffbfffffbg11/7fffffdg12/57fffd7ffffffff7g11/7g13/7fff",
  "7g10/d7ffffdffff7g27/5g17/dg141/dg19/9g11/bg78/dg17/57ffff5ffffffbffffbbg34/bbffff7ff7",
  "g26/dg10/75g10/75ffff7g21/5g13/7fff7fdfffdff5ff5fffffff7fffff7g11/7fff5fffff7fffff7f5f",
  "ffff55g32/7g13/57g134/7ff7g20/7g195/3bdg27/7fffffbg19/dg23/dg113/7g20/bffff7fff7ffffff",
  "f7bff7fffffff77g11/bg28/77ff7g116/9g32/7fffbfffffffffb93fffffffffbfbg34/dg26/7f3fff7fb",
  "fff5f7fff7fffff7f3fff7g19/bg11/5fff5g17/7fffffff"]

/-- Packed bitset 29 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask29 : Nat := sunMask% [
  "g26/7g11/7f7fffff7g28/7ffff777fff77g15/7ff7g326/3g23/b7g11/3f7fffffff737g10/bg14/7f7f7",
  "f7f7f7g10/3bfffffbg139/5f7fff7ffff77f7fff7fffffff5fff5fffffdg13/7ff77f5ff77g10/7ffffff",
  "5fd9dfdg19/d15g11/7fffffffff355fff7d575g17/dffddddf5f55ffffffffbf5fffd9dfdg133/dfffdf5",
  "ff55fffbffffffd7fffffffdfffffffdfdg10/dffff7f7g15/1g150/bdffff7ffffffff7fffff5fff5ffff",
  "fffbfffff3ff3df5ff77fdg14/bffffff5fdfbg21/df1fff7fffffff7fffffffff7f5fffdfdg21/df5g17/",
  "1fffff1fff9f9f5g19/9fff5g13/9fff7g15/dfdfbfbfffdffddfff555fffb7g10/3g117/dg25/5f7f7fff",
  "7ffff77f5ffd7g10/77g19/5f5f7g19/dfdffff7ff7g33/777g14/7777g19/77777f7f77g20/9g41/bffff",
  "fbg11/bfffdg11/dg33/bf7g33/3fffffff7g11/dfffbfffffbfffffff5fff7f5fffff7fffffffff7fffff",
  "3fdff7ff7g25/5fff7ffff7ff5fff7f73ffff75f7fff9dfffffffff7ff77ff5df7g15/5fffd9dffff5g40/",
  "dffffffdffffdff7g21/7f7fffff7g166/3f7fffff7ff91ffffddf7ff99g13/7fffffffff3g23/df5g21/d",
  "fdfffffdfff7f7fffff7fff5fffffdfdfffdfdg11/dfff5f5g23/7g34/bfffffbg22/bfffffbg12/dg17/d",
  "g117/3g23/3ffffffff7ffff7ffffff7ffffffff7ff7ffffffffbg13/77g14/bfffffbff7g109/b9dg21/b",
  "g17/dffffffdg10/bbg18/7fffdg12/ddfffffffff9f9g21/bf9fffdff5fffffbff5ffdffff9fffffd7fff",
  "fdfffbg13/d5g16/91ffffffff"]

/-- Packed bitset 30 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask30 : Nat := sunMask% [
  "g26/7g19/7g425/7fffffff7g195/7g10/77f7fff7g41/7g17/7ffbg23/3g12/7fffffffff777g45/bffff",
  "ffbg158/7g279/bg23/bg21/7f7g53/3fffffbg21/bg17/bfff7g208/7g69/7ff7g34/77g109/bfffffbg1",
  "1/bg85/3fffffff7g15/bfffffbg19/7g15/3g42/7g69/7g252/3f7fffff7ffb3g11/bg49/7g33/7f7ffff",
  "f7g59/7g63/bg154/3g44/7g20/bg35/bg113/bg22/bg35/bg155/"]

/-- Packed bitset 31 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask31 : Nat := sunMask% [
  "g38/7f7fffff7g28/7g10/7g16/7ff7g326/bg23/bg14/7ffffffffbg47/bg157/77f7fff7g41/7g281/7g",
  "217/7g17/bfffff3g61/bg71/bfffffbfffffbg21/bg17/bfff7g208/7g107/7g110/bfffffbg11/bg85/3",
  "fffffff7g15/bfffffbfffffff7g11/7g15/7g42/7ffffff7f7bg22/7fff7g26/bg258/3f7fffff7g15/bg",
  "13/7fffffffff7g59/7f7fffff7g59/7g218/bg37/7g27/bg35/bg113/bg22/bg35/bg155/"]

/-- Packed bitset 32 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask32 : Nat := sunMask% [
  "g38/7f7fffff7g28/7fffff77fff7g16/7ff7g326/bg24/7g11/3g10/bg47/3bfffffbg244/37g11/7g47/",
  "7g11/7ffffbg158/7g33/7f7g15/7g156/7g35/7fffff77g16/bg34/bg23/7g29/7g17/3fffffbfffbfbg3",
  "9/bfff7g34/77g159/7f7fffff7ffff7ff7fff7g31/7f7f7g64/7g38/77f77g25/bg41/bfffffbg11/bg85",
  "/7fffffff7g29/7fff7fffffff7fffffffff7g48/7ffffffff7g23/7g25/7g88/7f7g172/3f7fffff7g14/",
  "bbg13/7fffffffff7g67/7fff7g29/7g25/7g63/bfffffbg181/7g11/7g34/77g23/7g109/bbg22/bg35/b",
  "bg18/7g27/bfbg23/bffffff7g32/bg14/7g16/b7ffffffff"]

/-- Packed bitset 33 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask33 : Nat := sunMask% [
  "g46/7g33/777fff7g346/bg23/bg14/7fffffff73g47/3g146/7g11/7f7fff7g31/7ff77fffff7g20/bg23",
  "/bg77/bg158/7g35/7g243/bg23/bg11/7fffffffff7f7g29/7g17/3fffffbfffffbg21/bfff7g13/bfff7",
  "g34/77g15/bg195/7f7g65/7g39/7f77ffff7g69/bg11/bg85/7fffffff7g33/7fffffff7g206/7f7g172/",
  "3f7fffff7g15/bg23/7g59/7f7fffff7g33/7f7g23/7g63/bg199/7g34/77g134/bg22/bg35/bg19/7g135",
  "/"]

/-- Packed bitset 34 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask34 : Nat := sunMask% [
  "g14/7g23/77g21/7g12/77ffff77ffff77g15/7ffffbbbg35/bg11/bfffbbbfffbbbbfffbbfffbg29/bfbg",
  "220/bg10/7f7g10/77fffffffff7f3g10/37fff73ffff7ffffffbbg15/7f7fffffffff73bfff73bg27/bbg",
  "16/bffbffbbbffffbbbg38/bbbbffbfbg112/bg22/b3g16/7fffffbbffffb3f3ffbbffffbbfffffff7ff77",
  "f7ff7ff7ffffffff7fffffbbg138/3fff7ff7ffffffff7fff7g13/7ff7g10/777ffff77g15/37ff7fff7g1",
  "48/7g23/bg11/77fffff7g16/bg22/7g10/b3fff7fffff7f7fff7fffffff7fffffffff7bffffffbg11/7ff",
  "f7f7fffffffff7b3fffffbfffbg41/bfff7fffffffbffffffff7ffbfffffbff77ffff77ffff77g10/7g128",
  "/7f7f7fffffffff7f7f7ff77ffff77f7fff7fffffff7f77ff7g11/7f777f7f777f7f77g14/7fffffbg29/7",
  "fffff7f73g14/bf77ff7ff7ffffffffbfffff7f77ffff7fffffffff3f7fffbg35/bffbfffffbffbfffffbg",
  "11/bffbg32/bffbg38/7fffff7f7f7f7fff7fffffff7fffff7g11/7f7f7f7f7f7f7fff7fffffffff7fff7f",
  "ffffffbfffffffff7f7g15/7fffff7ff3ff7ffbffff3fff7ff3ffffbfffffffff7f77g20/7f77ff7fbg33/",
  "7ff7fffff7ff7g11/7ff7g21/7f7g14/7fffff77g126/7f7ffffffff33ffffbffffff3f7fffff7ffffffff",
  "33ffff3bg11/7f7ff7ff7fff7f7g33/7g23/7f7fffff7fff7g29/7f7g15/7fffffff7g57/bfffffbg35/bg",
  "333/bbg22/bfffffbffffffffbfffffffffbfffffff7ffbbfbffbbg12/77g17/7ffffffffbfbfffffffff7",
  "fff7g11/7ffff77g10/bffffbfffffb3ffbffbffbg14/77ffff77fffffff7fb3ffffffff"]

/-- Packed bitset 35 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask35 : Nat := sunMask% [
  "g14/7g60/7ffff77ffff77g345/bg10/7g12/7g23/bffff77ffff7g36/3fffffbg268/bg17/bg179/7ff7g",
  "12/7g13/7ff7g12/7fffff7g15/3g239/7g11/3fff7fffffff7g11/7g29/7g17/3fffffbfffbg41/bfff7g",
  "16/7g17/77ffff7g142/7f7g13/7fff7fffff7fffff7fffffffff77g14/7ff77f7f7f7ffff7g14/7fffffb",
  "g37/7g17/77ff7ff7g14/7f77ffff7g69/bg11/bg85/7g41/7g214/7g23/7g126/7f7ffffffff3g12/3f7f",
  "ffff7fffffffff7ffff7bg13/7fffff7fff7g35/7g23/7f7fffff7g33/7g25/7g63/bg35/bg333/bbg22/b",
  "g35/bffffffbg12/7g27/bfbg13/7g11/7ffff77g15/bg12/bffbg14/77g15/b3ffffffff"]

/-- Packed bitset 36 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask36 : Nat := sunMask% [
  "g38/7g36/7fffff7ffff7g16/7g329/bg36/7g10/bg17/bbg28/bbfffffbg244/3g41/bg10/77f7g160/bg",
  "19/7g28/77ffff77g15/7fffffff7g148/7g35/77fffff7g16/bg34/7g11/7g11/7g29/7g17/3fffffbfff",
  "bg41/bfff7g19/bg14/77g149/7fffffffff7f7g10/77g31/7ff77f7f7f7g25/bg37/73g38/7f77g59/bff",
  "fffbffbfffffbg11/bffbg35/bg54/7g29/7fffff7fffff7g160/7g45/7f7g150/7ffffffffbg12/3f7fff",
  "ff7g14/bbg13/7fffff7fff7g67/7fff7g29/7g25/7g541/bfbg13/7g11/7ffff77g15/bfffffffffbffff",
  "fbg14/77g15/b7ffffffff"]

/-- Packed bitset 37 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask37 : Nat := sunMask% [
  "g81/7ffff77g15/7g340/7g47/7g71/bg17/bfffffbfbg45/bfbfffffbg165/bfffffbfffffbg11/7ff7g1",
  "80/7g13/7g45/7g208/bg34/7g23/7g10/bg18/7g17/3fffffbfffbg41/bfff7fffffffbg26/7fffff77g1",
  "39/7fff7g11/7ffff77g19/7fffff7g26/7g74/bfffff7ff7g14/7f77ffff7fffffffffbf7g42/bfffffff",
  "fbfffffbg11/bffbg32/bffbg54/7fffffff7g23/7f7fffffff7g160/7g47/7g21/7g137/33g19/7ffffff",
  "ff77ffff3bg23/7g67/7fff7g29/7g17/7fffffff7g541/bfbfffffffff7fff7g16/77g15/bfffffffffbf",
  "fbffbg14/7fffff77g10/3ffffffff"]

/-- Packed bitset 38 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask38 : Nat := sunMask% [
  "g80/77ffff77g345/bg10/7g12/7g23/3fffff3ffff7g23/7g11/7ffffff3g28/bg23/bfffffffbg39/bfb",
  "fffffbg165/bff3ffbfffffbg11/7ff7g14/7g145/3ffffff7g12/7g13/7g20/7g16/37ffffff7g231/7g1",
  "1/3g11/7g11/7g29/7g17/3fffffbfffbg41/bfff7fffffffbg26/7fffff77g10/7g130/7f7g11/7ffff77",
  "fffff7g13/7f77ff7g23/7f77g77/7fffff7g17/7g56/bg17/bg11/bffbg35/bg46/7g15/7fffff7g17/7f",
  "7g238/7g137/3g12/bfffffff7g14/7bg23/7f7g33/7g31/7fff7g29/7g25/7g541/bfbg13/7g16/77g15/",
  "bfffffbbffbffbffbg14/7g14/7ff3ffffffff"]

/-- Packed bitset 39 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask39 : Nat := sunMask% [
  "f7bf7ff7ffffff7fffff3f7fff3g11/bfffffff7ff7bf7ffffffff7bg17/7f7fff7g11/bfffffffff999fd",
  "fb9ffdffddfdg13/bfffffdf9fdffdfdfffbbg16/bbfffffffffdfdfdg19/9f9fdg217/d3ffdfffffff5df",
  "fff7fff7f51ffdff9ff7f7fff5ff1f97f51ffff73fbff5g17/5ffd5f5ffd5fffffff71f9ff57ff5fffffff",
  "b9fffffddfffbfbfffb9ffffb9g10/b9fbff99dffff9fbffdddg21/dg11/b99bff9bbfff9fffdfbg11/bff",
  "fff9fff5f7fff5f5fff5f3fff7f5fff5f1fffff1fffffbg17/dfff5fffffff3fffff9fff5fdddfdffdffdf",
  "dddfdfbfffff9dg19/dff9ddfdf9ddbffbfffffbg13/dddfdfdfffffffffbfdfffdfdfdg109/d9fffff9ff",
  "dg13/7b3fff7fffffffbfdf7dfd7fffffff595fff5d5g15/dd5d5fdfdddfffffffff1dff5bdf7g217/9f9f",
  "ffffffff5f7fffffffff3f1fff3fffff5f5fff3fffff1f3fff9fdfff1g17/5f5fff5f5fffffffff3f1ffff",
  "f9fff9g11/dfffdfbfffff9fffdfffffffdfffffbffd7fffff7f9g26/d5g16/dg116/dfff7f7fffffdf5f7",
  "f7f7fffffffff7fff7fdfff7f7ffd7fdfdfff5f5g27/5f5g15/5fdf7fbg17/3f3g15/7f3bfffffbffbffff",
  "fff7bff7f7g15/7f7fff7f7g11/7fff3fbg13/dg25/dffbdffffbff9fffdfffffff9fffffbg32/bffbffff",
  "fb3bfff31ffffddffff3f3g10/9ffff5f1bff39fbff111fff3ffbff5f1ffffbbfffffffff5fffff5g12/dd",
  "fff339g112/5ffdff7ffff5ddfff7fffffddffff7fffdf7fffff7fffff5ddfdf55dfff55dg15/dddfdg13/",
  "7fffff77g126/7f7fff7f7ff1ffdff9ffffff9bdffbfb7ff11f5fff5bfff51g17/7f7fff7f7ffffffff159",
  "g118/dffff9ffdfff5fffff7ffff91fdg14/bg11/d5ffffd1g17/7ddfff7g10/d1dfffbffdg110/3ff7f73",
  "g17/bffff7fff7f7fff7f7bff7f7fff7f77g11/bg16/7g11/77ffff7bff7g109/b3dffff3g16/95g10/dff",
  "bfff5fdffb1ffff9fdfffb77fffbbg11/77fffdffdfffffffffdddffffdfffbf9fff3fffdfffdf7f3fbf7f",
  "ffdf5f7fff7f7fbf7f7ffd7fff9f5fffdfffff9fffbg13/dd5ffffddfffffff7f99ffffffff"]

/-- Packed bitset 40 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask40 : Nat := sunMask% [
  "g49/7g32/7g41/dg50/bbfffffffffdfdfdg19/9f9fdg221/dfffffff5g21/7fffff7fffffff5fffff7fff",
  "ffdg17/dfffdf5g11/7fffff5fff5g133/bfff7f7fff5f7fff7fffffff5fffff5fffff1fffffbg17/dfff7",
  "fffffff7fffffdfff5g247/7g23/5dg26/7fdg18/bg340/dg11/bg57/7g137/7g11/7g13/7fff7g13/dfff",
  "ffff7g27/5g17/5fdf7g157/9g11/9g41/bg36/9g17/17g11/dffffbg30/dffffbdg112/5ffdfffffff5g1",
  "7/7fffdg13/5ffffff5ffffdg180/7g24/7fffff5g29/7g155/3g29/7fffffbg19/dfff7g11/5fffffffdg",
  "110/3ff7g20/bffff7fff7g19/77g40/7fffff7fff7g110/bg37/bffffffffb9ffffdfdfffbfffffbbg29/",
  "dddffffdg19/7g11/7f7fff7g31/bg15/7g13/7g11/"]

/-- Packed bitset 41 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask41 : Nat := sunMask% [
  "g46/7g35/7fff7g357/7fffff7fffff7g11/7g11/7fffff7g29/7g11/7fffff7g141/7f7fff7fffff7f7ff",
  "f7fffffff5fffff7g23/dfff7fffffff7fffffdfffdffdffdg11/dfffffffbg20/dffbddfffdddffffffff",
  "fbg13/dddfdfdg11/dfffdfdfdg139/7g15/7fffffffdfffff7g21/7g243/bfffffffff5f7fffffffff7f3",
  "fffffffff7fffff7fffff7f7fffdfdfff7g17/dfdfff5f5fffffffff7f1fffff9g27/bg17/bffd7g34/d7g",
  "16/dg130/7f7g13/7fff7fffff7f7ffd7fffffffff7g27/5g17/5fdg21/7g17/7g19/7fff7g17/7fffff7f",
  "7g15/bg53/bg11/bg48/bg29/dg17/55g16/bg29/ddffff3dg112/dg10/dfffff7g11/7g11/7fffff7dfff",
  "f5g47/77g126/7f7fffff7ff3g12/bfffffff7fffffffff5g29/7g143/7g41/7fffff9g18/ddfff7g11/1d",
  "ffffffdg326/bg22/bg24/9g10/bfffffbbg16/dg12/ddfffffdg19/7f7fffffffff7fffff7fffffff7g23",
  "/bg15/5g13/7g11/"]

/-- Packed bitset 42 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask42 : Nat := sunMask% [
  "g49/7g30/7fffff7g22/bbffffbg41/bbg16/bbg33/bfbg220/bg10/7g12/3g23/3ffff73g28/7g11/7fff",
  "ff77g11/bg16/bbg22/bbfffffbg46/bbbg353/bfff7fffffffbfff7fff7fffffff7fffff7g21/7g255/7g",
  "11/3g11/7g11/7g29/7fffff7g11/3fffffbfffbg41/bfff7fffff7fbg27/7g147/7f7g13/7fff7fffff7g",
  "13/7g29/7f7g15/7g50/bg110/bg11/bg38/bfffffffffbfffffbg28/7f7fff7g11/7fffff7ffffffbg10/",
  "7fffff7g18/3g142/7g11/7g12/7g40/7fffff77g137/3fffffbffffffbfffffff7g14/7bg19/7fff7f7g1",
  "41/7g11/3g35/bg17/7fffff7g11/3g333/bbfffffbg16/bg24/bg10/bfffffbbg40/bfbg13/7g17/7ffff",
  "fff7fffffffbf7g29/7g13/7ffbffffffff"]

/-- Packed bitset 43 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask43 : Nat := sunMask% [
  "ffbffff7g30/bg10/7bg11/bg17/7f7fff7g22/99fffb9ffdfffdfdg21/9g11/bg17/bfffffffffdfdfdg1",
  "9/9f9g267/5fffff7fffffdg17/dfffff5g11/7ff9ff5g11/b9fffffddfffffffffbbg29/dffffddg36/df",
  "ff9bbg334/9ffdg14/bbfff7fffffffbg15/7g23/dfdfffdfdg15/dbdg339/dg41/dg27/7g16/dg128/dfd",
  "f7g13/7fff7fdfff7fffffffdg35/5f5g15/5fdg121/dg25/dg11/9g11/9fffffbg35/bffffffbfffff3ff",
  "ffdg18/bffff5g11/dbffff7fffffffdffffbg10/dfffffdg13/dffffbdg112/dffdff7ffffdddg15/7fff",
  "df7g11/dffffff5g40/7g144/3g12/9fdg39/7f7fff7g131/dffffbffffffdg10/b3g28/dfffffdbg17/7f",
  "dfff7g11/1dfffbg329/bdffff3g17/7g10/dg11/b9g10/b7ffffbbg16/dffdg10/ddffffdfffffbfffbff",
  "fffffff7g11/7f7fff7g47/7g13/7ffbffffffff"]

/-- Packed bitset 44 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask44 : Nat := sunMask% [
  "fbbfff3333g14/b3fffff3b3ff7333ff3fffffb33fff33b3ff3f33g14/7777fff777ffffffff3f33ff3333",
  "ff999dffb999dddfddfffffffffbbfffbbfbffd99bddffffffd99fdd9999ddffffffbfbbffffffffdfdfdd",
  "ffffffffddddffffff9999fd999df93111f9g24/5113d13f51f199dfddffffff1191ff1531dfffffff57f5",
  "d5555ddfddfddd1f91d111f1f5999df93111f35f5df5ffffffb33ff3bbbbfb5113f13f51f1df3ff51195f1",
  "5111ff151fffffffff57d5f55f55fddddffd1f11f91b11f59bfdf9311151555575ffffffb3fffb333f73d1",
  "13713f5551911f5df1f1719999fff5115fffffffdfdddd55557fdddddd1f1151119175f99ff9311f71555f",
  "f5ffffffb3bf73g12/3f5fff911f7511bf71d57fff373f7g13/555f7ddffffd1f1f71111ffdg108/bffffb",
  "3ff1fddffdfdg12/bffffb5ff3f17ff5fdffffff9ff1f13ff3ff1ff1ffffffff5ff5f55ff5ffdffdfd5ff5",
  "f51ff1f5g108/9ffdd9bf1151g14/7f7b3f33f35f1bd13f5153bfbfff3fb37b1f15ff5f555fffffff5f55d",
  "55fd55ddfddddff11511f1175999ddd311155g13/77f77bbfbff515355ffffffb33f771191551311ff1551",
  "5fffffff5755d555755fdddfdd5f55559999fdg108/dddfddf11f51d55f77ffffffb33f73b33f73d15f71b",
  "f5f51911f55919f5191dfff951f7fffffffdf5fd5d55f7dfddfdd9f1f51f51f7599fdf9f1f1f155f5f5g18",
  "/51ff513ff15191ff5f11ff5151f1ff3ff37fffffff57f5f577f77fddfddd5ff55f1ff175g108/9ffdf9bf",
  "bbfb5f557dffffffbfff733ff3735ff7757f51719f9ffd3fb3731f19ff1f1f7g13/5f55fddfddfdffffff1",
  "f31f59fddf93f91f1g12/bg11/7f93f5ffd5f1ffdfff9f91f11fd1ff1f91ffffffff5fd5f55fd5fddfddfd",
  "1f9ff11f93ff9f9dd97f555f5f57f5g12/3f33735f13513f55539f1f55ffffff1f91ff5f117fffffff5f77",
  "d55f55fdffffff1f11511f117fddfffd75f7f5ddfffdg18/5557ff7f77f5dddfff7fd7f55f57fff757ffff",
  "ffffdfdffd5757fddddfffdfdffd5557f5g108/9dfddd35fff5d555f5ffffffb73fff3733ff5513f57f51d",
  "d9f1ff51591f5ffffff1711dg13/557dfddddffd1f19d51531f5999ddbf59153g12/b3bf73ffffff519353",
  "3fd5ffffffff11b9739999ff1591dffffffff7f5d755dddfdddddfff9157119177999fdfffffff557575ff",
  "ffffb33f7b3337f351135f3f5155911f55ffffff1115g14/7755d77f555ffddddd1f115911f175bfbffb77",
  "777f7777f7ffffffb33f73333373fbbbfb3f7373b73f7f33b37f3333ff37b37fffffff7777f7g12/bfbbfb",
  "7333779b9dd933377355557fffffffbb3f73g12/3f5551dd5f7d11f5511115ff55555fffffff5755d55555",
  "5ddddddd1f155111f575g108/bfbffb3f1371g12/bfbffbbfbbfb5f1b513f51519f1f551f9f513f1fffff5",
  "55g13/5f555ddfdddfff33731ff1fdb99dd9b999d9fdfdfdffffffb3ff7f33337b7113513f5151b3ff5531",
  "91513111ff35115fffffff7755d575575fffdfdd3f51557555759bddd931d37177f777ffffffb3ff7333f3",
  "f351d3597fd55d99ffdd13d15135d1ff15d1dfffffff77f7f755d55dfddfdd9fdddd11d175b99fd9391f51",
  "75577g14/77777ffffff7fd7d5bf1f55b99bf9fddfff3513fffffffff757d575575dfddfdd7ff35175d775"]

/-- Packed bitset 45 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask45 : Nat := sunMask% [
  "fbbfff3333g14/b3fffff333ff7333ff3fffffb33fff33b3ff3f33g14/7777ff7777ffffffff3f33ff3333",
  "ff999dffb999dddfddfffffffffbbfffbbfbffd99bddffffffd99fdd9999ddffffffbfbbffffffffdfdfdd",
  "ffffffffddddffffff9999fd999df93111f9g24/5113d13f51f199dfddffffff1111ff1531dfffffff57f5",
  "d55555dfddfddd1f11d111f1f5999df93111f35f55f5ffffffb33ff3bbbbfb5113f13f51f1df3ff51195f1",
  "5111ff151fffffffff5755f55f55fddddffd1f11f91311f59bfdf9311151555575ffffffb3ff7b333f7351",
  "13713f5551911f5df1f1719999fff5115fffffffdfdddd55557fdddddd1f1151111175f99ff9311f71555f",
  "f5ffffffb33f73g12/3f5fff911f7511bf71557fff373f7g13/555f7ddffffd1f1f71111ffdg108/bffffb",
  "3ff1fddffdfdg12/bffffb5ff3f17ff5fdffffff1ff1f13ff3ff1ff1ffffffff5ff5f55ff5ffdffdfd5ff5",
  "f51ff1f5g108/9ffdd93f1151g14/7f7b3f33f35f13d13f5153bfbfff3fb37b1f15ff5f555fffffff5f55d",
  "55f555ddfddddff11511f1175999ddd311155g13/77f77bbfbff515355ffffffb33f771191551311ff1551",
  "5fffffff5755d555755fdddfdd5f55559999fdg108/dddfddf11f51d55f77ffffffb33f73b33f73d15f71b",
  "f5f51911f55919f51915fff951f7fffffffdf5fd5d55f7dfddfdd9f1f51f51f7599fdf9f1f1f155f575g18",
  "/51ff513ff15191ff5f11ff5151f1ff3ff37fffffff57f5f577f77fddfddd5ff55f1ff175g108/9ffdf9bf",
  "bbfb5f557dffffffbfff733ff3735ff7757f51719f9ffd3fb3731f11ff1f1f7g13/5f55fddfddfdffffff1",
  "f31f59fddf93f91f1g12/bg11/7f93f5ffd5f1ffdfff1f91f11fd1ff1f91ffffffff5fd5f55fd5fddfddfd",
  "1f9ff11f93ff9f9dd97f555f5f57f5g12/3f33735f13513f55539f1f55ffffff1f11ff5f117fffffff5f77",
  "d55f55fdffffff1f11511f117fddfffd75f7f5ddfffdg18/5557ff7f77f5dddfff7fd7f55f57fff757ffff",
  "ffffdfdffd5757fddddfffdfdffd5557f5g108/9dfddd35fff55555f5ffffffb73fff3733ff5513f57f51d",
  "d9f1ff51591f5ffffff1711dg13/5575fddddffd1f11d51531f5999ddbf59153g12/b3bf73ffffff519353",
  "3fd5ffffffff11b1739999ff1591dffffffff7f5d755d5dfdddddfff9157119177999fdfffffff557575ff",
  "ffffb33f7b3337f351135f3f5155911f55ffffff1115g14/7755d77f555ffddddd1f115911f175bfbffb77",
  "777f777777ffffffb33f73333373fbbbfb3f7373b73f7f33b37f3333ff37337fffffff7777f7g12/bfbbfb",
  "7333779b9dd933377355557fffffffb33f73g12/3f5551d55f7d11f5511115ff55555fffffff5755d55555",
  "5ddddddd1f155111f575g108/bfbffb3f1371g12/bfbffbbfbbfb5f13513f51519f1f551f9f513f1fffff5",
  "55g13/5f555ddfdddfff33731ff1fdb99dd9b999d9fdfdfdffffffb3ff7f33337b7113513f5151b3ff5531",
  "91513111ff35115fffffff7755d575575fffdfdd3f51557555759bddd931d37177f777ffffffb3ff7333f3",
  "7351d3597fd55d99ffdd13d15135d1ff15d1dfffffff77f7f755d55dfddfdd9fdddd11d175b99fd9311f51",
  "75577g13/777777ffffff7f57d5bf1f55b99bf9fddfff3513fffffffff757d575575dfddfdd7ff35175577",
  "5"]

/-- Packed bitset 46 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask46 : Nat := sunMask% [
  "ffbffff73g15/b7g10/7f3fff3fffffb7g10/bfbg15/7f7fffff7fffffffffbf3fffffbfff999dfff9bddf",
  "ffdg10/bbfffbbfbffdb9fdfffffffddffdfbffbg10/bfffffffffdfdfdg10/ddfffffff9b99g111/dffff",
  "f99dffdfdg16/bfbffdb9fffbff9ffdfffff99fffffdfdffbd9fffffffffdfdfffdfddffdddg10/b99ffdb",
  "fdfffffffffdg11/3fffffbffffdbffff7ffdffd1fffff3ffffdffdfffdfdffffffffdfffff5fffffddfdf",
  "f7ff9ff53f9fffffffff9bffffddfffffffffbbbg15/bg11/9bffffddg24/dfffdfffffffdfff9bbg327/9",
  "ffddffffddg17/7f3fffffffbfff3ffd7fffffff3fffff1ffdffffdddfffffffdfdfdfdfdddfdfdddfff9d",
  "ff5fdd7g217/dfdffff11fffdd7fffffffffb33fffbbffffd75fffbfffff913fff91ffff95dfffbfbfffff",
  "ffffdf5fffdf5ffffddfffbf1ffff79fff9ffdfffffdff7g23/5fff5f3ffd5fffff5f1fffff5ffdg14/5ff",
  "fff7fff7fffffff7ffdff1ffdg110/9ffdffffbfffdf5f7fffffffbfff7f3fff7fdfff7f7ff97f9fbfff3f",
  "fbff1f3dffff9g15/5f5fffffddffffffff1fb9ffffddffff9dg28/9ffffffdg11/bffffddg22/dfffffdd",
  "ffff9ffffffbffffdfdfffffdg19/bfffffdfdfdfbfffff9fffdfffffff9fffffffdfffffffffdfffdfffd",
  "fffffffffbfffff9fdg10/5ffffddg22/575fff7fffffddffff7fffffff5fffffdfffffffffdfffff7f7ff",
  "fdddfffffdffff7dg111/bdffdff7fffffd5fffffffffb73fff7fffff773fff7fffdffffffff5g12/9fdg1",
  "5/7ffffddfff3f1g118/ddfdffffffffdg11/bfffffbfffffb9ffffffbg15/d9g17/dfdfffffffffdddfff",
  "99fffbf9g112/9fdff33fffff5g10/b3f7g16/d5ffffffff5fffff51dfffddfdffffffff77fdfff7f7fffd",
  "fdfff1dfff3fdg110/bfbfffff9g15/bfbfffbfffffdf9ffffffdff9fbfdf9g29/dffdg14/9ffdffffffff",
  "fddddffdg24/dfdffffddfffffdffdg30/dfdfffdfdfffdfffffddff9bdffff1dg15/b3ffffbbffffd3fff",
  "ffffdff99g10/b7ffffbdddg14/dffdfffddfffffddff93d9ffbfbg13/7g17/7fffffff7fffffbfbf7fbg3",
  "3/7fffffff7ffbffffffff"]

/-- Packed bitset 47 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask47 : Nat := sunMask% [
  "ffbg33/7fbfff7g19/bg15/7f7fffff7g11/bfffffffffd99ffff9ffdfffdg21/df9fffffffffddffdg15/",
  "bfffffffffdfdfdg19/df9g219/dg12/dg11/7g19/dffd5fffff7ffffdg17/dfffff5g11/7ffdff57g11/9",
  "fffffddg10/bg28/dbffffdg37/dfffdbg358/7g11/7g11/7g13/dfffffffffdfdfffdg17/5fdg327/dg41",
  "/7ffd5fffff7fdffffffffdg14/5g20/dg130/df7g17/7fffff7fffff7fffbg12/dffff9g17/5g17/bffff",
  "fdg35/9g18/bffffdg23/dg11/9g13/dfffffdg25/dg11/dfffdfffffffdg41/dg12/7ffffdg23/dfffff7",
  "fffffdfffff7fffffff5fffffdfffffffffdg25/dg112/dffdff7g22/7fffff7fffff7fffdffffffff5g14",
  "/dg15/7fffffffff7f7g130/dg24/9ffffffbg16/dg35/d9fffbg114/dffffbffffffdg10/bg29/dg11/dd",
  "fdg11/dg15/bg119/bg23/bg11/bg11/bg166/bdffff3g17/3g10/dffffffffdffd9g11/7fffffdg16/dff",
  "dg10/ddfff3dfffffbg13/7g17/7fffffff7fffffffff7g35/7fffffff7ffbffffffff"]

/-- Packed bitset 48 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask48 : Nat := sunMask% [
  "fffffff7g17/7g12/7g10/7g30/7fffff7g22/bbffffbg30/bg15/bg47/bbbg220/bg47/3fffff3g43/bff",
  "f3g28/bg17/bg59/bfbg355/7g17/7fffffff7g47/7fff7g224/3g17/33g11/7g10/33ffffbfffff7g18/7",
  "fffff7g11/3ffff7ffffbg11/7g23/7fffffbfff7fffff7f3fffff7g17/7fffff7fff7fffffff7g135/7g1",
  "7/7fffff7g13/7fffff7g23/7g17/7g43/bg59/bg57/bg11/bg35/bg234/7g17/7g10/7g18/7g40/7g144/",
  "bfffffbffffffbffffffbg16/bg36/bfffbg551/bg16/bffffffbg17/bg10/bg47/bfbg13/7g17/7g15/bf",
  "7g43/7ffbffffffff"]

/-- Packed bitset 49 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask49 : Nat := sunMask% [
  "g115/bbddg41/dffffbg22/dfdg20/bbg118/bddg23/bfffbg17/bfffffffdg16/dg22/bg49/dfff7fffff",
  "7g37/dfffffdg16/bg432/ddg17/7g34/dfffffddg28/dffffff7g224/31g16/33g10/75g10/33ffff3fff",
  "ff7g18/5g11/dfffff1fffffdg49/5fffff5g179/7g11/7fffff7g10/9g11/bfffffdg40/bg121/dg41/dg",
  "93/dg53/dfffffdfffffdg115/dg21/7g19/dg23/dg21/dfffff5g119/dg42/bg16/bg30/dfffffbfffbg3",
  "30/bfffff9g29/9g13/dg63/dfdg35/dfffffdg39/dfdfffdfffffdg127/7g17/7g64/bffffffff"]

/-- Packed bitset 50 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask50 : Nat := sunMask% [
  "g80/7g17/7g16/9fddg14/bbg10/bbg10/dffdg15/bg11/dfdg21/9dg111/dfffffbg47/9fffffffdfffdg",
  "85/dfff5fffff7fffffffdfffdg31/dfffffdfffffffffdbffffdg12/bg28/bg42/dg342/dg53/dg413/dd",
  "g16/dg35/dfffffdg126/7g17/7g11/7g15/bdffff9g35/bdg148/dg29/dg35/dg65/dfffffdg35/dg115/",
  "dg21/7g19/dg23/dg27/5g118/ddg42/bg16/9g17/dg17/ddfffbf9g334/dg29/dffffffdffffffdg52/dg",
  "117/5g17/7g11/7fffffffdg15/7fffffddg29/ddffffddg18/7g17/7g73/"]

/-- Packed bitset 51 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask51 : Nat := sunMask% [
  "fffffff7g17/7g10/777g23/7g15/7ff7ffff77ffffffff7f77ffffffffbbbffffbbg16/bbg22/bbfffbbg",
  "12/bg34/bbg111/bbfffff3bg17/7fffbffffffb3fffff7fffff7fff33ffff73bfff37bg34/bbffffbffff",
  "f333ff7g11/bffffffbfffffb3fffff77ffb37ffff3f7ffbfbbfff7bg15/7f7fffffffff3f33fffbbg11/b",
  "g15/bg17/bfffffbfbg45/bfbfffffbg120/7g26/7ffffffff7ffffffffbff3ff3ff3ffbg11/7ff7g14/7g",
  "128/7g18/7ffff7g12/7fffffff7ff7ff7fffff7ff77g10/7g17/7ffffff7fffbffffbbbg23/bg15/bbfff",
  "fbfbg45/bbg118/33g15/b33fffbffffff77fffbf7fffb33fffb3ffffb3fffff7bg11/7fffff7fffffffff",
  "bf3fffffffffbg11/7g23/7fffffbff37fbfff7f3fffff7g17/7ff7ff7ff77fffffff7ff7ffffff7g109/b",
  "g11/7fff7fffffffbfff7fbff37fffff7ffffbffbfffff3ff3ff3ffbff7fbf7g13/7ff7g29/3g26/7fbfff",
  "fff7ffffffffbff7ff7ff7g14/7ff7g14/3fbg51/bfffffbg11/bg35/bg234/7g17/77ffffff7ff777ffff",
  "f77ffffffff77f7fffffffff7f7g16/7fffffffff7f7g141/b33fffbbfffff33f7fbff37g13/b337g17/7f",
  "fff7f7fffffffbff3fffbff7ffffffff77f7g15/bfffbbfffffbbfffbf7f7fb73fff3bffff3f7ffff7bf7f",
  "ffffff7f7g15/bfbffffbff7g219/bfffffbbg20/bffbffffbfffbfffffbfbfffbfffffffbg261/bffffff",
  "fff7f7fff7g16/77g10/7ffbfff7fbffbffffffff3ff7g11/7fffff77fffffff7ff3ffffffff"]

/-- Packed bitset 52 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask52 : Nat := sunMask% [
  "g108/bbbffffbg46/bg13/bg34/bbg276/7g41/3g16/bg15/bg17/bg61/bg165/bff3ff3ff7ffbg11/7ff7",
  "g14/7g147/7ffff7g12/7g13/7g20/7g17/7ffffff7g224/bbg16/33g22/33ffff7fffff3ffffffbg11/7f",
  "ffff7g11/3fffffffffbg11/7g29/bfff7fffff7f3fffff7g20/7ff7ff77g139/7fff7g11/7ffff77g19/7",
  "ff7ff7g23/7g80/7fffff7g17/7g16/bg57/bg11/bg35/bg281/77g40/7g144/33ffffbg14/7g14/3bg23/",
  "7f7g14/bff7g649/bg15/7g16/77g17/7g28/7fffff77fffffff7ff3ffffffff"]

/-- Packed bitset 53 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask53 : Nat := sunMask% [
  "g157/bbfffbbg48/bg269/7g81/bg17/bfffffbfbg47/bfffffbg165/bff3ff3ff3ffbg11/7ff7g14/7g17",
  "9/7fffffffff7g35/7g242/77g22/77ffff7fffff3g18/7g17/3fffffffffbg41/bfff7fffffffbg26/7g2",
  "4/7g121/7fff7g11/7ffff77g19/7ff7ff7fffff7fff7g91/bff7ff7ff7g14/7ff7g14/3fbg51/bfffffbg",
  "11/bg35/bg252/7fffffff7g23/7g183/33g19/7g14/3bg40/bff7g27/bg22/73ffffbg11/7bf7ffffffff",
  "f7g17/bffffbff7g219/bg47/bg11/bg261/bg11/7fff7g16/77g17/7ffffbffffffff3g14/7g14/7ff3ff",
  "ffffff"]

/-- Packed bitset 54 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask54 : Nat := sunMask% [
  "g157/bbfffbbg47/bbg171/77ffff77g64/bg19/77g11/7g38/bf33ffffbg27/bg17/bg61/bg171/7ffbg1",
  "4/7g17/7g147/7g25/7fffff7fffff7fff7g35/7g56/bg47/bg119/7g17/7ffffbg11/bfffffb3fffff7ff",
  "ffb3fffff7g40/bg11/7g29/bff37fbfffff3fffff7g17/7ff7g24/7g109/bg11/7fff7g11/7fbfff7g19/",
  "3ff7ff3ffbg194/bfffffbg11/bg35/bg253/7ffffff7g10/77g11/7g11/7g28/7g143/bg34/bbg40/bg54",
  "/3ffffbffffff7ffff7ff7fffffffff7g22/bff7g219/bg59/bg261/bfffffffff7fffff7g17/7g10/7fff",
  "fff7fbg14/7g11/7g14/7ff7ffffffff"]

/-- Packed bitset 55 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask55 : Nat := sunMask% [
  "g115/bbg94/bbg118/bg53/bg41/bg49/7g11/7g40/7bg16/bg95/bg336/7g18/7ffff7g23/7g11/77g10/",
  "7g17/7ffffff7ffffffffbg47/bg47/bg119/3bg16/73g22/33ffff3fffff3fffff7g12/7g72/77fffff7g",
  "28/7g17/7ffffff7g125/7g11/7ffffb7g10/bg11/3g12/7g495/7g71/7g143/bg18/bg15/bbg40/bg330/",
  "bfffffbg53/bg271/7fffff7g17/7g10/7ffffff7g16/7g11/7g17/3ffffffff"]

/-- Packed bitset 56 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask56 : Nat := sunMask% [
  "g116/b9ddg37/bbffffbfdg11/bg13/dg19/bbdffffbffbffb3fbg25/b3ffbff7bfbg14/bffffff3ffffff",
  "fff7g18/b3fffff7g28/7ffffffffbfb7ffbffffffff7g10/7fffff7g35/bfffffffdfffff7fffff7fdg20",
  "/7ffdfffdfdfffffdfff7g40/7dfffff5g10/bg41/bg53/bg116/bfff9fdfffdfdg23/9fffdg11/dfbffff",
  "fffffdg11/dfdg21/dg120/dbg16/7g30/bg10/5g11/dg23/7ffffdfdfffbg23/bfffbfffdg13/bfdg11/9",
  "g11/dfdg19/bfdg114/dfffbfdg14/7bffff7fffffffffdfffff9f3bffdf3fffbf7fffff7g14/ddg11/dg1",
  "7/9fffffffff7g25/9fff75g34/7fdg15/7fffff77g112/df9g10/7g11/7ffffb7bfffffdfff9fbfffffdf",
  "ff7fbfffdg31/dfffffffff5g114/ddg29/bff7ff9ffffdbff7fdg27/7ffdg35/dfffffdg202/dg10/dg10",
  "/7ffffff7g10/75dfff7ffffff5g11/7dg27/7dfffffdg136/bffbfffffbfffffffff9g16/bg30/dffffff",
  "fffbfdg27/bbffbg20/3ffff3fffff77ffff7ff7ffffffff77g22/bff7g219/bffbffbbf9g21/bfbffbfff",
  "fff9ddffffddfffffbg38/bffffffdg33/7fffffbg11/3fffff7fffff7fffff7g11/7g146/7bfff77g14/7",
  "ff7g10/7fffffffffbfffbfffffff7f3g29/7fffff77f"]

/-- Packed bitset 57 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask57 : Nat := sunMask% [
  "g116/b9dg46/dg11/bg33/bbg137/7g10/b7g22/7fffff7g35/bfffffffdfffff7g28/7ffffffdg11/7g40",
  "/7dfffff7g10/bg433/dg17/7g41/5g35/7g10/bg23/bfffbg17/bg13/bg33/bg120/bg16/7bg22/3bffff",
  "3fffff7fffff7g85/7dg52/7fffff7g113/dg12/7g11/7ffffb7g22/7g47/7g114/dg47/dg275/dg21/7g1",
  "7/75dfff7ffffff5g11/7dg27/7dg142/bg18/9g16/bg30/dfffffffffbg330/bfffffbbg23/bffffbffff",
  "ff9dfffffdg281/7fffff7g17/7g10/7fffffffffbg11/7f3g38/"]

/-- Packed bitset 58 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask58 : Nat := sunMask% [
  "g116/bddg93/bg12/7g34/7g24/7g29/7g34/7g34/7fffff7g55/7g41/7g40/7g17/bg529/7ffffdfffffb",
  "g45/bg13/9g11/dg21/bg116/dg20/7fffff7g17/3fffff7fffff7fffff7g55/7g83/7ffffff7g112/dg12",
  "/7g17/7g10/9g11/7fffffdg204/dg275/dg21/7ffffff7g10/75ffff7ffffff7g11/7g28/7g143/bg35/b",
  "g40/bg29/bg24/7ffffbg11/7ff7fffffffff7g22/bff7g219/bfffffbbg35/9ffffffdg45/bg58/bg176/",
  "7ffff77g14/7ff7g10/7fffffffffbg11/7f3g29/7ffffffff"]

/-- Packed bitset 59 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask59 : Nat := sunMask% [
  "g116/bddg46/dg46/bfffffbfffffb3g28/bg23/bg35/b3fffff7g28/7g34/7fffff7g55/7g82/7g17/bg4",
  "93/dg35/7g10/bg45/bg13/9g11/dg21/bg116/dfffffdg38/bfffffbg67/7g83/7g119/dg12/7g17/7g22",
  "/7g47/7g114/dg364/7g11/7g11/7g172/bg18/9g16/bg40/bg54/7ffffbg11/7g35/bff7g219/bfffffbb",
  "g35/9dg51/bg58/3fffff7fffff7fffff7g158/7ffff77g17/7g10/7fffffffffbg11/7f3g35/77f"]

/-- Packed bitset 60 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask60 : Nat := sunMask% [
  "g116/bdddg45/dg25/dg26/bffbfff7g28/3ffbg20/bg35/b3g34/7ffffffffbff7ffbg19/7fffff7g35/b",
  "g13/7fffff7g22/7g18/7g40/7g17/bg434/bg47/bg57/bg23/bg35/bg33/bg161/bfffffbfffbg53/dfff",
  "ffffff7g83/7g121/dg10/7g16/b7bfffffdfffffbfffffdfff7fbg35/dfffffffffdg114/dg30/bff7g11",
  "/7fdg27/7g288/7g11/7g11/7g172/bg18/dg16/bg30/dfffffffffbg333/bfffbf9g21/bfbfffffffff9d",
  "dg11/bg45/dg228/7bffff7g17/7g20/bfffbfffffff7fbg38/"]

/-- Packed bitset 61 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask61 : Nat := sunMask% [
  "g117/dddfffdg21/bbg10/dffddg15/bg10/dfddg19/9b9fffbbffbg31/b3ffbff7bfbg31/7g18/bffffbf",
  "ffffbfff9fffdfffffdfdfffffffbfffbfffbfbf5fff9g11/df5fffff7fdfff5g15/dfffffffdg11/bf9ff",
  "fffffdff7ffff7g23/55ffdffddfdfffffff7g11/5g12/dg10/dfdffff5dfffdddfff9dffbffbffbfdg12/",
  "bffbg25/bfffbg38/dg342/dfbg21/bfffffffbfffbfbg11/bfffdg41/dg35/bfffbg17/bg13/bg33/bfbg",
  "135/bbfffffbffbg11/bfbbffffbfffbg38/bg14/dg40/ddffffdg30/dg137/9g10/7g11/7bffff7bfffff",
  "dffdffbfffffdfffffbff9dffffff7g22/dfdffffffffb9g112/9fddff5f5ffffffdg17/bff1ff9ff7f7ff",
  "f3f5g27/7ffdg16/dfff1f7ffffffdfffffdfffffdg44/dg20/dffffffffdfffffdfffffdg115/dg10/dfd",
  "ffffffffbfffffbfffff9ffdffd9ddffbffdg15/ddg21/dfffffddfffffffff99fdfff9f5g14/3bf7fffff",
  "fff19fffffdg10/7ffffff9ffffdffdg20/ddfdfff9ffff99b7ff99g23/bfffffbg12/dg16/9g17/dg12/d",
  "ffffddfff9fbg125/dg29/dddfdfffdfdg11/dfddfffffffffdfddfffffffdddg11/dg115/bffdff9g21/b",
  "fbffdfffffd9d9ffffddg39/dg11/9g219/bffffffff7bf7ff7g17/7g20/bfffbfffffff7fbfffffffff7g",
  "26/7f"]

/-- Packed bitset 62 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask62 : Nat := sunMask% [
  "g117/ddg26/bg14/dg16/bg12/dg142/dg15/bfffffffbfff7g23/7fdfff7g78/dg16/7g11/7g12/dg17/d",
  "g17/bg17/bg71/dg342/dg23/bg11/bg17/dg41/dg372/dfffffdg179/7g17/7g27/9fffffff7g34/9g118",
  "/7g29/5g11/3g29/7g89/dg191/dfffffffdg23/dg27/dg11/bfffff9f5g14/7ff7ffffffff79g16/7ffff",
  "ff9fffffffdg27/9ffffffb7fffdg42/dg16/9g17/dg17/ddfffffbg156/dg23/dg153/dg29/dffffffddf",
  "ffffdg52/dg228/7fffff7g17/7g34/bg36/7f"]

/-- Packed bitset 63 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask63 : Nat := sunMask% [
  "g117/ddg41/dg16/bg33/bbdg119/dg23/bg21/7fffff7fdfff7g35/bfdg47/dfffffffff7g11/7g31/dff",
  "fffdg10/bg46/bg517/bfffbg17/bg47/bg138/bg22/bbffffbg98/dfffffdg179/7g11/7fffff7g28/dff",
  "ffff7g33/bdg148/7g11/7g29/7g247/dg41/dg23/dg171/bg18/dg16/bg40/bg373/ddfffffdg52/dg228",
  "/7fffff7g17/7g34/bg36/7f"]

/-- Packed bitset 64 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask64 : Nat := sunMask% [
  "g117/dfdg41/dg15/bg13/dg26/bffbg32/3ffbg37/7g33/bg23/bfffbfbfffffbg104/7ffdfffffdfffff",
  "ff7g11/7g30/7g17/bg46/bg387/bg47/bg81/bg35/bg33/bg138/bg28/bfffbg53/dg40/dfffffdg168/d",
  "g10/7g12/bffff7bfffffdfffffbfffffdfffffbffbfffffff7g34/dg145/bff7g11/7g29/7g38/dfffffd",
  "g213/dg10/bg11/bffffff9dg22/ddg45/bg16/7bg11/bg16/7g14/dg27/bg35/bg18/dg16/bg40/bg333/",
  "bfffff9g21/bfbfffffffff9d9fffffdg51/dg228/7bffff7g17/7g20/bfffbfffffff7fbfffffffff7g28",
  "/"]

/-- Packed bitset 65 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask65 : Nat := sunMask% [
  "g117/dddg40/ddg15/bg12/ddg62/3ffbg37/7g61/bfbg85/7g23/7g17/7g11/7g48/bg464/bfffbfbg11/",
  "bg418/dfffffdg179/7g12/bffff7bg11/bfffffdffffffffbfffffff7g34/9g145/bff7g11/3g29/7g38/",
  "dfffffdg268/dg45/bf5g14/7ff7g26/7ffffffbfffffffdg27/bffffffb7g33/bg72/bg156/ddfffffdg2",
  "8/ddg143/dg23/bfffffffffdd9ffffddg51/dg231/7ff7g17/7g24/bfffffff7fbg36/7f"]

/-- Packed bitset 66 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask66 : Nat := sunMask% [
  "fb0f2ef33c0g14/30f46ff0836fb880ffbf80ef73a26f3fb46ff1937f708f6ff080ff74cf6fb0a46ffffff",
  "ff8897f31806f98f9af9fc98fd8cdafffffff99c98fffffffbaebbfbff99ffeffefffeffffffb8ffbebaff",
  "8cdfffccdcf98c98g14/9c98fb0faafffffff58ff0fffffff10e80ff0a90f1af81f9ff8afbaaaaf1fac0ff",
  "ffffff0a80ff0f8ff33af0ff0a86ffffffff4ed4f31b88f9ff19f1ff11f5f991fffffff9f911fff919f1f9",
  "11fbff3bf3fb3ff1ff51f7f931f5ff55fff95ffffdd5f3f951fffffffffdbff7fdd5fb1f31f31d91f79d19",
  "fffffff31f9fff199ff39d11fbf919f3ff33f3fb75ff1931f71915ff1f1ff31991fb7f11ffffffff99b9f7",
  "fd55fbcff2ffbef2fd88f0fffffff988f8ff88f0fdfcfff9faf8fffffff9faf1ff89f0fd88f0ffccfffbf9",
  "f0f988f0ffffffffcefcfffffffbffaff3fe22f7fa22fffffff3fe62fffffffbfa27fbfa2af3fa22ffffff",
  "f7fb22f7fa22fffa2ffbfea2f3fa22fffffffffabafffeeef98ff9f9ddfdff8cf9g14/89f9f988f9fbfff9",
  "fbaefbf9fff9ff88f9ffffffffa8fffb8cfdf98ff9ffffffffc8f9fb98fdfb4f0ff55c44ff88f0fffffff9",
  "9888ff0810f18809fdfc4cf3fa36f1fa40f70820fd8f98fffc0ffb0880f32a22ffffffff5890fffffff90f",
  "f0f11cf0f588f0fffffff32affff0af4f3faf3f9f8fafbaafaf1faf0fff8f0f508f0ff2afff308fff9a8f8",
  "ffffffff08f0f358f0fd0f10f73e22fd8f00fffffff11f00ff8810f3af23fdfd5df72a22fffffff71931f5",
  "5e64ff180ff3f880f3fa22ffffffff8990f31911ffff45fffe89fffa03fffffffffa89fffe55ffff01fffa",
  "89fffe2ffffa4ffffa61fffa41fffb8fffffa1fffa03fffffffffa95fffafbg109/90f00fffffff5880fff",
  "fffff54c44ff0ff0fffffffff809fb6a2ff1fa40ff98a8f5080fff080ff30880f9f888ffffffff8890f318",
  "20fdefdcf9bcf8ffac88fffffffdecccfffffff9a889f9f888fbbbbbfdfac8ffa8a8ffbbbbffa88fffaac8",
  "g14/a898fbbcf8f9ff01f99e88fdc81ffffffff908f0ff0f10f98801f9ff08fbaaaaffffffff0828fd080f",
  "ff2a2ffb0880f92f00fffffffff8b0fb1802g109/90f00f55f44f5a944fffffff10900fff910f98921ffff",
  "fff33b22f1fbf0ffffffff4900ff094ff30990f14f00fffffffff998f31900f90f20f1fd35fd98a8g19/18",
  "821f9f838fffffff1fb71f70820f50f22ff6c6ff389f0g14/28b0f71821g109/90f88f11ca0g14/18c0ff2",
  "898f19b9ff9f888ff2af2fffffff708b0f54cc4ff088ff30880f10881ffffffff4890fffffff90f00f11c0",
  "0ffee66fffffff50800fffffff18881f9f8f9ff2a22f3fa66ff88acf50842ff0f0ffffffff10c00fffffff",
  "f1894f31800f90f2ffffffffdc8ag10/82fff183ff9882ff9f82ff32a2ff9ffefff4f6fff0f2fff4cffff0",
  "8aff32a2fffffffff08bffb9aaffb2f6ff33e62f7bbf3fffffff32a62fffaf2f3aaf3fbfb7bfb2a6ff3fb6",
  "2f72f63f72a62ff2a6ff36aeff32b62fffffffffafef3fa7afbafaef9dc8eff8cccfffffffbfeaefffffff",
  "99e8df9fc8dfbaeaef9ffddff8cacfd8c8cff8cfffffffff98ccdffffffffaefeffdcfeg109/94f00f15e0",
  "0g13/1cc08ffcc98f1cf21fbfe2af36e22f1ff4ff74c20ffffffffcc0ff36fa6g14/4cd4f35c02g109/98f",
  "f0f19cf0f588f0fffffff199f9ffb9f1f188fff9f8f8f3aaf2f9fef0f789f0f58cf0ff88fff388f0f188f0",
  "ffffffffccf4f3d8f0ff1f40ff1d01ff8800ffffffff080fff2f18fff801fff888ff2e22ffff40ffffffff",
  "08a0ff280fff8880ff0812ffffffff089fff1800"]

/-- Packed bitset 67 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask67 : Nat := sunMask% [
  "fb0f26f33c0g14/30f06ff0836f38807fbf80ef33a26f3fb46ff1937f708f6ff080ff74cf6f30a06ffffff",
  "ff0897f31806f98f9af9fc98fd8c9afffffff99c98fffffffbaebbf9ff99ffeffefffeffffffb8ffbebaff",
  "8c9fffccdcf98c98g13/b9c98f90fa2fffffff58ff0fffffff10a80ff0a90f1af81f9ff8afbaaaaf1fac0f",
  "fffffff0a80ff0f8ff33af0ff0a82ffffffff4ed4f31b80f9ff11f1ff11f5f911fffffff1f911fff911f1f",
  "911fbff3bf3fb3ff1ff51f7f931f5ff55fff91ffffdd5f3f911fffffffff9bff7fd55fb1f31f31d11f7991",
  "1fffffff31f1fff191ff39911fbf919f3fb33f3fb71ff1931f71911ff1f1ff31991f33f11ffffffff99b9f",
  "7fd55f98ff2fbbef2fd88f0fffffff988f0ff88f0fdfcfff9faf8fffffff9faf1ff89f0fd88f0ffccfffbf",
  "9f0f988f0ffffffffcef4fffffffbff2ff3fe22f7fa22fffffff3fa22fffffff3fa23fbfa2af3fa22fffff",
  "ff7fb22f7fa22fffa2ff3faa2f3fa22fffffffffab2fffeeef98ff9f99df9ff88f9g14/89f9f988f9f9fff",
  "9fbaafbf9fff9ff88f9ffffffffa8fffb88f9f98ff9ffffffff88f9fb98f9f90f0ff55c44ff88f0fffffff",
  "99888ff0810f18801fdfc4cf3fa32f1fa40f70820fd8f98fff80ff30880f32a22ffffffff1890fffffff90",
  "ff0f11cf0f588f0fffffff32affff0af0f3faf3f9f8fafbaafaf1faf0fff8f0f508f0ff2afff308fff9a8f",
  "8ffffffff08f0f318f0f90f10f33e22f58f00fffffff11f00ff0810f3af23fdfd5df32a22fffffff71931f",
  "55e64ff180ff3f880f3fa22ffffffff0990f31911ffff45fffe89fffa03fffffffffa89fffe55ffff01fff",
  "a89fffa2ffffa4ffffa21fffa01fffb8fffffa1fffa03fffffffffa91fffaf3g109/90f00fffffff5880ff",
  "ffffff54c44ff0ff0fffffffff809f32a2ff1fa40ff98a8f5080fff080ff30880f9f888ffffffff0890f31",
  "820fdefdcf9bcf8ffa888fffffffdecccfffffff9a889f9f888fbbbbbf9fac8ffa8a8ffbbbbffa88fffaa8",
  "8g14/a898fbb8f8f9ff01f99e88fd881ffffffff908f0ff0f10f98801f9ff08fbaaaaffffffff0820fd080",
  "fff2a2ffb0880f92f00fffffffff8b0fb1802g109/90f00f55f44f5a900fffffff10900fff910f18921fff",
  "ffff33b22f1fbf0ffffffff0900ff090ff30990f10f00fffffffff998f31900f90f20f1fd31fd98a8g19/1",
  "8821f9f838fffffff1fb71f70820f50f22ff6c6ff309f0g14/28b0f31821g109/90f80f11ca0g14/1880ff",
  "2890f19b9ff9f888ff2af2fffffff708b0f54cc4ff088ff30880f10881ffffffff0890fffffff90f00f11c",
  "00ffee66fffffff10800fffffff18801f9f8f9ff2a22f3fa62ff88a8f50802ff0f0ffffffff10800ffffff",
  "ff1890f31800f90f2ffffffffd88ag10/82fff183ff1882ff9f82ff32a2ff9ffefff4f6fff0f2fff4cffff",
  "08aff32a2fffffffff08bffb9aaffb2f6ff33e62f7bb73fffffff32a62fffaf2f3aaf3fbfb7bf32a6ff3fb",
  "62f72f63f72a62ff2a6ff32aeff32b62fffffffffafaf3fa72fbafaef99c8eff8c8cfffffffbfeaeffffff",
  "f99e8df9fc8dfbaeaef9ffddff8cacfd8c8cff8cfffffffff98c8dffffffffaebefb9cfeg109/94f00f15e",
  "00g13/14c00ffcc98f1cf21fbfe2af36e22f1ff4ff74c20ffffffff4c0ff36fa2g14/4cd4f35c02g109/98",
  "ff0f19cf0f588f0fffffff199f1ffb9f1f188fff9f8f8f3aaf2f1faf0f789f0f588f0ff88fff388f0f188f",
  "0ffffffffccf4f398f0ff1f00ff1d01ff8800ffffffff080fff2f10fff801fff808ff2a22ffff40fffffff",
  "f0820ff280fff0880ff0812ffffffff089fff1800"]

/-- Packed bitset 68 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask68 : Nat := sunMask% [
  "ffff7fffbg25/7fffeg13/6fffff6fffbg13/7fffffffffbf6g17/effbfffffbffffffag10/bbg10/beg35",
  "/efffffeffffbbg35/eg10/bafefff6ffffbefffffffeffbabeffffbg11/bffffefffff3fffff3g11/6fff",
  "ff7feffdff7ffbfffffdg11/bff7fffff7ffbg11/3fb7g35/7g23/7g11/7g16/dffffff7ffffdffffff7g2",
  "3/7g11/7g16/d7ffbg23/bf9fffffdg11/bg11/bg11/bfffffffffbfffffbfdg30/efffffeffffffff7ff7",
  "g23/effffffff7g20/efffff6g17/eg117/ddefff8g10/9ffefffdg12/deffbfbfffdffeffffffffdg11/b",
  "8feg32/13dfff5dg10/33fffff5ffff3g11/bbbfffffbg11/bfffffbfffffffff9bdg16/7bg114/7g23/ef",
  "ffff7fffff7ffffbffffff6ffffb7g23/efffff6g128/bff7ffffffff7ff7ffffffff77f7g20/b7f6ff7fb",
  "ffffbg11/ebffffffeffbffefffffffffbg10/dfffff9bdffffbg12/deg16/dfffbfbfffffbffffbg11/eb",
  "ffffbg17/affffffdfff9ff7ffb9feffdcf7ffffffff90dffff6f7fffefffffffefffffeg14/dffffffef7",
  "ffb8feffd3feg15/5d7g110/9ff7ffddfeff5ff7ffffffff19d7fffffffffef7ffffffff7ff7ff5g20/7ff",
  "3ag25/7ffbff7ffbffffff9feg20/3fffffffdfffffffff7fb7fff1g13/7ff39g17/7g118/dffffff5g28/",
  "7g24/dffff5ffffffdffff75ffffd7g11/7g13/7ff79dffffff6fffffffffbb6g16/bffffbb6ff7fb7fff9",
  "ffff7fbg16/ddeg15/ddefffff7fffffffffcg13/7fff5f7fffef7ffffffff77f7g21/dfffff4fffff7f7f",
  "ffffffff6g17/bg17/2g24/bg17/bffffebg10/7g18/bg12/efffdfeg29/effffffffdg11/dg18/ddeffff",
  "fffffefffffdg112/bff7fffdg16/1ddg22/7f7g26/37g17/7fffff5d7g116/1fdfff5g11/199fffffdfff",
  "feg10/3bbfffffffff79ffff5fffffffbfffffffffbg18/ddffffff7fff3fffffef7fffffffffebffff6f7",
  "g15/6f7fffff7g15/ef7fffffffff3f7fffffffff2fffff7f7f"]

/-- Packed bitset 69 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask69 : Nat := sunMask% [
  "g52/7g23/7g11/7g236/dff7g23/7g22/b7g35/7g23/7g35/7g11/7g23/7g11/7g16/d7ffbg194/7g135/d",
  "fffffdg17/dg22/dg11/dg54/dg17/dg42/bg180/7g11/7g164/bff7g47/7g22/bg33/dg25/dg23/bg23/b",
  "g29/dg219/bg11/7g35/7fffff7g23/bg107/3g248/7g47/7ff7g11/7g18/dg17/ddffffff7fffffffffdg",
  "17/dfffffff7ffffffff7ff7g141/7g35/dg40/dg11/dg18/dg17/dg112/bff7g22/dg24/7g52/d7g158/7",
  "g12/dffff7g148/"]

/-- Packed bitset 70 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask70 : Nat := sunMask% [
  "ffffffffbg25/7g17/6fffffffffbg23/bg19/effbfffffbffffffag23/eg46/bg131/dff7ffbg20/7ffff",
  "f7g17/7g35/7g35/7g23/7g11/7g35/7g16/d7ffbg55/bg274/ddefffag13/efffdg18/bg27/bg35/53dg1",
  "5/73fffff5g24/bg27/bbdg16/7g343/7fffffffff7f7g20/b7f6ffffbg24/effbffefffffffffbg10/dff",
  "fffdbdg41/bg10/bg35/bffffffdfff9ff7ffb9fefffdf7fffffffff9fffff7f7g32/dg17/d3g17/5d7g11",
  "0/bffffffdg17/9g52/bg35/bg49/bg21/3g248/7ff79dg16/bg23/bb6ff7fbffff9g23/dfeg15/ddeffff",
  "f7fffffffffcg17/dfffffeg10/7ff7g45/eg127/efffdfeg38/dg11/dg18/dfefffffffffefffffdg112/",
  "bff7g20/7g26/7g52/dg117/3fdfff7g11/79g22/3bbg10/9ffff5g17/bg30/3fffffff7g15/6f7g15/6f7",
  "g35/7fffffffff6fffff7fff"]

/-- Packed bitset 71 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask71 : Nat := sunMask% [
  "ffff7g47/7fffff7fffbg23/bf7g20/bg12/bg70/bbg157/7g20/3ff7g100/dg59/dfffbg55/bg21/bffff",
  "fffdg352/bdg15/7ffffff5g17/bbfffffbg27/bbdg394/7g11/bg35/bg121/7g11/7g15/7f7g51/3g18/d",
  "7g110/bffffffdffff7g11/7g23/7g29/3bg31/7fffffffffdg43/7fff5g17/dg17/7g118/dffffff5g28/",
  "7g29/5g17/d7g11/7g13/7fffbg19/7g16/bffffbb7ff7fb7fff9g23/dg18/dg16/dg65/dg149/dg40/dg1",
  "1/dg18/dg130/bff7fffdg16/7g24/7f7g26/37g17/7ffffffdg119/dg15/7g23/3bbg10/bffff5g17/bg1",
  "9/dg18/7g17/7g23/7g27/bf7fffffffffbfffffff7f"]

/-- Packed bitset 72 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask72 : Nat := sunMask% [
  "ffff7g29/7g17/7fffff7g29/7g20/bg83/bg158/7g20/7ff7g164/bg77/bg366/dg17/dg52/bg134/7g35",
  "/7g11/7fffff7g158/bff7ffffffff7ff7g11/7g23/7ff7g29/bg134/7g11/7g15/7f7g71/7g110/bg11/7",
  "g35/7g29/3g32/7g53/7g158/dg65/dg17/dg26/7g47/7ff7ff7g27/dg35/dg17/dg41/dfffffdg149/dg4",
  "0/dg11/dg18/dg130/bff7g47/7g26/3g185/7g62/7g11/7g17/7g17/7fffff7g29/7g17/7f"]

/-- Packed bitset 73 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask73 : Nat := sunMask% [
  "ffff7fff3dg16/1fdfffdf7fff9f7ffff9fffffb7ffffbffff9g23/5fdfffffffff9dffffb9fff9fffff9f",
  "ddffd9fdffffffff99g10/bbffffbffdg33/dfdg134/dfffffbg17/9g11/dfffffbfffff7fffff1fffff7f",
  "dfffdg31/dfff7g49/dg17/dg35/dfffffdfffbffffffbffffd9g10/99fffffdg10/9fbfffffffff9fbfff",
  "f9g22/dddg10/dg334/dfffff13dg15/33fffff5ffffbfffff9f9fffbbbfff1fbg21/75ffffdfdg15/3dbg",
  "371/dg17/dg23/dg11/dg117/bff5ffb9fdffddf5ffffffff9ffffff7f7ffddf5fffff5ffbbg11/1dfffdf",
  "fdg14/d7g12/dfffbdd7g110/bff5ff7dfdff7g23/b9f7ffffffff3fb7ff3fbg21/7g19/9dff3fb7ffbfff",
  "ff3fdffff9g22/7fffffbf9g11/bfff71dg15/7dg17/bdffff99g111/dffdff55g17/dfdfff7fdff7fffff",
  "dffdg14/7fffffdffdg14/d7fdfffffffff5fdffffffff9ff5ff51ddg15/3f7ffffffff19fdff9f9ffff3b",
  "7ff3fbffff9dfffdffdg14/ddddfffffffff19dff3997ff9g11/dg18/dffff99ffffbfbfffbbbg10/dg17/",
  "dg17/99fffbfbg117/bffffff9fdffffffffbg17/9fddffffffff9g11/dffdg14/ddddfffffffffbfffffd",
  "dg111/bff7ff15fdg14/1dfffffdfdfffdf7ffbff7ff37f7ff3g42/5ffff3ddg111/bfffff19dfff5g11/1",
  "9g10/1bffffdfdfffbbbfffffffff79dfffdg17/dg12/ddfffbd9g10/3fffffbf7g15/7f7g15/7f7g33/7f",
  "7fffffffff3bffffbb7f"]

/-- Packed bitset 74 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask74 : Nat := sunMask% [
  "ffff7g35/7g11/7fffffffffbg41/bffffbfffffbffffffbg202/dfffffbg17/bg23/7fffffdg43/dg107/",
  "dfffffffffbg12/9g10/b9fffffdg24/bffff9g24/dg351/9g17/33fffffdg16/bbg28/7g24/dg414/dg11",
  "/dg117/bff7ffbfffffddf7ffffffff9ffffff7f7g27/9ffffdg17/d7g17/df7g110/bffdg44/bg59/bfff",
  "ffbffffff9g42/bffff1g16/7g19/dffffbg112/dffdg23/dfff7fdg32/dg17/d7g11/7g13/7ff7g18/bg2",
  "3/bb7ff7fbffff9g23/ddg10/bbffffbg35/dg66/dg123/bffffff9g40/dg11/dg17/ddg11/bfffffdg112",
  "/bff7g20/9dfffffdfdg15/7f7ff7g42/7fffffdg118/3g17/1g23/bfbfffffffff79ffffdg17/dg38/7g1",
  "5/7f7g15/7f7g35/7fffffffff3bffffbfff"]

/-- Packed bitset 75 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask75 : Nat := sunMask% [
  "g26/bg11/bf7g11/7fffffffffbg35/bg10/9fffff9ffdffddg23/bg41/dfdg340/dg21/ddg10/bg29/9ff",
  "ffffdg22/dg12/dg358/b7fffffdg16/bbffffbg24/5ffffdg17/bdg426/dg117/bfffffbfffffddf7ffff",
  "ffffbffffff7f7g14/bbg11/3ffffdg17/d7g16/bg116/dfffffdg88/bfffffffffbfffff3g49/bffff1g3",
  "6/dffff9g112/dffdff7g24/7fdg26/7fffffdffdg15/7g11/7g118/9g11/dg24/9g10/bbg11/dg17/dg17",
  "/d9fffbg119/bffffffdg40/dg11/dffdg27/bg157/7fffffffff7f7g45/7g118/bfffff3g17/3g23/bg11",
  "/7dffffdg17/dg12/ddfffbdg19/7g17/7g17/7g35/7g10/bffffffff"]

/-- Packed bitset 76 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask76 : Nat := sunMask% [
  "ffffffff3g29/bg23/bg23/7g11/bfffffbffff9fffffffdfffddg10/bbg10/bbg178/dg23/bg11/dg17/d",
  "fffffffdfffdg85/dg17/dg35/dfffffdg10/bffffddg10/bbg16/9g41/ddg11/dg342/dg35/bg11/bg29/",
  "dg17/bg371/dg17/dg35/dg117/bg11/ddf7ffffffffbffffffff7ffdffffffff7ffbg12/9ffffdg17/dg1",
  "9/dg148/9g78/dg35/dg16/5dg16/dg18/dffffddg118/5g23/7g53/7g11/5g10/dffffff9g17/bf7g26/7",
  "fbffff9ffffdg17/ddg11/9fffff9b7ff9g11/dg23/9dffffbfbg16/dg17/dg17/9dfffffbg124/dg28/dg",
  "11/dg11/dg17/ddg137/dg29/df7fffff7fff7f7g45/7fffffddg135/7g11/5fffffdfdg15/7ddfffdg17/",
  "dg12/ddffffddg18/7g17/7g53/7g17/7f"]

/-- Packed bitset 77 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask77 : Nat := sunMask% [
  "ffffffffbg29/bf7g11/7fffffffffbg46/bg12/bg10/bg11/bbg178/dg23/bg11/dg179/bg23/bg19/bg1",
  "1/bg29/dg352/bdg22/7g17/bbfffffbg29/dg17/bg371/dg41/dg129/bg11/ddf7ffffffffbffffff7f7f",
  "fdffffffff7g15/9ffffdg17/d7g18/dg118/dg29/9g78/dffffdg30/dg16/5g17/dg136/dffffff5g28/7",
  "g23/7fffffdg17/d7g11/7g17/bg19/7g16/bffffbb7ff7fbffff9g23/ddg10/bffffff9g40/dffffffbff",
  "fbbbg28/dg17/bffffffbg124/9g40/dg11/dg17/ddg11/bg125/dg31/7fffff7fff7f7g45/7ffffffdg13",
  "5/3g11/1bg10/bbbfffffffff79ffffdg17/dg19/dg18/7g17/7g53/7g17/7f"]

/-- Packed bitset 78 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask78 : Nat := sunMask% [
  "ffbfbg21/7f7fffbff7ffff3ffffbfffffb37fffbffffbff7fffff7ffbfffff7ff7ff7ff7g11/7fffbbg10",
  "/dbdfdfdfffffffffbbfbbffffffffbfbbg23/bffffbbg11/dg21/dbffbbffbg32/bfb3ffffbbfffffff7f",
  "bf3g19/77fffff7ff7g11/7fffffffdffffffff3ffff9f7fffffffbff33fffbfbf5ffbffffffff3fb3ffff",
  "ff3fffdfbf5ff7g12/7fffdf7g10/bg12/dff7g28/7dff7fffffdf7fff7f7ffffffdffdf7fff5ffffffff5",
  "fffff7ff7g19/bfffbffbffffff9fffffffffbbffbffbg24/bfbfffdfffffbfbg13/dddg352/9dfdg20/3b",
  "fffffffbfffbfbffbbfbfffffffffdf1ffffffffbg12/dfdffffffff3ff3fff9fffdfffdff7f77ffff75g1",
  "6/77f7ff77g20/dff5ffff75fffffff7fff5fffff7g15/dg219/dfffdfffffff7g31/dfdfffffff5fff7ff",
  "ddfdffffffffdg10/dfdfdg15/dg111/dfffdfffffffdfd7ffffffffbfff3ffbf73fdff77ffff3bfbfbbbf",
  "fffffff9ffffdfb3fffffbffffffffdfff7g15/9g115/dff5ffffffdg19/3ffdff7ffffffff3ffffffff3f",
  "ffffffffdf1ffdfffff7ff5ff5ff5g11/bfffdfffffffdfffdf5fffdfdg27/dg13/7f75dfff7fff7ffffff",
  "ffdffdg14/7ff7g115/dffffffdff7g17/7fffffff5dg22/7fdfff5fdf5ffdg10/dfdf5g19/dbfffffbf3g",
  "14/7ff7g16/bffffbb3ff7ffffff9ffffdg17/ddg11/bfbffffb3ff9bg10/dg18/bbg11/dfffbbbg22/dff",
  "fffdg17/bffffffbg148/dffffffffdfffffffdg11/dg18/dffdg131/bffdffdg16/3bffffbbffff3bffff",
  "3bff7f7bg20/dfbg21/7ffffffdg111/dfffdfffdf5fffdf5fffffffbbffbffbbfbf5bffffffdfdfbfbfbf",
  "ffffff79df1f5fff1ff9g10/dddf5g11/7fffdg12/77ffff77g16/7bg17/3g15/bf3g34/7f"]

/-- Packed bitset 79 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask79 : Nat := sunMask% [
  "g28/7ffffff7ffff7ffffbfffffb7ffffbffffbff7g35/7fffbg31/bffffffffbg26/bfffffbg74/bff3g1",
  "5/bfbg20/7g20/7g34/7ffffffffdg14/7ffffffbfffdfbfdg81/7g11/7g83/bg27/bfbfffdfffffffbg36",
  "8/bdg22/7g17/bbg11/dg34/7ff7g343/7g31/dfffffffff5ffffffddg165/dff7g17/77fdff77ffff7g20",
  "/dg37/dg118/5g29/dff7g17/bg11/bffffffff7g20/bfffdg13/7g33/dg16/5dg16/dg20/7g122/dff7g2",
  "5/7g23/7fffffdg48/bg16/7ff7g16/bffffbb7ff7ffffff9ffffdg30/bffffffbg51/bbbg28/dg17/bfff",
  "fffbg165/dg11/dg156/dg20/bg10/7fffffffff7f7bg44/7ffffffdg119/df7fffff7g11/bfffffff5bff",
  "ffffdfffbfbfbfffffff7fdf7fdfffbg29/7fffdg13/7ffff77g16/7g18/3g17/bg34/7f"]

/-- Packed bitset 80 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask80 : Nat := sunMask% [
  "ffbg42/bg11/bffffbg42/bg11/dg28/bg70/bbffbg32/bffbfffffbg31/7g29/dg23/bfffbfffffffdg21",
  "/bfffdfffdg78/dg16/7g24/dg28/bfffbffbg17/bffbg29/bg381/dg35/bg17/dg41/bg371/dg17/dg41/",
  "dg123/dff7g17/7ffdffffffff7ffbg12/9ffffdg37/9g118/5g29/dg11/3g29/7g36/dg35/dg16/5dg261",
  "/dbfffffbg16/7ff7g16/bfffffffff7ffffff9ffffdg30/bffffffb7ff9bg10/dg31/dg34/dg24/bg165/",
  "dg11/dg153/bffdg32/bffff7bff7f7g45/7ffffffdg139/bfffffff5fffffffdg15/7fdfffdg37/dg18/7",
  "g17/7g71/7f"]

/-- Packed bitset 81 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask81 : Nat := sunMask% [
  "g45/bg16/bg42/bg40/bffbg41/dg62/bffbg37/7g38/7g17/7ffffbfbg23/bfffffbg79/7dg16/7g11/7g",
  "12/dg35/bg50/bg413/bfffbfbg17/9g39/9g339/7g31/dfdg14/dffdg39/dg123/dfd7g12/bffbf7bfdff",
  "ffffff7bg14/9ffffdff7g34/9g118/5g26/bffdg11/3g29/7ffdg35/dfffffdg65/dg170/dg79/7g14/7f",
  "f7g26/7ffffffdffffdg38/7g33/bg47/dg24/bg157/dfffffffdg11/dg156/dffdg16/7ffffffbg16/7g4",
  "5/7ffffffdg136/bffbffbbfbffbg85/7g17/7g34/bg36/7f"]

/-- Packed bitset 82 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask82 : Nat := sunMask% [
  "g28/7g23/7fffffffffbg11/bg71/bg31/bg96/7g19/7g38/3ffffff7g10/3g30/7g23/7g16/bg15/7g28/",
  "7dff7g13/7ffffffdffff7fff7ffffffff5g52/bg414/9g23/7g17/bg23/bg23/3g346/7g45/7ffdg11/dg",
  "157/7g17/77fffff7ffff7g177/5g26/7ffdff7g17/7g20/7ff7g35/7g47/7f7fffff7fff7g155/7g59/7f",
  "fdg43/7g14/7ff7g26/7g11/dg89/bbg23/dfffffdg173/dg16/dg11/dg156/dg19/3g21/7f7g21/dfbg21",
  "/7g128/7g13/bbg10/7bg10/bg11/7g12/bg43/77ffff77g16/7g36/7g34/7f"]

/-- Packed bitset 83 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask83 : Nat := sunMask% [
  "g10/7g24/7ffffbg10/b7fffff7ffffbf7fffff7ffffbg24/7fffbg30/bbg10/bg24/bfffffbg13/bfffbg",
  "17/bg28/bbfffff7ffffb3ffffbffbfbfbfffbf3g20/7ff3ff7ff7ffffffff7ff7g19/5fff7g10/3ffffff",
  "ffdfbbfffff3ffbfb7ffffff3fffdfbg19/bfff3g10/bffffff7ffffffff5df5ffdg23/dffdfffdfffffff",
  "7fffff7ff5df7fffff5ffffffff5ff7ff7ff7g15/df5g11/7fffff7fffffffff9fbfffff7fdfdfffffbg11",
  "/bf3fff9f3fffff3fffffffbfff3fdfdf7g185/bg29/dg11/bfffbg119/dfdfddffdg14/7ff7fffbg11/bf",
  "ffffbg29/dfdffffffff7ff7g14/7ff7ffff77g16/77f7fff7ffff7fffff77g11/7fffff7g11/7fffff7g2",
  "8/bdg16/b9fffff7ffff31fffbbfffff7ffffb7ffffff1g16/b7fffff3g11/7g127/5g18/7ff7g14/7ffff",
  "5fff7ffddfdffffffffddg11/dfdg17/7g118/bfffff7g10/9f3ffff77fffd75ffff3g22/9ffffffbfffff",
  "bffffff3g10/bffff97g117/5g20/1ffffffffddf5g17/3fffffffffdf9ffffffff7g20/bfffdf1g10/75f",
  "ffffdg23/dffff7ffffffff7ff77fffff5g35/7fffff7g119/5g15/9f1fffffff7fbfffffbfffffbfbffff",
  "fff7f9fff5fff5fffdfff7fff7f9fdf1g11/7g14/7f77g15/d75g20/7f77f7ff77ffddfdfdg17/ddffdg11",
  "/7fffdfdg14/dfbg10/dbfffffffffd9bffffffffbfbg22/ddffffdg19/bffffbg124/dffdg23/dg13/dg1",
  "1/dfffdg14/dffdg134/dfbdg15/d7ffffffff7ff37fffffffb7f77ffff7g15/ddbff37g17/7ffffffdf7g",
  "117/df5fffff5fffffffff9f9fffffff5f9fffffdfffbfbf3fdfff3f7f9f1fdfff9fffdg25/7fffdfdg10/",
  "75ffff75g16/7ffffb7g12/3ffff7g10/bf1g17/7g16/73"]

/-- Packed bitset 84 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask84 : Nat := sunMask% [
  "g35/7g16/7fffff7g12/7g29/7g46/bg24/bg19/bg143/7g14/3g11/bffffffffbg69/7g77/7g17/7g29/b",
  "g35/bg13/bfffbg362/dg101/7ff7ffff77g16/77f7fff7g10/7g12/7fffff7g11/7fffff7g28/bg17/bbf",
  "ffff7ffff33g10/7fffff7ffffff3g17/7fffff7g11/7g127/7g18/7ff7g19/7g176/7g17/77ffff77g64/",
  "7g117/7g20/3g11/7g17/bg20/7g26/3g58/7ffffff7g35/7g151/7g23/7fffff5fff7fffffff7fff7fdff",
  "f7g11/7g16/7g17/7g23/7ff7ff7fffdg23/dg35/dfbg11/bg11/bffffffffbg30/dg149/dg40/dg11/dg1",
  "8/dg139/bg38/bff7g26/3g27/7g119/7fffff7g11/bg25/dfffbfffffffdg33/7g16/77fffff7g16/7g23",
  "/7g47/77"]

/-- Packed bitset 85 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask85 : Nat := sunMask% [
  "g35/7g15/b7g18/7g29/7fffbg30/bbg10/bg24/bfffffbg13/bg50/bbfffff7ffffb7ffffbg10/bfbg20/",
  "7ff3ff7ff7ffffffff7ff7g34/3ffffffffdffbfffffbffbfb7g126/7g17/7g47/bg27/bfffffffbfffffb",
  "fffffffbfffbfffdg353/dffffdg17/7g18/bfffffbg29/dg13/7g124/bg17/bbfffff7ffff33fffbbffff",
  "f7ffffbfffffff3g17/7fffff7g11/7g127/7g36/7ffff5ffffffdg24/dg138/bfffff7g17/77ffff77fff",
  "fbg35/bffffff7g15/dg118/5g20/3ffffffffdff7g17/bfffffffffdfbffffffff7g20/bfffdg103/7g12",
  "5/7g25/7g23/7fffff5fff7fffffff7fff7fdfff7g11/7g14/7f7g17/7g21/7f7ff7ffffffdg23/dg18/dg",
  "16/dfbg11/bg20/bfbg22/dfffffdg24/bg124/dg40/dg11/dg18/dg137/dg31/7fffffffff7f7g27/7g17",
  "/7ffffffdg119/df7fffff7g11/bfffffff5g23/7fff3fdfffbg29/7fffdg12/77ffff77g16/7g36/3g34/",
  "7f"]

/-- Packed bitset 86 in the quad geo3r09pos y certificate. -/
noncomputable def certificateQuadGeo3R09PosYMask86 : Nat := sunMask% [
  "g35/7g16/7g18/7g76/bg95/bg11/b7ffffbg12/7g23/7g17/7g23/7g10/3g11/bg18/7g29/7g10/bg15/7",
  "g29/dg14/7ffffffff5ff7fffff7ffffffff7fffff7ff7g463/dg18/7g65/7ff7g14/7ff7ffff77g16/77f",
  "7fff7g23/7fffff7g11/7fffff7g28/bg17/bg11/bfffffbg182/7g41/5fff7ffdg11/dg157/7g17/77fff",
  "f77ffff7g42/7g134/5g20/7ffffffffdff7g17/7g20/7g38/7g47/7fffff7g35/7g143/7fffffff7g23/7",
  "fffff5fff7g17/7g28/7g17/7g26/7ffffffdffffdg18/dg70/bg24/dfffffdg190/dg11/dg18/dg137/dg",
  "19/7g11/3g11/7g21/dg23/7g128/7g25/7g15/7fffffff7g39/7g16/77ffff77g16/7g36/7g36/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R09PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R09PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R09PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R09PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R09PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R09PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R09PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R09PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R09PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R09PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R09PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R09PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R09PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R09PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R09PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R09PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R09PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R09PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R09PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R09PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R09PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R09PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R09PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R09PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R09PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R09PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R09PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R09PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R09PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R09PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R09PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R09PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R09PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R09PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R09PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R09PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R09PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R09PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R09PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R09PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R09PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R09PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R09PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R09PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R09PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R09PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R09PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R09PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R09PosYMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R09PosYMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R09PosYMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R09PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R09PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R09PosYMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R09PosYMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R09PosYMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R09PosYMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R09PosYMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R09PosYMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R09PosYMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R09PosYMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R09PosYMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R09PosYMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R09PosYMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R09PosYMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R09PosYMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R09PosYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R09PosYMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R09PosYMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R09PosYMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R09PosYMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R09PosYMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R09PosYMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R09PosYMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R09PosYMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R09PosYMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R09PosYMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R09PosYMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R09PosYMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R09PosYMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R09PosYMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R09PosYMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R09PosYMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R09PosYMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R09PosYMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R09PosYMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R09PosYMask86
private noncomputable def m84 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [36308, 16, 84740, 203122, 31656, 28292, 25358, 58974, 47096, 49, 51563, 59012, 123713, 154027,
    116, 28436, 47602, 31688, 118671, 51440, 236047, 95485, 91129, 28322, 70140, 76747, 20274,
    202, 740, 48032, 29095, 20388, 95819, 79591, 59491, 244401, 49801, 263660, 35541, 150850,
    175160, 39430, 222355, 100237, 293034, 168701, 28568, 36429, 82869, 85225, 85177, 130985,
    118556, 52024, 36632, 102626, 70785, 70806, 212497, 21050, 311454, 59744, 52492, 52348, 48569,
    71187, 21653, 151176, 71672, 82427, 211202, 33257, 10014, 33323, 91511, 59809, 39747, 222635,
    163220, 80436, 103117, 104533, 175190, 118184, 52597, 59965, 178981, 102739, 82987, 123853,
    135322, 1098, 247960, 138215, 237030, 1561, 9224, 21122, 102412, 222675, 110060, 224118,
    47435, 48464, 237055, 102731, 232075, 1463, 9179, 47355, 52946, 151995, 77466, 79875, 261583,
    284792, 11768, 29581, 122522, 241349, 10617, 204760, 146953, 1508, 46190, 27700, 21901,
    242138, 33352, 230457, 83545, 61356, 122506, 48119, 28984, 231466, 260671, 53537, 261504,
    10505, 1857, 169295, 229540, 80307, 137805, 232054, 146905, 47761, 53077, 41645, 54570,
    228340, 166704, 10229, 175305, 71487, 116498, 245439, 156964, 147591, 268766, 97362, 49022,
    191411, 224859, 224894, 80013, 151710, 296865, 87045, 175753, 37706, 40356, 41040, 41066,
    22058, 307570, 97642, 87096, 111211, 87145, 163786, 169187, 41825, 96918, 112051, 26173,
    23114, 184548, 249619, 10202, 35969, 184075, 47381, 11306, 123987, 72781, 86573, 37564,
    123200, 236138, 147094, 191382, 163944, 78192, 120567, 223417, 235581, 259665, 158692, 156705,
    263813, 86645, 175579, 62748, 72257, 147319, 182231, 22857, 111981, 121656, 55464, 51050,
    12784, 239940, 63579, 14018, 29401, 146667, 285183, 37204, 55804, 30328, 41327, 120547,
    184591, 87229, 131824, 163906, 184018, 83688, 40687, 30503, 246116, 87297, 261609, 13920,
    107888, 217197, 36015, 51227, 156981, 131947, 40840, 242186, 152363, 152375, 152397, 96667,
    21603, 229449, 22793, 97539, 174954, 63543, 276795, 51065, 71617, 105461, 3016, 257197,
    261161, 179600, 66495, 122730, 174305, 278430, 43086, 293286, 6367, 271253, 235819, 298151,
    230563, 264277, 261291, 313547, 249015, 324625, 293350, 222949, 250546, 148523, 126049, 43476,
    177152, 177181, 264352, 50452, 206465, 66890, 15985, 140357, 317202, 166342, 220484, 285540,
    264457, 271352, 120952, 113432, 287859, 84444, 261307, 250840, 264512, 226392, 263305, 126344,
    133820, 6997, 122809, 293376, 126411, 293401, 266129, 321421, 247079, 293452, 211512, 177390,
    279143, 318967, 187281, 308228, 161569, 126783, 286177, 233950, 118439, 153406, 287242,
    264544, 270219, 157215, 89819, 285655, 36063, 235871, 84575, 134390, 44314, 78767, 34792,
    161651, 220914, 74042, 243226, 220948, 264697, 220985, 296338, 267511, 264704, 179849, 188758,
    187789, 264777, 262597, 264810, 49271, 161809, 253032, 46708, 264844, 84652, 264873, 76559,
    7907, 7989, 57980, 270504, 236865, 119576, 129292, 267672, 271863, 217848, 58061, 257540,
    278815, 8026, 138122, 8077, 227270, 141141, 178089, 234374, 323211, 173326, 264889, 300375,
    310333, 99188, 127399, 18490, 192416, 211745, 39078, 264924, 264928, 318385, 245856, 183351,
    108491, 196213, 107207, 178571, 258791, 247789, 171611, 127895, 270936, 174677, 247822,
    174698, 171618, 108519, 285838, 253230, 19699, 107295, 293900, 293909, 315209, 263103, 107313,
    293932, 314184, 115619, 289796, 48287, 33160, 58762, 74474, 79119, 162987, 102535, 135279,
    295140]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat := [196316,19984,128179,184836]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 35, 69919, 58939, 74552, 20109, 73, 25368, 69989, 27264, 27280, 115810, 69968, 224034,
    212484, 70346, 192629, 157540, 8841, 145198, 8163, 240058, 8508, 85149, 288617, 109813, 20708,
    51838, 51937, 69932, 118951, 8390, 31740, 36348, 51980, 109777, 231896, 145150, 137776, 79669,
    28501, 28471, 79237, 8553, 470, 82777, 52426, 52315, 77835, 138200, 9990, 231939, 35171,
    92392, 141262, 102897, 52625, 92441, 1393, 52710, 76122, 118980, 29210, 116850, 282840,
    259572, 224784, 199099, 257292, 52788, 28683, 151093, 21118, 28730, 33234, 46206, 85523,
    110384, 151188, 151212, 70708, 21285, 235722, 11001, 244590, 50036, 259544, 79707, 110877,
    313911, 53443, 71348, 74776, 1831, 110777, 186001, 48815, 168486, 78074, 76285, 55095, 166579,
    47493, 55305, 117241, 249197, 232248, 87034, 54052, 4049, 194427, 138696, 63347, 96630, 63396,
    236167, 180977, 4354, 12814, 232323, 199403, 41820, 252536, 175612, 46517, 281877, 286510,
    172974, 113062, 265430, 294022, 302388, 140216, 265141, 318593, 143990, 130163, 277340,
    233711, 149292, 311911, 51525, 149493, 129272, 177965]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [25333, 47085, 492, 70229, 25306, 115949, 109871, 8183, 277657, 28427, 52134, 52673, 9166,
    52906, 128410, 119860, 141188, 115886, 442, 25808, 371, 154781, 21401, 38811, 154637, 168390,
    110450, 182295, 131912, 83198, 280447, 306283, 72305, 233993, 215634, 255349, 189586]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [25333, 47085, 20811, 492, 20193, 115949, 25306, 115886, 442, 52134, 32682, 52006, 1892, 52906,
    128410, 30112, 9166, 38811, 168754, 36207, 110450, 169545, 169606, 182295, 104819, 306283,
    233993, 255349, 189586]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [47085, 20811, 79640, 32432, 25306, 51702, 277657, 28427, 442, 25808, 35212, 52134, 30116,
    115886, 154781, 116773, 21401, 9166, 52906, 110450, 128410, 82442, 169606, 107672, 182295,
    72305, 94919, 149316]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [92301, 47085, 171869, 76669, 51702, 70229, 8183, 277657, 28427, 52673, 116773, 85809, 119860,
    141188, 442, 25808, 371, 154781, 168390, 280447, 72305, 112998, 43125, 209807, 149316, 215634,
    255349]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39159, 69919, 25306, 74552, 20109, 20193, 168006, 115810, 51572, 8332, 27280, 38709, 212484,
    192629, 118951, 36348, 35171, 207901, 109813, 76704, 36546, 8491, 145150, 32682, 8390, 115886,
    102643, 218, 102344, 280365, 204303, 198001, 184399, 31740, 79640, 52006, 589, 8553, 211194,
    70346, 79237, 145194, 20811, 20716, 120316, 76122, 27473, 27459, 492, 26036, 221536, 77835,
    39761, 231281, 9030, 74683, 92441, 70641, 92976, 82777, 28730, 110103, 231939, 252450, 36207,
    145295, 237446, 470, 46206, 52625, 21183, 27653, 31793, 21401, 52906, 39625, 131003, 259544,
    3309, 40465, 74776, 154933, 85924, 111871, 28471, 1407, 107495, 21281, 52315, 118980, 76222,
    196375, 297688, 265536, 180653, 85809, 71348, 30116, 282840, 186001, 259572, 30149, 247970,
    172314, 169307, 136263, 104819, 156998, 146432, 12621, 283550, 145861, 100719, 232323, 190634,
    41820, 79745, 60105, 52692, 33234, 59702, 151212, 123107, 212524, 71705, 20862, 181510,
    235722, 53274, 121430, 116850, 122102, 61976, 110777, 169545, 281370, 53593, 34051, 204178,
    230376, 53656, 40590, 208089, 48022, 147007, 214292, 212139, 36903, 163618, 232389, 197948,
    78074, 76284, 80705, 55095, 47493, 182295, 111066, 103403, 4049, 96630, 63396, 236167, 242073,
    100968, 4354, 219511, 175395, 47682, 12654, 62757, 46454, 151738, 76331, 184609, 147344,
    73027, 259662, 224693, 116738, 13746, 155390, 55686, 226235, 125799, 258048, 200996, 143990,
    92066, 245276, 286023, 303159, 155748, 88899, 247069, 245056, 223307, 164921, 149493, 140985,
    280138, 292356, 228738, 306727, 141024, 288129, 99651, 296475, 99841, 256833, 197905, 162854,
    193228, 150627, 228118, 69836]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [3, 35, 47085, 51838, 69953, 51937, 109777, 147, 115949, 59353, 168754, 240058, 123747, 73, 442,
    8863, 59227, 141262, 102897, 52426, 103086, 9166, 128410, 27264, 52134, 288617, 8841, 92392,
    151095, 52710, 35942, 138202, 9990, 110450, 128290, 232248, 81014, 87034, 224840, 12455,
    231353, 46517, 286510, 113062, 233993, 189586]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [3, 58958, 69953, 51937, 27264, 144324, 94163, 224071, 168754, 147, 59168, 28359, 123747,
    171820, 203234, 59227, 85202, 48510, 103086, 32794, 9166, 1228, 224207, 237494, 80857, 128394,
    49823, 8449, 224143, 102897, 92707, 59612, 279999, 110450, 197554, 77203, 254046, 128410,
    246078, 145803, 135338, 72129, 4040, 244604, 4195, 152411, 180977, 97567, 147275, 245043,
    23706, 281870, 317150, 113062, 233993, 189586, 243398, 212033]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [3, 35, 69953, 51838, 58958, 94163, 32313, 28359, 27264, 32432, 237494, 35212, 85202, 92392,
    52426, 103086, 1228, 77203, 8449, 116773, 48510, 92707, 59612, 197554, 254046, 147490, 246078,
    40510, 135338, 55043, 72129, 4040, 244604, 12455, 206690, 12868, 260741, 193918]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [3, 35, 69989, 25368, 51838, 109777, 51937, 28359, 51980, 240058, 157540, 27264, 32432, 288617,
    141262, 73, 28501, 35212, 102897, 52426, 103086, 1228, 8841, 52788, 92392, 151093, 116773,
    52710, 110384, 138202, 169606, 72129, 107672, 249197, 81014, 87034, 102152, 12455, 231353,
    175612, 46517, 238352, 130163, 149316, 177585]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [92301, 27264, 69953, 49823, 168006, 70257, 8332, 192629, 38709, 35171, 207901, 35854, 230,
    51838, 8390, 211194, 28359, 27280, 27459, 35212, 8491, 102344, 31740, 470, 102643, 52625,
    8449, 94156, 20734, 120316, 74724, 52426, 26393, 51702, 32332, 118532, 115946, 20571, 129308,
    75964, 20500, 190766, 77835, 36205, 145295, 79669, 20716, 32432, 960, 70641, 9030, 121703,
    39296, 27653, 116773, 28730, 107495, 221536, 191159, 39276, 92392, 28683, 116326, 151095,
    137776, 31898, 82267, 145671, 39573, 71062, 116317, 48510, 85523, 52315, 1228, 118980, 259544,
    3309, 85809, 222387, 74776, 85881, 247970, 53593, 50222, 204178, 120529, 151591, 239450, 9936,
    91477, 28889, 244586, 86223, 196413, 154681, 216891, 266414, 199197, 276510, 111247, 11809,
    128256, 85924, 224371, 100391, 40230, 120030, 208089, 230903, 77293, 119213, 222664, 39039,
    244816, 156998, 147198, 97567, 76331, 246171, 147344, 86761, 120828, 13631, 104952, 232323,
    206690, 259662, 12868, 249713, 3075, 52694, 123880, 85580, 116089, 53229, 297688, 265536,
    191427, 174858, 155207, 11123, 147490, 39929, 30116, 40510, 61481, 285102, 261088, 71895,
    261590, 185743, 2469, 131633, 2605, 41708, 124108, 101803, 80701, 93496, 111521, 169631,
    97259, 237758, 72155, 206444, 72170, 96630, 242075, 79908, 32536, 33905, 97451, 102152,
    253560, 47682, 283550, 86666, 120784, 111889, 152610, 12709, 279528, 49099, 83351, 287539,
    97720, 83914, 155390, 12943, 83967, 112998, 226235, 276839, 328874, 280879, 78552, 239617,
    275778, 260649, 126072, 193087, 240358, 192361, 272795, 220569, 92066, 286023, 121859, 130155,
    195251, 259946, 155750, 88886, 247069, 201497, 38156, 28206, 7572, 245056, 73952, 260149,
    294052, 291604, 235519, 7696, 177587, 149436, 260212, 328055, 222837, 134659, 122936, 273157,
    76587, 141024, 326424, 326535, 171193, 127253, 179993, 106838, 262931, 295523, 188081, 128853,
    264945, 162494, 180927, 99651, 45304, 162686, 234593, 90873, 312840, 256833, 162828, 286005,
    193228, 118064, 269009]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35, 25306, 74552, 69919, 92976, 51937, 145150, 8370, 36348, 25808, 26036, 27453, 25368, 118951,
    224034, 8553, 47703, 79237, 280361, 218, 145194, 70346, 79841, 76122, 50139, 92441, 123598,
    115810, 237446, 151188, 36666, 55577, 157540, 1393, 102897, 145553, 71705, 39725, 131003,
    116180, 169606, 72129, 72305, 259166, 28427, 141206, 154781, 50905, 46206, 151212, 123107,
    212516, 168070, 235722, 71348, 29295, 172314, 221735, 36903, 232389, 197948, 55133, 131887,
    206155, 111066, 87034, 54052, 4049, 236167, 105282, 158658, 147706, 73027, 144713, 190634,
    199403, 22115, 46517, 12973, 130163, 233711, 149292, 103955, 230112, 304877, 165282, 38632,
    108463, 294332]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [25306, 69919, 20101, 35555, 58958, 20193, 145122, 92976, 8370, 212484, 32682, 36348, 145150,
    33413, 204303, 218, 70208, 280361, 32313, 79237, 8553, 185048, 76122, 50139, 85592, 92441,
    26036, 85202, 145194, 180808, 237446, 104136, 120272, 71705, 39625, 252450, 36903, 74683,
    20854, 237494, 131003, 205986, 71348, 72129, 97656, 100711, 198001, 20811, 36546, 39525,
    60473, 1407, 50905, 59702, 123107, 212524, 235722, 197554, 197087, 23002, 110603, 10372,
    131225, 145801, 53656, 40590, 163618, 55043, 197948, 4926, 55093, 111066, 236167, 41445,
    12455, 154409, 62757, 271919, 245043, 184609, 73027, 79728, 236345, 197492, 43923, 16397,
    287395, 165282, 326443, 288129, 150627]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [25307, 47951, 35555, 25425, 173481, 115850, 92976, 204303, 27453, 66, 102555, 288388, 45706,
    70208, 104136, 59456, 218, 47703, 1549, 33413, 32313, 91173, 150845, 154514, 180808, 20301,
    79237, 26036, 168673, 171819, 75886, 102700, 51790, 237446, 79841, 154549, 154781, 131111,
    50139, 294287, 197554, 60473, 59719, 76122, 85592, 39725, 205986, 11682, 193690, 29295,
    154078, 154994, 36903, 37503, 55577, 28427, 141206, 39525, 76833, 1393, 74829, 59702, 151212,
    22186, 1653, 197087, 23002, 137075, 229499, 120461, 145801, 137091, 26647, 191237, 40590,
    27868, 55043, 206155, 266712, 22673, 184206, 138720, 152412, 191404, 158658, 147173, 154409,
    271919, 253405, 158463, 147707, 175827, 144713, 22115, 318215, 126084, 275932, 43923, 279959,
    130752, 326443, 294478, 91034]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [25307, 47951, 35555, 8163, 58959, 25368, 8370, 27453, 102555, 45706, 100208, 70208, 145150,
    118951, 33448, 145194, 20301, 218, 277657, 91173, 121994, 70378, 189844, 115810, 32313,
    171819, 157540, 47703, 171869, 154514, 92441, 75886, 36666, 79841, 74683, 294336, 191237,
    154078, 154781, 60465, 76833, 59719, 131111, 85592, 96074, 110269, 131003, 29295, 221735,
    151285, 62826, 175810, 28427, 141206, 1393, 110384, 151188, 123107, 212516, 9109, 138200,
    39725, 11682, 110877, 229499, 71348, 26647, 53656, 136831, 158046, 55133, 131887, 206155,
    4200, 51172, 236167, 152412, 158658, 63488, 175743, 46454, 271919, 147275, 211958, 40372,
    147706, 55577, 175827, 144713, 199403, 22115, 46517, 259166, 94919, 43125, 67398, 67978,
    279959, 262566, 307281, 149741, 244364, 91034, 154315, 294332]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [240037, 69919, 58939, 74552, 92301, 27264, 49823, 154541, 25368, 115810, 8163, 70256, 27280,
    20337, 45706, 36348, 28427, 118951, 82777, 28501, 51937, 157540, 154514, 76669, 91173, 51838,
    70346, 218, 145194, 280361, 31673, 51702, 171819, 74683, 27453, 25808, 277657, 145150, 31740,
    79237, 35212, 8491, 52710, 141206, 32432, 121703, 9936, 20500, 28730, 52625, 171869, 79669,
    92392, 52426, 123107, 96074, 92441, 261500, 79841, 154781, 116773, 141262, 116326, 46206,
    151188, 145553, 28889, 75964, 960, 145295, 48510, 85523, 52315, 26393, 21066, 131003, 85809,
    37227, 40510, 282840, 165851, 156998, 82267, 168836, 151093, 1393, 102897, 85510, 33234,
    145551, 107495, 92488, 110269, 235722, 240417, 71348, 206638, 285102, 261088, 276510, 281370,
    29295, 120529, 91292, 11271, 192807, 152213, 169606, 63347, 175743, 46454, 62826, 175810,
    40372, 72305, 78254, 259166, 3075, 31898, 28683, 70887, 171938, 27588, 110384, 110877, 155207,
    157784, 216891, 280428, 26588, 61976, 50222, 119015, 229325, 154070, 151287, 104683, 168858,
    214443, 131633, 53805, 2532, 313490, 158046, 13830, 72080, 212626, 55133, 131887, 197644,
    206155, 107672, 166579, 55305, 117241, 87034, 54052, 4049, 199099, 72155, 236167, 279306,
    63435, 158658, 83762, 244816, 167256, 63488, 47682, 283550, 27907, 311393, 120784, 76331,
    100711, 120828, 12854, 232540, 287539, 152652, 259662, 252536, 175612, 46517, 128496, 112998,
    42958, 94919, 43125, 136388, 265141, 318593, 220569, 164701, 292777, 233711, 209807, 247069,
    84478, 252685, 149316, 311911, 319054, 262534, 291604, 149436, 312001, 234135, 307281, 328055,
    227096, 34817, 222837, 134659, 74090, 177965, 127253, 68867, 106838, 162385, 262931, 213290,
    304877, 239064, 243647, 296655, 273687, 234593, 294433, 301557, 263078, 294478, 203010]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 35, 73, 230, 69968, 224034, 70229, 59108, 8390, 231896, 240058, 288617, 69932, 109777,
    20708, 371, 8841, 1228, 232323, 35171, 147, 141188, 151212, 168390, 119860, 145831, 163625,
    168486, 230710, 105225, 263426, 147104, 138696, 280447, 105282, 81178, 12973, 7123, 215634,
    51525, 245280, 164995, 171193]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [3, 35, 73, 28359, 192629, 230, 69968, 224034, 8390, 240058, 231939, 69932, 115946, 29210,
    35171, 20708, 8553, 8841, 151212, 297688, 74776, 105225, 263426, 105282, 39039, 232323, 55577,
    12973, 281877, 7123, 149292, 245280, 177585, 164995, 171193]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [47951, 35565, 58959, 35171, 28359, 100208, 27459, 85118, 33448, 120316, 230, 70216, 94156,
    70378, 115946, 39296, 189844, 25307, 38709, 185596, 150787, 39276, 9032, 214155, 96016, 20708,
    76833, 75048, 123868, 110245, 1228, 39725, 247970, 62624, 97567, 70766, 39573, 131111, 297688,
    129358, 53593, 151580, 36940, 136831, 147104, 105282, 103040, 81178, 121859, 67398, 245280,
    279957, 262566, 31303, 263578, 149839, 264945]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35, 20188, 69955, 58959, 69932, 92380, 25307, 343, 20246, 100208, 147, 59108, 8367, 70216,
    240058, 150787, 115946, 8841, 141188, 185596, 206320, 371, 1228, 39725, 163625, 263426, 81178,
    52673, 70766, 60112, 39787, 145686, 93409, 1232, 119860, 234935, 129358, 53593, 77274, 136831,
    77595, 105225, 147104, 81064, 105282, 136844, 55577, 88625, 7123, 67398, 215634, 174583,
    241523, 178122, 252620]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [36304, 25306, 58958, 25344, 25425, 49823, 51563, 69953, 59012, 33413, 168006, 38709, 75868,
    8332, 236047, 27459, 70257, 70216, 95475, 36348, 192658, 70027, 76739, 47959, 28359, 25388,
    204303, 184063, 76679, 91129, 47602, 32332, 39223, 95149, 740, 20451, 51875, 91163, 36381,
    79237, 51871, 20716, 207911, 20500, 188996, 211194, 25564, 118532, 102344, 26036, 104136,
    102643, 693, 36412, 39237, 171824, 52024, 154549, 229196, 145256, 180594, 85202, 85177,
    213071, 206981, 36421, 92707, 185048, 150845, 70785, 52927, 214163, 119787, 102700, 70641,
    27653, 198666, 221536, 191159, 21027, 279991, 36207, 237494, 118614, 205986, 20941, 85356,
    189029, 236056, 257653, 110103, 77815, 211202, 138226, 93408, 224184, 137776, 1228, 21442,
    75886, 60465, 82425, 145681, 118964, 9633, 9475, 39525, 59702, 52348, 59612, 141230, 59817,
    91479, 21410, 92543, 52588, 92807, 48569, 221709, 120386, 102731, 204464, 52946, 79707,
    110603, 154681, 147490, 95736, 11768, 131317, 77257, 219350, 40590, 55838, 71062, 70663,
    197554, 197087, 25889, 61907, 237518, 110877, 266722, 10409, 30116, 75384, 218555, 169545,
    204178, 109575, 45898, 100391, 11304, 147007, 289884, 36903, 9952, 222675, 95280, 77464,
    265536, 36210, 206726, 197062, 257429, 168960, 154920, 145801, 152068, 51355, 61976, 135338,
    61481, 285102, 61117, 137805, 179073, 54590, 257682, 224371, 53097, 222414, 197092, 230467,
    265564, 124259, 218120, 108638, 12070, 97139, 163643, 33827, 4899, 208538, 37460, 169617,
    72129, 37564, 93709, 41430, 30485, 179293, 103403, 261609, 266712, 2816, 12416, 232175, 51026,
    41445, 22734, 232497, 151660, 72964, 154117, 97567, 175753, 83333, 56038, 259662, 37769,
    217695, 3059, 246078, 213672, 231339, 199499, 111385, 72696, 208182, 138920, 213579, 166740,
    143627, 199553, 112170, 105016, 307458, 144217, 237790, 142545, 29745, 11450, 242041, 163618,
    13216, 112240, 41669, 2581, 124719, 55043, 62268, 93496, 185920, 124342, 55093, 235064,
    103333, 147074, 4040, 87281, 46366, 191382, 147104, 259607, 78189, 246258, 143596, 22673,
    184206, 11479, 147173, 244816, 167256, 221778, 224926, 154409, 283550, 263813, 237011, 168887,
    245043, 76329, 61817, 5056, 265568, 152680, 75583, 119290, 54155, 54221, 260741, 13746, 37851,
    37161, 306462, 116544, 3693, 80734, 232404, 93738, 62341, 79421, 54065, 141413, 12368, 21985,
    61705, 232474, 12455, 222448, 244783, 83283, 266695, 239940, 73027, 105477, 83081, 285183,
    83967, 119078, 124116, 244933, 222622, 94821, 225907, 306001, 170347, 73557, 262040, 160289,
    254641, 160312, 228517, 209373, 66376, 15567, 319869, 245260, 314050, 265695, 82151, 226184,
    235369, 238262, 245727, 226235, 93199, 43094, 240885, 245924, 66567, 294085, 317378, 293301,
    283746, 315853, 194166, 78522, 113157, 215220, 294598, 78552, 312276, 201132, 148523, 295095,
    126049, 126072, 314382, 220390, 120942, 133562, 212343, 193087, 258129, 38019, 285540, 126184,
    179696, 326705, 286023, 130452, 262311, 157164, 260832, 149042, 160732, 259957, 284660, 24526,
    121015, 126411, 293403, 179737, 166997, 56826, 43923, 294648, 288459, 7138, 181631, 293448,
    275180, 260009, 285025, 239691, 318967, 308228, 255053, 133982, 283008, 187393, 165996,
    187410, 195398, 252043, 233830, 57116, 233851, 75710, 75723, 57178, 229030, 16780, 140759,
    240532, 260623, 241655, 89458, 272032, 114210, 314474, 164867, 261441, 282145, 261200, 302478,
    89648, 47863, 114428, 270223, 322734, 326610, 44314, 325809, 187648, 212410, 7696, 195692]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [114561, 24706, 264697, 130235, 262597, 293627, 49271, 17499, 294208, 210240, 237365, 127122,
    153621, 149817, 127179, 252355, 294267, 305751, 266041, 141024, 129272, 236865, 74116, 162020,
    245303, 288283, 273291, 249101, 79551, 294815, 212262, 282257, 227312, 262783, 270617, 38433,
    252073, 270641, 162185, 128809, 90538, 275548, 58427, 179993, 95592, 99275, 294816, 18507,
    296610, 297585, 165282, 326443, 295690, 326788, 326814, 213842, 185301, 128853, 298978,
    127642, 223893, 31551, 272133, 106933, 196803, 230651, 222564, 265035, 267845, 101443, 99651,
    245856, 180141, 107147, 286195, 245394, 162828, 285806, 45458, 162854, 301572, 162891, 193228,
    58762, 272163, 271766, 269009, 228118, 320727, 69836, 128200]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [20101, 84736, 81903, 203122, 31656, 35171, 25457, 20193, 116, 123713, 115810, 75029, 154027,
    32313, 70140, 8390, 35208, 192629, 32682, 51623, 108575, 92976, 8553, 59272, 8528, 31701,
    70449, 27280, 237446, 470, 8491, 120419, 20699, 212484, 492, 36460, 70240, 280361, 35149,
    20751, 49801, 28568, 50740, 130985, 82869, 59552, 9305, 33616, 35541, 624, 218163, 120316,
    60105, 35669, 722, 8919, 150850, 145392, 224207, 93085, 123747, 103086, 237030, 94468, 36632,
    102665, 145459, 151212, 135322, 33323, 94163, 224069, 9030, 1508, 110060, 1463, 59635, 1561,
    222639, 180761, 79663, 207346, 271504, 154933, 23114, 87211, 198001, 74600, 93376, 49562,
    9179, 70441, 26095, 82987, 192776, 891, 23002, 3309, 196375, 194412, 116394, 203538, 30149,
    146905, 194254, 47761, 166704, 55804, 47381, 212139, 224859, 62624, 138215, 9224, 50905,
    21122, 166086, 102412, 27700, 47355, 20862, 36135, 235722, 77203, 191304, 254046, 191427,
    33697, 237055, 284792, 71290, 230457, 234940, 282840, 23059, 36851, 281627, 247970, 53593,
    204760, 85924, 253479, 175305, 208089, 123431, 117050, 78074, 72798, 97259, 48137, 257744,
    191411, 96667, 100968, 232179, 51050, 72310, 29401, 87145, 107750, 23706, 116342, 46190,
    26173, 22321, 50059, 206385, 313911, 224442, 74776, 40502, 266612, 166668, 228340, 71956,
    61138, 118729, 111373, 211356, 34093, 191445, 138567, 224586, 37376, 240933, 296907, 222642,
    230488, 184591, 53818, 83648, 101790, 131824, 80705, 83688, 4926, 32085, 2715, 103355, 280482,
    47493, 111066, 131934, 87297, 147591, 37601, 62567, 242073, 232488, 23589, 155303, 182334,
    107739, 128394, 11501, 246386, 253405, 147344, 55464, 30603, 79728, 12889, 37780, 112026,
    55624, 3016, 155390, 224709, 240505, 261291, 125963, 28013, 177152, 24386, 250565, 215317,
    271352, 92066, 282017, 266129, 247069, 317956, 195305, 284687, 299967, 138099, 140985, 24746,
    303318, 308439, 215862, 251403, 68711, 99072, 282298, 115175, 287049, 298244, 202430, 318719,
    318363, 101308, 310333, 99188, 127399, 162381, 227443, 127579, 318385, 90621, 264945, 106998,
    180927, 115358, 239198, 36296, 90933, 197905, 315757, 25094, 162846, 153825, 227933, 293932,
    33160, 285881, 135189, 178790, 135279, 270986, 183587]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 39159, 74552, 69919, 49, 51614, 76704, 69932, 47096, 20174, 58939, 31740, 25764, 39187,
    32432, 145150, 21050, 147, 244401, 39761, 203189, 171820, 70346, 52938, 9166, 92441, 21183,
    20274, 20301, 28436, 116013, 50025, 123853, 172615, 8449, 145194, 71187, 184464, 109952,
    33234, 71673, 1304, 131134, 33980, 123107, 21281, 79875, 180653, 186001, 172314, 63396, 12621,
    86675, 163760, 4582, 281870, 258048, 236367, 245276, 261307, 118412, 238604, 180325, 280138,
    292356, 127084, 99690, 298347, 69628, 48287, 119763]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [8119, 69919, 92365, 25764, 58939, 69932, 145122, 20174, 25794, 52938, 25342, 70384, 39187,
    116013, 135789, 241820, 203189, 198541, 59463, 52429, 241850, 80457, 141207, 8852, 33980,
    180800, 39761, 82747, 20641, 171820, 50025, 22186, 243882, 83011, 30028, 26237, 26689, 11289,
    28436, 231896, 94156, 82925, 21118, 25956, 144444, 169036, 23303, 104976, 172615, 111898,
    20301, 145671, 184464, 74829, 1304, 91338, 9166, 228244, 28646, 9471, 79875, 173749, 138343,
    110777, 186001, 232113, 157858, 171905, 100590, 179258, 97053, 55917, 184183, 234991, 26789,
    23621, 12621, 55605, 5130, 236365, 226428, 118412, 180325, 216706, 170851, 189487, 127084,
    58026, 281264, 315708, 269212, 317267, 58256, 171386, 99315, 99690, 190469, 48287, 119763]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 8119, 35555, 115850, 69932, 25573, 76698, 145122, 25342, 66, 39187, 51790, 8449, 58974,
    33434, 59463, 116013, 26027, 135789, 249737, 80457, 91511, 180800, 216264, 203189, 141207,
    95819, 145671, 33980, 28323, 20301, 231896, 8852, 82921, 22186, 129090, 30028, 94156, 50025,
    39747, 10617, 26689, 86675, 172615, 32432, 171820, 74724, 71187, 184464, 74829, 8951, 228244,
    3295, 172176, 145840, 122423, 186001, 146190, 122522, 232113, 157858, 30403, 123466, 55605,
    147421, 5130, 236365, 38014, 180325, 127084, 58026, 99315, 99690, 69398, 45430, 74474, 119763]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [16, 69919, 49, 76698, 47096, 76704, 145122, 31740, 25342, 207901, 135789, 21050, 91511, 32432,
    39296, 95819, 8449, 20274, 116013, 171820, 244401, 39573, 52625, 123853, 94156, 71187, 145671,
    247960, 39747, 151176, 1304, 85592, 175186, 122522, 10617, 146953, 12621, 184609, 28436,
    31898, 20641, 74724, 120272, 184464, 71672, 74829, 70806, 59744, 21281, 22186, 131003, 131225,
    54459, 186001, 53656, 230903, 97121, 111521, 26789, 156994, 22777, 22793, 86675, 2999, 298151,
    236367, 261307, 197488, 238604, 292356, 211745, 45430, 48287, 74474, 150627, 119763]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16, 84736, 20101, 92301, 58939, 39187, 25457, 20193, 115850, 123713, 116, 75029, 51712, 66,
    27452, 192637, 33434, 51790, 92976, 32682, 49462, 108575, 217464, 59179, 20301, 70449, 35208,
    59125, 141207, 224069, 45709, 492, 94163, 59272, 28323, 31701, 116013, 8528, 135789, 249737,
    28572, 203189, 130985, 80252, 30028, 180800, 36460, 82869, 94156, 59463, 60105, 131134, 33980,
    891, 212484, 50740, 22186, 228244, 80457, 74757, 35541, 150850, 1508, 50025, 93349, 52550,
    79663, 228869, 82921, 103086, 39826, 83011, 93085, 87211, 123747, 25620, 184464, 145644,
    102665, 39559, 1170, 222639, 144444, 60063, 59916, 135322, 9471, 77203, 271504, 154933, 10539,
    232113, 178978, 145392, 25956, 45943, 70440, 91358, 1232, 235722, 23002, 241262, 30149,
    194254, 247970, 23114, 10549, 167193, 310024, 157858, 241962, 62624, 151679, 37665, 71187,
    9305, 50905, 47340, 49562, 25647, 224116, 74829, 47355, 52429, 59635, 20854, 36135, 3309,
    191304, 194412, 203538, 237055, 173749, 229499, 71290, 271455, 231278, 146190, 21945, 190731,
    26689, 100590, 26789, 2709, 158369, 103355, 257744, 304495, 26864, 77701, 22758, 172615,
    206672, 147707, 72310, 169138, 37808, 112026, 110282, 93376, 138215, 9224, 100351, 91338,
    8951, 53229, 231808, 254046, 50059, 71123, 146098, 234940, 23059, 231464, 224304, 163402,
    191237, 26237, 35968, 71487, 184591, 53818, 83648, 204855, 242056, 124688, 234991, 143814,
    124721, 72773, 32085, 280482, 246116, 104245, 63435, 23589, 123466, 102116, 137351, 22777,
    11501, 105375, 169446, 253405, 232179, 55464, 55543, 146562, 30603, 72355, 79728, 55605,
    180312, 41575, 41829, 83908, 37179, 26296, 209425, 88524, 230563, 28013, 236365, 56692,
    258956, 130920, 177152, 250565, 275007, 266528, 266550, 6918, 266129, 177374, 247069, 326729,
    317956, 217346, 180325, 138099, 260149, 220896, 315576, 285671, 127084, 293642, 302710, 57956,
    302165, 58026, 167789, 310333, 99184, 31513, 165234, 212850, 99315, 245322, 262930, 294430,
    162478, 264945, 239080, 291278, 78937, 150113, 291508, 213307, 178280, 207881, 79029, 79076,
    239184, 197905, 45430, 253198, 135189, 74474, 135279, 178876]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [35092, 25764, 8097, 8119, 31656, 69932, 8243, 8491, 161, 470, 35171, 280365, 79623, 27280,
    8390, 231896, 154027, 120316, 21122, 1561, 39761, 53593, 47381, 23303, 92365, 8553, 1463,
    27700, 21165, 151212, 70509, 74776, 145840, 281627, 208089, 171905, 101790, 97259, 100968,
    40953, 37780, 243398, 243647, 36288, 25094]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [35092, 28273, 8097, 27271, 8119, 69932, 109775, 92365, 470, 161, 120316, 102753, 35862, 27280,
    231896, 79623, 110012, 79300, 8553, 118569, 28594, 21122, 70509, 10673, 29883, 116218, 104595,
    1111, 102356, 151212, 1561, 63047, 208089, 214443, 2654, 82316, 102996, 81125, 131734, 40953,
    208254, 37780, 243398, 36288, 25094, 35080]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [35092, 8097, 69938, 109775, 70163, 161, 59243, 20388, 266605, 203176, 29081, 70274, 79623,
    110012, 70509, 191214, 10673, 154027, 74724, 104595, 21122, 223839, 70823, 180759, 116087,
    41645, 146967, 184433, 29428, 21165, 70626, 61945, 246228, 151492, 259137, 155244, 171905,
    214443, 229585, 208510, 2654, 77694, 81125, 71157, 163767, 64012, 2966, 208254, 112038,
    142099, 121180, 282367, 196051, 321988, 35080]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [35092, 8097, 35555, 69932, 35171, 8119, 76698, 109775, 470, 70163, 161, 266605, 31656, 231896,
    8553, 154501, 27280, 120316, 79623, 110012, 154027, 74724, 21122, 216264, 70626, 53593, 41645,
    47381, 26027, 116218, 151212, 116087, 61945, 74776, 145840, 281627, 47761, 171905, 208510,
    48137, 81125, 12889, 37780, 36288]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [35092, 16, 84740, 20101, 69938, 92301, 115850, 27452, 66, 154323, 109775, 154027, 33434, 51790,
    20388, 8449, 20301, 94163, 224069, 32313, 59243, 59179, 26027, 52065, 25446, 240479, 28323,
    80252, 30028, 70449, 70240, 35541, 29081, 70274, 74724, 80457, 141207, 70163, 184433, 206575,
    28572, 180800, 38928, 212484, 94434, 59125, 31701, 116087, 266605, 79663, 118200, 168804,
    29136, 116013, 8528, 36460, 1337, 93085, 60105, 110012, 131134, 110282, 100351, 45943, 76022,
    85594, 1653, 229499, 214086, 23114, 199227, 232113, 261590, 47340, 74829, 145392, 234909,
    151189, 70831, 22186, 61945, 53532, 23059, 231278, 155244, 154933, 10549, 41645, 26223,
    163402, 21945, 26689, 152232, 280482, 72927, 22758, 71157, 169138, 2966, 39559, 144983, 74776,
    54437, 157644, 259137, 122423, 271504, 104224, 36879, 191237, 26237, 191214, 175305, 137016,
    214443, 91626, 222664, 193478, 117213, 206128, 204693, 62327, 55994, 304495, 26872, 72184,
    168190, 72869, 229615, 81125, 111808, 124793, 37665, 172615, 232297, 253405, 231010, 158463,
    207019, 147707, 95378, 72310, 62906, 146562, 30603, 29957, 49657, 55605, 2999, 41829, 112038,
    61851, 210064, 260522, 189076, 220896, 315576, 195728, 291804, 262582, 275487, 266188, 161843,
    121180, 117833, 219144, 235523, 167789, 211745, 262947, 272117, 78937, 69211, 207881, 45430,
    295894, 135189, 74474, 270986, 178876, 219035, 271052]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [35555, 25457, 20193, 116, 76698, 470, 32682, 35171, 129090, 49462, 95819, 492, 249737, 118184,
    269025, 135322, 203189, 108575, 154501, 79623, 228869, 120316, 123747, 9305, 1508, 151212,
    247970, 10539, 190731, 224859, 151679, 45709, 82921, 21122, 166086, 102665, 116342, 70441,
    36135, 53015, 271453, 224304, 53593, 47761, 107591, 10673, 47381, 184591, 229585, 2709,
    158369, 103355, 248167, 194318, 257744, 37601, 156705, 62748, 86675, 55464, 87145, 12889,
    155390, 224709, 127084, 302710, 266206, 57956, 302171, 58026, 310333, 239080, 36288, 293983,
    135279]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [8097, 35565, 8145, 25457, 20193, 39187, 277969, 203176, 8659, 249737, 269025, 161, 49462,
    79623, 203189, 231798, 108575, 180759, 47641, 35862, 32682, 9305, 102665, 52941, 223839,
    70698, 9471, 190731, 224859, 45709, 178978, 104595, 1508, 50025, 82921, 166088, 91338, 53015,
    243988, 207410, 163377, 48829, 10673, 79400, 146967, 173878, 36922, 184591, 229585, 234991,
    158369, 103355, 241962, 257744, 50259, 77694, 179156, 143096, 137351, 163767, 55464, 155390,
    224709, 142099, 302710, 328966, 58026, 310333, 190407]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [25236, 31656, 35565, 25457, 8145, 8492, 59192, 49442, 234889, 277969, 203176, 207898, 249739,
    269025, 79623, 36627, 8546, 8563, 39446, 180378, 204596, 35862, 47598, 36384, 39573, 163377,
    35846, 45709, 104595, 82921, 21120, 166088, 116342, 52941, 116140, 85451, 85625, 151782,
    228869, 156433, 243988, 156765, 271453, 47761, 26670, 48829, 10673, 79400, 136125, 2756,
    199116, 77694, 138748, 179156, 55581, 4577]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [31656, 35555, 25457, 8145, 59192, 470, 70095, 85291, 51702, 277969, 269025, 271489, 70502,
    35846, 212089, 156433, 35862, 95819, 118184, 36384, 8563, 39573, 35171, 47598, 203189, 108575,
    223839, 85625, 228869, 33723, 26670, 55804, 224859, 45709, 175160, 120316, 21120, 166088,
    52941, 116140, 85451, 9109, 271453, 53593, 85675, 47761, 154970, 107591, 79400, 47381, 2756,
    199116, 12439, 62748, 272372, 55464, 246333, 4577, 12889, 132033, 155390, 149436, 156141,
    19984]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [16, 84740, 35555, 203122, 31656, 115850, 35171, 76698, 58974, 66, 230, 192629, 25342, 35212,
    8449, 108575, 32313, 70140, 59272, 31701, 70449, 51790, 470, 26027, 154027, 95819, 141207,
    202, 32432, 20751, 39296, 91511, 180808, 94156, 216264, 82869, 39276, 9030, 175160, 39447,
    120316, 35541, 79669, 27355, 150850, 129090, 91370, 74724, 85592, 22186, 80457, 28323, 20301,
    100237, 60105, 39573, 48464, 277682, 52597, 151212, 26095, 116087, 122064, 110282, 9224,
    39747, 74829, 59752, 131134, 1653, 230419, 23002, 55744, 284792, 229499, 110747, 208089,
    224859, 86675, 271919, 96831, 166086, 123880, 52492, 26173, 259544, 53229, 219333, 297688,
    50059, 33697, 33642, 135942, 131225, 230457, 232031, 271453, 224304, 53593, 23114, 33723,
    122522, 10617, 91575, 37321, 55804, 47381, 261590, 124721, 37503, 111521, 97259, 152412,
    111808, 122185, 71157, 87145, 147421, 169187, 61851, 21122, 70441, 8951, 3295, 116394, 11123,
    242138, 266414, 74776, 53532, 214086, 260671, 189902, 219545, 111247, 47761, 10749, 184591,
    222656, 197948, 40666, 280482, 12415, 224876, 100968, 12481, 156705, 62748, 253405, 55464,
    232311, 147707, 29401, 152670, 12889, 41825, 112038, 155390, 130618, 261161, 266310, 174305,
    274752, 261291, 125963, 239617, 215317, 260553, 193737, 271352, 204492, 120968, 287859,
    143345, 121859, 259946, 266143, 73706, 195305, 284418, 284683, 264544, 157215, 260149, 68157,
    149436, 291804, 269178, 220985, 296754, 264777, 136521, 309328, 228924, 76559, 117831, 235523,
    326424, 129292, 99188, 211745, 318385, 264945, 285974, 19211, 19276, 45430, 162846, 153833,
    192528, 33160, 74474, 180255, 326903, 19984, 268057]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [28292, 49, 27264, 20193, 20101, 92301, 47096, 173481, 32682, 8491, 123713, 8553, 31688, 27280,
    92976, 31740, 207901, 145122, 28436, 116, 8528, 145671, 266605, 93085, 20274, 212484, 50740,
    20699, 70240, 198001, 237446, 130985, 20734, 110060, 71672, 3309, 77203, 36632, 224069, 28568,
    178981, 247960, 76122, 1463, 1561, 20854, 123853, 21050, 175186, 196375, 247970, 41645,
    204760, 35969, 37601, 87096, 100711, 206690, 94163, 244401, 8873, 93376, 138215, 50905, 48510,
    116342, 52625, 135322, 235722, 254046, 216891, 146905, 228340, 253479, 230903, 131824, 32085,
    4349, 156994, 22793, 111889, 109490, 30603, 79728, 2999, 3016, 146667, 224709, 271253, 240505,
    236345, 177152, 92066, 310333, 287395, 315757, 135279]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [20193, 25457, 20101, 75029, 32682, 173481, 154323, 8553, 8491, 123713, 237446, 27280, 116,
    92976, 33434, 51712, 212484, 70274, 36460, 266605, 109775, 59463, 20699, 49801, 110012, 30028,
    50740, 8528, 135789, 70240, 492, 116013, 36632, 70163, 8919, 8852, 110060, 253922, 93085,
    198001, 130985, 722, 244401, 79206, 100351, 135322, 79663, 22758, 94163, 224069, 1337, 228244,
    36135, 77203, 191304, 196374, 247970, 304495, 37601, 172615, 93376, 9305, 184478, 50905,
    102665, 116342, 145392, 180761, 235722, 254046, 241262, 61945, 234940, 23059, 122423, 271504,
    29295, 41645, 228340, 232113, 26689, 137016, 206124, 83688, 30403, 32085, 123466, 81127,
    182334, 231010, 30603, 79728, 55605, 180312, 112026, 2999, 107750, 72371, 224709, 56086,
    55684, 88448, 24386, 250820, 153613, 275491, 310333, 262874, 69398, 135189, 135279, 156339,
    178876, 276342, 219035]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [35092, 92301, 69946, 154323, 156433, 33434, 70095, 30028, 27264, 76646, 109775, 212484, 70274,
    70240, 266605, 118200, 51702, 35846, 70173, 36460, 59512, 110012, 70502, 93085, 116013, 36384,
    224069, 8528, 173678, 206575, 1337, 168804, 79956, 94163, 28572, 100351, 76022, 79663, 222385,
    247970, 26237, 79400, 230903, 110384, 151189, 116140, 70831, 9109, 39725, 234940, 23059,
    155244, 41645, 228340, 137016, 120738, 199116, 304495, 97362, 72184, 4349, 81127, 272372,
    111981, 231010, 87122, 30603, 49657, 206690, 55607, 132033, 2999, 210064, 220896, 161843,
    141141, 262874, 256604, 178876, 219035]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [28292, 49, 27264, 69946, 92301, 47096, 173481, 154323, 8491, 31688, 102555, 27280, 70274, 116,
    35854, 110012, 109775, 266605, 92976, 70173, 70240, 100351, 59719, 20274, 51702, 8660, 145671,
    79206, 110060, 71672, 26393, 20734, 288388, 1337, 76022, 118200, 79956, 222385, 26237, 36632,
    168673, 28568, 178981, 85523, 123853, 193690, 155207, 146905, 247970, 119213, 97362, 96667,
    81127, 87096, 55577, 206690, 249713, 130985, 121711, 85510, 47355, 70831, 135322, 39725,
    131215, 169005, 41645, 228340, 191237, 230903, 137016, 13310, 206155, 199116, 51227, 128394,
    272372, 111889, 83351, 87122, 146667, 208633, 242838, 298955, 177152, 37981, 250820, 170614,
    67290, 294511, 161651, 328055, 161809, 153613, 310333, 91034, 231378, 256604, 219035]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [36304, 31656, 92301, 84740, 25358, 35555, 115850, 35171, 66, 69946, 75798, 173481, 82234,
    109775, 8206, 154027, 33413, 168006, 51156, 236047, 70216, 35149, 51623, 51790, 35846, 33434,
    318, 20301, 32313, 8449, 25446, 207907, 36384, 70173, 102643, 26027, 104136, 36460, 59192,
    95819, 94434, 198538, 92342, 59536, 229186, 85179, 123615, 206575, 28572, 20751, 154549, 589,
    70315, 59512, 27355, 118600, 85291, 168673, 198018, 70378, 121711, 212089, 39859, 198660,
    1337, 27700, 39525, 102731, 74829, 123880, 39725, 103107, 70502, 100351, 59572, 243868,
    253922, 93408, 110167, 180800, 168804, 156433, 59752, 116068, 25976, 96052, 277682, 80457,
    79206, 217979, 207716, 221536, 221557, 60465, 39747, 82425, 76022, 91477, 212524, 85592,
    33689, 39573, 52597, 116140, 189865, 70855, 116317, 222675, 234909, 70441, 1903, 1594, 52327,
    116087, 8951, 70831, 236934, 259544, 86246, 208266, 54602, 155002, 173974, 110384, 50186,
    51189, 23002, 53229, 212096, 193690, 196385, 93446, 155207, 71272, 231278, 287169, 85675,
    181737, 53065, 41645, 107591, 154078, 146983, 261590, 175319, 52941, 9109, 2106, 196374,
    61002, 189206, 137083, 30106, 229540, 155244, 111247, 47761, 109575, 228340, 92707, 85451,
    213658, 259555, 61322, 120461, 95526, 61945, 71373, 145801, 214086, 259526, 271453, 75384,
    77257, 243940, 23085, 120529, 191237, 26237, 40590, 229325, 30209, 146248, 208089, 224411,
    199553, 11419, 235064, 219684, 199266, 260423, 80960, 280482, 117278, 158655, 266712, 237758,
    39011, 199116, 191404, 223089, 92775, 174954, 37078, 121656, 158463, 146589, 4577, 219333,
    74776, 30265, 163551, 86317, 103182, 111416, 54745, 199550, 112170, 100846, 53734, 269298,
    95369, 11436, 157993, 169360, 124342, 33901, 179293, 119241, 259603, 13960, 4260, 72927,
    147173, 2882, 39039, 12439, 179156, 81127, 130598, 222456, 244783, 111808, 83293, 34356,
    139025, 122185, 272372, 271919, 111889, 93797, 83333, 167270, 49114, 12845, 71617, 4603,
    147421, 232364, 96918, 130618, 75023, 224449, 121518, 136769, 35336, 307458, 167211, 62174,
    230839, 137016, 3591, 77285, 173901, 55001, 37455, 124721, 222664, 232404, 92608, 97259,
    221644, 13310, 192881, 46132, 138959, 248833, 137253, 124469, 111093, 62550, 152412, 295231,
    82646, 12481, 253560, 259664, 40969, 37683, 86761, 93808, 147707, 72371, 37161, 317848,
    135518, 259705, 222622, 211989, 259718, 222762, 282682, 245224, 233342, 27053, 37953, 194853,
    296024, 295248, 88448, 309543, 186835, 266105, 321589, 269702, 66465, 42871, 236310, 181278,
    264240, 88553, 259790, 6279, 328318, 274760, 299726, 6367, 259821, 276839, 120885, 320834,
    130068, 120900, 257495, 142002, 215222, 233547, 259875, 275776, 259894, 213016, 192256, 37981,
    220410, 193083, 259919, 43541, 193408, 264417, 327278, 92041, 220531, 242939, 170566, 297121,
    275045, 92091, 88740, 170614, 259946, 149042, 259957, 259973, 275914, 238535, 275094, 275932,
    56844, 73706, 113580, 218388, 269966, 262336, 16559, 189487, 67702, 161569, 261441, 164883,
    295427, 164906, 189076, 114384, 114442, 260143, 134390, 260160, 212410, 211626, 68157, 50620,
    177630, 24692, 177653, 260212, 251255, 296754, 262582, 90047, 255540, 265210, 317252, 187895,
    117831, 268193, 295906, 134723, 90249, 235523, 260377, 303368, 260410, 90316, 296383, 318668,
    300053, 167103, 115100, 304428, 183115, 68707, 253629, 184130, 99099, 115144, 313146, 316443,
    270617, 179945, 252073, 68775, 188856, 68867, 262835, 190338, 18433, 262874, 262885, 173353,
    99368]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [295518, 326443, 262947, 213850, 295551, 69059, 99427, 213857, 272117, 108408, 321988, 288888,
    178306, 284155, 162649, 202797, 285757, 107034, 221370, 253108, 323591, 213463, 69373, 275675,
    234627, 165341, 150413, 162850, 207655, 121616, 102535, 271766, 270986, 256604, 178876,
    219035, 69855]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [16, 203122, 49823, 25425, 69953, 58974, 38709, 27264, 93268, 28844, 183660, 31688, 70257, 470,
    31701, 27459, 228184, 70095, 211194, 154323, 102555, 25388, 39223, 28375, 141207, 70282,
    184063, 118184, 510, 204303, 28323, 20734, 9030, 52024, 142819, 70140, 51702, 136211, 60434,
    102700, 20274, 20451, 75886, 239918, 36205, 20500, 94156, 150850, 145438, 79956, 130373,
    138154, 207962, 120316, 74724, 185048, 150845, 1051, 59719, 118964, 118614, 178981, 52694,
    110012, 1653, 1228, 21442, 95300, 173915, 100237, 48510, 52588, 28730, 151176, 70785, 77926,
    197554, 26173, 110603, 131215, 29010, 152103, 96831, 110282, 151095, 52927, 178947, 253955,
    33697, 196413, 95736, 144983, 222385, 165851, 144204, 53593, 204178, 288793, 111691, 165551,
    83762, 97567, 154154, 111981, 117433, 55581, 49657, 206690, 75583, 249713, 61851, 3295,
    297688, 36210, 11095, 242142, 229499, 266414, 245919, 213672, 180416, 100391, 136831, 97139,
    93496, 123200, 206128, 111027, 206159, 93738, 86595, 40666, 87281, 194318, 175664, 152327,
    50093, 232474, 79908, 152397, 260538, 266695, 71157, 130027, 249608, 279528, 13631, 83351,
    87122, 101024, 287539, 190778, 105469, 41825, 185215, 155390, 105477, 226199, 294156, 274718,
    295291, 240343, 201079, 289352, 190833, 78552, 187054, 153094, 126049, 126072, 295937, 126084,
    260553, 258129, 38019, 16069, 295798, 119381, 113415, 66960, 272795, 223562, 260832, 160722,
    295119, 198308, 275150, 318967, 260032, 261214, 165617, 236443, 234064, 149441, 295859,
    195774, 294208, 134659, 76587, 318343, 141024, 114915, 168634, 115010, 171441, 19211, 45304,
    212477, 121403, 295894, 121422, 74474, 213341, 269009, 19984]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [47951, 49, 51563, 25307, 58959, 76739, 27453, 79841, 230, 192629, 28427, 91173, 36632, 91129,
    28359, 70449, 95485, 31912, 47355, 202, 45706, 35223, 244401, 50139, 22186, 26393, 35541,
    171819, 294336, 59809, 211202, 194191, 26125, 138200, 204464, 52946, 169005, 169022, 116498,
    80736, 97362, 11479, 8660, 71672, 85523, 11682, 191427, 50059, 10442, 169545, 146905, 23114,
    224359, 181954, 212626, 41430, 22673, 184206, 4997, 96667, 175682, 80775, 244816, 62748,
    211958, 61817, 12784, 3014, 37180, 242838, 298955, 43094, 239617, 318215, 260649, 304292,
    121859, 43923, 308228, 81615, 44314, 161651, 279959, 262597, 100072, 128179]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [35092, 35862, 51563, 36348, 212484, 130963, 30028, 230, 91129, 95485, 269025, 279991, 76739,
    237494, 205986, 79237, 75948, 93075, 271489, 151189, 180378, 21098, 20308, 8546, 59809,
    211202, 181867, 155228, 146534, 207898, 71672, 52492, 23114, 33723, 45898, 79400, 124719,
    212626, 304495, 244816, 154117, 61817, 231010, 56038, 152680, 259662, 55607, 12889, 3031,
    210064, 260522, 304284, 266188, 161843, 127122, 266206, 141141]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [204284, 94130, 35862, 8145, 74519, 47096, 76739, 198454, 20308, 207898, 28427, 51679, 8546,
    28359, 130963, 45706, 185611, 60228, 75948, 95475, 70414, 70449, 223587, 198672, 39517,
    142662, 237453, 248638, 70873, 53124, 987, 110486, 259509, 219167, 219424, 11479, 230680,
    35943, 151189, 228315, 122335, 53167, 204464, 11074, 54365, 79400, 55093, 72129, 3915, 221772,
    103364, 62341, 279467, 111659, 123235, 50300, 123466, 244816, 211966, 146534, 139968, 229815,
    113272, 113299, 238388, 266535, 304284, 81615, 44315, 210576, 324173]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [204284, 35862, 49, 25307, 74519, 58959, 47096, 20486, 28427, 91173, 185611, 60284, 207898,
    212484, 8546, 51679, 28359, 130963, 204584, 95485, 76734, 39517, 45706, 35223, 171819, 198672,
    26393, 138200, 70414, 237453, 218102, 244401, 248638, 154781, 987, 29127, 261071, 190591,
    80736, 175160, 166508, 85523, 85625, 122335, 28889, 180378, 191427, 245688, 54365, 212626,
    193370, 158378, 97326, 221772, 40315, 123466, 96667, 167256, 130526, 26931, 211966, 146534,
    280293, 318215, 277542, 322120, 311108, 246990, 313013, 323351, 44315, 262597, 149764, 263134,
    130752, 210576]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [35092, 16, 58958, 35862, 8145, 25425, 69953, 47117, 27459, 70257, 212484, 154323, 76739,
    277969, 130963, 95475, 51702, 28375, 8546, 51871, 211194, 204303, 109833, 163205, 70274,
    237453, 269025, 20500, 39446, 138154, 207898, 70449, 9265, 20451, 8563, 48032, 74724, 248638,
    185048, 110012, 237494, 59489, 150845, 271489, 118964, 28323, 184063, 47598, 52065, 1051,
    52588, 21120, 510, 184478, 31793, 59702, 151189, 22186, 180378, 29010, 222414, 60377, 92807,
    145452, 228315, 122334, 28889, 266414, 53532, 54526, 26670, 26703, 79400, 2756, 304495, 41004,
    146534, 32110, 110282, 131134, 39607, 85356, 45979, 85625, 9099, 151782, 1653, 245919, 151277,
    207407, 219545, 231339, 175305, 29795, 124719, 37564, 206128, 62327, 62341, 62370, 249518,
    143596, 77694, 11479, 123466, 117344, 244816, 204341, 130526, 13507, 71157, 112561, 145884,
    158800, 239940, 207019, 101024, 152680, 119294, 87177, 41829, 61851, 210064, 165617, 260522,
    270351, 236443, 293556, 304284, 153457, 114575, 189623, 266188, 237252, 90135, 76587, 57945,
    141024, 68465, 302171, 121229, 161946, 74116, 44886, 211745, 259037, 276240, 115262, 38565,
    221274, 156141, 230658, 221417, 45304, 205861, 301661, 212477, 234748, 295894, 74474, 69673,
    192562, 213341, 269009, 271023]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [58974, 51563, 25236, 49823, 38709, 76646, 36348, 198454, 470, 8492, 213071, 30028, 116013, 740,
    70095, 79237, 50740, 279991, 36205, 21098, 118184, 150850, 104595, 59719, 211202, 1228,
    222385, 165851, 232113, 25388, 70240, 54437, 241926, 111027, 167256, 154154, 73027, 87122,
    56038, 259662, 75583, 12889, 155390, 307232, 47865, 321767, 291568, 301572]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [25236, 51563, 74519, 118152, 76646, 36348, 95151, 49823, 8492, 198454, 213071, 30028, 116013,
    36627, 239919, 70641, 25388, 224069, 204596, 279991, 36205, 39517, 35541, 45709, 50740, 70240,
    166088, 211202, 228871, 21098, 23059, 163377, 104595, 52479, 53124, 1228, 54437, 232113,
    83170, 172615, 96855, 14018, 56038, 259662, 75583, 47865, 260187, 262597, 296441, 165280,
    207881]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [25236, 118152, 74519, 47096, 59081, 28844, 203218, 8492, 95151, 198454, 36627, 239919, 52225,
    20308, 185611, 189186, 279991, 230680, 28578, 39517, 229250, 119825, 116003, 129308, 104595,
    9065, 39848, 59721, 8988, 228871, 21098, 222385, 54437, 163377, 219424, 87122, 28471, 263655,
    198648, 26077, 53124, 987, 151229, 1627, 246236, 77513, 80506, 80620, 83168, 175506, 50300,
    63462, 146431, 211966, 224680, 199402, 313726, 44230, 142080, 213296, 295929, 123027, 32201,
    211116]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [204284, 25236, 58974, 74519, 28844, 8492, 47096, 27264, 228184, 198454, 20308, 118184, 185611,
    229250, 204596, 25388, 28471, 142662, 150850, 263655, 198648, 39517, 1228, 165851, 219424,
    129308, 145676, 39848, 26077, 59719, 53124, 178947, 222385, 152103, 175506, 50300, 63464,
    154154, 211966, 307232, 291568, 227166, 243676, 213296, 295929]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [204284, 69918, 20114, 94130, 74519, 35862, 8145, 25425, 198454, 47096, 28427, 28844, 47117,
    115924, 36627, 91150, 20308, 109833, 8349, 510, 70257, 51909, 154323, 204303, 219203, 70282,
    51871, 192658, 20537, 8546, 31688, 130963, 95475, 28323, 51679, 51702, 424, 211194, 70430,
    70140, 102555, 60228, 102753, 8267, 8492, 123772, 142662, 163205, 52225, 207898, 150907,
    185611, 120316, 129308, 246008, 237453, 145438, 95941, 150850, 189186, 74724, 263655, 248638,
    95202, 168115, 222639, 128239, 229250, 8563, 145204, 28889, 38907, 9441, 150845, 145676,
    10058, 21120, 39848, 8988, 53124, 223835, 145452, 45957, 122335, 79400, 222414, 100731, 21650,
    48510, 110012, 987, 198672, 228315, 39517, 95300, 77926, 110581, 122066, 205025, 242142,
    213672, 29020, 219424, 54526, 224359, 62116, 208281, 36978, 83168, 221772, 13374, 11479,
    198648, 60008, 1051, 70873, 9065, 230680, 26077, 131134, 151189, 85625, 28578, 116365, 1627,
    22186, 1661, 178947, 204464, 29185, 297688, 196413, 11095, 95736, 63066, 222385, 10134,
    151494, 246350, 188334, 172323, 95500, 217704, 104976, 163613, 169324, 219660, 118765, 37390,
    237098, 240942, 222640, 206110, 29795, 55936, 221625, 72129, 37564, 3915, 86593, 2756, 143828,
    175506, 143596, 257751, 208220, 165551, 50300, 123466, 63462, 244816, 152517, 138792, 211966,
    158800, 221925, 214039, 220230, 139968, 220256, 125981, 209584, 246817, 279723, 187410, 73816,
    313390, 291167, 57060, 16655, 313726, 184881, 57603, 293556, 304284, 153457, 295957, 227166,
    259037, 245764, 243676, 216007, 270819, 257363, 213296, 221343, 312081, 162699, 324173, 19497,
    150386, 32201]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 69953, 58974, 27264, 51966, 93268, 20451, 109813, 70449, 52445, 45706, 183660, 110282,
    29127, 165851, 80750, 49442, 82866, 59719, 36210, 266414, 30173, 77274, 117248, 154154, 81615,
    123027]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [16, 76739, 25236, 115886, 76715, 93268, 171824, 75029, 116003, 203226, 223967, 94156, 49442,
    266589, 47598, 70449, 84864, 59081, 32361, 85225, 110282, 59721, 9864, 257429, 54437, 165851,
    80506, 77274, 62209, 55093, 87274, 194309, 146431, 41004, 56437, 140108, 220830, 270351,
    81615, 17139, 95613, 295929, 19199, 123027, 301661]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [16, 27264, 70202, 20403, 51966, 35515, 91122, 205989, 47598, 75029, 203226, 223967, 84864,
    25363, 49442, 266589, 45706, 70449, 25695, 1451, 80750, 59081, 82866, 96184, 101682, 36210,
    165851, 80506, 30173, 77274, 54581, 157858, 13203, 97187, 207143, 2689, 87274, 208569, 117248,
    194309, 4152, 299857, 193516, 146431, 41004, 140108, 220830, 270351, 81615, 17139, 263613,
    95613, 295929, 19199, 123027]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [58974, 27264, 58959, 32662, 70202, 82747, 109813, 75029, 20403, 204584, 9903, 205989, 91122,
    203226, 92390, 84864, 1451, 204640, 29599, 59061, 28455, 28594, 21109, 166508, 25695, 110142,
    165851, 80750, 49442, 28359, 47598, 45706, 82866, 154781, 59719, 47355, 36210, 77473, 40104,
    2374, 213128, 71888, 231496, 62228, 317467, 87274, 117248, 223461, 154154, 113884, 270351,
    123027]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [204284, 203122, 20114, 58959, 74519, 8145, 58974, 47096, 82747, 109813, 198454, 8349, 20308,
    31688, 28427, 20403, 20486, 27264, 219203, 8546, 28844, 27453, 47117, 70257, 91150, 211194,
    70282, 8367, 91173, 102555, 154323, 510, 185611, 192658, 207898, 51679, 59061, 20734, 77046,
    51702, 70430, 60228, 218102, 142819, 204584, 70140, 28359, 45706, 130963, 237453, 189186,
    205989, 28455, 70414, 171819, 120316, 26393, 20274, 70051, 94156, 150850, 95202, 168115,
    229250, 29127, 248638, 154781, 10058, 71680, 987, 198672, 39517, 36366, 178981, 110012, 59719,
    156844, 180378, 11682, 54365, 242142, 33352, 51172, 116773, 48510, 25695, 31912, 33234,
    230680, 118235, 85625, 122335, 116253, 77926, 36210, 3366, 189223, 165851, 213672, 219424,
    72683, 208281, 80750, 167256, 154154, 70873, 166508, 151176, 26077, 47355, 151189, 28889,
    21770, 151989, 297688, 245688, 11093, 144983, 222385, 71387, 10134, 40104, 2374, 71876, 79400,
    224359, 116297, 104705, 141525, 191445, 217704, 104976, 219660, 37390, 237098, 211258, 179096,
    12070, 86477, 54922, 158378, 299021, 124421, 221772, 86593, 117248, 194318, 279467, 40851,
    123466, 62599, 96667, 260538, 152517, 211966, 146534, 249608, 300682, 122681, 15407, 214039,
    309266, 242768, 92013, 308750, 240699, 139968, 15634, 209584, 238388, 311819, 238414, 126072,
    212693, 279334, 119381, 254929, 223560, 246990, 244481, 291167, 57060, 57516, 304284, 44315,
    220868, 284038, 322149, 255512, 149764, 263134, 90137, 210576, 318415, 101606, 127952]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [16, 94130, 25307, 69953, 206559, 76734, 49, 49823, 25388, 95485, 20500, 20451, 192687, 118184,
    194189, 282542, 1228, 70623, 104533, 92390, 1393, 1653, 119859, 144204, 193370, 26931, 204303,
    150845, 3400, 213128, 80600, 152103, 212626, 225015, 224859, 249940, 86694, 318215, 209616,
    16069, 240793, 212477]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [16, 69918, 25425, 94130, 69953, 35862, 76734, 123772, 95475, 20500, 25307, 118184, 145438,
    8267, 80800, 104533, 20451, 204303, 145204, 1228, 118964, 219167, 25388, 74724, 263655,
    150845, 198648, 110486, 30083, 29010, 144204, 11479, 244816, 220256, 227166]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [69918, 94130, 35862, 76734, 91122, 123772, 25307, 8267, 206559, 25608, 31951, 246012, 204640,
    9441, 59205, 204303, 82866, 1451, 110238, 145438, 32662, 28594, 263655, 150845, 92390, 53124,
    80800, 282542, 70623, 23064, 63224, 198648, 21109, 21139, 1627, 118964, 3400, 95736, 63066,
    29562, 229109, 213128, 151494, 219167, 214195, 144204, 71888, 62116, 169324, 62228, 128358,
    193370, 175370, 223461, 221925, 220230, 43430, 246817, 113884, 234064, 227166]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [69918, 207114, 94130, 49, 25307, 76734, 192687, 206559, 95485, 118527, 25608, 180594, 118184,
    28706, 194189, 82866, 136059, 1451, 246012, 31951, 282542, 1228, 104533, 92390, 1479, 204640,
    80800, 9441, 213128, 80600, 193370, 59205, 25388, 263655, 157557, 21109, 110060, 85523, 10014,
    29562, 214195, 62116, 112184, 23438, 35721, 212626, 30429, 55329, 4346, 224859, 249940,
    221925, 34623, 287782, 205443, 43430, 246817, 280901]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [204284, 25307, 92301, 25294, 203122, 58959, 25344, 35565, 47096, 49, 25368, 70027, 102555,
    25388, 28359, 35846, 76681, 45706, 51156, 198487, 141206, 91173, 198538, 79669, 28403, 25587,
    28455, 27453, 100208, 70216, 59125, 76698, 35212, 20486, 20500, 25564, 142819, 94156, 70378,
    120316, 213525, 20757, 142166, 204543, 9030, 121703, 171819, 39338, 214128, 59286, 173662,
    115946, 25741, 154514, 36366, 85291, 244401, 8660, 138215, 28683, 92707, 48510, 178981, 9936,
    116773, 47355, 91479, 50139, 9109, 28889, 156844, 33234, 118235, 136585, 110331, 9318, 85510,
    207718, 110384, 20893, 96012, 235883, 76983, 222635, 60265, 116089, 138200, 1549, 32909,
    224184, 154781, 91313, 85523, 47439, 191159, 33689, 39725, 1393, 21139, 198660, 192776,
    123868, 1228, 204584, 180808, 60354, 60465, 92488, 151188, 85451, 145295, 198791, 102414,
    217207, 59752, 137933, 59719, 27413, 131111, 30033, 197042, 212104, 54304, 54365, 180646,
    174858, 205025, 53443, 285102, 53026, 181976, 1718, 144314, 143110, 104565, 11682, 77941,
    138303, 279489, 11056, 131215, 284792, 36781, 33352, 216891, 190591, 29562, 216388, 271240,
    2298, 71387, 30083, 165851, 146112, 34027, 218555, 198098, 229540, 261088, 30139, 169022,
    53624, 120529, 91292, 110983, 265554, 219713, 219630, 36954, 191445, 169329, 240942, 105041,
    63146, 214443, 3696, 2631, 212626, 55078, 51172, 239442, 77674, 96603, 111691, 205110, 224859,
    244779, 214189, 137169, 216290, 141485, 288993, 207176, 76185, 311361, 3252, 26173, 234925,
    151989, 157775, 229499, 222387, 71342, 168960, 26603, 10442, 259141, 276510, 29295, 204178,
    40590, 229325, 30209, 154078, 261590, 175319, 116975, 111385, 166740, 35336, 54747, 91613,
    112152, 169575, 237096, 71550, 223685, 29352, 136831, 93464, 3617, 204809, 103247, 249423,
    237742, 30440, 111027, 128433, 158607, 54024, 13314, 179133, 80736, 282753, 175506, 194318,
    80993, 147094, 235077, 107888, 257751, 119254, 78192, 252779, 236968, 191421, 102127, 130579,
    130596, 169638, 211958, 211925, 86178, 266414, 263735, 63075, 26643, 166694, 152213, 230903,
    168858, 185158, 199508, 165764, 96411, 129984, 208501, 12098, 131662, 55001, 124685, 124414,
    206155, 204689, 276759, 286382, 146347, 86595, 212186, 40666, 40687, 83722, 12314, 103390,
    261657, 102996, 236089, 244763, 147104, 219479, 143592, 163944, 63464, 175682, 4322, 80775,
    167256, 156705, 173529, 33950, 152540, 120784, 111889, 27940, 41078, 21751, 85675, 119007,
    71942, 23215, 158355, 97292, 199266, 3993, 223081, 283550, 152517, 311608, 164007, 71157,
    272372, 154154, 249608, 41066, 12709, 22058, 271088, 283371, 261724, 261737, 30782, 132214,
    261753, 208726, 139215, 167385, 284298, 261782, 105690, 166832, 312461, 258893, 208799,
    223949, 244844, 296086, 261843, 64639, 64674, 14563, 293100, 147762, 261884, 214816, 64790,
    236450, 298521, 208953, 181163, 322702, 261929, 193548, 327791, 280609, 65088, 108171, 46544,
    250114, 318894, 264084, 309417, 30952, 316093, 327585, 290251, 316124, 291456, 65315, 108242,
    106221, 159642, 194731, 261961, 322088, 24203, 212662, 259718, 130047, 213170, 233342, 254632,
    198208, 303933, 15594, 262094, 301138, 242790, 262118, 279617, 118814, 143300, 209424, 309543,
    299101, 42871, 274718, 242838, 196625, 274760, 43125, 6367, 196664, 15634, 319122, 246775,
    56584, 259840, 264314, 88613, 113184, 113231, 215220, 193062, 280885, 280901, 318215, 293350,
    260649, 250546, 326413, 6781, 133535, 192241, 329018, 193392, 6816, 192332, 279226, 256566,
    195204]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [143345, 220660, 164701, 260586, 173133, 255031, 177421, 262336, 299432, 31246, 67538, 229933,
    182772, 89095, 262374, 262396, 262405, 217375, 296313, 244678, 286849, 67702, 217785, 220733,
    119939, 195494, 235931, 265943, 251169, 275236, 260592, 76496, 319179, 209979, 262489, 73933,
    228673, 210014, 304795, 7435, 317688, 266385, 263335, 255188, 142644, 262505, 313355, 261214,
    153406, 89648, 119473, 7572, 157215, 233986, 311911, 44261, 89852, 177521, 187616, 235871,
    260149, 220874, 67978, 134407, 187673, 288730, 277223, 294048, 260201, 296336, 296364, 179849,
    284054, 161705, 322155, 279959, 262566, 262597, 134566, 24755, 31303, 222837, 202061, 130752,
    90137, 202286, 262675, 31410, 278836, 98934, 210410, 190319, 262746, 296412, 115144, 297416,
    212842, 262783, 18214, 221173, 313163, 68791, 38464, 192392, 18346, 262835, 262874, 106838,
    262931, 326443, 262947, 173423, 279018, 128853, 290644, 127755, 324344, 290116, 285974,
    296460, 183351, 81802, 263045, 282471, 296479, 180150, 178662, 32201, 263078, 90959, 256935,
    221482, 183462, 127952, 293909]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [16, 20138, 84740, 8140, 49823, 28436, 20310, 27264, 123713, 59205, 20274, 33435, 20451, 115810,
    31665, 192683, 32313, 470, 118951, 33448, 95485, 70535, 39211, 31740, 120419, 188996, 185596,
    82267, 8491, 31688, 8367, 51712, 163169, 47303, 184400, 39379, 82869, 35223, 150850, 701,
    102335, 51702, 93306, 145194, 185657, 8339, 189806, 145256, 157540, 115787, 144407, 236043,
    100237, 95960, 28624, 175190, 121992, 293032, 108599, 9224, 135322, 103117, 405, 76833,
    141262, 103090, 82938, 138226, 75964, 26393, 110269, 1098, 59965, 21490, 59809, 123107,
    218655, 70623, 28427, 70766, 151176, 75048, 1463, 21048, 155207, 112371, 211308, 107987,
    103040, 77815, 21120, 110060, 1302, 84875, 35892, 171938, 39787, 52492, 82427, 21410, 45839,
    248349, 4811, 246041, 11651, 194156, 29183, 235722, 85809, 80868, 146905, 204760, 192807,
    33759, 37328, 36902, 62390, 97362, 51227, 2818, 61665, 131713, 21985, 232488, 123466, 222371,
    130805, 263162, 147260, 46454, 62826, 175753, 104886, 246171, 40372, 87096, 116326, 35263,
    232075, 35643, 1479, 27588, 52426, 173776, 218247, 173515, 280380, 235702, 141470, 208124,
    189882, 80588, 96099, 240141, 248683, 52946, 198436, 11055, 77464, 33697, 172220, 245688,
    237051, 242142, 261071, 71270, 129839, 230457, 206058, 288980, 30064, 136254, 40510, 54459,
    266612, 243940, 151546, 53049, 29581, 1857, 137805, 152101, 232056, 53593, 157854, 241349,
    179078, 111250, 190731, 310024, 54570, 35969, 47381, 116498, 30239, 276309, 151285, 184450,
    104683, 217318, 55012, 211384, 72781, 248723, 37520, 63812, 124927, 244023, 53952, 55214,
    29883, 87261, 183754, 23526, 87297, 111629, 107881, 214397, 54052, 83753, 232569, 54070,
    237758, 4200, 63360, 207332, 75550, 23573, 116685, 158658, 83762, 152428, 12460, 63488,
    158718, 27907, 236997, 97567, 76331, 83313, 97642, 41515, 105727, 159091, 105803, 225332,
    139383, 78312, 105886, 169821, 264048, 14766, 244883, 293207, 264147, 109226, 32616, 280810,
    125909, 319876, 275778, 177181, 319421, 295806, 317620, 81559, 263305, 188720, 273649, 48223,
    28206, 142775, 114402, 89819, 161651, 220914, 291794, 296601, 264704, 134543, 227096, 149741,
    134611, 68867, 179992, 309370, 165231, 212857, 294816, 101358, 312717, 282367, 115499, 178628,
    171611, 210905, 285838, 203010, 173589]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [36308, 35119, 20188, 25474, 69932, 8163, 219203, 69955, 28292, 116, 79237, 95940, 91129,
    115906, 280074, 154027, 206, 206320, 25808, 131003, 70140, 147, 35541, 240058, 211151, 351,
    39276, 190764, 203294, 150787, 95819, 109945, 71187, 39747, 52625, 96016, 263434, 49462,
    123772, 59532, 70887, 46206, 1561, 145686, 2083, 129117, 84952, 2324, 206638, 80600, 53077,
    11271, 23216, 55133, 117241, 87045, 175743, 37076, 172638, 280981, 262194, 179894, 310333,
    211745, 243647, 173375]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [69955, 31656, 218, 35171, 8163, 27459, 69946, 20301, 28292, 9085, 58974, 70140, 91129, 79237,
    25808, 74683, 190764, 84795, 131003, 35541, 39276, 110245, 96016, 206638, 95819, 71187, 39747,
    39573, 212524, 85592, 33323, 12415, 37076, 145551, 74850, 116140, 211202, 1561, 194189, 1910,
    100736, 100489, 92749, 91234, 52971, 100549, 55804, 175305, 23216, 245439, 36940, 30328,
    173901, 111521, 55133, 131887, 197644, 50879, 81064, 21603, 87045, 40348, 175743, 271919,
    263884, 323291, 106152, 148098, 126172, 262194, 121859, 272973, 89666, 293572, 290484, 262620,
    34817, 114865, 263578, 243541, 310333, 99188, 211745, 264945]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [36304, 115850, 351, 66, 69953, 219203, 28844, 20301, 206559, 35171, 104143, 316, 70282, 9085,
    95940, 58974, 118609, 69946, 51593, 190764, 29127, 35541, 39276, 74682, 184433, 136059,
    196332, 21459, 96016, 49462, 85592, 120645, 110245, 129117, 122522, 151126, 39573, 212524,
    194189, 93409, 207998, 178947, 3308, 138263, 136103, 122376, 53065, 100549, 181954, 100391,
    146983, 108857, 230847, 96455, 249389, 111521, 131887, 138720, 107716, 175743, 271919, 147273,
    172638, 140304, 262194, 89666, 325679, 210576, 69522]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [36308, 69875, 35119, 25474, 219203, 28844, 206559, 351, 50741, 70282, 280074, 95940, 8327,
    104143, 69955, 25808, 118609, 51593, 115906, 206320, 79237, 136059, 69946, 190764, 196332,
    276355, 316, 145520, 120645, 58974, 8319, 59532, 247960, 70887, 151319, 212524, 2083, 129117,
    138263, 165515, 119015, 53065, 54554, 100549, 181954, 23216, 230847, 96455, 271919, 172638,
    280981, 262194, 296610, 69522]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [16, 36304, 84740, 31656, 66, 49823, 69953, 58974, 27264, 115850, 20310, 28436, 154027, 33413,
    69946, 31688, 35171, 20451, 92342, 51702, 20301, 470, 35541, 70282, 115810, 28844, 8449,
    211194, 8491, 35223, 20274, 95485, 38709, 70140, 150850, 39276, 74724, 8951, 123853, 26393,
    95819, 168673, 110245, 29127, 118184, 100237, 293034, 151176, 27700, 178947, 79206, 85592,
    59965, 259544, 155207, 28427, 92392, 39573, 31912, 116140, 1098, 135942, 85809, 97362, 12439,
    183773, 32313, 76833, 39747, 116326, 212081, 70785, 52492, 135346, 52946, 33697, 237055,
    71272, 245919, 75386, 243940, 128256, 173901, 211384, 72773, 232412, 158378, 237758, 4200,
    138720, 83762, 96667, 107987, 97567, 271919, 156533, 93797, 59809, 71672, 123880, 212524,
    213658, 242142, 261071, 271453, 53049, 152101, 54541, 146905, 53593, 47761, 191237, 35969,
    100391, 33759, 116498, 230839, 93660, 169360, 248723, 111521, 13310, 193370, 53952, 143166,
    96515, 62327, 2816, 158658, 87067, 139906, 186835, 133349, 88567, 242870, 280293, 240885,
    310636, 275778, 260553, 264417, 295798, 326705, 263305, 259946, 155750, 118426, 118439,
    293555, 161651, 262649, 149764, 265210, 134659, 153666, 99188, 295690, 19211, 45304, 275675,
    285838, 173589]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [28292, 230, 76739, 91129, 192683, 185596, 236043, 27459, 123713, 31740, 82869, 185657, 121992,
    145194, 31665, 202, 218, 118556, 75964, 110269, 28322, 36632, 130985, 135322, 103117, 103040,
    82267, 211202, 123107, 48569, 221536, 21048, 151660, 62826, 175753, 246171, 71187, 110060,
    1463, 52426, 194189, 70623, 175190, 118980, 29183, 80868, 230457, 151546, 232056, 204760,
    61131, 208089, 104683, 108857, 30328, 93496, 230500, 51227, 12415, 184206, 152412, 123466,
    147260, 236997, 40372, 87096, 94919, 186921, 235823, 298151, 319421, 262194, 121859, 149741,
    282367, 295523, 39078, 244364, 171611, 210905]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [25425, 28292, 230, 51563, 76739, 173481, 70173, 91129, 27459, 236047, 192629, 168006, 51790,
    82869, 221536, 9475, 202, 102643, 80457, 118614, 197554, 109775, 28322, 36632, 36384, 198018,
    110282, 211202, 48569, 175190, 197087, 21603, 307568, 82267, 39525, 74829, 52426, 1653, 23002,
    193690, 230457, 214086, 137016, 266712, 22673, 199116, 184206, 147173, 244816, 12481, 154409,
    122185, 87096, 298151, 259875, 239617, 126072, 126084, 140304, 240358, 121859, 260832, 44314,
    251255, 294208, 282367, 295523, 244364]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [8140, 219203, 36460, 173481, 192683, 8546, 236043, 318, 237453, 70173, 102643, 51790, 185611,
    77046, 109775, 8367, 1479, 80457, 510, 60284, 103107, 75798, 228184, 76734, 36384, 218102,
    185657, 194189, 21442, 168804, 180378, 168006, 110002, 217979, 122335, 70623, 39525, 987,
    234909, 1653, 50186, 222199, 23002, 172220, 245688, 93446, 189206, 214086, 116457, 26622,
    53065, 181954, 151285, 137016, 225015, 266712, 123466, 147173, 12481, 122185, 249940, 142002,
    259875, 209616, 37981, 277542, 16069, 313013, 126973, 210576, 282367, 210804, 156244]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [8140, 219203, 351, 33435, 59205, 192687, 206559, 36460, 236043, 237453, 70535, 70173, 102643,
    316, 82869, 185596, 109775, 121992, 1479, 173481, 82267, 185657, 75798, 76734, 194189, 21048,
    75964, 110269, 135322, 103117, 141262, 74850, 122335, 282542, 175190, 129117, 130805, 86694,
    172638, 110060, 1302, 52426, 70623, 29183, 172220, 245688, 207088, 129839, 155220, 144199,
    232056, 53065, 61131, 181954, 151285, 108857, 137016, 249389, 51227, 147260, 236997, 37078,
    22817, 142002, 250606, 188720, 114402, 126973, 210576, 282367, 115499, 171611]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [36304, 8140, 66, 58974, 154027, 115850, 27264, 69946, 33413, 35171, 173481, 20310, 28427,
    118527, 109775, 192658, 206559, 95485, 316, 59061, 75798, 219203, 51593, 31688, 33435, 70051,
    59205, 192687, 207898, 51702, 8367, 70414, 76734, 102643, 36460, 8919, 20274, 70173, 32313,
    237453, 93306, 8349, 236043, 85253, 213085, 121992, 20301, 35223, 70430, 70140, 28844, 70257,
    28706, 31937, 205989, 28480, 288313, 184433, 150850, 136059, 1903, 194189, 70282, 180594,
    185657, 151176, 116068, 168119, 77046, 282542, 135322, 29127, 95819, 293032, 21109, 166508,
    1479, 39517, 26393, 181665, 103107, 180378, 10134, 76833, 79206, 25695, 26077, 8951, 85592,
    122335, 9021, 259544, 54623, 39525, 102604, 21120, 93361, 59572, 987, 234909, 1337, 198672,
    70831, 243940, 155228, 71888, 152103, 141262, 31912, 82425, 96052, 213658, 61308, 11093,
    242142, 214086, 271453, 75384, 136105, 213128, 80600, 212575, 53065, 100549, 228340, 96372,
    191237, 181954, 151285, 108857, 208184, 141525, 234953, 100680, 199807, 163845, 54727, 217704,
    112184, 212618, 11436, 72036, 230847, 137016, 211384, 63203, 249389, 13919, 83762, 151668,
    130805, 86694, 172638, 93797, 39747, 77811, 205887, 110060, 212089, 123880, 116140, 212524,
    70623, 70626, 29183, 26470, 93584, 61929, 276488, 245688, 207088, 155207, 129117, 71272,
    189206, 154920, 235735, 61102, 40104, 26622, 151546, 86246, 53593, 166541, 100391, 116297,
    218228, 158236, 218122, 191463, 104976, 219660, 204796, 95369, 211258, 184965, 179096, 12070,
    93660, 2589, 263796, 55113, 193370, 97326, 124421, 36226, 225015, 214468, 105230, 213157,
    117278, 51227, 79295, 138720, 123466, 96667, 147173, 144551, 12439, 26931, 111808, 63488,
    271919, 249940, 146534, 33957, 93779, 208357, 307796, 214039, 309266, 242768, 229855, 211468,
    275778, 213016, 177093, 209616, 117568, 37981, 260553, 220581, 136012, 291167, 201556, 320600,
    161336, 212746, 251185, 73951, 263320, 313013, 57516, 114492, 313076, 288739, 270584, 253333,
    68620, 128794, 175094, 303404, 210488, 38438, 210576, 101953, 202797, 108440, 19211, 275675,
    210799, 253166, 74370, 127912, 101606, 210960]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [81903, 74519, 84740, 207114, 49823, 115810, 38709, 31656, 20451, 35541, 470, 9085, 241820,
    163284, 351, 51792, 185596, 8491, 100237, 74850, 32926, 116326, 75048, 21490, 135942, 120692,
    245919, 118762, 158658, 118184, 70535, 141242, 27700, 52492, 207984, 21048, 1098, 231993,
    33697, 144497, 232056, 199207, 33759, 116498, 191332, 23438, 54070, 62453, 37078, 280293,
    295798, 272963, 114402, 142104, 167078, 162108, 18578, 171611]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [20114, 81903, 84740, 74519, 115810, 49823, 31656, 20451, 38709, 51790, 8546, 35149, 35541,
    185611, 229186, 51623, 211194, 51679, 92342, 39859, 163284, 80457, 219424, 36384, 100237,
    110002, 217979, 70486, 60284, 168804, 104533, 37078, 91150, 118184, 510, 8449, 92390, 116326,
    230680, 74829, 71680, 27700, 207984, 236934, 135942, 71876, 47761, 33759, 13960, 223103,
    122185, 280293, 142002, 126072, 170614, 259946, 155750, 44315, 68342, 263134, 18578, 210804,
    212477]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [20114, 84740, 74519, 207114, 192644, 35149, 31656, 47117, 51790, 8546, 25608, 8373, 82866,
    109813, 49475, 185611, 229186, 130963, 36384, 51679, 94163, 510, 39859, 214195, 219424, 91150,
    25808, 230680, 110002, 141236, 253525, 168804, 104533, 77473, 120692, 168006, 118184, 189186,
    92390, 52597, 74829, 217979, 74850, 71680, 1451, 27700, 76022, 39607, 203430, 85840, 231278,
    208281, 54801, 23438, 204826, 12136, 30429, 219684, 55329, 13961, 50300, 223103, 105393,
    34623, 205443, 43430, 246817, 170614, 260143, 68342, 252391, 210804, 210880]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [69879, 20152, 81903, 74519, 207114, 47117, 51679, 8373, 115810, 25608, 118604, 185611, 104143,
    91150, 192644, 25808, 39880, 59399, 219424, 50806, 70535, 217049, 32389, 52050, 71680, 141236,
    9129, 54554, 158658, 185596, 116326, 27679, 198773, 1451, 48568, 253525, 116127, 21048,
    203430, 135942, 85840, 120692, 232056, 199207, 196929, 92852, 116535, 13840, 13961, 111675,
    223103, 210804, 210880, 258695]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [36304, 35119, 8140, 207114, 66, 58974, 69946, 115850, 28427, 75798, 118527, 219203, 59061,
    25474, 8373, 115810, 20310, 316, 206559, 51792, 59205, 20274, 351, 51593, 33435, 20451,
    192687, 28480, 31665, 109812, 185596, 32313, 8339, 50741, 102643, 236043, 28844, 76734, 85253,
    94458, 136059, 70430, 237453, 28706, 145256, 184433, 185657, 213081, 50806, 121992, 288313,
    32389, 247960, 31937, 253922, 163284, 104143, 151176, 194189, 8367, 405, 70282, 25808, 25446,
    59192, 8491, 217049, 166508, 1477, 93409, 207984, 135322, 29127, 175190, 35223, 9224, 168119,
    70535, 293032, 253517, 151126, 76833, 21109, 141262, 232075, 75048, 71672, 144180, 26393,
    163233, 21490, 21120, 25695, 70831, 21410, 1627, 21048, 207088, 129117, 243940, 181954, 33759,
    151285, 234953, 100823, 33185, 157557, 27679, 31912, 74850, 141242, 116140, 70716, 123107,
    212524, 276700, 231993, 154089, 213658, 61026, 129839, 157782, 138263, 122413, 40104, 278119,
    232056, 53593, 128256, 53065, 54554, 100549, 96372, 100391, 54635, 108857, 120719, 208184,
    11395, 163845, 217704, 23438, 212618, 11436, 80957, 232569, 147260, 62826, 86694, 172638,
    116326, 77811, 102604, 168278, 110060, 84875, 234909, 253525, 29183, 26470, 248683, 52946,
    93584, 61308, 245688, 135942, 110643, 155207, 50969, 246089, 75384, 213128, 212575, 122376,
    54541, 166541, 10218, 47381, 72682, 116297, 146983, 30239, 288706, 216406, 124259, 71988,
    11345, 54727, 191463, 217531, 112184, 191332, 80674, 23449, 211258, 36972, 230847, 217318,
    93660, 211384, 249389, 119900, 193370, 244023, 131886, 239429, 97326, 124421, 138961, 221772,
    3975, 46345, 23526, 63333, 83753, 117274, 207332, 111675, 158658, 214515, 22734, 124782,
    111172, 63488, 26975, 22806, 158718, 27907, 249940, 24154, 307796, 324973, 254669, 209366,
    81524, 125978, 205443, 66687, 295314, 265440, 117568, 295798, 262194, 326705, 136012, 190147,
    289452, 136490, 268562, 308280, 270122, 267441, 57178, 260623, 251185, 188720, 215538, 7520,
    114402, 190216, 167654, 89819, 308002, 127301, 253333, 167078, 300074, 101260, 175094, 303404,
    162108, 102505, 101358, 210576, 247550, 296610, 74370, 171611, 127912, 309830]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [69875, 81903, 69955, 32693, 470, 241820, 36534, 80401, 123713, 145122, 79237, 197445, 115787,
    118951, 206320, 245077, 1463, 39880, 70051, 145520, 82197, 95485, 190764, 39352, 59532, 75964,
    104683, 118762, 27264, 115906, 59809, 92392, 59765, 85385, 110269, 9579, 103117, 22301, 30064,
    37204, 2324, 146905, 119015, 41645, 196929, 35969, 116498, 166722, 240561, 29740, 137946,
    116571, 72781, 107834, 34290, 248723, 271919, 104886, 304756, 273291, 165231]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [81903, 49823, 51702, 20301, 192658, 32693, 470, 241820, 82869, 36534, 70140, 95485, 80401,
    93306, 70173, 27264, 115787, 28322, 70051, 245077, 116026, 150850, 282542, 93361, 116052,
    198672, 82425, 75964, 110269, 1098, 2324, 104683, 118762, 93797, 36460, 1302, 1337, 85385,
    9021, 138226, 181665, 198436, 11093, 30064, 37204, 136103, 144497, 41645, 228340, 116498,
    166722, 100680, 29740, 137946, 219660, 137016, 72781, 263796, 87261, 97362, 271919, 229855,
    177137, 281552, 268426]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [69879, 81903, 20152, 25257, 36534, 70140, 184061, 32708, 70051, 39880, 207898, 70414, 70173,
    25608, 192644, 59532, 33413, 95819, 116026, 79206, 987, 82425, 181665, 52455, 27842, 39747,
    93361, 116052, 59573, 1337, 198672, 123880, 85385, 116068, 211205, 48568, 9021, 103107,
    110581, 11093, 242142, 2324, 196929, 122558, 141525, 92852, 29736, 218122, 116535, 219660,
    118762, 116571, 184973, 263796, 13961, 271919, 270584, 234309, 68620, 300171, 202797, 284173]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [8081]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (4,1,2) (7,8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (4,1,2) (5,8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (4,1,2) (3,8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (4,1,2) (-5,8,-5) (1,0,1) R09.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (4,1,2) (-5,8,-7) (1,0,1) R09.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (4,1,2) (-7,8,-7) (1,0,1) R09.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (4,1,2) (-7,8,-5) (1,0,1) R09.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (4,1,2) (-5,8,-1) (1,0,1) R09.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (4,1,2) (-5,8,-3) (1,0,1) R09.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (4,1,2) (-7,8,-3) (1,0,1) R09.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (4,1,2) (-7,8,-1) (1,0,1) R09.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,8,7) (1,0,1) R09.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,8,5) (1,0,1) R09.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,8,5) (1,0,1) R09.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,8,7) (1,0,1) R09.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,4,3) (1,0,1) R09.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,8,3) (1,0,1) R09.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,8,1) (1,0,1) R09.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,8,1) (1,0,1) R09.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,8,3) (1,0,1) R09.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,4,1) (1,0,1) R09.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (4,1,2) (-5,8,3) (1,0,1) R09.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (4,1,2) (-5,8,1) (1,0,1) R09.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (4,1,2) (-7,8,1) (1,0,1) R09.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (4,1,2) (-7,8,3) (1,0,1) R09.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,4,1) (1,0,1) R09.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (4,1,2) (-5,8,7) (1,0,1) R09.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (4,1,2) (-5,8,5) (1,0,1) R09.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (4,1,2) (-7,8,5) (1,0,1) R09.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (4,1,2) (-7,8,7) (1,0,1) R09.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (4,1,2) (-3,4,3) (1,0,1) R09.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (4,1,2) (-1,2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (4,1,2) (0,1,0) (1,0,1) R09.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (4,1,2) (0,1,0) (1,0,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo3.R09.PosY
