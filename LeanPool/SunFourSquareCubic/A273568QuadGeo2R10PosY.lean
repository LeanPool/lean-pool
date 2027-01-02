/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R10Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R10.PosY
/-- Packed bitset 0 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask0 : Nat := sunMask% [
  "ffffff99fdf9111df1ffffff911df3111dff73bff3g12/555ff5999dfbbbbffbffffff115ff1555df53fbf",
  "f3f55df5951ff1g108/9ff9f99ff9ffffffff1f1dfb9f1dfd1f1dff7ffbfbffffff7f19f9ffffff9f9dfbb",
  "fbbfbffffff5ffff97f7fff1f99f9bff9f9ffffffddf9ffd9bbff593dff5fb9ffd9b9ff797dff7bbbfffff",
  "ffffd39ff7ffdff59bdfffbfbffffffff593fff5f7dff5fbffffd39ffd93g111/d5f9f3ddfdff55f9f3fff",
  "9f3dff9f3f5fdff77fbf3ffffff75f9fbddfdff77fff3fffbfbffffffddfffb55fdf75ffdf3f5f9f3d5fff",
  "391f9f599f9fd1119ff1f1ff79119f51f1dff73bbf7ffffff3119f55f5df5151df7bbbbffffffff511ff55",
  "55dfd1f99fff73bf7d55ff5f1f9f1dddffd3bbbf31f19f39119f1111dff73fbf3ffffffbf19f1555dfdfff",
  "fffbbbbffffffff113ff1f55df51f99f1b5f9f1911ff193fff3ffffff9379f35f59fbd7ddff135dff77fbf",
  "3ffffff3359f3g12/bbfbfbg12/575ff71fd9f3bf5df3975ff3f1f9f3bbbbfb9f19f3bf3bf39119f3911df",
  "ff3bff3ffffffb5fbf3d55df791fdf7g12/b33ff7ffffff9f99f3b51ff3911ffb91f9f199fff999d9f91f1",
  "9f39f99f11f9dff73bbf3ffffff7119f15f5ff5151df3bbfbfbg12/555df59f99f9b519f1911ff1dff9f99",
  "f9df99fdbf9df99fbff99f99ffdffffbbffffffffbf99f9dfdffdff9ffbbfbbfbffffffff9ff9dfddfd9f9",
  "9f9bfb9ff9f9ff9ffffff999df9191df13f3ff3f91df1191dfffbbff7ffffff391df15d5df53bfff3bffff",
  "bfffffff93ff17f5df51ffdf1bf1df1991fff93f9f9bbbbff9f19f93f3ffb9599f9f1fdff73bbfbffffff3",
  "119fb5f5dff3f1dfbbbbbfbffffff511ff9f77fffff99f9b599f9919ff991f9f19999f9555df5g18/73bbf",
  "3ffffff3f19f1555df5333ff3bbbbfbfffffff99ff9d55df53f99f1b519f1915ff19ffff99f99fd9999f9f",
  "fffff9bfbfd999dfffbbbfbfffffffdddfdddddfd999dfbbbbbfbffffff999ff9dfddfd9f99ffbf99f9999",
  "ffd91fbf19999ff111bf1ff19f3d55ff55f1dff73bbffffffff333bf3755df5131df3fbbbfbg12/555df53",
  "ff9f1bdb9f9f11ff1fdfdf5fffdfdff5df5ffddffff7ffffd5dg21/d5ff5fd5df7g14/5ff5fdddfdffffff",
  "ffddf5fdfff7b1f9f1bdb9f9755df53f19f3g12/73bbf3ffffff3119f1755ff5b99dfbbbfbfbffffffb11f",
  "f9775dffbf99f1b5fff1ff1ff1ffffff9999f9b119fb9ff9fff119f19f1dfff3bff3ffffffb33bf3d55df5",
  "911df3g13/11ff1f55df5ffb9f1b519f1991ff199fdf1999df9191ff39f1df7995df1199dff7bbff7fffff",
  "f3b1ff1ffffff191df3bbfffbg12/5dfdf51f9df1bdfdf1ffffff99f9f9999df91919f11f1bf39f1ff1111",
  "dff73fbf3ffffff3f19f1d5fff5555df7bbbffbffffff911ff1dd5ff55fddf5fd99f9f11ff1ffffff9b99f",
  "d1f19f71f1fff9119f5113dfffbbfffffffffb99ffd555df5111df7g12/551fff555df5g12/d7dff593f9f",
  "399f9fb91fdf31ff9f391fbf311fdff73fff3g12/ddffff11fdfbbbfbfbffffff11fff355fdf71ff9ffb5f",
  "9f399fffb"]

/-- Packed bitset 1 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask1 : Nat := sunMask% [
  "g25/bfffbg31/bg17/bg15/bg138/dfffffdffdffdffdfffffbg20/dffdg29/dg254/dffffff7g16/77fff",
  "ffdfdff77g16/dfffff7fffff5ffdf7g37/bfdfdffddfffffbg13/7ffdffdfffffffbfbfffffffff3dg11/",
  "dg10/5fff5g18/1fffffb3fffbg25/dg34/5ffffdfffffff1fff9bffffbg12/7ffffbfffffff7fffffffbf",
  "ffffffff7fff7g12/bffbg14/7ffff73ffff3g39/dffddg23/dfdfffdfdg26/dffdfffffffffdfffffbfff",
  "bg18/df9df9dfddg22/dffddd9dfffffffbg31/dfffdg20/dfffff9dfddffdfffffbg28/bg11/9g47/bffb",
  "fb9ff9g41/bfffffffbfffffffff7fffff5fffffffbffffbffffbg17/b9f9ff9g18/7fffffffdfffbfbg17",
  "/9g14/dg11/9g108/bffffbg18/bbfbg11/bg15/dddff9dddffbffbfbffffff9bdg11/ddfffffffffdfffd",
  "fffbg19/bg12/7ffbffffffff7ffff7fffdff9ffdfffffbfbg12/7ffff73ffff3g11/3g271/ddffdg19/bg",
  "12/bff9fffffff9fff9g18/9f9fff9ffdffdddg27/9b9dfffbg22/9f9dg14/bbfffbg14/9ffbffffffd5df",
  "ff7ffbffffffff7ffff7fffffdf5ddg14/93g10/dfddf7fffffff1fffdg24/dffdfff5fdg21/dddfdg18/5",
  "7dg26/dg108/"]

/-- Packed bitset 2 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask2 : Nat := sunMask% [
  "g29/bg31/bg33/bg144/dffdffdffdfffffbg20/dg287/dg35/77g16/dfffff7fffff5ffff7g37/bfdffff",
  "ddg46/dg11/dg128/bg12/7ffffbg60/7ffff7fffff3g42/ddg25/dfffdg28/dg18/bfffbg20/9ff9fffdg",
  "22/dffdffdg65/dfffff9dfddffffffffbg94/9g86/bg17/b9f9ff9g26/dg23/dg14/dg125/bg19/bg13/b",
  "g16/ddff9ddg29/dg38/bg15/bg44/7ffff73ffff3g320/bg33/9f9fffffffffdddg27/db9g27/df9g147/",
  "dffdg28/ddg20/dfdg135/"]

/-- Packed bitset 3 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask3 : Nat := sunMask% [
  "g234/dfffffdffdg11/bg20/dg32/dg254/dg35/77g16/dfffff7fffff5ffdg53/bg176/bffffbg12/7fff",
  "fbg65/73g74/dfffdg28/dffdfffffffffdg139/dfdfffffffffbg97/dg333/bg17/dff9g32/dfffffffff",
  "dfffdg23/bg12/7ffbg20/9g23/7ffff77g16/7g319/dfffdg27/dg32/bbg28/bffdg146/dg53/dg28/dg1",
  "08/"]

/-- Packed bitset 4 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask4 : Nat := sunMask% [
  "g25/bfffbg49/bg154/dfffffdffdg11/bg308/dg32/dfff7g16/dfffff7g48/bfdfdfffdfffffbg19/dg1",
  "9/3g131/1fff9bg17/7g20/bg49/73ffffbg42/ddg25/dfffdg41/dg151/bg97/9g78/bg23/9ffff9g77/b",
  "g219/bg32/7ffbg44/7ffff77g16/7g275/dg19/bg23/9g22/9fffff9ffdffddg29/bg178/dffffffdg46/",
  "d7g27/dg108/"]

/-- Packed bitset 5 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask5 : Nat := sunMask% [
  "g29/bg31/bg17/bg15/bg144/dffdg11/bg308/dg36/7g16/dfffff7fffff5ffff7g37/bfdfffffdfffffb",
  "g27/bfbfffffffff3g118/5ffffdg12/bg38/bg26/bffbg19/7fffff3g39/dffddg25/dg32/dg18/bg27/9",
  "g29/dg11/bg75/bg139/bg17/7fffff7g12/bg23/9ffff9g378/7ffff77ffff7g287/dg19/bg58/ddg29/b",
  "g28/dg149/dffdg29/dg20/d7g136/"]

/-- Packed bitset 6 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask6 : Nat := sunMask% [
  "g17/bg198/9ffdfbg12/9fffffdffdg11/bfbg11/bffffff9ffdg14/dg11/9ffdg242/7ffff7ffffffdfff",
  "f7ffffff7ffff7ffffff75fdfffdfdff77g16/ddg10/dffdfffffffff7fffff5fdfdfffffffffbffffffff",
  "f7fdfdfffffffffbfffffffff5fffdfffffdg19/9g136/bffffbffffffbffbf37ffbfbf7g13/bf7ffffffb",
  "3fff3g35/7bg20/dfbffffffbffbfbbffbfbg17/bffffffbffffbffffff9ffdg26/dff9g13/bg108/dffdf",
  "dffffffbffbg11/dfdfffffffffbg80/3ffff33ffff3fffdf5g11/7g15/dffbg18/bg10/9ffdg269/bfbff",
  "fffffdfdfdfdfdfd9dfdg14/ddg10/9ff9fffffffff9fffd9g11/3ffbf3fffbf3fffff7ffffff7ffbfffff",
  "fff3ffff3ffffff9ffdg20/7ffff7g17/3fdfff5g11/7g41/5g47/7g123/bfffffffff7g15/7fffffff3ff",
  "fff5fff5g19/bg23/9ffffbdfdf9g11/bfffffffffdg20/bbfff9ffffffbbg28/bffdg14/bbfffbg12/9ff",
  "bfbdffffdfffffffffbfbffffffbffdf9fdffffddfdg14/9g11/dffdfffffffff9fff9g12/7fffffdfffff",
  "d7g29/5fffdg18/5dg23/7fffd93fdf3g11/71ffff3dffff7ffffff7ffff3g13/dffff11fdg14/19ffffff",
  "fff7g13/9fffb"]

/-- Packed bitset 7 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask7 : Nat := sunMask% [
  "g17/bg216/dfffffdffdg11/bfbg18/dffdg284/dg30/dfdff7g17/dg11/dffdg15/7g27/dfffffffffbg1",
  "9/dg19/bg136/bffffbffffffbffffb7ffffbg17/7g48/bg80/dg26/dffdg134/bg14/dfdg95/3g11/5g11",
  "/7g37/bg283/bfbg13/dfdfd9ffdg14/dg14/9g26/bffff3fffffbfffff7ffffff7ffbg20/9ffdg20/7fff",
  "f7g77/dg235/bg23/9g21/bfffffffffdg32/bbg28/bg17/bbfffbg17/bg15/bg21/dfdg14/9g14/dfffff",
  "ffffdg28/dg30/dfffdg43/7ffffb3fff3g17/bdffff7ffffff7g18/dffff11fdg14/9bfffffffff7g13/9",
  "ffff"]

/-- Packed bitset 8 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask8 : Nat := sunMask% [
  "g234/dg20/bfbg11/bg24/dg11/dg257/dg11/7g12/dfffffdffff7g17/ddg23/7fffff7g37/bfffffffff",
  "dg29/9g136/bffffbfffffffffbf37g22/7ffffffbbfffbg36/bg32/bg74/dffbg151/dg95/77g10/5g11/",
  "7g331/dfffffdffffbg29/9g17/bg11/bffbf3g11/7ffffff7ffbffffffffbffffbffffffbg23/7ffff7g2",
  "3/7g53/5g171/bg39/dfffdg19/bg23/dffffbffffbg11/bg30/bbfff9g36/bg18/bfffbg33/bg13/9fdff",
  "fffdg16/dg47/dfffffd7g33/dg19/dg23/7ffffb3fff3g12/1fffffdffff7ffffff7g18/dg22/99ffffff",
  "fff7g13/bffff"]

/-- Packed bitset 9 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask9 : Nat := sunMask% [
  "g17/bg216/9fffffdg14/bfbg11/bg36/9g245/7g11/dg11/7g11/75fffffdg22/dg11/dg12/7fffff7g37",
  "/bfffffffff5g29/bg136/bffffbfffffffffbf37g20/bf7ffffffb3fff3g36/bg22/bffffffbffbfbg23/",
  "bg11/bg36/dffbg151/dg90/7ffff33g10/dg11/7g48/9g341/bg28/7ffffff7ffbffffffff3ffffbg30/7",
  "ffff7g23/7g11/7g41/5g171/bfffffffff7g15/7fffffff3fffff5fff5g43/dffffbffffbg11/bg30/bbf",
  "ff9g36/bg18/bfffbg12/dg20/bg13/9g24/dg11/dg12/dg22/dfffffd7g29/5fffdg43/7ffffb3g16/9ff",
  "fffdg11/7g18/dfffff1g16/1bg23/9ffff"]

/-- Packed bitset 10 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask10 : Nat := sunMask% [
  "g17/bg216/dfffffdffdg11/bfbg11/bfffffffffdg29/dg254/dffff7g18/77fffffdfdfff7g16/dg11/d",
  "ffdfffffffff7g31/dg11/bg39/bg136/bffffbffffffbffffb7ffbg17/bf7fffffff3fff3g35/7bg22/bf",
  "fffffbffffbbg22/bffffffbffffbfffffffffdg26/dffdg13/bg120/bg26/bg85/3g11/5g11/7g390/bg1",
  "1/bffff3fffbfffffff7ffffff7ffbffffffff3ffff3fffffffffdg20/7ffff7g17/7g59/dg205/bfffffd",
  "fffdg19/bg23/dg21/bg30/bbfffbg55/bfffbg15/bg17/bg13/bfffffffdfdg14/dg11/dffdfffffffff9",
  "fffdg18/dfffffdg30/dfffdg18/5g24/7ffffb3g16/bfffffdg11/7g18/dfffff1fdg14/1bg23/9ffff"]

/-- Packed bitset 11 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask11 : Nat := sunMask% [
  "ffffff99fffbdbfffbfffffffbg11/bfffbg36/9bg10/bg11/ddg136/dffdg11/bfbg21/dg26/9ff9ffbff",
  "ffbg223/7fff7ffffff5ff9f3ffffffdff9f3ffffff7ffff3ffffff75fffbddfdfff7g16/dg11/dffdfbff",
  "f9ffd5fff3f3fff7f9f9fdf3fdfffffffff1f9f5fffffffffbf7fffffff1fff5fffdf5fdfdg15/3g19/bf7",
  "g13/dfffd3bfbf3g19/bfbf3ffffffbffff15dfdg20/53fffff7fff79ff9fdfffbff91fff1b7fff7ffffff",
  "d3f9f3ffffffdffdffffffff7ffbf7ffffff33fff3g31/7fff79ffdfbbffffff7fff3g12/9ffffbffffffd",
  "g16/bffffffbffffbdffffffffdg14/bg11/bffdffbffffbfffffbg114/bffffbfffbfbfffffffffbfbfff",
  "ffffffbg13/bg36/bffbfbffffffbffffbffffff99fff95bfff3g23/7g12/5dfff7fbg27/79ffff9ffffff",
  "99g113/7fff7ffffff77fff7g30/7ffff77ffff7g25/7fff7g11/7f7fff7g108/b3ffff9df9ffbbfbfbfff",
  "fffd5fff7ffffff7bfbffffffff33fffb7dfdf5f3fdg20/77fff7bff9f9fffdfdf1fff5g55/dfffffdfdg3",
  "5/dfdg120/99fbfdb3fbfffffffff1fbfdfffffffbg10/b3fff7dffff5f1g17/3g13/bfdbffbff99ffffbb",
  "ffffbbfff91ffffbffffffdffff9ffffff7bg10/3bfff9g30/7fffff9ffffdfffffdfffffffbfffff9fdff",
  "5bf9f3ffffffdffff9fffffffbfbf3ffffff7ffff1ddfff5f5fdg14/d3g10/dffdfdfffffff9fff1ffffff",
  "fbfbfd1ffbffffffffd3fbf5fffffffbg11/dfffd5dfff5g18/57g23/7fff7f3fffff9f9fff3fdffffffff",
  "dffbffffffff7bg16/ddfffff1fdg14/53ffff77ffffdff9fffffbffdfffff"]

/-- Packed bitset 12 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask12 : Nat := sunMask% [
  "g17/bfffffffbg53/bg10/bg149/dffdg11/bfbg21/dg272/7ffdf7ffffffdffdf7ffffff7ffff7ffffff7",
  "7fffffdfdfff7g16/dg24/7fff7g15/dfffffffffbfdg11/bfffffffffbg13/dg15/3g40/bffffbg23/3ff",
  "ffffbffff3fdg22/73fffffffff7g13/1fff1bg11/dffffbg21/bf7fffffff3fff3g35/7bffffbg11/3g12",
  "/9ffffbg23/bffffffbffffbfffffffffdg43/bg147/bg85/bg23/7g390/bg11/bffffbffffffdffff7fff",
  "fff7ffbffffffff3ffffbg30/7ffff7g17/7g228/bg36/3fffffffffdg19/bg23/9g21/bffffffdffffbg1",
  "8/bbfffbg174/5g11/dg30/dfffdg18/57g23/7fffffbg25/bffffffff7g24/3g16/73g28/"]

/-- Packed bitset 13 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask13 : Nat := sunMask% [
  "g17/bg222/dg14/bfbg21/dg26/9ffdg242/5ffdffffffffdg11/7g11/75fffffdfdfff7g16/dg11/dffdf",
  "ffffdfff7fffff7g13/dfffffffffbfbg11/bfffffffff1g11/dfdg15/bg40/bffbfbg21/bf3ffffffbfff",
  "f3fdfdg20/5bfffffffff7g18/bg11/dffbf3g21/bf7ffffff33fff3g35/79ffdg26/bffffbg23/bffffff",
  "bffffbg39/dg242/7ffff3g23/7g48/9g341/bg23/dffff7ffffff7ffbffffffff3ffffbfffffffffdg20/",
  "7ffff7fffffffffdg63/dg43/dfdg126/bffbfffffffff3fbg21/3fffffffff5g43/dffffbbg15/bg11/bg",
  "18/bbg40/bg10/dfffffffbg10/5ffff3ffffffdffffdfffffffffbf3g11/1g36/dffdfffffffffdg28/d7",
  "g29/dfff5g18/dg24/7fffff3g13/dffffffffdffbffffffff7g18/dfffff1fdg14/5bg10/dffdg14/"]

/-- Packed bitset 14 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask14 : Nat := sunMask% [
  "ffffffddffffdbfffbfffffffbg52/9bg22/ddg136/dg14/bfbg54/bffffbg234/dg11/dg11/7g11/75fff",
  "fddfdfff7g16/dg20/dfff7fffffbfffffbfbfffbg11/bg13/bfffffffff3g29/3g19/bg20/3bfbf3g30/b",
  "ffffbddfdg20/53fffff7fff7fffffffffbffffffffbffff7ffffffdff9fbffffffdg11/7ffbf7ffffff33",
  "fffbg31/7fff7ffffffbffffff7fff7g12/bffffbg23/bffffffbffffbdg23/bg17/bffffbg120/bg95/bg",
  "11/dfffff5ffffbg23/7g12/ddg33/7g12/ddg328/bbffff9g17/d7fff7ffffff7g11/33fffbg30/77fff7",
  "g11/dg105/dfdg121/9fbffbbfbfffffffff9fffdg18/bg12/7g17/bg28/bbffffbbfff95g11/dffff9fff",
  "fff7g11/bbg34/7g16/dfffffffbfffff9g16/dffff9fffffffffbf3g11/ddg24/3g23/dfffdfffffffffb",
  "fdg12/d3fff5g25/dg22/d7g23/7fff7fffffff9f9fffbfdg39/dfffff7fdg15/3fffff7g13/bffffffff"]

/-- Packed bitset 15 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask15 : Nat := sunMask% [
  "g13/bfffbfffffffbg15/bg36/bbg175/bfbg21/dg32/bg239/5ffff3g11/3ffffff7ffff3ffffff77ffff",
  "ddfdfff7g16/dg20/dffd7fff3g13/3fdfffffffffbg13/bfffffffffbg13/dg15/3g40/3bfff3g19/bfff",
  "bffffffbffffbddg22/73fffffffff7g18/bg11/dffdfbg21/bf7fffffff3fffbg35/7ffffffbg10/3g12/",
  "9ffffbg23/bffffffbffffbdffffffffdg14/bg17/bg10/bg147/bg62/bg22/bg23/7g47/7g342/bg28/7f",
  "fffff7g11/3ffffbg30/7ffff7g117/dg128/bbg15/dg19/3g11/3g17/bg22/9bffffbg11/dg24/bg10/bb",
  "fffbg55/bg13/df7g11/dfffffffbfbf7g19/7fdg15/3g27/dg12/5g12/7fff5g25/dg22/57g23/7fff7g1",
  "08/"]

/-- Packed bitset 16 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask16 : Nat := sunMask% [
  "g24/b3g35/bffffbbfffbfffffff3fff7fffff7bffff3ffffffbffff3g132/df5dffff7ffffffbg10/3ffb",
  "ffffff9f9dffbfbffbg20/bffbg15/bg20/dbf9ff7dfdff7bg19/dff5ffffffbfbffffffff5bffff7ffdg1",
  "4/ddg136/dffdg20/77ffffddfdff77fffffffbfbffffffdffffb7g10/3ffffffd7fff3g25/b9dffff5dff",
  "ffbbfffffffffb3fffffdffdff5dfffbbg10/33ff5ffffffffbg10/7dff5fbfff7g31/bg10/bffffbddg22",
  "/3bfff3fdfff53ffff7ffffff99fff1bbg30/ddfffffbfffffffff37ffbg12/bbfbg19/73ffff3ffffffff",
  "5ffbfffff7g18/9bfdffddfdfffbg10/b7fffbddfffffffdg15/3fff7ffffffbffff3ffffff91fffbbbg22",
  "/dfddffdfdffffbbg10/bbffbdfdffdbfddffbffffbg12/dfffffbfbffbffffff9bdffdg38/bbffffffffb",
  "g19/bg11/bg21/bg43/bg11/3fffff7ffdg11/bffffffff3ff1fffff7fffff3ffffffffdfffbbg22/9f9ff",
  "ffdffff7bbg10/bbfffffffff7fffffbfbg11/9ff9g18/bbfffbg240/df5fff5f5fff7g11/7fffffffdfff",
  "5f5g21/5ffff77ffff7ffffffff7ff7g31/dfdg51/dfdfdg13/dg161/33fffff7fffb33g16/b3ff5fdfff7",
  "ffbfffffffff9b5ff5bg29/dfdffffbbfffffffffbbbffbffffff9bbg24/dfdffbg147/df7dff7d7g22/d5",
  "dfdg18/575fffdffdf5g13/7fff7g108/"]

/-- Packed bitset 17 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask17 : Nat := sunMask% [
  "g61/bffffbbfffbfffffff3fff7ffffffbffff3g144/dffdg35/dffbg44/bg21/bf9fffdfdg23/dfffffff",
  "ffbfbg170/dg23/77g11/7g16/dfffff7g10/7g37/bfdfffffdfffffbg27/bg11/3g29/bg76/bbfffbffff",
  "ff3g17/bg32/dfffffbfffffffff7g16/bffbg19/7fffff3g17/7g18/dffdffddg17/7g13/dg15/7fff7g2",
  "4/bg58/dfffdffbffffbg75/bg139/bg11/5fffff7fffff7g12/bg82/dg270/dg17/7g35/7ffff77ffff7g",
  "277/7g29/bg58/dg30/bg178/dffdfffdg25/dg20/d7g136/"]

/-- Packed bitset 18 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask18 : Nat := sunMask% [
  "g25/bg53/bg10/bffffbg144/dffdg11/bg23/dg284/dg23/77fffffdfdfff7g16/dfffff7g22/7g25/bfd",
  "fffffdfffffbg19/dg19/3g23/7fff5g55/dg34/bg12/9fff9bg32/dfffffbfffffffff7g39/7bffffbg39",
  "/dffdg32/dg191/bg157/7g42/dg329/dfffff7g11/7g35/7ffff7g17/7g265/7g29/bg23/bg34/dg30/bg",
  "178/dg30/dfffdg18/57g23/7g112/"]

/-- Packed bitset 19 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask19 : Nat := sunMask% [
  "g24/b7g217/dg35/dffbg284/dg20/77ffffddfdfff7fffffffbfbffffffdfffff7g17/d7fff3g33/dg25/",
  "dfffdg15/7g23/7fff7fffff7g42/bffffbg35/7g12/9ffff1bg32/dg15/7fffbg12/bffbg19/7g17/bfff",
  "ff7g24/dg17/bffffbdffffffffdg38/bffffbg156/bg53/bg94/7g54/7g317/5fffff7g11/7g35/7ffff7",
  "g49/dfdg231/7g11/7g40/9g35/dg17/bffffbg192/7g24/dfffdg18/57fffffffff7g13/7fff7g108/"]

/-- Packed bitset 20 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask20 : Nat := sunMask% [
  "g243/dg32/9f9dffbfbg42/bg23/9ff7dfdg23/dffdffffffffbffffffff5fffff7ffdg176/77g10/77fff",
  "ffffbffffffffdfffff7g55/5dg16/7g11/ddg15/7bg32/7g102/bg32/dg15/7g16/bffbg19/7g23/7g21/",
  "dffdffdg29/dg19/7g56/dg23/dffdffddffbg109/bg11/bg107/7ff7fffff7g49/dg51/dg270/5f5g15/7",
  "g11/5f5g21/5ffff7g49/dfdg53/dfdg175/77fffff7g26/dfdfff7g48/dfdg27/9fbg24/dg155/dffff7g",
  "22/d5dfdg18/d75fffdffdfdg126/"]

/-- Packed bitset 21 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask21 : Nat := sunMask% [
  "8fff8b8ffc8bcffc8b9fff8fcffecf8ffc8fbffefabffd9f8ffffffffd9bg10/eb9ffd9f8ffdafaffcafbf",
  "feafbffd9f8ffe8g121/98f98f8fffafceffee88f98aaafbfa9df99f88fd8bf9f99g10/bbffffb9f89f98f",
  "afffae88f98fb9ff9fffffff62ffffeff2af6af7ff6fffaff2f2ff6af6af62fffff7f3bf62f3aff3fbbg10",
  "/aaffffbffeaffff66ffafeafaaf73fbff62f2aff2fff3f6f6f2faf2f6g13/af2f2f2f2fff7f3f7f6fffff",
  "ff3f3fafaf3fff2f3fff3fffaf3fff6f6f2fffafff3fbf3f2f2ff01ffffc0f18f0ff18fffff8f40f38f08f",
  "18f2ff3ff9ff99f11f19ff9fd9f2ff98ffff3affff19f88f98fffffff88f98fb9f99f22f3ff44ffff80f08",
  "f08f08f0fff8f71f39f0ff18f62f2ff1ff19f00f38ffff19f20f8affff2af1fffff08f18f2ffcafffffff7",
  "3fbbf13ff9fffffffecfccea8fa8aafffafecfecea8f88abafafbbdf99facf98bfff99ff8f88ffffbabfff",
  "ddfa8f98fecfcaafffffff9f99ba8fa8f37ffb3b3fbb37bfbb33fffbffbfbbb7bfbb333fbf3ffffff33fbf",
  "3ffffff33fbfffffff33ffbbf3ffbbfb7ffb3bbffff33ffb3b3fbbfdfffcd9ff988bff888ffffffdffa8f9",
  "ff888fffafb9ff9fd9ffbf8ffff99bff889fffeab9ff99f9ff98fbfffb9dffa9fbff999fffb8ff1ff9bf1f",
  "f93f9ff93ffff9fffff9ffffff3f3fff7f5ff97f9ff93ffff93f3ffb3fffff3ffffdff9ff9ff5ffb3f9ff9",
  "ff1ff93f9ff9f13ff9188f48019f0801fff8f60f68028f0803ff3f3fff19504f180f1f19120f8f1fffaab3",
  "ff1bf08f18f26fcf0c8f88ffff9d584ff8f2fffafc2f0810ff0810fffaffafa890af291f7f7f717f39ffff",
  "ffff3f19122f881fff6a3ffffff0af98f66f4f58ffa8f33f99102f28g109/11ffb391f3939df99b3fffbf5",
  "5f7d79ff99bbbfbfb15ff9711f193f1ff93b3fbb3ffffb31ff99f19f99f35f5b399f99f31f99311f39f37f",
  "fbf91ffdf19ff9f3fffbf73ffbf19ff9fffffff15ff9f33ffbff1ff9f31ff9fffffbf1fff9fffffff35ffb",
  "f99ff9f31ff9f1fff9f00ff81g12/0fff8f40f2c588f88922f2f315f1950ff183f1f191aff88ffff2a31ff",
  "19f08f38f24ffb1eeffeffdfdfd00f28ff9ff91fffffff8f081ffff8ff8f281f8f888faf2f2fdf195f9f19",
  "1fdf5d5g15/59ff9f19ffcf4a0fff88ffdf991f8fa8ff8ff89a9f8a8e8f888afffaffffb99afff88aafafa",
  "bff99dg12/a8f889fffaabbff99fb9f9bfbcfce8a8f88fffffffa8fa8f11ff8f81f1842bf3b60fff8f51f3",
  "86fff18423f3f635f39f01f984f5f5d521f98dfff3a71ff1bfffffff2ff5a489f98f31f995ffffffa0ffc3",
  "aaff8028ff803fff9f79ff9128ff8022ffffb5ffb522ff80f7fff7g10/e73fff9ff8ff8f35ffb1a8ffff75",
  "ffdf20ff8f60ff81eff18259f1914fff8f40f3804ff180f2f3f375f995f0f580f1f195g12/5ff19fffffff",
  "f4f5f0c8f98f71f99144f38g10/090ffffff0fff9fc2f29108f0902af2f215f995f8f198f1f19120f991ff",
  "f2b39ff19f88f19facfcbaffffff33fbb322f2ff00ff81f0f08008f0840fffcfcff28008f0802af3f215f9",
  "95fffffff1ff9121f88ffff2a31ff19f08ff8ff4f4f088f88f31fb9338f38f"]

/-- Packed bitset 22 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask22 : Nat := sunMask% [
  "8fff8b8ffc8b8ffc8b9fff8fcffecf8ffc8fbffefabffd9f8ffffffffd9bg10/eb9ffd9f8ffdafaffcafbf",
  "feafbffd9f8ffe8g121/98f98f8fffafceffee88f98aaafbfa9df99f88fd8bf9f99g10/bbffffb9f89f98f",
  "afffae88f98fb9ff9fffffff62ffffeff2af6af7ff6fffaff2f2ff6af6af62ffff77f3bf62f3aff3f3bg10",
  "/2affffbffeaffff66ffafeafaaf73fbff62f2aff2fff3f2f6f2faf2f6g13/af2f2f2f2fff7f3f7f6fffff",
  "ff3f3f2faf3fff2f3fff3fffaf3fff6f6f2fffafff3fbf3f2f2ff01ffff80f18f0ff18fffff8f40f38f08f",
  "18f2ff3ff9ff99f11f19ff9fd9f2ff98ffff3affff19f88f98fffffff88f98f31f99f22f3ff00ffff80f08",
  "f08f08f0fff8f71f39f0ff18f22f2ff1ff19f00f38ffff19f20f8affff2af1fffff08f18f2ff4afffffff3",
  "3fbbf13ff9fffffffecfccea8fa8aafffafecfecea8f88abafafbbdf99facf98bfff99ff8f88ffffbabfff",
  "ddfa8f98facfcaaffffffb9f99ba8fa8f33ffb3b3fbb33bfbb33fffbffbfbbb3bfbb333fbf3ffffff33fbf",
  "3ffffff33fbfffffff33ffbbf3ffbbf37ffb3bbffff33ffb333fbbfdfffcd9ff988bff888ffffffdffa8f9",
  "ff888fffafb9ff9fd9ffbf8ffff99bff889fffeab9ff99f9ff98fbfffb99ffa9fbff999fffb8ff1ff93f1f",
  "f93f9ff93ffff9fffff9ffffff3f3fff7f5ff97f1ff93ffff93f3ffb3fffff3ffffdff9ff9ff5ffb3f9ff9",
  "ff1ff93f1ff9f13ff9180f48019f0801fff8f60f68028f0803ff3f3fff19504f180f1f19120f8f1fffaab3",
  "ff1bf08f18f26f4f088f88ffff9d504ff8f2fffaf82f0810ff0810fffaffafa890af29177f7f717f39ffff",
  "ffff3f19122f881fff6a3ffffff0af18f66f4f58ffa8f33f99102f28g109/11ffb391f3939df99b3fffbf5",
  "5f7d79ff99bbbfbfb15ff9711f193f1ff9333fbb3ffffb31ff19f19f19f35f5b399f99f31f99311f39f33f",
  "fbf91ffdf19ff9f3fffbf73ffbf19ff9fffffff15ff9f33ffbff1ff9f31ff9fffffbf1fff9fffffff35ffb",
  "f99ff9f31ff9f1fff9f00ff81g12/0fff8f40f2c588f88922f2f315f1950ff183f1f191aff88ffff2a31ff",
  "19f08f38f24ffb1eeffeffdfdfd00f28ff9ff91fffffff8f081ffff8ff8f281f8f888faf2f2fdf195f9f19",
  "1fdf5d5g15/59ff9f19ffcf4a0fff88ffdf991f8f28ff8ff89a9f8a8a8f888afffaffffb99afff88aafafa",
  "bff99dg12/a8f889fffaabbff99fb9f9bfbcfce8a8f88fffffffa8fa8f11ff8f81f1842bf3b60fff8f51f3",
  "86fff18423f3f635f39f01f184f5f5d521f985fff3a71ff1bfffffff2ff5a489f98f31f995ffffff20ffc3",
  "a2ff8028ff803fff9f71ff9128ff8022ffff35ffb522ff80f7fff7g10/e73fff9ff8ff8f35ffb1a8ffff75",
  "ffdf20ff8f60ff81eff18259f1914fff8f40f3804ff180f2f3f375f195f0f580f1f195g12/5ff19fffffff",
  "f4f5f0c8f98f71f99144f38g10/090ffffff0fff9f42f29108f09022f2f215f195f0f190f1f19120f991ff",
  "f2b31ff19f08f19facfcbaffffff33fbb322f2ff00ff81f0f08008f0840fffcf4ff28008f08022f3f215f1",
  "95fffffff1ff9121f88ffff2a31ff19f08ff8ff4f4f088f88f31fb9330f38f"]

/-- Packed bitset 23 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask23 : Nat := sunMask% [
  "9ffffbdfffffdfffff9fff9fdg21/df9fffffffffdg31/bfffbfffffdg127/9ffbdf9fffbg13/bffbfbdff",
  "fdfbfffbbg24/dffb9fffffff9fff9fbfff9g223/ddg10/5fffdfffffdfdg11/7fffffdfffff75ffdffdff",
  "df7fffdg13/ddffdg14/dfffff7ffffddg10/9ffbdf9fff9ffdg13/bffdfffdf9dffbfffffdfbg17/99ff9",
  "g14/bfbg20/bffbfbbfffbg13/bffbfbffffffbfffbbfffffffbffbg32/bfbbbfbffffbfffbbf7fff7ffff",
  "f37fffbg16/bf7ffffff33fff3fffffff7g28/bbffffbbffb3ffffffdfffdfffffffbffbdg43/bfff9g16/",
  "b9fffffffdffbffbffbg120/9dfffffdfffbdfffff9ffffffdg16/ddffff9dffffdg34/b9ffffbdfffff9f",
  "ffffffdfffdf3ffff37g10/dg11/7dfffdg13/3g17/7g11/9ffbdfbbfbf95fffdg110/9ffbfddffdf9ffbd",
  "fffffffddg10/bffbffdfffdfdfffbffdffdfbbffbg14/9fbbg13/bdfb9fddffdfffffffdfffff7g12/7g1",
  "6/5fffdf3bffbff5ffdfbdffbg19/77g10/b1ffbf1fff9f99ffbbg16/bff5fff7ffffff3ffbf3ffffff3ff",
  "fbbffffffbfff9g13/3ffb9f77fff7fffffffdfffff1ff9ffdfffdg16/dffdg29/dffd5g40/d5g10/d9fff",
  "ffdffffd9bfffbg23/ddg12/bfff9g13/bg11/bfffbfffffffbfffffdbffbfd5fffffffbfffffffff5g10/",
  "7ffff775fffff7ffbff5fff5g30/dbfbbff1fbbfffffffbdfffbfffff5fffffd7ffffffdfff5ffffff3fff",
  "fffdfff53bfff1g30/7ffff7b9fffffdffffb9fffffbffbbffffd75fffd1dfff9g16/bff75fff5ffff95f5",
  "ffdg26/7ffffddffdffffffff5ff9g19/dfffffd7g16/55fffdg11/d7dg17/dg22/77ffffbbfffbffffdff",
  "fffff3fffdffffff7ffffff3fffff7dffdffffffff5ffd7g18/39ff9ff7fff7g13/9ffdf"]

/-- Packed bitset 24 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask24 : Nat := sunMask% [
  "g48/bg491/dg23/dg11/7g12/dfffffdffff7g42/7fffffdg47/dg29/9g136/bffffbg12/7g22/7ffffffb",
  "bfffbg36/bbg106/dg130/dg23/dg96/7g10/dg11/7dg306/7g16/5g12/dffffbdg22/7g23/dg35/7g11/b",
  "g11/bg23/7g24/dfffdg49/dfff5g197/7g13/dfff5g31/bg17/dfffbg23/7ffffff7ffffffdfff5fbfff9",
  "g30/7ffff7f9g11/dfffffbfffbg37/dfffdfffffdg78/d7g33/d7dg17/dg23/7ffffbbfffbg12/3g10/7f",
  "fffff7ffffffdg11/dg23/9fffffffff7g18/"]

/-- Packed bitset 25 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask25 : Nat := sunMask% [
  "g58/dg35/bfffffdg439/dg23/dg11/7fffffdfffff75ffdg11/dg38/7fffffdg20/bg35/dg20/9ff9g47/",
  "bg13/bffffbg19/bffbg38/bffffbfffbg17/bg18/7ffffff77fff7g36/bbg16/dfffdg77/9fffffffdg15",
  "4/dg17/dg78/7g10/dg12/dg51/dfffffff5g137/dg11/bfffffdg59/dg47/5fffff7ffffff5ffdffdffbg",
  "19/7g17/7fff9ffdg46/7g33/9f7g82/5g41/dg10/dg42/dg30/bg11/bfffbg13/dfffbg31/7ffff777g11",
  "/5fff5g31/bffbffdg57/dfffffdg37/bg11/bfffffbffbg17/bg20/dffffffffddfdg35/dffdg11/9g25/",
  "dg34/dfdg17/dg22/77ffffbbg16/7g10/7ffffff3fffff7dg11/dffdg20/9ffdffffff7g18/"]

/-- Packed bitset 26 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask26 : Nat := sunMask% [
  "g22/bfdg33/dg41/dg439/dg15/dfffffffdg11/7fffffdg21/dg38/7ffffddg14/dfffffbg19/dg15/dg1",
  "9/ddff9g42/bffffbg18/bg19/bffbg43/bfffbg12/3g23/7g59/7ffffffdfffdg11/dg73/dg154/dg17/d",
  "g77/77g10/dg12/dg35/7g15/dffffffd5g330/9g76/3fffff77g27/dg52/d5g41/dg10/ddg10/d9g29/dg",
  "30/bg29/dbffbg36/7f5g11/dfff5g30/dffffff5g119/bffbg11/d9ffffbg19/75fff5g37/7fffffdffdf",
  "fffffffdff9g25/dg17/55fffdg11/dfdg17/dg22/77ffffbbg16/7g10/7ffffff7fffff7dg14/d7g19/9f",
  "f9ffffff7g16/df"]

/-- Packed bitset 27 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask27 : Nat := sunMask% [
  "g90/bg137/9ffbffbg20/bfbg11/bg24/dg11/9g233/ddg10/5g11/dg11/7fffffdfffff75fffffdg22/dd",
  "g17/dfffff7fffffdg37/bfffffffffdg29/9g136/bffffbg11/37g20/bf7ffffff33fff3g36/bg10/7g18",
  "/bg77/dffbg127/dg23/dg23/dg66/3ffff37g10/dg11/7dg47/9g10/ddg329/9g28/7ffffff7ffbffffff",
  "ff3ffffbg30/7ffff7g19/dfffdg49/dfff5g41/dg129/bfffffffff7g15/7f7fffff7fffff5fff5g33/bf",
  "ff5g10/bdfffbg30/7g11/3bfff9g30/7fffffbffffffdfffffdfffffbfffbffffffdffff9g21/bfffdfff",
  "dfffffdg49/dg28/d7g33/dfdg17/dg23/7ffffbbg16/3g10/7ffffff7ffffffdg11/dg22/39fffffffff7",
  "g18/"]

/-- Packed bitset 28 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask28 : Nat := sunMask% [
  "ffffffcfffeg13/dg33/dg25/efffag11/dfffffdg433/cfffffcfffcg13/dg11/6fffffdg21/dg26/dg10",
  "/77g118/efffeg25/bffffbg19/bffbg23/bbfffffffbffbbfbffffbfffbffffff7g70/bfffffbbg12/b7f",
  "fbfdfffcfffffccg12/dg57/9fffffbddfffffbffffdg125/dg17/dg17/dfffffffdfffff1g22/77fffbfd",
  "g22/efffeg54/bg12/bbg10/efffffbbg232/dg35/5g12/dffdff9ff9g19/75ffffddffff71ffbf5fff9ff",
  "9g76/89ffff65ffffeg21/bg24/5g11/6fffffdg10/d5g28/a4g11/dg10/dfefffedg24/eg10/dg30/bfff",
  "bfffffe9efffdfffffffbfffffdbff9fddfff5g12/dffff7g11/7f5g11/dffd5g28/bfdffffff7ff9dg115",
  "/bffbffffff7g30/77fff7fffffffdg29/5fff7fdg10/dfff9g11/dg13/dg16/e55fffdg13/dffdg14/9ff",
  "9g13/33ffbb33ffffa9ffag24/5ffffff2fffff7dg14/d7g18/b9ff9ffffff4g16/df"]

/-- Packed bitset 29 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask29 : Nat := sunMask% [
  "g576/7g215/bffffbg19/bffbg32/bffbbffffffbfffbg77/bg107/bg13/bg305/bbg16/bbg268/7g21/bg",
  "20/7g11/bffbffffffffbg83/7g63/7g144/bg30/bffbg36/7g58/bg116/bffbg211/bbg34/3fffff7g36/",
  "bffbffffff7g18/"]

/-- Packed bitset 30 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask30 : Nat := sunMask% [
  "g10/eg77/ag451/efffffeg29/eg185/eg29/bffffbg19/bffbg23/bffffffffbffbbfbffffbfffbg83/bg",
  "29/eeg76/bfffffffbg180/3g23/7g118/bbg290/bg20/7g11/bffbfffffbffbg82/e7ffffeg21/bg36/eg",
  "46/beg24/efffeg25/eg51/eg236/bffbg37/7g63/bg42/eg55/bffbbffffffabg34/2fffff7g46/eg18/"]

/-- Packed bitset 31 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask31 : Nat := sunMask% [
  "g10/eg77/eg451/efffffeg29/eg185/eg29/bffffbg22/bg32/bffbbffffffbfffbg98/7ffbg11/eg266/",
  "3g23/7g118/bbg287/bffbg20/7g11/7ffffffffbffbg76/effffff7ffffeg21/bg36/eg72/efffeg25/eg",
  "51/efeg234/bffbg101/bg97/b3ffbfffffffag35/2g71/"]

/-- Packed bitset 32 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask32 : Nat := sunMask% [
  "g792/bffffbg19/bffbg32/bffbbffffffbfffbg77/bg107/bg13/bg323/bbg335/bg76/bffffff7g26/bg",
  "212/bffbg38/7g56/bg116/bffbg37/77g41/7g20/bg43/7g36/bg22/33ffffbg35/3fffff7g36/bffbg25",
  "/"]

/-- Packed bitset 33 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask33 : Nat := sunMask% [
  "ffffffefffefffffeg19/bffffabfffffbg22/bg12/efffefffffffbg160/ag36/bfffffefffefffffffbg",
  "21/eg26/7fffff7fffff7g35/7ffeffffffff7fffff7fffffbg11/bfffeg19/3fffff7fffff7fffffffffb",
  "g11/bfffffffbg28/afffffefffeg13/7g11/2fffffbfffffb3g20/eg31/77g118/eg29/bbfffbbg28/bff",
  "fffffbffffeg12/bfffbffffffbg12/bg22/33g10/33g21/bg25/bfffbb7g14/efffffeeg35/eg175/bg35",
  "/7fffffbfffbf3fffffffffbg12/77g17/7g46/bg12/bfffbfbg34/bbfffbbg329/abg22/7g11/affffff7",
  "ffffaffffffbg22/abffff77ffffeg58/ag59/bg12/effffeffffeeg18/eg51/efeg17/bbffffeffffefbf",
  "ffeg18/a3ffffb7ffffaffffeg30/efffffefffffbg120/bffeffffffefbg23/3fffff7fffff7fffeg31/7",
  "g58/3bffffbffffffbg11/bg16/abffffeg11/33ffff37ffffag15/eeg18/3bffffbg12/bg23/bg10/eg11",
  "/3fffff"]

/-- Packed bitset 34 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask34 : Nat := sunMask% [
  "ffffffeg77/efffeg451/efffffefffeg13/7g11/6g65/77g118/eg29/bbfffbbg54/bfffbffffffbg12/b",
  "g23/3g59/bfffbb7g14/efffffeeg402/bbfffbg331/bg22/7g11/ag53/eg131/efffffffffeg19/eg51/e",
  "feg17/bbffffeffffffbfffeg18/a3ffffb7g40/efffffefffffbg120/bg11/bg23/3fffff7g41/7g64/bg",
  "35/eg23/37g41/bg70/"]

/-- Packed bitset 35 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask35 : Nat := sunMask% [
  "g10/efffffeg317/eg26/7g47/7g11/7fffff7g364/bbfffbg55/bg113/7g305/7g118/bbg335/bg34/bg4",
  "8/7g63/eg391/bg35/bg107/bg58/b3g10/bg35/3bg70/"]

/-- Packed bitset 36 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask36 : Nat := sunMask% [
  "g10/efffffeg79/bg237/eg518/bg10/bg12/bg83/bfffff7g370/bg12/bg40/bbg335/bg53/bg269/bg21",
  "5/bg269/bg52/"]

/-- Packed bitset 37 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask37 : Nat := sunMask% [
  "g10/efffffeg25/bfffffbg47/bg160/ag36/bg138/bg15/eg19/3g11/7g82/7g11/7g12/7g53/7g149/bf",
  "ffbg55/bg10/bg12/bg22/73g10/33g47/bfffff7g14/efffffeeg348/bg12/bg40/bbg334/bbg22/7g23/",
  "bffffffbg176/eeg90/bbfffffffffefbfffeg19/7ffffbfffffbg168/bg35/3g11/7g203/bg17/bg52/"]

/-- Packed bitset 38 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask38 : Nat := sunMask% [
  "ffffffdffdffdffdfbbfffffdg17/bffddf9fffffffffdbg18/9ffdg14/bffdffdfffdg121/9ff9ffbffff",
  "fdg14/bfbbffbg11/9g20/dff9dfffffffdffddfbfffdg116/bfffbfffffbfffff7g19/7fbfff7fff7f7ff",
  "fffffbf3g19/bfbg15/bfffbf3fbffddg10/5ff9dfffffff5fffdfffffff7ffffffff9df75ffdffdfddfff",
  "ffdffffbffffffffddf9dfffffffdffddffdf9ff77fbffddffff9dfbdf9dffdffffffff5ffdffffffff7fb",
  "ffffffdfd5fffffffbdff5fffffffbffffffffddfbdg14/7g17/dffffb9fbdbbg20/bfbbdf9dfbfffdbfff",
  "9dffffddffffbfffffffff9f9dg14/9f9dbffffffbffffbbbfbfffbfbf3g18/7ffbf7ffffff33fff3g31/7",
  "fff7fffffffbffffb7fbffffffdd9fffdfbfffd9ffffffdfffdg12/bfffdfd9ffff9ffffddg18/9ffbg14/",
  "bfffd9fffbdg109/9fffd99ffdd9ffffd1g10/d1g11/3ffffd5ffffd1fffdd9g21/ddf7fffffdffddfffff",
  "f79fffdfbfffffdfffdf3fffd33ffffffbffd9g11/77fffdffffffffbfff3fbg32/df3ffff31g329/99ffd",
  "g19/53ffd7ffffff77fff7f5fff53ffffbfbfff3g24/77fff7fffffffdfffdf9ffdfffffddg11/7g28/d5f",
  "fffd5fffdd5g21/dg17/dd5fffffff9ffd9bdf9f9f9f9d9bg20/bfbbff9ddg13/9fddffffbffffffffb9fb",
  "g11/dffffffffbffbfffffffff9ffffbbfbf7ffffffd1g11/7fff7b5fbff9ffff5fffff5f9fffffffbg19/",
  "7dfffffb5fbf5ffffffb9fffbbbfffdbdfff93fffff79fff9ffffff7fffffbfffff3bg34/7g11/7dffff3f",
  "fffffbfffbfffddb59f9d17fffff5fffd1fffffff7fbf375f9d5ffffd1ffffd5g25/7ffffdffddffffffff",
  "dfbdg10/bd9g12/d3ffd1fffffffffbfb35ffd5f9ffd9f9fbd1f1ffdg13/ddfbdg19/33fbfffbffddf9f9d",
  "df9fdd5g10/d5fffffffffbf7fdffddfffffff9ffd5f1fffffffbfffffffff9ffdff7fff7ffffdffffbdff",
  "ffbdf"]

/-- Packed bitset 39 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask39 : Nat := sunMask% [
  "g17/bg60/bg149/9g11/dg14/bfbg36/dfffdfffffffdfffdfffffdg235/5fffdfffffffdg11/7g11/75ff",
  "dffdffdg19/ddffdfffffffdffffffdfffff7g20/dffffffff5g13/bfffffffff5ffffffffdff5g17/dffd",
  "g14/7g22/bffffbg21/bfbffffffbfffdbffffdg20/9ffdg14/dffdfffffffbffffbg11/3g21/bf7ffffff",
  "33fff3g66/bfffdg31/9g183/ddg11/dg22/ddffffdg23/dfffffffdfffdfffffffdfffdg13/7fffd3g11/",
  "dg11/7g52/dfffffff9g329/bbg22/d7fff7ffffff7g11/3ffffbg30/77fff7fffffffdfffff9ffdg60/5g",
  "41/dg11/bg58/dg13/bg41/bg12/5g15/7ffffffbg10/5fdg35/5fff5ffffffbbfffbg11/bg11/dffffff7",
  "g11/3bg34/7g12/dffffbffffffbfffbffffff5fffd1ffffffdffff5fffffffffbg12/d5ffffdg31/dfffd",
  "ffffffffdffdg25/d7g23/bfffbfdfffdfdg16/ddg22/b3g59/dffdg20/9ffdff7g14/dfffffdf"]

/-- Packed bitset 40 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask40 : Nat := sunMask% [
  "ffffffdg17/dg21/dg11/dg43/dfffdg121/bg28/bg40/dg11/dfbfffdg223/dg23/5g11/7g11/75g14/dg",
  "32/dfffff7ffffddg44/dg11/dffdg17/dffdg32/dg33/bbdfffffffffbffffdfffffdg14/bffdg14/9ffd",
  "bffffffbg16/3g23/7ffffff33fff3g43/bg14/dfffffdfbg35/bg47/bg123/ddfffffdg17/dg16/ddg10/",
  "dg23/df7fffffdfffdfffffffdfffdfffffffdfffdfbffff37g10/dg11/7ffffdg47/dfbffff31g329/99g",
  "22/5g18/dffffbg35/77g11/dg15/dg47/7ffffd5g52/ddfffffdfffffbg28/ddg30/bg23/bg12/dffffbg",
  "28/7b5fffffffff7fffff5fdg28/dfffffbffff7g115/bg15/bg24/75fff5fffff7g31/7ffffdg12/dffdg",
  "11/dg13/dg17/3ffffdfbfffbfdffddfdffdg13/ddffdg19/37g21/7g11/7g11/7fdffdg11/d7g19/9ffff",
  "fffff7g16/df"]

/-- Packed bitset 41 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask41 : Nat := sunMask% [
  "g42/bg53/bg131/bg26/bfbfffbg11/bg38/bg120/bg35/7fbfff7fffff7fffffffbg21/bg17/bg34/7g11",
  "/7g11/77g52/77g151/bfbbg26/bfffffffffbg17/bfbfbffffffbffffffbfbfffbg22/7g11/33g35/7g11",
  "/bffffb7fbg229/bg151/bfffffbg34/bffffbbg329/bbg22/7g11/7ffffff7ffffbffffffbg28/77g245/",
  "bffffbbg23/7ffffb7fbffbg20/bg147/bfffffffffbg25/7fbfff7fbg59/bg165/bg13/bfffffffffbg19",
  "/bfffffbff"]

/-- Packed bitset 42 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask42 : Nat := sunMask% [
  "ffffffdffdfffffffbffffffdg33/dg19/9g20/dffdg125/bg26/bfbg51/dffbg251/dg11/7g11/75g28/d",
  "dg10/dffdfffffdfff7g13/bdg28/bg18/dg56/dffffbbfffbg30/bffffbfffddg20/9g19/bfbffffffbg1",
  "2/bfffbg18/7ffbffffffff33fffbg31/7g16/b7g16/bffffbffffffdg16/bffffff9ffffbffffddg18/bg",
  "17/bffff9g120/bg95/bfffffbfffffdfffdffffffbg84/9g329/bbg22/dg11/77g10/bffffbg30/77g15/",
  "dfdg103/dfdg12/bdf9f9g27/bfbg19/dfddg14/dg13/dg21/9ffffbbg23/7g10/9g10/dfdg28/dg126/bf",
  "ffffffdg14/dffff9fffffff7fbfbg48/dffdfffffffffdg13/bd9g12/dffff9g11/bfffffffdfffbfdffd",
  "df5ffdg13/ddg22/b7g11/9f9dffbg44/dff5g17/9fffff7g13/bdfffffff"]

/-- Packed bitset 43 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask43 : Nat := sunMask% [
  "5545c89e8cff3737bffffff4f4fccffffff6363fa01414f236f6e09c04c0ff84f03404fffffff1bf1ff454",
  "66d4fc44c0160f901f068f55cfcfddbf9ff6afag19/762fafdc9fff56ffcfdf0fcffc8fff540g10/40f8fd",
  "fefdffe6fef5c1f9fffffff955ffa9fff8fbe3fbffffffff4g10/363fae1f1ffa36ffeffffffaf49ffa141",
  "ffffffffbb51f9e54ffffffdfde54ffda14ff8g108/89fcdccfceccf362faffffff0f4ff8ffffff63627a0",
  "1416f41cf4d09ef6cdf5d5ff9c8cfffffff0bf8f845444d4fe44c014f5f01c0e801745c89c8ccfbfaeafff",
  "fff0f4fcfffffff63626a0f414f214f5c89c8ce0f484f11404fffffff0b50f845d4ff5fc44c99d9df01406",
  "8g108/9155dd89f8daf362fag19/373fbffffffa16fdc8df0dcffffff8142dfffffffab5ff8cd45ddcfc4d",
  "c8140d9ffffff015c5da9c8c9f37afbffffff1f4f49ffffff636b6f23eb6f01cf4d69c84f8fc8cf45fc4g1",
  "3/676e6f4fcc6ff1585901686d01545c89ffcff366eaffffff0f4f48ffffff67626a0161ff194ffc4dcf4c",
  "ffffff45544fffffff8bc8f8654f4d6fc4fd01465d99c8e8g108/99dfdc8bcfccfbefeaffffffffcfe8g12",
  "/89dfcffdcfce89cffc8fcfcf89cfcfffffff9bcff8cffffdcfcfccffffff89cfea11ff5c9dffc9ffff6ag",
  "10/5dffffff77fffe11ff4f11ff4cf9ff4d1fff4f13g15/855ff5dffff4c11fff911fff889dcdc8bcacafb",
  "eaeaffffffafffebg13/bc9cf89cfcc9fd9dfffc8cf89e8cfffffffcfccfccdcccfcfcdcc89c8df99d9g11",
  "6/cfcfc8fbefeaffffffcfcfc8ffffffebefeacdcfcfebefeecfcfccdfdfffc9cfcfffffffcfcffccdcffd",
  "cfcffccfcfd9cfefe80154dcffcfc8f3626affffff0fff4affffffe3f26e41414fabfffe09c14d1f5d7f01",
  "404g13/45444d4fc44f114859ffffff2f545c8fc8c8ff626affffff2f4f48ffffff6f626a2f41cf0f4f4c0",
  "fd04c0fc94f0f494fffffff0f41f85f5d5d4fcc4c2f667bff627a19f55d89cfc8fbe26affffff0f4ff8fff",
  "fff6b726a2b45cf09cf4c09c24c4f4c5f09404fffffff0b40f8cf444d4fcf4c09405909406921545c89c8d",
  "8f3627affffff0f4f58ffffff63627b05c15f0f6f5c0fd05c8fd8df27627fffffff0b40ff4f545d4fc45e6",
  "f445d194078g108/8154dc99d8c8g12/8fff48ffffff637a6a01d94ff55f4c0fd04c8f587f0154g14/4d54",
  "4d4fd54c015059f9d8e8fffffff9e8d8g12/0f6fc8ffffff6b6aeaf169cf197fdd29e0cc1f79dg13/8b60f",
  "acf6dddcfe4fc03e1db0368e8ff54fcfdecccf3626affffffff4f48fffffff3ef6af3494ffffffffbc04cf",
  "fd9fff1405ffffffffb71f9f54c4dffc44cf9cad9ffc1f8"]

/-- Packed bitset 44 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask44 : Nat := sunMask% [
  "5545c89e8cff3737bffffff4f4fccffffff6363fa01414f236f6e09c04c0ff84f03404fffffff1bf1ff454",
  "66d4fc44c0160f901f068f55cfcfddbf9f76afag19/762fafdc9fff56ffcfdf0fcffc8fff540g10/40f8fd",
  "fefdffe6fef5c1f9fffffff155ffa9fff8f363fbffffffff4g10/363fae1f1ffa36ffeffffffaf49ffa141",
  "ffffffffbb51f9e54ffffffdfde54ffda14ff8g108/89fcdccfceccf362faffffff0f4ff8ffffff63627a0",
  "1416f41cf4d09ef6c5f5d5ff9c8cfffffff0bf8f845444d4fe44c014f5f01c0e801745c89c8ccfbfaeafff",
  "fff0f4fcfffffff63626a0f414f214f5c89c8ce0f484f11404fffffff0b50f845d4ff5fc44c99d9df01406",
  "8g108/9155dd89f8daf362fag19/373fbffffffa16fdc8df0dcffffff8142dfffffffab5ff8c545ddcfc4d",
  "c8140d9ffffff015c5da9c8c9f37afbffffff1f4f49ffffff636b6f236b6f01cf4d69c84f8fc8cf45fc4g1",
  "3/676e6f4fcc6ff1585901686d01545c89ffcff366eaffffff0f4f48ffffff67626a0161ff114ffc4dcf4c",
  "ffffff45544fffffff8bc8f8654f4d6fc4fd01465d99c8e8g108/99dfdc8bcfccfbefeaffffffffcfe8g12",
  "/89dfcffdcfce89cffc8fcfcf89cfcfffffff9bcff8cffffdcfcfccffffff89cfea11ff5c9dffc9ffff6ag",
  "10/5dffffff77fffe11ff4f11ff4cf9ff4d1fff4f13g15/855ff5dffff4c11fff911fff889dcdc8bcacafb",
  "eaeaffffffafffebg13/bc9cf89cfcc9fd9dfffc8cf89e8cfffffffcfccfccdcccfcfcdcc89c8df99d9g11",
  "6/cfcfc8fbefeaffffffcfcfc8ffffffebefeacdcfcfebefeecfcfccdfdfffc9cfcfffffffcfcffccdcffd",
  "cfcffccfcfd9cfefe80154dcffcfc8f3626affffff0fff4affffff63f26e41414fabfffe09c14d1f5d7f01",
  "404g13/45444d4fc44f114859ffffff2f545c8fc8c8ff626affffff2f4f48ffffff6f626a2f41cf0f4f4c0",
  "fd04c0fc94f0f494fffffff0f41f85f5d5d4fcc4c2f667bff627a19f55d89cfc8fb626affffff0f4ff8fff",
  "fff6b726a2b45cf09cf4c09c24c4f4c5f09404fffffff0b40f84f444d4fcf4c09405909406921545c89c8d",
  "8f3627affffff0f4f58ffffff63627b05415f0f6f5c0fd05c8fd8df27627fffffff0b40ff47545d4fc45e6",
  "f445d114078g108/0154dc99d8c8g12/0fff48ffffff637a6a01594ff55f4c0fd04c0f587f0154g14/4554",
  "4d4fd54c015059f9d8e8fffffff9e8d8g12/0f6fc8ffffff636aeaf169cf117fdd29e0cc1f79dg13/0b60f",
  "a4f6ddd4fe4fc03e1db0368e8ff54fcfdecccf3626affffffff4f48fffffff36f6af3494ffffffffbc04cf",
  "fd9fff1405ffffffffb71f9f54c4dffc44cf9cad9ffc1f8"]

/-- Packed bitset 45 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask45 : Nat := sunMask% [
  "fffffffdfccffbfbfbffffffcfcfccffffffebebfabdd9dfffffff8dffccfffcffffcccfffffffdbffffff",
  "eeefffffffbdf9f9cdf9ecffdcffffdfffff7g23/6effffddffff6ffffffdffffecffff4cg10/effffffef",
  "fffeefffffdg10/5g14/bffffffffdg11/7bfbfffbffff7g17/7g11/5fffef7g11/5fffeffffeg108/a9ff",
  "fdfffeedfbfafbg18/e3fafaf1f97f65ff6f2bffeefffd7ffff8efffffff2bffff67fe6feffcfc31ffffa5",
  "f8ecfffffffbeeffffffefffffff2fcfcfffffff636fff3f5dff21ef7fadfcdfff4c6fff4c4fffffff3b5g",
  "11/ccefb9dddfadcceg116/df9dafbfbfbg19/3fbfbffffffafefff8ffddfffffffffcbdfffffffebdffff",
  "fffffcfcffcf3fbfbffffff8f5f5df9f8cffb7bffffffff9fcfc9ffffff63ebffffffff01efff69fcg11/c",
  "4g13/676e6fdfccfff15fdf85e86df7fc5fffffcffbfffag10/c8fffffffffafaf3f9fffbffffffffccfff",
  "ffffffc4ffffffffbfffff7ff6ffffefff3ffddg114/9bdffffbffcefbefeag10/eag12/bbdfdfffefef8b",
  "fffeffefffffcfcffffffffbcfffefffffdfcfeeffffff8fcfee9fff5fffffdfffff7g19/77ffff33ffdf9",
  "bfffffbffdg37/33ffffd7g328/81g22/3g11/e3fffff15fffabffff09fffdff5fffffdg15/777fffefcff",
  "f75fffdffffffff5f7dffcdecff6ffeffffff6f6g15/7f5fff4f6f6ffffffeffffffff4dffffffff4f4fff",
  "7f7f7fcfcdefff7fffffff7fb9fd7df9fff8fbebeaffffff5f5ffbffffff6f7bg14/abfbeeff4d5ffffb5g",
  "15/6f6fcfdfec3ffbf98dc96ffffffff9dff8fbfafaffffff8f5ff8fffffff37effb7fb7f8f7f7ffffffef",
  "fdeffff7b7ffffffffbdfffef7e7fcfdefeg121/9dcddg22/c8fffffff37bfaf1d95ff57f6ffffefdffdcg",
  "22/7effffddecfffffffdd8fcfffffffffbd9g12/1fffd9fffffffbfbfbf5fbff19ffff39fbddffffdg13/",
  "dg16/dffffff97fbffff5cfffdeccffb6a6fffffffff4f4ffffffff7ffffff5f5ffffffffbffcfffddffff",
  "485ffffffffb7ffff76e6fffcdeff9dbdfffd9ff"]

/-- Packed bitset 46 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask46 : Nat := sunMask% [
  "g13/bg23/bfffbbdfddfffffffbg15/dfffffffdbg22/ddg151/bfbfffbg171/bfffffffffdg25/3fbfff1",
  "f9fff5g13/dg15/bg17/bfffff5g40/7fffff7ffdff75g20/dfffffff7g18/dfdg129/bfbg53/bdfffffff",
  "fbg17/bfbffffffffbffffffbf9dffffbg13/dffffff7ffbffffffff13g20/dg26/bffdf97fbg43/bg28/d",
  "g29/ddg143/bg24/bg47/bfffffbfffffffffdg25/77fffffbffdffffffffbg47/7g328/bbg41/1ffffbbf",
  "fff3bg40/75fffdg114/bffffffdfffbg24/7ffbg23/ddffffbdg25/3ffffbbg12/9fffdfbfbg13/dfffff",
  "ff3ffffb7fbff9g20/bg147/bg27/9fffffff3fbfbf1f9fffdg53/dfbg119/ddg35/dg23/dg29/dfffffff"]

/-- Packed bitset 47 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask47 : Nat := sunMask% [
  "g41/bbg53/bg158/bfbfffbg171/bg35/3fbfffffbfff7g19/bfffffffffbg17/3g34/7g11/7g11/77g28/",
  "7g174/bfbfbffffffbg20/bfffffffffbg17/bfbffffffffbffffffbfbfffbg15/bffffff73g10/33g47/b",
  "ffffb7fbg41/bfffffbg171/bfffffbfffffbg15/bg25/bg52/bg35/77ffffbg12/bg40/33fffff7g328/b",
  "bg22/7g23/bffffffbg40/77g154/7g59/7g24/bg23/3ffffbffbffbg20/bg147/bg27/bfffffff3fbfbff",
  "fbfff7g221/bg13/bfffffffffbg19/bfffffbff"]

/-- Packed bitset 48 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask48 : Nat := sunMask% [
  "fffffffffdg14/dfffddg11/bbffddg16/dffffffdg25/bffdg53/dg17/cfffffcg77/bfbfffbg171/bfff",
  "dfffffdfbfeg21/3fafffff9fff7fffffbfffffffdfffff8fffffffffbg13/cfff3g46/7g26/cfffffcfff",
  "fffff7g14/cg131/dfeg25/bfbfbffffffbg20/bfffffffffbg15/efbfbffffffff9fffdffbf9fffffbg20",
  "/73fbffffffff13g19/dg20/dffdfffbffdfbffbffffffdg12/eg10/ddfffffffffafefff9g23/cdg29/dg",
  "115/dffffffbffeefbffeeg11/bg16/dffffffffbg34/dfffeeffffffbfffff9fffdg31/77ffffbfffffdf",
  "fffffbg376/bbg22/7g23/bbfffffbg40/7g16/dg18/7g23/5g41/dffdeg76/ddfffffdg19/dfffeeg23/9",
  "fbfbffffffffdffff9g18/9g168/bffddg22/ddfffffffbfffbfff9g47/deeg228/"]

/-- Packed bitset 49 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask49 : Nat := sunMask% [
  "g29/dg11/bbffddfffffffbffffffffdg113/eg79/bfffbg171/9fffdfffffdfbg23/bfffff3f9ff75ffff",
  "7bfffffffdfffff8ffffffff7bg25/bg50/75ff7ffffeffffff6g13/7g18/dfdfffffeeg118/9dafbg55/b",
  "fffffffffbg17/3fbffffffffbfff5df9f9cg37/11ffff7bfeg11/c6g26/1ffdfbffa7fffff5g24/cg11/e",
  "fff9g13/efffffffffc5g29/dg125/effbg15/ag12/bbg10/bbfffeg19/bg22/bfffefbfff5fffffdg31/b",
  "bg11/bg376/bbg41/3ffffbbffff7bg40/7g15/7dfffdg38/5fff6g53/7ffdff7ffdg50/eefffd5fffff5g",
  "25/7fffffffff6ffffffffdfffdfbg15/dg12/b7fb7f9g20/b7g146/9fffdg23/cfffffffbfffbf3fdg11/",
  "eg47/bg218/"]

/-- Packed bitset 50 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask50 : Nat := sunMask% [
  "g41/bbg53/bg22/bg25/7fffbfffffff7g47/7g51/affffffbg29/bg137/bbfffefffffffbfffeg18/73ff",
  "ffbfffff73fffffbg22/bg11/7fffff33g34/7g11/7g11/77g40/7g136/eg25/bfffbffffffbbg47/bg10/",
  "bg12/bg22/73ffffbfffff33fffffbg34/7ffffffbg15/effffefffffeeg10/eg20/bg20/eg26/bg119/bf",
  "ffefbffeeffffeeg10/ebg64/eg13/bg10/bg24/77ffffbfffff77fffffbg40/33g334/bbg22/3ffffbg18",
  "/bffffffbg34/7fffff77g15/eg18/3ffffbg11/abfffeg43/7g33/eeg76/eg13/bbfffffffffbg12/bg12",
  "/7fffbbfffffbg168/bfffeg23/bfffffff3fffag52/eff3g226/"]

/-- Packed bitset 51 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask51 : Nat := sunMask% [
  "g42/bg53/bg197/bg138/bg11/bfffeg31/7g82/7g23/77g215/bg47/bg10/bg12/bg34/33g40/7ffffffb",
  "g20/efffffeeg10/eg41/eg146/bfffffbg21/bg89/bg30/bg12/bg40/33g334/bbg22/7g23/bffffffbg3",
  "4/7fffff77g56/eg77/eeg138/bg168/bg27/bg294/"]

/-- Packed bitset 52 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask52 : Nat := sunMask% [
  "g42/bg53/bg197/bg138/bg11/bg41/bg22/bg17/3g35/7g288/bg10/bg12/bg28/bg54/bg376/bg12/bg4",
  "0/33g334/bbg22/7g30/bg40/77g134/eeg307/bg95/bg226/"]

/-- Packed bitset 53 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask53 : Nat := sunMask% [
  "g42/bg53/bg108/7g58/bg29/bg138/bg46/7bfffffbg34/7fffff33g100/7g136/eg37/bg47/bg58/3bg4",
  "0/7ffffffbg255/bg120/bfffff7ffffffbg40/33g334/bbg22/3ffffbg18/bffffffbg34/7fffff7g40/b",
  "g12/bg81/eeg307/bg95/bg226/"]

/-- Packed bitset 54 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask54 : Nat := sunMask% [
  "g42/bg53/bg22/bg313/bfffefffffffbg34/7ffffffbg22/bg11/7fffff33g100/7g136/eg37/bg47/bg2",
  "3/bg34/3bg40/7ffffffbg15/eg11/eg31/bg47/bg119/bfffefbffeeffffeeg10/ebg64/eg13/bg41/bff",
  "fff7ffffffbg40/33g334/bbg22/7g23/bffffffbg34/7fffff7g16/eg18/7g17/bg47/7g33/eeg76/eg24",
  "/bg36/bg168/bfffeg318/"]

/-- Packed bitset 55 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask55 : Nat := sunMask% [
  "fffffffffdg14/5fffdg12/bbffddfffffff3ff7ff9ffdffffffdg19/5ffd7ffffdfffff57ffffdfffffff",
  "bfffeg23/6fbfffdg11/6fffffdfffff4g23/eg29/7g25/afff3g21/7f7g13/dg11/dg120/dffcfcfffffc",
  "fff7feg19/bf2fffff1ffffffff3bfffedffdfffbfadg25/13ffdffffdfffff7g20/dg14/7g23/dfffffcf",
  "fffffffdff5ffffffff7ffeg11/dg110/bffffffffbfag25/bfbfbg12/bffefefffffffbfaffffffffbbff",
  "fefffffffffefefbfbffffffffbffd5g19/1fff5ffffffffbg16/7fffff9ffddff7ff7g19/5ffdfffbf9df",
  "fffb7ffff77efbfffffff6feg21/afefff3g24/7ffffffffbfbg134/dfffdefbfffeffffeeg10/eg17/dg3",
  "1/dbfffaffffffdfffeeg12/9fff5g37/9g17/9ffffff7g26/6ff7g10/dffcfffffbg14/bg29/bffffffff",
  "dfffffcffffffffdffdg257/effffffff3g14/eg14/7bg13/bg20/7ffeff3ffbg17/9fdfff67fffffff3g1",
  "4/a7ebff1dg10/6ef9ffddg13/dg11/5ffffe7ffffffffbg18/eg41/eedffddg25/dfffeedffddg16/9f9f",
  "fff7fffffff1fff5g10/37g19/9ffddff7ff7g19/7fff7g124/cdcg22/cffffffffbff7afff95g10/efeff",
  "fffffffdg27/bg226/"]

/-- Packed bitset 56 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask56 : Nat := sunMask% [
  "fffffffffdg14/5fffdg12/bbffddg23/dg19/5ffd7ffffdfffff77ffffdfffffffbg29/bfffdg11/eg11/",
  "4g53/7g25/bfff3g37/dg11/dg120/dffffdfffffdfff7g23/6fffff1g23/ag77/7g29/cg11/dffffffff7",
  "ffeg133/eg71/eg11/eg15/d5g19/bg12/bg26/dfffff7g19/5ffdfffbf9dffffb7ffffffefbfffffffffe",
  "g21/efefffbg35/bg134/dfffdefbfffeffffeeg10/eg17/dg31/dffffeffffffdfffeeg12/9fff5g37/bg",
  "51/7ff7g358/3g30/bg34/7fffff7g27/7fffffff3g16/effffdg10/6eg31/5g14/bg18/eg41/eeg30/dff",
  "feedffddg18/9g12/9fff7g10/77g29/7g23/7g124/cdcg22/dffffffffbff7bfff9g11/eg39/bg226/"]

/-- Packed bitset 57 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask57 : Nat := sunMask% [
  "g24/5g17/bfffdg43/7fff7g11/7g12/bg191/dg125/dfffffdg43/bg40/33g34/dg53/dg11/7g125/bg10",
  "/eg47/eg18/bg16/efbg14/5g19/5g39/dfffff7g19/7ffffffbffdfffff7g217/dfffdffbg38/dg31/dg2",
  "9/bfff5g37/bg51/7ff7g358/3g30/bg34/7fffff3g27/7g41/eg31/7fffff7g27/eg41/eeg35/effffdg2",
  "27/ddg91/bg226/"]

/-- Packed bitset 58 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask58 : Nat := sunMask% [
  "g24/5g16/bbfffdfffffffbg15/dg19/7fff7g11/7g12/bg137/ag41/dg11/dg125/dfffffdg48/dg137/7",
  "g136/eg47/eg35/eg16/5g19/7g35/9fffdff7ff7g19/7ffffffbffdfffff7g217/dfffdefbfffeffffeg2",
  "9/dg31/dffffag10/eeg12/bfff7g37/bg17/9g33/7ff7g10/dg53/bg23/dg269/7g30/bg34/7fffff3g22",
  "/dffff7fffffff7g16/eg16/eg36/e7g27/eg41/eeg34/eedfffdg18/dffff7fffffff9g35/9ffffff7ff7",
  "g23/7g126/dg35/bg55/bg226/"]

/-- Packed bitset 59 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask59 : Nat := sunMask% [
  "g41/bbfffdfffffffbfffffbg33/7g11/7g12/bg29/bg15/6g65/7g25/bfff3g21/7g15/dg11/dg120/dff",
  "ffdfffffdfff7g23/3fffff3g152/7ffeg133/eg47/eg35/eg16/5g55/bfffdff7ff7g19/5ffffffbfbdff",
  "ffb7g217/dfffdefbffffffffeg11/eg17/dg31/dffffaffffffdfffeeg12/bfff5g37/bg17/bg47/dg77/",
  "dg269/7g30/bg34/7fffff7g27/7fffffff7g14/efeg15/6eg36/eg28/eg41/eeffffdg25/dfffeedfffdg",
  "16/bf9ffff7fffffff1g14/37g19/bffffff7ff7g19/7fff7g126/cg35/bg15/eg39/bg226/"]

/-- Packed bitset 60 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask60 : Nat := sunMask% [
  "ffff7dfffdffffff7bffffff5fffdg12/bbffddfffffffbfffff3ffdg26/dffdfffffdffffff7g12/9g27/",
  "bfbfff9g11/efefffefffff9g13/eg41/bg21/bfbfffbffbg46/dfdffffbg114/9fffcfffffcfbfffbffff",
  "ff3g12/3fafff1f9ff51ffff3bfffffffdfffbf8ffffffff1ffffdffffffdffffcffffffbffbg39/7g11/5",
  "fffffffefffffcg14/7g14/efffdfdfffffeg111/9fffdf9f9daf3fbg21/3fbfbg17/efffffff3fbffffff",
  "fffbfffeg11/cf3fbffffffff3fff5ff9f9cdf7fbg20/73fb6fffffff33ff6f7fffffbffdcf75fc6g19/df",
  "fcfff1fddfbffb7g221/dcfbffcffbffeag24/bfffdfffffffbffffebg17/9bfffcffffffdfffecffffffb",
  "fffefbfff5fffffdg31/bfffdfdfffffffff7fbfffff97g40/bfffdffbfbefffffefffffffbfffeg16/ddf",
  "ffffffbffffffffccf99f9cfffffffdg11/dffdeg134/bffefffffffdg12/bfffffdffdffbffefffffefff",
  "ffffddg38/ef3bg11/bfffbffffff3g12/3fffff3ffffbbffff7bffff7fffff3g29/7g20/9ceffff6effff",
  "ff3g14/eeeffffdf5fff6fbffeeebffdcg13/bffffeffffffdffceg10/aff39ff5df9ffc9fffb6fffffff9",
  "g11/7bfb7ffffddfddffef7bff6efffd5ff9f95g19/dfffec19f9dfbfff7ffffffffdf9f9fbfbfbffffff1",
  "g14/b7fffffff3g11/bffdff77ff7fffffff1g23/bffb7g110/bfffcg31/bfafbfbf9g11/efffffffffbfd",
  "g23/dfcfbfffffffbg218/"]

/-- Packed bitset 61 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask61 : Nat := sunMask% [
  "g16/7bg23/bffffdg16/dg42/7g64/eg61/bg21/bfbfffbg171/bfffcfffffcfbfffbg19/bfefff3fdfffb",
  "g13/dfffffcg87/7fffffffeg41/dfffffeg111/bfffffff9defbg45/efffffff3fbg13/eg13/3fbg12/5f",
  "fff9cg28/bfffffffff3g17/7fc6g26/3ffdffffb7g227/cffbfffbg28/dg12/eg23/eg22/efffff5fffff",
  "dg35/dg20/7g47/bg37/dg17/cfffbf9g255/bg41/bfffffbfffffbg62/eeffff7g35/6ffffeffffffeg18",
  "/eg21/effffff7dfffffdg40/efffff6efffd5fffff5g28/dg17/bfdfbg53/7ff7g34/b7g110/bfffcg31/",
  "bfbfbfbg13/efffffffffbg37/bg218/"]

/-- Packed bitset 62 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask62 : Nat := sunMask% [
  "fffffffffdffffff7fffffff5fffdg12/bbffddg16/dg35/dffffff7g12/bg29/bfffdg23/dg77/bfbfffb",
  "g56/bg118/cfffffdg25/bfafffff9ff7bfffffbfffffffdfffffag101/dg14/7g148/eg71/eg24/bfff5f",
  "fffdg27/bfbffffffff3bg20/7g26/bffdfbffb7g221/defbg38/dg31/9bfffeg18/bfffffbfff5g37/bg6",
  "5/bg23/bg20/dg17/dfffffdffffffffdg245/bg23/3g23/bbfffffbg40/7g20/bffffff7fffffff3g23/7",
  "g29/bg26/bg65/ddfffffdg25/dffddg16/9f9g12/9g23/bg14/dffffff7g150/cg31/bfffbfff9g278/"]

/-- Packed bitset 63 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask63 : Nat := sunMask% [
  "g41/bffffdg59/7g12/9g29/bfffdg11/eg89/bfbfffbg175/cfffffcg27/efffffdg23/eg137/dg121/df",
  "ffdfeg47/eg376/deg40/dg12/eg23/eg28/5g41/dg20/7g44/dg23/eg16/ddg17/dfffffeg308/bg61/bf",
  "fffff7g22/efeg15/eeg46/bffffffdg53/eeffffdg34/ddg16/9f9g55/7ff7g34/b7g150/bg15/effffff",
  "fffbfdg27/bg226/"]

/-- Packed bitset 64 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask64 : Nat := sunMask% [
  "ffff7dg10/7g24/bffffdg59/7g12/dg45/efeg87/bfbfffbg175/cfffffcfbg25/efff7fdg23/eg137/df",
  "ffffeg115/dfffddef7g45/eg37/7g339/dffffdffbg32/dg12/eg23/cg22/efffff5fffffdg35/dg20/7g",
  "44/dg23/eg16/ddg17/dfffffeg158/bg44/eg47/eg118/bffffff7g22/eeeg15/eeg24/eg21/affffff7d",
  "fbffddffff7g28/ddffffffffbff7fffff5ffbff7g26/bf9dg16/9fdfffbg51/7ff7g34/b7g148/efbg15/",
  "efffffffffbfdg27/bg226/"]

/-- Packed bitset 65 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask65 : Nat := sunMask% [
  "ff8f8cffffff918f00ffffff332e22110c10519df0bdfc8f332eff91ff04138c00554c441f0c0f130c8477",
  "2ea6ffffff110cc1110e20g108/bdcffeffffff9d8ffaffffffddccfebfaafefd98fabffafabfaafafffff",
  "f9fc8fa9f99fbff88ffdfccg14/dd88fb9dfaffffffff15f9111fdf51ffffff9dd9fd15591155db113df91",
  "9f77b7b95f9151f5f111559111f5b5f175d95755911ffffff1f5991155b3139ff04f5fe4c31ff01ffffff3",
  "3f8023fff1ff1f80039f93133fa2eb9ff8c7bf80071fa08bff88f37f88f75f840g12/31fa20ffffff5f2a1",
  "2g12/99889811081073bf223bf800332a2a99f806337b331108001f08ff531999g12/111881530a20fd4f4",
  "cf32a32f1af00fffffff10824f30890f19880f9f802f32a2af1fa04f74c5cf10f20fffffff30880f55800f",
  "ffffff52881f50af2b94f843f498013cf00ffffff1ff900114930g12/b36faa91fd04ffffff116b081f4b0",
  "f336ba6d55f01ffffff336baf114b20390f44110840158ff0ffffff1108489308705f9b4039ff40332a6a9",
  "1fc541308401908409f08ff9338d0f50841ffffff112fcf910a603f0f44ffffff1f8f50ffffff9f8ac85f4",
  "8515f9840bff8423f2afadff8441f08441f0c401f0f4f1f08c05f2840ffffff1f08c11f4f707d4f47fffff",
  "f33af22ffffff1188f21108125198027bfaa2332aaabff816336a321308021f884f132882554e4effffff3",
  "1f883310a227dfffd1ff8cf11afc8ffffff33fafa35efd851b8c839f9c8b7faea95f8cc33aaea11bdd9ffe",
  "ccf9baaf855e8f8g12/11aae8390f0f1f2f02118f2ag12/ddcffe519f02b9ff8abbafaa91fff7f32f2211f",
  "f061f4f0ff74fd65d0f02g12/75cf6e391f1d19480f1d8f40ffffff1d080119081859981039f810ffffffd",
  "dfd55fba88a1908009f080f1f39915d0800ffffff9988993b3a6fff6f66776e6677ef66fffffff76ef6fff",
  "fff77fe667ffef677ef6efffe767f6e66ffeeeeff6eef7feee6776e66fffffff76ee7777f77b9cffcbfeaa",
  "e99cf89ffffff99c88c99ca98d9d88ab9f8c9ffffff9df88c9fe889bfeafa9fc88f9fd9d9dfccf8ffffff9",
  "9c88b99caa8391f0f9b8f88ddcfccffffff332f22510f1051ff2f39ff1833ff2a91ff04130ff0511ff11f0",
  "f0fffffff551f00ffffff11ff81ffffff3f0f4e99888a73af2affffff310a0899889855dccc39f818776e6",
  "eb3fa2f1388481108281f0c0f334888df888cffffff150b89f10a283d1f35110f0051af00ffffff1109001",
  "f09145f990039f900332b2ab3fb26136914110920ffffff13498f550d00ffffff118981110b2f3fff1f591",
  "955999fbdffffff99999d119915d99d9d3bfb77333b3fffffff131d155119153f3b3f135995f51915fffff",
  "f11199f333b37bb8f8c9bf8a8dfffccffffff9f99b99f8898db98a8bbfa88bbaaaadffecc9f8fc8dfdcdc9",
  "f888f9b8898df8888ffffff9bf889dfceecb98fac110f3f118f22ffffff99faa9350832f1982039f820776",
  "efed9f824f308201108f41f082f3308a05d0a60fffffff10fa11d9b39ffffff91480091af0fffffff11080",
  "01f1810d99c8839f800bfaaaab1f804130800ffffff1f080f9319f1dd8888ffffff11ff81336a22g108/"]

/-- Packed bitset 66 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask66 : Nat := sunMask% [
  "ff8f8cffffff118f00ffffff332e22110c10519df0b9fc8f332eff91ff04130c00554c441f0c0f130c8477",
  "2e26ffffff110c81110e20g108/bd8ffeffffff9d8ffaffffffddccfebfaafafd98fabffafabfaafafffff",
  "f9f88fa9f99fbff88ffdfccg14/9d88fb9dfaffffffff15f9111fdf11ffffff9dd9f915591155db113df91",
  "1f77b3b95f9151f5f111559111f5b1f175995755911ffffff1f5991155b3139ff04f5fe4431ff01ffffff3",
  "3f8023fff1f71f80039f93133fa2ab9ff8c33f80031fa00bff88f33f88f75f800g12/31fa20ffffff1f2a1",
  "2g12/99889811081073bf223bf800332a2a91f806333b331108001f08ff131991g12/111881130a20fd4f4",
  "4f32a32f1af00fffffff10820f30810f19800f9f802f32a2af1fa04f74c54f10f20fffffff30880f51800f",
  "ffffff12881f10af2394f043f490013cf00ffffff1ff900114930g12/336f2a91f904ffffff116b001f4b0",
  "f336ba6555f01ffffff336baf114b20390f44110840118ff0ffffff1108401308705f9b4039ff40332a6a9",
  "1f8541308401108401f08ff1338d0f50841ffffff112fcf110a603f0f44ffffff1f8f50ffffff9f8ac81f0",
  "8515f98403ff8423f2afa9ff8441f08401f08401f0f4f1f08c05f2840ffffff1f08c11f0f707d4f47fffff",
  "f33af22ffffff1108f21108125198023bfa22332a2abff816332a321308021f080f132882554e46ffffff3",
  "1f883310a227dfffd1ff8cf11afc8ffffff33bafa31afd851b8c839f9c833faea91f8cc33aaea11b9d9ffe",
  "ccf9baaf855a8f8g12/11aae8390f071f2f02118f22g12/ddcffe519f02b9ff8abbafaa91fff7f32f2211f",
  "f061f0f0ff74fd6550f02g12/754f66391f1519080f198f00ffffff19080119081059981039f810ffffffd",
  "dfd55fba88a1908001f080f1f39915d0800ffffff9988993b3a2fff6f66776e6677ef66fffffff76ef6fff",
  "fff77fe667ffef6776f6efffe76776e66ffeeeeff6e6f776ee6776e66ffffff776ee7777f77b9cffcbfeaa",
  "a99cf89ffffff99c88899ca98d9d88ab9f889ffffff99f88c9be889bbeafa9fc88f9fd999dfc8f8ffffff9",
  "9c88b99caa8391f0f9b8f88ddcfccffffff332f22110f1051ff2f39ff1033ff2a91ff04130ff0111ff11f0",
  "f0fffffff551f00ffffff11ff81ffffff3f0f0e99888a33af2affffff310a0899889855dc4c39f818776e6",
  "eb3fa2f1308081108281f080f330888df888cffffff110b89f10a28391f35110f0011af00ffffff1109001",
  "f09105f990039f900332b2ab3fb26132910110920ffffff13098f550900ffffff110981110b2f3fff1f111",
  "915999fbdffffff99999d111915d9999d3bfb37333b3fffffff1319151119153f3b3f131995f51915fffff",
  "f11199f333b37bb8f8c9bf8a8dfffccffffff9f99b99b8898db98a8bbfa88bbaaaadffecc9f8f88dfdcdc9",
  "f888f9b8898df8888ffffff9bf889dfceecb98fac110f3f118f22ffffff99faa9310832f1982039f820776",
  "efe91f824f308201108f41f082f3308a0550a20fffffff10fa1111b31ffffff11080011af0fffffff11080",
  "01f1810d9988839f800bbaaaab1f804130800ffffff1f080f1319f1dd8888ffffff11ff81332a22g108/"]

/-- Packed bitset 67 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask67 : Nat := sunMask% [
  "g12/9f9ff5fffffff72eff7d5effffbffffffeg15/79ff7775ffd1f4fff9f8ffd7g17/9f5eg135/dccffff",
  "eefffffffebffefffffffeffffff9fdcfebfbffffffdg22/eeg14/9df9ff1g14/9ff5dfdffffffffbff9ff",
  "f7ffffbdf9ff1fffff75fbff1ffbff17ffff7ffdffffffff1ff9ff9ffbff7ffff7fdfffdg13/7feg19/d7g",
  "16/77ffffdffffff7g28/5ffffffdffffeg15/8g13/efff8ff37fffe9df8f637fff7fdfafe1ff9ffdg17/9",
  "ffdffdffaf6ffffffffbbfef7bg11/8fffff4cffffbffefffcfeff3bfffffafeff5cfef78ffcfffffff71f",
  "f5fffcf4ffffffff2af7ff5af6fffff7bfdffc3ffff7g30/bf7ffeg12/3ffffcffffffff7ff7ddg10/7f7f",
  "ffdf5ff53ffff7ffffff1ffffdg14/5dfffffffebffffef76bfe9dfdf7777ff63f7affffffff977ff5fdfc",
  "f5ffffff1f7fff9f4af4fffff7ffffff9f9ff5ffffffff9effdffcffffbffffffffebf3ffedffcf6dffdf6",
  "bf9effffffffbf3ff7g12/9fbffd9f5ff47ffff7ffffff37bff7g12/7f6effffbffefffefe776fffbffff7",
  "377ff7372efeffffff77eff77ffffeffffff3ffff7bf6ef6g14/bg12/bffffefffffbfffbffbfebffbfebf",
  "fefeffbfffffbg11/affffffeg14/bfffffbfffff9fbffedf9g15/dfdfffffbffebffffebfbfff9ffff7ff",
  "fffebffffedf5fffff7ff7fffff6g14/dfff3g11/dfdg16/dfcffffbffebff8fcg15/dfe3f1affbf7bff3f",
  "3ff7fffef6ffffff9fbbfdbffafffffff7ffffff77fff7g23/efffefe77effefffef6fffefeffeefeg11/7",
  "fffff7fffffffffef7ff7ff7g114/dfcfffdfdffdffffffffefffdfcg20/edffffedfdffeffdffddfdffff",
  "fffffdffffdffffffdffffdg17/ef7g11/5effffdedg11/dfdg13/7fdfff5effcfffffff7fffdfffdfcg11",
  "/dfffffefffffffd8ffcg20/6fffffbffefffffcf7affffffff6fffffff58ffcfffffff74g17/aff5ff6g1",
  "0/d9ffd9ddg11/bg15/bffffff73fffffffff171ff7777fffff7ffff75ff5fdfff7ffffff1f3fffbf7ff7f",
  "ffffffff9feg18/dfddffffbffebffafebfabfedffefe9fbffeffdfffbfebff9f8fffdffdg34/bff7g14/6",
  "efffffffefffafeff6ffefffef6fffef6ff6fffff6bfffffff7g21/bffffffff9dd9fdd5g11/dd9ff7f7g1",
  "2/9fdbffffffdfdf7g12/bf7bffd75fffdffdfdg14/7bf7g108/"]

/-- Packed bitset 68 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask68 : Nat := sunMask% [
  "g12/9ffff5g12/7d7g38/dg11/d7g17/bf7g138/dg32/9fddffbfbg45/bg20/9fffdfdg21/dfdff9ffffff",
  "dfbffbffbff1ffffffffdg14/bffbg158/37ffffddfdff3ffffffdfbff5fffffdg26/bf7g13/7bg11/bfff",
  "ff5dffffbg11/3bg10/5dffffbg10/73g23/7ffffffff7bfffffbffff7g30/bg17/bffffdg11/7ddg21/7b",
  "ffff7ffffffbg20/dg15/7fbg14/bffbfffffffff7fffffdfdf7g15/bfffffff7g11/7g12/dffdg20/dfff",
  "ffdffdffffdg11/7ff7g36/bg25/bg21/bfffffbg68/bg10/bfffffffffbffbg16/bg11/bg41/9g23/bg11",
  "/bg29/7ff7fffff7g18/bg11/dfdg16/dfdffffbg27/bfbfffbffbffffbg21/bffbg15/7fff7g71/7g14/7",
  "ff7g120/dfdffdg12/dg29/dfdfffffdffdg12/dffffdg31/7g17/dfdg33/dfffdg15/dfdg86/dffdg32/7",
  "g11/bg40/73g11/7g17/7ff5fdfff7g14/7g35/ddffffbfffffffffbfbfffdfffff9fbfffffdg159/ddg13",
  "/dff7f7g22/dfdg20/d7dfffdffdfdg17/7g108/"]

/-- Packed bitset 69 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask69 : Nat := sunMask% [
  "g14/9ff5fffffff72fff7d5effffbg29/dffdffffff9f9ffd7g17/df5g137/dfffffeeg19/effffffffdcf",
  "fbfbg29/eeg272/77fffeddfcfef7fffffdfefeffffffdg20/dffdffef6fffffffffbfef7bg11/9fffff5c",
  "ffffbg11/3bfffffafeff5cffffbg10/73ff5fffefeffffffff3bffff5ff6fffff7fffffc3ffff7g30/bff",
  "ffeg12/bg16/7g12/7g11/bffff7ffffff3g20/dg15/7fbfeg12/bffag19/7ffffff3f7fffff4afffffff7",
  "ffffff9f9ff7ffffffff9fffdffcffffbfffffffffbffffedffffefffdffff9eg10/3ff7g12/9fbfff9f5g",
  "149/bfffffffffbffbfeg14/bg11/affffffeg14/bg11/9ffffedf9g15/dfffffffbfffffffffbfbfff9g1",
  "1/bffffeffffffff7ff7fffff6g14/dfffbg11/dfdg16/dfcffffbg24/dffbg13/3ffffffefeffffff9fbb",
  "ffbffbfffffff7ffffff77fff7g30/77effefffffefffeffffeefeg17/7g14/7ff7g114/dfcfffdfdffdff",
  "ffffffefffdfcg20/efffffeffdfffffdffdg24/dg22/ef7g11/7effffdedg27/7fffffffffcg11/dfffff",
  "eg17/eg11/dg38/eg16/ddffdfffffff74g23/6g10/d9ffdbdg12/bg22/77g10/73g17/7ff5fffff7g12/b",
  "f7g14/eg18/dfdfffffbfffffffffbfbffedffffeffbfffffdfffffffff9f9g146/dddg16/7g24/dg22/d7",
  "g27/7g108/"]

/-- Packed bitset 70 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask70 : Nat := sunMask% [
  "g14/9ff5fffffff7affffd5effffbg33/df5fff9f9g21/df5eg135/ddffffffeffffffffbg17/9fdeffbfb",
  "g266/eg36/b7ffffbdfcf6bg14/dg20/bffffffffef6fffffffffbfef7bg18/effffbg11/bbfffffafefff",
  "efff7bg10/7bff7fffef7ffffffffbbfffffaf6fffff7ffdffefffff7g32/7g47/7fffffffffbffff7ffff",
  "ff9g19/dg16/7ffff9dfff7ffffffbg11/9ffff5fffff7g12/9fdff4fffff7ffffffffdff5ffffffffdfff",
  "fffcg16/7ffffffffefffdffffdeg10/7ff7g20/5ffeg122/bg17/efffffbfffbfffffbfffffbffffeffbf",
  "ffffbg11/eg27/bg11/df9g15/dfdfffffffffbfffffbfbg23/dg29/dfffbg11/dfdg16/dfcffffbfffbff",
  "dfdg18/bffag19/7ffffffffbbg58/effffffff7ffffffffeg35/7ff7g116/cfffdfdffdffffffffefffdg",
  "23/dffffedfdfffffdffdffdfffffffffdg11/dg22/ef7g11/7fffffdfdg13/dg15/dfff5fffdg11/dfffd",
  "fdg17/eg11/dg26/bffffffffdffbffffffff7fffffff5bffdfffffff77g34/ddffdfdg35/77fffffffffd",
  "f5ffff77fffff7ffff75ffdfdg18/7g12/9feg20/ddffffbfffbffbffbfabffdffefe9fbfffffdffffffff",
  "f9f9fffdg55/6g12/bffff6ffffffef7fffeffff6fffff7ffffffff7g21/bfffffffffdfbffd5g11/dg19/",
  "9ffbffffffdfdf7g18/d7ffffdffdg17/bf7g108/"]

/-- Packed bitset 71 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask71 : Nat := sunMask% [
  "g14/bff5ffffffffbfff7dffffffbg23/bff7ffffff1f7fffffbffd7g17/bf7g138/dg14/bg17/9fddffbf",
  "bg46/df9ff1g14/9ffddfdg11/9fff7fffffdfdg11/bffbffbff1ffffffffdffffffff5ffdffbffbff7fff",
  "f7fdfffdg35/d7g16/7g12/7g28/7g45/9ff37ffff9df9ff3ffff7g12/dg26/bf7fffffffffbffffbg11/b",
  "g23/bbfffffbg10/bg10/7bff7g23/7g108/3ffff7ffffff3g29/bffffff7ffffbdfff77fffffbg11/bfff",
  "f5fffff7ffffff7fffffbg10/7g11/7g15/dg16/7g12/df7ffdg14/7g20/7ff7g12/3ffff7g12/7g17/7f7",
  "ffffffff7bfffffbfbg15/7g11/7fffffff7g17/bg23/bfffbfffffbfffffbg13/bg51/df9g15/dfffffff",
  "bfffbfffffbfbfff9g17/df5g33/bg11/dg29/bffdfdg18/bffbffbffbg13/7g12/bffbg14/7ffff7g41/7",
  "g23/7g20/7ff7g116/dfffdffffdg12/dg23/dfffffdfffffffdffdffdfffffffffdffffdg49/dfdg13/dg",
  "15/dfffdfffdfffffff7fffdfffdfdg29/dg35/dg11/7g20/7g39/ddg35/77fffffffff5f5g11/7ffff75f",
  "fdfdg18/7g12/9g22/ddffffbfffffffffbfbbffdfffff9fbfffffdffffffbff9f9fffdg138/dffffddg13",
  "/dff7g24/dfdf7g18/d7ffffdffdg19/7g108/"]

/-- Packed bitset 72 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask72 : Nat := sunMask% [
  "g13/1ff59fffffff32f7a5d5cfcd99ffabdfddfffffffbfffdeffffff754e5fffffff131fff777eg14/d79",
  "f7g134/ddffefffefefddffbbffbffffbafbffffffffdcfbbfbfffffffffdfdg15/dd9bfbg115/bff7ffdf",
  "edc73ff7bfffffff3ff7afffffff1fffaf9f9ff7ffb7ffffffefffc5ff1ff5fffffff77ffdg20/7fa78g11",
  "/eg13/dfffaffffff73fffa7ffdff33ff7a9dfc5ef3ff7bb9fedfffffff53ffdg13/99fdffd7fe7affffff",
  "fbfafef3bf5ffffffff30ffcff4cfcf79ffefbf9dff32afefbfadef74c5ff32f7ffffffff33ffff7fe7eff",
  "fffff739ddf78afeffffffffc9dafbff7bg14/6ffeg14/6ffafdfd5ffffffff16b5ffffffff36ffff77f7f",
  "fffffff3fbffffffffbfff7fb988d915bg18/cfd5ffffbffffff33aafb99fcffffffff39fa5g14/77e7fff",
  "ffff113fdf978a79ffff7fffffff9f9f59ffffffff9ff85ffcfd5f9ffaffffdf3f3afadfffdefffd5f7f5e",
  "5fffffff3f3fff7f7f7fffffff1f1fd99fdf79g114/bffffffbbffbfffffffbfffbffeffeffbfffbbfffff",
  "ffffabffffefbaffbbbbg10/baffffffffeg12/bfaffabfff7f9fbfdf5f9f7g13/dddfff55dfffbdffdfbf",
  "bffffdfffff7ff7fb7g11/77fffff7f7g14/7df7fbbffffbbeaff5fdg11/3ffbfd6cfc59bffa3ff9g17/df",
  "fb9caffffffff1f3fff7f7efeffffff9999f9g14/eefeg24/7ffffe7fffff77ef7efffe7eff6effffeeg10",
  "/efff777e7efffffff77ffff7ff7g109/bbff7f9fcfdfdddfddfffffff36f7e5f4fff51fffff9ffdf33fff",
  "abfff5ef34ffbf7dg15/777f7fffffff55ffddg10/7fddcdfe77g11/7ef7eddcdfcfffffffdg14/7ff7dd7",
  "f7fcfffffffff7fdffffffffefffffff7fffff7ff7ebfff7f9dfff8g26/9ffa3bf9dfbbabfabbfb7efbedd",
  "f311b7fffffff574fdfff7fffffffff11fff9978f7ffffffff99bfdb9dg10/99ffdfffffff99fffbbfbffb",
  "33b7ffffffff31ffff11b7fffffff935ffff77f7g13/bffb7fbbffff9bf8f8dfffddg11/9dfddfddf9ffab",
  "bfbffbbaafadffedeffffffffdedffffffffb8fdg13/dffdddfffffffbfffff98g16/9fff9fd4cfef1dffa",
  "f9f9fff76efefffc7ff30c7bf54g10/30fffff7e7ffffffffd9ff9ff9bf9fffffff9fbdd91ffdffffffff1",
  "fffd5ffffdd9ffff7dfbdfbfffffb9fbdg19/d7g16/13ffddb7fbg110/"]

/-- Packed bitset 73 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask73 : Nat := sunMask% [
  "g13/1fffbfffffff3effbg11/ag17/effffff754effffffff9bdfff7f7g15/dfdg137/dffeg11/bg20/dcf",
  "fbg34/bg251/bg11/affffff77fffaddfcfef7fffffdfeffffffffdg20/dffdffefafffffffbfbfef3g11/",
  "bdffcg11/efffffffbfbfefffafeffdcfff3g11/3fffffffefefffffffff9fdffdbfeffffffffdffefffff",
  "bg35/afdg11/dg11/7g28/bg11/dg36/3ebfbg12/3bfag26/3f7fff9fcafdg12/9fdffbffffffffdffag18",
  "/bffffadffffefffdffff5effffffffbf7g15/bf7ffb9fdffbg161/ebffffeg20/eg21/bfeffebfffff9ff",
  "fffdfdg51/bg13/7fffff7g17/dg11/efffdfdg48/dffffceffffffff5f7fffff7efeg26/effeg29/effff",
  "ff7feffefffffefffeffffeeg10/efffff7g129/bbffff9fcg17/effefffffffbg10/bbfffafffffefbdff",
  "fffdg32/dg15/dfeg77/eg17/efffffffdfffcg29/ag13/bfffefbffff71g11/75fffff7fffffffff7ffff",
  "9g13/9dffdb9g11/9dffdg19/37g10/3ffffff7g10/35fffff7g15/bg12/bfffcdg28/effffffbbfffadff",
  "ffeffffffffdg11/dg20/dfffffffbfffff9cg16/dfffdfffffffbg12/6ffffffefff35cfff54g10/34g23",
  "/dbfdfffffffbfbfddg12/1fffdfffffffbg10/bffffffdg22/d7g136/"]

/-- Packed bitset 74 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask74 : Nat := sunMask% [
  "g13/bfffbg19/bfffbg12/bg23/9bg22/dg154/bg24/bg293/77g10/77fffffdfdfff7g16/77g19/dfff7g",
  "125/bfffbg37/dfdg11/bfffffffff3fffff7g13/bffffffffbg12/7g22/7g11/33g16/7g18/7g16/97fbf",
  "dg17/bg11/9g11/bffffffbfffffdg23/bg22/9g131/bg11/bg24/bg11/bg35/bfffffbg35/7g18/dg10/b",
  "g365/bbg34/73g10/33g34/77g10/7ffffdg114/bffffffdfff9g29/bg12/bbfbfffffdff3ffbg26/3ffff",
  "9bg12/9fbfdfbg11/9fffdfffffffbg10/bg20/bfffffffffbg22/bffbffbbfffffbfffdg17/9g18/bbfff",
  "fdg46/dfffffffbfffff9g21/9fffffff3fffbg21/dg15/3g25/bfdfffffffffbfdg13/bfffdfffffffbg1",
  "0/bffffffdg22/d7g23/7g112/"]

/-- Packed bitset 75 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask75 : Nat := sunMask% [
  "g13/3ff7bffffffffef7efffffffbfffabdfddg12/eg18/dbffffff7eg18/7g150/bfffbg16/deffbg13/d",
  "g16/ddg118/bfffffffffdf3fffbg19/bfffaf9f9g13/efffdg41/bg27/dg23/7ff7ffffeg39/dfdfffffe",
  "g119/9deg38/eg16/debdg26/7fbffffffffbfff7ffffffff7g34/b3efffbbfeg11/e7g16/e7ffffffff17",
  "fdfbfea7fffff7g12/bg11/cg11/affffffbg10/efffffffffe5fffffffbfffffffff7g11/ddg127/bfffb",
  "fffffffbg16/bbg10/bffffeffffffbbg11/beg21/bfefffbfffffffffdg31/bdffdfbg17/b7g364/bbfff",
  "fffcg16/bg11/bfffff9ffffbbffffbfffffffdfffffdg27/ddfffdg10/7fffcdfef7g14/7eg38/cg11/dg",
  "16/7g10/bffffffdfffcg30/bffddfffffffbbfb7effeddfb95b7g15/7fffffffff99fff9g13/ddffdg13/",
  "dfffdg20/7g11/dffff77f7fffffffffdfffff7f7g17/7g117/dg20/dg11/bffffffff6ffffffeffffecff",
  "ff4g11/7fffff7eg17/bfffffffff9fbddg13/bfffdg15/bffbfffffbbfbg20/dg23/bffbg110/"]

/-- Packed bitset 76 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask76 : Nat := sunMask% [
  "g13/3fffbffffffffeffffd5efcffbffag17/eg18/9b9fffff7eg14/df9g136/ddffffffefefffffbbg19/",
  "deffbfbg27/dg238/eg13/dfffefffffffbfffaffffffb3fffbbdfcfefbg17/bg16/bffdfffffefeffffff",
  "fbfbfef3bg17/eefeffbffefffffffbabfffffefeffeefff3ag10/3bffffffeg10/bbffffbafeffffffffc",
  "9fefffffbg14/effeg14/6ffbfdfdfffffffffd6bfffffffff76fffff7g12/bffffffffbg12/7g19/cfdff",
  "fffbfffffff3fbfb99fdffffffffbbfag17/eg10/7fff9feafdg17/bffffffff9ffcfffcfdffbfffffffff",
  "bf3ffbfffffeffffffff5effffffffbf3g17/7ffdbfdg125/bffbg14/effeffffffbg10/bbffffeffbfffb",
  "fbg11/eg21/bfaffebfffffffbfffffbg15/dfdfffffffffbfffffbfbg15/bg19/7g17/dfffbbg29/dfcfc",
  "fffffabffdg17/dffbfcag17/effffffff9fbbf9g14/effeg29/effffffffeffffffeffffeeffffeeg10/e",
  "fffff7g129/bfffffffcg17/efffdg17/bffffbffffffffcfffffdg27/dffffdg15/dfef7g15/eddedfcg2",
  "7/dffffeg38/efffffffdfffdg26/bffbfffffffbbffbfbg11/13g10/77fffff7g14/9g13/ddffdg37/77g",
  "11/dffff77fffffffffd75fffff7g28/bf9fcg26/bffebffbffbbabfbdffefeffffffffdg10/b9g20/dg14",
  "/8g20/dff4cfefffffbfff9ffff6ffffffcffff2cffff4g35/dbfdfffffff9fbfdf3g11/9fffdg15/bffbf",
  "fffffdg22/d7g25/bg110/"]

/-- Packed bitset 77 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask77 : Nat := sunMask% [
  "ffafdcfffffff1ff79g13/54edcfffffaffff9ffffffffdff8eff8ef8ffffffff4f4fffffffff6eg16/3e6",
  "g122/d9ffbfffffffdfffffffefffffffbfffbfffffbg10/dffbfffbfbffffffffdg16/dg119/9fffcfdff",
  "fcfbfffbfffffff3fffeg15/dfffbg13/efefffef9g61/defddg10/effffffff7ef7ffdfcdg15/5dffff5f",
  "fdg13/dfddffffeefffeffffbffbef3bf7bg14/effeffbfaafffffff3afabfbffeeffef7ef3ffabg25/7ff",
  "ffffbffffd7ffdffe99ef7df7dg10/5ff54d7cg14/6fbbfdfd9efffffffd6bbfffffffff6ffeff5f5fffff",
  "fff77bbfffffffff3f5cfd8fecf59g17/4ffcffbfeafffffff33f6bf9ffffff8fc8fb3f6bg11/9ffef7fff",
  "fffff13fdfff2f7g222/dffffcffbbff9fffffffbg20/dg12/efbbffbg14/eff8ffeffdg14/afeffdbf9ff",
  "fbf9fff9g16/dg14/9fffbfbffdg11/7ffffff5f5ffffffffd5f5g20/bbfbffbefbfffbff9g13/dccddfff",
  "fbbfffd9ffffffffdfddffffccff9a9a9fffdcffffffffdedcffffffff9b999ffffffffeffeffefeeg13/7",
  "effeg11/eg16/7fffeeeeffeeefffffffffefffff7f7ffffffff77fffff7f7fffffffffefeffdg11/9efff",
  "fdcfdfffffag17/8fffef8fffeg31/bfffefafffffbfffcf8fffdffdg10/afffffddffffafffff9fffffab",
  "ffff8fffcffbfffffdffcfcfffffffffdfeg11/99g13/bfbaef3ff7bfffffff3ff6efffefefffffefffb3f",
  "f7ff6ffbfaaffbff7bf3fa2bffff6ffffffaffffeffffffff7fffffffaaffdff3dfdbf9dffbf7ffffffff9",
  "bfddg10/bbfff91ffbbbbbfbfb3fff7d5df93939g15/dddfffffff9b99g14/dddfdfdfffdfffffffdfffdf",
  "dddg12/7fff7g16/77f7fff7f7fff5fffff5d7dg14/7f7ffbaf9cfbf9acfffffdg20/bfbbfffbbffbababf",
  "ffecefffffffffdfdffcfcffffffaffceeg10/b99ffffffffbffcff9g20/dff5dffffbffbffffffff6ffff",
  "ffcffff2ff8ff2cfdff4dffff2ffaffcg17/bbfffffffff9fb9cf1g11/3ff8cfffefeffffeefff99ffffff",
  "bfbfabefbfc88fffffffffdcg10/dddfffffff3ff99fffaag109/"]

/-- Packed bitset 78 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask78 : Nat := sunMask% [
  "ffffdcfffffff1ff7dg14/6efeg10/dg12/effcff8g38/3e7g134/dfffffffeg28/dg17/dg16/dg119/bff",
  "fefdfffdfffffbg11/eg15/dg19/efffff9g61/dg23/7fffffffeg39/dfdfffffefffffffffbfffef3bf7b",
  "g14/effefffffafffffff3affffffffeffef7eg38/bffffdfffdffe9def7fffdg14/6ffeg14/6ffbg13/d6",
  "bg10/eg16/77bg12/ddfffffff5bg17/6ffefffffafffffff33f7bfbffffffaffafb3ffbg25/13fdfff3f7",
  "g230/bbffbg41/effbg17/effbg20/efffffffdfffbfdfff9g31/dfffbg58/bg31/efffffffbfffddg17/d",
  "ff9e9fdg25/9b9f9g11/effeffeg17/eg11/eg16/7fffeefeffeeg10/eg23/7f7g117/cfdfffdffdg35/bf",
  "fffffffcffbfffffdg28/d9g17/ef7ff7g12/efffffeg28/7g32/7g11/dfffdfffffdg29/bffff5ffbbbfb",
  "fbff7ffffdddf939f9g25/9b9g15/ddffdfdg36/7g16/77g35/7f7ffffffffbf9fcfffffdg20/bffbfffbf",
  "ffbabfbfffefefffffffffdfdg11/bg16/ddg11/cg23/dff7fffffbffbffffffff6g11/2ff8ff2g14/bg21",
  "/bfffffffff9fbdff1g31/9dffffffffbfbg39/3ffdffffbg110/"]

/-- Packed bitset 79 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask79 : Nat := sunMask% [
  "g16/7bg23/bffffdg59/7g150/bg20/dg17/dg16/dg119/9fffcfffffcfbfffbg27/dg23/eg64/eg22/7ef",
  "7ffffeg22/5g16/dfddffffeg111/d7ffffff9deg38/6g16/d6bg10/7ffeg13/77bg10/7f5ffdcffdf7g35",
  "/3ff7g44/17fdfffef7g230/bfffbg41/eg20/effeg20/effffdffdfffffdg35/dg20/7g85/ddg17/dff9e",
  "9g27/9f9g232/eg110/ef7ff7g11/7g20/7ff7g44/7g11/dff7dfffffdg29/bfffddffffffffbff7fff7f5",
  "ff979g27/9f9g15/ddffdg34/7fff7g29/5g25/7g114/cg35/bffffffff6ffffffeffff6fffff6g11/7g24",
  "/bg218/"]

/-- Packed bitset 80 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask80 : Nat := sunMask% [
  "ffffddg10/7g24/bffffdg18/9g40/7g150/bfffbg19/bg151/bfffcfffffcfffffbg27/dg23/eg135/dfd",
  "g15/bfffefbfffbg22/eag16/eeg49/dfffdfffddef7g53/dfbg27/7fbg12/dffdfffdg28/eeg22/c8ffff",
  "6g26/9ffdfffff7g222/dffffdffbfffbg28/dg12/efffffbg17/8g22/effdffdfffffdg35/dg20/7g85/d",
  "dg17/cff9f9eg26/9f9g174/efffffcg108/bg49/bfffffbff7g24/eg13/bfeeg10/a6g12/eg13/7ffffff",
  "fafffdff7dffffddffff7g24/bfffddffffffffbff7fffffddf9f9g27/9f9dg14/dfdfdg94/7g114/cg35/",
  "bg23/8fffdg13/ag21/bg218/"]

/-- Packed bitset 81 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask81 : Nat := sunMask% [
  "ffffdcg10/7dg14/6ffeg10/9g11/beffcffcffffffff4f7g29/7g189/dg16/dg129/dg13/7g45/dg62/eg",
  "47/7g22/dg21/effbg17/effeg14/bfbfffffffffeffef7ffbg33/bffffdfffdffef9ef7fffdg14/7ffeg1",
  "4/7fbg14/d7fbfffffffffeffeg13/77g17/8ffcff9g17/6ffeg14/bg11/8ffcff3g14/dg13/d3fffff3g2",
  "33/bg44/effbg17/effeg28/9fffffdfff9g31/9fffbfbg23/dg45/bg17/eg13/dg17/dffdaffdg25/dbfd",
  "g12/effeffeg46/7fffffffffeg11/eg143/eg53/eg11/eg44/ef7ff7ffffffff7fffffffffeg10/7g20/7",
  "ffffffff7g20/7g11/dff3dffff9dg16/dg17/9fffffbfffff3fffffddg31/dffbg24/dg32/7g23/7f7g27",
  "/7f7g114/eg26/7fffffbg11/7g14/eff3fffff7ffffffffeg34/9eg16/bffffffeg10/dg11/beffffbeg1",
  "0/dg20/7ffffffffbg109/"]

/-- Packed bitset 82 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask82 : Nat := sunMask% [
  "ffff9cffffffff9f35g13/dce54fdbfffffff9g11/9eff8ff4ffffffff0f3fff8f9dff3eg16/3e7g110/dg",
  "24/defffffefffdg24/dfffffbg28/dbeg17/b3g16/bffffff7g10/bbffffbfff7ff3ffffffff7fbffffff",
  "7ff77fbfff7f7fffffffff7bbg12/7fdfffdfffff7fffffffffefffffffffdfffffffffdg17/7fffffdg45",
  "/bfeg15/8g23/bfffdf8feg15/dfffffffdg13/5fbf5fffaf6fffffffffb36f7bf3g15/eef6ffffafffff3",
  "fffbb3ffffeefffeefef7ag10/7bfb7fffef7g14/bafffdffd4ff4984ffff75fffffffff98ffdcd7cg14/6",
  "fag14/d7bffffff2fffefafff5f4fffffffff6bg13/5ff9ff4f59g17/cff4fffffdffffffffbffff5fff6f",
  "faff6ffbffeffaffffffff5ffaff7fffffff5afffffbff6ffff54g10/77g14/cc55g10/5fff6ffffffd56f",
  "f4d44ff7cg10/6fe7ffff55ffffffff7ec5ff6f76g13/7bf37g22/effffbffff7fffffff76ff7b37f72afe",
  "ffbg12/e6ffffffff7fbf7ff2a2g14/7bg17/effeg16/effffffeffbfffffbg11/efffffeg25/9fff3f4ff",
  "f9g31/9fffbfbfffffffff3f2fffffffff5f0fffffffff1f0g17/efffff7ffffffffdff7g16/e7efffffff",
  "ffd5dg15/ecefdf8fcffffeffffffffdfdc5fffffffdf8ddg11/effefeeg46/77ffefeeffeg11/efe7ff7f",
  "7fffffffffefe7ff7f77g116/cffffffffdffffffffefefffffdcffffefffffddffffefffffdffffffefff",
  "ffdffcfcfffffffffdg13/cdg16/cef7ff7g11/cffdfdfcg10/5dg10/effffd5ff5fdfcffffefffffcdfff",
  "dcdfffffff5ffdffffffefdff35ffbf9dg14/bb9fffff55ffbfbdfffb9dffbbbffffb37fffdddf539fdfff",
  "ffff77fffffbfbffffffffdb9bg14/d5d7dfdfffdg32/7g16/77fffff7f7ff77fffff5d7g15/7f7g10/9ac",
  "g20/dddfff9ffdfffbbfffabaffffeeeffefccfffffdff8d8fff9f9dff9fbg24/eff7ffffffff7ffffffff",
  "faffffeff6ffbg11/6ffffffff7fffff6ff2affff2ffffffff7ffag18/bfffffffffdfbf6f5ffbg10/89ff",
  "ffef6fdffdffff99ffffbbff7fbbg16/d9ff7fffffffd9g12/7fffab6g108/"]

/-- Packed bitset 83 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask83 : Nat := sunMask% [
  "g14/bff5g13/dfff5ffbg23/bff5ffffffff7fffffbffdg20/7g173/dg72/bg17/bg23/bfffffffff7g33/",
  "7fffffdg35/dg17/7fffffdg45/bg45/df9g17/dg29/bg11/bffffbg35/bbg27/7bff7g137/7fffff5g23/",
  "5g19/dfff7g23/5fffff7g50/ddfdg14/7ffffffdffff5dfdfffdg19/dg11/dff7g17/bg30/bffff7g11/7",
  "bfffffbg34/7bg16/bg101/3fffff9g35/bg70/dg31/dfdg21/9g19/7g11/dg89/7g140/dffffffffdg17/",
  "dg35/dffdg26/dg125/dg14/bffffffff7ffbffffffffdffbffffffff7g20/7g35/7ffffdg60/7ffff77g3",
  "6/9g22/dfffffbg41/9g35/7ffffffff7g17/7g14/7ffffffff7fffff7fffbffff7ffffffff7g21/bg11/b",
  "f7fdg13/dg17/bg33/7fffffffdg17/bf7g108/"]

/-- Packed bitset 84 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask84 : Nat := sunMask% [
  "g14/9f7dg13/dce5cfdbg19/9eff8ffcffffffff5f7fff9fbfff3g17/3e7g142/efffdg24/dfffffbg29/b",
  "g18/bbg23/7g10/bbffffbffffffbffffffff7fbffffff7ff7ffbfffff7g30/dg25/dg33/dg91/dfcg17/d",
  "g41/bbeffbf7g15/effeffffbfffffffffbbbfffffffffeffef7ag35/bbg10/c99effff7dg13/dcdfcg14/",
  "6fbg14/d7bffffff7fffefbfff5f5fffffffff7bg16/9ffdfd9g17/cffcg14/bffffdffffffaffeffbg14/",
  "dffbg11/bfffffbfffffff7g27/dc5g11/dfff7ffffffdg10/7cg10/7fffffff5fffffffff7fffff7f7g12",
  "3/bg17/effeg23/effbfffffbg11/eg31/bfffbfdfff9g31/9fffbfbg11/7fffffffff5f5fffffffff1f1g",
  "52/efefffffffffdg19/efff8g29/bfdg11/effeffeg46/7fffffffffeg11/efffff7f7g135/cffffffffd",
  "ffffffffefffffffdg23/dffffffefffffdffdfdfffffffffdg14/dg17/effff7g18/eg28/7ff7g44/bfff",
  "ffbdg26/bfffffff9fffbfbfffff3fffffddg13/77fffffbg11/bg22/dg36/7g16/77fffff7f7ff77fffff",
  "5f7g15/7f7g10/9bcg26/9g11/abbffffefeg11/dffdfdfff9f9dffbfbg24/eg26/effeffbg11/6g14/eff",
  "2fffff7g11/bg18/bg11/bfffdg14/bffffffffdffdffff99g32/7fffffffd9g16/bbg109/"]

/-- Packed bitset 85 in the quad geo2r10pos y certificate. -/
noncomputable def certificateQuadGeo2R10PosYMask85 : Nat := sunMask% [
  "ffffdcffffffff9f7dg14/effefdffffffff9g11/9effcffcffffffff0f3g27/3f7g146/dg59/dg56/bg11",
  "/bffffffff7ffffffff7fff7fbfff7f7g30/dg59/dg91/dg27/dg13/5g21/effbf7g15/effeffffbffffff",
  "fffbfbfffffffffeffef7g36/bffffdfffcffef9effff7dg10/dfffff7eg14/6fbg14/dffffffff3fffefb",
  "fff5f5fffffffff7g14/dff9ffcff9g17/effefffffdffffffffbffffdffffffeffeg17/dffag10/5bffff",
  "fbg233/bg44/effbg17/efffffeg25/9fffffdg35/9fffbfbg23/dfffffffff5f1g65/dg20/dfffdg16/df",
  "fffffffdffdg12/effeffeg68/efffff7f7g135/cffffffffdg28/dg24/dffdfdfffffffffdg13/dg18/eg",
  "34/7g17/7ff7g29/7g14/3fffbfbdg14/bg13/bdffffbfffbfbfffff3ffffffdg14/7g16/dbfbg24/dg32/",
  "7g23/7f7fffffffff5f7g17/7g11/bdg26/9ffdffffffffbfbg18/dffdf9fffff9dffbfbg138/eg16/9fff",
  "fffefdffdfffffdg11/bg17/9g11/9g17/bg109/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R10PosYMask0
private noncomputable def m2 : Nat := certificateQuadGeo2R10PosYMask1
private noncomputable def m3 : Nat := certificateQuadGeo2R10PosYMask2
private noncomputable def m4 : Nat := certificateQuadGeo2R10PosYMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R10PosYMask4
private noncomputable def m6 : Nat := certificateQuadGeo2R10PosYMask5
private noncomputable def m7 : Nat := certificateQuadGeo2R10PosYMask6
private noncomputable def m8 : Nat := certificateQuadGeo2R10PosYMask7
private noncomputable def m9 : Nat := certificateQuadGeo2R10PosYMask8
private noncomputable def m10 : Nat := certificateQuadGeo2R10PosYMask9
private noncomputable def m11 : Nat := certificateQuadGeo2R10PosYMask10
private noncomputable def m12 : Nat := certificateQuadGeo2R10PosYMask11
private noncomputable def m13 : Nat := certificateQuadGeo2R10PosYMask12
private noncomputable def m14 : Nat := certificateQuadGeo2R10PosYMask13
private noncomputable def m15 : Nat := certificateQuadGeo2R10PosYMask14
private noncomputable def m16 : Nat := certificateQuadGeo2R10PosYMask15
private noncomputable def m17 : Nat := certificateQuadGeo2R10PosYMask16
private noncomputable def m18 : Nat := certificateQuadGeo2R10PosYMask17
private noncomputable def m19 : Nat := certificateQuadGeo2R10PosYMask18
private noncomputable def m20 : Nat := certificateQuadGeo2R10PosYMask19
private noncomputable def m21 : Nat := certificateQuadGeo2R10PosYMask20
private noncomputable def m22 : Nat := certificateQuadGeo2R10PosYMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo2R10PosYMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R10PosYMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R10PosYMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R10PosYMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R10PosYMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R10PosYMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R10PosYMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R10PosYMask29
private noncomputable def m30 : Nat := certificateQuadGeo2R10PosYMask30
private noncomputable def m31 : Nat := certificateQuadGeo2R10PosYMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R10PosYMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R10PosYMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R10PosYMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R10PosYMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R10PosYMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R10PosYMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R10PosYMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R10PosYMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R10PosYMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R10PosYMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R10PosYMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R10PosYMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo2R10PosYMask44
private noncomputable def m44 : Nat := certificateQuadGeo2R10PosYMask45
private noncomputable def m45 : Nat := certificateQuadGeo2R10PosYMask46
private noncomputable def m46 : Nat := certificateQuadGeo2R10PosYMask47
private noncomputable def m47 : Nat := certificateQuadGeo2R10PosYMask48
private noncomputable def m48 : Nat := certificateQuadGeo2R10PosYMask49
private noncomputable def m49 : Nat := certificateQuadGeo2R10PosYMask50
private noncomputable def m50 : Nat := certificateQuadGeo2R10PosYMask51
private noncomputable def m51 : Nat := certificateQuadGeo2R10PosYMask52
private noncomputable def m52 : Nat := certificateQuadGeo2R10PosYMask53
private noncomputable def m53 : Nat := certificateQuadGeo2R10PosYMask54
private noncomputable def m54 : Nat := certificateQuadGeo2R10PosYMask55
private noncomputable def m55 : Nat := certificateQuadGeo2R10PosYMask56
private noncomputable def m56 : Nat := certificateQuadGeo2R10PosYMask57
private noncomputable def m57 : Nat := certificateQuadGeo2R10PosYMask58
private noncomputable def m58 : Nat := certificateQuadGeo2R10PosYMask59
private noncomputable def m59 : Nat := certificateQuadGeo2R10PosYMask60
private noncomputable def m60 : Nat := certificateQuadGeo2R10PosYMask61
private noncomputable def m61 : Nat := certificateQuadGeo2R10PosYMask62
private noncomputable def m62 : Nat := certificateQuadGeo2R10PosYMask63
private noncomputable def m63 : Nat := certificateQuadGeo2R10PosYMask64
private noncomputable def m64 : Nat := certificateQuadGeo2R10PosYMask65
private noncomputable def m64c0 : Nat := certificateQuadGeo2R10PosYMask66
private noncomputable def m65 : Nat := certificateQuadGeo2R10PosYMask67
private noncomputable def m66 : Nat := certificateQuadGeo2R10PosYMask68
private noncomputable def m67 : Nat := certificateQuadGeo2R10PosYMask69
private noncomputable def m68 : Nat := certificateQuadGeo2R10PosYMask70
private noncomputable def m69 : Nat := certificateQuadGeo2R10PosYMask71
private noncomputable def m70 : Nat := certificateQuadGeo2R10PosYMask72
private noncomputable def m71 : Nat := certificateQuadGeo2R10PosYMask73
private noncomputable def m72 : Nat := certificateQuadGeo2R10PosYMask74
private noncomputable def m73 : Nat := certificateQuadGeo2R10PosYMask75
private noncomputable def m74 : Nat := certificateQuadGeo2R10PosYMask76
private noncomputable def m75 : Nat := certificateQuadGeo2R10PosYMask77
private noncomputable def m76 : Nat := certificateQuadGeo2R10PosYMask78
private noncomputable def m77 : Nat := certificateQuadGeo2R10PosYMask79
private noncomputable def m78 : Nat := certificateQuadGeo2R10PosYMask80
private noncomputable def m79 : Nat := certificateQuadGeo2R10PosYMask81
private noncomputable def m80 : Nat := certificateQuadGeo2R10PosYMask82
private noncomputable def m81 : Nat := certificateQuadGeo2R10PosYMask83
private noncomputable def m82 : Nat := certificateQuadGeo2R10PosYMask84
private noncomputable def m83 : Nat := certificateQuadGeo2R10PosYMask85
private noncomputable def m84 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [31748, 16810, 167106, 27928, 25012, 22383, 68778, 50324, 102049, 126875, 116, 33567, 65818,
    145451, 98115, 25172, 16933, 40272, 22472, 173674, 65835, 16914, 44375, 169956, 97836, 59240,
    22421, 76906, 164084, 173957, 44488, 50918, 124882, 141768, 72699, 137725, 203135, 203941,
    25592, 31869, 68343, 200625, 45199, 7654, 81484, 23229, 187387, 66159, 42365, 826, 184680,
    91773, 25247, 50971, 164021, 44825, 86074, 164125, 151685, 8087, 34410, 7735, 168425, 180207,
    51297, 31886, 189137, 248511, 18184, 7974, 115172, 60272, 50886, 120800, 7851, 60077, 189760,
    73036, 24200, 68061, 64168, 76996, 95998, 42405, 78809, 60332, 193586, 86174, 180767, 31331,
    120755, 125056, 84813, 229266, 38893, 60270, 1957, 125540, 212477, 31703, 120962, 19156,
    138081, 147739, 29998, 120423, 60179, 167324, 91950, 1586, 91962, 92141, 194062, 60439,
    128902, 164418, 176704, 38957, 51737, 227100, 173755, 86261, 164596, 23409, 9318, 190036,
    179796, 113900, 60899, 2165, 60927, 68471, 118329, 19783, 45456, 102250, 52514, 40646, 40568,
    187437, 196963, 42276, 92900, 92918, 9527, 256240, 122015, 122018, 10429, 180997, 234487,
    35888, 54530, 128860, 195050, 108060, 93401, 53280, 18822, 228148, 203921, 203202, 28601,
    47629, 142256, 96935, 102996, 248385, 61036, 51828, 80891, 98279, 246334, 19930, 80921, 99546,
    219206, 113636, 29802, 140472, 80947, 47439, 113407, 52675, 43665, 215972, 46227, 233224,
    245078, 11334, 9511, 87921, 201354, 53962, 183337, 125715, 134793, 160474, 106087, 40128,
    108117, 9551, 71299, 127694, 151247, 11482, 127713, 35602, 86779, 61242, 53313, 99522, 28270,
    73708, 169085, 10701, 19540, 108190, 19555, 11769, 102641, 195452, 46367, 35723, 212815,
    90741, 96955, 134337, 53645, 114404, 9946, 84883, 185370, 129978, 146673, 147922, 92421,
    82362, 127644, 23117, 3363, 11306, 26233, 218653, 61845, 185189, 122049, 201785, 109442,
    121043, 113232, 102609, 47198, 3615, 67074, 79472, 2633, 113980, 252296, 245312, 257796,
    253729, 20987, 157109, 210350, 186171, 79337, 179340, 201434, 67346, 191009, 239732, 69920,
    196060, 143679, 103972, 14022, 158052, 99912, 114042, 221162, 37002, 158771, 183642, 247891,
    236394, 208950, 158847, 239693, 250587, 14244, 143978, 239424, 100615, 79381, 56505, 72084,
    256409, 32938, 248319, 131736, 111088, 222217, 131764, 259827, 123397, 240628, 67487, 265681,
    211655, 204856, 48741, 216634, 249170, 151400, 243690, 245675, 14802, 216657, 219855, 101454,
    227796, 248889, 201087, 104716, 21560, 259262, 258409, 168789, 259386, 239056, 259871, 232969,
    30607, 196337, 67662, 104790, 235485, 132654, 234585, 228069, 128349, 191529, 194983, 195285,
    181862, 75881, 189393, 226903, 194998, 182788, 132798, 212914, 41795, 247640, 232117, 167637,
    72315, 6545, 106296, 186763, 97255, 227018, 97274, 43340, 6773, 68954, 173465, 199751, 63442,
    176111, 101529, 95227, 175092, 196515, 250713, 235227, 146275, 38011, 227929, 238217, 252961,
    206210, 95620, 205399, 95643, 254150, 187071, 27853, 58547, 39703, 240133, 89502, 167036,
    149163, 231054, 198500, 90843, 50148, 260373, 154529, 222116, 265069, 208724, 224003]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [50283, 63768, 16829, 23958, 44115, 63805, 6834, 50309, 40755, 63832, 167129, 22488, 95826,
    30889, 63994, 168886, 76867, 68372, 50429, 44271, 176245, 225590, 78310, 40422, 196870,
    135875, 78330, 17298, 87392, 80674, 167200, 59294, 59494, 7012, 17292, 44363, 17137, 365,
    120576, 41044, 107653, 108805, 38596, 45070, 100375, 7803, 30972, 184718, 31846, 31276, 95951,
    42372, 63899, 72829, 198734, 118758, 230380, 84505, 25443, 50816, 59547, 237576, 220832,
    167264, 248481, 135891, 17323, 43432, 7170, 64118, 189742, 22857, 108583, 114919, 125015,
    8427, 95967, 80749, 184646, 18377, 34250, 127394, 91616, 78691, 138339, 68686, 50518, 31989,
    141816, 51114, 33692, 50998, 84435, 80822, 61461, 2888, 125257, 53519, 100840, 212311, 207403,
    82270, 180131, 11432, 54124, 142038, 192651, 107403, 69378, 45601, 65929, 44832, 34324,
    227338, 163706, 107276, 164432, 51822, 125603, 23365, 232893, 183548, 182387, 8639, 254817,
    35032, 61549, 96510, 20014, 138147, 232907, 101119, 175610, 221365, 175311, 9483, 202034,
    113657, 121993, 69613, 90988, 66125, 98806, 142215, 92941, 238980, 69370, 70424, 43758, 10477,
    53221, 70461, 60689, 118348, 71682, 38701, 18843, 77437, 35217, 74178, 145527, 109542, 39275,
    26348, 127196, 74983, 175628, 56037, 42915, 197885, 147126, 237181, 229999, 65683, 176588,
    106179, 222370, 123488, 111204, 189310, 255163, 215811, 49120, 23768, 126445, 174375, 123961,
    248941, 236491, 219991, 198689, 154193, 251693, 218496, 240339, 112239, 42166, 87324, 258467]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [60, 22236, 67967, 22395, 39805, 70953, 65805, 155311, 124918, 22564, 24040, 61288, 69058,
    17236, 994, 120862, 175267, 151112, 66722, 99012, 101649, 46163, 86791, 31196, 127334, 26381,
    120796, 136259, 182998, 17918, 80784, 151930, 175061, 164554, 208862, 90021, 197989, 147711,
    54023, 34904, 212937, 91028, 164896, 171346, 108370, 244537, 196244, 144396, 104772, 233715,
    225183, 27640, 256705, 263465]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [44111, 60, 6825, 22395, 39811, 22345, 67967, 50377, 140, 39805, 155311, 70953, 124918, 6879,
    28075, 28179, 22564, 89689, 119799, 65998, 26381, 84598, 120862, 120796, 136259, 175267, 776,
    66722, 35326, 175061, 164554, 147711, 44052, 171346, 108370, 191130, 221887]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [44111, 60, 44142, 39811, 127373, 67967, 39805, 63930, 155311, 43927, 28075, 96220, 70953,
    25485, 84322, 127334, 151112, 65998, 99764, 50668, 155786, 130173, 35326, 60039, 84598,
    120796, 97882, 71393, 152143, 44052, 171346, 108370, 107703, 263208, 225169, 95117, 187243]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [44111, 22236, 60, 44142, 77901, 39805, 63930, 31409, 155311, 70953, 43927, 65805, 96220, 69058,
    59656, 50668, 151112, 17236, 98232, 130173, 86791, 31196, 127334, 200699, 120796, 136259,
    17918, 155786, 97882, 80784, 157436, 173033, 197989, 185263, 44052, 91028, 164896, 171346,
    256623, 233715, 225169]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [44111, 63768, 16829, 6825, 39811, 22395, 63805, 44115, 22345, 50309, 44148, 63832, 67967, 140,
    50377, 30889, 68372, 50354, 196870, 44271, 87392, 65015, 225590, 76867, 163649, 50429, 80674,
    135875, 17292, 68312, 120777, 33701, 59494, 7012, 17298, 589, 60252, 70620, 7803, 63899,
    237576, 33628, 42372, 34324, 28179, 248495, 84435, 64072, 108805, 89689, 129302, 108583,
    155786, 9731, 95959, 28075, 64118, 188653, 33692, 78636, 189186, 91616, 78691, 189955, 50518,
    59458, 80717, 26381, 174484, 120796, 65998, 68131, 46427, 2032, 2888, 35326, 175061, 35032,
    152143, 138147, 52669, 82270, 244594, 45601, 66005, 50958, 70327, 84598, 164134, 112471,
    227338, 163706, 98200, 164432, 51822, 2321, 78710, 51572, 61549, 175610, 9995, 3771, 127492,
    90988, 210802, 64569, 35205, 44052, 213069, 74178, 127196, 121701, 79851, 152903, 181398,
    75058, 42915, 42943, 108370, 210388, 245574, 123488, 202551, 243946, 226742, 117232, 41690,
    144414, 107646, 123961, 248941, 15428, 189438, 236491, 139730, 219991, 132856, 221887, 220080,
    133112, 258467, 226313]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [39805, 167129, 63994, 158450, 59294, 17017, 100375, 167200, 230380, 40423, 17257, 135891,
    59547, 124907, 80822, 22564, 120862, 30972, 50998, 190166, 102919, 142038, 68686, 65929, 983,
    175267, 137830, 34250, 776, 141868, 169071, 164554, 23365, 98018, 121393, 254817, 194740,
    99577, 54124, 53206, 53221, 12055, 118348, 190231, 107403, 77437, 112463, 249520, 191130,
    238825, 49334, 154193, 156192, 240339, 226296]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [33523, 167129, 158450, 64012, 44190, 31214, 184576, 112837, 167200, 40423, 124907, 59874,
    169398, 230380, 50461, 17235, 17257, 22564, 50493, 113631, 24499, 1105, 30972, 190166, 102919,
    114435, 983, 65328, 137830, 72907, 8324, 60408, 51554, 210734, 164554, 98018, 121393, 254817,
    194740, 77319, 11032, 158936, 53206, 12055, 176672, 190231, 77437, 157399, 68686, 9592,
    191130, 5578, 248922, 244742, 257422]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [33523, 44142, 63930, 167129, 102072, 158450, 64012, 73108, 40423, 100375, 169398, 17235, 17257,
    30972, 72907, 170156, 190231, 44998, 65929, 7465, 1105, 65328, 129370, 210734, 52088, 98018,
    101011, 121393, 254817, 194740, 53206, 53223, 157399, 77985, 248922, 238825, 21715, 257422,
    160177, 226296]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [44142, 167129, 63930, 102072, 22488, 64012, 59294, 170090, 167200, 100375, 169398, 80822,
    135891, 124907, 230380, 43927, 17235, 44464, 30972, 50998, 207356, 8639, 65929, 1105, 44832,
    22857, 34250, 9085, 141868, 210734, 52088, 23365, 254817, 89865, 194740, 53221, 118348,
    125395, 68686, 111204, 107703, 225169, 156192, 209126, 240339, 226296]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [44111, 39811, 6825, 44115, 22345, 77901, 44142, 50309, 63832, 67967, 167129, 63930, 30889,
    68977, 70620, 127129, 65015, 196870, 44271, 68372, 43927, 31438, 102076, 96220, 33701, 25127,
    100375, 156718, 50668, 120607, 120777, 155786, 155770, 17298, 91616, 170161, 135891, 17355,
    59478, 34250, 44464, 59656, 91740, 65998, 78908, 169398, 80822, 33628, 28075, 79610, 134427,
    84464, 189186, 207356, 174484, 42374, 18072, 8154, 169555, 142097, 170348, 172845, 92579,
    64561, 119191, 80717, 50958, 84598, 91694, 84633, 9085, 1648, 19091, 175920, 125529, 164432,
    43551, 208813, 152143, 179873, 9885, 118478, 242798, 217411, 88009, 216333, 130248, 65929,
    1105, 72907, 112471, 9091, 52088, 92573, 121393, 179362, 115511, 66825, 68399, 232907, 230402,
    20119, 74236, 82256, 40080, 127492, 162365, 29272, 31060, 67043, 60689, 74103, 121676, 44052,
    32355, 93055, 145527, 77985, 137059, 232467, 251243, 257852, 242700, 258682, 108370, 213752,
    255756, 224844, 56635, 99104, 72123, 123613, 107703, 186392, 111235, 252707, 245760, 202551,
    139537, 248322, 208169, 248922, 201089, 21640, 234447, 21660, 239678, 236491, 76003, 105021,
    98647, 21715, 257422, 220080, 160177, 253107, 252333, 220271, 240844]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16819, 60, 63768, 127373, 87392, 63805, 163649, 135875, 225590, 17292, 17235, 22488, 70696,
    76867, 170090, 248481, 80674, 198734, 127394, 50429, 7012, 41044, 59294, 7803, 237576, 35326,
    108805, 120796, 44832, 50998, 63899, 78691, 84435, 26029, 174268, 125395, 79851, 50518,
    164134, 22857, 34324, 108583, 168923, 78762, 1982, 34715, 217349, 254817, 35032, 101649,
    61091, 175610, 52669, 198756, 73469, 118348, 35205, 213069, 126986, 74178, 75058, 42915,
    207881, 210389, 176588, 123488, 123571, 41677, 117232, 41690, 255163, 215811, 107646, 248941,
    225169, 139730, 132856, 95117, 87128, 156192, 16529, 209126, 240339]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [16819, 158450, 87392, 63805, 163649, 135875, 120482, 50377, 225590, 17235, 17257, 76867,
    129302, 7012, 80674, 60037, 72850, 170156, 50429, 51472, 7465, 7803, 120796, 73108, 237576,
    28179, 248495, 17292, 59458, 70327, 129370, 63899, 78691, 2032, 35326, 174268, 35032, 86644,
    33792, 175610, 160106, 95959, 108805, 44998, 164134, 34324, 108583, 44808, 176690, 227338,
    210734, 194511, 2321, 254817, 138147, 52669, 180964, 244594, 53223, 35205, 213069, 65597,
    126986, 74178, 79851, 75058, 42915, 207881, 161312, 123488, 171773, 177597, 211677, 41677,
    117232, 41690, 238825, 107646, 248941, 139730, 219991, 132856, 95117, 133112, 237563]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [22267, 63804, 17005, 17235, 17257, 51472, 113164, 124836, 102085, 78631, 78739, 140283, 198734,
    127394, 248495, 60749, 129370, 59598, 99322, 50937, 124973, 40263, 776, 114285, 73108, 50648,
    78762, 185096, 72655, 17964, 7465, 50585, 44808, 73003, 176690, 2032, 121891, 33792, 115522,
    106788, 10630, 126935, 70327, 120796, 164134, 34707, 129526, 8529, 96279, 189980, 78710,
    217349, 254817, 89858, 228028, 180964, 159033, 53223, 176302, 106812, 91320, 10650, 88244,
    42536, 65597, 255981, 227720, 253219, 161316, 203271, 123488, 211677, 124040, 139939, 87128,
    156192, 237563, 135837]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [16819, 22267, 6842, 87392, 63805, 17005, 17235, 51472, 118703, 170090, 22488, 59294, 76853,
    127330, 212458, 198734, 64316, 50429, 80674, 124836, 59598, 140283, 179840, 50937, 248481,
    7012, 7272, 127394, 40263, 41044, 78739, 69058, 63899, 237576, 121891, 28538, 93009, 125395,
    17964, 22857, 34324, 1982, 2013, 138310, 34715, 156753, 73531, 26029, 170449, 96279, 217349,
    254817, 189989, 35032, 198756, 53221, 151765, 126986, 74178, 42915, 227720, 203271, 238825,
    107583, 234744, 87128, 156192, 16529, 209126]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [50283, 63768, 16819, 77901, 60, 63805, 44115, 44142, 6842, 127373, 167129, 22488, 95826, 22697,
    50429, 31409, 78310, 150453, 68372, 44271, 176245, 43927, 17137, 17323, 59294, 7012, 80674,
    87392, 59394, 43424, 127330, 33701, 65805, 50668, 44363, 41044, 45070, 140283, 198734, 237576,
    120607, 100375, 63899, 50937, 151112, 42372, 127394, 40263, 31846, 69058, 129348, 34250,
    248481, 146791, 59760, 138310, 135891, 98153, 44832, 96220, 168923, 167264, 155786, 114919,
    134114, 71393, 118277, 65929, 60059, 184646, 59656, 22857, 108583, 51404, 80822, 9085, 167915,
    34637, 130173, 173033, 42755, 200699, 108811, 31989, 141816, 91659, 34324, 8154, 17918,
    207356, 208783, 1982, 73531, 51797, 23336, 23365, 190077, 254817, 92941, 185263, 192651,
    125395, 91616, 78762, 19035, 2015, 194068, 46503, 156753, 138365, 125603, 227428, 84482,
    155798, 8639, 35032, 178424, 96510, 81218, 20014, 232907, 10952, 101119, 82256, 185390, 9483,
    109357, 162365, 164991, 113657, 26850, 39148, 198756, 32664, 24738, 136350, 130118, 151765,
    216333, 118348, 127962, 44052, 71682, 18843, 35217, 126986, 74178, 145527, 170716, 131094,
    185957, 226552, 93793, 56075, 42915, 103911, 256623, 227751, 196096, 56271, 173792, 147126,
    237181, 246599, 210389, 94040, 155582, 171698, 108446, 203271, 222370, 156043, 186392, 111235,
    207276, 144321, 144342, 255163, 215811, 104772, 193984, 208326, 174375, 234447, 107583,
    126540, 225169, 191607, 37826, 220028, 94983, 257622, 112034, 21836, 182107, 262399, 16529,
    240844, 209126, 240339, 222032, 187243, 42166]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [44111, 22236, 40755, 50309, 63930, 63994, 22611, 76867, 17292, 155311, 135875, 184718, 17236,
    31196, 95951, 78330, 38596, 7803, 97548, 220832, 86791, 50518, 50958, 80749, 64118, 136259,
    50998, 73055, 84435, 97882, 163706, 189979, 86332, 179362, 138147, 69613, 197989, 90988,
    53136, 10477, 26348, 164896, 171346, 106179, 153390, 189310, 177641, 202538, 233715, 127279,
    236491, 198689, 95140, 22044]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [44111, 63832, 39811, 40755, 30889, 67967, 50309, 70620, 225590, 65015, 63930, 124854, 63994,
    196870, 135875, 84505, 184718, 17292, 76867, 7803, 220832, 65998, 84435, 152143, 17298, 95951,
    50518, 78330, 50958, 64118, 84598, 50998, 112471, 154664, 164432, 207403, 182387, 138147,
    69613, 90988, 54124, 54195, 26348, 106179, 123488, 189310, 236491, 198689]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [44111, 41968, 22267, 63832, 39811, 30889, 50309, 63930, 65015, 118703, 124854, 44348, 95951,
    45049, 7272, 65998, 138339, 152143, 140369, 78739, 50958, 50996, 198859, 146712, 138147,
    69613, 145674, 54195, 116472, 108370, 254374, 80384, 113782, 105021, 198476, 95140, 265655]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22236, 41968, 22267, 40755, 439, 16876, 118703, 124854, 120576, 44348, 135875, 65015, 7803,
    31196, 17236, 200869, 33628, 481, 136259, 140334, 97882, 189979, 86332, 146712, 63994, 22498,
    31276, 45049, 120777, 1354, 98142, 50996, 120697, 84435, 41406, 9267, 102524, 145674, 200128,
    193617, 54195, 108071, 212937, 14103, 110888, 99957, 177557, 153390, 23770, 105021, 218017,
    198689, 258838, 261019, 112302]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [44111, 33939, 22345, 68778, 31251, 72370, 33962, 24049, 50332, 102063, 70620, 158450, 30889,
    64012, 40423, 25127, 40274, 59502, 70668, 163991, 25084, 167680, 50377, 59179, 65783, 135875,
    70992, 108758, 59433, 193039, 22421, 64998, 17298, 40857, 33628, 196870, 44464, 17235, 17257,
    68816, 50493, 81342, 63950, 65015, 59458, 44307, 50461, 44375, 44405, 22869, 22553, 7465,
    42401, 120777, 129370, 73108, 120875, 108799, 120568, 59478, 119669, 43413, 44488, 100387,
    129302, 151112, 44574, 72850, 112837, 70327, 17730, 91694, 84464, 60322, 81354, 124973,
    229270, 184680, 73100, 60749, 1105, 45039, 70939, 34049, 169398, 44998, 84341, 234076, 65184,
    78691, 76996, 60037, 80717, 22912, 28179, 155786, 180759, 174484, 18072, 72907, 59574, 184613,
    179128, 66646, 91740, 189137, 180106, 65087, 44808, 216253, 184695, 91644, 7671, 84822,
    156596, 196909, 151685, 172815, 84598, 40994, 189186, 24499, 28620, 43943, 7170, 120755,
    96411, 87428, 65328, 134143, 60814, 174292, 142097, 120421, 84613, 19601, 9014, 162328, 71123,
    38669, 76951, 179428, 227338, 43551, 35326, 189945, 102386, 197807, 142131, 23340, 170348,
    208813, 101011, 108138, 53206, 243726, 64569, 106812, 9569, 208840, 109542, 212815, 176775,
    184918, 51974, 31688, 120921, 73479, 9085, 176690, 91946, 1586, 92141, 64212, 32201, 2888,
    23314, 10897, 136827, 113376, 193487, 155339, 9222, 45456, 207201, 87721, 172816, 121393,
    42652, 81784, 9399, 9923, 129959, 46137, 20119, 140500, 96601, 35425, 211277, 71277, 26203,
    117882, 185338, 121441, 52820, 127644, 147423, 115737, 164987, 52879, 102919, 32673, 107829,
    31060, 35602, 86779, 122099, 164655, 65571, 53280, 228148, 74103, 71675, 93039, 35205, 108164,
    209311, 65597, 74148, 84777, 130248, 145624, 71151, 60835, 91962, 71425, 120414, 9717, 173033,
    102250, 96425, 184751, 121384, 40646, 98945, 25821, 198828, 211256, 232271, 52214, 164728,
    138165, 164736, 207416, 134529, 11075, 113917, 224436, 184281, 178457, 81241, 179751, 182274,
    28236, 134766, 189257, 93256, 242798, 66946, 10184, 127492, 3838, 11549, 182453, 156625,
    194806, 53240, 53279, 118822, 73665, 195050, 93383, 93401, 164665, 176302, 88009, 90168,
    29737, 53393, 32725, 93055, 46367, 141127, 71723, 2142, 66771, 78710, 61558, 192526, 232907,
    61630, 79649, 46858, 102780, 185122, 41434, 80061, 40080, 73918, 146987, 79070, 194797, 85132,
    130359, 62182, 205821, 259367, 206361, 260082, 245116, 79114, 229863, 82750, 82757, 199003,
    225763, 242392, 150397, 200259, 261105, 155948, 155964, 185620, 219429, 195772, 130757,
    149965, 109971, 248797, 171194, 219480, 160729, 255388, 85919, 67249, 148361, 137659, 110297,
    36685, 160232, 233344, 237718, 88889, 190850, 156025, 47726, 222493, 260000, 118049, 242700,
    145926, 186034, 75150, 110528, 239297, 131270, 255053, 216429, 215237, 187515, 162482, 188592,
    211393, 258682, 116694, 179591, 253884, 169693, 239732, 42943, 99894, 171518, 209843, 103927,
    191058, 255399, 123067, 171578, 72084, 227148, 144069, 213752, 246628, 131681, 260044, 212602,
    177576, 30515, 117026, 128214, 216797, 246024, 94167, 211677, 99104, 252672, 227324, 186383,
    101883, 206640, 56735, 177684, 154892, 188142, 226742, 151068, 75529, 229637, 242982, 163206,
    204929, 235030, 232848, 234570, 80542, 244500, 166204, 204979, 252190, 208169, 94564, 148675,
    123665, 184353, 229370, 201229, 215402, 43239, 132488, 255161, 258409, 259386, 114968, 238825,
    262850, 253260, 124014, 172066, 57414, 106527]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [209068, 108013, 236491, 124071, 76013, 232117, 175712, 139730, 111627, 111708, 193196, 255200,
    257422, 220094, 139939, 246861, 257234, 133066, 173479, 87143, 203043, 137523, 114100, 224240,
    188552, 24953, 235437, 259882, 234317, 67816, 16179, 111946, 231001, 141054, 149076, 141071,
    201733, 133844, 211132, 231691, 189524, 214272, 126675, 95671, 65775, 259108, 221044, 237563,
    58871, 27911, 150339, 218938, 154529, 218997, 218319, 162718]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [31748, 6825, 33523, 167106, 27928, 39811, 97496, 126890, 140, 67967, 116, 126875, 91493, 22383,
    63832, 17292, 7012, 145451, 44238, 173674, 163649, 50309, 50411, 76867, 217308, 42019, 44263,
    64028, 76906, 31912, 124882, 137806, 59240, 41218, 79608, 65835, 170107, 33701, 189792, 68131,
    8324, 64072, 60196, 184576, 923, 137830, 180207, 51410, 102165, 8087, 28075, 120844, 30972,
    203941, 84435, 24200, 7803, 120796, 25592, 168425, 137749, 115157, 69147, 95959, 95998, 60270,
    248495, 59874, 18301, 92147, 994, 86063, 33692, 125056, 108583, 60439, 121225, 26475, 151840,
    169555, 9731, 45756, 38957, 52088, 35888, 73708, 102996, 50958, 26381, 50971, 79714, 164134,
    60272, 89689, 112471, 195209, 2032, 128902, 98200, 175920, 35291, 176704, 129533, 164432,
    118329, 188672, 121891, 98018, 86416, 179873, 86644, 138147, 190166, 194740, 185370, 228028,
    115522, 78860, 165014, 61696, 52697, 73655, 114435, 54530, 61242, 86029, 53327, 138262, 28270,
    108190, 213069, 4071, 157399, 74178, 87491, 18184, 60179, 193586, 45203, 81469, 983, 7652,
    86174, 194062, 173008, 34640, 155381, 51554, 189955, 51828, 8936, 40668, 26059, 19930, 66825,
    9946, 175610, 52669, 77319, 11032, 114993, 138463, 53696, 190178, 243803, 213169, 47484,
    192423, 32541, 73856, 248447, 10159, 2426, 99577, 89997, 3363, 160106, 157346, 150000, 69670,
    180916, 96374, 53371, 190231, 126986, 195452, 79851, 181398, 188080, 75111, 195930, 79287,
    152990, 255030, 55855, 110569, 93598, 253438, 183626, 231796, 256274, 198394, 242469, 14244,
    208011, 213740, 131736, 169838, 5578, 104173, 119526, 245574, 123488, 56610, 200453, 202551,
    113127, 113141, 223961, 189339, 240013, 227796, 248889, 29086, 123961, 248941, 123974, 189393,
    244742, 15428, 189438, 111604, 106296, 233759, 221887, 209510, 43330, 258486, 133112, 160177,
    88953, 205668, 196515, 58547, 133765, 162087, 192096, 255297, 58840, 126754, 226313, 16799,
    224003]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16810, 63768, 50283, 63805, 59088, 16829, 44190, 97477, 68372, 44115, 87392, 22395, 225590,
    50354, 189638, 50732, 50429, 63899, 170113, 22564, 173702, 31214, 72699, 237576, 68061,
    170212, 19152, 52514, 113631, 164021, 7974, 188653, 24324, 18382, 50886, 60408, 80785, 61448,
    51572, 121920, 42214, 192403, 46179, 53223, 79509, 12055, 176672, 2572, 77437, 68686, 90741,
    93138, 75058, 263298, 212640, 181815, 117406, 228700, 219991, 154193, 222116]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [50283, 120482, 40755, 16829, 97477, 59088, 81321, 22318, 22578, 22505, 63930, 80672, 40515,
    50354, 331, 68372, 140294, 78739, 50732, 8157, 77917, 189638, 7716, 170113, 22564, 1082,
    237576, 44683, 17188, 33749, 102121, 44874, 211160, 60408, 155361, 52514, 187944, 176672,
    142048, 142065, 24144, 50886, 50919, 154604, 80785, 188802, 61448, 65440, 43967, 98301, 73612,
    183281, 174560, 160430, 217411, 185225, 164861, 61198, 106790, 79509, 12055, 2572, 171390,
    75058, 143393, 252032, 143978, 178776, 246056, 80521, 228700, 238070, 124797]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [39798, 63804, 59088, 39786, 44142, 97477, 120482, 16829, 81321, 137418, 22318, 6894, 63930,
    29140, 22505, 50668, 140294, 7716, 189638, 78739, 1082, 72691, 34250, 17188, 33749, 168826,
    60077, 68061, 155361, 102788, 187944, 217411, 2572, 142065, 51472, 7974, 41346, 102121, 51212,
    64101, 134073, 65440, 96279, 150045, 73612, 183281, 61693, 174560, 164863, 53223, 79509,
    12055, 142048, 252032, 191145, 75373, 246666, 163897]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [16810, 63804, 44142, 120482, 16829, 22395, 68372, 44115, 50354, 87392, 63930, 50429, 16933,
    50732, 63899, 72699, 170161, 22318, 16912, 164021, 7851, 60077, 203135, 170156, 68061, 66334,
    52514, 140472, 217411, 7974, 45191, 50886, 102121, 237576, 113025, 73036, 61448, 121840,
    150045, 174451, 42214, 192403, 82256, 29272, 53223, 12055, 169085, 217048, 90741, 75058,
    253729, 248922, 117406, 222116]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [59088, 6825, 50283, 39798, 63804, 77901, 22252, 39786, 29125, 39821, 27920, 97477, 67967,
    63832, 97496, 217308, 22383, 6894, 63930, 116, 126890, 22505, 91493, 120532, 31893, 29142,
    22578, 81321, 50411, 117533, 76867, 43403, 17292, 189638, 31912, 24089, 17188, 41218, 79608,
    140294, 22964, 140, 28654, 60146, 95979, 120818, 164047, 34250, 84435, 38530, 78739, 184576,
    60076, 90876, 25592, 66005, 84505, 1082, 86063, 33749, 137749, 189792, 102165, 923, 45167,
    27989, 164084, 203136, 7445, 59874, 8324, 68061, 64072, 129329, 164134, 30972, 86174, 72417,
    65124, 68131, 43534, 60973, 190164, 190231, 194279, 142048, 142065, 51100, 79714, 45203, 983,
    134151, 211160, 134073, 41091, 81675, 34637, 34640, 155361, 197976, 9739, 129533, 188672,
    96279, 98018, 86644, 182414, 194740, 138463, 78860, 165014, 61693, 61696, 187944, 217411,
    54101, 19459, 61198, 138262, 47221, 213069, 60179, 26381, 120796, 7652, 89689, 41346, 113025,
    237595, 112471, 23288, 162318, 108595, 164432, 118329, 24648, 126949, 86416, 8936, 98301,
    52588, 175610, 118504, 52697, 243803, 241793, 107960, 174560, 100485, 248447, 185225, 53327,
    79509, 88017, 53371, 12055, 10701, 54271, 26348, 54639, 189564, 118583, 254767, 20865, 131094,
    171329, 181398, 195930, 108305, 257515, 251971, 231796, 256274, 261274, 252032, 208011,
    165903, 191145, 213740, 116973, 131705, 169838, 206154, 154857, 94278, 113127, 75554, 113141,
    189339, 191529, 215429, 250651, 248941, 133765, 255297]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [30836, 31748, 22236, 126875, 7012, 50354, 77917, 6801, 76906, 50816, 68439, 16829, 50732,
    44263, 51828, 213169, 73655, 18767, 2572, 223961, 188502, 123961, 238070]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [30836, 16834, 24993, 30855, 25149, 225585, 201254, 63875, 68439, 77917, 59319, 7118, 95959,
    201956, 152060, 44386, 78216, 115054, 108853, 61343, 26518, 201298, 118571, 138811, 123961]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [30836, 16834, 29355, 126875, 225585, 30855, 218949, 63875, 68439, 59319, 50442, 7118, 78216,
    22639, 203947, 201956, 147868, 152060, 44263, 29213, 51472, 115054, 42092, 248254, 32286,
    35585, 230855, 118571, 138811, 243975]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [30836, 31748, 16834, 44142, 126875, 18184, 22654, 59319, 76906, 95959, 68439, 52088, 44263,
    51472, 87867, 152060, 93338, 73655, 230855, 2572, 243975]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [30836, 59088, 72356, 16844, 22252, 6825, 39786, 29125, 63804, 77901, 44142, 117533, 39821,
    22654, 63930, 137418, 97496, 126875, 91493, 140, 38530, 6894, 27920, 63875, 31893, 22611,
    50442, 90876, 50585, 164047, 22578, 212459, 22639, 187746, 234017, 22505, 27989, 34250,
    172792, 78284, 59240, 28654, 68061, 17188, 41218, 203136, 115054, 59874, 8324, 29209, 1082,
    7445, 65062, 44263, 189634, 29140, 78739, 79610, 86063, 60077, 218949, 113025, 134077, 51100,
    7974, 983, 34345, 120818, 41091, 51932, 81518, 52088, 195358, 93338, 125799, 106788, 35644,
    73727, 216340, 217048, 93444, 51472, 184576, 129329, 77128, 91711, 86174, 41346, 31551,
    248254, 77022, 78417, 237595, 164432, 8529, 96279, 198747, 98018, 126949, 155138, 101102,
    85724, 194740, 81805, 32286, 102788, 35376, 183272, 26702, 41445, 77406, 150950, 152060,
    19459, 35585, 53223, 230855, 79509, 4038, 47221, 54271, 32355, 35717, 260680, 189564, 67163,
    138811, 265373, 4935, 219595, 80384, 202551, 250651, 208357, 75903, 75970, 243975, 260315,
    263527, 31142, 120308, 176399, 133765, 124731, 251733]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [39798, 22383, 102085, 63832, 29355, 116, 67967, 97477, 76906, 18184, 17292, 81469, 164134,
    24089, 137830, 68439, 72417, 65124, 211160, 74178, 142065, 66005, 84671, 129533, 60973, 46681,
    9946, 228028, 2426, 221382, 10701, 91180, 248941, 57583]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [179075, 39798, 30855, 22383, 29355, 225585, 6801, 126890, 67967, 97477, 76862, 16953, 45167,
    24006, 137394, 59319, 25158, 29360, 164134, 24089, 17292, 137830, 25699, 68439, 201956,
    194279, 7118, 78216, 95979, 29485, 78893, 203947, 42092, 65124, 19204, 142065, 240883]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [22212, 179075, 39798, 100704, 118216, 22383, 149827, 29355, 67967, 76862, 25158, 29360, 225585,
    24006, 16953, 59364, 24089, 67994, 102085, 51105, 137830, 25699, 34410, 97477, 173674, 29485,
    78631, 44633, 61001, 23041, 121100, 118358, 142065, 240883]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [179075, 100704, 63832, 72699, 149827, 30925, 225585, 17293, 76862, 40254, 29360, 173674, 28896,
    25158, 102085, 44633, 16953, 19591, 164134, 42092, 84537, 164029, 51105, 78631, 134081,
    136808, 2202, 188331, 61001, 19757, 121100, 240883, 21629]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [31748, 72356, 6825, 63804, 167106, 27928, 44142, 39811, 63832, 50309, 6894, 91493, 102085,
    126875, 76906, 145451, 22318, 30925, 44446, 63930, 65818, 44263, 135891, 59240, 124836,
    124882, 113164, 72691, 79610, 137806, 17005, 17184, 170107, 64028, 51212, 248511, 68061,
    18184, 17385, 34250, 170156, 826, 16933, 164029, 776, 113025, 170161, 24200, 8087, 51472,
    65998, 91616, 28075, 7851, 60077, 169555, 95998, 7652, 23288, 158538, 175920, 9731, 107361,
    35888, 106788, 18822, 73708, 142264, 19555, 32355, 77985, 60179, 26381, 7974, 96220, 18382,
    168826, 77192, 128902, 98200, 66334, 121840, 164418, 38795, 31717, 228187, 227100, 19757,
    185096, 96279, 42214, 40568, 33792, 115522, 32286, 82256, 68151, 29272, 207439, 217411,
    155860, 180997, 109457, 35585, 61242, 4038, 24808, 102996, 127196, 126935, 19591, 164134,
    33692, 112471, 195209, 194062, 164432, 183053, 52088, 164918, 25656, 46532, 160261, 42617,
    51828, 126949, 141380, 66825, 185370, 228028, 147904, 183281, 11112, 52697, 3125, 102788,
    52246, 138206, 187944, 192423, 89935, 73620, 138218, 2426, 11274, 182325, 9483, 180964,
    179539, 54450, 164966, 23512, 68161, 162365, 213287, 151199, 53223, 67043, 128860, 10630,
    28270, 73727, 217048, 35723, 90737, 137059, 232467, 257852, 188576, 79287, 152990, 93598,
    93653, 183626, 157939, 193872, 222946, 99822, 48139, 236224, 210346, 186171, 110726, 158054,
    99912, 253219, 131736, 75373, 255756, 119524, 177597, 62798, 245760, 250975, 202551, 211724,
    236157, 227796, 248889, 259262, 248922, 168789, 107646, 191529, 215429, 106502, 195285, 21660,
    212914, 167637, 6545, 106296, 33181, 57583, 212116, 207292, 156525, 149692, 98698, 160177,
    253107, 58547, 151785, 176399, 76623, 22167, 220340, 224003]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [25012, 16819, 33523, 167129, 22383, 120482, 116, 163649, 140, 77901, 217308, 102076, 50429,
    65835, 16912, 170093, 67967, 173674, 31912, 76867, 68372, 203135, 25592, 180207, 51410,
    248495, 184576, 60270, 25704, 59874, 95959, 81469, 203941, 44874, 8324, 84435, 2032, 60439,
    188672, 98018, 86644, 194740, 213069, 18888, 64072, 50958, 86074, 120796, 45199, 86174,
    108583, 179796, 34640, 125540, 60973, 150045, 138147, 140472, 175610, 77319, 61696, 243803,
    46985, 3363, 60689, 88244, 169085, 74178, 195452, 79851, 181398, 253729, 123488, 200453,
    250651, 248941, 247640, 21715, 258486, 133112, 196515, 39703, 133765]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [59088, 39786, 44147, 22383, 97496, 22505, 116, 217308, 189634, 31912, 78284, 179103, 60146,
    163649, 30972, 7716, 168425, 248495, 44255, 50919, 59874, 211160, 76867, 78739, 1082, 184576,
    72769, 50668, 124896, 44657, 84435, 151840, 140, 95959, 34345, 120818, 8324, 34640, 155361,
    121225, 98018, 86644, 194740, 93338, 230855, 213069, 29140, 18888, 41218, 64072, 50958, 86063,
    33749, 45203, 81469, 86174, 50585, 203941, 64101, 134077, 174585, 108595, 60973, 8529, 188672,
    150045, 155138, 8936, 40668, 175610, 77319, 11032, 138463, 61693, 61696, 243803, 174560,
    195531, 32541, 35442, 73856, 10159, 152060, 88244, 79509, 96374, 47221, 41572, 126986, 216340,
    194261, 74178, 195452, 96392, 88313, 181398, 248407, 108319, 141546, 256274, 126228, 191145,
    208993, 123488, 206154, 250651, 248941, 120308, 206781, 163897, 196515, 133765, 172606,
    126754, 251733]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [30836, 16844, 100704, 39786, 22654, 29125, 234017, 77901, 140, 28896, 170093, 16914, 29209,
    44633, 31893, 50668, 73003, 212459, 8324, 22505, 184576, 34345, 120818, 50585, 59874, 2202,
    173674, 18888, 86063, 45191, 983, 78631, 77128, 86174, 141262, 134077, 112851, 108111, 198747,
    155138, 101102, 194740, 10194, 3363, 168069, 93338, 35644, 88244, 216340, 201205, 250651,
    75970, 120308, 21715, 39711]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25012, 16844, 44147, 39786, 43927, 167129, 22383, 116, 16914, 22505, 217308, 31438, 77901,
    65835, 170093, 67967, 140261, 248495, 78284, 68372, 179103, 137665, 198057, 99322, 78762,
    44255, 102076, 17964, 134427, 78631, 84633, 84813, 50668, 203135, 25592, 44657, 34707, 155361,
    86074, 45199, 114285, 59656, 25704, 50585, 124896, 60237, 9091, 41250, 173674, 28034, 44874,
    73003, 190036, 179796, 118329, 8529, 125603, 155138, 86644, 179208, 3363, 11306, 88244,
    195452, 228916, 67364, 191145, 201089, 256905, 247640, 21715, 39711]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [27928, 6825, 77901, 39786, 63804, 39821, 29125, 63832, 22252, 72356, 30864, 16844, 102063,
    44147, 65818, 6894, 126875, 44446, 17005, 22472, 97625, 173674, 30925, 44263, 44460, 102085,
    28551, 41994, 16953, 22505, 137418, 135891, 7096, 28034, 453, 16933, 50493, 72655, 17184,
    78739, 51472, 60332, 28524, 22639, 44633, 187746, 100375, 50668, 167316, 45221, 50608, 29503,
    72699, 22912, 164021, 95998, 38893, 134081, 65983, 137665, 589, 184613, 68339, 50760, 34250,
    90688, 101975, 882, 86074, 96220, 69051, 129302, 65062, 44657, 31846, 42401, 129370, 43943,
    24269, 43534, 119191, 78631, 41171, 149982, 73090, 179228, 147523, 69184, 251631, 91839,
    89689, 115054, 983, 18925, 10890, 125091, 79893, 29955, 156783, 128902, 32203, 157288, 52461,
    96279, 121330, 26562, 60516, 184818, 31551, 38757, 1427, 189218, 119964, 119372, 1501, 84671,
    112471, 77230, 2202, 188331, 99480, 108107, 42617, 155138, 89858, 11274, 99601, 127492,
    128801, 4038, 65597, 10787, 89872, 41091, 51932, 121130, 193614, 81740, 237595, 137992,
    200718, 98202, 120962, 125269, 3015, 61518, 66389, 126949, 152175, 40648, 76964, 174521,
    89894, 46834, 32286, 197613, 52697, 100423, 120035, 120067, 35425, 179751, 146956, 70909,
    93268, 174048, 146987, 3363, 52940, 109009, 207439, 19380, 32638, 85031, 18677, 85057, 200213,
    217411, 106788, 90128, 88244, 28270, 53346, 142256, 62061, 108071, 81116, 32355, 82599, 46367,
    35723, 130240, 82138, 183757, 175061, 9186, 25656, 46528, 102386, 134306, 114383, 79977,
    118478, 101102, 80934, 19945, 107057, 164953, 183281, 53697, 11112, 89963, 118504, 241793,
    184283, 52246, 159593, 81856, 170526, 79012, 26757, 152056, 242798, 53814, 96834, 99653,
    242806, 3470, 20313, 54011, 3956, 35887, 85108, 218394, 179268, 151247, 248999, 102917, 93338,
    54526, 53221, 67043, 195073, 127713, 176302, 91320, 53313, 176679, 47700, 8529, 32117, 23340,
    85706, 66418, 96510, 46774, 114404, 86665, 26850, 20375, 96907, 164864, 32718, 93444, 259351,
    74430, 159844, 213339, 245181, 228261, 260680, 234909, 82750, 152254, 74606, 211016, 232300,
    138699, 136980, 165178, 28773, 62315, 109749, 109789, 155948, 109834, 152392, 236499, 147050,
    213416, 213426, 207514, 157633, 168080, 256188, 169577, 122482, 252550, 20575, 122541, 171124,
    85305, 90325, 257681, 209937, 229759, 116288, 195832, 55372, 142884, 207763, 62453, 74875,
    256393, 265373, 85930, 143172, 160757, 64709, 71975, 232439, 139025, 110342, 251942, 221627,
    47785, 249009, 232149, 20952, 232467, 13871, 188970, 47940, 240494, 241781, 143393, 55855,
    236026, 256860, 5221, 258682, 193872, 160918, 93774, 178742, 79337, 56187, 210361, 157142,
    204530, 227249, 100598, 143754, 245905, 197140, 224635, 56313, 174121, 37048, 244646, 211520,
    93999, 5520, 250587, 161071, 143978, 94061, 171578, 252642, 176574, 191145, 248638, 227148,
    24882, 260123, 116973, 227356, 255756, 48435, 123315, 203271, 117003, 75432, 119524, 30538,
    144152, 222141, 234234, 212647, 187548, 80327, 194153, 250975, 202551, 104394, 180189, 201461,
    224924, 236157, 75686, 128303, 235088, 144430, 23806, 172039, 241353, 215445, 124000, 260150,
    154948, 67673, 112831, 226067, 193001, 31142, 120310, 239261, 15902, 239129, 15953, 76294,
    105325, 263288, 16023, 97344, 198164, 105377, 235788, 156671, 37891, 111835, 124220, 23859,
    67816, 16189, 111946, 37954, 238186, 231632, 89196, 166795, 248372, 223417, 58251, 98911,
    58388, 112149, 222009, 179004, 263104]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [38107, 248234, 249362, 176191, 238427, 90564, 27843, 39711, 251727, 38251, 201733, 124524,
    231691, 159738, 240237, 91328, 175684, 42166, 38394, 237563, 84213, 89578, 251733, 206267,
    203005]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [22345, 167106, 44142, 50309, 167680, 196866, 63930, 24053, 29209, 39897, 25084, 30889, 25063,
    31251, 16914, 17324, 29140, 28896, 348, 212459, 145451, 102076, 124836, 59240, 86139, 70620,
    44307, 7060, 60749, 17257, 7851, 126793, 34324, 79610, 17730, 86351, 198057, 31461, 18072,
    60077, 643, 50585, 18184, 44609, 164155, 73003, 33634, 18888, 18310, 189828, 194033, 68061,
    7974, 31351, 70939, 50648, 124973, 147557, 159581, 44874, 78691, 233187, 34452, 63875, 17964,
    96411, 7671, 124882, 203135, 65998, 69169, 9091, 70327, 45191, 19591, 73108, 120875, 17374,
    17385, 31790, 63956, 31869, 72474, 31942, 170107, 51439, 91616, 172780, 23004, 87734, 174484,
    7170, 44488, 167867, 189186, 101686, 1586, 190058, 169553, 26381, 60814, 34707, 142097,
    175552, 121393, 127644, 54450, 218655, 128860, 109178, 19540, 42536, 45039, 59656, 84468,
    134143, 248254, 184832, 9071, 9145, 115185, 61448, 164418, 45786, 185096, 158991, 164579,
    189989, 246326, 9885, 88057, 232907, 81805, 147904, 224436, 47458, 87875, 92676, 174560,
    151036, 80061, 73867, 185327, 77406, 150950, 40080, 146570, 68151, 213287, 53962, 169532,
    42276, 43712, 197595, 157465, 92981, 224368, 155228, 61204, 106812, 93039, 19555, 3646,
    217048, 126992, 43592, 77022, 41195, 81518, 73312, 60835, 130268, 34726, 129526, 187832,
    173735, 138339, 38795, 9222, 189980, 45507, 38680, 40568, 92573, 73375, 129540, 26065, 19893,
    179362, 230406, 77328, 82256, 102770, 197821, 96601, 9483, 23512, 162365, 29272, 86586, 39078,
    3896, 183337, 96853, 11482, 194806, 185056, 74103, 38859, 68201, 44074, 243286, 79114, 239866,
    197010, 185509, 109725, 152322, 79161, 247779, 88494, 251795, 12682, 160543, 88525, 231195,
    4591, 225788, 265176, 228298, 4838, 116348, 209382, 140632, 98377, 209405, 171396, 248407,
    238534, 79546, 215192, 5243, 78245, 179575, 179591, 93745, 103897, 186171, 159536, 122864,
    204597, 5444, 222217, 33013, 188142, 39489, 201205, 227792, 199605, 229578, 75903, 237986,
    57414, 135577, 246097, 114187, 186734, 144664, 113782, 76013, 105021, 132863, 70182, 77846,
    230974, 85994, 21902, 39674, 260441, 255272, 265551, 246991, 162170, 198641, 159420]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [31748, 44111, 33939, 100704, 135849, 167129, 22267, 404, 63950, 65015, 42325, 119831, 234017,
    149827, 44574, 76906, 18016, 34170, 826, 22421, 248511, 43927, 158450, 134427, 114285, 164125,
    229266, 68778, 40994, 120777, 97986, 50474, 120755, 25704, 91694, 187368, 162275, 155786,
    19757, 120421, 198208, 20119, 192437, 35634, 35653, 40857, 44998, 7465, 84598, 7652, 84633,
    127394, 91740, 60237, 189137, 176690, 179796, 112851, 227100, 125603, 92579, 46137, 43665,
    182325, 180997, 53240, 122099, 10650, 74148, 79287, 157939, 236224, 99912, 241915, 32960,
    263681, 248889, 124040, 212914, 256905, 57583, 58547, 151785, 22019, 211132]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [30836, 31748, 44111, 33939, 100704, 22654, 17293, 29360, 63950, 149827, 234017, 135875, 65015,
    170093, 22421, 229270, 59458, 59478, 8324, 40857, 76862, 120777, 218945, 155786, 59874,
    120421, 35634, 91493, 44998, 120755, 7652, 34345, 134077, 112851, 19757, 198747, 46137,
    168069, 107361, 19459, 53240, 243726, 122099, 108150, 235081, 75970, 58547]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [44111, 179075, 6842, 100704, 79442, 33939, 63735, 22654, 135849, 158444, 136252, 33962, 17293,
    29360, 63950, 43397, 40774, 44393, 25127, 234017, 193031, 76862, 135875, 65015, 97843, 44836,
    229270, 78284, 134427, 91692, 112954, 64998, 59458, 78295, 203422, 218945, 25302, 40857,
    44405, 22836, 7465, 25545, 29528, 25704, 34345, 90896, 59478, 187368, 59874, 201967, 98007,
    120421, 125603, 46137, 159170, 35634, 43556, 79683, 51100, 44998, 86063, 28612, 24323, 7654,
    127394, 216253, 8657, 222543, 115346, 1927, 80784, 156748, 112851, 195358, 30007, 77315,
    10000, 32531, 86715, 226615, 19459, 134801, 122099, 108150, 74148, 152183, 259360, 240883,
    259990, 140573, 48036, 236463, 62965, 235081, 135497, 213870, 150832, 124040]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [44111, 179075, 6842, 100704, 22267, 63735, 136252, 135849, 22654, 31196, 40774, 17293, 44348,
    404, 16976, 44404, 65015, 25127, 167828, 234017, 76862, 59458, 17017, 189717, 25894, 43397,
    43927, 158450, 134427, 44836, 25302, 168906, 117612, 18016, 120777, 90898, 34170, 51023, 559,
    203422, 50474, 44947, 24323, 114285, 127152, 187368, 155786, 59874, 229266, 164338, 125603,
    198216, 46137, 214742, 179539, 226615, 86063, 28612, 22836, 84633, 127394, 60339, 151145,
    156748, 2190, 45494, 68399, 101157, 86715, 92750, 73637, 159170, 35634, 35653, 32696, 10650,
    67101, 259360, 240883, 147472, 130576, 140573, 260197, 203532, 85265, 205618, 79287, 48036,
    183412, 5606, 62965, 132432, 124040, 144644, 227000, 230267, 22017]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30836, 59088, 44111, 179075, 33939, 100704, 6842, 22345, 44142, 22654, 17293, 196866, 33962,
    158450, 25084, 167680, 30889, 29360, 29209, 149827, 135875, 40774, 63930, 225585, 28896,
    234017, 59240, 63875, 193031, 50377, 25063, 44393, 127395, 218949, 76862, 29140, 59458, 78295,
    64998, 44405, 212459, 50585, 68061, 124973, 40254, 31869, 158444, 78284, 44307, 17257, 86351,
    203422, 134143, 43397, 40857, 25158, 7671, 91692, 7445, 167861, 8332, 17298, 34345, 84810,
    18072, 59874, 142097, 98007, 227100, 120421, 46137, 52675, 35644, 44998, 86063, 28612, 22832,
    70327, 51105, 31351, 73108, 120875, 60077, 77022, 32430, 23041, 9222, 150045, 195358, 121393,
    81805, 77315, 35748, 96601, 32531, 185327, 150950, 243726, 122099, 28601, 108150, 109179,
    43556, 108214, 206361, 240883, 197010, 142504, 259990, 148091, 209715, 21629, 249795, 186734,
    153985, 76013, 105021, 144753, 255436, 22017, 124715, 258072]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [22212, 38530, 63950, 22578, 22421, 68778, 65015, 79610, 120777, 7851, 90876, 59478, 125799,
    120755, 29528, 96411, 86174, 155786, 53240, 216340, 217048, 189564, 239048, 188142, 57414,
    187243]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [22212, 39798, 24006, 140, 38540, 70620, 30853, 97496, 22578, 22421, 90876, 125799, 68778,
    24053, 50361, 120755, 86174, 184425, 126992, 10819, 189564, 117447]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [22212, 24006, 38540, 30853, 207071, 97496, 22578, 137394, 90876, 40293, 24053, 96001, 25545,
    96411, 86174, 184425, 201967, 8350, 30007, 134801, 216340, 126992, 53480, 82624, 10819, 62965,
    117447]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [22212, 207071, 25302, 59478, 79610, 7851, 24053, 7060, 31461, 164184, 25545, 29528, 96411,
    65123, 8350, 173735, 30007, 134801, 216336, 217048, 126992, 82624, 239866, 62965, 188142,
    57414, 63408]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [44111, 179075, 39798, 63735, 79442, 6842, 100704, 135849, 44142, 137394, 167680, 158450, 22697,
    17293, 64998, 22654, 225585, 44393, 29140, 25063, 7003, 40774, 59385, 29360, 193039, 76862,
    212459, 43397, 50411, 79683, 29581, 59458, 29209, 158444, 40857, 7060, 17257, 18218, 96001,
    120596, 29460, 86351, 18391, 155314, 50585, 63917, 29528, 60077, 97843, 124882, 44609, 31251,
    167195, 164184, 44998, 22937, 7851, 218949, 229270, 25633, 24053, 189100, 198057, 31790,
    84341, 172780, 18193, 18310, 86063, 28612, 84810, 90896, 7375, 203422, 124973, 167867, 25302,
    167239, 8332, 60749, 84468, 31869, 134143, 147557, 31942, 92042, 173735, 17964, 22836, 120853,
    96411, 24323, 7669, 34213, 43413, 65123, 65151, 233164, 87658, 185327, 47119, 129750, 34938,
    31461, 51100, 7465, 51105, 31351, 34345, 1139, 7445, 117553, 187368, 59874, 51320, 8314,
    201967, 8350, 42575, 80784, 45659, 168457, 212142, 9145, 64401, 19700, 19192, 69459, 84700,
    189275, 164604, 51599, 197451, 92602, 46137, 35748, 87875, 86715, 146965, 92750, 19330, 20225,
    30084, 221392, 30097, 74301, 46325, 20441, 3646, 126992, 18888, 45039, 7654, 77128, 120875,
    72907, 7902, 8657, 141854, 77022, 41195, 250062, 51947, 164342, 168017, 8749, 77174, 158523,
    1927, 169553, 112851, 32430, 19135, 68621, 158991, 198747, 217316, 195358, 40079, 92573,
    73375, 30007, 115511, 29816, 230406, 81805, 77315, 10000, 84938, 102780, 3185, 92676, 174560,
    202020, 105952, 226639, 85866, 168069, 147003, 226615, 30181, 78876, 9567, 134801, 35634,
    66594, 74148, 142065, 181051, 259978, 240883, 148091, 130711, 88525, 12758, 135099, 69751,
    88582, 13616, 216386, 143383, 103897, 207844, 236463, 128210, 48684, 113109, 235081, 161529,
    213870, 146112, 41772, 144664, 76003, 220015, 227000, 113020, 63408, 180507, 233817, 263550]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [7026, 63930, 22345, 70946, 135875, 189717, 17298, 25084, 124836, 568, 184425, 91692, 44574,
    72474, 23512, 40254, 25261, 170107, 233187, 68061, 145490, 121393, 32531, 26804, 213287,
    169532, 63875, 44405, 7170, 33751, 70327, 34324, 17385, 201690, 222543, 73312, 115346, 142097,
    40059, 179504, 189989, 88057, 232907, 9483, 195539, 29272, 39078, 43556, 67101, 82624, 243286,
    259360, 259990, 149758, 172416, 87225, 162170]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [59088, 22212, 30853, 63930, 38540, 135875, 24006, 217309, 25084, 7326, 184425, 22345, 30889,
    145440, 40254, 44405, 44486, 28669, 80763, 32531, 63875, 33751, 70327, 91692, 227100, 120421,
    88057, 46937, 43556, 53480, 82624, 10819, 79148, 182630]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [59088, 7026, 217309, 24006, 189717, 7326, 167828, 45091, 145440, 76866, 28669, 184425, 31195,
    33751, 70327, 84598, 233187, 68061, 63875, 89667, 40254, 44404, 25261, 59240, 120754, 24531,
    17385, 170107, 60096, 184937, 145490, 227100, 84482, 40059, 46937, 145712, 43556, 176922,
    82624, 10819, 56647, 250976, 259273, 162043]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [33523, 24006, 7026, 145440, 112837, 167828, 189717, 50395, 124836, 44836, 25127, 45091, 76866,
    1363, 184425, 72474, 24071, 86192, 189808, 170107, 233187, 59922, 17941, 152018, 26804, 88286,
    89667, 40254, 44404, 25261, 134427, 25894, 44947, 120754, 17385, 115113, 25490, 222543,
    184937, 77965, 73312, 115346, 162296, 142097, 8555, 84482, 40059, 179504, 101157, 9483, 23512,
    154775, 145712, 82624, 243286, 259360, 56647, 259273, 149758, 162043, 162170]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [44111, 179075, 63735, 24006, 100704, 6842, 167106, 135849, 136252, 17293, 22697, 79683, 44393,
    28896, 25063, 167828, 40774, 16914, 59458, 25127, 44404, 76862, 212459, 158450, 29142, 70620,
    43397, 63875, 50461, 17257, 124836, 31461, 29460, 50474, 112837, 29528, 155314, 50585, 18193,
    28612, 86351, 7855, 198057, 643, 559, 201690, 124882, 8314, 7902, 44947, 96411, 147557, 33628,
    7060, 189717, 18310, 22836, 25894, 44836, 18391, 90896, 17385, 127394, 203135, 229266, 65151,
    24053, 18325, 72474, 113585, 78691, 201967, 17964, 84468, 203422, 134143, 172780, 233187,
    31251, 134427, 86063, 120853, 45191, 31790, 170107, 23000, 65123, 9091, 185327, 128860, 34938,
    54275, 59781, 24323, 59656, 34324, 168970, 222543, 115346, 1569, 80784, 156748, 8775, 169553,
    142097, 68621, 1724, 217341, 47299, 106685, 125603, 189275, 40059, 105847, 175552, 198216,
    51599, 189989, 88057, 81805, 46137, 78089, 185299, 101157, 84938, 87875, 92676, 151036, 35822,
    92405, 3269, 214742, 23512, 26804, 147007, 159170, 113067, 109178, 67101, 126992, 93138,
    120844, 24499, 77128, 60339, 248580, 77022, 64351, 136302, 151145, 157230, 73312, 255996,
    1927, 168461, 9145, 73159, 60438, 121840, 32111, 212473, 129526, 32430, 2237, 173735, 170226,
    98007, 114477, 45494, 9289, 240294, 40079, 30007, 115511, 74194, 230406, 77328, 113407, 10000,
    102770, 92750, 134768, 226639, 30084, 46264, 39078, 226615, 73637, 170691, 134801, 53268,
    10578, 203202, 42118, 128820, 4095, 194261, 44074, 10813, 112452, 225696, 243286, 259360,
    239866, 242821, 240883, 103372, 130576, 244518, 140573, 203532, 221508, 195719, 237220, 12756,
    231195, 135099, 204413, 229549, 211373, 205618, 204436, 48036, 251976, 242475, 93745, 254363,
    5606, 116984, 48655, 56806, 219855, 150832, 199605, 265841, 15407, 31127, 126445, 126450,
    124040, 144644, 113782, 244209, 256714, 247308, 227000, 63410, 215482, 150971, 230267, 149758,
    230970, 238256, 84050, 202912, 162170, 85631, 232727, 198641, 159420, 145429]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [167722, 22267, 79442, 22654, 29581, 44142, 31196, 16990, 50395, 126793, 949, 17017, 7974,
    19591, 114285, 145451, 40255, 31351, 73108, 60077, 25218, 124973, 167867, 31942, 91616,
    168906, 80061, 150950, 179539, 136919, 17120, 44307, 29170, 18016, 45091, 45237, 1363, 25704,
    127152, 155786, 73479, 81203, 147904, 78969, 192423, 40080, 154775, 18744, 35634, 35653,
    32696, 181051, 109725, 160543, 88525, 216386, 238534, 5243, 78245, 158727, 103897, 21097,
    219923, 94958, 144664, 200048]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [22267, 79442, 137394, 22654, 33962, 7026, 64998, 167680, 29581, 63930, 135875, 44142, 25084,
    193039, 50395, 16990, 29360, 97843, 120596, 63917, 78284, 96001, 158444, 22489, 44307, 7003,
    60749, 44998, 189100, 207071, 167239, 50411, 40857, 7974, 31351, 19591, 7669, 60077, 31869,
    187368, 31942, 68061, 112851, 151205, 167195, 79610, 51100, 7170, 7654, 44609, 124973, 167867,
    164342, 195358, 92602, 147904, 86715, 40080, 190267, 154775, 35634, 66594, 217048, 74148,
    197010, 88525, 216386, 5243, 103897, 207844, 235081, 221175, 213870, 227792]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [167722, 22330, 22267, 79442, 137394, 7026, 22654, 6972, 39798, 76866, 16990, 64998, 29360,
    97843, 158444, 189100, 949, 50395, 40857, 7003, 24071, 167239, 44142, 63917, 25261, 31351,
    45237, 60027, 60077, 187368, 31942, 8290, 134464, 136919, 130303, 40255, 96001, 86192, 1363,
    1139, 34213, 115113, 44609, 184937, 178310, 164338, 92602, 178443, 154775, 32696, 181051,
    198951, 143383, 103897, 207844, 235081]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [167722, 22330, 22267, 79442, 7026, 6972, 39798, 16990, 87392, 234021, 31196, 126793, 50395,
    189100, 113163, 949, 7003, 24071, 63917, 6919, 60027, 158495, 25218, 115113, 22546, 168906,
    8290, 136919, 40255, 29170, 96001, 45091, 17596, 45237, 1367, 51320, 184937, 178310, 73479,
    134464, 178443, 192423, 154775, 18744, 32696, 181051, 236356, 5243, 78245, 103897, 207844,
    235081, 213870, 75732, 75777, 187133]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [22267, 77901, 6834, 68778, 22254, 179074, 167106, 22488, 68977, 127129, 59179, 86139, 22446,
    80674, 22472, 33628, 17017, 25127, 65783, 43397, 28441, 350, 28034, 68372, 65015, 124836,
    135891, 119191, 174484, 167324, 86074, 114285, 81454, 127152, 44633, 50668, 137667, 100375,
    17385, 559, 28524, 141246, 44575, 140283, 22869, 22964, 72699, 50937, 72731, 59656, 77128,
    84633, 34064, 31790, 22893, 127394, 40263, 78739, 200625, 7612, 134427, 164021, 95844, 189717,
    45221, 60322, 34324, 44708, 187692, 50539, 18325, 189186, 60237, 125015, 18160, 172792, 8314,
    80822, 89728, 147557, 66646, 155786, 229266, 60146, 120853, 140334, 174248, 8154, 164155,
    98927, 134114, 86179, 84464, 72474, 179957, 25884, 42079, 173998, 115172, 38893, 9091, 213213,
    26007, 8832, 19091, 32111, 217364, 173033, 8529, 170224, 1982, 179796, 190058, 34707, 130268,
    34726, 175920, 151847, 129526, 52088, 138339, 46503, 114477, 51765, 121891, 28538, 108107,
    170348, 19230, 147592, 92573, 217349, 30007, 134337, 184810, 60339, 120881, 169547, 8465,
    86274, 43592, 78825, 87759, 71121, 9085, 195457, 71393, 192490, 9145, 71425, 61448, 130175,
    2919, 29974, 173735, 193487, 38820, 23336, 41406, 51828, 183550, 23409, 175552, 40568, 208799,
    98959, 73375, 189989, 172845, 198325, 246326, 121431, 26067, 86610, 81203, 20079, 140474,
    147896, 74232, 179208, 146673, 52232, 189241, 138206, 192423, 170526, 172958, 82402, 43712,
    179993, 61845, 41207, 79893, 127742, 237595, 61384, 73479, 194062, 140415, 213088, 125603,
    2320, 220593, 137574, 198216, 114383, 9885, 101153, 82256, 109110, 241793, 194228, 120033,
    211277, 79012, 195423, 74270, 92405, 40080, 79029, 90960, 96763, 128801, 72528, 208862,
    130048, 159033, 96853, 196963, 26850, 85108, 61978, 226421, 42396, 35612, 185056, 35653,
    54195, 65571, 60673, 11622, 10630, 32696, 10650, 100820, 53346, 47184, 107403, 41195, 121840,
    129607, 70782, 51595, 19913, 179873, 92579, 211256, 207416, 184281, 87867, 120028, 120050,
    96308, 35439, 142373, 69567, 28236, 11893, 100509, 109359, 54450, 162365, 52940, 39148, 35883,
    122350, 157465, 96892, 200230, 10611, 151952, 145704, 87478, 3615, 44052, 142264, 10732,
    53393, 108071, 155424, 2633, 93055, 250062, 74194, 68399, 53772, 31008, 121489, 190140, 24738,
    170691, 35166, 130118, 203741, 60689, 53313, 2607, 93444, 88298, 125415, 87491, 93138, 221440,
    54639, 115905, 251089, 229141, 90200, 234909, 251400, 239866, 251128, 85204, 114647, 79123,
    4183, 88431, 190426, 262123, 165178, 116126, 88443, 142489, 155507, 4243, 31406, 260170,
    220380, 119434, 140573, 260197, 79161, 67167, 142570, 247779, 192723, 198592, 169577, 122482,
    165337, 88618, 142732, 115071, 24840, 55307, 199138, 157723, 265176, 182572, 116472, 143232,
    118907, 232149, 229182, 221663, 93548, 107422, 147425, 251243, 205618, 55787, 217808, 143388,
    213679, 120215, 256860, 247876, 110612, 110649, 241464, 171454, 190994, 93695, 186081, 153072,
    5243, 78245, 221684, 157111, 195996, 236201, 251449, 48199, 178742, 207850, 114021, 42919,
    118088, 263243, 192884, 234693, 13978, 228401, 108370, 262062, 210361, 158792, 147104, 162498,
    14103, 211497, 43008, 225336, 116777, 210371, 197884, 153235, 196193, 163572, 211544, 97040,
    210389, 99957, 100615, 261529, 144065, 201837, 224730, 144084, 229433, 215853, 32960, 262679,
    123301, 155582, 161316, 5606, 203271, 123433, 48579, 216797, 222141, 123613, 178810, 206640,
    113109, 148466, 207276, 260558, 80384]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [111281, 216634, 171777, 132020, 148540, 243690, 80440, 94345, 216657, 228581, 100913, 37386,
    67542, 94435, 216676, 204929, 28276, 246707, 171840, 67593, 97134, 153603, 48955, 100357,
    188502, 166250, 212247, 94566, 148674, 144321, 184353, 111458, 39489, 201205, 232595, 227792,
    205006, 228107, 63147, 57107, 23770, 108488, 108741, 94733, 263252, 104772, 259061, 231987,
    94798, 6394, 193984, 209053, 252193, 15370, 238825, 153777, 253260, 199671, 15407, 126445,
    123961, 57380, 126450, 201089, 124000, 246097, 75941, 199707, 144623, 132798, 219956, 124040,
    256905, 260319, 49173, 226966, 244209, 105029, 238857, 221282, 43891, 220047, 139867, 227018,
    6718, 255200, 211108, 33208, 246861, 251693, 213891, 57683, 95152, 202722, 147243, 172192,
    199782, 261757, 63497, 95231, 87128, 222310, 214035, 105180, 83697, 218133, 178045, 238141,
    233012, 220523, 149744, 155058, 188638, 257434, 77862, 191942, 112034, 58237, 258040, 133666,
    112149, 252242, 199985, 197431, 205399, 252333, 39711, 246935, 184049, 220982, 220271, 141057,
    231672, 201719, 158355, 65761, 76723, 84136, 237563, 172662, 40385, 221225, 126727, 260373,
    198542, 159420, 149187, 22179, 230648, 210719, 208750]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [16810, 16876, 41968, 44142, 102049, 150453, 25172, 95826, 63974, 98115, 16914, 65818, 404,
    31196, 22697, 16976, 97836, 212793, 43927, 17120, 145451, 158475, 39897, 95819, 31438, 44348,
    22685, 167129, 44377, 59394, 167178, 212458, 173674, 167785, 22421, 155726, 31409, 17440, 613,
    34048, 119819, 203135, 29371, 18016, 42374, 84813, 70939, 134197, 41044, 127330, 164084,
    59598, 119831, 120568, 605, 237576, 64168, 44832, 129348, 151112, 159581, 167264, 114919,
    97548, 34250, 184430, 25941, 120347, 17395, 125030, 38608, 90898, 124882, 42365, 146791,
    31331, 8260, 45199, 7652, 73008, 193561, 91616, 73055, 22529, 87392, 7735, 18176, 96199,
    45049, 184646, 91659, 25704, 76922, 120800, 100760, 222609, 31886, 78762, 207356, 859, 7902,
    79608, 107675, 31507, 60059, 98153, 69058, 81484, 1354, 28701, 78908, 208783, 1957, 212477,
    146712, 180767, 65929, 7782, 60270, 120386, 190036, 219125, 70862, 61422, 156783, 212133,
    91980, 125540, 86261, 89765, 145674, 180139, 256240, 19541, 82580, 35217, 923, 30972, 45267,
    84450, 7851, 9012, 25958, 64177, 19661, 136302, 25978, 229708, 89797, 71388, 207092, 164414,
    91950, 45631, 99392, 222651, 98191, 60952, 174633, 45852, 163753, 217315, 26562, 102250,
    69458, 170368, 140369, 66825, 19310, 29802, 81218, 25855, 189613, 47439, 113407, 215972,
    192437, 109139, 43995, 113441, 90038, 106087, 53064, 122018, 61945, 87981, 18744, 93009,
    175984, 76984, 185072, 126986, 125395, 96935, 141108, 46391, 45237, 19591, 91850, 50996,
    121109, 79628, 23259, 145616, 201123, 91429, 73293, 29925, 168442, 81699, 9634, 164399, 60823,
    195209, 134495, 107946, 156795, 45786, 66366, 31703, 201883, 38795, 125132, 9229, 23365,
    155798, 32237, 9356, 102524, 129933, 20014, 198232, 101127, 86685, 84883, 73413, 117883,
    101224, 41288, 151053, 82362, 182325, 96773, 233224, 167386, 154771, 151199, 152148, 42755,
    102888, 122049, 54526, 121043, 136350, 10483, 53240, 54188, 157380, 61242, 203202, 102609,
    67074, 121676, 108190, 10780, 11769, 79079, 217048, 10786, 185277, 4110, 170716, 77985,
    126935, 93130, 96955, 247693, 185464, 176959, 228241, 203230, 122413, 148132, 125923, 219450,
    109872, 195735, 4595, 116210, 204243, 252550, 204257, 195804, 229325, 142905, 113972, 131094,
    174745, 20987, 216095, 103911, 165754, 163539, 255079, 173792, 208950, 158847, 176572, 94080,
    67487, 222370, 191254, 149651, 148731, 155202, 208233, 182725, 104790, 191472, 49163, 111610,
    76003, 139768, 105021, 144740, 254089, 191634, 243086, 21715, 252863, 49496, 156192, 105537,
    31658, 253669, 224284, 226206, 222009, 258267, 76497, 240844, 209126, 90578, 231054, 265655,
    58867, 208724]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [31748, 63768, 25012, 78310, 101920, 33567, 136252, 63994, 60, 116, 22383, 42003, 59294, 7012,
    198734, 17236, 481, 44271, 22498, 78572, 127450, 866, 22645, 50971, 174433, 98942, 124907,
    286, 17137, 31912, 120755, 51301, 121258, 85763, 98142, 78582, 31869, 51404, 189768, 91773,
    34410, 34637, 137564, 209315, 160089, 195573, 192651, 71682, 20486, 45601, 28566, 118277,
    100158, 7974, 45070, 68061, 19035, 207380, 134475, 2015, 210729, 68471, 34748, 173755, 96161,
    125328, 152143, 239004, 99596, 121971, 218633, 122015, 170617, 92941, 32653, 92964, 127694,
    113232, 216333, 127962, 128645, 81292, 234150, 56075, 196096, 56271, 237162, 123349, 240628,
    265681, 196337, 228069, 128349, 68954, 206963, 258500, 250713, 16356, 182107, 16529, 22055,
    141183, 67918, 112302]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [39821, 63832, 25012, 27928, 60, 50309, 33567, 44271, 63930, 22383, 17005, 17519, 76853, 198734,
    33634, 17137, 95998, 44464, 17964, 141832, 7012, 120755, 50978, 51472, 84598, 63899, 72431,
    51404, 73003, 826, 239004, 7974, 78809, 31869, 120734, 180207, 65998, 91773, 200889, 2820,
    53645, 121971, 127492, 122015, 91012, 197595, 192651, 246347, 86174, 51301, 125091, 120356,
    38754, 34637, 2015, 169555, 68471, 194068, 120423, 173755, 105847, 152143, 147922, 92421,
    42276, 145510, 92941, 108117, 92964, 127694, 113232, 52373, 216333, 102015, 251776, 130248,
    209603, 4373, 88494, 195690, 242858, 214908, 188065, 237112, 85900, 196096, 56271, 197139,
    21350, 165928, 248319, 240628, 211655, 57158, 228661, 228069, 113782, 191607, 139792, 68954,
    173465, 179000, 16529, 22055]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [39821, 63832, 197481, 24053, 44271, 124876, 63994, 6919, 17005, 6899, 44210, 25266, 85836,
    17519, 22383, 76853, 25063, 33634, 59730, 7060, 18280, 187774, 31251, 50474, 81346, 78572,
    233187, 72655, 51472, 44943, 44947, 73003, 7072, 59781, 22639, 145484, 51072, 50978, 180161,
    23201, 137777, 17964, 25894, 84598, 78631, 18050, 194033, 172780, 207018, 10890, 86332,
    127492, 170617, 54233, 81116, 246347, 29170, 45601, 44897, 96411, 24323, 170075, 78809, 59685,
    87615, 86221, 164418, 45494, 173755, 78041, 105847, 19879, 19945, 53645, 77328, 99596, 23512,
    202034, 42276, 98813, 134610, 197595, 92964, 127694, 194797, 52373, 81292, 243286, 253182,
    250287, 159900, 142743, 90278, 237112, 205743, 230482, 188970, 195971, 234150, 248183, 197139,
    176028, 194617, 123345, 253163, 211655, 230560, 173412, 57158, 113782, 246801, 68954, 186811,
    85397]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [31748, 22395, 33567, 120482, 136252, 124876, 60, 63994, 76853, 7012, 44210, 25063, 33635,
    59350, 481, 22498, 85836, 78572, 127450, 187774, 124966, 18280, 31912, 51404, 141832, 137777,
    7060, 72655, 17964, 44943, 44824, 91644, 59616, 180161, 23201, 134671, 26589, 209311, 25894,
    40309, 1131, 98142, 17745, 78582, 98942, 10890, 198860, 121258, 160089, 71682, 246347, 29170,
    45601, 118277, 44897, 44957, 100158, 86174, 87615, 69209, 29430, 207380, 129848, 24377, 68471,
    137564, 150554, 40648, 125328, 53580, 239004, 146537, 198828, 77328, 99596, 98813, 52311,
    183351, 170617, 92941, 134610, 92964, 127694, 194797, 53136, 64581, 54233, 102015, 128645,
    165087, 122234, 81292, 195971, 234150, 168513, 248183, 136187, 21424, 123290, 123349, 176354,
    230560, 173412, 245695, 128349, 212953, 186811, 258500, 141183, 67918]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [187301, 72356, 39821, 27928, 16844, 63832, 44142, 50309, 95830, 167129, 145451, 30925, 44460,
    65818, 16914, 17005, 404, 126875, 44348, 63930, 30889, 16976, 43927, 25172, 97826, 239, 39897,
    44307, 212458, 50474, 31251, 173674, 29581, 33634, 59574, 63875, 18016, 7974, 72655, 17964,
    7652, 44836, 146658, 119819, 51472, 84598, 70939, 59598, 119831, 31286, 24053, 25704, 39999,
    164084, 203135, 7272, 50585, 63956, 34250, 31869, 45199, 78809, 91659, 124882, 159581, 65149,
    95998, 98153, 78631, 34170, 25941, 78762, 187387, 73003, 117612, 7735, 60266, 19591, 120800,
    151112, 179228, 66159, 7060, 8260, 42374, 1105, 96411, 194033, 44874, 59781, 180767, 81484,
    96220, 170107, 65998, 188304, 149982, 146791, 68061, 29955, 222627, 212477, 43551, 105847,
    85031, 60059, 18050, 31886, 207092, 190036, 164418, 77230, 125540, 28136, 142097, 60952,
    99018, 163753, 69458, 86261, 140383, 113407, 127492, 256240, 91012, 197595, 7851, 91616,
    176774, 112471, 195209, 115185, 169553, 45786, 41250, 120962, 25656, 38795, 8569, 19781,
    26562, 31568, 40079, 84883, 47374, 77328, 120067, 151036, 43665, 215972, 182325, 192437,
    42276, 106087, 183361, 61945, 238980, 240254, 127694, 32331, 109154, 54188, 128860, 157382,
    34923, 176294, 108164, 81116, 24808, 11781, 96935, 246347, 130248, 91854, 18072, 120356,
    248254, 145616, 91429, 114317, 73312, 60823, 2820, 66334, 102386, 96279, 173755, 155798,
    19879, 118478, 66825, 46752, 113636, 232899, 9927, 216916, 30061, 47458, 80061, 77406, 150950,
    71277, 82362, 9483, 233224, 23512, 151199, 183337, 92900, 145682, 42755, 164864, 113232,
    53223, 53240, 176257, 73665, 203202, 91320, 109178, 68201, 121676, 19555, 79472, 62061, 32355,
    217048, 67101, 185277, 126992, 44074, 170716, 77985, 126935, 90737, 130359, 243286, 205821,
    88494, 251150, 219450, 4522, 163003, 204247, 90278, 188069, 208894, 229325, 55372, 20987,
    205751, 190921, 188970, 238534, 79287, 75150, 183384, 261496, 56271, 204597, 204630, 228436,
    158847, 161071, 259620, 252642, 227148, 107166, 240628, 123450, 211655, 234234, 188142,
    201461, 263681, 155711, 57158, 104790, 235485, 191472, 219923, 31127, 215441, 75903, 135577,
    234447, 262261, 212914, 113782, 218544, 21715, 57646, 226141, 221306, 83758, 191850, 186909,
    162682, 215589, 85994, 179000, 27843, 202903, 89502, 162170, 158389, 84288]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [16810, 6825, 30864, 25012, 22383, 102049, 31438, 124854, 17120, 31196, 84813, 158475, 44488,
    44464, 8410, 120755, 155726, 237576, 187774, 44271, 41044, 76906, 17730, 34048, 248511, 64168,
    127330, 22421, 100760, 120347, 50978, 180207, 167264, 64316, 248481, 125030, 826, 34452,
    125529, 167785, 29170, 18184, 90898, 25218, 41153, 151685, 174633, 146712, 203921, 65929,
    69058, 50996, 87615, 28666, 120734, 164125, 189137, 73055, 25958, 156783, 60927, 102250,
    73413, 218653, 118740, 19540, 125395, 141108, 59240, 79608, 31331, 120777, 45237, 84450,
    91740, 207356, 7902, 184918, 2013, 31703, 146553, 138081, 89765, 9356, 185370, 147922, 41288,
    92421, 109139, 122015, 122049, 109457, 136350, 86779, 35888, 61242, 93009, 102609, 67074,
    185072, 126986, 227480, 12323, 85182, 4373, 125923, 214908, 177209, 252393, 93485, 253729,
    216095, 186171, 21350, 248319, 80325, 245760, 249180, 202551, 107583, 225397, 144740, 243086,
    257422, 252373, 97796, 16587, 187133, 240844, 210673, 209126, 90578, 231054, 90843, 208724,
    224003]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [44111, 31748, 16810, 25012, 22345, 6825, 29125, 22383, 25084, 31438, 44147, 102063, 25063,
    187746, 196870, 44488, 137418, 63804, 17298, 44446, 84813, 99322, 44271, 17184, 120755, 50648,
    826, 8087, 44464, 76906, 18888, 18184, 18310, 233187, 248511, 174633, 17257, 22421, 79610,
    17730, 129370, 141087, 60927, 188331, 125269, 134306, 120423, 106788, 18822, 106812, 4038,
    19540, 59240, 50958, 65929, 70327, 882, 120777, 91694, 172780, 189137, 69184, 146553, 138081,
    189980, 164579, 126949, 78710, 129959, 109457, 61242, 186171, 99912, 213752, 202551, 211724,
    154021, 22019]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [29125, 6825, 22345, 39786, 30864, 197481, 63804, 102063, 44147, 44210, 135849, 22529, 136252,
    17293, 17120, 44404, 84813, 158450, 44446, 158475, 25063, 17324, 44947, 129302, 16953, 25266,
    187746, 18184, 18310, 179946, 44263, 237576, 141087, 59675, 41153, 147523, 34452, 31196,
    137418, 167828, 29140, 29170, 79608, 25894, 882, 17730, 65177, 125269, 18744, 7096, 18888,
    7671, 129370, 22639, 25218, 134143, 113055, 233187, 44657, 69184, 156783, 212133, 2013, 24382,
    188331, 81805, 136919, 20313, 179268, 4038, 41994, 26381, 24323, 90898, 98942, 87615, 172780,
    18278, 89754, 189218, 136302, 119964, 136800, 51986, 129897, 134306, 158991, 189980, 164579,
    126949, 189275, 9289, 170465, 40648, 32237, 183281, 87875, 179751, 92750, 200213, 106788,
    60653, 32718, 19540, 185072, 259360, 197010, 203532, 171124, 252393, 98465, 213752, 194153,
    202551, 104431, 235088, 154021, 132863, 120310, 215482, 230267, 105325, 105373, 97796, 187133]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [16810, 197481, 22383, 102063, 44210, 44147, 31438, 22529, 87392, 25063, 124876, 84813, 25266,
    158475, 29371, 6919, 179946, 8410, 187774, 167785, 127330, 44947, 34048, 237576, 44271, 76906,
    59685, 22639, 50648, 167264, 17120, 97625, 79608, 25894, 1388, 78572, 18280, 233187, 42365,
    34972, 180139, 137418, 29170, 18176, 44943, 90898, 100760, 25218, 141087, 73055, 41153,
    222651, 19135, 174633, 31196, 65929, 50996, 134143, 78908, 23201, 189137, 156783, 98232,
    188331, 134306, 146712, 73413, 170617, 136350, 31331, 882, 24323, 983, 69062, 97548, 87615,
    172780, 207356, 25960, 64177, 136302, 89797, 212133, 9186, 146553, 228187, 125132, 129897,
    102250, 126949, 89765, 89785, 46838, 3256, 41288, 109139, 98813, 53064, 4005, 86779, 112416,
    102609, 188872, 185072, 125395, 253182, 259360, 85182, 116210, 142743, 237112, 142806, 252393,
    209677, 205743, 216095, 227249, 98469, 194617, 191254, 245768, 249180, 213833, 230560, 111513,
    173412, 194013, 107583, 49163, 246801, 252373, 97796, 187133, 210673, 209126]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [167722, 39821, 16844, 24006, 63832, 95830, 102063, 17293, 44404, 126875, 50395, 16990, 124876,
    44210, 44460, 17005, 16914, 158475, 31251, 158450, 167828, 22529, 6919, 33634, 7072, 63875,
    87392, 6899, 65818, 50493, 50461, 85836, 41994, 72655, 40255, 29371, 97625, 24053, 17120,
    44348, 31196, 17176, 44836, 25266, 25894, 44947, 91659, 22639, 7351, 179946, 18016, 613,
    59598, 78572, 187774, 136252, 1367, 81346, 163666, 25218, 113163, 237576, 34250, 115054, 1105,
    97548, 59685, 34048, 29451, 42019, 170107, 149968, 22836, 1327, 134081, 90898, 100760, 124882,
    194033, 86063, 78809, 98942, 65149, 41153, 29170, 51486, 1031, 7792, 45191, 158495, 134143,
    23000, 188304, 69184, 173674, 7060, 59781, 79608, 17964, 8260, 173970, 975, 17988, 983, 59675,
    172780, 78908, 949, 10890, 212473, 99018, 92676, 7735, 44943, 43480, 46391, 38608, 45091,
    24323, 69062, 78631, 89689, 51070, 23201, 25960, 168442, 136302, 192465, 156783, 45321, 98232,
    92054, 32430, 183053, 188331, 35822, 234536, 18744, 25396, 96411, 60759, 170075, 18050, 18391,
    87615, 40631, 102333, 121149, 121786, 201312, 137992, 1569, 51986, 212133, 2016, 28136, 9186,
    129897, 158987, 26562, 18592, 89765, 152161, 105847, 138396, 19879, 9869, 53645, 46137, 32484,
    78089, 77328, 61739, 120067, 87875, 159593, 151036, 77390, 134768, 93268, 214750, 136919,
    167402, 98813, 10305, 11391, 200139, 106087, 170617, 240254, 127694, 248999, 10578, 176294,
    109178, 65166, 18310, 24499, 45112, 66272, 7855, 194661, 8687, 64177, 73312, 136808, 170290,
    169553, 2190, 45786, 38795, 142131, 170465, 155798, 40648, 40059, 92321, 118478, 66825, 46752,
    19310, 86665, 81058, 46838, 113407, 78989, 107057, 98037, 74252, 203490, 187960, 92750, 71277,
    41288, 233224, 154775, 42755, 53064, 85729, 4005, 113457, 92940, 10432, 54526, 164864, 102585,
    195073, 128860, 53294, 203202, 42118, 54640, 243286, 259360, 231335, 147472, 202104, 202112,
    152322, 130576, 62315, 109789, 82891, 251525, 250287, 195719, 116210, 27137, 204243, 195796,
    237112, 83126, 23647, 135127, 230492, 239892, 249009, 139071, 20885, 75017, 55746, 199255,
    188970, 239280, 240259, 255053, 239359, 177426, 249547, 233450, 248179, 42977, 98465, 21350,
    239965, 181551, 206135, 161071, 94061, 176028, 252642, 213752, 14678, 234999, 131946, 245768,
    104431, 104466, 183184, 173365, 246073, 204979, 240013, 75686, 230560, 173412, 57173, 235481,
    205054, 23806, 123975, 208357, 237996, 104932, 212914, 94958, 215482, 205256, 262277, 210589,
    251565, 230267, 162682, 239569, 76276, 105373, 252373, 97796, 21902, 265828, 187133, 105650,
    200048, 248949, 202912]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [72356, 187301, 63735, 27928, 64946, 135849, 145451, 25172, 44142, 39897, 84813, 43927, 42374,
    7652, 17440, 95947, 97826, 50996, 44594, 141087, 159581, 44393, 59992, 120800, 7869, 180161,
    73055, 147523, 91980, 180139, 127330, 95998, 60266, 25704, 1388, 34170, 151112, 31886, 187387,
    222651, 163753, 86261, 9957, 82362, 30129, 16953, 923, 19591, 25493, 91616, 86221, 189894,
    147574, 64392, 125576, 86332, 32237, 129933, 189613, 35353, 179248, 3256, 182325, 53878,
    173077, 183361, 11982, 91462, 197595, 125790, 32331, 157382, 203168, 52373, 219450, 195735,
    177116, 159900, 142806, 20987, 185997, 238534, 188592, 234150, 56117, 158847, 165869, 79414,
    201193, 186406, 80421, 14717, 245418, 235088, 111513, 263892, 57158, 252791, 245695, 106495,
    239129, 220537, 238592]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [72356, 187301, 6825, 30864, 100704, 63735, 39790, 27928, 29125, 63804, 135849, 44147, 145451,
    44263, 22505, 30925, 40774, 44142, 79683, 22697, 43927, 6972, 29460, 187746, 44594, 7974,
    34170, 201690, 63956, 179228, 159581, 73055, 59458, 17570, 1388, 60077, 147523, 89754, 1724,
    82362, 76862, 16953, 95998, 19591, 25704, 120800, 86351, 31882, 91616, 145616, 189218, 189894,
    125269, 80879, 189275, 10000, 78969, 35353, 173077, 85031, 18677, 209590, 179268, 32331,
    134801, 157382, 32718, 171124, 238534, 188592, 106951, 202551, 235088, 15902, 239129, 89502]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [44111, 72356, 100704, 39790, 6825, 39798, 63735, 135849, 27928, 63804, 30925, 22505, 44147,
    40774, 29142, 22697, 76862, 6972, 44393, 189100, 59992, 65123, 16953, 29460, 59458, 95998,
    17570, 96220, 155314, 118681, 192250, 34394, 9332, 10000, 185327, 32331, 28931, 29528, 7652,
    1388, 147523, 1397, 184937, 1446, 119964, 189894, 178310, 157230, 125269, 68621, 125576,
    217341, 80879, 189275, 9267, 66839, 87841, 35353, 106714, 53878, 23512, 30189, 134801, 203168,
    236356, 12340, 74606, 221508, 106951, 202551, 75534, 245418, 89032, 15902, 239129, 220537,
    210777]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [59095, 187301, 16876, 41968, 63735, 39786, 64946, 44142, 29142, 135849, 25172, 22697, 79683,
    33989, 38583, 17515, 51195, 63974, 43927, 145451, 180709, 156713, 69051, 141827, 63888,
    207069, 184559, 44393, 17570, 184430, 180161, 147523, 44307, 127330, 59458, 95872, 45601,
    1041, 45049, 120800, 51177, 86221, 34394, 134671, 71201, 86261, 9332, 10000, 61651, 19380,
    180139, 30129, 61808, 90038, 76862, 28931, 96220, 25704, 1388, 44594, 25493, 151112, 192250,
    145616, 170211, 61422, 172860, 45328, 86332, 102250, 189275, 9267, 18630, 170370, 163764,
    155489, 189613, 216077, 53733, 179248, 183361, 91462, 159900, 214995, 90806, 217621, 185997,
    238534, 256842, 97008, 260943, 157005, 111515, 252791, 245695, 106495, 80637, 238592, 179004]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [167722, 16876, 41968, 44142, 163991, 27937, 124876, 16976, 25172, 44404, 95826, 63974, 24053,
    16914, 7072, 31196, 44348, 22697, 59352, 43927, 97836, 44210, 167828, 33634, 33989, 44393,
    22685, 17120, 6919, 85836, 136252, 145451, 22498, 63994, 31409, 72655, 25266, 17515, 158475,
    22639, 207069, 127330, 7060, 18016, 176598, 42374, 17440, 613, 34048, 134197, 237576, 59730,
    45049, 134081, 150465, 78572, 151112, 51195, 187774, 44377, 87392, 44957, 180106, 170107,
    51486, 28931, 25704, 90898, 59598, 203136, 193561, 23201, 149968, 29371, 96199, 44824, 25894,
    59685, 1367, 163666, 120568, 59616, 159581, 194033, 180161, 31507, 7792, 98153, 91659, 97548,
    1388, 29451, 184430, 164232, 51072, 949, 73055, 29170, 79608, 17964, 8260, 60059, 170075,
    69062, 50573, 172780, 7735, 59781, 45601, 19591, 45142, 1354, 50996, 28701, 78908, 137777,
    208783, 23025, 198860, 95947, 22529, 44943, 43480, 91644, 17988, 45199, 24323, 45237, 44836,
    18050, 120800, 18391, 25493, 40556, 9012, 176774, 136302, 25978, 207092, 10890, 190036,
    156783, 45321, 113870, 92054, 45852, 18592, 86261, 89765, 155798, 136760, 32049, 61738, 92676,
    180139, 113441, 90038, 65166, 46391, 66272, 25396, 60266, 983, 81484, 17745, 100760, 23259,
    25960, 91429, 64177, 168442, 155444, 1474, 71388, 163709, 195209, 185289, 61422, 212133,
    91976, 66334, 98232, 222651, 121250, 28136, 180875, 9186, 125576, 150554, 86332, 146712,
    170465, 40059, 105847, 19879, 53580, 46742, 140369, 9869, 19310, 25855, 53645, 154696, 189613,
    77328, 113407, 11043, 61651, 216077, 147757, 217440, 102829, 92750, 82348, 142392, 214750,
    53878, 40585, 53976, 183351, 183361, 102888, 170617, 127694, 18744, 180759, 84450, 87615,
    86221, 89872, 102333, 9634, 136800, 64392, 8764, 127555, 121830, 2016, 115185, 52461, 156795,
    2190, 3724, 41250, 99012, 129897, 149331, 207404, 45494, 102250, 9267, 141380, 40648, 18630,
    170491, 26053, 42668, 66829, 46752, 102524, 29802, 129933, 114388, 242763, 155489, 46135,
    9957, 109596, 47439, 78989, 98037, 159593, 179248, 203490, 53759, 182281, 71277, 41288, 99596,
    146987, 24685, 182325, 192437, 202034, 11346, 98813, 10305, 135920, 42745, 173131, 53064,
    34904, 134610, 91462, 54526, 194797, 216279, 54188, 203168, 175984, 52373, 71659, 109178,
    138248, 12214, 209603, 243286, 253182, 229075, 242015, 210164, 213416, 250287, 109872, 195735,
    177116, 262964, 227558, 159900, 116210, 204243, 264546, 229159, 142743, 55315, 90325, 195804,
    214995, 237112, 237620, 98396, 131094, 230482, 75017, 185997, 238534, 239280, 256842, 259538,
    203570, 193872, 195971, 234150, 56117, 168513, 256997, 160960, 248183, 165754, 237310, 173792,
    116856, 215322, 136187, 161071, 94061, 176028, 32947, 104466, 197941, 230839, 132180, 112719,
    171880, 163232, 176354, 132432, 230560, 208233, 111513, 173412, 63197, 245695, 33094, 106495,
    186811, 155098, 166546, 205256, 140063, 245508, 246896, 223352, 230267, 215550, 141036,
    105373, 191957, 238592, 252373, 245044, 105612, 76497, 203909]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [16810, 31748, 22395, 150453, 50395, 16964, 481, 31438, 167785, 91780, 102049, 167129, 120482,
    33567, 124966, 127450, 605, 134150, 17395, 134671, 129348, 34250, 33648, 1957, 180709, 59394,
    31912, 95872, 98142, 31886, 70862, 105931, 61808, 106087, 118277, 38583, 100158, 1205, 17778,
    1131, 923, 76922, 100401, 98942, 91616, 219125, 24377, 107946, 68471, 174633, 217315, 32237,
    239004, 61549, 198232, 198828, 140489, 233224, 167386, 113662, 245074, 52311, 197595, 136350,
    93009, 245297, 20987, 216095, 155206, 75744, 104790, 227877, 197336, 95479]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [16844, 187301, 39821, 50395, 17005, 167129, 6899, 65818, 31438, 78555, 29581, 167785, 31251,
    882, 39897, 38583, 145484, 124966, 235467, 73003, 44460, 25090, 1105, 25941, 134671, 95819,
    158450, 59394, 173970, 78809, 7652, 81346, 39999, 146658, 42019, 34250, 1957, 34972, 180709,
    95872, 1041, 1131, 60077, 34170, 59675, 31886, 219125, 174633, 47374, 114513, 112508, 82362,
    106087, 24292, 923, 60759, 98942, 91616, 1397, 89797, 203869, 142131, 184753, 89785, 32237,
    19945, 216916, 77390, 210107, 233224, 197595, 136350, 203202, 12341, 74572, 125923, 219450,
    90278, 245297, 20987, 188970, 75150, 188592, 216095, 233450, 191328, 162682, 105325]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [59095, 16844, 187301, 24006, 39821, 64946, 60, 50395, 16964, 65818, 179039, 86063, 40255,
    124966, 97625, 158450, 44460, 156713, 184252, 31251, 180709, 38583, 81346, 72769, 42019,
    34250, 95872, 24292, 107674, 8438, 173970, 38608, 1105, 1041, 60759, 134143, 51070, 59675,
    201312, 134671, 87875, 234536, 61808, 106087, 93316, 149853, 17570, 1205, 1131, 78809, 120713,
    100401, 98942, 192250, 73293, 203869, 188331, 66366, 142131, 71201, 184753, 125328, 86665,
    164940, 46216, 77390, 102854, 134768, 30129, 85729, 113457, 79500, 42118, 70827, 90806, 83126,
    239892, 188970, 265815, 97008, 206135, 260943, 173365, 157005, 240013, 94641, 198454, 240202,
    252791, 80637, 162682, 95479]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [6785]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (5,2,5) (7,8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (5,2,5) (5,8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (5,2,5) (3,8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (5,2,5) (1,2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,8,-5) (1,0,1) R10.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,8,-7) (1,0,1) R10.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,8,-7) (1,0,1) R10.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,8,-5) (1,0,1) R10.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,8,-1) (1,0,1) R10.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,8,-3) (1,0,1) R10.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,8,-3) (1,0,1) R10.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,8,-1) (1,0,1) R10.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,8,7) (1,0,1) R10.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,8,5) (1,0,1) R10.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,8,5) (1,0,1) R10.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,8,7) (1,0,1) R10.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,4,3) (1,0,1) R10.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,8,3) (1,0,1) R10.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,8,1) (1,0,1) R10.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,8,1) (1,0,1) R10.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,8,3) (1,0,1) R10.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,4,1) (1,0,1) R10.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,8,3) (1,0,1) R10.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,8,1) (1,0,1) R10.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,8,1) (1,0,1) R10.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,8,3) (1,0,1) R10.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,4,1) (1,0,1) R10.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,8,7) (1,0,1) R10.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (5,2,5) (-5,8,5) (1,0,1) R10.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,8,5) (1,0,1) R10.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (5,2,5) (-7,8,7) (1,0,1) R10.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (5,2,5) (-3,4,3) (1,0,1) R10.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (5,2,5) (0,1,0) (1,0,1) R10.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (5,2,5) (0,1,0) (1,0,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo2.R10.PosY
