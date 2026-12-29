/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R10Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R10.PosY
/-- Packed bitset 0 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask0 : Nat := sunMask% [
  "ffffff9999fbffffff1f19f3913df1551dff73bbf3ffffff7f5df5777fff111df3bbbbfbg18/3fbff3b55d",
  "f1911ff195fdf1ddf9f9957dffbf59f3bf5df9955dg14/b579f1d55df5b55df3g12/957ff1d5ddf5dfddf5",
  "b559f5fffffff7fff79999fdff19ffff19ff9139f5911ffff3fbf7ffffffb11df5ffffff911df7bbbbffff",
  "ffff913ff5d55df5fffffff73bff911ffdb3fff3bbbffb73fff3ffffffb3bff333bffffbbffbffffff33bf",
  "f37ffff733bff7g12/33fff377fff7ffbff7bfbffbb3bfffd5fdf59f9ff91159f11f39f39999ff111dff73",
  "bbf3ffffffb9b9f9555df591fdfbbbbbfbfffffff11ff1d55df53fbbf7b519f1b3fff3d5fff5ffffff151b",
  "f11f1bf3911bf1111g15/311bf1555ff5191ff3fbbbfbffffff111ff1575ff51fbbf9bd1ff1999ff991f9f",
  "ffbbfffb319ff9ff9ff91ffffd51dfffbbbffffffffb119fff77fffd55dffbbbbffffffff91ffffd5ddff9",
  "fbbffb519ffb33fff91fbg14/9f9bfb919ff1159fff73fbf3ffffffb1dbff55ffff159ff3bbbbfbffffff1",
  "19ff15ddff51f9bf1f5dff7919ff191f9f19999f9fbbbfb9f19f39159ff911dfff7fff7fffffff55dffd55",
  "df5991df3bbbbfbffffff991ff1d55df5dfddf5bf19f5911ff9ffffff9d9ff9115ff11f1ff3f11ff1111ff",
  "f73bff3g12/555ff5111ff7g18/d55ff51f9ff3b51ff191fff1b1f9ffb99dfb3119f9ffffffb119fb319df",
  "f77bbffffffffb91dfdf55dfdb99dfbg12/319fff755dfd3f99f9b79bf9b91ff995f9f19d99fbffffff1f1",
  "bf3bd59f19d9dfffffbfbffffff35f9f5555df5151ff7g12/551ff1dd5df53ffbfbb519f9971ff3d5fdf5d",
  "dfdfd55fdffdffdffd5fdff55ffff7ffff7ffffff75fdff55fdf5f5fdf7g12/55fff555fdf55ffdf5f5fff",
  "7d5fff5d7fdf5ffffff555df55f5dffd55df7755dfffffff7g12/55fdff557df7g12/555ff5555df55fddf",
  "5f55ff5dd5ff5d1f9f1f999f95119f15f19f3d119f9511dff73bbf3fffffff119ff575dfff11df3ffbbfbf",
  "fffff511ff1ffffff5f99f5f719f1ffffff99f9ff9999fffdddff9f99ffddddff999dfffbbfffffffffb99",
  "9ffffffff999dffbfbbffffffff9fffffddfdff9f9dffbfd9ff99dfffd7fdf5fdfdfd91f9f19ff9fbf1f9f",
  "191fffffbfbf3ffffffb1fff1d5fff591g16/b1fff9d5fdf59ff9f1b5f9fff9fff1bffbf3df99f95f99f11",
  "f19fb9f19f11ffdff7fbbf3ffffff3f19f15fddff9f9dffbfbbfbffffff1f1ff95f5df51f99f1bf1ff19f3",
  "ff1b3fbf3ffffff333bf33f3bf3ffffff3f3fffffbbffffffff33bbf3ffffff333ff3g12/333ff3f7fff73",
  "ffbf3b7bbf3b33g111/"]

/-- Packed bitset 1 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask1 : Nat := sunMask% [
  "g23/bf7g27/7fffffffffdfffffffbg23/3fffffff7fff1bffffbg17/bg36/bg17/bg34/7g14/9ffff3b9f",
  "fd5g17/7fff7g12/bbfbffffffffbg24/9fffdbffff3g18/b3bffbf7g16/77fff7ffffffb3g16/3g10/7ff",
  "bff7fffffff3fffffffff7g18/dfdg29/ddfdg35/7g11/7g18/3ffffbd3dbf9d5g23/dfffd1d9ffffbbbfb",
  "ffffff939fff7ffff73ffff9fffffff9fffffffbg26/ddddfffffbg20/dfddg14/dg11/dg12/bg130/9f9f",
  "ffffdfffdfdg27/9fdg15/bf9ffffffff7ffdff5g11/bg25/3bfffdg24/dffff31bg27/5g17/bbfbg20/b3",
  "b9fbf7ffff7g18/dddfdb99g15/7fdfff7fffffbffff9fffffff9ffffbffbf7g12/1fdffbffdbf9dfdg20/",
  "7ffffffff9g17/bfffffffff7ffffbg11/3g135/dffffddg23/dg22/dg12/dg15/bfff3g33/bg16/dffff7",
  "ffffffbffbfffffff3bg14/7g13/bg16/9f9fffdfffffdg29/9f9fffbfbfffffffff9g11/9f9g10/bg115/",
  "bf3g23/bffffff7g11/7ffff7g14/bfffffffff7g28/bg18/7g41/77g16/3bbfffffffff7g12/3g112/"]

/-- Packed bitset 2 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask2 : Nat := sunMask% [
  "g95/3g17/bg17/bg36/bg17/bg34/7g19/3b9ffdg47/bg34/bg19/3bffbg30/b7g16/bg13/bg20/7g18/dg",
  "32/dfdg186/dfddg26/dfdg27/dg143/bfbg57/bg10/7g43/3bfffdg29/b1bg27/dg18/bfbg20/b3bbfbg2",
  "9/db9bg27/bffff9g17/7g12/3fdffbfffbfbg32/9g27/7g238/3g50/dffff7g33/7g32/9g39/bf9g15/bg",
  "11/bf9g126/bg25/bg96/7g59/bg11/7g125/"]

/-- Packed bitset 3 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask3 : Nat := sunMask% [
  "g103/7fff5bffffbg17/bg36/bg17/bg34/7g19/7fdg50/bg28/dfffffbg19/7g34/b7g16/bg24/7g28/dg",
  "32/dg68/3ffffbd7fffdg31/dg16/9fffff7ffff73g12/dg43/bg20/dg29/dg293/3dg28/5g18/bg34/7g2",
  "0/dfdbbg22/7fffffbg22/7g12/5g71/7g16/7g221/7g55/7g106/bg29/bg128/bf3g30/7g89/7g41/77g2",
  "8/7g125/"]

/-- Packed bitset 4 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask4 : Nat := sunMask% [
  "g25/7g69/bfffffff7fff1bg77/bg34/7g19/3f9ffdg47/bg28/dbg24/3fffbg31/7g16/3g10/7g13/3fff",
  "ffffff7g18/dg32/dg68/3ffffff3fbg50/b7ffff7ffff73g12/bg35/dfdg69/bg281/1g28/7g18/bg23/7",
  "g31/dfdf9g33/bfffffffdfffffffff7g12/7ffffffffbfbg60/7ffffbg11/3g217/bfff7g55/7g17/3g46",
  "/9g11/dg59/bg128/bf7g30/7g41/7g47/7g59/3g11/7g125/"]

/-- Packed bitset 5 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask5 : Nat := sunMask% [
  "g71/bg23/3g12/bg77/bg34/7g19/3f9ffddg37/bffffffffbg34/7g19/bg35/3g27/7fffff7g17/7g18/d",
  "g32/dfdg186/ddfdg56/dg258/3g35/1g47/bfbg23/bfbg29/df9g33/9g12/bffbf7g21/bf9g60/7ffffbg",
  "147/dfffffdg23/dg51/bfff7g55/7fffffffffbg23/7g42/dg35/bg11/9g11/9g128/bg25/bg48/7g107/",
  "3g11/7g125/"]

/-- Packed bitset 6 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask6 : Nat := sunMask% [
  "g25/7fdfdg11/3g11/5fffffff5fdg39/5fff1bffffbffffffbffffffffbfbg25/7g10/b7g16/bg30/7fff",
  "7fffffffffbfffffffff7fdf5fffffffffbf7fffffff7fdf5ffffff9bg16/bg24/3fffdf3fffbffffff7g1",
  "2/7g22/b3fffbffffffb7g16/3g24/3fffffffff7ffffff3ffbff9fffffdg14/bffffffffbffdfdfffdf79",
  "ffdg25/7bg16/7g17/71ffbf7d7fff5g18/b9fffdf5fff519g16/9g11/9ffbfffffffff9fffdf1g13/bfff",
  "ffffff7g13/bfffffffff1fdfff7fffff7g31/bfffffffff3g22/9g10/dffffff7g11/b5fffff5ffff15g1",
  "6/1dg10/9g12/5fff3g120/7fffff9g36/dffff1dg28/9g12/dfffff3g10/7ffffbfffffff7g10/7ffbg11",
  "/dfff7fdfdbbfdg14/3bffff7fffffbg17/dffdf5g12/5ffff7fffff7g11/bffffff3ffdf5g53/3g109/7f",
  "dffffffff7fffff5fffffd7fdg32/75g16/7dg13/dfffffffffdfffff7fdg47/dfff7fdfff7fdg26/dg17/",
  "9g17/9fffffdg23/bg11/9g29/9g22/dffffffbffff7dg29/bffff3fffffd9g17/bg11/dg16/3fffff3g11",
  "/bfffbfbg17/3g11/3g35/7g17/3g216/"]

/-- Packed bitset 7 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask7 : Nat := sunMask% [
  "g25/7g15/bg19/dfdg39/5ffffbffffbffffffbg10/bg54/bg30/7fff7g19/7fdf7g48/bg24/bfffffffff",
  "bg19/7g34/b7g16/bg24/3g28/dg32/dff9ffdg62/3fffffd7fff5g31/9g16/9g11/bffbfffffffff9g43/",
  "bg63/bg22/9g17/7g23/1g17/9g11/9g180/dffff3dg28/dg18/3g34/7g22/dbbg16/bfffff7fffffbg22/",
  "7g12/5g10/7g11/bg339/dfff7g106/bg29/bg29/bfffffdg41/bg17/bg11/dg22/3g11/bfffffbg17/3g2",
  "82/"]

/-- Packed bitset 8 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask8 : Nat := sunMask% [
  "g25/7g15/3g11/dfffffffdg41/5ffffbffffbffffffbg48/7g16/bg30/7fff7fffffffffbfffffffff7g1",
  "3/bg20/bbg16/bg24/3fffffffffbg42/bffffbffffffbg17/bg41/bffbg23/bffffffffbg11/bg65/3fff",
  "fff7fff5g18/b9fffdf7fff7fbg16/9g11/9g12/9fffffbg37/bfffffffff9g76/9g17/7g23/3g17/9g11/",
  "bg180/dffff3dg82/7g22/dbg17/bfffff7fffffbg35/5g10/7g11/bg175/7g23/7g143/7g46/bg59/bg29",
  "/bg29/bfffffdg34/bffffffbg17/bg11/dg22/3g11/bg23/3g47/7g234/"]

/-- Packed bitset 9 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask9 : Nat := sunMask% [
  "g25/7fffdg11/3g11/5fffffffdg41/5ffffbg77/bg34/7g33/bf7g36/bg34/bffffff7g35/bffffbg24/b",
  "g41/3ffbffbg29/bg41/bg35/3fffffd7fff5g18/b9fffdfffffffbg16/9g11/bffbfffffffff9fffff3g2",
  "3/7g13/bfffffffff1fffff7g37/bg32/9g10/dffffff7g41/1g11/9g137/7fffffbg36/dfffffdg28/bg3",
  "4/bg41/dg30/bg35/5g10/7g11/bffffff3g179/7fffff5fffffdg36/dg16/7g24/dfffff7g53/7fffff7g",
  "64/9fffffdg65/9g29/bffff7dg29/bffff3g24/bg11/dg22/3g11/bg23/3g11/3g35/7g234/"]

/-- Packed bitset 10 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask10 : Nat := sunMask% [
  "g25/7fdfdg11/3g11/7fffffffffdg39/7fff1bg20/bg56/bg30/7fff7g19/7fdg21/7fff7fffffffbg16/",
  "bg24/bfffdfffffbg19/7g22/b3fffbfffffff7g16/3g24/3g28/dg32/dg49/7g17/73ffbffd7fff5g18/b",
  "bg11/dg16/9g11/bffbfffffffff9g43/bg53/bg32/9g10/dffffff7g18/dfffff5g28/9g12/5fff3g126/",
  "bg36/dfffffdg41/dfffff3g23/7g10/7g20/dfdfbg16/7fffff7fffffbg22/7g12/5g10/7g11/bg65/3g2",
  "17/7g59/7g64/9fffffdg65/9g29/bfffffdg29/bffff3g24/bg11/dg22/3g11/bg23/3g11/7g53/3g216/"]

/-- Packed bitset 11 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask11 : Nat := sunMask% [
  "g25/3fdf1ffffff7bfff3ffffff7ffff57ffffffbfdg26/bffffbfffdfd93fff1bfffffdffbffdg41/dg23",
  "/9g17/bffbg13/79df9fdfffdffffffffd9f9fffffffffbfbf7fffffffdfff5fffffff9g16/9bfffffffff",
  "7g12/99fffdb3ffffbbfffbg13/3fff3fffffffbg10/b3fff37ffff7f3g16/3fffff77fff7ffffffbffffb",
  "b3g10/bffffb1ff9f9ffffffd9g22/b9fff9fffff7g19/bfffff7fff7bffbffbff9f3b3fff3f7fff7fffff",
  "ff7fff5ffffffd3fbf5g18/31fff5ddfffdfdg16/17ffff77fff7bffbfdbfffff9bfffff7fffffbfffffbg",
  "11/1g13/bfffffffff1g29/3g13/bfffff9ffffffffb3g22/d1fff1ffffff7g17/5dfffff5g16/13g10/9f",
  "fbf9fffff791fff3g120/3bfff1g18/7bfff3g12/7dfffdfdg27/7bffffbfffffdfffffff3fffffbfffbfb",
  "f9fdfffffff7g13/bfffffffffbfffdfffdfdfbfdg21/7g15/9fbfff9b7fff7g19/df9f1g11/bffffffb5f",
  "ff5ddfdf5f5g17/7g10/bffbfbfffbfbb7fff3g113/7ffffff5ffdfdffffffdffdf7g33/dg14/5g14/dfdf",
  "ffff5dffff5fffff7fffff9g12/dffff9g24/7g23/7g11/dffffffffdfffffffffbffff99fdfffffdfffff",
  "fffddfdg33/9fdg26/9ffdffbff9ff99fffff7fff7fdfdfd9ffbf9fffffff1f9f1fffffffbfff3ffffffb1",
  "fff1fdfff7g18/b3g10/dffdfdbg11/bffff7dffbf95ffbf1ffffffdffbffffffff7ffbf3ffffff3ffff1d",
  "g23/1g11/9ffbfffffff99ffff1bg11/bffbg32/bg29/3g14/bffbffbg116/"]

/-- Packed bitset 12 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask12 : Nat := sunMask% [
  "g25/7fff5g11/3g11/7fffffffffdg31/bfffffff7fff1bg77/9g34/7g19/bfbg25/7fffffffbg16/bg24/",
  "bffffbbg23/3fffbg18/b3fff3fffffff3g16/bg10/7g13/3g16/dffdfdffffffdg78/7g21/7fffffff3fb",
  "f7g19/bg43/bfffffffffbg43/bg53/bg50/7g18/dfffff5g28/bffffbfffffff5fff3g120/7g42/dfffff",
  "dg47/bg15/dfffffff7g31/dfdfbg51/7g21/bf3g11/bffffffbffff7g41/bg11/3g120/5ffdg11/dg50/7",
  "g34/7g72/7g53/dg65/bg29/bffffbg23/7ffffffbffff3g54/bffff7ffffffdffff9ffffffdg11/7ffff3",
  "ffffff7ffff7g24/1g28/1g216/"]

/-- Packed bitset 13 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask13 : Nat := sunMask% [
  "g29/dg11/3g11/5fffffffffdg26/bffffffffdffffffffbg77/bg34/7fffffffffdffffffffdffbg11/bf",
  "7g11/7g24/9g29/bg28/3g18/bffff3fffff7g18/bg10/7g30/1ff9f9ffffffdbg22/bbfff9fffff7g29/7",
  "bffbfffffdf7f3g29/3fbf7g18/bbg40/bffbfffffffffbfffff7g23/3g13/bfffffffff1g43/bg14/bg24",
  "/bfff9ffffff7g18/dfffff5g16/3bg10/9ffbfffffffff1g124/7g42/dfffffdg28/bg32/bfdg21/bg13/",
  "dfffdfdfffdg37/dg33/bf3g11/bffffffbffffdg174/5g11/dg53/7g14/dg104/dffffffffdg32/dg65/9",
  "g29/dffffdg11/5g11/bffffffbffff3g24/bg11/dg22/7g11/9g23/3g11/1g270/"]

/-- Packed bitset 14 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask14 : Nat := sunMask% [
  "g29/9g11/bg21/dg35/dfd9ffffdg113/7bg71/bg10/7g12/bg11/bg41/bg29/bfffff7g11/bfffffbg228",
  "/bfffffbg25/bfffffffff9g49/bg32/d5fff7g24/ddfffff7g16/7g23/ddg124/3bfff3g71/7g29/bfffb",
  "g23/bg13/dfffdg43/bfffffdg25/dfff1g11/bffffffb5fffdddfdfff7g40/b7fff7g113/7ffffff5ffff",
  "dg11/7g48/7g22/ddffffdfffff7fffff9g17/9g48/7g20/dfffffffffbg13/dffffffffdg38/dg32/bffb",
  "ff9g10/7g19/3fff3g11/bffffffb3fffbg42/bg11/bffff7fffbfbfffffbg21/bffffffffbffffbg24/bg",
  "22/bbffff7g216/"]

/-- Packed bitset 15 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask15 : Nat := sunMask% [
  "g29/dg11/bg21/dg38/dffff9g113/7g19/bg35/bg16/bg23/bffffffbg23/7g11/bg10/b3g11/7g16/3g1",
  "7/bfffffb3g125/7g11/3g53/7g23/bg43/bg39/bg29/bg23/7fff7ffffff7g17/ddfffff7g17/3g22/dbg",
  "124/7bfff5g18/7bfff7g47/7g33/dg91/bbffff7g23/1g11/bffffffbg53/bffff3g120/7g65/7g34/7g2",
  "3/9g48/7g20/dfffffffffbg94/bfffffdg113/bffff7ffffff7ffff3g18/7ffbg38/3g23/bffff3g216/"]

/-- Packed bitset 16 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask16 : Nat := sunMask% [
  "g24/97ffffdffdg29/dffbffffbg18/bffff3ffffffd7fff1bg25/ddffdf5dg14/bf7fffff5dffbffdg14/",
  "9f7ffffffdg25/7g19/3fbg21/3g11/33ffffffbffffffffbf7ff7fffff7g12/bffffffbfff7g19/3bg10/",
  "bbg10/3fffbfffffff3bg16/3fff3fffff7fffff7fffffff3g28/dffdff7f7g22/d5dg22/5fffdg28/7g19",
  "/33bff7f7g15/3b3fffff7fff3f3ffffbbbffffffff373fff7ffff73fbfffffffffbbffffbffbg26/ddfdg",
  "32/bffbffffffffbbffffddfdffbg11/bbfffffbfbg20/d7ffff5ddfff7g23/1f9fffbfbbfbfffffff39ff",
  "ffdffff3fbff3ffffff99fffbg133/31fff7d5fff7bbg16/d5ffd331g22/dfff57ffff7g13/bfbg22/b9g2",
  "7/dfdfdfb9g17/dffffdg17/95fffbffbf7g20/5bffffdffffffbffffffff3g11/3f1g27/3ffffbfffffff",
  "f5ff3g30/7fffff7g17/dffffdg18/5fffff5ffffd7g47/7g29/7g17/7fffff7fffff7g18/bfff7g18/db1",
  "dg28/5ffff3ffffffbffbffffff731ff9ffffff7fbff7g13/bg22/dfdfffddfffffbbfffffffffbbbg11/b",
  "fffbfbfffffffffdg11/bg12/ddg111/bffbf7g18/9f1fff5ffdff7fbfffffffff7f7fffdfdfff9f9dffbf",
  "bffbffffff1f1ff9ffffff3g11/9ffff1g30/7g29/3f3g15/3f3ff3fffff77ffff3ffffffbf7g111/"]

/-- Packed bitset 17 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask17 : Nat := sunMask% [
  "g25/7g37/dfffffffbg23/3g12/bg77/bg34/7g19/3fbg21/7g19/bffffffffbffff7g29/7g43/7g11/3g1",
  "7/3fff3fffff7fffff7g36/dg32/dg158/bffbg26/dffdg44/bg11/bg258/3fffffdg27/df3g27/7fffff7",
  "g13/bfbg23/bg31/dfbg46/bffbf7g21/bg62/7ffffbg198/7g11/7g18/bfff7g19/bg35/7fffffffffbg2",
  "3/7g42/ddg34/bg11/dg11/bg128/bg20/dfffffdg47/5g107/3g11/7g125/"]

/-- Packed bitset 18 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask18 : Nat := sunMask% [
  "g25/7g37/dg31/bfffffff7fff1bg26/dffdffdg23/dfffffdg14/9g34/7g19/bfbg50/bg54/3g23/7g11/",
  "3g27/7g13/3g28/dg30/dfdg75/3fbg51/7fffffffff7g13/bg35/dfdg321/dg23/dfffdf3g27/7g19/bg5",
  "3/dfffdfbg41/9ffffbffff7g21/bg67/bg11/3g186/7g30/bfff7g19/bg35/7g17/3g29/bg28/dg59/bg1",
  "30/7g18/dfffffdfffff7g11/7g29/5g28/9g78/3g137/"]

/-- Packed bitset 19 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask19 : Nat := sunMask% [
  "g30/dffdg29/dffbffffbg30/dffff9g113/7g72/bg23/bg30/7g23/7g11/7g17/7g23/7g34/7g24/dfdg7",
  "5/7fbg41/bfffffffff7g166/5fffff7g65/dffffbg271/dg52/bffff7g21/bg20/3g58/3g30/7fffff7g2",
  "2/dg18/5g59/7g47/7g34/7g21/dg43/bffffff7g60/dg34/bg11/dg137/bffff7g18/bg11/7g29/bffffb",
  "ffffff1g23/9ffff1g30/7g47/3g137/"]

/-- Packed bitset 20 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask20 : Nat := sunMask% [
  "g296/7ff7g73/7g11/7bg16/7g58/7f7g22/dfdg22/7g135/bffbg26/dg35/bg11/bfffffddg25/bg26/5f",
  "dg27/1f9fffbfbg11/9g224/5g21/bg23/bg57/dg22/bffbf7g21/bg32/3g77/7g28/dg18/5fffff5ffffd",
  "g48/7g29/7g17/7g34/7g50/dg11/bg11/1g58/dg30/bfffffbfffffffffdg142/7g72/5f1g57/7g29/3f3",
  "g15/3f3ff7g132/"]

/-- Packed bitset 21 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask21 : Nat := sunMask% [
  "fffffff3ffbb19f3b10fffff42f2a04ef4e522f6f21df1bf01f3a0f1f1b928f8a1fff6a31ff1bf2af3af35",
  "f5b188ffaf33f9b9f1f3bf00ffa191f3b36cf6f40fffafc8faa828f2a026f2f255f3f544f7f4ffffff20fb",
  "a1fff6b71ff3ff08f3af35f7b189faafb3fbb110f3ef0fff858ff1840ff0841fffff4ff2cf1ff1952ff2f6",
  "1fffd54ff5c4fff19d2ff8cdfff3b71ffd9f0ff1cf2ff4a4fff88f3ffd954ff2ff2fff81affae2g15/3802",
  "ff0802ff3ff3ff195aff180fff9f36ffcc5fff2eb3ff19faff3ff3ff6a0fffcff3ff991bff29f00ffc180f",
  "f820cf0800fff8f50ff844cf5cc62f2f215f39500f180f3f3b330f881fff2a35ff19f18f19f24f5a0aafaa",
  "f31f99322f2af00ff85c0f084ffffff2fff9ff2f284ffffff22f2fef5f19588f99cf1f1952afaa7fff2a71",
  "ff19f4cf5cf64f4e48ff88f31ff9580f28ff1ffa1f3f2a2ffffa0ffffeff1fba0f9f1a0fbfafefffffff1f",
  "1b2f1ffb1f5f8fffffabbg13/5fcf8fffaaff1f9b1fff3af8fff8382f0880af8860fff8f53f2800af08833",
  "f3f317f1970ef980f3f19122f9f1fffaab9ffb9f0af5af2ff4a08af88f33f9b102f28g109/b9ffd3ffffff",
  "08f2f28fff8fcffa8af8f28fffffff9dfb9ffffffff9fbff2cff87fff3a35ff7dfffffff2cf6b298fa8f7d",
  "ffdfffffff8fff818ffff08fff84cfffcfeff2a2fff2aaaff2ffbff7bffff5c4fff1d1aff881ffffff9ff1",
  "ff8ff18faff4af8ffb8fbff9f18ff28fffffff88fffb88fdf10fffff68f3f108f1f12af3f3ffffff19f1f1",
  "f9f1f138f9f1fffbfb5ff9fff8f9ffeff5f5f8f9ffffffff2af3g111/2ff9180f0914df6d50fff9f40ff91",
  "2af2b3ffffff15f39d00f191f3f3bf20fa91fff2b35fffff09f1ff24f4b1c8f89f31f99388fa9f54ffcfc4",
  "ffcc5dffd54fffdf44f6c4eefeee66fff6f5f7d544f5c4f5f5d5f5fcc5fff6e77ff7ff6ef7eg13/75fdd5f",
  "4f7cg110/3ff81f0fc8008f2840fff8f40f28008f080fafafa15f19700ff82f1f39364fcc5fff7f73ff3bf",
  "08f18ffff4a088f8ff77ffd7fffffff0ff83f0f0b1f8f888ffff8ff0f680faf088f2f2f3f5f19ff0f180f1",
  "f19ff4fcc5fff2a3fff19ff8f18ff4f4a0fffffff1ffd1f0f28g217/"]

/-- Packed bitset 22 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask22 : Nat := sunMask% [
  "g17/1ffffffd7g10/bffff3dfffffdffff5ffffffb9ffbg25/b9ffbffffffff1ffbfbfffbbf7ffff7ffff7",
  "bfffbg25/77g10/77g16/3ffbbf7fffffbffbbff7fbb7g18/1ffbffffffffdg11/7ffbf75ffffdg12/3g17",
  "/3ffbg14/bfffff5g10/dg42/bfffb9g24/bg17/bfffb9bfffbffffffff7ffff3fffffbg20/bffffffffbb",
  "ffbfffffffbbffbg14/bfbbfffffffbbfbbfbffbbfb3ffbffffffff7fff7ffffff7ffffff7fff5g13/5fff",
  "5ddfffdf5fff5g18/dg11/dffffff5ffffddfffff9ffb9f7fffffffff9fffffff5g13/bfffffffff1ffbbf",
  "7fffff5g35/1ffbdffffff9fff9bdfffdd1fffdf1fff9fdffffdffffff3ffff3dfffdf1fff9ffffff73g17",
  "/1fffbfffffff9fff9fffffff1fff9g121/1ffbff9fff9fdg17/ddffdffffffffdffff3dff9g25/9ffbdg1",
  "7/9g11/ddg35/dffffddbg17/bffb9fffffffbfffdffffffdg18/dffff55g10/7g11/bffffff1dffffffff",
  "f7bdg17/dfbg20/3g117/dff7ffff5fffdf5fffdfd5g16/55g16/75ffdg13/7g12/dffdff5ffdfddg10/dg",
  "36/7ffffdg10/5f7g35/7fff5g118/99ffffd59fffd5dfffdg18/bdfffdfbffff3ffffdg19/bfff9ffffff",
  "fdg18/bffbbfffff5fffff9ffffbffdfff5g11/3f7fffff3fff1fdfffffdg17/9fbbffffff7fffffffbfff",
  "ff3g220/"]

/-- Packed bitset 23 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask23 : Nat := sunMask% [
  "g25/7g15/3dg10/dffffffbdg28/bg12/5ffffbffffbg54/77g16/bg71/dg17/bg17/bg34/dg42/bffff9g",
  "24/bg155/7g10/5g19/dfffdg24/dg11/dg12/dfffff9g47/9g11/dg64/9g17/7fffffdg16/73g17/9g11/",
  "9g143/9g23/ddg11/dffff3dg99/dfffffdg18/bg11/bg35/5g10/7g18/bg185/7ffffff7g16/77g107/7g",
  "15/df7g159/dg12/dg22/bdg10/bg24/bg11/dg18/bfffbg35/3f7fffffbfffbg25/bfffffffff7g13/3g2",
  "20/"]

/-- Packed bitset 24 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask24 : Nat := sunMask% [
  "g24/dg11/bffffbdg18/9ffbg25/bfffbg13/bfffbg17/bg25/77g11/7g16/bg11/bfffbg49/7fffff5g35",
  "/bg23/5g58/dg24/bg22/dffffbg127/7g10/7g13/7fff7g161/dffffff9g21/bfdg11/3fffffdfffff7ff",
  "fdffffff7g18/bfffbfffffff9fff9fffffff5fff9g151/ddg68/dg53/ddg22/dg11/dffffffdg54/7g10/",
  "7g42/7g117/dg13/7fffffdg17/55g20/dg26/dffdffdffdfdg48/7g17/7g195/bdg10/7g24/bg11/dg18/",
  "bffbg17/bg18/3f7fffff7fff7g25/bffbffffff7g13/3g220/"]

/-- Packed bitset 25 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask25 : Nat := sunMask% [
  "g17/9g23/3dg18/9ffbg26/dg11/1ffbfbfffbg17/bg38/7g16/3fffbg18/7g30/dg17/5g35/3g23/dg10/",
  "dg72/bg22/dffffbg218/9g15/9g43/5g35/5fffdffffff9fff9g11/df7fffbfdg11/7g22/7g18/1fffbff",
  "fffffdfffdfffffff5fff9g151/ddg17/dffdg25/dg21/dg11/ddg40/ddg22/dg11/dffffffdg35/7g29/7",
  "g42/7g117/dg13/7fffffdg17/55g17/7ffdg13/7g12/dffdff5ffdfdg48/7g15/7f7g35/7fff7g119/dg3",
  "6/dg35/bg11/dg18/bg15/9ffffbg18/3f7g11/dfffffdg17/9ffbffffff7g13/3g220/"]

/-- Packed bitset 26 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask26 : Nat := sunMask% [
  "g25/7g15/3dg10/5fffffffdg28/bg12/5ffffbg11/7g35/7g29/3fffff7g47/dg11/7ffbff5g35/3g23/d",
  "g10/dg42/bffff9g24/bg22/dg18/bfffffbg20/bffffffffbbg11/bg17/bg10/bffbfffffffff3g22/7ff",
  "ffff7fff7g13/7fff7g49/7g11/9fff9g11/9fffffff7g13/bfffffffff1fffbf7fffff5g39/dffffff9g1",
  "7/bfffffdffffdffffff7ffff3ffffffbg10/7g18/1g11/9g11/dg125/1fffffbg23/ddg11/dfffffdg28/",
  "9g34/dg35/dfffffdg30/bg10/dg24/7g10/7g11/bffffff3g179/5fffff7fffffd7g16/55g17/5g16/7g1",
  "8/5ffffddg47/7g17/7g35/7fff5g119/dffffff9ffff5g23/bdfffffbffff3g24/bg11/dg18/bfffbg11/",
  "9g23/3f7fffff3fff1fdfffffdg17/9fffffffff7g13/3g220/"]

/-- Packed bitset 27 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask27 : Nat := sunMask% [
  "g36/bg22/df9ffb3g12/abffbff5ffb1dg21/ag31/2ffff3g19/7fff7g12/afffafffffbfeffffff7ffbb3",
  "7ffffeg23/dg11/6fffff5g35/8g17/3fffff7fffffefffffefffeeg66/efffffffffefffffff3fffb9bff",
  "fbg228/eg29/eg47/eg11/dffffff8fffffdfffdg13/dg11/3fffff5g16/7f3fff7g12/abffbf6fffafcff",
  "fdfffffff13ff9g110/9g22/dg17/ddg40/edffffddg20/dg53/dg23/dfefffffffffdg74/bg17/bffffeg",
  "17/3bg113/bffbg19/dg17/55g20/dg13/efffffffffbg11/df9bffffffffefefffeeg29/7f7g15/7f7fff",
  "7g12/efffeg14/7fffff7g123/4g17/7g12/dg22/7g12/8g11/cg18/bffbffffff5g29/3fdg14/dff5fff7",
  "g13/bffbff5ffb1fffffff9ffdff1ffdg217/"]

/-- Packed bitset 28 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask28 : Nat := sunMask% [
  "g36/bg24/bffbg20/7fff7g22/bg56/7g16/bg21/bg43/7fffff7g35/bg17/bg107/bfffbbg330/bg35/3f",
  "ffff7g35/bfffbg134/bg275/bg17/bg140/bg37/77g105/7f7g17/7g232/bg30/bffbg36/3g37/bffbff7",
  "fff7fffffffbg226/"]

/-- Packed bitset 29 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask29 : Nat := sunMask% [
  "g61/bffbbg19/7ffbg23/ag85/efffffffffbff7g40/7fffff7g53/bg21/eeg84/bfffbbffffbg325/bg35",
  "/3fffff7g41/efffag17/bg386/bg22/eg135/bg37/77g44/bg23/eg38/7g17/7g41/7g123/eg78/eg18/b",
  "g39/bg43/7ffbffffffffbfffff3g220/"]

/-- Packed bitset 30 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask30 : Nat := sunMask% [
  "g61/bffbg13/effffff7g26/ag31/2ffffbg36/efffefffffffefffffffffbbg42/6g41/eg17/bg21/eg77",
  "/efffffffbfffbbffffbg325/ag60/3g16/efffffefffefeg12/7ffbg386/bg22/eg132/bffbg38/7g34/e",
  "g33/efefffeeg49/7g35/7g129/eg66/eg11/eg18/bg39/bg19/7g23/7g11/bfffff7g220/"]

/-- Packed bitset 31 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask31 : Nat := sunMask% [
  "g36/bg24/bffbg20/7g26/bg73/bfffbg17/bf37g46/7g35/bg17/bg107/bfffbbbfffbg325/bg41/7g35/",
  "bfffbg19/3fffbg386/bg17/bg22/7g114/bffbg37/77g58/bbg47/7g17/7g35/7g196/bg30/bg39/bg43/",
  "7g11/bfffff3g220/"]

/-- Packed bitset 32 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask32 : Nat := sunMask% [
  "g13/bg22/b3fffabfffffb3fffefffffbfbffffffffefffffffabffeff7g11/3fffbf7ffffabffeg31/27f",
  "ffaffffff67fffeg24/afffef7fffffeffffffbfffb37ffffffffeg37/bfffffeg29/afffef7fffeffffff",
  "fbg15/efefffeg31/bfffffbg10/bg10/efffffffefffff7fffefffffffbffffbbfffffefffefeffffefff",
  "feeg18/6ffffeffffff6ffffeg16/eg13/6fffffeg126/bg47/7fffffbg15/bg13/7g15/bffffffeg15/ee",
  "g41/bf3fffffffffbffffffefffefefffefeg12/7g112/bg16/eg53/bg24/7g11/efffeg73/efffeg31/ef",
  "fffffbg23/bg10/bbfffffbfffffbg22/eg132/bg22/7g18/7ffff23g28/efffff67g16/bfffffffffefef",
  "fffeg12/7g18/7g17/7ffffffffefffffffefffeg14/7g129/eg12/7g12/bffffb7ffff2bfffefffffff7g",
  "16/ag11/eg18/bg11/bg23/7g11/3fffefbfffff7ffffffffebg10/eff7ffeffffffff3fffbf7g220/"]

/-- Packed bitset 33 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask33 : Nat := sunMask% [
  "g13/bg23/3fffabg18/bg23/7g26/eg31/27g40/eg11/eg11/37g46/bg35/eg17/bg17/efffeg31/bg35/e",
  "fffffffffefffffffbffffbbg222/bg106/eg60/3g16/efffffffffeg14/7g129/eg168/eg90/bg155/bg2",
  "2/7g18/7g34/efffffeg17/bfffffffffefeffffeg31/7g17/7g16/efffeg14/7g129/eg30/b7g34/eg11/",
  "eg18/bg11/bg23/7g23/7g23/7g11/3fffff7g220/"]

/-- Packed bitset 34 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask34 : Nat := sunMask% [
  "g112/eg31/37fffag55/bg106/bg21/eg437/eeg85/7g129/eg235/bg179/bg110/effffffeg85/7g129/e",
  "g97/bg35/7g47/7g11/3fffff7g220/"]

/-- Packed bitset 35 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask35 : Nat := sunMask% [
  "g109/bffeg92/bg14/eg91/bg15/efffffeg31/bg76/eg415/7g112/bg16/eg211/bg41/bg272/effffffe",
  "g12/7g72/7g129/eg12/7g17/bg78/bg41/bg41/3fffff7g220/"]

/-- Packed bitset 36 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask36 : Nat := sunMask% [
  "g70/eg37/bg36/7fffag36/bg18/bfffff7g82/bg17/bg21/eg31/bfffffbg21/eg25/bg22/eg36/7g216/",
  "7g161/7g112/bg16/eg78/7g167/bbfffffbg208/bg70/eg12/7g45/eg26/7g129/eg30/bfffffbg72/bg2",
  "3/7g11/3fffffbg41/3fffff7g220/"]

/-- Packed bitset 37 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask37 : Nat := sunMask% [
  "g13/9fff93ffffff3fff1ffffff77fff33df9ff55fff7fffffff9fdg32/77fdfdf1fbff9fffffdffbff7ff",
  "fff3fffffdg14/bff7ffbff5g29/1ffbff7g11/bffbff1ffbfffffffd9ff9ffffffff3fffff5g14/bf73ff",
  "ff75ffff5g15/bffffffff1ff9ff7ffff7ffffff3ffff7dffbffbfffd9bffffbg30/3fffd5bfffd1fffff3",
  "ffffdg13/bfffff7ffff7ffffffbfffd9bfffdfffffffb9ffdb1ff9d9bfffff59g10/77fbf3f5fbdf99ffd",
  "9fffffff9fddffffbfffffffff9f9dff7fff7fffffffff9d333fbg111/dfff9fffbfbfffff9fffffff1fff",
  "3fffffffffbfffffffff1fff3fbfff3g39/9f1fffbff9fffdb9bfbd9ffffff3fffff53fff1g12/3ffbf7ff",
  "fffffbfbd1f3g16/1g11/dfffdfffffff13ffdg121/19fbf3bfffffffffdg13/bdfbdffffffff9fbfffdff",
  "dg19/7ffff7dfffff7dffdfffffffbfffdfbffffbbfffddg21/bffbg10/dfff9d9fffddg13/bff9dg11/df",
  "bff9f9bffbdg26/9fff1g11/bffffff99fff1f9fff1f9fffffffbfffffffffdf9g11/dffffffffbbfbg111",
  "/bffd9fbf9df5dfffd3fffff51fff3g12/35ffddg13/3fffffffbffffffff19f9g11/ddf31f9d399fbffff",
  "ffdfdfffddg12/77ffddg13/7fff7fffffffffdd5f7fddg13/7g18/7fdf5g115/bffd9f9fdddddffdfffff",
  "ffd1ffd1g11/bb5f9ff91ffd3fdffd7g18/b9f9dfffffffdffdfff7ffdffffffff9fffbf9f9f9f9f9d9fff",
  "ffff1ffdffffffff7fbf3f5f9dff1ffd1f9f9dff5fdfffffbfffffffff9f9dff7fff7fffffff1ffd1f1fbd",
  "g217/"]

/-- Packed bitset 38 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask38 : Nat := sunMask% [
  "g17/9fffffff7fff5g11/3g19/dg41/5ffffbg11/7g35/7g29/3fffff7g47/dg14/bf7g36/1fffff7g17/d",
  "fffffbffffbg42/bffffbg24/bg23/bg17/bffffbg30/bbfffbfffffffbg17/bg22/b3g117/bg11/9fffff",
  "ff5g13/bfffffffff1fffbg47/dffffffbg23/dffffdg29/7f7g16/1g23/93g124/3g42/dfffffdffdg32/",
  "dffdg23/dg36/dffffddg22/dg11/dffffffdg35/7g11/bffffff9dfffffffff7fdg17/dg22/bg125/5g11",
  "/ddg52/7g15/dffdffdfddg65/7g35/7fff5g126/dg16/7g18/bffff3ffffdg19/bfffdfffffffdfffffff",
  "ffdffffffffbfffbg11/9fffffffdg15/3fffffff1fff1fdfffffdg17/9g21/7f1g220/"]

/-- Packed bitset 39 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask39 : Nat := sunMask% [
  "g17/bg11/5g11/3bdfffffffff7fffffff9g41/5ffffbg47/7g29/3fffff7g47/5g17/3g35/1fffff7g11/",
  "bfffffdg10/dg36/3fffffbffffbg24/bg17/bffffbbg46/7g59/7g115/dg27/7g19/1fff3g47/7ffffffd",
  "fffdfdfffdfffffff7fffffdffffdg12/7g18/7g16/5g11/dfffdfffffff57ffdg121/bg29/bg69/dg53/d",
  "g23/dg11/dg42/5g11/bffffffbg10/7g157/bg22/5g17/75ffdg14/7g16/7g21/df9dg47/7g15/7f7g35/",
  "7fff7g119/dfffffdg17/7g12/bfffffbffff3g24/bg11/dg18/bfffffffffdfffffbg23/3f7fffff3fff3",
  "fdfffffdg17/9fffffffff7fffffff9fff3f5g220/"]

/-- Packed bitset 40 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask40 : Nat := sunMask% [
  "g41/bbffbg59/bffbffffffffbg29/bffffffff7g29/3fffff7g14/bff3ffbg26/7g17/7g35/3fffff7g65",
  "/3fffffbg35/7g11/bfffffbg41/7g65/7g122/bfbg27/bfffffffff3g49/bfbg17/bg30/7g14/bfff3g16",
  "/7g23/77g124/bbg28/bffbg50/7g11/bg11/bg29/bg35/bg17/bffbg49/bffffffbbfffffbfffffbfffff",
  "ffbg35/bg152/7g26/bffffffff7g17/3ffbffbffbg26/7g18/7g17/7g16/7g18/7g119/bfffffbg34/b7f",
  "bffbbg59/bfffffbfbfffbg23/7fffff7fbfffbfffffbfbfff7fffffffbg27/3fffff7fbg218/"]

/-- Packed bitset 41 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask41 : Nat := sunMask% [
  "g17/bg11/9g11/bg21/dg35/dfdffffffbfffffdffbg29/bffffffff5g29/1fffff7g11/bffbg14/9g17/d",
  "g14/bffffffffdg29/1fffff7g17/dg11/bg41/bg29/bfffff7g11/bfffffbg11/b9ffdbfffffbg30/99g1",
  "1/dfddg14/9fffff7g13/ddfb7g123/bg17/bfffffffffbfffffffff1fffbg45/bf9g12/dffffbg12/dfff",
  "fbg31/7g16/5g23/d7g124/bbfffbg90/bfffffbffffbbg26/bg17/dddfffddg31/bffbfbg35/9g11/bfff",
  "fff99fffffdfffdfdg232/7dg19/ddfddg10/dffffdg17/dg28/dff7g37/dfdg115/bfffffdffddg17/9g1",
  "8/91fffbfdg22/b9g10/dfffffffffdffffffffbfffffbfbfffbg23/7g11/bg29/bg23/7g220/"]

/-- Packed bitset 42 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask42 : Nat := sunMask% [
  "49545cfffffffb627affffff2fff48ffffff6b626a89e9cf89cfce0dcf4c4f4f4f09f1cfffffff0b40f86f",
  "666f4ff44c094f590940f8g108/8f555c9fd9d9g12/0f4f4fffffffff6e6a4f454fcfcfdc0fc04c0f684f0",
  "f414fffffff0ff0f84f4ffd4fc44c8f40590f40e8f9d45f89c8cg15/cf4fffffff6bea6f01c14f01cf4f09",
  "d84fffcc4f4fc44fffffff4bc0ff5fd55f4ff44f89c8df81c06g217/45765ccfcac8f3626fffffff4fcf48",
  "ffffff67636affffff515f5d4fc2fcg18/4f46fccdcecd6ff66e4f425955c67885745c89c8c8f7666effff",
  "ff1f5f59g12/01414ffffffff9d15d0f4c4f01404fffffff0f40f84d4f4dffffff47445f11446c21d45dff",
  "fffff3627affffff2f4fd8ffffff63627a2141ff314f7c29d05c2f495ff140dfffffff2b6ffa754f5d6ff4",
  "5c216059ffffff23f67ebfeaeaf3e26affffffafefeg13/2fe36f23ef6fffffff6fee6fa3e36fffffff2bf",
  "2fe77f77f7ff77f23e27b2be26a01d45c89c8caf3666affffff4f4f6effffff63626a094f4f45ff4c09c04",
  "c0f484f07404fffffff0b40faf766ef5ff55d2362fb21f068g24/9f5ff9fffffff37ffbd5f5ff915ffd99d",
  "ffd9f5fff99dfffffffff9f59f9d555fddfd5fd9155f9ff51f9g108/0f5cfc8fc8cfff6e6affffffff4f4a",
  "ffffffff6a6a6f6f6f0f4ffcffffff2f484f0ff84fffffff0f48f8fffe7f5fdd5d0f48590f4868f1565e8b",
  "c8d8g12/2f4f58ffffff63626ff3636f115f5d09c94c0f48ff114f4fffffff0b40f8ef6f6fcfccfcf14059",
  "ffffff23767efffffff3626effffff0fffc8ffffff63626affffff014f4c29f44c0f4c4f11515fffffffab",
  "c8f84df44d4fe44d11535981406811555c99d9d8f3737fffffff1f4f58g12/33fbff114f5c3bffff1fc97f",
  "11415fffffff7f47fcddcdfd5fc5ff114159194178ffffff8be8cff37f7fffffffbf7f5fffffffe76e6ef3",
  "6d4f8befccabe84ccf684f83784fffffff8bf8fce7ec4dffffff8368dd83f8fcf15ffc99dff9f36ffaffff",
  "ff0ffff8ffffff636ffb016ffff14ffc09fffc0f4g15/0b4ff86f6fff4fcffcf1cffd236ffa03555f99c9c",
  "g15/4fcfffffff6f677f41414f014f4fabe77f0ff94ff36f6fffffff2b63fff7f54f5fd55f0141ff0149ff"]

/-- Packed bitset 43 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask43 : Nat := sunMask% [
  "cffcg11/bfbg10/e8g11/bbff9ffffffff9fffecffcfeffffdeg13/efeeefeffdefffdffd8fc8fdg108/cf",
  "fdfdfff9g14/0fff6fffffffff7ffbffffffcfefff1ff9fdff6c6fff6fefffffff0fffff6fefffffffffbf",
  "79f98fe8fcfffc5fffeeeg15/ef4g13/3ffd5f2fefef2ffccffffc4fffed4fffffff6feg12/dffbffddfbf",
  "fd7g217/e57e5dffeaeafb6f6fffffff4fff4afffffffffbfaffffff517fff4ffffdg18/dfdfffefefffef",
  "feee7f5ff9dfce7cc77efdffcff8ff6efeffffff5ffffbg12/73fbfffffffffbfbfdffdfffffdfffffffff",
  "4f4fffff6fffffffff777fffd7cefcf3fefffffffffbef7eg11/bg13/7fffff7ef7fffffffffef7fffeaff",
  "fffffffbeffff7ef7ffffefefbfbfbffffffabfefffffffffbfb7bffffffafefeg13/3ffb7ffbff7ffffff",
  "fffeeeffffbefffffff2fffff7fff7fffffff7g11/9fdf5dffdfdfff7f7g11/7fffffffff7bffbfdfdfdff",
  "f7fbffbg20/9f5fffff7fffffffffbf7bffbff97dg26/5ff9ffffffff7ffbffffff917fff99fffdfffffff",
  "fdfffffffffdf7ffff77fffffddfdffffffffd9fdg110/5ffdffcccfff6e6eg10/eag12/7f7f7fdf6g11/7",
  "e6ffff84fffffff5f4ffffffe7fffdffd7f5ddf9fc86cf5df5fffdff9g12/3fdf59g13/7ff7fffffff3dff",
  "ddffddffffdfdfffffff3g11/dfddfff5ddf9fffffff37f7fffffffff6f6fffffff0fffccffffff676efeg",
  "12/2bfeeeff6c4fff595ffffffffbcfff6ffe6fcfecef715bdd85cafcf9fdddf9f9d8ff7f7fffffff9f6fd",
  "9g12/b3fbff936f7g15/795fffffffffefffffefffdffdffb17fdg14/beafffbg10/bf7f7ffffffff7feff",
  "f7ff7fabefffabfaffff6e7fff7a7g15/eeffffffffb3fbffe7fbffff5ffdffdff9fffffaffffff1ffff9f",
  "fffff6fffff3f7fffffefff0ffffcff4g15/0f4fff6g10/cffdffdafeffeaf7ffffdcdg16/4fffffffff6f",
  "6ffff15fff036fffabfffffffdffff6fffffffff2beffff7ffffdfdfff315dffa7ebff"]

/-- Packed bitset 44 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask44 : Nat := sunMask% [
  "g15/bg13/9g11/bbff9ffffffffbg46/d9ffbg119/9g31/bffffffdg29/1g23/9ffbg44/3fffff3fffff3g",
  "23/7g17/bfffffbg232/bfbg15/bfffffffffbfbfffffff1g51/9g17/9g17/bg12/7bfbfffffffffbfbg20",
  "/5g17/77ffffdg126/bfbg26/bffbg50/7g50/bffffffdg10/bg41/bfffffbg31/9g11/bffffff91ffffbb",
  "g49/bg119/ddg18/bg12/7g26/bdfffffff5g17/7ffddf9ffbg13/9g17/9g24/3g15/dfffffff3g20/df9f",
  "ffffffbg52/bbfffffffdfffffbg27/9fbff9dfbfffbfffffdfdddg17/9g18/93g19/bdg25/b1ffdg14/bf",
  "bfffbg23/7fffff7fffffbg19/bg27/bfbfff7fbg146/7ffffff7ffff57g13/dg14/7g18/5fdfff7ffff"]

/-- Packed bitset 45 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask45 : Nat := sunMask% [
  "g29/bg11/bbffbg56/bffbg119/bg14/7g16/bg36/3g17/bfffffbffbg44/bg53/bfffffbg230/bfbfbg25",
  "/bfbfffffff3g69/bg17/bg15/bg11/bg20/7g24/7g112/bg44/bg23/bg26/7g11/bg38/bffbg14/bg20/b",
  "g17/bffbffbffbg31/bg11/bffffffbbfffffbg49/bg179/bffffffff7g17/7g35/7g53/7g18/7g160/bff",
  "bffbbg19/bg51/bg23/7g11/bfffffbfbg11/bg27/3fffff7fbg218/"]

/-- Packed bitset 46 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask46 : Nat := sunMask% [
  "g15/bg12/edg11/bbff9g18/effffdeg23/efffffffbffbg119/bg53/eefffffefffffff3g17/bffbffbff",
  "bffffffdg37/bffdg17/ceffffdcg22/dffbffddfbg225/dffffbebfbg14/cg10/bfbfffffff3g43/eeg24",
  "/9g17/bg15/bfffffffffbfbg51/bg67/afffffffffbg13/efffbg10/bg14/bg12/eg34/efffffbeffffff",
  "f3g17/7g11/9fffdg37/bfffdfdg29/9g17/bffbg37/9g18/93fffffbg22/dg14/dg137/efeg11/bg18/dg",
  "14/efffff9ffffffff5g40/9g12/7ffffbg33/dg14/bg20/dg121/dfbfffbg12/dffffdg18/93g19/9g26/",
  "bbg47/7feg23/eg33/3fffffffbg13/bg12/dg17/bg35/bg23/bg14/dg26/7g11/1bfffffbfffffffdg14/",
  "3bg10/dfffff3bfdffbffbff"]

/-- Packed bitset 47 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask47 : Nat := sunMask% [
  "g29/8g11/bg12/bg14/dg32/bffbg119/bg44/3ffbfffffeffffffefffffffbg17/bffbffbffaffffff7g3",
  "7/3fff7fffffff3fffefffff6fffff6g25/bfffffbfff7g227/ebfbg14/eg12/bfffffffbg55/efffffffd",
  "fffff9g17/bg12/7bfbfffffffffbfbg20/7g17/77g134/7g11/eg34/efffffbefffffff3g17/7g15/dfff",
  "ffdg17/7g17/dfffff7g46/bffffff7g30/9g18/91fffffbg165/dfffdg18/eag12/7fff7g16/e6fffff4f",
  "ffffff5g17/7ffddfbffaefffff7ffffff9g16/7bg16/7fffffff3g23/bg20/dfffffffffbg26/eg26/bfe",
  "ffffffeffff9fffffffffbg17/bfbffbffafff9fffdfbfbg19/dg18/93ff7g16/9dg25/b9ffdg20/bg29/7",
  "ff7g10/efffffe7fffff7g26/bfbfffffbg13/9g30/3g11/bg23/3g23/bfffffbffffffdfdg33/bffff13f",
  "fffbbfffffffdg14/3bg16/31fdffbfffff"]

/-- Packed bitset 48 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask48 : Nat := sunMask% [
  "fffffeg11/eg10/eg17/eg17/efffffeg19/7fffef7g124/eg22/eg17/eg17/efffffefffffffbg11/7fff",
  "efbg21/eg17/eg13/bg21/efffffeg19/7g243/ebfbg10/7fffeg12/bffffff77g40/7fffef7g22/ag17/b",
  "g25/bg53/bg11/bg35/3g58/bg15/eeffffffbfffeg17/eff7g14/efffffefffffffbg17/77g10/bg15/eg",
  "11/eg13/bfffeg17/eg13/bg17/bg35/bg23/b3fffffbg160/bg47/3g83/7g72/7g123/efbfffag12/7g23",
  "/3bg40/7g30/bg23/7fffeffffeffbfffffbffffffffefffffeg26/3g27/eg198/"]

/-- Packed bitset 49 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask49 : Nat := sunMask% [
  "g46/eg23/eg173/eg17/eg23/efffffffbg17/bg21/eg31/bg27/eg19/7g244/bg37/7g69/ag17/bg186/b",
  "g16/eg10/eg17/eg23/eg25/7g11/bg41/bg35/bg17/bg59/bbfffffbg292/7g72/7g125/bfffag36/bbg7",
  "1/bg35/bfffffbg14/eg26/3g226/"]

/-- Packed bitset 50 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask50 : Nat := sunMask% [
  "g294/bg17/bg21/eg31/bg305/7g299/bg16/eg78/7g174/bg160/bg131/7g72/7g129/eg12/7g138/bg41",
  "/3g226/"]

/-- Packed bitset 51 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask51 : Nat := sunMask% [
  "g17/eg52/eg223/bg11/7g27/eg17/eg13/bg27/eg19/7g257/7g23/7g47/7g22/eg17/bg25/bg160/bg15",
  "/eeffffffbfffeg41/efffffffbg17/77g38/eg103/bg23/bbfffffbg208/bg83/7g72/7g129/eg37/bg40",
  "/7g72/bg14/eg26/3g226/"]

/-- Packed bitset 52 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask52 : Nat := sunMask% [
  "fffffeg22/eg35/efffffeg23/eg126/eg22/eg35/efffffefffffffbg11/7fffeg41/eg13/bg27/eg19/7",
  "g243/ebfbg10/7fffeg19/7g41/7fffef7g22/ag17/bg25/bg53/bg11/bg94/bg15/eeg10/eg35/efffffe",
  "fffffffbg17/7g11/bg41/bg35/bg77/bbfffffbg208/7g83/7g72/7g123/efbfffag36/bbg113/bffffff",
  "ffefffffeg26/3g226/"]

/-- Packed bitset 53 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask53 : Nat := sunMask% [
  "fffefcfffffffffefeg24/dffdg14/dffffffffdeg10/dfcfffffffffeeedffffffffdg115/efffffbg16/",
  "eg17/7fffffff7fffeebfff7fffffefffffffbffffeffffff7fff6eg15/55g23/4g10/bff9ff1ffffffff3",
  "ffeeffffd7ffff44fffffffdg11/5ffdefdffddfffff7g232/6ffffffff5fff6g10/37bg12/7ffeg25/dff",
  "ffff7fffef5ffbffffff7ffffcfcfff9f8g33/bfffffffffbfffffffdfffbf8g11/9f8g27/cg12/7g11/dg",
  "16/dg11/efffffdfffff8fffffffffbfffbfffffffffcfff3ffdfffffffbff6g11/e6effffffbfffeg35/7",
  "ff7f36fffffffbff3feg12/77fffffff37f9ffefffff9g14/dfff6ffffffffbffff9fffdfffffffbbg22/9",
  "bf1g12/7fb3fbg32/9g12/bfffffffdfffffffffbffff9g17/dffdg134/bffefefffffffffefeg21/efeg1",
  "8/bffffffffdffffffffdg32/77ffbfdf9g12/3fff7ffffffffbf77fffff7ffffffffbffff9ffdfff3g10/",
  "9bfdf9g13/3fdg36/cffffffffbfag15/bg11/bffdfffffffbbg10/dffceg10/9ff9ffdfdfbfffbfff7fff",
  "fffffdg29/3bffff1ffdfff3f1g11/7fdffffffdffdff9bf9fffff5g26/bg14/e7effff5fffffffbbffffd",
  "fff7ff3ff6g25/93fffffffbg26/5g17/dg17/7g47/9fff5ffff9g29/77ffff1ffffffffbff7ff3fff7g16",
  "/3ffffffff5fff7f3ff9fffffdff"]

/-- Packed bitset 54 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask54 : Nat := sunMask% [
  "fffefcfffffffffefeg27/dg23/deg12/efffffffffeeedg124/eg52/eeffff7fffffefffffffbffffeg27",
  "/55g37/bff1g11/effffff7ffff44fffffffdg14/dffdffddfffff7g232/7g12/6g10/77bg15/eg36/eg11",
  "/7g12/8g33/bfffffffffbg13/ag11/bg29/cg24/dg16/dg11/eg11/8g23/cfff3ffdg10/7g20/bfffeg40",
  "/3efffffffbff3feg12/7ffffffff3ff9ffffffff9g14/dfff7g13/bfffdg31/9g15/7g234/eg105/77fff",
  "fff9g12/3fff7g17/7g31/bg18/7fdg119/dfdfbfffbg12/dg44/dg13/dg12/9bfdg32/bg14/efeffff7g1",
  "7/7fffff7g25/b3fffffffbg26/5g83/9fffdg34/7g17/7g23/3ffffffff5fffff3ffdffffffff"]

/-- Packed bitset 55 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask55 : Nat := sunMask% [
  "fffffcg11/eg52/eg23/eeg232/7g37/bg21/7g35/dfffff7g241/5g71/7fffffffff7g12/8g43/bg152/d",
  "fffffffbg15/eeffffffbg45/efffffffbg17/77g10/9g23/dg17/bfffdffffffffbg22/9g15/7g37/9g30",
  "/bg22/dg249/7ffffffdg12/7g21/7g50/7g123/dfbfffbg12/dg71/bbg34/bg21/5ffffffffbffffffff7",
  "fffff6g25/b3g226/"]

/-- Packed bitset 56 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask56 : Nat := sunMask% [
  "fffffcg54/dfffffffffeg12/cg10/eedg231/7g37/bg21/7g13/dg15/efdfffdfffff7g323/7g12/8g43/",
  "bg160/bg23/bg42/7ff6fffffffbffffeg12/77ffffffff7f9g23/dg17/bfffdg31/9g15/7g234/eg35/eg",
  "70/7g19/7g21/7g20/7g29/7g118/bffffdfbfffbg42/3fffff3ffffff7g15/dg48/bg21/5g13/dfff7fff",
  "ff7g25/93g34/5g35/7g47/dfff5g59/7g25/7fff7f7g11/"]

/-- Packed bitset 57 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask57 : Nat := sunMask% [
  "fffffdfffffffffeg54/eg12/cfffffffffeeedg124/eg48/7fffffbfff7fffffefffffffbffffeg28/5g3",
  "4/bffbff3ffffffff3ffeefffff7ffff64g25/dfffdfffff7g232/6g12/eg10/77g16/eg48/7ffffffefff",
  "bf8g33/bfffffffffbg80/dg28/eg11/eg27/3ffdg31/bfffeg38/7f76fffffffbff3feg12/77fffffff3f",
  "f9ffffffffbg14/dfffeg13/bfffdg31/9ff3g12/7g234/efffffffffeg23/efeg70/7ffbfff9g12/3g14/",
  "77fffff7ffffffffbg22/9ffff9g13/bg38/cg10/bg30/dfffffffbg11/dg14/bffbffffdfbfffbg42/bbf",
  "fff3ffffff7g15/dg63/effffff7g17/7ff7ff7g25/b3fffffffbg26/5g35/7g47/dfffdg34/7g17/7g32/",
  "5fffff7g11/"]

/-- Packed bitset 58 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask58 : Nat := sunMask% [
  "g15/efeg23/bbffdffffffffbfffeeffffeffffdeg12/cffffffdffced9fffffbffeg110/bffffeg18/bg2",
  "9/3fffffbfff6fffff6fffffffbffffeg12/bfffffbffffff9ff5g31/7bfaff39f9ffffffff3bfe6ffffc6",
  "f5fff4ffffffffbg10/dffdff99f9dfbfff6g221/7ffffbebf3fa7g11/6ffffffff7fb6bfffffff3ff7fff",
  "feg35/eeg10/e7g12/9f7g10/7g17/71fbfffffffffbg11/bfbffffffff7g18/7g10/b9ffddg18/bfffdg1",
  "3/b9f9ffb9g10/bffdfff9f8dfffffffbbfffefffffffffcfeb9f9dg20/7fa6effffffbfffeg19/b7ff6g1",
  "0/effb7fbefffffff3ffffeg12/77ffffbffaffb9ffdff9f9dbg16/7ffffffffbfbfbb9ff5fdfff7g25/9g",
  "17/bbfbg229/cfffdfffffe6g11/eg10/b7effff7g13/3ffe6f3fff4fffffff1ffffcffffffdg18/bff7ff",
  "bfff9g12/3fff7ffffffffbffffffff7f3bff7f3bff7f3fffff9dg10/9bfffdffffffdffffdf9fdg32/9ff",
  "fcg10/bffffffff9ffffffffeffffffefffffdfffffffbg11/dffcef9fffdfbffaefb9ffddfbfbfbf3fb7f",
  "ffffffdfff5g19/b3fffffbffffbfff7f91f9dg12/dg12/99f9dfbffb7g14/3ff7fffffffbg12/7fffff7f",
  "f7g11/7fffff7fb3ff7g25/bbfffffffbg19/bffffff1g11/7fffffbg11/bfffff3g17/3g16/dffffffbff",
  "fff3bffdffbfbeg25/7ffffffdffff33ffefbbfffffffdcg14/bg10/dfffff75fdffbffbff"]

/-- Packed bitset 59 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask59 : Nat := sunMask% [
  "g41/bg16/eeffffeffffdeg12/cg21/eg115/eg64/6g12/eg28/7g34/afffffbg11/e6ffffe6fffff6g28/",
  "bffffff7g227/effbff7g11/6g20/3ff7ffffeg47/e7g12/dg101/dg22/dg34/dfffff8dg12/eg13/bffdg",
  "119/dfffffdg17/7g10/bfbffff5fffff7g46/bg229/cfffdg18/eg10/bfeffff7g16/e6fffff4g12/cg28",
  "/7g23/7g17/7g11/7g40/dg36/cg28/effffffefffffdg29/dffffefffbfffdfbfbg18/5g20/3fffffbg11",
  "/3f9dg12/dg13/bf9dg20/bff7g29/7g11/7fffff7ffbff7g26/bfffffffbg19/bg97/bfbg39/3fffffbff",
  "fffffdg33/7fdffffffff"]

/-- Packed bitset 60 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask60 : Nat := sunMask% [
  "g41/bg27/deg12/cg12/dfffffbg118/eg58/7fffffefffffffbffffeg12/bfffffbfffffffff5g34/bffb",
  "ff9g17/d7fffff4g25/dffddfbfff7g245/6g10/bfbfffffffbg56/7g12/9g33/bfffffffffbg80/dg16/d",
  "g17/dfffff8dffffffffbg17/bffdg31/bfffeg40/befffffff3ffffeg12/77ffffbffbffbfffdg23/7g13",
  "/bfffdg31/9g17/bffbg229/eg35/eg36/dffffcg28/7ffffff9g12/3fff7g17/7g31/bg20/dg36/cg19/b",
  "g21/dg25/dfffdfbffbfffffffdfbfffbg12/dg23/bbg19/9g13/dg12/9bf9g32/bg21/7g17/7fffff7g25",
  "/bbfffffffbg26/1g17/bg35/bg23/bfffffffffdg43/7g14/ddg31/7ffdffffffff"]

/-- Packed bitset 61 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask61 : Nat := sunMask% [
  "g69/deg12/cg137/eg64/6g12/eg28/5g34/afffffbg11/eefffff7fffff4g29/dfffff7g233/7g11/eg11",
  "/7g16/eg48/7g12/9g124/dg40/cg27/bffdg124/9g36/5g50/bfbg229/eg33/bfeg70/7ffbfff9g34/7ff",
  "ffffffbg27/dg13/bfdg36/cg10/bg30/dg34/bfffffffdfbfffbg43/bg11/3g15/dg70/7g17/7ffbff7g2",
  "6/bfffffffbg114/dg94/dffffffff"]

/-- Packed bitset 62 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask62 : Nat := sunMask% [
  "g41/bg16/eefffffffffdeg12/cg21/eg115/eg64/6g12/eg28/7g34/afffffbg11/e6g11/6g35/6g230/7",
  "ff7g11/6g28/eg47/e7g12/dg101/dg22/dg16/bg23/cg13/eg13/bffdg119/dfffffdg17/7g17/5g50/bf",
  "bg229/cfffdffffff7g11/eg10/bfeffff7g17/7fffff6g12/cg28/7g23/7g29/7g24/dg15/dg36/cg10/b",
  "g17/eg47/eeffffffffbfffff3fbg12/5g26/bg11/3g32/dffffb7g47/7g11/7fffff7ffbff7g26/bfffff",
  "ffbg209/dffffffff"]

/-- Packed bitset 63 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask63 : Nat := sunMask% [
  "bd8fafbbaaaa998f88ffffff99a888ddccfcdf9c88b9f888bbaaaa99f88c9b888ffdcccc9f898fbf8f98g1",
  "2/9b8f89999bb9g108/3f2f263f2b22g12/3f2f223f2a7g13/7f6a3afffb373f3bb3ff6e663ffaaf3f2aa2",
  "7f2a2fffffff3f2aa33f2a22bb2f2fbbaaag13/372fffffffff73bb2f3bfb7f332e2fbffa2f332a2f776f6",
  "f7f2a2ff3aaaf773b3fffffff332aaf332a2f3f0f0f33080f1fff1fffffff11f91f11081f5198ffb9f91fb",
  "b2a3ff1f80ffffffff54c4f1f080ff32aag13/554ccf112a2fffff6ff32a2ff3af2ffffffff32a2ff32a3f",
  "f3ba2ffbfa2ff33a2ff3fa2ff76e6ff32a3ffffffff76eeff76a2g14/bafaffd1f0ff31e0ff19f4fffffff",
  "ff1b0fff5e5ff19affffff0ff77f6ff3fafffb9fcffffe4ffffa0ff39a8ff51a1ffffffff99fffff3a2f79",
  "aff7f99ff1f3aff3ffffff51f9f151f8f155dfff7bfaf3ffffffd1f8f57398f1d38ff1dfa8ff5388f35da8",
  "f1ffffff538cf5d9fffdf9ff8c99f88899ff8cffffff99f88f99f998fbfaaab9f888bbffafffffff9bff88",
  "99f889dffecf9bf88cddf8a8ffffff99f88d99faa83b2f26ffffff33ef32ffffffbbeaafffffff73ba223b",
  "fa22ffffffb3fa26776ef6bbaaaa3f2aaf77fee6f72a22ffffff776eef33fa32f91f1ff11f19f19f1fffff",
  "ffffbb3bf33f3bf19959f9f919f7ff7g14/55d5dffdddfff1999f55999fffffff3bbfbff1b39390f051128",
  "0155ffc5ffffff910a0155de55ffffff39f80533fe3bb1f885130801110f051f880f5f4cc5dd8c99ffffff",
  "910881110bf13bfff63bff2237ff22ffffff3bff3333ff3a73ff32ffff3333ff2af3ffa63bff2337ff2f7f",
  "ff2f33ffba77ff22ffffff33ffe373fff23f0ff41f4cf01f8f01ffffffff08003f08f0ffffff3ffa22ffff",
  "ff9ff8043f3a223f0f003f2aaf1f0890ff0810ffffff1f08891f0a283f0f053f0e21ff8f01ffffff1f1d59",
  "ffffff5f9c013ffc01bf2efbbfff0f3f6ef39f1ff31f0c4f1f0c8dg12/1f4ca1ff0e2f392f2f11082f5fcf",
  "6fffffff11f82f11293f51993f39f92f332a3ff1f82ff3282ff1082f1f182f1308af5f082fffffff1159bf",
  "d54effb90ff4910800918f00ffffff910801910890d19840ffffffb3aa2af3fbf79b8a8f91f9119f2f0f93",
  "88d0d50c2fffffff910881912a203b2f36332a767baf36ffffff332ffeffffff73ba3f3bfe36bbaabeb3fa",
  "36b32a36333b373f2a3f3f2abeffaafeffffffbbaabff3fb377f4f443f5911bf8f88g12/3f8f107ff8043f",
  "f8003f2a6abffc043f1a28bff8003f280f3f08c07f0820ffffff3f08f53f2a203f1ffc1108f0f3affaffff",
  "ff1f08f0f119f1519cf079fff2333ffa91f8f49b0af8ffffff1f08ff33aaf25518f0fffffff159f333aff2"]

/-- Packed bitset 64 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask64 : Nat := sunMask% [
  "bd8fafbbaaaa998f88ffffff99a888ddccfcdf9c88b9f888bbaaaa99f88c9b888ffdcccc9f898fbf8f98g1",
  "2/9b8f89999bb9g108/3f2f263f2b22g12/3f2f223f2a7g13/7f6a3afffb373f3b33ff6e663ffa2f3f2aa2",
  "7f2a2fffffff3f2aa33f2a223b2f2fbbaaag13/372fffffffff73bb2f3bfb7f332e2fbffa2f332a2f776f6",
  "f7f2a2ff32aaf773b3fffffff332aaf332a2f3f0f0f33080f1fff1fffffff11f91f11081f5198ff39f91f3",
  "32a3ff1f80ffffffff54c4f1f080ff32aag13/554ccf112a2fffff6ff32a2ff3af2ffffffff32a2ff32a3f",
  "f3ba2ffbfa2ff33a2ff3fa2ff76e6ff32a3ffffffff76eeff76a2g14/bafaffd1f0ff31e0ff19f4fffffff",
  "ff1b0fff5e5ff19affffff0ff77f6ff3fafffb9fcffffe4ffffa0ff31a8ff51a1ffffffff99fffff3a2f79",
  "aff7f19ff1f3aff3ffffff51f9f151f8f155dfff7bfaf3ffffffd1f8f57398f1538ff1dfa8ff5388f355a8",
  "f1ffffff538cf5d9fffdf9ff8c99f88899ff8cffffff99f88f99f998fbfaaab9f888bbffafffffff9bff88",
  "99f889dffecf9bf88cddf8a8ffffff99f88d99faa83b2f26ffffff33ef32ffffffbbeaafffffff73ba223b",
  "fa22ffffffb3fa26776ef6bbaaaa3f2a2f77fee6772a22ffffff776ee733fa32f91f1ff11f19f19f1fffff",
  "ffff3b3bf33f3bf19959f9f919f77f7g14/55d5dffdddfff1999f55919fffffff33bfbff1b39390f051128",
  "0155ff45ffffff110a01555e55ffffff39f80533fe3bb1f805130801110f051f080f574cc5dd8c99ffffff",
  "110881110bf13bfff633ff2237ff22ffffff33ff3333ff3273ff32ffff3333ff2af3ff2633ff2337ff2f7f",
  "ff2f33ffb277ff22ffffff33ffe373fff23f0ff41f4cf01f8f01ffffffff08003f08f0ffffff3ffa22ffff",
  "ff9ff8043f3a223f0f003f2a2f1f0890ff0810ffffff1f08811f0a203f0f053f0e21ff8f01ffffff1f1d51",
  "ffffff5f9c013ffc013f2efbbfff0f3f6ef31f1ff31f0c4f1f0c85g12/1f4ca1ff0e2f392f2f11082f5fcf",
  "6fffffff11f82f11293f51993f39f92f332a3ff1f82ff3282ff1082f1f182f1308af5f082fffffff1159bf",
  "554effb90ff4910800918f00ffffff910801910810d19840ffffffb32a2af3fbf79b8a8f91f9119f2f0f93",
  "08d0d50c2fffffff910881912a203b2f36332a7633af36ffffff332ff6ffffff73ba3f3bfe36bbaabeb3fa",
  "36332a36333b373f2a3f3f2ab6ffaafeffffffbbaabff3fb377f4f443f5911bf8f88g12/3f0f107ff8043f",
  "f8003f2a6abffc043f1a203ff8003f280f3f08c07f0820ffffff3f08f53f2a203f1ff41108f0f3aff2ffff",
  "ff1f08f0f119f1519cf079fff2333ffa91f8f4130af0ffffff1f08ff332af25518f0fffffff159f3332ff2"]

/-- Packed bitset 65 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask65 : Nat := sunMask% [
  "ffffffbfabfeg14/afffdfccffffbg11/effebff8ffff9cfffffffebffbg20/9faffd9fdbfdg114/bfag41",
  "/6bfeffffffff3fffff6effbffbffff7ffffffeg14/bfeafeffffffffbg16/72g11/bg10/72g10/73ffff7",
  "6fffff7ffff7g18/2fffff7g119/effff7bg10/72affff7g12/affff3ffffffefff77g16/76g23/eg88/df",
  "eg17/eff7g44/ag14/7f9ff7ff8ffddfebffff8ffffffeffffffff5ffef7dg12/dfdfcg13/df8g17/8fcg3",
  "5/dfffeg11/8fffffffdg12/bg13/eg15/bg11/bg11/bfaeffbg14/efeg25/ddffdf79g11/bbg17/9g21/7",
  "5ffdffddffffdffdfdfdfdffffffffbbffffffff3ffff7bdfffdf5fff5fffffff5fbff7dg10/bffbff3fff",
  "fffdfff737ffff35fffd3ffbfffffffffdg10/bffbfdbffbf73ffff7fffffe3ffff7g12/7g10/eg17/63ff",
  "ff7ffffff7fffff3fffff7ffff6ffffff3g10/6fffff7g21/eff7g16/efffffffffeff7ffeff7ffffe7fff",
  "ff7ffffffffef6ffffff7ffffffffefeffffffbfefffff9ff7ffffffff5dg14/bffcfdffffffbfffff3f7e",
  "f7bf1fff5f6dff3f0ffdg12/1f6cffff5g10/d9fffffdg10/dfffffdefffffbfffbfffffbfbg11/bfffff9",
  "fff9fdfff9g17/9fffffdfdg111/7ffff7fffffe7ffff7g39/ef6ffffff7fffff7fffff7ffffffffefefff",
  "ffffffafffffff7fffff7bff9fdffbffdg12/7g10/efff9fd7f3bfebffcfe3f3ffebffafc7ff9ff3f3ff7f",
  "ffef6ffffff3ffcf5bf7bg110/"]

/-- Packed bitset 66 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask66 : Nat := sunMask% [
  "ffffffbfbg17/bfffdfdfffffbg23/9fffffffffbffbg26/bffbg116/bfbg42/bg10/3fffffffffbffbfff",
  "f7g21/bffbg10/bg17/bg11/bg10/7bg11/bg16/7g162/bbg22/bg28/7g113/dg82/7f9fffff9ffddffbff",
  "ff9g147/bg53/bfffffbg61/bbg43/dg11/dfffffdg18/bffff7bg20/bff7dg16/3g11/3ffffffdfffd3g1",
  "2/dg16/bffbf7g138/7g29/7g17/7g35/bg10/7ffffffff7g33/bf7fffbf9g11/1g23/7g11/bfffffdg16/",
  "dffffffbfffffffffbfbg11/bfffff9fffffffffdg142/7g11/7g54/7g34/7ffffffbg41/7f3fffffffff3",
  "f3fffbg11/3f3ff7g18/bf7bg110/"]

/-- Packed bitset 67 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask67 : Nat := sunMask% [
  "ffffffbfabfeg14/afffdfccffffbg15/bfffffff9cfffffffeg24/dfefff9fdbfdg114/bfbg41/6g11/3f",
  "ffffeeg10/7ffffffeg14/bfeafeffffffffbg16/7ag11/bg10/7ag10/7bfffffeg10/7g18/ag125/effff",
  "7bg10/72fffff7g17/3ffffffefff7g17/76g23/eg108/eg64/9fffff8ffdffffffff8ffffffeffffffff5",
  "ffeffdg125/bg13/eg39/bfag47/dfffff9g65/dffdg14/bbffffffffbffff7bdfffdg19/dg16/bg17/bdf",
  "ffdg27/bffbffbf7g11/efffff7g41/eg29/eg17/efffff7g24/7g26/efffffefffffffeffffff7fffffff",
  "fef6ffffff7ffffffffefeffffffbfefffff9ff7ffffffffdg27/bffffffffeffbf9fffffffff3fcffdg12",
  "/1fecffffdg10/d9fffffdg16/defffffbfffffffffbfbg11/bfffff9fffffffffdg17/9fffffdfdg116/7",
  "ffffff7ffff7g60/7g20/afffffff7fffff7bffbffffbg15/7g17/7f3bfeffffffff3fffbffafeffffff3f",
  "3ff7fffff6ffffff3ffeffbf7bg110/"]

/-- Packed bitset 68 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask68 : Nat := sunMask% [
  "ffffffffabfeg14/afffdfceffffbg15/bfffffff9eg32/dfffff9fdbfdg116/bg41/6g17/6eg10/7g21/b",
  "feafeg25/7ag11/bg11/2g11/7ffff76fffff7ffff7g18/bfffff7g125/bg10/7ag18/bffffbffffffeg21",
  "/7eg112/dg19/eg64/9fffff9ffddfffffff9g15/dfffffdg14/dg15/dg57/dfffeg11/9fffffffdg116/d",
  "g36/9g28/ddffffdffdfffdfdfffffffffbffffffffbffff7fdfffdf5fff5fffffff5fffffdg10/bg12/df",
  "ff7bfffffb5fffdg13/dg10/bffbffbffbf7bg10/efffff7g41/6bg17/bg28/efffff7g51/efffffeg23/e",
  "f7g15/efeffffffffefffffbff7ffffffffdg27/bfffffbffeffbf9fffdffdffbfcffdg12/bffdffffdg10",
  "/d9fffffdg10/dg12/bfffbfffffbfbg11/bfffff9fffffdfffbg17/9fffffdfdg122/efffff7g39/ef6g2",
  "7/eg11/bg13/7fff9fdffbffdg27/9fdff3bffffffffbf3fffbffafdfffdffbf3ff7fffef7g12/bf7bg110",
  "/"]

/-- Packed bitset 69 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask69 : Nat := sunMask% [
  "ffffffffbbg16/bfffdfdfffffbg15/bffbffff9fffffffffbffbg20/dfffffbffbg118/bg41/7g21/bffb",
  "ffff7g21/bffbg10/bg29/bg10/73g11/3g16/7g18/7fffff7g156/bffffbg28/7g113/dg22/7g59/7f9ff",
  "7ff9ffddffbffffdg15/5g20/dg17/bg19/dg35/dg139/ddffdg14/bbg17/9g22/dffdffdfffffdffdffff",
  "fdg18/3ffff7fdfffdfdfff5fffffffffbff7dg10/bfffff7ffffffdfff73ffffffdfffd3g12/dg16/bffb",
  "f7fffff7ffffffbffff7g41/7bffff7g12/bg10/7g17/7fffff7g24/7g29/7g11/7fffff7g10/7ffffff7g",
  "28/7g36/bfffffbfffffbf9fffdf7fffff1g15/df7g16/d9fffffdg23/bfffbfffffbfbg11/bfffff9ffff",
  "fdfff9g137/7ffff7ffffff7g100/7fffbffffbg30/bff7f3bffffffff3f3fffbffbff7ffbff3f3ff7ffff",
  "f7g12/bf7bg110/"]

/-- Packed bitset 70 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask70 : Nat := sunMask% [
  "g12/9f9ff9ffffffffaff8dfcffddf9ffbg12/9fffffff8cg32/dfdffd9f9bf9g112/7fbfbbg18/7f7feeg",
  "16/6e7efffb7fff3ffbff6e7fffffff3f6fff7g17/bfaafafbffffbbag16/72fffffffff73bfff3bffff33",
  "2f7fbfff7ff7ff7f776f7ffffffff3ffff77g10/bbbfffb7ff7g117/effff7bg10/32fffff6efff3ffffff",
  "fbfff33efffbfafff7feg15/76ffff77g17/ag11/dffffbdg18/eg64/dffffffefffbfffff99ffbg13/1ff",
  "fb5dfffdffffff7bfbffffffffd9fafff39ffbf38fffffffff5f8ffffffeffffffff539ffddg12/dfcdcfb",
  "g11/9fffffdfdfdfffffff9f9dg14/bffdff9fadg11/dffffffefffffff9f9dg19/33ff7bffffffffeffff",
  "fffff73bffabbfbg15/76effbbabffffffff77fffff77e7efffffff77g13/7fff9fdbff9g13/7fff7fffff",
  "9ffbfff9dfffff7g27/5fdfff7g11/bbfbfffb79bbff7g20/19f79dddffdffffffbbf9ffb3ff7bb9f9fff3",
  "bf7bb1dfffffffffdfdg17/bbfb979bf9g116/eeff5fdffdg11/e7f6cfcffffff7g11/dffc5fff7e7f7f7f",
  "7fffffff5f4fdfff7e7effffff5f5ddddffe7cffff7fbf8ef9g14/9f79g24/bfff5fffeefbbf9fffffffff",
  "3fcg15/3fddf9ff9ffffbff7ffd9fffdfdf7ffffffff5ffff5dedff55dfff39f9ff33bb7ffbfafff3ac7ff",
  "f9a7ffffffff38fff7ffeffffffff11d9ffd7ceffbbfffffdfdfd91ff5ffffffff1fff9ddfffdd9fffbfff",
  "fffb3ff7bfbg10/b1fb5fffffffb3ffdff7ff7fffffff91f9fbffffffbbff7fbbaafe7bbf7ffffffff33ff",
  "fffffff73ffff3bffffbbabfebffa7ff72e7f373b7g16/efeffffffffbbfff7fb7fffff7fbff9f9ffdfd9g",
  "14/cffe7fffff3ff9ffff2a7abffcdeff1f7bbffa5fffffff3f0ffffffe7fffffff3f99fdbfaa7fbfffff9",
  "988fff3bg11/0ffffdddff55dfff7bffff333fff99f8fffb8eg14/33afff77fefffffffff15dffb7afff"]

/-- Packed bitset 71 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask71 : Nat := sunMask% [
  "g26/eff8g11/bg12/bfffffffdcg37/d9fdbf9g114/bg43/6g11/7fffff6effffffffbf6g21/bfeafeg25/",
  "7eg22/76g10/7fffff76g10/7g144/effff7g11/3eg10/bg12/7ffffbfafff7g17/76fffff7g17/eg173/d",
  "fffffcg11/cffffffeffffffff7fffffdg125/bbfffbffffffffeg10/bg25/effbbeg18/efeg26/dfffffd",
  "g65/dfffff7g12/bfbfffbfbbbg23/1fff9g18/b3fffffdfffff3ffffb1g10/dg20/bfb9ffbfbg116/eg20",
  "/eg32/7eff7g11/7f6fffff7efeffffff7f7ffffffefeffffffbfeg17/dff9g24/bffffffffeffbfdfffff",
  "ffff3fcg18/dfffffffffbfffffddfffffdg10/dg29/bfafffffeffffdag26/bffbffdfdg119/efff7g41/",
  "bffeffffffff3f7g30/bg14/bffbfffffffbg32/ebfabffffeff7fffbffaffffffff3f7ffffffeffffffff",
  "3ffbffbfeag110/"]

/-- Packed bitset 72 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask72 : Nat := sunMask% [
  "g17/bg11/9g11/bg12/bg46/d9ffbfdg117/bg68/bg23/bffbg50/3fffffbg11/7g17/7g11/bfffffbg234",
  "/bg105/bg13/dg28/d9fbfff7g16/5g17/7fffffdg126/bfffbg18/7bfffbg77/bg87/bfbfffbfdg25/9ff",
  "f9g18/b3ffffbdfffff7ffffbg36/7fbg176/7g11/5g17/7ffdfddffffdg11/9g17/9g24/bg11/bg11/3g2",
  "0/df9fffffffbfffffdg17/dg29/bfbg11/bg26/bffbffdg12/dfdfdg13/9fff9g18/b3fffffbg10/bffbf",
  "ffffffff7g16/bg18/bfbfffbg11/bg11/3g10/bbg19/bg29/bfff7g160/7g29/7g20/dffffffff"]

/-- Packed bitset 73 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask73 : Nat := sunMask% [
  "g17/bg11/cg11/bg12/bfffffffcg33/dfdffdbffbg119/bg40/6ffffffb7fffffffff6f7fffffffbg23/b",
  "feag28/eg23/6f7fffff7fffffffff6f7g35/7g315/dffffffeg10/dg36/bg22/dg11/dg17/dg229/7fffd",
  "fdg17/7g12/bffffdfffff7g27/5fffff7g12/bfbg31/9fffdg15/dffb3fffffbg10/b9g156/eg20/eg32/",
  "7e7fffff7fffffffdf4fffff7e7fffffffdf5dddfffeffffff7fffeg19/7g25/bfff7ffffeffbfdfffffff",
  "ffbfcg17/ddfbfffffffbff7ffddfffffff7ffffffffdg29/bfaffffee7fffda7ffffffffbcffffffeffff",
  "ffff91fbffffeefffbg11/7g11/9fffdg18/b3ff7ffbg10/b5fbdfffffffbg17/91g17/bfbfffbff7fffff",
  "fffbg31/effffff7fffff7g16/eg11/bfffffbffffff7ffffffdfffffbg24/bfffffff7f7fbfffffff7g15",
  "/bf7fffffff7g12/dbfff7fbffffff9cdg16/eg16/bffffb37fffbbg22/bbeg16/55dffbfefff"]

/-- Packed bitset 74 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask74 : Nat := sunMask% [
  "g29/cdfcffdffbffbg12/bfffffff9cg32/dffffd9fdbfdg116/bg41/6ffffffbg10/6eg10/7g21/bfaafe",
  "g26/ag11/bg11/2g16/76g10/7g18/bg330/eg10/9g59/9g11/9g34/dfdfcfbg11/9fffffffffdffffffff",
  "fbg15/bg37/9g124/9fffffbg30/9g34/dfffff7g11/bbfbg31/dfffdddfffdffffffbffdffb7fffbfdg10",
  "/b5g10/dg23/9ffbfdg116/eg20/eg27/efffffeg16/effffffeg17/efeffffffffeg17/bg27/bffffffff",
  "effbf9fffffffffbfcg15/bffdfffffffffbfffffd9g16/dg22/bbbg11/afffff9g10/bg16/9fffffdfdg1",
  "68/eg29/eg11/bg17/9fdfffffbg17/efffffffff9ffff3bg10/3fffbffaffffffffbf3ffffffeffffffff",
  "bffdfdbfbafffffffffbbbg38/bb3fffbbfffffbbg15/bbbg17/7fffbfbfff"]

/-- Packed bitset 75 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask75 : Nat := sunMask% [
  "ffffbfffabaeffdffdg14/cffdffbfbbg16/afff9caffffdedffffefff8ff8g14/bfb9fffbbg111/efbeff",
  "bbbg15/afffff6f7g15/6ffffffb3fffffbbff6f6g12/eg14/3bffff2affff7f3g21/eg11/bffffffbffff",
  "6f6ffffa2fff6eefff6f6fff7fefffag17/3fbfff2ag220/3f1fffbfaff7ff7fffffffffbf0fff7f5g14/7",
  "7f7ffffaffff9fcg11/4fffdffffd5f5g15/3e2fffbfffff9ffdffbg50/bffbff9ffffffffdg28/9ff9cf9",
  "f99cg13/9ff9ffdfdddfffffffffbbfffffbffffffffbff9ff9f8b9ffffdffffffcfffefffffffff9f99ff",
  "ffbbg110/9bf9ff99f9fffbg13/7fff7g12/91fffff7g27/1ff9ff7g10/bbbfbg224/affcffcdfdffdffdf",
  "fffffffaf8cfffdg11/b3g10/a6fffbe2fffaf2fffefefff8ffcffcc5dffffffffb99dfffaafffff3fffaf",
  "ag15/bf7g11/efffffffffeffbffff0ffffefbffbfffffcd4fffcffdg15/dbbfffffffb2fbffd9fafffdg1",
  "0/5g12/bfbffffffff32bbff9f8fffb2eaff128ffff7fffff8g16/1f9bfff6efff93ffffbbbfff19g10/1f",
  "f1fff5fdfffbg10/3bfbffbfbfffbbfbff1f9bfff7f5fff9ffffddd7ffffffff139ffff3b3ffffffffbfbf",
  "ffbff7ffffffffbg20/7g10/e7efffffffbff7g16/efffffffffbfbfffffb3fff7f5ffff9bffffffdg16/d",
  "g10/91fff3b7g12/9fff9f9ff7d5fff3ff9ffff7g10/dfdff3b7fff3ffcf989feg14/bffeg11/efffffff3",
  "3ffff9fdfefbfffdffffffff4dffffbfffffddfdfffffff57dffffafff"]

/-- Packed bitset 76 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask76 : Nat := sunMask% [
  "ffffffffabfeg20/efffffbffbg20/9eg37/dfffbg118/bg23/ef7g15/6fffffff7fffffffff6g35/aefff",
  "fff7g21/eg23/6f7fffff7fff6fffff6g29/bfffff7g223/dg100/eg67/bffbff9ffffffffdg28/9ffdcff",
  "fffeg13/dg38/dff9f8f9g11/dg13/9f9dg116/bffdff99fdg21/7g12/95g33/dffdg13/bfbfbg227/effe",
  "g20/eg16/7g10/e7ffffe7g15/eg24/eg10/eg49/7ffffeffffbg11/cffdg15/dfffffffffbfffffd9ffff",
  "fdg10/dg23/3bg11/afffffbg11/8g16/1ffffffeffff9fffffbfbfff1g35/3fffffbfbfffffffff1f9g27",
  "/1f9g17/bffffff7g29/7g10/e7eg39/bffffff7fffff5ffff9fffffffdg27/95fff3b7g16/bfdffffffff",
  "3ffdg20/3bfffffffefbbg32/efffffff33ffffbfffeg20/bg16/77fffffbfff"]

/-- Packed bitset 77 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask77 : Nat := sunMask% [
  "g41/bg20/dffffffdg35/bg112/effefffbg40/6ffffffb7fffffffff6g14/eg14/7bffffeaffffff7g21/",
  "eg23/6f7fffff7fffffffff6g11/eg348/eg10/dffdg68/dg28/dfffcg39/bg21/9f8g13/eg13/9f9dg119",
  "/dfffdfdg17/7g17/5fffff7g27/5g18/bg226/effcffcdg36/7g17/7g15/cffcg15/9dffffaffffff7g23",
  "/7g29/7g21/dffdg15/dfffffffffbeg52/bfeffffeffff9f9g10/cg16/9f9ffffeefff97ffffbfbfff3g1",
  "4/7g20/3fffffbg11/1f9g27/979g21/bff7g29/7g11/7ffffffffbg29/bfbfffffbffffff5g41/7fff7f7",
  "g27/7ffdg22/7fff7ffffbebg39/37ffffbg41/57dffffefff"]

/-- Packed bitset 78 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask78 : Nat := sunMask% [
  "g11/eg29/bg16/efffffeffffdeg12/cg137/eg52/7ffffffbffff6g12/eg69/bg11/e6fffffefffff6g25",
  "7/7ffffffff7ff7g11/6g28/effffffeg40/e6g66/bg43/dffdcg22/dg16/bg21/9f8g13/cg13/9f9dg116",
  "/bffdff9ffdg17/7g17/5g36/bg13/bfbg229/cfffdg18/eg17/7g11/6fffff6fffff6g12/cg21/ag30/7g",
  "29/7g24/dg15/dg65/effffffeg34/9fffffefff9fffffbfffff3g14/5g26/bg11/1f9g27/9f9fffffb7g1",
  "4/bff7g29/7g11/7ffffffffbg29/bfffffffbffffffdg40/9dg18/dg17/dg21/bg43/eg55/7g10/"]

/-- Packed bitset 79 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask79 : Nat := sunMask% [
  "ffffffffaffeffdg17/efffffbg23/9g17/cffeg140/bfbg21/ef7g23/3fffffffff7g14/eg14/3fffff2f",
  "ffffffbg21/eg23/7f7fffff3fff6fffff6fffff7fffffag17/3fbfff3g223/bfffbfbg15/bfbg75/bfbg6",
  "9/bffdffffffffdg28/dfffcffffbeg16/bg17/bfffffbg11/bffdffbdg11/cg13/dffffffffbg113/9fff",
  "9f9g21/7g13/1g33/1ffdg245/eg40/7g11/7fffff7g101/3fffffffffbg11/dffdg16/bg11/bfffffffff",
  "dg35/bfbfffffffffafbffdbg11/8g19/bffffffffdg11/7g38/bg23/5g20/dffffffff7g17/7g29/7g59/",
  "3fffffdg41/9fff3g20/dff7fffff3ffdg20/3g62/eg37/7g10/"]

/-- Packed bitset 80 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask80 : Nat := sunMask% [
  "ffffffffabeeg14/bfdfffcefcff9g11/abeffffacfff9acfffeffcffbg23/effdfffbg118/2f2g15/afff",
  "ffef7g15/6f7fffff3fffffffff6effffffbfff7feg21/aeffffff3g21/eg18/bffff2f2ffffa2fff2aaff",
  "76fffff3f2ff7ffeg14/72fffff2ag119/b2fffbf3fffffffffafafffff7fffffaffffbbfffbf2ff7fe2ff",
  "fff6g14/7efefffeeeg23/9fffffeg15/dfdfffffdg11/dg10/ag22/9fdffddg17/baaffffff7g56/9ff5f",
  "fbffdffbfffffdg20/7fffffffdfffcfdfbbcg15/abg17/bg17/bdfdfafdg10/bdfffefffffffffdfabdff",
  "ffbg110/dff1ffd1f1dg14/bbg17/91g21/7dfdffdddfffdfddff5d9dfffffffffbg12/37fdf90df5fff5f",
  "ffffffffb8ffdff5dg10/3dfffffffdff87ffff0ff5fffdffff0fffffc5fdfd9ffffffff5f9cffffbf7g11",
  "3/6fffff6g16/effffff7g10/7g11/6fffff6ffffffeffffeg11/77g16/eeffffffff6f77ffbfb7g32/2ff",
  "fffff0ffffeffff3fffff0d4fff0f8dg14/6cbfff6effffffbffd8fafffdg23/9fbfffffbfffbfbff7ffff",
  "ffafaff5bfffff9fbff78fag14/5ffbg125/76ffff7g23/bfffff3g52/abfffff3fffff76ff7937fffffdg",
  "16/76ffff9ffff91dff3b7fffffffff3f3ffff8fdff7d5fff3ff5ff7e37g14/3bfefffffefffbg17/ag27/",
  "7fef6fffag25/7fffffff7fff7fffff6"]

/-- Packed bitset 81 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask81 : Nat := sunMask% [
  "ffffffffbbg16/bfffffdffdffbg12/bfffffbffff9bfffffffdg29/dfffbg118/3g41/7g29/7g77/bg11/",
  "3g11/7ffff7g18/7fffff7g156/bffffbg28/7g108/dg32/7g56/9ff5fffffdffffffffdg36/bg17/bg37/",
  "dg17/dg140/7g17/bbg17/bg67/7fffffdfdfff5fffffffffbfffdfffdg19/dg11/dfffdg13/dg19/bf7g1",
  "13/7fffff7g23/7g53/7g26/7ff7ffbff7g57/dffff1g17/7dg16/9fffffdg23/bg11/bg11/bg11/dfffff",
  "9g146/7g101/7ff7ff7fffffdg17/7g14/3g20/dffffffff3ff7fffff7g14/7g111/"]

/-- Packed bitset 82 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask82 : Nat := sunMask% [
  "ffffffffabfeg14/bfffffcefdffbg23/9eg37/dfffbg118/bfbg21/ef7g15/6fffffff3fffffffff6eg10",
  "/7g23/aeffffff3g21/eg23/6f7fffff3fff6ffff76fffff7ffff7g18/3fffff7g223/bg75/dg24/eg70/b",
  "ffdffffffffdg32/efffffcg16/bg17/bg17/bg17/bdfffeg18/bg113/bfff9f9g34/99g27/dddfffdffdf",
  "f5d9dfffffffffbg229/eg52/7fffff7g23/7g27/efffffbg43/1ffffeffffbffffffd5fffcffdg15/dg12",
  "/bfff9fbfffdg23/dg11/bfbfffffffffafbfffbfffffdffff78fbg149/7g23/bfffffbg52/bffffff7fff",
  "ff7efff9bffffffdg17/efffffffff99fff3b7g11/3ffffafdfffd5fff3ffdfffe3g15/3bfffffffefffbg",
  "49/eg48/"]

/-- Packed bitset 83 in the quad geo1r10pos y certificate. -/
noncomputable def certificateQuadGeo1R10PosYMask83 : Nat := sunMask% [
  "ffffffffaffeg20/efffff9g23/9g11/bg149/bfbg15/afffffef7g15/6fffffff3g17/bfff7g23/afffff",
  "ffbg21/eg31/3fff6g11/3fbg21/3fffff3g223/9g23/dg51/dfdg21/bfbg72/dffffffffdg28/dfffcfff",
  "fbcg16/bg17/bg17/bffdfffdg10/bdg13/dffffffffbg113/bg21/bg19/3g39/7fbg240/eg40/7g11/7ff",
  "fff7g23/7g33/bg43/1g15/bf5fffdffdg16/bg11/bfff9fbfffdg23/9fbfffffffffbfbfffffffffafbff",
  "5ffffffbfbfff8fbg14/5ffbg131/7g23/bfffff7g59/3fffff7g12/dg28/1fff3f7g11/3ffffffdff7f5f",
  "ff3ffdffff3g15/3ffffffffeg53/eg37/7g10/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R10PosYMask0
private noncomputable def m2 : Nat := certificateQuadGeo1R10PosYMask1
private noncomputable def m3 : Nat := certificateQuadGeo1R10PosYMask2
private noncomputable def m4 : Nat := certificateQuadGeo1R10PosYMask3
private noncomputable def m5 : Nat := certificateQuadGeo1R10PosYMask4
private noncomputable def m6 : Nat := certificateQuadGeo1R10PosYMask5
private noncomputable def m7 : Nat := certificateQuadGeo1R10PosYMask6
private noncomputable def m8 : Nat := certificateQuadGeo1R10PosYMask7
private noncomputable def m9 : Nat := certificateQuadGeo1R10PosYMask8
private noncomputable def m10 : Nat := certificateQuadGeo1R10PosYMask9
private noncomputable def m11 : Nat := certificateQuadGeo1R10PosYMask10
private noncomputable def m12 : Nat := certificateQuadGeo1R10PosYMask11
private noncomputable def m13 : Nat := certificateQuadGeo1R10PosYMask12
private noncomputable def m14 : Nat := certificateQuadGeo1R10PosYMask13
private noncomputable def m15 : Nat := certificateQuadGeo1R10PosYMask14
private noncomputable def m16 : Nat := certificateQuadGeo1R10PosYMask15
private noncomputable def m17 : Nat := certificateQuadGeo1R10PosYMask16
private noncomputable def m18 : Nat := certificateQuadGeo1R10PosYMask17
private noncomputable def m19 : Nat := certificateQuadGeo1R10PosYMask18
private noncomputable def m20 : Nat := certificateQuadGeo1R10PosYMask19
private noncomputable def m21 : Nat := certificateQuadGeo1R10PosYMask20
private noncomputable def m22 : Nat := certificateQuadGeo1R10PosYMask21
private noncomputable def m23 : Nat := certificateQuadGeo1R10PosYMask22
private noncomputable def m24 : Nat := certificateQuadGeo1R10PosYMask23
private noncomputable def m25 : Nat := certificateQuadGeo1R10PosYMask24
private noncomputable def m26 : Nat := certificateQuadGeo1R10PosYMask25
private noncomputable def m27 : Nat := certificateQuadGeo1R10PosYMask26
private noncomputable def m28 : Nat := certificateQuadGeo1R10PosYMask27
private noncomputable def m29 : Nat := certificateQuadGeo1R10PosYMask28
private noncomputable def m30 : Nat := certificateQuadGeo1R10PosYMask29
private noncomputable def m31 : Nat := certificateQuadGeo1R10PosYMask30
private noncomputable def m32 : Nat := certificateQuadGeo1R10PosYMask31
private noncomputable def m33 : Nat := certificateQuadGeo1R10PosYMask32
private noncomputable def m34 : Nat := certificateQuadGeo1R10PosYMask33
private noncomputable def m35 : Nat := certificateQuadGeo1R10PosYMask34
private noncomputable def m36 : Nat := certificateQuadGeo1R10PosYMask35
private noncomputable def m37 : Nat := certificateQuadGeo1R10PosYMask36
private noncomputable def m38 : Nat := certificateQuadGeo1R10PosYMask37
private noncomputable def m39 : Nat := certificateQuadGeo1R10PosYMask38
private noncomputable def m40 : Nat := certificateQuadGeo1R10PosYMask39
private noncomputable def m41 : Nat := certificateQuadGeo1R10PosYMask40
private noncomputable def m42 : Nat := certificateQuadGeo1R10PosYMask41
private noncomputable def m43 : Nat := certificateQuadGeo1R10PosYMask42
private noncomputable def m44 : Nat := certificateQuadGeo1R10PosYMask43
private noncomputable def m45 : Nat := certificateQuadGeo1R10PosYMask44
private noncomputable def m46 : Nat := certificateQuadGeo1R10PosYMask45
private noncomputable def m47 : Nat := certificateQuadGeo1R10PosYMask46
private noncomputable def m48 : Nat := certificateQuadGeo1R10PosYMask47
private noncomputable def m49 : Nat := certificateQuadGeo1R10PosYMask48
private noncomputable def m50 : Nat := certificateQuadGeo1R10PosYMask49
private noncomputable def m51 : Nat := certificateQuadGeo1R10PosYMask50
private noncomputable def m52 : Nat := certificateQuadGeo1R10PosYMask51
private noncomputable def m53 : Nat := certificateQuadGeo1R10PosYMask52
private noncomputable def m54 : Nat := certificateQuadGeo1R10PosYMask53
private noncomputable def m55 : Nat := certificateQuadGeo1R10PosYMask54
private noncomputable def m56 : Nat := certificateQuadGeo1R10PosYMask55
private noncomputable def m57 : Nat := certificateQuadGeo1R10PosYMask56
private noncomputable def m58 : Nat := certificateQuadGeo1R10PosYMask57
private noncomputable def m59 : Nat := certificateQuadGeo1R10PosYMask58
private noncomputable def m60 : Nat := certificateQuadGeo1R10PosYMask59
private noncomputable def m61 : Nat := certificateQuadGeo1R10PosYMask60
private noncomputable def m62 : Nat := certificateQuadGeo1R10PosYMask61
private noncomputable def m63 : Nat := certificateQuadGeo1R10PosYMask62
private noncomputable def m64 : Nat := certificateQuadGeo1R10PosYMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo1R10PosYMask64
private noncomputable def m65 : Nat := certificateQuadGeo1R10PosYMask65
private noncomputable def m66 : Nat := certificateQuadGeo1R10PosYMask66
private noncomputable def m67 : Nat := certificateQuadGeo1R10PosYMask67
private noncomputable def m68 : Nat := certificateQuadGeo1R10PosYMask68
private noncomputable def m69 : Nat := certificateQuadGeo1R10PosYMask69
private noncomputable def m70 : Nat := certificateQuadGeo1R10PosYMask70
private noncomputable def m71 : Nat := certificateQuadGeo1R10PosYMask71
private noncomputable def m72 : Nat := certificateQuadGeo1R10PosYMask72
private noncomputable def m73 : Nat := certificateQuadGeo1R10PosYMask73
private noncomputable def m74 : Nat := certificateQuadGeo1R10PosYMask74
private noncomputable def m75 : Nat := certificateQuadGeo1R10PosYMask75
private noncomputable def m76 : Nat := certificateQuadGeo1R10PosYMask76
private noncomputable def m77 : Nat := certificateQuadGeo1R10PosYMask77
private noncomputable def m78 : Nat := certificateQuadGeo1R10PosYMask78
private noncomputable def m79 : Nat := certificateQuadGeo1R10PosYMask79
private noncomputable def m80 : Nat := certificateQuadGeo1R10PosYMask80
private noncomputable def m81 : Nat := certificateQuadGeo1R10PosYMask81
private noncomputable def m82 : Nat := certificateQuadGeo1R10PosYMask82
private noncomputable def m83 : Nat := certificateQuadGeo1R10PosYMask83
private noncomputable def m84 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [24148, 13530, 134130, 21528, 19380, 5540, 38772, 81761, 103307, 100, 25199, 50874, 13761,
    101328, 46158, 62534, 46080, 78259, 19604, 13797, 31056, 86117, 135030, 31267, 50907, 13746,
    130741, 29825, 50835, 167903, 168981, 19656, 24205, 34056, 39286, 55915, 101250, 115512,
    111421, 52903, 165137, 130948, 140085, 5949, 19586, 59642, 154488, 150300, 6814, 21584, 34333,
    39748, 87251, 25279, 55471, 90567, 130983, 174765, 55788, 46442, 60549, 101435, 164694, 56105,
    153228, 34215, 23976, 78129, 150181, 24330, 13942, 6095, 70919, 38921, 134406, 34338, 25226,
    49696, 67002, 25206, 23556, 5978, 32860, 162921, 127815, 7707, 125496, 169016, 85651, 23932,
    131190, 60901, 40477, 178462, 1412, 167939, 40141, 79196, 134446, 8325, 177283, 53148, 131378,
    97743, 92826, 124960, 121830, 137272, 22471, 24430, 180199, 98978, 105343, 122673, 127320,
    90645, 78340, 31362, 32033, 40613, 32050, 24441, 59745, 25325, 35886, 56298, 73159, 102219,
    105391, 130571, 41669, 15259, 125994, 77340, 109219, 35943, 197946, 71775, 98286, 119204,
    137202, 41406, 99142, 63741, 103899, 72591, 24477, 51357, 176107, 81728, 139366, 111797,
    36371, 51665, 159479, 61458, 78205, 118224, 82094, 186692, 63921, 87536, 18188, 2748, 53419,
    8641, 8683, 157535, 140428, 8814, 173901, 93128, 153332, 136841, 166698, 36231, 2263, 159571,
    61589, 186172, 23132, 21683, 183132, 92716, 31097, 9226, 36497, 73386, 131765, 63636, 206521,
    2174, 77425, 87609, 8137, 73009, 91377, 20965, 47986, 102389, 30382, 73871, 69079, 169086,
    71059, 8220, 93045, 190018, 112545, 201480, 207692, 208029, 83190, 10676, 172412, 193685,
    144558, 211086, 163687, 74240, 116860, 96667, 211742, 80425, 198313, 142650, 160241, 52164,
    4519, 88765, 175041, 138502, 116993, 16359, 136720, 83493, 202571, 187255, 163760, 165174,
    107105, 130510, 83582, 74658, 83590, 104965, 220446, 85701, 48596, 221185, 37142, 153463,
    199877, 37232, 197462, 211332, 90373, 62748, 176630, 207524, 75027, 213595, 220461, 221211,
    154077, 75056, 111012, 179844, 31393, 77689, 84062, 133291, 12021, 194836, 109815, 215719,
    188819, 58790, 181536, 199385, 179864, 135944, 166265, 118558, 170106, 194923, 189265, 100401,
    18542, 139739, 125728, 147385, 156829, 75609, 84197, 179424, 113178, 100635, 84280, 201724,
    23872, 58986, 200838, 38114, 200456, 50771, 202781, 59034, 197106, 79816, 111052, 167510,
    68289, 212779, 211894, 108041, 147516, 120604, 205970, 121977, 133939, 89757, 65542, 45527,
    89801, 204720, 65646, 174321, 152806, 117800, 202748, 126799, 185898, 201847, 207797, 210889,
    175372, 45676, 105131, 100957, 183306, 185923, 181572, 180942, 164633, 65814, 38577, 84871,
    105150, 59452, 203685, 108757, 128065, 157404, 13461]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [38715, 49192, 13565, 46004, 18678, 17147, 31497, 38757, 31459, 17256, 134169, 76450, 25492,
    65881, 153583, 21561, 187366, 5739, 31254, 33807, 136070, 110163, 50894, 159352, 59571, 61070,
    141525, 84976, 38841, 31677, 49463, 61025, 134245, 67674, 65897, 327, 145332, 97408, 141061,
    22107, 49403, 55853, 46587, 183312, 39371, 71989, 162894, 39712, 199048, 103634, 126894,
    97532, 80183, 25818, 61309, 39020, 111488, 97685, 46453, 50375, 54804, 34472, 22119, 54059,
    136005, 171081, 86151, 143687, 150441, 2420, 198027, 50581, 215543, 27067, 191980, 14119,
    34520, 38900, 34726, 47181, 1309, 14035, 195614, 26322, 52623, 104774, 102125, 111954, 92676,
    94812, 111855, 66520, 146045, 73895, 73638, 52892, 18929, 62916, 31799, 46324, 72315, 97581,
    20117, 92419, 147878, 102076, 79322, 72432, 164842, 35835, 102183, 101799, 143731, 85217,
    15240, 115747, 36402, 78211, 110839, 103998, 51410, 54256, 66251, 30238, 119949, 87583, 30268,
    36207, 183828, 92728, 99119, 8714, 124788, 104829, 63691, 118126, 27245, 121379, 26911,
    155665, 98357, 50524, 61822, 70908, 154627, 36294, 155729, 8930, 87781, 151444, 142461, 96144,
    161703, 52146, 188134, 127199, 198612, 184122, 116976, 156430, 207071, 60319, 187839, 4725,
    205833, 50166, 167334, 11765, 138716, 165293, 18475, 189242, 44694, 205383, 133470, 173020,
    200215, 145354, 107926, 141005, 78679, 160783, 100778, 208980, 170362, 207354, 170502, 198680,
    171516, 62381, 186383, 182918]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [33676, 17100, 25454, 52479, 30717, 46216, 96733, 17412, 18728, 148470, 122216, 14398, 34318,
    23724, 124671, 34579, 15527, 54665, 101270, 19863, 61888, 25280, 73146, 47047, 71918, 25552,
    53099, 62900, 72500, 79173, 150205, 52915, 103289, 2511, 15674, 56693, 68086, 80587, 47136,
    82497, 99790, 44880, 38049, 38171, 189341, 65831]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [33663, 5529, 124, 38825, 5599, 52479, 30717, 18689, 17412, 96733, 134783, 46216, 124671, 55723,
    22179, 137020, 54665, 101270, 72258, 34318, 54106, 20563, 2511, 150018, 805, 53099, 72500,
    79173, 150205, 97963, 25280, 144100, 15674, 8078, 66576, 8237, 109891, 44880, 38049, 16759]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [33663, 49306, 17285, 52479, 30717, 18689, 90781, 103677, 31593, 19965, 39324, 65922, 122216,
    46216, 81259, 124671, 154934, 54665, 150205, 52915, 22328, 103289, 2511, 47134, 66576, 35014,
    79173, 655, 25280, 24556, 162486, 193400, 20563, 90107, 78430, 8078, 82497, 55275, 221588,
    191203, 177861, 75565, 44880, 183119]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [33663, 33676, 17100, 60429, 49306, 30717, 90781, 18689, 141659, 39324, 122216, 124671, 31593,
    39043, 54665, 19863, 655, 69374, 23724, 50829, 71918, 62900, 52915, 103289, 61888, 35085,
    114130, 15674, 155765, 47047, 101915, 49975, 21002, 189341, 29553]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [33663, 5529, 49192, 18689, 13565, 31497, 55380, 38757, 124, 33684, 52479, 65881, 38825, 17727,
    21561, 130764, 84976, 187366, 134783, 110163, 33807, 50894, 59571, 130513, 38841, 154934,
    159352, 49403, 153583, 105174, 54252, 141061, 13825, 150018, 25237, 199048, 52808, 589, 72258,
    34318, 72315, 39654, 159266, 67674, 18839, 150205, 22329, 101245, 54106, 33417, 61154, 71563,
    54804, 72500, 147896, 20563, 27067, 191980, 87154, 53099, 31724, 49318, 54059, 111488, 25280,
    193400, 1508, 76988, 24568, 2511, 201367, 153950, 36402, 73259, 110853, 103998, 101882, 66567,
    66576, 14918, 22387, 8963, 61309, 15527, 17729, 59882, 92419, 147878, 189701, 24556, 190619,
    72691, 32083, 14770, 102197, 128421, 78003, 72670, 111954, 73203, 41071, 15240, 112191,
    174642, 147938, 15774, 78430, 120080, 60001, 41818, 96287, 66249, 41218, 27484, 119949, 87583,
    36207, 150635, 51792, 141180, 2778, 8078, 119707, 111855, 66520, 103350, 26958, 140847, 87043,
    154631, 155729, 137435, 73638, 87781, 49628, 54461, 55088, 8237, 172338, 55275, 116740, 33469,
    83558, 203577, 112908, 156538, 189551, 169967, 165289, 16524, 194856, 109891, 44880, 107926,
    138876, 208952, 100765, 16759, 218261, 117623, 108054, 204718, 218000, 207354, 45725, 220753,
    186383, 182918, 221234]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [30717, 126866, 134169, 46216, 90626, 61025, 101499, 17412, 96733, 31255, 13913, 55723, 61070,
    145332, 25818, 22179, 31677, 31799, 39020, 1309, 46587, 97963, 70908, 97681, 14119, 62916,
    137020, 62956, 79173, 162894, 143687, 102035, 150441, 53114, 26322, 52623, 62159, 164744,
    164842, 102151, 102183, 101799, 32959, 68905, 111816, 60723, 73344, 173552, 183828, 26911,
    64271, 8945, 151444, 96144, 187839, 205833, 38049, 100778, 213188]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [25155, 126866, 33726, 90626, 55745, 90469, 55741, 31677, 134169, 61025, 49260, 55723, 101499,
    17412, 46216, 31255, 96733, 134217, 39020, 97963, 140771, 137395, 22187, 97681, 150095, 23584,
    1309, 62956, 154536, 96068, 80743, 53114, 62159, 164744, 124621, 35144, 102151, 35230, 203773,
    68905, 111816, 60723, 73344, 2766, 67280, 171159, 41518, 36294, 80374, 211304, 123622, 136393,
    5421, 38049, 60374, 208265, 213188]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [49306, 25155, 126866, 90626, 55745, 55741, 5756, 134169, 49260, 55723, 183457, 31255, 22660,
    134217, 22107, 23584, 655, 97963, 121820, 140771, 171159, 46103, 97685, 150095, 134799, 34736,
    62916, 62956, 154536, 80183, 80743, 198027, 24004, 124525, 101799, 67950, 2766, 67280, 98357,
    190799, 187839, 123622, 100778, 197043, 168312]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [49306, 17256, 134169, 46216, 25492, 61025, 101499, 49260, 25818, 61070, 30408, 22107, 31677,
    39692, 34736, 31799, 136970, 162894, 86151, 655, 97957, 198027, 140771, 70908, 36294, 46103,
    14119, 34520, 22119, 1309, 79173, 46746, 80183, 143687, 150441, 26322, 52623, 124621, 35144,
    56477, 164842, 124525, 102183, 101799, 63075, 85217, 30238, 171159, 211115, 193351, 96144,
    187839, 210084, 200213, 100778, 197043]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [33663, 5529, 18689, 60429, 31497, 38757, 134169, 49306, 65881, 52479, 23966, 54252, 29852,
    33807, 46103, 31593, 61070, 22107, 90781, 154934, 65897, 14331, 25237, 46566, 25818, 19463,
    97685, 80183, 103715, 17729, 130830, 61354, 72258, 62916, 79121, 54521, 22329, 39692, 1202,
    50937, 125470, 97650, 54106, 80678, 34520, 34744, 39324, 111504, 34644, 71563, 134799, 35014,
    97439, 86151, 655, 76687, 72691, 81259, 15721, 78430, 115680, 22387, 46746, 22501, 76916,
    41643, 76988, 22357, 32083, 121820, 63075, 15203, 8338, 73259, 140771, 36489, 36207, 67280,
    171159, 26911, 111855, 47134, 114716, 66576, 67473, 805, 130799, 150042, 18929, 5897, 79229,
    150441, 24556, 26362, 136136, 24004, 124525, 35176, 14770, 119590, 101799, 121648, 15107,
    98998, 73203, 41071, 15774, 27484, 30238, 54921, 73404, 87583, 2778, 131790, 186656, 134398,
    77458, 40911, 140847, 87043, 14918, 77508, 172338, 211115, 181056, 16195, 193351, 55279,
    10701, 116740, 95051, 142620, 219810, 50139, 208755, 187839, 130094, 62720, 54351, 160448,
    210084, 75260, 122504, 165289, 218058, 75565, 109891, 200213, 177909, 179102, 176957, 103500,
    124575, 100778, 78699, 12489, 70241, 68319, 204718, 183119, 164562, 168267, 195494, 210908,
    221234]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [49192, 13555, 187366, 17256, 103677, 25492, 110163, 130764, 46160, 50894, 38841, 136417, 55380,
    150018, 17285, 141061, 49318, 103634, 59571, 130513, 162894, 199048, 101245, 61025, 159352,
    67674, 49403, 136970, 39654, 111488, 30408, 55412, 61309, 54804, 31799, 25280, 193400, 124621,
    27067, 201367, 72670, 61154, 87154, 53099, 47181, 72315, 52623, 24398, 1508, 56477, 164842,
    20546, 2511, 111954, 90107, 85217, 15240, 41818, 66249, 119949, 30268, 183828, 101882, 66520,
    154631, 155729, 56963, 8963, 36765, 96144, 141087, 203577, 156538, 58367, 189551, 167334,
    107926, 100765, 76025, 218000, 66960, 168312, 108818]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [13555, 97282, 126866, 187366, 17727, 55745, 17285, 130764, 50894, 38841, 5756, 110163, 55741,
    55380, 38825, 150018, 25550, 55810, 141061, 39654, 130513, 13825, 87154, 54804, 67674, 49403,
    105174, 27067, 21561, 59678, 154536, 72315, 186097, 166720, 201367, 66567, 130833, 62047,
    61309, 53099, 62956, 199048, 33417, 189701, 51298, 25280, 135129, 40224, 102197, 72670, 73188,
    86624, 15240, 110853, 41818, 66249, 119949, 131568, 9439, 154631, 191915, 141087, 44006,
    203577, 11319, 156538, 167334, 172833, 194856, 100765, 218261, 197043, 117623, 218000, 186383,
    168312]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [33675, 13537, 17179, 46160, 55745, 153572, 55412, 140024, 38810, 55741, 55380, 13741, 153184,
    5756, 39304, 61025, 25550, 59678, 113755, 39705, 31031, 141708, 154534, 46350, 171081, 39377,
    166720, 78150, 31799, 39417, 162894, 103634, 53367, 54763, 24398, 20546, 178540, 114862,
    109140, 41541, 53099, 824, 1261, 54047, 961, 79162, 90764, 79148, 21754, 161507, 7452, 85033,
    102197, 72670, 73184, 72921, 9257, 35593, 14869, 66567, 56973, 73654, 24143, 36765, 19247,
    191915, 141087, 203577, 11319, 172686, 171909, 197570, 168312]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [17147, 13537, 17179, 13555, 17285, 46160, 59589, 46214, 38810, 38841, 55380, 153572, 55741,
    140024, 13741, 136417, 153184, 140045, 17256, 61025, 25550, 54804, 31031, 141061, 31799,
    113755, 49403, 95647, 144832, 39705, 103634, 39652, 39377, 1261, 6568, 136970, 199048, 46685,
    215219, 124621, 20546, 178540, 114862, 102426, 30408, 62047, 824, 46350, 47796, 56477, 164842,
    103392, 77846, 15241, 72921, 8585, 173563, 66520, 87821, 41541, 154627, 24143, 196045, 36765,
    155301, 167334, 177861, 153492, 91166, 100765]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [38715, 49192, 60429, 18689, 13555, 17147, 17256, 134169, 103677, 76450, 25492, 17513, 46214,
    17285, 46160, 33807, 141525, 121749, 29770, 134245, 61025, 46103, 38841, 22107, 90781, 141659,
    31593, 122216, 31031, 55712, 25237, 105156, 50829, 97685, 18865, 113755, 49403, 25818, 103634,
    39705, 199048, 97439, 71989, 54804, 38951, 81497, 141061, 62778, 14119, 80183, 39324, 22328,
    111488, 186096, 135016, 34726, 52892, 35014, 52915, 655, 97581, 166514, 61070, 34644, 34520,
    34736, 47181, 162894, 14035, 97650, 2416, 52623, 124621, 20546, 111781, 30408, 80678, 6737,
    18929, 31799, 86151, 111724, 150441, 108914, 215219, 198027, 1510, 56477, 164842, 174805,
    215543, 178540, 102183, 111954, 8338, 143731, 41070, 30268, 78987, 110480, 178510, 66520,
    69374, 87051, 27318, 35642, 92326, 62916, 35085, 92463, 101799, 200943, 79409, 131652, 109303,
    102225, 54260, 119925, 30238, 183828, 155885, 82296, 47888, 9274, 91219, 68086, 8790, 26911,
    131568, 56901, 68111, 101915, 87821, 150649, 102450, 61822, 73599, 98932, 68131, 97846, 49975,
    67473, 20453, 85203, 8930, 80376, 73638, 172338, 96144, 77614, 188134, 102812, 156430, 204981,
    130094, 54351, 133062, 138716, 75384, 191203, 165293, 189242, 166045, 133419, 220100, 157971,
    177861, 75565, 200213, 91166, 145354, 109987, 115174, 5427, 160783, 100778, 216092, 156905,
    203620, 198490, 170941, 79904, 76219, 76233, 211587, 16888, 23439, 110123]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [33663, 17100, 46004, 33676, 31497, 49306, 38757, 31459, 21559, 65897, 159352, 39043, 183312,
    39371, 124671, 59571, 23724, 49463, 50375, 145332, 54521, 19863, 109083, 110163, 71918, 61309,
    23542, 5918, 34594, 103289, 61888, 104774, 32083, 15241, 115747, 47047, 36207, 155665, 47616,
    70908, 36294, 221588, 153492, 107926, 29553]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [33663, 46004, 54252, 49306, 52479, 38757, 31459, 65881, 31497, 187366, 136417, 183312, 19463,
    154934, 159352, 39371, 59571, 103715, 65897, 49463, 54521, 19863, 171081, 111855, 47134,
    110163, 71918, 145332, 34594, 72315, 61888, 104774, 81259, 35835, 32083, 15240, 87583, 36207,
    171159, 155665, 70908, 66576, 36294, 221588, 107926, 183119]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [33663, 32464, 17179, 49306, 38757, 140024, 65881, 136417, 95647, 78907, 19463, 154934, 90633,
    38810, 153184, 5756, 19923, 1569, 140045, 29852, 25534, 6568, 33884, 65897, 805, 113840, 5992,
    1261, 23544, 79148, 39377, 24556, 40190, 35144, 81259, 32083, 120888, 141901, 173563, 36207,
    71735, 47616, 69092, 27512, 77508, 187746, 218095]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [17100, 33676, 17179, 32464, 140024, 343, 13580, 31534, 95647, 17362, 5996, 23724, 153712,
    25534, 39371, 31459, 153184, 90633, 159352, 145332, 26090, 1569, 97408, 110163, 29852, 824,
    23544, 79148, 34269, 61888, 54973, 33884, 71918, 5756, 18850, 46727, 1261, 134951, 19863,
    14398, 33416, 56393, 7355, 40190, 76949, 20581, 15241, 109083, 56716, 3143, 141901, 36199,
    71735, 9314, 47938, 47616, 137421, 2930, 36294, 27512, 164534]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [33663, 5540, 55380, 49169, 31495, 18689, 25395, 134783, 23795, 55426, 25418, 18785, 38780,
    81775, 55741, 55745, 5756, 17727, 154934, 126866, 38825, 65881, 49260, 31255, 19463, 19484,
    31058, 46187, 54252, 134736, 110163, 50855, 19516, 33843, 55471, 62942, 62956, 50937, 80214,
    46614, 78859, 39692, 97685, 34333, 1202, 62794, 46406, 54571, 55810, 65909, 150277, 183457,
    24328, 33237, 25713, 120821, 97400, 72379, 56155, 139920, 60549, 34078, 46626, 5897, 59678,
    34056, 90469, 46566, 171863, 61354, 154480, 80163, 17573, 17609, 195228, 154536, 87279,
    105174, 122216, 101293, 101471, 22329, 78148, 61309, 31724, 76866, 53367, 79106, 150095,
    67596, 53099, 25214, 6478, 54106, 6451, 101998, 96774, 128267, 62104, 97908, 67748, 26553,
    86573, 95529, 76918, 46901, 26362, 98100, 27019, 104811, 124525, 61315, 61194, 68727, 135254,
    178462, 92419, 80743, 32744, 168920, 87392, 2420, 130147, 135131, 72432, 47796, 1508, 27067,
    102197, 29904, 200943, 141180, 67280, 186656, 8641, 14918, 176866, 49628, 55088, 26257,
    131190, 15599, 159070, 51292, 24556, 79196, 8308, 161818, 56247, 50493, 131378, 76988, 7452,
    40284, 171980, 34967, 40683, 82174, 111799, 90144, 15774, 166743, 140771, 73695, 56790, 67988,
    77374, 158738, 54410, 171696, 63521, 36511, 26793, 2738, 64066, 148767, 36207, 131790, 41299,
    171159, 134465, 105565, 47134, 66567, 24777, 136109, 9439, 73059, 93009, 57292, 80374, 15970,
    93045, 49523, 19997, 161833, 79229, 143638, 20156, 86066, 137292, 77024, 66286, 7466, 115241,
    70878, 72670, 51665, 66301, 7963, 110853, 145032, 41130, 79439, 71630, 115938, 150613, 159015,
    146013, 8526, 18188, 57329, 23074, 79400, 136177, 161203, 125880, 31148, 18279, 67328, 2263,
    36600, 98508, 57429, 137444, 82499, 50558, 167928, 63371, 137310, 22978, 67098, 36489, 41463,
    36231, 78481, 137678, 208503, 110688, 145123, 215638, 213819, 66648, 209856, 190545, 3404,
    110380, 159849, 95916, 125334, 114889, 9895, 165479, 102546, 194396, 207740, 128243, 88071,
    71471, 172096, 69841, 205683, 146291, 116250, 69867, 204547, 202352, 106421, 99602, 212437,
    126417, 106528, 57823, 104587, 169450, 93483, 136278, 16185, 193592, 184443, 194552, 10466,
    10504, 171292, 181056, 193351, 184081, 48410, 57977, 10592, 180501, 142488, 10676, 10701,
    43427, 93579, 106955, 126482, 74102, 55309, 195515, 168049, 162815, 216508, 144233, 33461,
    144567, 134634, 132714, 142620, 191915, 10924, 112750, 190150, 74492, 123524, 44033, 208755,
    185349, 74658, 83598, 74838, 48602, 123622, 58367, 37172, 196112, 75027, 209570, 181102,
    169967, 210085, 113040, 90408, 107424, 142952, 219074, 37562, 4924, 143981, 221284, 147025,
    208595, 212712, 78606, 83960, 213989, 32358, 164047, 5099, 164053, 28868, 165289, 172833,
    214049, 135516, 109891, 192273, 85732, 208917, 209644, 52281, 176537, 37995, 45001, 194946,
    90874, 207557, 78699, 12489, 114512, 210293, 50216, 65080, 160805, 50235, 198081, 177959,
    114541, 38258, 204060, 70271, 143257, 89637, 65182, 52316, 152667, 65395, 199483, 68418,
    166273, 38466, 65525, 139850, 149229, 76155, 100957, 208265, 100981, 108569, 186434, 200324,
    60412, 38577, 168312, 221234, 90014, 161101, 211632, 202246]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 2, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [24148, 134130, 25155, 5529, 21528, 46156, 77912, 124, 52479, 100, 134217, 33799, 18754, 103307,
    21561, 71877, 103370, 130764, 38757, 21601, 90626, 55723, 141061, 59571, 111557, 46670, 72355,
    50907, 130513, 168981, 18839, 186097, 101250, 119507, 25237, 19656, 637, 25279, 34318, 130983,
    21584, 143622, 56107, 134406, 23932, 49696, 101435, 33417, 41643, 180220, 39748, 23584, 67672,
    72148, 1144, 169016, 50894, 55788, 150181, 87154, 5856, 49318, 15527, 17729, 127815, 134446,
    102100, 20014, 177283, 153873, 35894, 203773, 125994, 80275, 78118, 63098, 130943, 13938,
    25850, 30808, 72500, 79125, 19059, 56237, 108921, 40141, 189701, 25280, 126994, 193400,
    164736, 24568, 103842, 105343, 32083, 31866, 98678, 127320, 56298, 73188, 15203, 183132,
    15259, 109016, 111816, 63921, 87536, 35445, 98830, 82440, 105583, 173901, 103867, 103899,
    175971, 3296, 46442, 70919, 111504, 71563, 50927, 38921, 67002, 34391, 54059, 25226, 130822,
    81474, 40477, 147878, 47777, 78340, 72691, 20573, 32050, 14770, 119590, 59745, 7838, 121648,
    128421, 201367, 153950, 40293, 86624, 73203, 41071, 112191, 67950, 92716, 36402, 57062, 70969,
    24612, 85944, 109238, 90168, 168852, 80024, 143724, 153294, 41818, 103998, 119949, 87583,
    2766, 9257, 163072, 195429, 186749, 101882, 41518, 103350, 69349, 103877, 79574, 140847,
    87043, 154631, 22187, 96589, 176091, 137435, 54461, 8237, 142444, 187291, 172412, 62259,
    178761, 112687, 163730, 19255, 44094, 104965, 212058, 196089, 197462, 161377, 121102, 162000,
    58590, 111005, 214340, 75811, 208950, 195645, 201839, 45644, 183725, 140486, 200704, 157349,
    84871, 186383, 182918, 192085]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [13530, 38715, 49192, 13546, 13565, 187366, 45984, 33726, 46216, 153583, 39286, 17412, 1192,
    61025, 86117, 38841, 111488, 23978, 71945, 55915, 22919, 35230, 63051, 73253, 137395, 8963,
    54804, 49403, 53132, 34845, 31362, 180199, 24477, 78430, 68905, 35943, 191980, 73638, 87781,
    54323, 156538, 48615, 86977, 136393, 5421, 223033, 16948, 124456]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [38715, 13546, 13565, 31459, 17285, 25554, 49306, 45984, 17214, 17698, 97282, 60445, 153583,
    72013, 17412, 92138, 17369, 34639, 39287, 38841, 34501, 81785, 6260, 33752, 71945, 1192,
    113782, 135863, 73253, 20817, 166132, 139412, 137395, 38863, 1261, 5834, 34550, 53132, 31847,
    24477, 68905, 35392, 73638, 197453, 11324, 53935, 139595, 223033, 206852, 133763, 124456,
    193037]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [30710, 13546, 33675, 111242, 45984, 13565, 49306, 17214, 5614, 97282, 72013, 17369, 39324,
    92138, 81785, 6260, 33752, 71945, 34550, 5949, 113782, 55907, 6795, 31847, 73253, 60724,
    38863, 1261, 5965, 25818, 53132, 1446, 102183, 73246, 68905, 54910, 35392, 124271, 19181,
    186172, 77508, 127849, 197453, 86919, 38319, 157266, 124456, 193037]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [13530, 13565, 17285, 49306, 97282, 13744, 17214, 13797, 39286, 81785, 46103, 38841, 22107,
    5949, 19586, 59642, 49403, 167903, 21683, 71945, 50835, 55915, 111488, 31362, 121820, 36371,
    78430, 153304, 54804, 1446, 198027, 24004, 180199, 124475, 24477, 35943, 186172, 77508, 87781,
    108825]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [45984, 13546, 30710, 33675, 5529, 38715, 60429, 17196, 21520, 77912, 52479, 94621, 124, 17698,
    49306, 33752, 100, 5614, 21561, 21601, 72013, 130764, 25554, 103370, 71945, 92138, 141061,
    77859, 61006, 59571, 71877, 17369, 850, 38863, 21653, 17476, 6293, 19656, 34318, 167904, 637,
    30776, 71516, 21998, 130948, 108887, 25818, 6795, 25279, 130983, 180220, 50894, 34639, 1243,
    131071, 113782, 186097, 41071, 78118, 34501, 5856, 96541, 66161, 7592, 26199, 148039, 131695,
    20817, 139412, 96589, 175970, 130943, 34550, 79125, 90537, 150120, 56107, 33417, 103521,
    97928, 19059, 108921, 211908, 78340, 1810, 164736, 153873, 35894, 86624, 112191, 119813,
    73246, 77355, 111816, 90168, 18265, 195429, 82458, 137414, 35690, 42066, 1261, 67672, 34391,
    19644, 22750, 127913, 31847, 141786, 1318, 67846, 26286, 77215, 126994, 199069, 30167, 7380,
    32050, 201365, 67950, 57062, 109016, 70969, 146055, 73253, 168852, 35966, 35392, 24663, 27169,
    212980, 105583, 69349, 103867, 79574, 154631, 73913, 176091, 77508, 8237, 40947, 69614,
    175015, 106598, 180467, 3899, 36758, 151492, 185145, 197453, 54322, 107134, 21233, 156465,
    11324, 187333, 212058, 161377, 44407, 129242, 75821, 143271, 45644, 183725, 218326, 199607,
    29574, 84871, 124456]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [24148, 23492, 17100, 5505, 13565, 103307, 60445, 33799, 90626, 39750, 23932, 39712, 52823,
    39866, 59745, 197462, 139595]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [23492, 19393, 13586, 187361, 60445, 90626, 23932, 86126, 67770, 165798, 183418, 94693, 39866,
    54649, 52823, 80231, 87294, 145779, 31984, 56368, 174406, 59745, 20609, 124271, 139978,
    189811, 197462]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [23492, 13586, 22555, 187361, 103307, 39417, 86126, 181605, 183418, 961, 168987, 29947, 33799,
    52823, 189683, 80231, 145779, 31992, 20609, 124271, 41529, 139978, 9469, 191699, 60396,
    157266]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [23492, 24148, 13586, 103307, 90626, 39750, 23932, 961, 131369, 33799, 46442, 52823, 80231,
    102183, 72583, 59745, 20609, 124271, 73807, 19181, 197462, 143132, 157266, 45821]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [23492, 45984, 55396, 13596, 17196, 5529, 33675, 60429, 94621, 25503, 49306, 77912, 111242, 124,
    21520, 103307, 5614, 71877, 92138, 84987, 21653, 60860, 17698, 17599, 71516, 153746, 167904,
    6293, 181605, 17369, 131071, 25818, 39377, 21998, 39417, 32617, 33799, 72013, 19812, 195201,
    186097, 71945, 52892, 35014, 39335, 76687, 77859, 61006, 38863, 850, 961, 80231, 66161,
    175970, 19181, 80275, 34744, 189683, 145779, 177248, 67846, 1810, 56668, 73246, 153304,
    139412, 96579, 24143, 9469, 141061, 46442, 47166, 71563, 5856, 5928, 61147, 5965, 1318, 31992,
    59727, 131369, 119757, 124974, 108995, 164736, 125020, 166720, 102183, 72583, 81970, 20609,
    52670, 67950, 119813, 60724, 42122, 124271, 20817, 82567, 109140, 30095, 103433, 105583,
    61548, 98931, 69383, 79574, 86833, 73639, 35690, 165236, 170852, 120192, 168591, 116145,
    175015, 91886, 53870, 180467, 3899, 117469, 84167, 177909, 18600, 129242, 113212, 182631,
    157266, 183725, 206584, 218326, 199607, 157349, 134067, 45821, 84871]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [30710, 13546, 52479, 100, 22555, 52823, 46103, 21601, 30776, 31549, 39750, 19586, 96541,
    130983, 41643, 42066, 34639, 78118, 111504, 67672, 5949, 171062, 56107, 87294, 32083, 119590,
    35894, 57315, 212980, 195429, 87043, 139978, 8237, 40947, 69614, 196089, 195702]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [144115, 30710, 101210, 52479, 13546, 32490, 13657, 5505, 59598, 19574, 187361, 52823, 125784,
    22555, 103370, 22560, 111218, 25554, 21601, 78118, 91325, 67672, 96541, 56107, 34866, 131695,
    212980, 82458, 26958, 56973, 40947, 42066, 60396]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [144115, 30710, 17076, 52479, 121219, 101214, 32490, 13657, 59598, 19574, 187361, 22555, 22560,
    60678, 33977, 125784, 56585, 61070, 78118, 81721, 46746, 96541, 34866, 40219, 98843, 56973,
    42066, 103500, 60396]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [144115, 101210, 121219, 32490, 13657, 108945, 22304, 59598, 23533, 19574, 187361, 61070,
    125784, 22560, 60678, 33977, 171062, 56107, 56585, 19115, 35654, 30776, 1056, 5949, 81721,
    24396, 40219, 7094, 131687, 98843, 121412, 26958, 56973, 87897, 103500, 52454]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [24148, 55396, 134130, 33675, 5529, 21528, 33799, 38757, 22107, 5614, 71877, 46103, 17214,
    49306, 103307, 33966, 23533, 50874, 55778, 21601, 134406, 18839, 13741, 850, 101250, 5949,
    19586, 14345, 25818, 34744, 961, 61147, 46746, 56107, 52892, 90764, 55907, 90565, 25279,
    13797, 17729, 79121, 49696, 21584, 76687, 39750, 111504, 50927, 34391, 41643, 13938, 34644,
    38921, 35014, 169016, 166720, 32083, 127320, 78430, 153304, 98830, 103897, 3296, 46442, 71563,
    130830, 161507, 40141, 7676, 72591, 92716, 141600, 82094, 60724, 150606, 87536, 41263, 64039,
    105583, 115849, 77508, 35690, 150042, 50377, 1446, 92826, 81259, 24568, 20563, 32050, 102183,
    72749, 14770, 119590, 98678, 56298, 73159, 17870, 41669, 41071, 57062, 115680, 85944, 90168,
    35392, 124271, 9591, 15804, 3143, 27484, 131764, 55568, 73404, 87583, 163072, 109140, 114716,
    67344, 69383, 140847, 87043, 19181, 35654, 186172, 54461, 154742, 109571, 176166, 208029,
    142444, 172412, 202092, 185145, 178753, 215339, 182160, 126556, 43581, 127849, 10727, 163689,
    21233, 44094, 104965, 172686, 160448, 212058, 215760, 81572, 75526, 117469, 103500, 208167,
    200458, 212779, 68319, 65138, 204718, 38319, 199607, 200704, 134067, 105150, 186384]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [19380, 13555, 25155, 97282, 134169, 100, 124, 134217, 60429, 130764, 46156, 50907, 13744,
    130513, 111557, 101328, 54047, 62916, 19656, 52479, 21561, 23584, 168981, 143622, 180220,
    141061, 50894, 90054, 136973, 167903, 101435, 34318, 22660, 203773, 59571, 67674, 46670, 655,
    111488, 87208, 81474, 19059, 56237, 189701, 211908, 25280, 22357, 201367, 36371, 150181, 864,
    23932, 33417, 186097, 108921, 193400, 198027, 180199, 31866, 59745, 183132, 86624, 15240,
    67950, 73246, 72921, 35943, 168852, 35445, 60611, 119949, 2766, 195429, 154631, 8237, 139739,
    208950, 45644, 140486, 84871, 108825]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [45984, 17369, 33683, 77912, 134217, 25503, 130764, 100, 33752, 85629, 92138, 141061, 71945,
    72013, 111557, 21561, 6260, 637, 124, 56049, 39324, 39417, 186097, 144959, 39287, 101488,
    6795, 39377, 34318, 59571, 130513, 50894, 168981, 147861, 18265, 150181, 101435, 33417, 19059,
    108921, 211908, 1810, 31866, 203773, 173901, 61006, 23584, 25850, 5856, 15527, 7592, 56237,
    47777, 126994, 78340, 199069, 26199, 7380, 125020, 153873, 59745, 201365, 40293, 67950,
    119813, 109016, 146055, 73246, 67460, 54910, 168852, 24663, 49902, 195429, 186749, 103867,
    79574, 154631, 137435, 86833, 41607, 151492, 192124, 19255, 196089, 139739, 143132, 45644,
    157349, 84871]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [23492, 13596, 25503, 17369, 60429, 61070, 38810, 13746, 124, 39324, 22304, 33977, 39377, 84987,
    195201, 39417, 101488, 114798, 113762, 61006, 153184, 25550, 1261, 5856, 136973, 193400,
    24396, 141061, 80275, 86547, 131369, 1810, 40190, 125020, 40219, 56668, 103966, 153873, 22357,
    77846, 52670, 201365, 32796, 186681, 35591, 103433, 98843, 134334, 98931, 79574, 56973, 86833,
    163964, 218387, 11970, 89249, 184220, 113178, 113212, 206584, 45821, 84871]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [19380, 13596, 153572, 17369, 46156, 33683, 134169, 100, 13746, 60429, 25550, 50907, 85629,
    101328, 23966, 113762, 19656, 52479, 153184, 90054, 62916, 144959, 39417, 168981, 101488,
    39377, 150181, 113733, 39324, 136973, 79162, 38810, 60860, 180220, 162169, 167903, 21754,
    150441, 127815, 46877, 35591, 130799, 864, 54047, 111441, 79148, 22660, 33417, 40477, 193400,
    198027, 56668, 103966, 24430, 22357, 59745, 77846, 52670, 36371, 67460, 140785, 175599, 30238,
    150805, 186681, 206521, 14869, 134334, 98931, 61589, 56973, 86833, 24143, 112596, 36765,
    151498, 77563, 4185, 203577, 221185, 220461, 193788, 104463, 84871]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [21528, 5529, 60429, 31495, 33675, 13537, 140024, 17196, 55396, 23504, 13596, 81775, 33683,
    50874, 85629, 31549, 5614, 103307, 33966, 13741, 13657, 17369, 111242, 80194, 23533, 33799,
    33932, 32490, 79102, 61070, 5756, 59614, 153184, 13797, 19484, 46442, 49270, 81721, 50377,
    71563, 17457, 67596, 34744, 55915, 52899, 1592, 72198, 130830, 150277, 39800, 39168, 22735,
    589, 105174, 25818, 167848, 61309, 864, 34644, 59676, 961, 22140, 17599, 108945, 80183, 33977,
    153746, 39324, 31817, 6485, 76687, 137060, 174765, 1261, 17729, 111441, 709, 60479, 39667,
    141700, 34438, 91325, 154534, 51055, 81871, 51129, 61147, 79121, 140057, 125784, 1040, 1202,
    79148, 54558, 97532, 113762, 5949, 21754, 145298, 203362, 78279, 53108, 176664, 141787, 1318,
    1628, 105267, 67846, 22901, 98568, 98584, 155569, 7676, 72749, 119590, 31984, 63012, 92598,
    162778, 47727, 2399, 63162, 177248, 7557, 143638, 90551, 136584, 177287, 24396, 72591, 98179,
    8585, 162275, 51410, 64039, 158768, 69383, 187457, 8914, 166718, 56973, 82499, 24847, 54461,
    24143, 190520, 40363, 63336, 131299, 94754, 124960, 78288, 175467, 72760, 66286, 77846, 52670,
    14796, 140771, 150606, 49861, 95325, 73301, 36003, 2592, 96355, 85157, 73364, 63569, 41263,
    186731, 219763, 173585, 30060, 80323, 69009, 162189, 80350, 26849, 141281, 27245, 163152,
    73807, 153304, 96921, 181020, 162317, 41574, 15494, 98508, 47244, 98552, 76949, 1508, 125020,
    40219, 72448, 56668, 81259, 40683, 59940, 155529, 115680, 60724, 67460, 20674, 129820, 21776,
    82269, 148054, 56792, 27471, 41204, 52681, 53404, 102242, 57158, 131764, 87581, 155885, 15324,
    91227, 145633, 20384, 8715, 3168, 31127, 73448, 80821, 30068, 41483, 98843, 64301, 67344,
    98931, 137421, 8190, 169078, 19181, 73184, 159500, 78430, 145032, 51373, 9257, 63651, 26521,
    14869, 109140, 209824, 159086, 15991, 187542, 218309, 91790, 57624, 181874, 96489, 71115,
    168591, 128243, 119299, 69789, 99253, 55149, 198182, 197308, 128587, 199143, 198909, 3664,
    64787, 222790, 104833, 88360, 93441, 106610, 211214, 64986, 43280, 191475, 109571, 208029,
    83192, 172412, 218400, 179606, 85272, 146730, 83331, 19247, 163650, 200887, 193758, 211121,
    4434, 85962, 132911, 99794, 218561, 107101, 28575, 202158, 167215, 74601, 74642, 104932,
    188151, 104965, 213365, 112908, 218095, 44124, 193332, 172686, 48615, 155301, 83749, 222920,
    156653, 89153, 163964, 133220, 28855, 75340, 164075, 172799, 110416, 121668, 218814, 175910,
    5157, 117444, 187217, 94489, 177909, 179424, 75697, 103500, 113212, 125601, 107940, 5427,
    143207, 5479, 196309, 170919, 84463, 124003, 175335, 119443, 203271, 24995, 45337, 59244,
    175732, 152665, 52736, 68418, 218019, 117709, 121680, 81453, 133939, 118698, 221992, 195577,
    67169, 129464, 202748, 185904, 114641, 216187, 175372, 157341, 122589, 173956, 148334, 25380,
    200324, 45821, 129512, 101085, 54476, 53180, 202244, 173827]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 2, -1) (1, 0, 1) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [134130, 96614, 49306, 38757, 134736, 17313, 25454, 65881, 13746, 23795, 18789, 19431, 38810,
    19516, 90054, 153572, 31593, 68661, 153739, 55741, 55745, 54252, 22304, 33843, 25550, 39692,
    67579, 134799, 97685, 78150, 70919, 52892, 91206, 39529, 54571, 34056, 213661, 78859, 85760,
    111256, 183457, 14345, 39304, 101250, 24302, 90565, 76696, 1108, 34129, 49412, 101293, 24213,
    56105, 25206, 54047, 5897, 50937, 167903, 150224, 96708, 39750, 824, 14078, 24205, 72379,
    56147, 97650, 39377, 38900, 17549, 162169, 451, 39417, 19679, 120852, 54106, 104661, 91686,
    111649, 82135, 125899, 167939, 34805, 76916, 62629, 111504, 76866, 92079, 1342, 52592, 92650,
    96264, 62104, 95505, 161507, 79196, 79251, 26197, 171980, 98247, 186455, 35014, 51558, 187417,
    2369, 49760, 92419, 24556, 8308, 41643, 55565, 136136, 166720, 22471, 92400, 22357, 31775,
    46972, 63031, 72670, 52848, 85944, 162079, 36489, 3143, 26793, 51427, 131471, 67280, 186656,
    186681, 2174, 72950, 87671, 87467, 66503, 153963, 141203, 41398, 178510, 20888, 171159,
    121412, 153604, 40897, 87043, 66576, 54443, 8934, 77508, 49628, 55088, 24328, 49523, 32844,
    1810, 40190, 108995, 97765, 125496, 56490, 104805, 25297, 129942, 7466, 20218, 15107, 73159,
    59763, 35303, 111799, 137603, 8006, 73695, 119829, 79439, 129607, 2003, 126060, 63957, 175599,
    30238, 15285, 131790, 64142, 104819, 14851, 98334, 134334, 140847, 9439, 68156, 91719, 60146,
    131867, 142069, 127957, 222224, 137678, 208459, 69493, 174958, 222341, 177437, 42568, 111312,
    106283, 123161, 82949, 189933, 151212, 99377, 106563, 88410, 213732, 106699, 10504, 181431,
    16195, 73990, 36765, 142444, 202092, 182160, 77563, 86098, 214667, 186082, 91953, 136717,
    77614, 205002, 50715, 44094, 54351, 218438, 218458, 37455, 110985, 184220, 117469, 107913,
    113163, 100635, 100776, 80488, 213355, 143284, 217603, 210786, 218957, 201298, 76191, 161029,
    199520, 111156, 108428, 211587, 52454]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [24148, 33663, 25395, 55380, 134169, 110153, 356, 17179, 18689, 31518, 101328, 46080, 126866,
    90781, 154934, 130799, 34078, 121219, 29852, 53230, 25658, 127927, 17727, 38921, 72241, 24430,
    130741, 34333, 39075, 49696, 195201, 103634, 190538, 134406, 55471, 150441, 92826, 178540,
    35176, 40284, 63521, 27484, 206521, 8814, 181722, 14918, 88890, 199609]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [23492, 24148, 33663, 25395, 5540, 49169, 55380, 18689, 110163, 22560, 134783, 46566, 181601,
    121219, 71877, 154934, 80275, 80229, 24430, 59598, 17727, 20060, 850, 34333, 72109, 70819,
    195201, 136973, 141061, 38921, 139920, 40235, 201365, 77355, 18188, 103433, 61548, 213989,
    182631, 206584, 168312]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [33663, 49169, 25395, 144115, 110163, 110460, 61762, 46174, 126844, 49159, 110153, 19463, 22560,
    59598, 72187, 33789, 25418, 154934, 46566, 72013, 71536, 181601, 39335, 85088, 5645, 72109,
    195201, 103634, 150250, 80229, 101443, 50964, 46117, 17727, 20060, 6041, 19814, 34706, 150095,
    53230, 155399, 60871, 90522, 17753, 26305, 78190, 190538, 144800, 71849, 13671, 61012, 61006,
    29852, 54649, 26090, 5918, 31799, 149003, 150067, 80528, 78163, 168430, 40081, 51613, 199069,
    98640, 120942, 40235, 159398, 40992, 26232, 72776, 82073, 77355, 54910, 32125, 135713, 180319,
    95807, 155777, 18188, 122175, 36511, 2757, 125040, 150805, 90667, 111591, 103856, 61548, 2233,
    73639, 54504, 189891, 146717, 217436]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [33663, 144115, 17179, 110460, 18689, 356, 110153, 49159, 101328, 46081, 46160, 61025, 90781,
    13872, 50333, 59598, 19463, 126866, 29852, 33884, 130741, 25575, 53230, 155399, 71538, 72241,
    78190, 23724, 72109, 890, 195201, 168430, 39335, 80229, 190538, 17881, 5645, 13913, 55778,
    34338, 25658, 447, 111829, 144800, 95807, 24662, 71849, 66445, 46117, 13671, 54649, 26090,
    134406, 55471, 5918, 31799, 150067, 49696, 39279, 103634, 171081, 130887, 150250, 61192,
    150441, 26305, 51603, 193395, 40235, 7453, 35176, 72776, 122672, 34999, 15702, 92706, 77355,
    87536, 32125, 135713, 112049, 60621, 56840, 49878, 142012, 125040, 111591, 2233, 30869, 40915,
    168562, 209738, 201058, 158857, 81578, 184224, 94502, 124575, 84500, 217436, 29544, 199609,
    139203]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [23492, 45984, 33663, 144115, 25395, 49169, 5540, 13842, 101214, 134783, 68661, 65881, 126866,
    187361, 55741, 134736, 49306, 25418, 110163, 22560, 19516, 6293, 121219, 61006, 55745, 141061,
    17313, 19431, 72187, 181605, 90054, 101293, 103635, 59598, 22304, 33843, 61055, 24205, 80229,
    38825, 60860, 60871, 183457, 126844, 19574, 17727, 80275, 1108, 168430, 78148, 50937, 39417,
    39335, 39608, 50964, 31326, 77859, 19812, 52892, 72109, 35014, 31799, 70819, 195201, 40235,
    171980, 73534, 121412, 54443, 73639, 850, 47166, 17753, 20496, 56585, 7259, 26257, 56368,
    76916, 34866, 1810, 119757, 135836, 166720, 131255, 73159, 77340, 77355, 85944, 41130, 180319,
    155777, 63521, 134334, 61548, 77508, 49628, 9469, 82743, 117469, 84167, 192158, 182631,
    206584, 218345]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [21653, 5731, 154934, 17076, 96614, 17698, 38863, 56107, 38810, 71516, 46566, 54106, 55380,
    34333, 34391, 60483, 139920, 62104, 97765, 171696, 103433, 73059, 55088, 204123, 156858,
    52454]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [30710, 94621, 21653, 52479, 18789, 54252, 77912, 92138, 17076, 124, 17698, 71516, 5739, 55380,
    38863, 34333, 149003, 54106, 186097, 67835, 62104, 66161, 171696, 103433, 156858, 127714]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [49293, 18789, 77912, 61860, 92138, 5731, 17076, 171679, 195801, 111218, 38810, 17698, 73072,
    55380, 60483, 34782, 71516, 46887, 180254, 44902, 94593, 89917, 119033]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [17076, 18789, 46117, 96614, 38810, 14227, 149003, 150067, 46566, 171679, 54106, 56107, 62104,
    46887, 97765, 125496, 55088, 3357, 44902]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [33663, 144115, 30710, 49159, 61762, 46174, 110153, 46081, 187361, 126866, 33789, 17513, 134736,
    101214, 38810, 72187, 33260, 19431, 59598, 111218, 49293, 22560, 5723, 68661, 126844, 17313,
    72015, 61006, 90054, 31593, 6293, 130741, 29733, 33237, 23795, 25206, 1108, 65909, 6175,
    181605, 18789, 55745, 62629, 826, 77885, 25621, 124690, 34129, 78863, 149286, 134203, 6041,
    70819, 101293, 24205, 150250, 97650, 46117, 1226, 78150, 71536, 162169, 39417, 24302, 97428,
    39335, 54514, 50438, 39377, 80671, 77859, 19812, 47166, 19714, 155399, 34782, 154956, 78163,
    101250, 17757, 85088, 183461, 13671, 54649, 150095, 31799, 80215, 80229, 47220, 1413, 49567,
    199069, 40701, 166638, 82544, 2757, 25615, 53230, 136569, 168430, 68704, 119716, 145803,
    111649, 174070, 56585, 40474, 95505, 78190, 76916, 34866, 119757, 7754, 131255, 15702, 145900,
    145406, 32125, 20739, 146067, 180319, 2670, 112049, 2003, 122175, 131749, 71849, 2706, 35573,
    106013, 40897, 109055, 21005, 73639, 50807, 20060, 60483, 149003, 31300, 92650, 110778, 32844,
    40081, 115616, 1446, 26305, 51613, 90487, 207586, 46887, 1810, 135836, 120942, 55565, 40235,
    202477, 72776, 46972, 115632, 47362, 122672, 87507, 63031, 73159, 98247, 52848, 51689, 36458,
    54910, 121856, 112027, 141860, 1948, 36075, 27169, 9591, 18188, 63957, 73351, 98747, 150805,
    90667, 69002, 66529, 134334, 141966, 61565, 30869, 91719, 51525, 77528, 9469, 54504, 71866,
    66673, 173993, 189891, 52043, 189016, 73957, 202092, 185145, 146717, 205288, 216508, 91953,
    206655, 200162, 99995, 11340, 185396, 37280, 62476, 154069, 91985, 124897, 172990, 104394,
    38337, 219167, 143284, 139800, 178079, 70324, 52990, 215940, 108747, 119033]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [49169, 49306, 110163, 19516, 50296, 55741, 154934, 54658, 24213, 71977, 70919, 14345, 90565,
    60575, 77896, 34078, 166026, 82137, 92419, 144800, 154277, 51427, 96614, 153572, 31674, 14227,
    34706, 35014, 39080, 568, 72148, 56368, 15599, 111781, 36224, 49628, 50333, 31326, 17549,
    5897, 150224, 113810, 54106, 1342, 26256, 98640, 190538, 125979, 85944, 109258, 135713,
    146013, 95807, 126060, 131790, 40952, 163201, 219946, 110985, 220670, 117469, 213355, 140250]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [45984, 158130, 5540, 180221, 134783, 65881, 49306, 17076, 19516, 110163, 49169, 34054, 14345,
    81793, 14227, 96937, 55380, 31326, 141061, 31674, 6126, 73534, 49628, 195801, 56155, 113810,
    56368, 92419, 96987, 146013, 36224, 69597, 106955, 117469, 89917]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [45984, 158130, 180221, 134783, 49169, 50296, 154934, 6320, 23723, 33753, 31509, 14345, 70707,
    31674, 14227, 56028, 96937, 29898, 46420, 111781, 31326, 26090, 56186, 6126, 95522, 190538,
    50333, 59570, 21925, 134994, 150224, 113810, 56368, 98640, 96987, 96897, 72620, 48069, 217465,
    117469, 217603, 124647]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [25155, 19463, 31509, 50296, 154934, 46420, 6320, 31326, 14227, 70919, 56186, 14345, 92345,
    19762, 60575, 77896, 153572, 59570, 31674, 95522, 111781, 70707, 33533, 26090, 155331, 40382,
    91682, 190538, 96897, 144800, 36224, 50333, 21925, 134994, 150025, 62047, 81185, 17549, 24523,
    90469, 150224, 1342, 118152, 98640, 18921, 85944, 109258, 135713, 95807, 115813, 51427, 2237,
    48069, 40952, 217071, 217465, 143848, 181315, 140250, 118755]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [33663, 144115, 134130, 49159, 50296, 110153, 110460, 46160, 13746, 96614, 46081, 61012, 17513,
    90054, 31593, 153572, 19431, 126866, 54252, 59598, 19463, 50333, 38810, 22304, 17313, 25550,
    33260, 150025, 183461, 5645, 56105, 130741, 72109, 154934, 19814, 90469, 166026, 78863, 18789,
    25206, 150067, 101250, 124690, 39417, 103634, 39377, 60575, 20060, 162169, 14345, 447, 168430,
    39335, 150224, 80229, 23795, 46117, 1108, 24523, 50937, 451, 24302, 167903, 90565, 34164,
    155331, 826, 38900, 53230, 155399, 31799, 150250, 97650, 18052, 78190, 13671, 6041, 62629,
    25615, 26090, 134406, 54047, 71536, 111649, 95505, 135787, 141827, 144800, 17881, 34706,
    70919, 17549, 60483, 1342, 47220, 91682, 1386, 118150, 174070, 40081, 161507, 35109, 189700,
    126958, 51613, 98640, 76916, 190538, 129942, 7466, 128421, 51689, 8006, 109258, 135713,
    180319, 23034, 2670, 95807, 24662, 166638, 71849, 2706, 105703, 66445, 51427, 134334, 141966,
    2233, 2930, 48069, 55088, 40952, 46516, 92620, 26256, 102035, 26305, 111754, 24556, 14704,
    40190, 108995, 56490, 40235, 22471, 104805, 35176, 72776, 20218, 122672, 26464, 15702, 52848,
    35321, 111781, 137603, 72921, 85944, 87538, 73695, 32125, 20739, 146067, 112049, 56840, 27169,
    126060, 63957, 175599, 125040, 26911, 111591, 174084, 103856, 20403, 40897, 27318, 61565,
    68156, 30869, 168562, 91719, 24796, 127957, 163201, 209738, 181865, 69692, 66673, 174958,
    116229, 73957, 201058, 202092, 217765, 146717, 77563, 116751, 144771, 172462, 172553, 177680,
    200162, 11341, 179786, 11385, 91985, 109784, 188185, 11895, 204491, 184220, 220670, 18528,
    209371, 208905, 100776, 84500, 213355, 125237, 190439, 140250, 201298, 117679, 217436, 29544,
    45797, 139203, 103256, 108747, 153082, 108780, 113720]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [134826, 61762, 5560, 17179, 29852, 101328, 90633, 55745, 13886, 153739, 55741, 19826, 23724,
    101293, 13913, 31327, 39692, 67622, 55565, 96897, 122175, 186664, 33843, 111504, 52892, 890,
    104661, 62049, 92419, 40504, 125953, 215217, 135853, 136136, 166720, 51320, 34999, 145900,
    162079, 60621, 49878, 2003, 142012, 3143, 153604, 184224, 172990, 109920, 135558]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [17179, 61762, 31509, 134736, 72187, 49306, 49293, 110163, 72015, 13886, 111218, 19516, 29852,
    126844, 25418, 33789, 60860, 55745, 68661, 55741, 171679, 101293, 22560, 134203, 77885, 34129,
    17257, 33843, 5723, 61006, 52892, 890, 97428, 92419, 207586, 34866, 122175, 186656, 21005,
    149003, 154956, 78163, 181601, 24205, 17753, 101443, 31300, 92650, 199069, 41643, 1810,
    125494, 55565, 136136, 63031, 145900, 36458, 155777, 2003, 3143, 63595, 2757, 150805, 90667,
    66576, 54443, 73639, 49628, 9469, 117469, 113163, 143284, 114639, 206972]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [134826, 61762, 5560, 17179, 30710, 72187, 72015, 49293, 111218, 31509, 22560, 126844, 59570,
    5723, 13886, 90633, 5692, 31327, 77885, 92345, 34129, 19762, 101293, 61006, 134992, 55745,
    34245, 6647, 145803, 95522, 96897, 40701, 122175, 101214, 1226, 890, 5923, 149003, 39080,
    25621, 78163, 101443, 67622, 68704, 40504, 199069, 207586, 34866, 55565, 135853, 145900,
    141860, 36075, 2003, 150805, 90667, 66529, 43497, 172990, 135554]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [134826, 61762, 5560, 17179, 30710, 49293, 101328, 31509, 29852, 90633, 90908, 13886, 19826,
    23724, 126863, 5723, 5923, 149003, 92345, 5692, 13926, 77885, 17602, 34245, 67622, 95522,
    96897, 103392, 122175, 186664, 31327, 1226, 890, 66094, 39080, 101443, 40504, 125953, 215217,
    135853, 7815, 145900, 176835, 60621, 207745, 49878, 2003, 2048, 150805, 66529, 43497, 172990,
    157004, 135558, 180893]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [17179, 60429, 140024, 17198, 144114, 134130, 17256, 153572, 5665, 85621, 17285, 101328, 46160,
    61012, 38810, 46187, 67579, 17310, 153739, 90054, 96614, 130741, 86117, 55712, 13913, 19463,
    50855, 90781, 154934, 140045, 153184, 31593, 29852, 61070, 29825, 71961, 136417, 5756, 135016,
    5918, 24328, 5897, 38951, 34338, 46727, 25615, 34520, 53230, 13942, 6604, 150224, 39377,
    55471, 38965, 50937, 24302, 55931, 81842, 72241, 113762, 21584, 56105, 25856, 165137, 6478,
    130887, 824, 38900, 134406, 1569, 114814, 34079, 39324, 17573, 55915, 103634, 31031, 150306,
    175567, 33977, 17476, 17629, 79148, 97650, 164694, 62690, 17549, 31799, 61147, 22140, 111443,
    80183, 447, 68773, 26090, 34744, 1202, 14345, 18828, 113755, 39705, 130155, 76916, 119757,
    97007, 108995, 76949, 47814, 27023, 21754, 150441, 161507, 53108, 15611, 2416, 24556, 215219,
    46877, 7371, 53259, 124960, 40190, 1510, 103842, 22357, 14770, 105841, 40683, 61192, 49523,
    62049, 63336, 125899, 131299, 56393, 40488, 59914, 14691, 135129, 148682, 1832, 56477, 174805,
    72475, 22471, 35176, 7815, 77846, 67875, 73203, 32125, 36003, 176835, 91369, 24662, 49878,
    41204, 51831, 27235, 68086, 46792, 190520, 63012, 7169, 47244, 91682, 30136, 14623, 136584,
    1446, 124202, 50563, 215539, 98978, 178540, 24441, 81970, 98998, 54892, 15241, 154193, 139366,
    78410, 82389, 77330, 124253, 78440, 168394, 119829, 73301, 24639, 40747, 144800, 115979, 8585,
    8601, 68060, 17881, 102242, 3143, 36140, 51427, 141163, 186681, 197946, 82296, 109321, 99135,
    68078, 119204, 164809, 141203, 141936, 155642, 171159, 112095, 41541, 114716, 24777, 181722,
    2930, 27318, 98516, 56973, 32987, 40344, 26124, 197128, 47729, 118150, 202056, 66103, 46944,
    31880, 36371, 78205, 114862, 73259, 115694, 72921, 8006, 162079, 135713, 140785, 112049,
    142012, 9591, 95812, 126060, 51410, 41218, 30238, 26812, 93096, 148750, 66469, 71735, 186664,
    155885, 63651, 67318, 66503, 131527, 24707, 26503, 96086, 26911, 68111, 102389, 157559, 73573,
    47616, 69374, 131587, 153604, 63776, 20403, 137421, 103897, 2233, 161242, 67473, 174921,
    63831, 82112, 63162, 57001, 66160, 77024, 87538, 145032, 2540, 114003, 105703, 63601, 64187,
    98876, 49975, 68156, 69092, 136122, 68170, 3012, 69442, 221631, 208459, 163201, 210341,
    218309, 27603, 211788, 156006, 161891, 209070, 203027, 184910, 181865, 9848, 96469, 57624,
    112344, 66669, 9914, 32993, 219116, 218840, 172096, 175721, 127030, 183849, 146291, 116250,
    69865, 31179, 151181, 220957, 27866, 151212, 189942, 210577, 124804, 219015, 178658, 95719,
    146566, 157718, 165543, 106954, 202092, 182120, 179606, 128777, 43509, 77563, 74189, 179622,
    139497, 43656, 186044, 86735, 10878, 172462, 208355, 78046, 104159, 107051, 208089, 218550,
    188232, 88737, 77614, 188134, 16357, 74465, 204403, 218563, 28575, 74482, 172553, 88870,
    44071, 107194, 11341, 179786, 11385, 37096, 44124, 54351, 4816, 85701, 199877, 160448, 155301,
    83749, 37232, 183077, 11559, 213771, 11612, 176351, 154069, 37455, 180634, 211385, 212548,
    50184, 220132, 107502, 44565, 141116, 125153, 201669, 154088, 168751, 167435, 143033, 107628,
    192353, 122732, 84043, 105048, 121668, 156751, 165293, 172833, 184580, 184220, 184224, 80476,
    199385, 33132, 164140, 96237, 133419, 157971, 141566, 189273, 85401, 204169, 212535, 153492,
    24976, 103500, 86475, 176975, 100654, 45008, 104375, 5427, 143207]
private theorem eq64c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [23872, 181147, 197570, 78699, 111052, 156905, 84364, 210140, 45214, 84384, 12577, 212779,
    216126, 59116, 84463, 45279, 59167, 154906, 135558, 164362, 203257, 210811, 133833, 206920,
    89757, 199520, 111156, 194070, 70485, 65583, 171495, 170941, 76219, 78793, 211587, 175372,
    218624, 45682, 182880, 13303, 202430, 213295, 181291, 186077, 25380, 23451, 84871, 17029,
    45881, 199641, 104531, 221558, 108759, 128094, 181296, 216853, 59530]
private theorem eq64c450 : m64c0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [13530, 17147, 5540, 32464, 13537, 13580, 62778, 19604, 71991, 46080, 153712, 78907, 13746,
    50874, 121749, 46214, 19558, 81761, 356, 46158, 68661, 141659, 33884, 90633, 55778, 23724,
    78259, 13872, 76450, 76427, 17513, 134169, 533, 52915, 39371, 61025, 29770, 97400, 101463,
    23976, 14512, 105156, 126907, 23966, 130799, 890, 54571, 71538, 493, 108901, 14035, 90565,
    97581, 31930, 59636, 25712, 124990, 80504, 101250, 39455, 144408, 39748, 46453, 31041, 144722,
    6196, 22571, 31267, 6041, 52892, 130948, 167903, 86151, 97685, 18865, 5992, 62991, 6095,
    46350, 127927, 199048, 122216, 9479, 129929, 169018, 51357, 183828, 157535, 178510, 23544,
    47181, 19586, 86587, 25818, 53052, 14973, 149528, 128415, 1364, 39920, 92792, 168841, 135252,
    90547, 162921, 141816, 125953, 7355, 85651, 34999, 188277, 15721, 41070, 150733, 51665, 26793,
    2123, 77425, 162189, 87051, 30408, 180258, 35642, 20453, 73654, 61315, 34644, 38921, 35014,
    49696, 60549, 92231, 104661, 194317, 59707, 92599, 135206, 111649, 2361, 40460, 39976, 204210,
    40086, 167939, 79196, 177283, 198027, 40569, 105446, 164842, 20546, 119800, 154356, 51619,
    32050, 102183, 122673, 143731, 111781, 59958, 68892, 115857, 20281, 92706, 61458, 63898,
    81302, 155547, 150606, 85944, 81546, 98704, 141901, 54260, 66423, 161190, 41262, 163011,
    55568, 105722, 41307, 35593, 82316, 71775, 131483, 101868, 47996, 124274, 102426, 15475,
    40923, 27512, 71059, 24847, 54460, 55092, 48125, 131939, 102542, 207164, 197225, 99241, 88071,
    177505, 187606, 106308, 187621, 142349, 190018, 172338, 154427, 201480, 212944, 142474,
    206782, 102812, 167215, 191183, 175119, 130094, 28717, 163964, 129062, 138716, 31412, 121950,
    162055, 100387, 75484, 147244, 176563, 115174, 199414, 187943, 38077, 100778, 180815, 59034,
    59097, 205988, 204720, 152806, 76233, 183306, 161101]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [24148, 49192, 19380, 81616, 25199, 110460, 81506, 17362, 81497, 100, 6375, 174765, 13761,
    62534, 97557, 5949, 14398, 18689, 61132, 24205, 34269, 33807, 254, 141061, 6052, 54804, 34782,
    62951, 19863, 33416, 98309, 118209, 32515, 71918, 31534, 18850, 945, 127886, 162894, 101499,
    97743, 62007, 15189, 56716, 159530, 53490, 122946, 73808, 109987, 5366, 79904, 181221, 108813]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [21528, 19380, 18689, 25199, 49306, 13761, 13741, 81506, 38757, 111256, 174765, 62534, 59589,
    33807, 5949, 52836, 162894, 24205, 64039, 50835, 55741, 14119, 25206, 54047, 14303, 49403,
    76687, 41643, 54804, 1261, 67844, 76988, 81259, 111797, 118168, 119931, 71007, 64225, 77458,
    174123, 42324, 110688, 189824, 177437, 172412, 28915, 109987, 60816, 23269, 164635]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [161529, 5560, 5619, 13741, 23795, 111256, 18789, 59589, 19431, 6375, 5645, 33807, 55741, 52836,
    17599, 25206, 62786, 20066, 61132, 34269, 14932, 76743, 34782, 14303, 7676, 40504, 41643,
    20690, 64039, 40771, 908, 17982, 130942, 54047, 150067, 81725, 118108, 68655, 67844, 189717,
    47796, 77219, 76988, 145663, 135853, 81259, 72591, 118168, 122963, 53542, 2129, 20924, 101948,
    41563, 118209, 153382, 177437, 172412, 219140, 213365, 28915, 173237, 60816, 23269, 178106]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [24148, 97282, 25199, 13761, 110460, 81506, 5560, 17362, 19431, 6375, 59589, 71918, 33416,
    34782, 61132, 34269, 68655, 101286, 145017, 53542, 40771, 98309, 118209, 14932, 1217, 62629,
    52836, 49473, 76743, 61094, 127886, 77936, 7676, 18921, 97743, 77219, 76988, 145663, 135853,
    145886, 105358, 77044, 56716, 41081, 20690, 109303, 159530, 122963, 101854, 126109, 73808,
    41563, 168959, 79679, 5366, 173237, 201768, 164500, 108813]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [55396, 153141, 13537, 21528, 13596, 31495, 19604, 38757, 46158, 50874, 13746, 135030, 76454,
    59614, 103307, 13741, 33884, 356, 49306, 65881, 23795, 134169, 61025, 23533, 33932, 55741,
    13872, 25550, 68661, 31549, 33843, 207, 55778, 39692, 79121, 23766, 24205, 18789, 97685,
    101250, 25575, 31930, 30751, 49412, 25818, 119075, 97581, 49270, 54047, 130830, 54571, 80214,
    209815, 39231, 76687, 130799, 1261, 52892, 35014, 17729, 127927, 39417, 122216, 62629, 961,
    46406, 46350, 167903, 6485, 111256, 24127, 22501, 39750, 25206, 5949, 19586, 130948, 118962,
    25658, 86587, 6182, 90565, 127815, 24430, 890, 1108, 49696, 6568, 162921, 41643, 51619, 85651,
    72591, 51357, 64039, 186651, 104819, 186455, 178510, 47996, 66576, 111504, 34644, 53052,
    135206, 2399, 67844, 1424, 167939, 7676, 87354, 76988, 72448, 136136, 81259, 140771, 60724,
    56840, 26793, 53555, 87128, 219763, 77439, 162189, 71007, 9371, 153304, 109140, 8914, 98508,
    73662, 50377, 164679, 136005, 104661, 187417, 111649, 26137, 198027, 94754, 47796, 32050,
    77263, 102183, 122673, 40284, 102197, 85046, 20281, 111797, 51665, 92706, 137603, 85944,
    127019, 109271, 121327, 95325, 66310, 32110, 212980, 96355, 73364, 66423, 57158, 2748, 78452,
    206521, 173585, 72950, 71775, 153963, 101868, 41398, 131545, 69322, 120143, 98843, 77458,
    87043, 93045, 54461, 24143, 219778, 208503, 211944, 177437, 99241, 128243, 69789, 42605,
    174489, 180372, 161691, 142349, 172338, 10504, 154427, 155124, 208029, 36765, 172412, 151498,
    60952, 203394, 127849, 180551, 201315, 74240, 213966, 135486, 102812, 88890, 148405, 83582,
    219140, 104965, 130094, 163964, 110985, 118515, 193105, 190307, 28915, 189242, 188505, 174281,
    123862, 208886, 94474, 205908, 177909, 44935, 179064, 84197, 171909, 175317, 124575, 38077,
    100776, 124589, 220364, 218957, 24995, 201298, 65315, 133939, 161020, 161029, 79901, 45594,
    76233, 173486, 65814, 79972, 207710]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [13530, 5540, 23504, 17147, 5529, 19380, 18689, 90633, 46214, 78907, 46080, 31267, 13761,
    141659, 81761, 90908, 33807, 59636, 124990, 80504, 23724, 153712, 23544, 19826, 31041, 134799,
    25712, 71538, 34056, 68655, 126907, 23966, 14119, 5992, 199048, 39652, 23976, 92231, 125953,
    119800, 15721, 41262, 157535, 102426, 69383, 30408, 46442, 71563, 38921, 6095, 154488, 144408,
    39884, 143669, 39976, 32860, 141816, 79196, 164842, 20546, 103392, 20581, 15107, 34999, 81546,
    161190, 41237, 35593, 69009, 8814, 87821, 40923, 71059, 42324, 110688, 165479, 165490, 190018,
    196045, 201480, 220461, 216329, 138716, 31408, 159216, 204720]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [33663, 13530, 24148, 19380, 5529, 55380, 31518, 18689, 55745, 33675, 46080, 23966, 19516,
    111242, 81775, 101448, 19431, 34056, 54106, 33807, 39304, 148975, 33683, 134799, 79162, 98588,
    78150, 71563, 39075, 81721, 154534, 153746, 39652, 141708, 23976, 24398, 92826, 190538,
    103966, 20546, 180199, 36489, 41263, 134334, 98931, 69383, 33966, 34333, 38921, 32860, 166720,
    59745, 73159, 63075, 41669, 73184, 81546, 63569, 105565, 8814, 96921, 33326, 190018, 158857,
    75056, 159216, 75697, 100666]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [23504, 5529, 161529, 5560, 18689, 33675, 33683, 80194, 90633, 55745, 110460, 110153, 81775,
    19431, 126866, 13657, 19558, 33799, 141659, 134799, 17457, 144922, 5645, 126907, 19484, 71538,
    19826, 148975, 23724, 32490, 153712, 34438, 81725, 20066, 153746, 105174, 31817, 39455,
    144722, 78190, 78288, 33966, 111242, 54649, 78150, 1243, 71563, 91325, 1040, 154534, 17599,
    127886, 68655, 39652, 150250, 125953, 190538, 56490, 36489, 63569, 186731, 80323, 80350,
    31041, 150067, 199048, 67622, 92622, 1351, 26305, 79192, 193395, 141827, 56668, 166720,
    103392, 7453, 66286, 121648, 52848, 73184, 20674, 21776, 105676, 95807, 60621, 71849, 41263,
    30272, 69009, 101854, 101615, 40771, 163152, 111591, 158768, 69383, 40915, 168562, 49628,
    119299, 202538, 158857, 218458, 172799, 173716, 89366, 172948, 100666, 108085, 84500, 157004,
    192387]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [13530, 17147, 161529, 33675, 5560, 33407, 90633, 46214, 71991, 19558, 31267, 33683, 153712,
    23966, 22571, 81775, 46080, 19431, 80504, 101435, 79996, 101448, 33807, 141659, 71538, 95440,
    150250, 90908, 39371, 5645, 46453, 52836, 39304, 144922, 19826, 39455, 76743, 59636, 17599,
    20066, 31817, 144722, 2361, 157535, 126907, 46442, 6041, 5923, 1040, 150067, 25712, 68655,
    61132, 148975, 135252, 26305, 125953, 121782, 15721, 41262, 101615, 40771, 163152, 23724,
    5992, 31041, 23544, 62991, 154534, 199048, 92231, 40460, 40504, 79192, 177287, 7355, 190538,
    104792, 135853, 103392, 119800, 178515, 150905, 20674, 81546, 71849, 105722, 35593, 2123,
    101854, 118184, 87821, 101948, 40923, 168994, 106308, 185020, 201480, 191183, 28717, 129060,
    172799, 81050, 218696, 187943, 113265, 204720, 152806]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [134826, 50296, 13537, 5560, 33675, 13596, 31495, 46117, 13671, 103307, 81775, 76454, 13746,
    5619, 19558, 90633, 32490, 50874, 13741, 23795, 126866, 33932, 25550, 13886, 13926, 23724,
    33884, 126907, 18789, 31327, 39474, 5645, 22571, 101250, 81871, 79996, 533, 71538, 80504,
    19826, 111256, 25206, 54047, 60483, 130546, 6231, 119507, 90763, 46436, 55965, 6041, 6737,
    5992, 207106, 150067, 108945, 126863, 90565, 144722, 137005, 46516, 130942, 52836, 23544,
    76743, 17729, 22635, 127886, 68655, 25818, 78863, 18052, 203362, 81725, 17599, 25712, 46350,
    144922, 90908, 78190, 80350, 110460, 62047, 33281, 50377, 17457, 67596, 890, 1108, 1040,
    24523, 62786, 199048, 31817, 2361, 67844, 9479, 190538, 76988, 20281, 124738, 73695, 60035,
    95807, 64039, 80323, 1164, 5923, 20066, 67622, 128507, 111649, 90547, 150421, 129929, 102035,
    32744, 40504, 26305, 57300, 141816, 125953, 79192, 51603, 141827, 18921, 47796, 1842, 81259,
    62007, 103392, 1558, 15702, 52848, 53483, 105676, 105535, 23034, 20776, 53555, 186651, 87128,
    2123, 8095, 101615, 40771, 14840, 14851, 153313, 62629, 31041, 61132, 14973, 39899, 18068,
    26137, 40460, 2399, 32844, 54730, 7676, 176664, 177287, 94754, 7355, 56490, 135853, 72448,
    96897, 145886, 104805, 7453, 105358, 85046, 34999, 183127, 41070, 150733, 51664, 92706,
    150905, 155529, 71594, 148700, 140771, 51689, 20674, 121856, 61911, 180319, 63510, 60621,
    56840, 2048, 71849, 2738, 42161, 63636, 30272, 72950, 162189, 101854, 150860, 85074, 98357,
    98843, 174084, 137623, 208503, 211944, 175765, 190553, 177437, 119299, 69789, 187621, 215526,
    185020, 93419, 142349, 71284, 202538, 154427, 112579, 77551, 155124, 179589, 36765, 223160,
    172412, 201058, 60952, 180551, 135486, 102812, 202158, 58295, 117185, 113040, 130102, 194758,
    160580, 44470, 44499, 144344, 11846, 223322, 163964, 129060, 172799, 218696, 28915, 147181,
    216875, 187071, 109920, 44935, 171909, 175317, 65264, 84500, 157004, 190439, 192387, 84551,
    201298, 45494, 166309, 108394]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [55396, 153141, 49159, 21528, 19604, 46214, 135030, 61025, 71991, 50354, 33407, 46158, 55778,
    39748, 31267, 49318, 13657, 34114, 14355, 97581, 39231, 134421, 6095, 14512, 144417, 34293,
    47996, 110153, 39692, 14932, 130799, 34644, 59636, 25658, 19765, 95440, 34269, 41643, 198027,
    51619, 26793, 77439, 178510, 52892, 34782, 19586, 95267, 134951, 6253, 148975, 154480, 104661,
    135206, 104792, 136136, 178515, 102183, 72591, 30002, 122918, 47434, 91735, 9096, 81546,
    98704, 53542, 136496, 2129, 71775, 98798, 118184, 186455, 180372, 161691, 212944, 10784,
    146957, 190307, 100387, 204720, 76233]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [23504, 55396, 153141, 49159, 21528, 5529, 61025, 46081, 80194, 33683, 23533, 17369, 59614,
    72198, 59598, 5692, 110153, 50333, 33799, 55778, 55741, 39750, 13657, 34114, 49412, 17313,
    134799, 130830, 25658, 135787, 17513, 39692, 1592, 166026, 92598, 47220, 26793, 186731,
    104819, 49270, 52892, 85760, 104661, 98552, 125020, 51320, 72591, 150606, 21776, 27433, 2003,
    131764, 125040, 186455, 178510, 40845, 103856, 174006, 161691, 191475, 154761, 203394, 110416,
    180070, 84744, 217436]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [33663, 55396, 21528, 49159, 30710, 150025, 5529, 33407, 23533, 72198, 59598, 5692, 17369,
    124690, 95657, 33683, 154956, 50333, 31509, 17513, 33260, 19814, 65975, 2706, 110153, 17313,
    13657, 34438, 144417, 47220, 166638, 186731, 49270, 14932, 33533, 6095, 95267, 34164, 115594,
    111754, 14704, 125020, 51320, 91735, 150606, 21776, 90163, 54930, 103856, 204522, 174006,
    191475, 154761, 146957, 11895, 12686, 124928, 217436]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [45991, 32464, 153141, 135030, 62778, 46399, 13580, 61025, 49159, 46081, 50354, 46214, 19604,
    39576, 50333, 46158, 122783, 33407, 49318, 65975, 150015, 97554, 1592, 34114, 130225, 96847,
    6095, 110153, 17313, 17513, 145733, 49473, 95267, 134951, 49392, 19765, 171677, 178515,
    178510, 59598, 33843, 111504, 34644, 66094, 34782, 14299, 125465, 104661, 134421, 207593,
    7684, 41643, 14718, 51320, 30002, 52670, 122918, 91735, 49611, 111829, 77096, 2129, 98798,
    158447, 20962, 155922, 204522, 180372, 136266, 146957, 187006, 12117, 100387, 124928, 76233,
    217436]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [134826, 17147, 32464, 13537, 13580, 5560, 31495, 62778, 19604, 71991, 46399, 21537, 153712,
    13746, 19558, 71982, 18789, 33407, 61025, 13872, 33884, 23724, 46214, 90633, 76450, 110460,
    17513, 39576, 5645, 81871, 39474, 46158, 97400, 122783, 39231, 17362, 14932, 52836, 108945,
    533, 71538, 121713, 130799, 25712, 6375, 130942, 5992, 49473, 34782, 14512, 108901, 141686,
    19846, 14211, 90565, 34269, 35014, 19765, 171677, 167904, 101463, 39455, 144722, 86151, 6196,
    126907, 6041, 6737, 39748, 31930, 5923, 150067, 95267, 17599, 20066, 130546, 80504, 22635,
    122216, 14355, 22571, 908, 34644, 6095, 81725, 14299, 199048, 61132, 72093, 61315, 31041, 890,
    62900, 24523, 59636, 134951, 68655, 111679, 7676, 26305, 20136, 53442, 127019, 124738, 62047,
    23544, 39065, 76743, 62991, 46350, 46592, 18052, 14973, 59707, 168841, 90547, 9479, 129933,
    85118, 189717, 141816, 125953, 79192, 166610, 198027, 7355, 34885, 62007, 178515, 153267,
    102183, 159384, 34999, 15721, 47394, 122918, 150733, 115857, 51664, 91735, 9096, 3044, 35966,
    121327, 105535, 60035, 23034, 20776, 95807, 2048, 66423, 57154, 41262, 122963, 163025, 77119,
    77425, 101854, 40771, 20924, 31267, 62629, 50377, 164679, 1108, 961, 207106, 1040, 72304,
    92231, 71583, 39899, 18068, 92599, 135206, 111649, 2361, 40460, 167939, 40504, 176664, 54859,
    141827, 177287, 41643, 86066, 18921, 40569, 76988, 135853, 20546, 145886, 103392, 119800,
    7453, 19007, 40244, 105358, 30002, 63040, 70785, 35288, 68892, 41081, 92716, 137603, 85944,
    9142, 79439, 66310, 111829, 180319, 81546, 98704, 119908, 121353, 159530, 71849, 54260,
    184882, 161190, 163011, 53542, 183828, 2129, 71007, 101868, 98798, 158447, 73808, 61822,
    18360, 137623, 131884, 155949, 189786, 132011, 64510, 190553, 158524, 168591, 102542, 177437,
    27756, 106308, 187621, 185020, 201480, 80412, 145562, 211071, 155124, 205750, 201062, 217527,
    190646, 203191, 180551, 190812, 102812, 167215, 107143, 58525, 196185, 170013, 28762, 175173,
    162040, 168171, 85598, 172799, 121950, 218696, 24901, 100387, 113346, 173237, 59097, 189405,
    201768, 210771, 157004, 84551, 170696, 204720, 192980, 178106]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [13530, 24148, 25428, 5540, 80197, 25199, 23966, 97282, 493, 55778, 105156, 121749, 13812,
    145733, 46453, 14035, 81761, 134169, 18865, 52892, 25818, 105738, 8095, 34414, 47181, 108886,
    101286, 97581, 40086, 145017, 36340, 85651, 56716, 41097, 63898, 20690, 26793, 41307, 131483,
    179489, 178510, 126109, 8806, 47996, 154427, 163545, 163964, 164500, 200127]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [50296, 33675, 153141, 13596, 50874, 5619, 55778, 23795, 111256, 134169, 13741, 23966, 76427,
    19442, 46453, 80214, 126866, 145733, 25575, 25206, 54047, 34414, 52892, 62786, 101250, 25818,
    31817, 97581, 53052, 47796, 1842, 136136, 51619, 32110, 63510, 26793, 64039, 8095, 101615,
    178510, 47996, 33932, 118108, 127886, 119507, 104661, 67844, 125945, 7684, 81259, 85046,
    15702, 20281, 20674, 80024, 95747, 72950, 131483, 162189, 208503, 211944, 142349, 154427,
    212944, 77551, 172412, 10784, 206782, 161377, 152152, 163964, 190307, 28915, 65264, 192387]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [45991, 50296, 153141, 33675, 13596, 25428, 13812, 50874, 17313, 72109, 111256, 50354, 46117,
    14253, 78863, 46516, 23795, 126866, 145733, 34414, 54047, 62786, 56049, 25818, 47796, 36340,
    32110, 63510, 8095, 33932, 31327, 67596, 60483, 127886, 119507, 130225, 104661, 67844, 150421,
    7684, 94754, 56266, 56490, 85046, 15702, 20281, 20674, 121856, 9181, 72950, 208503, 211944,
    142339, 206783, 152152, 187006, 28915, 147181, 65264, 124928]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [5489]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (5,2,5) (7,8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (5,2,5) (5,8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (5,2,5) (3,8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (5,2,5) (-5,8,-5) (1,0,1) R10.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (5,2,5) (-5,8,-7) (1,0,1) R10.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (5,2,5) (-7,8,-7) (1,0,1) R10.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (5,2,5) (-7,8,-5) (1,0,1) R10.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (5,2,5) (-5,8,-1) (1,0,1) R10.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (5,2,5) (-5,8,-3) (1,0,1) R10.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (5,2,5) (-7,8,-3) (1,0,1) R10.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (5,2,5) (-7,8,-1) (1,0,1) R10.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,8,7) (1,0,1) R10.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,8,5) (1,0,1) R10.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,8,5) (1,0,1) R10.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,8,7) (1,0,1) R10.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,4,3) (1,0,1) R10.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,8,3) (1,0,1) R10.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,8,1) (1,0,1) R10.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,8,1) (1,0,1) R10.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,8,3) (1,0,1) R10.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,4,1) (1,0,1) R10.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (5,2,5) (-5,8,3) (1,0,1) R10.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (5,2,5) (-5,8,1) (1,0,1) R10.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (5,2,5) (-7,8,1) (1,0,1) R10.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (5,2,5) (-7,8,3) (1,0,1) R10.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,4,1) (1,0,1) R10.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (5,2,5) (-5,8,7) (1,0,1) R10.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (5,2,5) (-5,8,5) (1,0,1) R10.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (5,2,5) (-7,8,5) (1,0,1) R10.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (5,2,5) (-7,8,7) (1,0,1) R10.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (5,2,5) (-3,4,3) (1,0,1) R10.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (5,2,5) (0,1,0) (1,0,1) R10.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (5,2,5) (0,1,0) (1,0,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo1.R10.PosY
