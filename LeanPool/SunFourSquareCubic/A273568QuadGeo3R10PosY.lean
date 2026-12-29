/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R10Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R10.PosY
/-- Packed bitset 0 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask0 : Nat := sunMask% [
  "b9f9f1ff99fd393bf13f19f3b939f1391dff7bbff3ffffff3919f17f5dfd399ff3bbbbfbffffff391ff1fd",
  "7df53fb9f1bdfdf1b91ff1fffff7bbbbfbffffffbf3bf3fffffffbbffffbbbf3ffffffbf3bf3ff7ff7bb3f",
  "fbbbfbffffffffbbfff3ffffffbfbbf3bffbf3bb3ff3ffffffdfddff1f19ff1ffbff9f3bff1f1dffffbbff",
  "ffffff3f19ff5f7fff1f1fffbfbbffffffff1f1fffff5dff5f99ffbf3bff9f1g111/91f9f1ddddfd111ff1",
  "3f19f39999f9f91ffff3bbf3fffffff999f9555df5999dfbbbbbfbffffff999ff95d7df51ff9f1b519f591",
  "fff1fbfff3ddddfd911dff9f1df3d11df1ddfdfff3bff3fffffff33ff3d55dff999fffbbbffbffffffb11f",
  "f1d55df59ffdf1fd5df5911ff199fbf9dddffd9b9bff9f9bfb99fbff999ffffbbbfbg13/ddffd9d9ffbg12",
  "/999ff9dddffd9f9ff9bf9bf9999ff991f9f199f9f99119f19f19f3ffffff931dfffbbbf3ffffffb319f1d",
  "5ddf5991df3bbbbfbffffffb51ff1d55df59ff9f1b719f9911ff1d5ffff9999fff119ff1f39ff9199ff199",
  "dff73fbffffffff3119ff555dff113dffbfbbffffffff11ffff575fff1f99ffb59dff953fff9ffff39f9ff",
  "9555ff51f1ffbb33ff3511fff73bfffffffff791ff1755ff5ffffffffbffbffffff111ff1f55ffdg12/911",
  "ff191f9f5b999fd5119f53f3bf79119f7f59dff73fbf7ffffff3319f7ffffff113dffbffbffffffff115ff",
  "5ffffff9f99f5fffffff11ff7f1f9f5f999f9f999f9ff99fbf11df9f31dfff3bff3fffffff91dfff55ff5f",
  "55df7g13/55ff5f55fffff99f1f519f5f91ff1g108/b3fff3bbbffb777fff3fbff3fb3ff3g18/33fff7777",
  "ff73b3ff3g12/333ff3777ff7fffff7f73ff3ffffff95f9f59d99fd151bf51f19ffd519f5151dffffbbfff",
  "fffff3559fd575ff5151df7bfbbffffffff9d9fffdfddfd1ff9f5b73ff797fff591f9f1b99dfd511ff11f5",
  "bf3f11ff1333fff73bff7ffffffb119f15d5df5111df3g12/333ff3555ff51f9ff3b73bf3911ff1g108/91",
  "f9f1dfddfdf1d9f19f99f3bbbbf3119dfffbbbf3ffffff319ff1d5ddf55ffdf7g12/33bffbffffff5fddf5",
  "f5dbf1g12/999df91119f19ff9fb91f9f1111dff73fbfbfffffff99ff9555df51f1dffffbbfbffffff111f",
  "f1555df59f99f9bd9ff9ffffffd3fbf19999f95519f11f39f79919f1191dg15/75df5ffffff111ff3bfbbf",
  "bffffff333ff3555df51ffff1bf19f19f1fffd5fff5dddffd5f5ff55f5fffdddfff555fff77g10/77fff55",
  "5fff5dddg15/555ff5f57ff55fdff5f55ff5d55ff5d1f9f19999f93199f55f99f39999f3519dff73bbf3ff",
  "ffff3599f177fff7119df3g12/3fdff357ddf51f99f9f59bf1999ff9f5f9f1ff99f9f959f9ff19f3f5f9f3",
  "f11ffff3bbf3fffffff119f1f55ff5f91df7g14/3ff9ff7ff7ff99f1f519f3ff1ffdg108/b3fbfbb9b9f97",
  "119fd7f5dffb119f9333g21/775dfd311dfbbbbbfbffffff3f3fff757dff3f99f9b51ff9b33ffbg108/99f",
  "9ff9999ff9119ff9f99ffff39fff11g15/311fff555dfffffffffbbbffffffffbbg10/1ff9ffb519ff911f",
  "fff3fbf3b99bf9355bf13f1bf3b31bf1311fff73bbf7ffffff311bff7d7ff5311ff3bffbfbffffff3f1ff1",
  "755ff53f9bf9b75bf1b11ff1f1ffffdd99f9fd99ffff99f3d1f9f17f9dff73bbf3ffffff7919f3557df551",
  "1df7fbbbfbffffff711ff9ffffff7f99f1f51ff1d11ff1fffff7bffbfbffbbff3f7bf3bf3bff3f3fffffbb",
  "fbffffff3f3ff3ffffff3f3ff3bffffbffffff3fbffbffffff3fbbf3bf3bffbf3ff7"]

/-- Packed bitset 1 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask1 : Nat := sunMask% [
  "b9f9f1ff99fd393bf13f19f3b939f1391dff7bbff3ffffff3919f17f5dfd391ff3bbbbfbffffff391ff1fd",
  "7df53fb9f1bdfdf1b91ff1fffff7bbbbfbffffffbf3bf3fffffffb3ffffbbbf3ffffffbf3bf3ff7ff7bb3f",
  "fbbbfbffffffffbbfff3ffffffbfbbf3bffbf3bb3ff3ffffffdfddff1f19ff1ffbff9f3bff1f1dffffbbff",
  "ffffff3f19ff5f7fff1f1fffbfbbffffffff1f1fffff5dff5f99ffbf3bff9f1g111/91f9f1ddddfd111ff1",
  "3f19f39999f9f11ffff3bbf3fffffff999f9555df5999dfbbbbbfbffffff999ff9557df51ff9f1b519f591",
  "fff1f3fff3ddddfd911dff9f1df3d11df1ddfdfff3bff3fffffff33ff3d55dff999fffbbbffbffffffb11f",
  "f1d55df59ffdf1f55df5911ff199fbf9dddffd9b9bff9f9bfb99fbff999ffffbbbfbg13/ddffd9d9ffbg12",
  "/999ff9dddffd9f9ff9bf9bf9999ff991f9f199f9f99119f19f19f3ffffff931dfff3bbf3ffffffb319f1d",
  "55df5911df3bbbbfbffffffb51ff1d55df59ff9f1b719f9911ff1d5ffff9999fff119ff1f39ff9119ff111",
  "dff73fbffffffff3119ff555dff113dffbfbbffffffff11ffff575fff1f99ffb51dff953fff9ffff39f9ff",
  "9555ff51f1ff3b33ff3511fff73bfffffffff711ff1755ff5ffffffffbffbffffff111ff1f55ffdg12/911",
  "ff191f9f5b999fd5119f53f3bf79119f7f51dff73fbf7ffffff3319f7ffffff113dffbffbffffffff115ff",
  "5ffffff1f99f5fffffff11ff7f1f9f5f999f9f999f9ff99fbf11df1f31dfff3bff3fffffff11dfff55ff5f",
  "55df7g13/55ff5f55fffff99f1f519f5f11ff1g108/b3fff3bbbffb777ff73f3ff3f33ff3g18/33fff7777",
  "ff7333ff3g12/333ff3777ff7fffff7f73ff3ffffff95f9f59d99fd151bf51f19f7d519f5151dffffbbfff",
  "fffff3559f5575ff5151df7bfbbffffffff9d9fffdfddfd1ff9f5b73ff797fff591f9f1b99dfd511ff11f5",
  "bf3f11ff1333fff73bff7ffffff3119f1555df5111df3g12/333ff3555ff51f9ff3b73bf3911ff1g108/91",
  "f9f1dfddfdf1d9f11f99f3b3bbf3119dfff3bbf3ffffff319ff155ddf55ffdf7g12/33bffbffffff5fddf5",
  "f5dbf1g12/999df91119f19ff9fb91f9f1111dff73fbf3fffffff99ff9555df51f1dffffbbfbffffff111f",
  "f1555df59f99f9bd9ff9ffffffd3fbf19999f95519f11f39f79119f1111dg14/775df5ffffff111ff3bfbb",
  "fbffffff333ff3555df51ffff1bf19f19f1fffd5fff5dddffd5f5ff55f5ff7dddfff555fff77fff7ffffff",
  "77fff555fff5dddg15/555ff5f57ff55fdff5f55ff5d55ff5d1f9f19999f93199f55f99f39199f3519dff7",
  "3bbf3ffffff3599f177fff7119df3g12/3fdff357ddf51f99f9f59bf1999ff9f5f9f1ff99f9f159f1ff19f",
  "3f5f9f3f11ffff3bbf3fffffff119f1f55ff5f11df7g14/3ff9ff7ff7ff99f1f519f3ff1ffdg108/b3fbfb",
  "b9b9f97119fd7f5dffb119f9333g21/775dfd311dfbbbbbfbffffff3f3fff757dff3f99f9b51ff9b33ffbg",
  "108/91f9ff9999ff1119ff9f99ffff39fff11g15/311fff555dfffffffffbbbffffffffbbg10/1ff9ffb51",
  "9ff911ffff3fbf3b99bf9355bf13f1bf3b31bf1311fff73bbf7ffffff311bff757ff5311ff3bffbfbfffff",
  "f3f1ff1755ff53f9bf9b75bf1b11ff1f1ffffdd99f9fd99ffff19f3d1f9f17f1dff73bbf3ffffff7119f35",
  "57df5511df7fbbbfbffffff711ff9ffffff7f99f1f51ff1d11ff1fffff7bffbfbffbbff3f7bf3bf3bff3f3",
  "fffffbbfbffffff3f3ff3ffffff3f3ff3bffffbffffff3f3ffbffffff3fbbf3bf3bffbf3ff7"]

/-- Packed bitset 2 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask2 : Nat := sunMask% [
  "g36/7g16/7g24/7g34/7g47/7ffffffbbbfffbg11/bbg10/bfbg54/bg22/dfffffbbg10/9g11/bg123/bff",
  "ff3g14/9ffb9f99f9ffdffffffbg16/ddff9fbdg20/7ffff7g17/1g20/dffffffffddffdg19/7ffddffdfd",
  "g26/7g19/bfbg16/9ffbfffbg27/ddffdfd9g17/9g22/dfffdbbfbf7g12/dfdg34/dddff9b9g16/79fffff",
  "fff7fffdf5fffffff1fff5g25/bb9fffddg15/77fffffdfdg11/bffffffff5bffff7fffff5ffdfffffffff",
  "dffffbg17/9fdffbfffffff5dfff7g11/7ffff7fdfffdg11/bg31/bfff9g32/dg20/7ffffffdg17/dg30/b",
  "g21/bfbbffbffdg26/dg156/bffffbg12/7ffffffbbg21/77g10/3bbg158/7g12/7fffffffbg26/7ffffff",
  "75fdg14/7fbfffffffff7g257/bbfbfff7g28/dfddfffffbffffffff93g12/bg16/bfbg20/9bbbffddg28/",
  "99bfffbfbbffffffffbbbfffffffffdg35/dfdfffffdfffd5dg22/dfffddddg16/7g23/5g137/7fffff7dg",
  "16/7g12/9dg16/bg11/dg123/bbfffbg84/bfbdfdfffffffbg112/bg17/bfdfffffb9g20/77ffffffddg20",
  "/bg11/bg18/bfbfbg12/bf9ffbf39bf9ffffff7g11/77fffffdfffdbf9g21/7fffff3f9ff9fffffff5fff9",
  "g61/5g30/ddfdfffffff7fff7g18/7g34/7g12/bg11/3fbfffffffffbfbg14/7"]

/-- Packed bitset 3 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask3 : Nat := sunMask% [
  "g113/7g54/bfbg27/bfbg95/dg140/7g14/dfffdfddfdffdg27/dg23/7ffff7g38/dffffffffddg25/dfff",
  "dfdg26/7g21/bg23/bg31/dff9g17/dg28/bfff7g50/dfff9b9g26/7fffff7g44/dg93/bg121/dg27/dg17",
  "/dg30/bg23/bbffbg29/dg161/bg20/bg35/bg179/bg321/bbfbg34/dg15/bg13/bg16/bfbg20/9bbbffdd",
  "g28/99bg27/dg35/dfdfffffdfffdddg26/ddfdg185/dg59/dg124/bfffbg84/bfbg141/bfdfffffb9g29/",
  "dg20/bg11/bg42/3fffdg29/dg35/dg138/7g59/bg11/bg17/"]

/-- Packed bitset 4 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask4 : Nat := sunMask% [
  "g113/7g54/bg29/bg238/7g17/bdffdfdfffffffffbg20/dg23/7ffff7g17/5g167/dg49/bfff7g54/9bg2",
  "7/7g13/5fff5g78/dg47/bffffbg35/dg47/dg78/dg30/bg57/dg161/bg55/bg244/7g311/bg30/bfbg56/",
  "b9g16/bg47/dg40/ddg180/7g191/bfffbg84/bg125/bg17/bffffffffdg29/dg20/bg11/bg42/7fffdg29",
  "/dg43/5g130/7g59/bg11/bg16/7"]

/-- Packed bitset 5 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask5 : Nat := sunMask% [
  "g113/7g72/bbg10/bg238/7g18/dffdfdg54/7ffff7g17/5g30/dffdg23/dg77/bg33/dg46/bbfff7g12/d",
  "g38/dfffbg27/7g13/1fff5g57/dg20/5bg10/7g17/bg17/bg17/7g66/bg82/dg30/bg23/bfffbg186/bg2",
  "4/bg195/7g342/bbg52/93g29/bfbg20/9bfbffddg29/9g17/bg46/dg11/dg401/bbg88/bg12/bg112/bg1",
  "7/bg38/dg20/bg11/bg44/bg31/dg47/dg61/5g41/7fff7g18/7g59/3g11/bg16/7"]

/-- Packed bitset 6 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask6 : Nat := sunMask% [
  "g78/7g34/7g55/bffffbg11/bbg10/bg56/bg29/bg151/7g18/dffdfdg54/7ffff7g48/dffdg23/dg51/bf",
  "bg23/bg33/dg46/bffff7g51/dg31/7fffff7g120/bg185/dg30/bg23/bfffbg29/dg377/7g342/bbg43/b",
  "ffffffff93g29/bfbg20/9bfbffddg29/9ffffbffbfffffffffbg10/dg47/dg402/bg271/dg20/bg11/bg4",
  "6/bg29/dg30/3ffff9g73/5g33/dg120/"]

/-- Packed bitset 7 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask7 : Nat := sunMask% [
  "g23/7g29/7g35/7g23/7g15/bg17/bf3ffffffbffff3fffff7bg17/bbg13/bfffffffffbfff3g51/dg41/d",
  "g122/9ffdf1g11/33ffbf3dffdfdfffffffffbg11/df9ffffffdffdg14/9fffff7ffff7g141/bffdffbfbd",
  "g16/bg17/ddg17/dg24/bfff9f3fff3ffffffbffbf39ffbfbg17/3g13/dfdf79bg17/dfffffffff79ff9ff",
  "fffffff1fff5f5g19/bfffffdg11/bfffffffff5fdfffdfdfff5fdg15/bg13/dfffffffffdg16/7ffff73f",
  "fffbg12/7g16/3f7fff7g18/7g24/bg21/7bfffffdffff7g18/bffff7g24/9g28/7fffff7g15/bfbf7g23/",
  "9fdfff5g160/bffffbg43/7g28/bbg28/9dfffdffffffbfffff1fffffdffff5g19/dfffdf7ffffddg16/bg",
  "24/7fff5f7fdf5g12/3ffbf7f7fff7g11/7ffffffbdfdfdffffff75fdg14/3fffff7ffff7bg12/5fff7g15",
  "6/7g29/7g54/7g10/7ffbg23/dg14/39g10/bff9g15/bg58/b9g16/bg30/5g10/7ffff75g29/77fffff5ff",
  "f5dg17/7g41/3ffff7fffff7g24/3g11/1g17/3g11/9g16/bf7fff3fffffffffbfbfffbf3f7fff7g11/bff",
  "fffff5fff5f5fff5fffdg25/7g126/bbg10/7ffbff7g59/3g11/bg12/bg112/9g11/bffbff9ffbfffffdg2",
  "0/77fffff7fdg20/bg11/9ff9g15/3fff7fffffffffbfffffbf7f7g13/bf7fffffff5fffffffffdg33/bff",
  "fffffff1fff7f5g47/dfdfff7fff7f5g41/7fff7g18/3ffff3g29/3ffffff7g17/3g11/bg16/7"]

/-- Packed bitset 8 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask8 : Nat := sunMask% [
  "g437/7g11/7fffffbdffdfdfffffffffbg20/dffdg20/7ffff7g185/dg49/3fff7ffffffbffffbg23/7g13",
  "/dffff9bg27/7g13/1fffff7g37/bg15/dfdg21/bg45/7bffffbg12/7g66/bg21/7bfffffdffff7g48/9g3",
  "4/7g427/7fff7g12/bg22/7g19/5fdg14/bg11/bg258/7g37/dg14/bbg29/bg58/b9g16/bg30/7g16/dg40",
  "/ddg59/bffff7g42/1g17/bg11/9g42/7g37/dg153/bg16/7g59/bg11/bg12/bg112/bg11/bfffff9g59/b",
  "g11/9g18/3fff7g19/7g13/bf7g17/dg33/bfffffffff5g190/bg11/bg17/"]

/-- Packed bitset 9 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask9 : Nat := sunMask% [
  "g437/7g11/b7g10/dg23/9g221/dg49/3fff7ffffffbffff3g23/3g13/dffffbbg17/dfffffffff79g12/1",
  "fffff7g37/bfffffffffdfffffdg23/bg45/7bg34/bfffff7g43/bg21/7bfffffdffff7g18/bg29/9g84/5",
  "g381/7g12/bg22/7ffffffbffffdffffff7g17/bg11/bg258/7g10/7g41/b9g29/bg58/bbg16/bg30/7g16",
  "/dg40/dg60/bg35/bg11/7g17/bg11/bg32/bfbfffffff7g15/bfffffffdfffdf5fff5g29/7g127/bg13/b",
  "ff7g59/bg11/bg12/bg112/bg17/9g36/7g22/bg11/9g174/dfffffffff7g66/bg59/bg29/"]

/-- Packed bitset 10 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask10 : Nat := sunMask% [
  "g149/3ffffffbffff3g24/bbg249/3g11/37fffffdffffdfffffffffbg38/dg152/bffdg40/dg18/dg30/3",
  "fff3ffffffbffff3g23/3g13/dfff7fbg27/79g12/1fffff7g37/bfffffffff5fffffdfffff5g17/bg23/d",
  "g16/7fffff3g59/7g24/bg28/dffff7g18/bffff7g24/9g84/5g160/bffffbg43/7g107/dfffdfffffffdg",
  "41/7fffffffff7g12/bg22/7g36/3fffff7ffff7bg258/7g52/bbg29/bg59/bg16/bg30/7g10/7fffff5g2",
  "9/77fffff5g22/7g41/bg35/3g29/bg11/9g18/7fff3fffffffffbfbfffffff7g15/bfffffffdfff5f5fff",
  "5g29/7g127/bg10/7ffbg62/3g11/bg12/bg112/bg17/9g29/77fffff7g22/bg11/9g174/dfffffffff7g6",
  "6/3g34/7g24/3g29/"]

/-- Packed bitset 11 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask11 : Nat := sunMask% [
  "g113/7g33/bfbffffffbffff3g24/bbg249/3g11/3ffffffdffdfdfffffffffbg23/dg20/7ffff7g147/bg",
  "37/dg47/df3fff7ffffffbffffbg23/3g13/dfffffbg27/7dg12/1fff5f7g25/dg11/bfffffffff7fffffd",
  "fdg21/bg23/dg22/bg84/bg57/7g24/9g34/7g15/bg33/dg160/bg48/7g167/7fff7g12/3g22/7g19/5fdg",
  "14/3g11/bg258/7g37/dg14/bbg13/9g15/bg59/9g16/bg30/7g16/dg36/dg64/bffff7g30/bg29/3g11/9",
  "g16/bf7g19/bfff7g23/7g166/bbg88/bg12/bg112/bg17/9ffbg26/77fffffffdg20/bg11/9ff9g15/3ff",
  "f7g15/bfff7g15/7fffffff7g43/bfffffffff7fff7f7g59/5g41/7fff7g18/7g34/7g24/3g28/7"]

/-- Packed bitset 12 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask12 : Nat := sunMask% [
  "g12/3bfff3fffffffdfff7ffffff7ffff3ffffff3bfffbfffffff9g16/3g22/3f9fffbfffff7g31/bfff3f",
  "fffffbffff3fffffffbg16/bbg19/bf7g227/7g11/3ffffffdff9fbfffffffffbf3g12/7ffffffffdg14/d",
  "fffff7ffff7g11/7dffffffbffffddfdff9bg10/d9g23/bffffddfdfff9g37/dg15/dfffd9bfbfffffffff",
  "9fbfffffffffbfbfbg13/dfffdfdg16/9bg15/9bffbf9ddfffdbffff7bffbfb9ff9f9g23/3ffffffbffff1",
  "dffdf7fffdg14/bg10/7dffdfdbffbff9ffff1fffffffff9fffff9g11/9g11/bg17/dfffffdg35/dffffff",
  "ffbffff7bfffff77fff7fffffff3g11/bg15/77ffff7g18/33g22/bbg10/bdf9fd57fdffffffffddfdf7g1",
  "8/33fff7fffffff3g16/97g13/bfdfffffff1fff7fffff7fffff9g37/dfffffdfffff5g17/7fffff7fffff",
  "ffff9fffbf7g114/b3ffffbffffbf7g11/bfffbg18/b3fff7g24/b3fffff7fff7g11/7fffffff7fff7ffff",
  "fdf7fff7g11/7g19/dfffdfffffffdg33/dfffff7f7fff7f7fff7b9fdfd77fff7fffffff3fff7fffffffbf",
  "ff7fffffff5fff57ffff7f1fdg14/33ffff77fff7fffffbbffbf3b1fff3g222/99fdffd3f9ffffffffdffd",
  "fffffffffbfbg14/ddfdfffffdg14/93g10/9ff9g15/3fff7bbfbfb7ffff5fffffff9fbf1g19/7fff7ffff",
  "fff1g16/33fffff7fff7bffff9fffff5bffffff7ffffdffffddffff5ffffffddg10/7g18/dg22/7g11/dg1",
  "0/7fffffff3fff799fff933f9f5g19/bfbfbffffffb5fff17ffffff9fdg14/3ffffff7ffff9ff9f9fffbf3",
  "bbfffbf7fffffffbfffbfbfffffffff5fbfffffffffbfbfffffffff1fffffdfffff9g31/bg122/b3ffffbb",
  "fffb77fdfdfffffffffdfdg24/7ffffdg18/3g11/bff9f9bffff9b3fffbg108/bbffff99fdg38/3fffff5f",
  "fdg20/bbg10/9ff9fffffdff95fffff7fff7bffbff37fffbfffffff3fbffffffff7bfff7ffffff37ffffff",
  "fff7g24/77ffffbffbfbfffbf3b3fff3f7ffffddfdfffffdg32/7dfff75dfdf7f5g33/dfffff5d5fff5fff",
  "fffbffffbfffbg11/bg11/bg13/3g24/3g14/bfbffffffbffff7"]

/-- Packed bitset 13 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask13 : Nat := sunMask% [
  "g41/bfffffffbfffbfffffffbg51/7g35/bffffffbffff3g24/bbg249/7g11/7ffffffdffdg35/dg20/7ff",
  "ff7g30/dg44/dg75/bfbg27/dfffffdg41/dfffdbffff7ffffff9ffdf9g23/3g15/dg31/7g17/5g27/9g11",
  "/bg17/dfffffdg56/7g65/33g23/bg16/dffdg62/9g84/dg23/7g136/bg24/bfffbg19/7g28/bbg33/7g23",
  "/7g31/dg41/7fff7g17/7g23/7g19/5fdg25/7g13/5g232/dffdffffffffdffdg11/bg23/dg14/93g13/bg",
  "15/bg23/bfbg33/9g17/bg52/dg30/dg22/7g34/7g57/dg14/7g78/7g166/bbg13/dfdg72/bg12/bg112/b",
  "g47/7ffffffffdg20/bg11/bffbg19/7ffffff3g23/7ffff7ffffffbg41/bffbfbg11/3g15/dg45/5g41/7",
  "fff7g53/7g24/3g14/bg13/7"]

/-- Packed bitset 14 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask14 : Nat := sunMask% [
  "g17/7g43/dg39/7g47/3ffffffbffffbg24/bbg21/7g227/7g11/3ffffffdffbfbfffffffffbg23/dg14/d",
  "fffff7ffff7g11/7g129/bfffffffffbfbg27/dfffdfdg16/dg22/dg11/7fffffffff9f9g23/3ffffffbff",
  "ff1fffdf7g29/7dffdg41/bg11/bg17/dfffffdg35/dg86/7g24/bg16/dg11/dffff7g48/9g34/7g49/dg1",
  "60/bg24/bfffbg19/7fff7g24/bbfffffffff7g19/7fff7g23/7g19/dfffdfffffffdg41/7fffffffff7ff",
  "ffff7ffff7g23/7g36/3fffff7ffff7g11/7g237/dg39/dfdfffffdg14/bbg10/bff9g15/bg15/dfffffff",
  "bfbf9g31/9g16/bbg21/dfffffff7g53/dg22/7g22/7g11/7ffffff7ffff5g72/dg18/7g13/bfffffffff7",
  "fbg11/bfffffffff1fffffdfffff9g154/b3g10/7g65/3g11/bg12/3g112/bg47/7ffffffffdg20/bg11/9",
  "ff9g137/dg33/dfffffffff7f7g61/bg23/bg13/7g24/3g14/bg14/"]

/-- Packed bitset 15 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask15 : Nat := sunMask% [
  "g17/bg11/7g11/3g11/bg47/3fdg45/3ffffffbffffbg24/bbg268/dg38/dg14/dg23/dffffffbffffddfd",
  "ffdbg10/d9g28/ddfdg41/dg15/dffff9bg11/bg29/dg22/9bg16/bffbf9g11/7bffbfb9ff9f9g23/3ffff",
  "ffbfffffdffdfffffdg25/7ffffffbffbff9g113/bg24/3g52/33g22/bg12/df9fd5ffdffffffffddfff7g",
  "48/97g33/7g49/dfffff7g17/7fffff7g15/7g114/bfffffbffffbg13/bfffbg18/bg29/b7fffff7fff7g2",
  "3/7fffffdfffff7g11/7g19/dfffdg49/7fff7g17/7g71/7fffffffffbf3fffff7g222/9bffffdffdfffff",
  "fffdg29/ddfffffffdg14/93g29/bffffbbfbfb7ffff5fffffffbfff1g48/3bfffffffff7g11/5g12/dfff",
  "fdg24/7g18/dg22/7g22/7g127/bfbfffffffffdg13/bfffffffff1g167/bfffffbg208/bfffff99g40/3f",
  "ffffdffdg20/bbg19/dff95fffffffff7bffbg26/7ffff7ffffffbg52/7bffff7ffffffddg40/7dffffdff",
  "ffff7g39/5g12/bffffbfffbg23/bg62/bffff7"]

/-- Packed bitset 16 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask16 : Nat := sunMask% [
  "g17/bg11/7ffffff7ffff7ffffffbffffbg24/3g28/bfffff7g31/bg10/bffffbfffffffbg16/bbg307/dg",
  "14/dg23/dg17/dg44/dg41/dg33/bg11/bfbfbg13/dg22/dg23/dffffdbffff7ffffff9ffdf9g23/3g12/d",
  "ffdg20/bg10/7g12/9ffff1g15/dg23/bg17/dfffffdg35/dffffffffbg24/3g11/bg40/33g22/bbg16/d7",
  "fdg45/3g16/97g33/7g49/dfffff7g17/7g136/bbg11/7g11/bfffbg19/7g28/bg34/7fffffff7fff7g11/",
  "7g73/7fff7g13/7g65/3fffffffff7g13/3g232/d7fdg23/bg14/ddfffffffdg14/93g29/bg10/7g12/bg3",
  "5/bg17/bg22/bg41/7g41/7g34/7g43/7g71/bg23/bg11/3g167/bg13/dfdg11/dg186/bbg46/3fffffdff",
  "dg20/bbg19/dff9g10/7g11/bg18/7ffff7ffffffbg53/bffff3g61/7g41/7fff7g53/bg24/3g23/bffff7"]

/-- Packed bitset 17 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask17 : Nat := sunMask% [
  "g24/bbbfffffffff7bbfffffffffbbfffbg12/bbg10/3ffff3ffffffbfbfffffffffbbfff3fffff7g31/bb",
  "g11/7fffffffffbb3fffbg11/bbfff3g54/5f5dffffbbffffffff7f7fffff7fff5f1fffffbbffffffff5f1",
  "ffffffdff7fbfffffffffdf5g116/7g18/dffdffffdg23/7dffdffdg20/5ffff5g12/dffff5g24/df1fffd",
  "ffdg16/3fffff5dff9f9fffbfbg18/dg21/bfbg21/bfbg27/ddfffff9g17/9ff9fdfffdfffffbfffffffdd",
  "ffdbffbf7g26/7dffffbbg17/dfdbf1g26/5fffff7ffffffbf5ff5g26/99ff5fdg15/3fffffdf7dff7f7df",
  "fffbbffffffff3fffff5g17/df7fffbffff7g18/b33fffff7fff7bbg63/b37ff7fbfbf7g26/dffffffbg21",
  "/3bg15/d3fff5g25/bg23/b9fffff5ffffbbg16/d5fffff5g16/75ff5ffffffffbff3ffffffff7g111/bbg",
  "23/bg22/77g10/3f3g15/bfbffbfffff7fffff7g15/bf7g21/dg31/df7fdg23/dfdfffff7fffffff7fff7g",
  "25/bbfffff7g23/7g22/3bffffdfffdfffff3fffffff17g243/93fdffdfddfffbfbg10/bfffffffffdfddf",
  "fffbbffffffff931g11/bg16/bfbg20/9b3bff5d7g16/77fffffffff13ffffbfbbfffffffff33ffffdffff",
  "bg11/9g29/dfffff5fffff7g11/7g11/dg17/5ffff5g18/dffffffbfbg20/bbbbffffffff7bbbffffffffb",
  "fbffbffffffbbbg15/3ffffb7g17/bbfffbg32/dffffbbg10/bbg11/9g17/bg11/bg124/bg23/bfbg39/bf",
  "bfbg15/dffffbg10/bg112/bbg30/5g15/733fffdf5dg20/bbg10/bg11/9f5ffffffbf7g18/bf5bfffffff",
  "f7g13/7fffff7ffdbf5ffffffbfbg17/5bffffbffffffbf5ff1g37/bbbfffffffffbbg10/39g40/7fff7ff",
  "fff7g20/7bff7f7g17/3fffffffff7g17/7fbg11/bg11/7ff7"]

/-- Packed bitset 18 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask18 : Nat := sunMask% [
  "g24/bbg40/bbg15/bffffffbg22/7g55/bffffbg11/bbfff3g57/dfffffbg29/bg151/7g18/dffdg29/dff",
  "fffdg20/7ffff7g48/dffdg23/dg51/bfbg23/bg55/9g11/bg12/bffff7g51/dg31/7fffff7g42/dg17/7g",
  "29/7fffff7g136/7g72/dffffdg25/bg23/bg57/dg132/bg77/bffffbg157/bg322/9bffffdg47/93g29/b",
  "fbg20/bbfbg33/bffffbffbfffffffffbg52/dfffffdg402/bg23/bfbg39/bfbfbg192/77fffffffdg20/b",
  "g11/bg44/bg41/bg20/bffffbg73/7g154/"]

/-- Packed bitset 19 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask19 : Nat := sunMask% [
  "g36/7g41/3g34/7g55/bg16/bbg249/7g18/dffdg35/dg20/7ffff7g17/5g30/dffdg23/dg51/bg25/bg27",
  "/dg39/bfffffffdfffdbffff7g51/dg31/7g17/5g27/9g29/dfffffdg44/bg102/bg82/dg84/dg160/bg24",
  "/bg23/7g28/bg162/bg77/1g244/93fdffdffdfffffbg23/dg14/93g29/bg22/bbfbfffdg29/bg17/bg52/",
  "dfffffdg402/bg101/bg112/bg47/7ffffffffdg20/bg11/bg22/7g21/bffffffff7g22/dg30/bffffbg11",
  "/1g61/7g41/7fff7g78/7g28/7"]

/-- Packed bitset 20 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask20 : Nat := sunMask% [
  "g48/bffffbg12/bg11/3g28/3g66/bg11/bg62/dg35/bg173/dg35/dg38/dg35/dffdg23/dffffffffbg96",
  "/dg51/dbffff7g27/dg23/dfdg29/7g12/bffff5g27/9ffdg17/bfffffdffdfffffdg14/bg23/dg118/7g5",
  "5/7g16/d7g83/dg160/bg48/7g28/bg34/7g97/7fff7g348/b7fdg35/dg14/d7g166/5fffff7g41/7g65/7",
  "g11/bffffbg24/3fffff7g17/bffffbg243/bg41/bfbg192/7fffffdffdg20/bg23/9g10/7g21/bg41/bg3",
  "2/bffff3g61/7g41/7fff7g108/"]

/-- Packed bitset 21 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask21 : Nat := sunMask% [
  "g170/bfffbg11/bg59/7f5g15/7f7fffff7g11/bbffffffff7f1ffffffdg155/dg29/dffdffdg20/dg53/d",
  "ffdg23/dffbfbg24/dg23/bg23/bg27/ddfffff9g17/9ffdfdfffdg18/bffbf7g26/7dg23/dfdg29/5g45/",
  "9ff5fdg15/7fffffff7dff7f7fffffbfffffffff7g142/7g26/dg28/7bg15/d7fffdg56/dg22/ddfffffdg",
  "17/dg135/bg59/bg19/bg215/bffffdfffdg258/bg35/dfdfffffbfffffffffd71g30/bg23/bffff7g17/7",
  "g10/7ffffffbbfffffffff73g57/5g17/7g11/dg17/5ffff5g164/dg29/9g17/bg162/bg41/bg17/dg176/",
  "7f7fffff7dg20/bg56/bg32/bf7ffffffbg99/7bg153/"]

/-- Packed bitset 22 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask22 : Nat := sunMask% [
  "f4ffc1f4fcc1fdf4d1ffffdff4f6cbfcf4c1fff7f3fff7f7f4f5c1f5f5d1f4fec5fff6e3fff5dffff5cff4",
  "f4e1fcfccff7fdd1f4f6cfd8ff8999f999a8f888ffff9fffffffacf889aafffa9df99d98f988f9f999e8f8",
  "89fffeef9ff99f88f98facfca8f8f88fffffff99fb9g217/01ff8fc4f4cf48f08f2fff8f44f28f48f08f22",
  "f2ff15f1ff00f18ff1f19ff0f88ffff2af1ff59f08f18f35f5bfffffff31ffbf00f28faaffab88f88888ff",
  "889fff8ff8fa8888ff88eefefe9df99f8af988f9f999a8f889ffffff9ff99ffafbafbcfca8f8f89fb9f999",
  "aafaafffffff88ffc889fac81ffffffbf3d14af0c2ffffff3ff3f748f1c0fdf5d528f8d5fff2e31ff5dfaa",
  "f3ef2ef6e0a8facf39f9f1ffffffc0ffc181f080a8f0808fffcfd1f3f188f0c0a2fff295f1f580f190f1f1",
  "93a2fc81fff3b39ff19f88f18fa4f4e288f88fb1f99180f38ff4fff5f0f1f2f8fff0fffffff4f3f2f8f9f8",
  "f2f3f2f7f3f7f4f1f8f5f1f1f0f9f5fff3f3fff5fff8f1fff6f7f2f8fbfff1f9f1fcf7ff33ffffb3f7bf2a",
  "f6afffffff62ffaf2af6afaafeff37f7bf2affaffff7bf6effeffff6efbfffbf2af7afaefebg13/aafeaff",
  "fffffc4f4f5fcf4e4ffffff55f7f54cf4e4fffffff5f5f555f5f7f5f5f5fffffffff6e75ff5ff4cf5ef6ff",
  "4efdffdff75fdf544f6efffffff9ff6c8ffffff8fff8f62f2a208f28222f6f215ff972ff380f1f39f21fa8",
  "1fff2ab1ff39f08f38f24f7a88afe8f33fb9100ff8f22fff1a0fff539ffff2fffffe8fff168fff3ffffff3",
  "5fff5fffffff1fff320fff1fffff33fffff28ffff64fff1a8ffff71fff322ffff88ff81c0ffa188f0818ff",
  "f8ff0f289fffffff2ffff95f59580f183f3f3bfeffcc5fff6f39ff19fbbf3afa5f4a5fffffff1fd9ffffff",
  "f00ff85f4ff8408ff840fff9f44ffc408ff9422fff69dfffdccffccf3ffbf20ff9fffffb7ffffff2fff8f2",
  "fffa4ccffcfffffff13ffffafffa3affaa26fffe62g11/2fffb2aff6f2fff3b7affbaefff3bf2ffaf3fff2",
  "e33ff3bf2ff3af2ff7baaffaaf3ffbb32ff2afc4ffc5fff08008f2821fffdf44ff80f8f08022f2f235f195",
  "02f581ffffff22f881fff2a31ff19f4cf5cf2cf4a0ffffff33ff914ff6cf4fffcfc4f4cc6cf6f4cfffcff4",
  "f6cf4cf4c46ef6f677f7f7c4f5c4f5f5d564fcc5ffffff5ff5df6ef7ef64f4e4ccfccf75fdd564f6ff22ff",
  "a3ffffff6af6a22fffaf62f2a22af2a622fff2f7f3b7f2ffa2f3f3b362faa3fff7e7bffbbf2af3bf26f6a2",
  "aafbaf7bfbb3ffffff22ffa380f0824cf5c40fff8f40f38008f1b2fffffff5f19580f180ffffff21fa85ff",
  "f2afbffbff09f39f2ff4a08ff88f75fdd5f2f28ff4ffa58cfaa40ff2e50fffaf4efaef4ef2a42ef2ff1ff3",
  "f504f3fff5f3bd24faa5fffaa71ff3bf0ff3afffffff8efaaf3ffbb5g115/0ff81f0f880f8fa88ffffcff0",
  "fa88f8f881f3fbf3fdf995f0f980f1fd91f0fcc1g10/9ff8fd8ff4fcb0f8f88ff1f9f1f2fa8fffff81fff0",
  "80fff980ffff8ffffa88fffa88fff3f3fff195fff3a0fff99dfff891fff2a3fffd9ffff59ffff4affff88f",
  "fff991fffa8f32ff8ff0f48f38f0ffffffff70f38f38f09ff3f3ff35f19g11/9f31f99ffff2afffffff38f",
  "18fffffffbaf88f31f99f30f28fc6ffc782f488cff4c48fff8fe2f2908ef080a2f2f297f195fffffff3f19",
  "1e6fcc5fff2a39ff19f8ff18fffffffdff99fbbf9b9c6f7ff4fff81c0ff88ffffff4fff8feaffaa48ff807",
  "2fff25dff9f50ff94f7ffd560ff81fffff3dfffdf4fff8f64ffa0ccffff71ff9140ff8g115/c0f08048f88",
  "8ffffff55f391eaffaaffffff55f5d740f18ff1f5b162faa3fff2a35fffdffff18f6ff5a1c8f8cf71f995f",
  "fffff0fff898fff904ff9801fff8fcfffc01ff1822ff2f61ff395fff190fff1d9eff889fff2a31ff1ff0ff",
  "18f2ff4a0fff88fffffff0ff2cf"]

/-- Packed bitset 23 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask23 : Nat := sunMask% [
  "f4ffc1f4f4c1fdf4d1ffffdff4f6c3fcf4c1fff7f3f7f7f7f4f5c1f5f5d1f4fec1fff6e3fff5dffff5cff4",
  "f4e1fcfccff5fdd1f4f6cf98ff8999f99988f888ffff9fffffff88f889aafffa9df99d98f988f9f999a8f8",
  "89fffeef9ff99f88f98facfca8f8f88fffffff99fb9g217/01ff8fc4f4cf08f08f0fff8f40f28f08f08f22",
  "f2ff15f1ff00f18ff1f19ff0f88ffff2af1ff19f08f18f35f5bfffffff31ffbf00f28faaffab88f88888ff",
  "889fff8ff8fa8888ff88eefefe9df99f88f988f9f999a8f889ffffff9ff99ffafbafbcfca8f8f89fb9f999",
  "aafaafffffff88ffc889f8c81ffffff9f3d108f0c2ffffff3ff3f708f1c0fdf5d528f8d1fff2e31ff1df2a",
  "f3ef2cf6e088facf39f9f1ffffff80ff8181f08088f0808fff8fd1f3f188f080a2fff295f1f580f190f1f1",
  "93a0f881fff3b39ff19f88f18fa4f4a288f88fb1f99180f38ff4fff5f0f1f2f8fff0fffffff0f3f2f8f9f8",
  "f2f3f2f7f3f7f0f1f0f1f1f1f0f9f1fff3f3fff5fff8f1fff6f7f2f8fbfff1f9f1f4f7ff33ffffb3f7bf2a",
  "f6afffffff62ffaf2af6afaafeff37f7bf22ffaffff7bf66ffeffff6efbfffbf2af7afaefebg13/aafeaff",
  "fffffc4f4f5fcf4e4ffffff55f7f54cf4e4fffffff5f5f555f5f7f5f5f5fffffffff6e75ff5ff4cf5ef6ff",
  "4efdffdff75fdf544f6efffffff9ff280ffffff0fff8f62f2a208f28222f2f215ff970ff380f1f39f21fa8",
  "1fff2a31ff39f08f38f24f7a088fa8f31fb9100ff8f20fff1a0fff139ffff2fffff60fff128fff3ffffff3",
  "5fff5fffffff1fff320fff1fffff33fffff28ffff24fff1a8ffff31fff320ffff80ff8180ffa188f0818ff",
  "f8ff0f281fffffff2ffff95f19580f183f3f3bfeffcc5fff2f39ff19fbbf3afa5f4a1ffffffb1f99ffffff",
  "f00ff85f0ff8408ff840fff9f44ffc408ff9422fff69dfffdccffccf3ffb720ff9fffffb7ffffff0fff8f2",
  "fffa4ccffcfffffff11ffff2fffa3aff2a26fffe62g11/2fffb22ff2f2fff3b7affbaafff3bf2ffaf3fff2",
  "a33ff3bf2ff3af2ff7b2affaaf3ffbb32ff2af44ffc5fff08008f2821fff9f40ff80f8f08022f2f215f195",
  "00f181ffffff20f881fff2a31ff19f4cf5cf24f4a0ffffff31ff914ff6cf4fffcfc4f4c44cf6f44fffcff4",
  "f6cf4cf4c466f6f677f7f744f5c4f5f5d564fcc5ffffff5ff5df6ef7ef64f4e4ccfccf75fdd544f6ff22ff",
  "a3ffffff2af2a22fffaf62f2a22af2a222fff2f7f3b7f2ffa2f3f3b322faa3fff7e7bffbbf2af3bf26f6a2",
  "aafbaf33fbb3ffffff22ffa380f0824cf5c40fff8f40f38008f1b2fffffff5f19500f180ffffff21fa81ff",
  "f2af3ff3bf09f39f2ff4a08ff88f75fdd5f0f28ff4ffa584f2a40ff2a50fffaf44f2af0cf2a426f2ff1ff3",
  "b504f3bff5f3b524faa5fff2a71ff3bf0ff3afffffff8cfaaf3ffbb5g115/0ff81f0f880f8fa88ffffcff0",
  "fa80f8f881f3fbf3f5f995f0f980f1f991f0f881g10/9ff8f98ff4fcb0f8f88ff1f9f1f0fa8fffff81fff0",
  "80fff180ffff8ffffa88fffa88fff3f3fff195fff3a0fff999fff891fff2a3fff99ffff19ffff4affff88f",
  "fff991fffa8f30ff8fb0f08f38f0ffffffff70f38f38f09ff3f3ff35f19g11/9f31f99ffff2afffffff38f",
  "18fffffffb8f88f31f99f30f28fc6ffc782f080cff4c48fff8fc2f2908af080a2f2f297f195fffffff3f19",
  "1e6fcc5fff2a39ff19f8ff18fffffff9ff99fb3f9b1c6f7ff4fff81c0ff80ffffff4fff8feaffaa48ff807",
  "2fff255ff9f50ff90f5ffd560ff81fffff3dfff9f4fff8f64ffa0c8ffff71ff9140ff8g115/c0f08048f08",
  "0ffffff51f391eaffaaffffff55f5d740f18ff1f1b162faa3fff2a35fff9ffff18f6ff5a1c8f88f71f991f",
  "fffff0fff818fff900ff1801fff8f4fff801ff1822ff2f21ff395fff190fff191aff889fff2a31ff1ff0ff",
  "18f2ff4a0fff88fffffff0ff28f"]

/-- Packed bitset 24 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask24 : Nat := sunMask% [
  "g10/d5ffffd5g34/d7fdfffdfdg27/7fdffdffffffdffffdg325/9fff9fdfffdf5fffdf3fffffdg14/bff5",
  "fffffffff9g11/dg13/5ffb9g13/bfffbf1fff9g120/dbffbdf9g29/dfffd9ffffddbfffdg13/bffbg14/b",
  "ffbfbffffffd9fff9d5fff5fffff19g17/bffff3d5fff591fff1fdfff7bbg16/bdfbbffffff799fbbfbffb",
  "f1b1fffffdfffff5g17/5g13/bfff7fffff5fffffdfffff5g17/9fbfff7fffff9fbfff1fbfffdg11/7ffff",
  "3g23/bg11/3bffbg25/7g23/bbffbffffffff5fff5fffff5ffffffd7fff7g13/dfff7f7fff7g24/ddg22/d",
  "5g14/dg11/dg19/d5ffd7bfff91f5ffdg19/bbfbfff7ffff9fff9fb3ff9fffffffbg10/53fffff7g10/5g1",
  "2/7ffff5fffffffdfff7bdg16/7fffff7ffff7bffffffdfff33ffffffbfffbf7fff7bffbfbbffffff7g17/",
  "7fffff7fff7g24/bbfbbff7fff7fffffff3ffbfffffff9dffdffdfffdffffff1fff9fddfffdffffff3ffff",
  "fdffffdddfffdf7g22/3fff9g19/57ffffbfffbffffff77ffff7bg17/bffff7ffffffbfffbfffffff3g17/",
  "3fffff7fffffbfffbfbffbb7bfffffdg10/55ffffbffffffdffffdg11/b7ffffd5g11/7g23/7g16/3fffff",
  "fdg17/dfffdffdg16/77ffffd5ffdfffffdf7fffdg13/7g11/dfffdg25/7ffff37ffffff7fff7ffffff3g1",
  "0/7fffffff7fff77fffbg13/3bfbbf77fff7fffffffbfbbbfffffffbfffbfdffdg32/5fff5b1ff91ffffff",
  "b3ffdg13/3ffbbf7ffff7fffb9fffffd5ffff9ffdffffdffff55ffff55g23/5ffffd55fffff5fffdg18/7g",
  "22/7g115/dfff9fdfffdfffbf9fffffff5g13/bf3fffffffdfff5fffff5f1g23/7fff7fdfffff1fbf1g115",
  "/bfffff5ffff7ffbfffffffff5g52/39g10/bbffffb5ffff33g112/dfff9fd7ffdfffffff5fff9g19/5fff",
  "dfdfff9ff7g34/dffffff3ff9fdbff9g115/ddfffd7g16/dg12/ddffff5dfffffffff77g28/7fdfffffdff",
  "f5g12/dffff5g29/77ffff7ffffb7g24/1fffbg19/3fffff"]

/-- Packed bitset 25 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask25 : Nat := sunMask% [
  "g55/dfffffdg27/7fdg609/dfffffdbg17/bg30/bfffbg35/3dffff5b9fffbfffff7bbg16/bdfffffffff7",
  "bg12/1fffffdg41/7fffffdfffffdg23/bg11/dg148/dffff7g48/dg71/d5fff7bffffff5g249/7g18/bg1",
  "7/3g17/7g18/7g22/bg24/7g22/bg22/7ffffffbg11/7g17/bg137/dg41/77fffffdg40/dg42/7g10/7g41",
  "/bbg71/dg65/dg16/5g23/5ffffdg11/dg181/7g15/3fffffffdfffdfffff5fbg27/7g127/bg23/7g52/bg",
  "11/bbg11/3g377/dg41/dg58/7ffff7g30/9g29/"]

/-- Packed bitset 26 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask26 : Nat := sunMask% [
  "g52/dffdfffffdg27/7fdffdffffffdffffdg377/dg29/dg23/dg161/ddfffffdffffdg13/bg30/bg39/7d",
  "ffff5f7fff5fffff7fbg16/bdfffffffff7g11/df1fffffdg41/7fffff5fffffdfffff7g17/9g11/9fffff",
  "dg46/bg95/dffff7g23/7g24/dg23/dg58/5g54/bg46/7g149/7g18/bg17/7fffbg13/3g18/7g46/77g40/",
  "bffff7g36/bg29/dg23/dffffdg11/b7ffffd7g35/7g23/dg41/77fffffdffdg11/dg25/dg64/7fffffff7",
  "fff7g18/bbg71/dfffffdffdg41/dfffffdg25/7g23/5fffff75fffffffffdg209/5fffff5f3g27/7g205/",
  "9g10/bbg10/73g377/dfffffffff7g29/7fdfffffdg52/7ffff7fffff7g24/9g23/7fffff"]

/-- Packed bitset 27 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask27 : Nat := sunMask% [
  "g16/ddg37/dfffffdg27/7fdffdffffffdffffdg329/bg59/dg17/dg23/dg168/dg18/bg29/ddg15/dg23/",
  "7dg16/7g19/dfffffffff7g11/5f5g190/7g27/bg18/5ffffffdffff7g17/7g30/ddg22/d5g59/dg22/bff",
  "ffff7ffffdffffff7g10/bg17/7g10/5g12/7ffff5fffffffdfff7fdg22/7ffff7g11/77g83/bfffbff7ff",
  "f7g18/dfffdg13/7fffbg13/7fffffdg35/7fffdg19/57g21/7g23/7g36/3fffff7g23/dg23/dffffdg11/",
  "bg42/7g16/7ffffffdg41/7g21/dg13/7g11/dfffdg30/77g10/7ffffff7g10/7g11/7g18/3bg75/dg16/d",
  "g29/dfffffddg23/57g23/5g16/dg18/7g22/7g115/dfffdg11/9g23/3g17/5f1g23/7fff7g204/39g17/7",
  "ffff73g112/dfff9g13/7fffbg19/5g47/dfffffffffdfdbffdg151/ddg47/dfffffdg51/77ffff7g34/bg",
  "19/7fffff"]

/-- Packed bitset 28 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask28 : Nat := sunMask% [
  "g17/5g35/7fffffdfdg27/7g11/dg342/7fffff7g20/bg38/7g149/bffbffbg40/dg18/bg30/dfffdg11/d",
  "g23/7dffffdf7fff5fdfff7g19/dfffffffff7g11/5f5fffffdg23/7g13/bfff7fffff5fffffdfffff5g17",
  "/9g17/5fffffdg53/bg28/7g24/bg28/dffff7g23/7g24/dg71/d5g11/5g41/7g123/bg12/bg24/7ffffff",
  "fff7g24/bbfffffffff7fffffff7g10/ddg16/3fffffdffffdffffff7fffffdffffffdfffdf7g22/bg23/d",
  "7g16/7ffff7bg22/7g36/3fffff7g16/7g156/77fffff5g28/7g11/dg34/7fffffff7fff7ffffff7g18/7f",
  "ff7g18/3bg29/bg41/dfffdg13/bg16/bg14/bfffffffdfffffffdg10/5ffff57g23/5ffffd77fffff5fff",
  "dg18/7g22/7g119/bg11/9fffffff7g15/3fffffffdfff5fffff5f9g27/7g127/bg10/7ffbfffffffff7g5",
  "2/3g11/bffffff7fffff3g112/dg17/7g23/7g12/7g34/dg11/dg161/7dfffffffff7g37/dg51/77ffff7f",
  "ffff7g24/1g29/"]

/-- Packed bitset 29 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask29 : Nat := sunMask% [
  "g10/d5g43/dfff7f5fff7g19/5fff5ffffdff7ffddf5ffdg326/bffbfffffdg32/7g17/7ffdg17/dg17/bf",
  "ffffdg115/cfffeeg47/5fffff7g12/afffefeffff4eg17/d9ffdfddffddg29/7g16/d7fbff9g13/b9ff9f",
  "fffff7ffffffbfffddb1ff9g191/eg19/bfffbffffffffdfff5g12/dffff5g48/ddg10/dg11/57g40/6fff",
  "f7g13/dg22/afffff65fffccg11/1fffffabfffffffff7g17/7g12/7ffff7g11/7fbfff7g12/afffff6fff",
  "f3efffff7ffffb3bfffffdff8fcdfff5g30/d5g21/7g12/bfffafe5ffa5fffffff9g10/8fff8g31/affffe",
  "dg35/efffcf7fffbg13/17ffffbfffbg31/affff2g23/3g12/afffff6fffbag12/bfffbfcg10/6g12/dfff",
  "f5g11/bg23/3g12/cfffff7ffff3g11/b7fffffcg35/7fffff7g18/dffdg13/eg11/cdffdg42/7ffffff3f",
  "fff6fffff7g11/7fffff3g16/bf7ffff7g11/bg10/efedffc6g31/5fff5g13/7ffdg13/efffdf7fffe4fff",
  "fdff5ffddf7g10/cffff4g30/5g16/dg18/efffefffffffefffff7g120/9g39/3fdfff5g10/d5f1fff7g19",
  "/5ffb2fffffff1fff9g10/efffffeeg29/3fffff7g17/7g35/bg67/3g17/9g16/37ffff31ffffcfffffcg3",
  "5/d7g17/7g16/8g17/bbfffff7ffffefffafeg29/7fffff7g18/3g16/efffefffffffeffffffbffbf73ffb",
  "g115/edg35/dg17/bg22/7ffffffdffff7dg52/5ffff7g11/dg42/3fffff"]

/-- Packed bitset 30 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask30 : Nat := sunMask% [
  "g61/7g23/7fff7g346/bg320/bg39/7g19/bg16/bfffbffffff7ffffffbg413/bg29/bg100/bg91/7fff7g",
  "18/bfffbg31/bg71/bg35/bffff7g36/bg70/bg59/bg48/7g106/7fffff7g210/7g174/bg59/3g23/7fff7",
  "fffffffbfffbg175/3g17/bg16/bg123/bg37/7g54/bffbg176/bg88/7ffff7g60/"]

/-- Packed bitset 31 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask31 : Nat := sunMask% [
  "g61/7g23/7g17/7g329/bffbg300/eg340/bg104/7g88/e7fffeeg17/bg83/efffffeg10/bg10/efeg77/e",
  "7ffeg19/afffeg31/ag71/bg64/bg18/effffeg18/eg10/eg29/bg23/bg35/bffffffeg148/eg70/eg38/7",
  "g17/7g26/eeg13/7g10/effffeg78/eg126/bg59/3g35/bfffbg10/efffffeeg29/bg59/bg67/3g41/3g47",
  "/7g17/7g41/7ffffeg35/7fffff7g18/7g28/eg186/bg88/7g65/"]

/-- Packed bitset 32 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask32 : Nat := sunMask% [
  "g61/7g35/7fffff7g329/bg59/7g365/7g323/7g89/7g22/bbg59/bg16/efffffeg16/bg10/efeg75/efe7",
  "ffeg23/ag31/ag45/eg25/bg77/eg29/eg10/eg29/bg36/eg22/bffffffeg148/eg70/eg73/efffffffffe",
  "g25/effffeg70/efffffffeg126/bg59/3g35/3fffbg10/efffffeeg29/bg59/bg67/3g35/7fffff7g112/",
  "efffffeg29/7g24/7g16/efffefffffffefffffffffbff7g173/bg154/"]

/-- Packed bitset 33 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask33 : Nat := sunMask% [
  "g61/7g23/7g11/7fffff7g329/bffbg422/7g214/bfffbg103/77g89/7g22/bbg59/bg34/7ffffb3bg47/7",
  "g34/bfffbff7g11/bg10/bfffbg31/bg65/7fffffbg77/bg23/bg46/bg59/bg48/7g166/bg210/7g120/bg",
  "59/3g35/3fffbg175/3g17/bg16/37ffff33g116/bg31/7g63/bg176/bg88/7g59/3fffff"]

/-- Packed bitset 34 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask34 : Nat := sunMask% [
  "ffffefffffeg50/7ffffffffeg11/eff7ffeffffffff7fffff7fffffbg15/eg18/abg10/bbfffffbfffffb",
  "g16/abg22/bg221/abffffeffffffbg10/7g11/2ffffff7ffff23fffffbfffff3g16/efffff77g10/33fff",
  "f37fffffbffffffffeefbffeeg23/efffffffbfffefbfffbfbg17/bffefffffeffffffffbfffbg114/efff",
  "efefffeeffffeeg18/effffeg36/efffeg20/7g112/bg23/7g11/bg33/eg61/7g23/77g28/efffff6g17/7",
  "7g41/3fffeg19/3fffffffffbfffffffbfffff7g11/3fffbffffffabg53/bfffbf3g16/efffff6g11/73ff",
  "fb37ffffffffefeffffffbffeg20/3ffffb7ffffag22/bffffffbfffffe7ffeffffffff3g11/bffeffffff",
  "ffbg22/bbffffbfffffeg12/bg20/ef6fffffeg11/7fffffbfffeg11/eeg18/effffeffffffeffffeg24/b",
  "fffef7g17/3fffffeg10/eg12/7g11/6ffffbffffffag29/eg17/bffffb7g41/7g12/7fffeg24/efffffeg",
  "11/7g11/efffeg19/7g11/7ffffag17/bg10/eg13/7g16/bffffffafffefefffeeffffeeg30/affffeg24/",
  "afffff7fffefeg23/efffeeffffefffffff7g23/e7g11/7g20/efffffffefffff7g120/bg11/bffeeg19/3",
  "fffbg19/3g17/bffeg18/bg10/efffffeeffffeeg23/bg11/eg16/ebg16/eg12/bg43/3ffffb7g17/3g17/",
  "bg16/37ffff37g112/efffffeffffeg24/77fffeffffff7ffffeg17/bffffffefffeff7ffefefffff77fff",
  "f77g125/bg35/bfffffbfffffbg46/efffeg11/eg24/ebg10/efffffbg10/ebg10/ef6fffeg13/3fffff"]

/-- Packed bitset 35 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask35 : Nat := sunMask% [
  "g61/7g23/7g11/7fffff7g329/bg11/bg29/7g17/7g262/efffefefffefffffeeg18/eg41/efffeg20/7g2",
  "44/7g53/eg23/77g41/7g47/7g11/3g10/abg59/bg16/efffffeg16/bbg11/effffffbffeg20/3ffffb7g4",
  "0/e7ffeffffffff3g14/eg31/bfffffbg39/eg19/7fffffbg15/eg85/3fffffeg10/eg12/7g16/bg36/eg1",
  "7/bffffb7g41/7g95/7g11/7ffffeg59/bg10/efefffeeg66/efffffffffeg25/efffeeffffefffffff7g6",
  "5/eg138/bg23/3fffbg19/3g20/eg18/bg10/efffffeeg29/bg103/bg23/3g34/b7ffff37g112/efffffeg",
  "29/7g41/efffeff7ffffeg11/77g125/bg47/bg62/eg65/eg19/3fffff"]

/-- Packed bitset 36 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask36 : Nat := sunMask% [
  "g97/7fffff7g329/bg326/eg11/eg331/7g78/7g41/7fffeg43/7g22/bg123/eg20/3g47/7g11/7g14/eg3",
  "1/bg71/bg118/eg12/7g16/bg54/bg47/7g75/eg19/7g11/7ffffeg185/effffeg200/bg35/3fffbg70/ef",
  "ffffeeffffeeg23/bg103/bg59/7g154/7g66/7g224/eg103/"]

/-- Packed bitset 37 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask37 : Nat := sunMask% [
  "g97/7fffff7g329/bg11/bg89/7fffffbfffffffffefbffeeg202/eg422/7g101/3g10/bg54/bg41/3g26/",
  "eg80/7g14/eg37/bg65/bg118/eg12/7g71/bg123/eg19/7g201/eeffffeg200/bg11/bg98/efffffeeg19",
  "3/7g129/eg316/eg103/"]

/-- Packed bitset 38 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask38 : Nat := sunMask% [
  "g97/7fffff7g329/bg11/bg41/bg53/bffffffffeffbffeg209/eeg29/eg174/bg23/7g107/7g23/77g53/",
  "7g41/3g59/bg10/bg54/bg68/eg20/3ffffbfffffbg29/bg18/7g52/bg143/bg40/eg12/7g11/7ffffbg54",
  "/bg47/7g12/7g82/7g11/7ffffeg184/eeffffefffffff7g24/7g179/bg23/3g80/eeg58/eg133/77g129/",
  "eg24/7ffffeg54/7g297/eg37/"]

/-- Packed bitset 39 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask39 : Nat := sunMask% [
  "fdffd9fdffddfdffd1g10/dbg11/3fffff7ffffd1fdfdddfdg31/ddffffdf1fdffdfdfffdd99fbd9g29/bf",
  "dfddd99ffd9f9f9dff9fddg13/b9f9dg19/99fbdg217/d9ffdffdfddf59ffff7fffffddffdfffffff7ffbf",
  "f75f9ff5fffdffbfbfff5fddffffbffffffff5dffdf77g10/71ffff5ffbdfbbffffddfddfd9ffdfbffffff",
  "9ffdg20/bfffff9fddffbg35/dfddfbbg16/9ffbffbg23/bffbg13/dfffffffffbffffffffbffbg14/bffb",
  "f9ffffffddffddddfdddfdfdddffffffd5g11/7fff7f7fdfdddffd5fdfdd7f7fdg14/dffddff7fff7fffdd",
  "fffffd5d5ffdg109/bbffffbbg16/73g22/bbg28/3bg22/bbg10/ddfdfdg12/57fff7g17/777fff7fdfdf5",
  "g18/5dfdg14/77fff755g14/dg26/7fff7f5ffdfffffd7f9fbdff1ffdg14/bfffff7ffffffffdff3fbf7ff",
  "ffffbbfff9b9fffd79ffff7ffffff9fff1g12/7dfff5fffffff9fff3f9g17/dffff7ffff7ffffff79fff3b",
  "bffff9dfff9ddfff9ddfdd5bffffff9ffd9fffffff7ffffb5fdd59fffd3fffffffffddg13/bffbfff7fff7",
  "fffffff3fddfffffffddffddffffdd3ffff73fffff5fffddffffff77fff7bdfffdddfffdfffffffdffdg13",
  "/7fffdf7ffff7g12/57fffffffffbbffbfb7ffff73g22/3fffff7g21/bffffffff3ffbff7g11/bffbf33ff",
  "fffdfffdffffffb1fffd3ffffff5fffd9ffffff7ffff3g10/dg25/5fffdf7ffff7g11/35fffdfffffffdff",
  "ddf7g23/7fffff7ffffff5ffdg10/ddg13/7g11/dffddff5fddg19/7ffff7bfffff7ffff3ffffff77fffbf",
  "ffff7fffffffffbf3f3g16/3bfbff77fff7fffffffbfbfbg11/bbff9fb7ffdf53fffff7ffff1g15/9f5fff",
  "ff5g15/bffffffff3ffbff7ffff7fffdfffffdf5fffbfffdffffddfffdfffff57fffff7g11/7fffff7ffff",
  "5d5fffffdg22/5g11/dfffff7ffff7g115/dfff9fffffff9fbf9fffffff5fffbfffffff7fbf7fffbfff1ff",
  "f1f9fff5f1g23/7fff7fffffff1fbf5g114/bbffdffffddg13/73ffdg13/77g14/dff3g16/39fddg11/df3",
  "3ffdf33g112/dfffdfd9ffdg25/7ffffffdffff7fffdfffffdg19/7g11/dfffff75ffdf51ffdg115/ddfdf",
  "fddfdffffffff55g17/dfdff55fffffffdfff7g22/7fffffdfffff75fdg14/bffff9fff9fdg18/7ffbf77f",
  "fff7fffff7fff9f9fffdg17/9g11/dffffffff3ffbff"]

/-- Packed bitset 40 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask40 : Nat := sunMask% [
  "g16/d7g34/dfffffdffdg32/dffffff7fdffdg42/bffffff9dffd9fdg22/b9ffdg19/99ffdg229/5g11/dg",
  "14/bg24/dg13/dfffdf7g17/dfffdg121/9g46/dg18/bg46/dg23/7ffffffdffffffdfff7g29/7g13/5g16",
  "1/bg28/3bg22/bbg28/dffff7g23/7g24/dg81/dffdffdg26/7ffffffffdff7g171/7g24/bffffff7fff7f",
  "ffffff7g22/bg11/dg11/7g11/ddfffdfffffffdg20/dg19/d7g16/7ffff7g23/7g36/3fffff7g16/7bg16",
  "2/5ffdg11/dg13/7g11/dfffdff5ffdg24/7g11/7g29/7g19/bfffff7fff7g23/bffffff7ffff7g35/7g24",
  "/3fffff7ffff7g11/5g23/5g30/dffffffdg22/7g22/7g119/bg11/9fffffff5g13/bf7fffffff9fff1fdf",
  "ff5f9g27/7g126/bbg23/7g52/3fffdg11/dff7ffdfb3g170/dg31/dffffff7ffdfdfffdg157/5dg47/dg6",
  "3/7g48/bfffff"]

/-- Packed bitset 41 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask41 : Nat := sunMask% [
  "fdffdfffffdg47/dffdg32/dffffffffdffdg600/dg48/ddffddddffddg29/7g17/7g22/dffffff7ffffdf",
  "ffffd7f5ffdg157/bg29/7g23/bg12/dg16/5ffff7g18/77fff7g24/5dg22/55g47/7fffffffff7fdg23/b",
  "fffff7g11/3g10/bbfffdfdg10/7g10/5g12/7ffff5fffffffdfff7f9g17/dffff7ffff7g11/3bffffffdf",
  "ffdg36/b5ffdffffff7g24/bffffff7fff7fffffff3g10/dfffdfffffffbfffff7g17/7g41/7fffdg19/57",
  "g21/7g23/7g36/3fffff7g17/3fffffdg11/bg11/5ffffdg11/bg36/5fffff7g16/35g47/7ffffff5g14/d",
  "g13/7g11/dfffdfffffdg24/7ffffff7ffff7ffffff7g10/7g30/7bffff77fff7fffffffbfffbg23/77g28",
  "/5fffff7g24/3fffff7ffff7g11/7g12/dffffdfffff77g23/7ffffff5g28/7g22/7g115/dfffdg11/bg23",
  "/7g11/3fffff5f1g27/7fffffff1fff7g138/7g36/3g16/39g16/b7ffff37g112/dfffdfddffdg25/7ffff",
  "ffdg14/dg31/dffffff5ffdf55ffdg115/ddg16/7g18/dffff7dg34/7g12/dg21/dg29/77ffff7fffff7g4",
  "8/3fffff"]

/-- Packed bitset 42 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask42 : Nat := sunMask% [
  "g115/bfffbg29/bffffffbbfffffbfffffbg40/bffbg219/bg11/bg22/7fffff77fbfffffffffbg13/bg14",
  "/77g10/73ffff7ffbfffbg11/bg35/bfffffbfffffbg370/bffffffbg16/7g24/bg28/7bg52/7g23/77g46",
  "/77ffff77g41/7fffff7g13/bfff3g23/7g11/3fbffffffffbbfffffbg47/bfffffbg35/bfffbbg16/bg25",
  "/7ffffb7ffffbg29/bffffff7g11/7g22/bg24/7ffffbg60/7g13/bfbg66/3fffff7g17/3g16/bbg11/7g1",
  "1/7g41/7g22/b7g41/7fffff7ffffff7g28/7g53/7g11/77fffbg15/bfff3g17/bffff77g11/bfbfbg15/b",
  "fbg12/7g44/bffffffff7fffff7g20/bg26/7g53/7g17/7g132/bg23/7g23/3g178/7g17/77g17/3g16/3b",
  "g16/37g154/7g41/7g17/7fffff7g232/bg27/bff7g14/bg44/3ffbff"]

/-- Packed bitset 43 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask43 : Nat := sunMask% [
  "fffffffdg49/dg35/dfffffdfffdg10/99fbd9g29/bffffff9ffffbfdffdffdfddg14/dg22/9dg244/dg11",
  "/7ffbg23/dg14/dfffff7g17/dfffffbbffffddfdfffbg41/dfddg61/bg46/dg18/bg22/dg12/dffdfdg36",
  "/dffffffffdfffffdg14/dg14/dffffffffdg113/bffffffbg41/bg28/3bg22/bg12/dfdg14/dg23/77g28",
  "/ddg22/d5g14/dg44/dffdff5ffdg20/7g13/bg116/bg10/bg17/bg18/bg29/bffffff7g32/dg38/dg11/d",
  "ffdg38/7g10/bg71/3fffff7g17/bg250/bffffff77fffbg19/7g16/7bg21/bg12/bff9fbg17/9g48/7fff",
  "ff7ffffffffdfffffdfdg12/ddfffdg24/7g11/dffffffdg22/7g11/dg138/bg23/7fbfffffffff5fffffd",
  "fffffdg154/bbg56/dff7g16/7dg16/bfffdfb7g118/dfffdg25/7g11/7fffffffffdg31/dg11/dg119/dd",
  "g16/dg23/ddg11/7g22/7g29/bffffbg27/bg62/bfffff"]

/-- Packed bitset 44 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask44 : Nat := sunMask% [
  "f155ffcddcfff77fffffffff0g11/7373ff016fff034fff4fc4ff0f4cff0141ffffffff0b40ff4544ff5fc",
  "4ff0140ff0160ffd9dcff99cac8fbeaefffffff8fcfc8ffffffebeaeaffffff89cfcc89cfcfffffff89c8c",
  "fffffffcfccfcffeeeg13/89c9e989dcdccdccecg12/2f6feaffffff63666a89cdcfa9ffcc09f46c0fcd4f",
  "8144ffffffff0bf4f8555d5d4fc44c01c559f1446805545c8dc8caf76afaffffffff4f48ffffff6762ea05",
  "414f054f4c0dc05c0f486f054f4fffffff4f46fd4fc5cd4fcf4cf54f5d1d51fb01ff5fa9c8cff36affffff",
  "ff0fffcfffffff636a6f21494f454f4ff9ca6fffc8cff1f84fffffffcfccff454c4f4fcc4f01485f01486f",
  "01545c89dcc8f3666affffff0f4f48g12/01454f014f5c99eccccf7c6f65f46g13/45544d5fd55d45465d1",
  "15ff9g108/0f545c8fc8c8ffeaeag18/6fe26a1f51ffffffff0fc04f0ff84f8fc8cfffffff4f64fc4f444f",
  "4fc64c9fddd90f406cg108/1175fdfbe8e8g12/2f6f68ffffff63eaeb41616f89efec09e26c0f786g13/0b",
  "62fc45e46dffe4fc5f60f9016069015c5c99d9ddg12/5f5f5dffffff63626effffff336f6e5dd55d0f484f",
  "01404fffffff0f40fc4f444dffcecc01405d41f06cfffffff9c9cg26/3737bf3636fff4f4dfdc04eff486f",
  "f1404fffffffff44fef5445dffd44cfb627bffffffa1545cf9c8c9f3736affffffaf4f68ffffffe76e6ef5",
  "4d4fa14f4ca9c05dafc84fa1407fffffffef44fde5446fefc44cf351d9a9c8e805f4ff89fcc9f3f2ebffff",
  "ff0fff49ffffff63ff6b01f3ff03ff4d09ff4d4ffc4f01f0ffffffff3ff5f955f55dffffff67f67f4ff069",
  "f1545ffffffff3626fffffff0f4f4fffffff73f37f11535f214f4f0fc04f8ff8cf277fffffffff1b40ff45",
  "c44f4fdc4f01445f45446fff755f9ff9d9ff7f7bffffff1fff59ffffff7f777f5f715f9fffdddff55d1f79",
  "df1f7f5fffffff1ff1f95f75fd5ff5dd1f71591f71f94f54fd8fc9f8ff62ffffffff0f4ffaffffff6f62fa",
  "ffffffff4fff8fd8fc0f48ff0f40ffffffff4f44fc4f44ff4fc4fc0f5ff91f57fdffffffcdccccf766fag1",
  "8/6766fa0f474f854f4cffffff0fcc4f45545fffffff0f66f84f454d5fd55d1755590f44f8777ffeffffff",
  "f7f6feffffff7f7ffeffffff776ffef767ffffeffeffffff7f6efff766ffffffff7f66fe7766ff7fe6ffff",
  "eeff7f66fe9fdcfcafc8f8ffeafaffffff8fcff8g14/cdff8fcffc8fc8fccfcfff8fc8ffffffffafc8ffcf",
  "ccffcfccfc8fc8fdcfc8f8f5f55f8dffe8f7666bffffff0f4f4fffffff77776a2f454f8f4f4c0dc46f2f4c",
  "4f0544ffffffff0f44f855555d4fcfcd054459ffffff337f7fdddfdff3f37fffffff1f5f5fffffff73737f",
  "11517fffffff19d95f9fdbdf1151dfffffff1b53ffd5555f5fd55ff1515f51517ff3767efffffffb626aff",
  "ffff2f6f6affffff73737fabebef236f6e2be26e2f6e6g13/2be6fa6f666f6ff66e3fe27f2ff26aff767ef",
  "feeeefffbfbffffffff6f6affffffffefeeff636fff6f6fffe26fff6b6fff626fffffffff62fafff66fffe",
  "66effefffffeaea23545eabeeeag12/2f4f48g12/21554f6d4f4c39f44c3f7f7fedcccfffffff2bccf8654",
  "44d7fd44c27445921f468g108/2f7f7e9fc8e8fff3fbffffff0f4f48ffffff6f6e6eff414f3f5f5d0fc04f",
  "0f4f4fff454fffffff4f40f8ff444f4fc44f1f51790f41f821f45cfdf8c8f3f26affffff2fff4fffffff73",
  "f37b21f14f23ff4c29f04c2ffc4f21ff4ffffffffbf0f865f64f7ff55d21f0fd65f4fdffffff89eaf8fbea",
  "faffffff0fff58fffffff3f37b4de55f91ff5d0be05c2fea7f09f1dfffffff2be2fa55e45d4fe65c01e45d",
  "27e27aa9dedca9caf8fbfbffffffff2f4f48ffffff63636a75c74f216f4ca9caccafcacf61426ffffffffb",
  "42f865464f6fce5c6142ff21c2f8"]

/-- Packed bitset 45 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask45 : Nat := sunMask% [
  "f155ffcddcfff37fffffffff0g11/7373ff014fff014fff4dc4ff0f48ff0141ffffffff0b40ff4544ff5fc",
  "4ff0140ff0140ff99dcff99c8c8fbeaefffffff8fcfc8ffffffebeaeaffffff89cfcc89cfcfffffff89c8c",
  "fffffffcfccfcffeeeg13/89c9e989dcdccdccccg12/2f6f6affffff63666a89cdcf89ffcc09f44c0f4d4f",
  "0144ffffffff0bf4f855555d4fc44c014559f1446805545c8dc8c8f762faffffffff4f48ffffff67626a05",
  "414f054f4c0dc05c0f484f054f4fffffff4f44fd4f454d4fcf4cf54f5d1551fb01ff5f89c8cff36affffff",
  "ff0fff4fffffff636a6f01494f454f4ff9c84fffc8cff1f84fffffffcfccff454c4f4fcc4f01485f01486f",
  "01545c89dcc8f3666affffff0f4f48g12/01454f014f5c99cccc0f5c4f45f44g13/45544d5fd55d45445d1",
  "15ff9g108/0f545c8fc8c8ffeaeag18/6f626a1f51ffffffff0fc04f0ff84f8fc8cfffffff4f44fc4f444d",
  "4fc44c9fd9d90f4068g108/11757df9e8e8g12/0f6f68ffffff63626b01616f89efec09e06c0f786g13/0b",
  "60f845646dffe4fc1f607901606901545c99d9ddg12/5f5f5dffffff63626effffff336f6e5dd55d0f484f",
  "01404fffffff0b40fc4f444dffcccc01405d01f06cfffffff9c9cg26/3737bf3636fff4f4df9c04cff484f",
  "f1404fffffffff44fcf5445dffd44cf3627bffffffa1545cf9c8c9f3736affffffaf4f48ffffffe7666ef5",
  "454fa14f4ca9c05daf484fa1405fffffffef44fde5444fefc44cb15159a9c8e801f4ff89f8c9f3f26bffff",
  "ff0fff49ffffff63ff6b01f1ff01ff4d09ff4d4ffc4f01f0ffffffff1bf1f955f55dffffff67f67f0ff069",
  "f1545ffffffff3626fffffff0f4f4fffffff73f37f11515f014f4f0fc04f8ff8cf237fffffffff1b40ff45",
  "444f4fd44f01405f45446fff755f9ff9d9ff7f7bffffff1fff59ffffff7f777f1f715f9fffdd5ff55d1f79",
  "5f1f7f5fffffff1f71f95f75fd5ff55d1f71591f71f90f54fd8fc9f8ff62ffffffff0f4ff8ffffff6f62fa",
  "ffffffff4fff8fd8fc0f48ff0f40ffffffff4f44fc4f44ff4fc4fc0f5ff91f51f9ffffffcdccccf766fag1",
  "8/6766fa05454f054f4cffffff0f4c4f05545fffffff0f44f84f454d5fd55d1555590f44f8777ffeffffff",
  "f7f6feffffff7f7ffeffffff776ffef767ffffeffeffffff7f6efff766ffffffff7f66fe7766ff7fe6ffff",
  "eeff7f66fe9fdcfc8fc8f8ffeafaffffff8fcff8g14/c9ff8fcffc8fc8fc8fcfff8fc8ffffffff8fc8ffcf",
  "ccffcfccfc8fc8f98fc8f8f5f55f8dffc8f7666bffffff0f4f4fffffff77776a0f454f0f4f4c0dc44f0f4c",
  "4f0544ffffffff0f44f855555d4fcf4d054459ffffff33777fdddfdff3f37fffffff1f5f5fffffff73737f",
  "11515fffffff19d15f9fd9df11515fffffff1b51ff55555f5fd55ff1515f11517ff3767efffffff3626aff",
  "ffff2f6f6affffff73737fabebef236f6e2be26e2f6a6g13/2b62fa6f666f6ff66e3f627b2ff26aff767ef",
  "feeeefffbfbffffffff6f6affffffffefeaff636fff6f6fffe26fff6b6fff626fffffffff62fafff66fffe",
  "66effefffffeaea21545cabeeeag12/2f4f48g12/21554f214f4c39f44c3f7f7fedcccfffffff2b44f8654",
  "44d7fd44c21445921f468g108/2f7f7e9fc8c8fff3fbffffff0f4f48ffffff6f666eff414f1f5f5d0fc04f",
  "0f4f4fff454fffffff0f40f8ff444f4fc44f1f51590f41f821f45cf9f8c8f3f26affffff2fff4fffffff73",
  "f37b21f14f21ff4c29f04c2ff84f21ff4ffffffffbf0f865f44f7ff55d21f0f965f4fdffffff89e8d8fbea",
  "faffffff0fff58fffffff3f37b45e55f11ff5d09e05c2fea7f01f15fffffff2be2fa55e45d4fe45c01e059",
  "23e27aa9dedca9caf8fbfbffffffff2f4f48ffffff63636a75474f214f4ca9caccafcacf21424ffffffffb",
  "42f865464f6fc65c2142ff2142f8"]

/-- Packed bitset 46 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask46 : Nat := sunMask% [
  "fd5dfffdffffff7fffffffff4g11/7f7fff3d7fff0ffffffffcffffcfffff6fffffffff0f4fff6f6effdfc",
  "dffff5dfffdecffdfdcffffeac8fffaefffffffffdff9ffffffffeffaffffffdfefefafffcfffffffffccc",
  "fffffffefcfffffeeeg15/d9fdg108/cfdeddffd8cafffbfbffffffffdfddffffffeffafabfdddf9fffff8",
  "ff8dcffdeefffdfcfffffffcfdfffeg17/bffbffc1fffffbfafffb6effffffff6g11/6b6fff7159ff45fff",
  "ffbfeffffccfffff8ffffffffcfcfff777fffcfccff7159ffd5f9ff89dffff9dcc9fbfeefffffff8fcfc9g",
  "12/b9dfffffffff99fccdfffceffffcg17/eeffffffffddfddg114/cffcfdffecccffeeeeg18/6feefe7f7",
  "dffffffff4ffcdffffcffffeccfffffff4f6g12/eecffffdddffd7g109/91fdfffbfdg14/2fef6fffffffe",
  "beeff71fd7ff9efff0ffeeffffcg14/0befffefeeffffecff7ffdffc5ec6ff57d5dfdfdg14/5f7f5g19/77",
  "7f7f5dfdddff6cfffffccg13/6f6e6fffffff757dddc5fc6dffffffffefcg26/37bfbf37f7fff6f6ffdfad",
  "eff6e6g15/6ffff76e7ffffffdfffbffffffffa37ffffbeffffb7fffffffffaf6ffafffffff76ffef77fff",
  "ffffffbbffffffefffffeg11/6fffe76fffffeffef37ffbafeffe85fffffdffe9ffffeg11/cdffffff73ff",
  "ff31ffff0fff6f0fffcfffff4g13/3fffff77ff7fffffff77ffffcfffeff55f5ffffffffb6fffffffffef4",
  "g10/3fffff9dfdfa16f6fefffefffffcfff7fffffffffbb4fffefefefefffeff35fdfffffffff7ffffffbf",
  "bff7g23/7fffff7bg16/7g15/3fffff7f7g15/bffbffcfffffffeffaffeg11/cffaffffffefeffefffffff",
  "fefff8ffffeffcfffffcfffffffffcfffffefefffffcffeffdffbdg12/dcfccffeffag18/676ffa3f7f7ff",
  "56f6g11/4fff5fdfffffff0f6fff6f6f6fdfdffd375fd9afcffcf77g12/effffffff7g11/777fffff7g17/",
  "7effff6fffffffff7f7fff776effffeeg11/eg10/c9f8ffeffeffffffaffff8g14/ddffefefffeffdfefff",
  "fffffc9ffffffffefcfffefefffefcdfcffddfdffc9fcf5fffffdffecff6fefffffff2f6fefffffff77fff",
  "f3f5fdfafefeffdffefff4fcfff4fffffffff2fcffff77fffefcfed3f5fddg115/3fe7ffffffffbfaeffff",
  "fff6fffefffffff73fbfffbfbfff3ff6f6ffeeffffeg15/bffff6fff6feffeef7ffbffeffeeg109/a3fe5g",
  "19/afffc8g12/71dd5fffffff39ffdcff7f7fffcccfffffff2beg11/dcec375fd9g114/af7fffffcae8g24",
  "/7f6efeff597f3f7f7f4ffceg19/6ffffffffe6fefffff7f5dfd9fd9ffeffefffffaeffbfaeaffffffafff",
  "effffffffbfbfbbbfbffbfffffebffeefffeffffffeg13/effeeg13/effefffffffffdfeffffefffffffff",
  "5g18/dffffd5ffffcffeffffeeg14/6fefff77eeffcfeeff77g21/afffbffffffff2f7f6fffffff6f7bfa7",
  "fff7fff7f7fbffaeefffeeffffe6g13/7f7f7feffefeffffffaffafe"]

/-- Packed bitset 47 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask47 : Nat := sunMask% [
  "g36/7fffffbfffff3g29/3g20/dg18/d9g29/bffffffdfffffbg312/dfdg17/dg14/dg18/dffffdfffffbb",
  "g11/bg28/b9g10/bbg41/dg154/7fffff7ffdffffffff7ffffffffdg14/5g23/dg113/bffffffbg29/bg11",
  "/bffff3g23/3bg125/5fffdd5g14/dg26/7fffff7g172/bffffffdfff9g17/dg12/3fffff1g15/dg13/3g1",
  "8/7g53/dfffffdg14/dg88/bg91/bg48/dg22/bdg191/7g38/9fbg17/9g15/dg23/bg29/dfdg13/dfffdg2",
  "4/77ffff7fffdg17/dg13/7g17/7fffdg128/bfbg21/3fbfffbfbfff7g29/bg19/bg117/bg41/bg208/7g1",
  "1/7fffff7g23/7g17/7fffffdg120/dg35/dg52/77g21/bfffbg23/bff7g11/bffbg44/bffbff"]

/-- Packed bitset 48 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask48 : Nat := sunMask% [
  "g119/bg93/bg219/bfffffbfbfffbg22/7bfffffffbfffffffffbg13/bg26/73fffffffbfffbfffffbffff",
  "fbg41/bg376/bbfffffbg16/7g12/bg11/bg28/3bg52/7g71/77fffff7g41/3fbg17/bg41/bffffffffbff",
  "ffffbfffffbg15/bg25/bg41/3ffffbg16/bg25/3ffffbfffff3g29/3g17/77g47/7g79/bfbg33/bg32/3g",
  "23/bg16/bg17/bg114/7g41/7g53/7g11/77g79/bfbg17/bg39/bg35/bg26/7g11/7g41/7g17/7g132/bg2",
  "3/3fbg39/bg19/bg145/bg48/3g17/37g129/bg24/7g11/7g29/7g17/7g168/7g47/7g34/7g14/bg17/bg4",
  "4/bffbff"]

/-- Packed bitset 49 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask49 : Nat := sunMask% [
  "g117/beafffeeg12/bg18/dg56/bg110/dfffddfff9eg17/ddfffffffffbffffffffdffffffffbfffffeef",
  "ffffcfffffffdg26/bffdg14/eg32/dg20/cffffffffdg14/cfffffdfffffffffbfffffbfffffbfeeg12/d",
  "g25/bfffffffceffffcg30/dg120/dffffeeg29/efffdg17/cfffffccg145/9bfffffbg16/7fffefffffff",
  "fbfefffffffffbg13/cg14/1g17/7ffdg12/ddg18/dfffdg40/ddg28/ddg17/eg26/7g70/bg12/bg23/7g1",
  "7/bg41/3ffffbfffffdfffffffffefffffeg31/1g15/cg13/3g17/77g14/dg32/7g26/eg14/bg14/eff3g1",
  "9/bfbg33/bg181/cfffffeg18/7fffffbg27/dfffffff1g11/dfffff3fffdfbg20/eg47/eg55/bg17/bg88",
  "/eg13/7g11/7fffffffffdg17/cg13/7g15/ef7g120/bg11/bfeg21/3fbg39/bg13/efffffbg144/d9g16/",
  "dg50/7g118/bffffffffbg26/7ffefefff9ff3g29/7g17/7ffdffbffbg11/beffbfaeeg24/bfffffbfffff",
  "fbfffffffeffffffeg160/bffffffff7fffefffffff7ffffeg15/bfffffeeg28/eg14/"]

/-- Packed bitset 50 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask50 : Nat := sunMask% [
  "g118/d8g17/9g11/effffffdg20/eg150/ddfff9cg18/dg18/dffffffffaffffffefffffcfffffffdg30/d",
  "g55/efffffcfffffcffffffffdg29/b9ffffffffeffbg28/bbg11/bfeeffffceffffeg30/dg120/dfffffe",
  "g29/e7ffdg17/cg14/7g137/bffffffbg20/6ffffffffbffff73ff7ffbffff3ffefffffeg14/3g26/e6ffd",
  "ffddg57/efffffccg26/dfddg17/cg41/effffeg159/dfffffdg34/73ffff1fffefffffefffffcg13/3g17",
  "/77g14/5g41/dffdff6fffffefffffcg54/bg33/bg341/eg14/7g26/eg327/bg11/bg23/bfffffbfbfffff",
  "fff7ffeg38/7ffbfffffeg111/bg27/9g13/bffdg169/bg40/efff97f3fff7f7g23/7g17/7ffdffbffbg11",
  "/beffbg14/eg13/bfffffbffffffbffeefffeffffffeg34/efffffffffdg88/77g38/6g12/e7fff7fffff7",
  "fbffaeefffeeg40/aff"]

/-- Packed bitset 51 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask51 : Nat := sunMask% [
  "g24/7g11/77g10/77g40/7fffff77g11/bfffffbfffafbg15/bfffffffbg10/bbfffffbg160/bffffeffff",
  "eg17/efffffff7fffffffffefbg15/efffffeg19/7fffeg13/bbfffffbfffffbg10/bg11/7g11/77fffffb",
  "g40/33g11/bfffefbfffefbffeeg37/bffffffffeg156/effffeeg29/eg174/bbfffffbg16/3fffeffffff",
  "f7bffffffffeg17/eg13/bg17/7g16/eg139/3g59/bg10/bg12/bg10/bffffbfffffff7g10/bbfffffbg41",
  "/3g17/bffebffffeg19/73g10/3g15/eg13/bg17/77g11/bg11/bg22/73ffffbg21/eg29/effbg88/bg11/",
  "7g28/ag12/3ffffbffffff7ffffag48/7fffffbg22/eg24/7fffffbg47/7fffff37g15/eg11/effffff7g1",
  "1/7ffffeg184/eeffffefffffff7g11/77ffffffffeg17/eg25/7fffeg122/bg11/bffeeffffffbfffebff",
  "fffff3g40/bg34/effffeeg17/bg16/eg17/efffffeg23/eg42/bg12/bfffff7g29/bg11/7ffffff7g118/",
  "bffffefffffag24/7ffffeffffffbg41/7fffff7g227/bffffeg18/3fffebffffff7ffffaffffeg17/eg31",
  "/7g11/"]

/-- Packed bitset 52 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask52 : Nat := sunMask% [
  "g97/7g21/bg313/bfffffbfffffbg34/77fffffbg40/73g11/bfffffbfffffbffeg38/bg170/eeg204/bbf",
  "ffffbg16/7fffeg49/bg234/bg10/bg28/bg25/bg41/3g20/ebffffeg31/bg29/bg18/7g23/bg28/bg143/",
  "bg40/ag12/7ffffbg66/bg22/eg78/7fffff7g35/7g201/eeffffefffffff7g21/eg43/7g126/bg11/bffe",
  "eg10/eg216/bg60/7ffffff7g208/7fffff7g251/7fffebg16/eg61/"]

/-- Packed bitset 53 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask53 : Nat := sunMask% [
  "g97/7g65/bg269/bg53/bg40/73g21/efbffeeg37/bg689/bg10/bg54/bg41/3g26/eg61/bg18/7g11/bg4",
  "0/bg143/bg53/7g71/bg107/7g237/eg206/bg11/bffeg61/bg39/eeg193/7g214/7g251/7g83/"]

/-- Packed bitset 54 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask54 : Nat := sunMask% [
  "g24/7g65/7fffff77g21/eg17/bg18/bg167/bg69/eg37/bbg22/bg23/7ffffffbg40/33g21/eg43/bg454",
  "/bg17/7g227/bg48/bfffffbg62/efffffeg80/7g11/bg95/bg88/bg11/7g215/7fffff7g28/eg208/eg20",
  "6/bg14/eg11/eg108/bg40/eg66/bg18/7g41/7ffffff7g208/7fffff7g227/bg23/3fffeg79/"]

/-- Packed bitset 55 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask55 : Nat := sunMask% [
  "g24/7g23/7g41/7ffffff7g21/ag17/bg191/effffeg17/eg35/efffffeg23/eg14/bfffffbg40/7ffffff",
  "bg40/73g17/bfffffbffeg38/bffffffffeg156/effffeeg204/bbfffffbg16/7fffeg49/bg17/7g227/bg",
  "54/bg62/efffffeg31/3g15/eg13/bg17/77g74/eg29/effbg88/bg11/7g167/bg47/7fffff3g237/eeg12",
  "/7g39/eg25/7fffeg122/bg11/bffeg11/eg216/bg18/7g41/7ffffff7g118/bffffeg42/bg41/7fffff7g",
  "251/7fffeg35/eg43/"]

/-- Packed bitset 56 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask56 : Nat := sunMask% [
  "g117/bfafffeg62/dffdg23/9g26/3g16/ag12/3fffff3g17/bff7fbg21/7ffbff77g23/6g10/3g20/bfff",
  "7fffff6g10/7g12/eg10/3ffdg14/eg41/eg11/cffffffffdffdg14/dffdg15/bfffeg12/bg17/bffdffff",
  "fffffbfefedffdfffffdg20/dffdfddg124/cg39/dg17/d5ffffcg13/eg16/dg115/9ff5fffbfffbg12/3f",
  "ff6ffffffffbfeg14/3fffff5ffdg14/9g14/cfe5ffdfffff57fdffcddg18/dfffdg10/eg29/cdg10/dg11",
  "/efdg21/dg29/7g17/6g11/cdg10/7fefffffffffdfdg12/bg14/77fffffffbfffeg10/e7eg12/bbf6ffbf",
  "ff7ff3f27g34/bfffffffffbffffffffeg20/bff7g13/3fffef5fff5g13/bg17/77ffffffff7ffff45g10/",
  "6ffffffff7g14/7g14/bffeefbffdfff7g11/bf7g11/eeff7g19/bfbg12/3g14/7fffffbg11/7ffbg17/bg",
  "11/7g171/5g13/bfff5fffffdfffffffbg11/7fffff3fffdg12/eg11/eg23/eg41/eg21/7g121/efff7fff",
  "fffff7g14/7fefff55fffffff7ff7efffff5ffff7g11/7feffffff7fffef7ffdg119/67efffffffff66g11",
  "/6ffffffffbf37g16/6eeg19/bf7fbg10/7ffffbfffff77g46/b7g10/7ffffff7ffff37g10/bfbg10/7g41",
  "/dg17/5fffffffbff7g12/dfffffffbffffdffffff7fff7ff7g118/bffffffff9g29/e7ffff1ffffffff3f",
  "ffff9fff7g25/7ffeff1ffdfffff1ffffffdffffff8ffffeeffffff7fff5ffffffffbff7bbfffdfffffffb",
  "bffee3fff5ff3ff5ffffffffbfffcffffff7fffff77g118/bffffeg18/3fff6g11/7efff77fffffffbg14/",
  "3g11/bg11/eff7ffffffff7ff"]

/-- Packed bitset 57 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask57 : Nat := sunMask% [
  "g117/bfafffeg62/dffdg23/bg113/77g23/6g10/7g24/7fffff6g10/7g12/eg10/3ffdg14/eg41/eg11/c",
  "ffffffffdffdg14/dffdg15/bg37/dfffffffffbfeg11/dg26/dg124/cg39/dg23/cg146/9ff5fffbg16/3",
  "fff6ffffffffbfeg38/9g14/eff5ffdfffff77ffffdddg18/dfffdg10/eg29/cdg10/dg13/dg81/edg12/e",
  "g11/dg12/bg23/bfffeg11/7g14/bffffffff7fffff7g44/bffffffffeg20/bg20/efffffdg31/77g14/5g",
  "53/eg35/eff7g19/bfbg27/7g17/7g204/7g23/dfffffffbg11/7fffff3fffdg12/eg11/eg23/eg41/eg21",
  "/7g125/7ffffffff7g14/7fffff5dg10/7ffffffdffff7g11/7ffffffff7g128/6g11/eg21/bf7g17/eg23",
  "/7g17/bg173/7g20/bffffdg13/7g118/bffffffffbg29/e7ffff1g50/5ffdfffff3g18/eeg10/dfffffff",
  "fbfffbbfffdffffffffbffeeg10/dg145/bffffeg18/3fff6g11/7efff77g22/3g11/bg11/eg11/7ff"]

/-- Packed bitset 58 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask58 : Nat := sunMask% [
  "g119/ag66/dg137/bfff7g59/7fffff6g23/eg13/dg77/dg36/bfffeg43/bfffeg35/dg125/eg58/7g158/",
  "bg16/3g53/bg17/7fffffffff7ffffffdg18/dg45/dg24/dg107/dg12/bg54/bffffffff7g50/bg50/efff",
  "ff5g31/77ffffffff7fffff5g53/eg35/eg91/bg11/7g171/7g17/5fffffdfffffffbg11/7fffff3fffdg1",
  "2/eg11/eg244/dg11/efffff5g29/eg125/7g11/6g41/eeg34/7g11/7g65/7fffff7g127/7ffffff7g182/",
  "7g25/7fffff7g15/dg11/eeg40/eeffffdfffffdg145/bffffeg18/3g21/7g61/"]

/-- Packed bitset 59 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask59 : Nat := sunMask% [
  "g119/ag120/bg16/ag12/bfffffbg17/bffffbg28/7g59/7fffff6g23/eg13/dg77/dg17/dg18/bg47/bff",
  "fedg34/ddg124/eg210/bffffffbg16/3g29/3fffff5g17/9g17/5fffffffff7ffffffdg64/dg24/dg82/d",
  "g12/eg11/dg12/bg40/eg12/bbffffbfff7ff7ff7g44/bg46/7fffef5fff5g31/77ffffffff7fffff5g49/",
  "bfffefbffffff7g26/eff7g272/7g13/bfff5fffffdfffffffbg11/7fffff3fffdg247/7g21/5fffffff7f",
  "ffffffff5g210/eg23/bg186/bg23/bffffdg13/7g118/bg53/3fffffbfff7g31/1g22/8ffffeg24/bg13/",
  "bffee7fff5ff7ff5g12/dffffff7fffff77g118/bffffeg18/3g16/effff7fffffffbg53/"]

/-- Packed bitset 60 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask60 : Nat := sunMask% [
  "g117/bfafffeg62/dg26/bg26/3g16/ag12/3fffff3g17/bffffbg21/7ffffff7g23/eg10/3g24/7fffff6",
  "g10/7g12/eg10/3ffdg14/eg41/eg11/effffffffdg17/dg18/bg47/bg40/dg183/5g35/dg115/9ffffffb",
  "fffbg12/3fffeg10/eg14/3fffff7g32/efe5ffffffff77ffffffdg22/dg41/dg22/efdg51/7g17/6g11/e",
  "dg10/7feg11/dg12/bg23/bfffeg10/efeg13/bf6ffbfff7ff7f67g44/bg46/7fffeg37/77g14/5g53/eff",
  "ffffff7g26/eg24/bg27/7g17/7g204/7g23/dfffffffbg11/7fffff3fffdg112/7g125/7ffffffff7g20/",
  "7dfffffff7ff7ffffffdffff7g11/7ffffffff7fffff7g134/6g23/3g17/6g23/7g17/bg144/dg17/dg36/",
  "dg132/bffffffffbg29/e7ffffbffffffff3g38/eff1ffffffff3g13/8ffffeg11/dg13/bfffdffffffffb",
  "ffee3fff5ff7ff5g12/cffffff7ffffff7g118/bffffeg18/3fffeg11/7efff77fffffffbg14/7g11/bg11",
  "/eg11/7ff"]

/-- Packed bitset 61 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask61 : Nat := sunMask% [
  "g117/bd8fffaffffffff9fffdg12/effffffdg34/dg21/bg26/3g11/7ffffaffffffbfffff3fff7effffff",
  "bffeffffffff3g16/efffffffffe7f7fff5dfff9cffffafag10/4fffffff77faeaffffffd7ffff7ffefe7f",
  "fe6f55ff4fffffff5ffffdg10/effdfffffffbfffdg13/eg27/dffffddfffffffefffffffffdfcffffffff",
  "dg14/dffdffdffffffffb9fffffbfffffbfeffffffff9g17/b9fdfffffffffbfeeffffceffdfceg25/ddg1",
  "18/7ffffcfffff8g24/7ffa6a7ff9g14/7ffc5ffff8cfffffff7ffffeg15/ddg115/39fffffbffeag12/3f",
  "ff6ffffffffbfeeb73ff7ff9ffff3ffffe3ffcg29/cfe5ffdfffffe6ffdffddfffbg14/dfffdffffffffbf",
  "bg20/bffccff9f8cg12/dfffffffffeed99f9dffffbfffffffffdffcg26/7g14/effffeeffffffff5fecg1",
  "2/eg11/dg12/bg12/3fbeaffffffbfffeffffffff7fe6eg13/bfeffbffe6fb3fa7g22/efef3fbffbffaef7",
  "dffffffffcfffffefffffff5fffcg19/13ffefbbffef7fffcf1g11/3g17/77ffffffffefffff5ffffffff7",
  "fbg21/3fb7ff9fbdfffff6fffffeffffdcff7g11/bg14/eff7ffdg17/d9ffff7g11/5g11/7fffffdg11/7f",
  "fffddg28/dfdffffdg122/dffdcfffffag18/7fffff3fff7f9fff7g17/5fffffff5ffffcffffffdfffff1f",
  "ffdfbfffff7ffffefffffff7fffeg23/ef7g19/efff7g10/7ffffefffffffffeg11/eg134/7fffdfffffff",
  "7fffff7ffddfffffff7ffffffffddffffdffffffff7ffffdg11/d7ffdffffffff7bff7g19/1fff5fffffff",
  "f3fb7g17/7fbfffdf91f9dfffffffdg11/dffdfff9f9fffffb7ffbg11/bfaffffffff7g11/73fbg14/7ffe",
  "ff3g32/eff3ffbffbffeg111/bfffffbg20/dg14/9ffdffdg33/dg11/dg120/3ffffffffbfffffbfffffff",
  "f5fff7fffffff7ffe6efff97f3fff7f7ffe6g19/7ffffefffffffffdef5ffdffbffbff7ffffffffbc8fbfa",
  "eaffffff7fff4g13/37ffdfb7ff7ffbfffe3ffeff33ff4ffffffffbg15/df7fffffffeg110/bbfffefffff",
  "ffbfbffffffff3fff6fffffff73fb6e77ff7ff3ff6fbbfeeebffffff3fbfffffffffbg13/efefbfffffffe",
  "ff"]

/-- Packed bitset 62 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask62 : Nat := sunMask% [
  "g117/bdcg29/eg41/dg136/ddfff9cffffffbg10/5g10/ag17/effffff6fffff4g12/dg21/bg59/eg11/eg",
  "39/bfffffbfffffbg29/bg13/efffffcfffffeg151/cfffffcg29/eg21/cg19/eg133/bfffffbg20/6ffff",
  "ffffbfefbf3ff7ffbfffffffffefffeg41/e6fffffddfffbg18/dffffffffbfbg23/ccffbf8cg12/dg13/b",
  "f9dffffbg54/effffeg168/eg38/3ffefffffefffffcg41/efffff5g32/bfbfffbfbdfffff6fffffeffffd",
  "cff7g427/efff7g257/bff7g32/bfbg18/7ffffffff3f9dg26/bf9ffffff7ffbg35/bfbg17/eg41/bfffff",
  "eg111/bfffffbg20/dg14/bffdg208/efefff97fffff7ffffeg41/dfffffbg12/effffffbg10/6g23/7fff",
  "fffefffeffffff6g34/eg138/6g10/bffffff7fffff6ffffeeefffffffffbg35/eff"]

/-- Packed bitset 63 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask63 : Nat := sunMask% [
  "g117/bfag93/bg114/5dfff9g18/5g10/bfbg22/7fffff4fffffffdffffdg21/bg71/cffffffffdg17/dff",
  "dffffffffbffffffbg16/bg17/bffdfffffffffbfffffffdfffffcg26/dg124/cfffffeg33/dg17/dg14/7",
  "ffffeg16/dg115/bffffffbg16/3fff6ffffffffbfefffffffffbg13/dg32/5ffdffffff7fffffddg18/df",
  "ffdg34/ddffffcdg106/ecg12/eg24/bg23/bfffeg10/efeg13/bffffffff7ffffa7g31/bffbg50/bg15/d",
  "g13/3g17/77g14/5g74/bg17/7g21/bg215/cg66/7g17/3fffffbg461/7g12/bfbg56/3ffbffbg141/dg17",
  "/dg36/dg132/bffffffffbg29/efffff97f3g29/7g17/5ffdffbffbg11/bg32/bfffffbffffffbg14/eg16",
  "9/3fff6g12/effff7g22/bg38/"]

/-- Packed bitset 64 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask64 : Nat := sunMask% [
  "g117/bfag93/bg43/ag27/eg36/7fffffddg22/cg10/bfbg22/7fffff4g12/dg21/bg59/eg11/eg45/bg37",
  "/dg11/eg11/eg151/cg39/dg18/5g18/eg139/bfffbg16/eg10/efbg17/eg39/dffffff7fffffddg22/dg3",
  "5/dffffcdg94/eeg10/ecg12/eg52/eg10/efeg13/bfeffffff7ff3fe7g34/bg60/eg53/5g41/dg11/efff",
  "fffff7g51/bg640/7g23/dg10/b7g23/dff3fddg26/bfdfffffb7g40/bg17/eg41/bg144/dg17/dg36/dg1",
  "41/bg29/e7ffff9g53/dfffffbg11/bf8g16/cg17/dffffffffbfffefffffff3ff4g26/7g123/eg22/eg11",
  "/7fffff7g20/7g40/"]

/-- Packed bitset 65 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask65 : Nat := sunMask% [
  "g117/bdefffbg12/dg148/eg36/7fffffddfffffffffbg12/5g10/aeg16/efeg10/6g12/dg21/bg59/eg11",
  "/eg45/bg37/dg11/eg11/eg151/cfffffcg52/5g18/eg15/dg123/bfffeg16/6g11/ebf7ff7g65/ddg22/d",
  "g10/bg24/dffbfcg35/bg59/eeg167/dg44/bffeg47/efffff5ffffffff7fbg23/bfffffbdg17/dff7g50/",
  "ddg34/dg17/dg35/dg266/7g23/7g260/7g23/5g29/7ffffffff3fdg27/bfdfffffb7g16/bg23/bg17/eg4",
  "1/bfffffeg117/bg20/dg17/dg36/dg160/7g10/eefffff7g10/eg25/eg15/dfffffbg13/efffbg12/6g30",
  "/eg10/6g34/eg115/efffffffffbg12/6g10/beff7ff7g20/7g37/eff"]

/-- Packed bitset 66 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask66 : Nat := sunMask% [
  "3b2f2e332a2233af2affffff776f66333b3373ba22bbfa22f73a2af3ff663f2a22332a223f2a2f332ef27f",
  "6ee6ffffff33aaa3f32a22fdcfdcd9fe989fffdaffffff999f98fffffffbbebabbffd8ffeefefffffffbfc",
  "98bfbeba9f9ddffffddddd8c9cg24/7f48407ffff0ffffffff2ea27f08107fff80ffffffffaaaafff9f4ff",
  "ffffff08407f8f0f7f28f07f1915ffffff7f88817f4f29791f1d113801119f00ffffff1119113118185198",
  "003bfa22333a2f91f804331f00555f4c1f185f575ecc7f9800ffffff111ca1111f20bbaf8f9b9a8ffb8f8f",
  "ffffff9b888ffb889fdb98cfbbfaffbbfeaffbf8af9b888f9bd88f9f8f8f9b888fdfaf9fffffffdfcfef9b",
  "faaf39cf4f3bba6f19ff4fffffff198f4f19885ffdfc4fb9f84fffffffb9f8cf1b98cf1d884f5fcdfffbf8",
  "cffd884fffffff59cacfffffff3b2f2f372e2233af22ffffff332e22ffffff73ba22fbfaaaf3fa2affffff",
  "333b33776e663f2a2f332eaa772a22ffffff332bab776e6e394f641109a8998fa8g12/1108305199603bff",
  "20332e2a99f8fc130820ffffff1f28af130ca4554f74ffffff1148a1110aa47fff9d5f5fd55f9f91ffffff",
  "ff999b1f19915f9991ffffd53ffbbb9ff9955f19919f9f991ff99f1f19917f3bf3ffffff1f9b915f7ff53b",
  "2f26f32a2277ef66ffffff332a6f732af273fa263bfa22bbaabebffa263ffa32ffffff3f2a2f332affffae",
  "faffffff332aa3332a223b2f26f73b33119f00ffffff11f80015881071991139fb11776e6ed1f804130800",
  "1118201f180f130880g12/118881115b317d5f45555e4755dfcdffffffd57e455f5f5555df457dfe4ffffe",
  "eff5fe4f775e45ffffff5f7f4f575fc5555ef5ffffff5f5fc5777ef7g108/390f0f150f0055cf4fffffff5",
  "54f4c110f90ffffff3fff80332f2fd1ff041f0f00f90f001f8f0f170f90ddcf98ffffff178f81111f20fde",
  "f44f1a8f0f1bf00fffffffdec56fffffff1f800f9f880f3aa2af3f80cfbf800f1bd99ffa80fffaac0f5a80",
  "8fffffff3a883f1aef0fffffff98f88f18f4ffffffff108f1f11f10f19800f9f840ffaaaaf1f80cfb8888f",
  "fffffffaaaff38880f50910fffffff1f8a1f18f22g110/1f1f554d4f118f4fffffff11090f11091f59990f",
  "39f90f733bff91f90fffffff1f090f5f0f4f530f9ff50f0fffffff19f99f110b2f3bff2511f935119f21ff",
  "ffff11fc21f1083153982139f829ffffff91f9351f08a1110f279f882f1319b1g12/112fa1g114/390f8eb",
  "9c8a8g12/3108c0330f9871999f39f8c2bf2aeaffffffb31f80f54cc43f098f3f0880f50881ffffff754cc",
  "53ffaaf390f0411080055df64ffffff1119119108ff5198003bfaf2b32a2ab3fa279b8aac1108001f082f1",
  "30f88570c00ffffff190881998aa8fb2f2fffffffbbafafffffff7ffe6f333a3f73bb7fbbfaaf333a2fb3f",
  "a2f3f2a2f332f3f7f7effff2aaf772f2fffffff332aaffffeg110/bbafae999999dfcfccffffff99f888ff",
  "ffffd99c88f9f888ffeeee99f99d9b8888ddf8889f8f8fffffffdd88e9ffffffbbaeaf9d8aa8ffffff11f8",
  "ff51g10/11f8ff9ff8ff51f8fff9ffff33feffd5ffff93f8ff15f9ff1ff8ff13f8g14/11fbff55feff3b4f",
  "24134a00g13/368009bca9857dc643bfa223f6a2ad7fcf4g12/1f480f135884g12/574cd5135bf3ff6f663",
  "f2a2affafaaffffff3f2a22bfaaf2ffffff3ffa22bf2a3abfff263f2af23faa223f2a2f3f2aef7faa22fff",
  "fffff2aa33f2af27def4455ce4f75cf4cffffff55df5555cf545fde4ffdfeccffffffd5fe4457cf4457dfd",
  "5ffcecfffffff55cef4ffffff57cec555ce643f1f643f1862ffff20ffffff3f182f3f1f30ffd920bff8203",
  "f3e2abff8243f1a20ff19203f382f3ff8a07f1832ffffff7f18af3f1a20"]

/-- Packed bitset 67 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask67 : Nat := sunMask% [
  "3b2f26332a2233af22ffffff776f66333b3373ba223bfa22333a2af3fb263f2a22332a223f2a2f332af277",
  "6e66ffffff332aa3f32a22fdcfdc99fc989fff98ffffff999f98fffffffbbebab9ff98ffeefeffffff9bfc",
  "98bbbeba9f9d9fdffddddd8c98g24/7f08007ffff0ffffffff2a227f08107fff00ffffffffaaaafff9f4ff",
  "ffff7f08007f0f0f7f08f07f1911ffffff7f08817f0f21391f15111801119f00ffffff1119111118105198",
  "003bfa22333a2f91f804131f00555f441f181f575cc4551800ffffff111881111f20bb8f8f9b888ffb8f8f",
  "ffffff9b888ffb889fdb988fbbf8ffbbfaaffbf88f9b888f9b988f9f8f8f9b888fdf8f9fffffffdfcfcf9b",
  "faaf398f4f3baa6f19ff4fffffff198f4f19885ffdfc4f39f84fffffff99f8cf1b984f19884f5fcdfffbf8",
  "cffd884fffffff1988cfffffff3b2f2f332a2233af22ffffff332a22ffffff73ba22bbfaaaf3fa2affffff",
  "333b33776e663f2a2f332aa2772a22ffffff332ba3776e66390f24110920998fa8g12/11083051992039ff",
  "20332a2a99f8fc130820ffffff1f082f1308a0554f74ffffff1108a1110a203fff955f5fd51f9f91ffffff",
  "ff99991f19915f9991ffffd53ffbbb9ff9951f19919f9f991ff99f1f19917f3bf3ffffff1f19915f5ff53b",
  "2f26f32a2277ef66ffffff332a2f332af273fa223bfa22bbaababffa263ffa32ffffff3f2a2f332affffaa",
  "faffffff332aa3332a223b2f26f33b33118f00ffffff11f80011081051991139f911776e6e91f804130800",
  "1118001f180f130880g12/110881111b317d5f45555e4555df45ffffff555e455f5f5555df457dfe4ffffe",
  "efd5fe4f575e45ffffff5f5f4f575fc5555ef5ffffff5f5fc5777ef7g108/390f0f110f0055cf4fffffff5",
  "54f44110f10ffffff3fff00332f2f91ff041f0f00f10f001f0f0f130f90dd8f98ffffff110f81111f20fde",
  "f44f1a8f0f1af00fffffff5ec54fffffff1f800f9f800f3aa2af1f804f3f800f1b911ffa80fffa880f5a80",
  "0fffffff1a881f1aaf0fffffff98f88f18f0ffffffff108f1f11f10f19800f9f800fbaaaaf1f804fb8888f",
  "fffffffaaaff30880f50910fffffff1f881f10f20g110/1f1f554d4f118f0fffffff11090f11091f51990f",
  "39f90f333bff91f90fffffff1f090f1f0f0f130f9ff50f0fffffff11f99f110b2f39ff2511f931119f21ff",
  "ffff11f821f1083151982139f821ffffff91f9351f0821110f211f082f1319b1g12/110fa1g114/390f84b",
  "98888g12/310880310f9071999f39f8803f2aaaffffff331f80f54cc43f098f3f0880750881ffffff754cc",
  "53ffaaf390f0411080055df44ffffff1119111108ff5198003bfaf2332a2ab3fa279b88881108001f080f1",
  "30f80550800ffffff110881998aa8fb2f2fffffffbbafafffffff77fe6f333a3f73bb3fbbfaaf333a2fb3f",
  "a2f3f2a2f332f3f7f7effff2aaf772f2fffffff332aaffffeg110/bbafae999999dfcfccffffff99f888ff",
  "ffffd99888f9f888ffeeee99f99d9b888899f8889f8f8fffffffdd8889ffffffbbaaab998aa8ffffff11f8",
  "ff11g10/11f8ff9ff8ff51f8fff9ffff33faff91ffff13f8ff11f9ff1ff8ff13f8g14/11f9ff55feff3b4f",
  "04134800g13/348009bc89857dc443bfa223f6a2ad7fcf4g12/1f480f135880g12/574cd5135bf1ff6f663",
  "f2a22bfafaaffffff3f2a223f2af2ffffff3ffa223f2a3abfff263f2af23f2a223f2a2f3f2aaf7f2a22fff",
  "fffff2aa33f2af27dcf4455ce4f55cf44ffffff55df5555cf545fde4ffdfeccffffffd5fe4457cf4455df5",
  "5dfcecfffffff55cef4ffffff55cec555ce643f1f243f1820ffff20ffffff3f182f3f1f30ff99203ff8203",
  "f3a2abff8243f1820ff19203f182f3ff8a07f1830ffffff3f18af3f1a20"]

/-- Packed bitset 68 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask68 : Nat := sunMask% [
  "g119/eg14/bg20/effeffefffffffffefebfbeffbg14/efeg26/d9g16/beff7f5cg23/9g10/1aff7fdfff7",
  "f3ffffffdffffffff7fbaffff5g10/db9fffd9g10/73bfffd5cg11/afff73bfffff8fff71ffffdffffff7d",
  "fff75g23/5g30/dfffffdg23/dffdffdffffffffdfffffdfffffdg17/dg11/bfffff9g17/dffdg20/bffdf",
  "f9g11/dffdg11/cffffffffdffeffffffffbfffffffeffeg15/eg32/bfbg11/eg12/efeg14/effe3ffff7b",
  "ffbffbfbffdg12/7f5dffffffffbffffd3f3fffbff9ff3f1ff7ffffffbffbffffffff7ffff5g12/bf7bf7f",
  "fffffdfdfffff9g11/99ffdfdg14/dbffbfffff9fffffdffbf9ffd9ffdffbffffdg14/bffddg118/7g25/d",
  "ceffffbffffffbfdg12/373ef6bffafcffffff97fff5g14/affdg13/ddg16/d7fffff5g22/dfeffff5ef7f",
  "fffffff7fffff5ff7g14/7ff7fffef7g108/bfffffbfaffe77g34/b73fffffffffbf3fffffffffbfffffff",
  "ag15/bfbff7g11/7fff9fcf7g13/cg17/cfcfffbfefffffefffdg11/9fffffffdfffdfdfffffffffaf7fff",
  "ff6fffffffd8ffffddg10/d0g20/efffffffdf8feg14/ebffffaffffdfff4g11/dfffff6g225/dfdg13/5f",
  "cg17/cffffffff9dfff7df5cfff58fffdfcdffd71ff5g12/df3ff5g114/7g10/cg18/7g16/efffffeg11/e",
  "fffefcffffff7ffff5fffef5fffffffffef5fffefffffff79dfffdf5g16/ddg16/b7ffffbffff79fffff35",
  "ffff9fffff3fffff5ffff5ffffff1ffff79ffffdg12/bg17/7f7fffffffffbffaff3f3bffffffff3fbeff3",
  "7ffff7f7fffff2g15/3f2afffffeg118/bfffdffffdfffffffff8g13/efffafdffffffddffffdfbcfefdfb",
  "fdg12/ddfcfdffffffffaeffffeaffffffffddffffddg11/dfeffdg17/bfffffddfffffffeffbdfbffdg26",
  "/bffdfffff7ffff7ffdffdg36/3f7bffdffdf7g12/3f7fff9g17/5f7df59f5ff7fffff7g20/7bg14/bffbf",
  "fff7fffffffffbf7ff7fffbffbffbg13/7ffffffff7ff7bf7bf7fffff7fdcffffddffdfffffff5fffffddg",
  "12/efeg13/7dff6f7dffdg17/cg11/5ffdffdfffff7ffbbfefffff7ffffffff7aff7f7ffffffffefffafef",
  "f3ffeffffff7ffeffffffff7f7fff7ffffffffeg10/baffff7af6"]

/-- Packed bitset 69 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask69 : Nat := sunMask% [
  "g174/bfbg69/7fdg35/9bffffffff7f3g23/7g34/dg35/dg11/7g55/dfffffdg23/dffdffdffffffffdg11",
  "/dg35/9g17/dffdg23/dffbg11/dg14/dg80/bfbg45/bffff7ffffffbfbffdg14/7dg23/dffbf1ffffffff",
  "fbffbg13/5g12/bf7bf7g14/9g11/b9ffdfdg15/bffbfffffdfffffdffff9fff9g148/7g73/7g83/dfffff",
  "f5g17/5ff7g138/bg53/bg11/bfffffffbg32/7fffffff7g13/dg23/bg11/dg11/bg11/dfdg17/7fffffff",
  "fbg17/bg28/dfdg17/bffffbffffdfffdg294/dfdffffd9fffffffffd71ff5g162/7g47/7ffff7fffff7g1",
  "88/bg17/bg143/bfffdffffdfffffffffbg26/ddg11/dfffdg12/dg20/bg32/dg23/dg11/bffbffdg40/7g",
  "42/3f7fffdffdg14/3fffffbg25/7ffffffff7g20/7bg22/7fffffffffbf7ffffffbffbffbg13/7g12/bff",
  "bf7g14/dffdg50/dffdg41/7g20/7fff7f7g17/3fffffffff7g11/7fffff7g25/7ff7"]

/-- Packed bitset 70 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask70 : Nat := sunMask% [
  "g119/eg38/effeg12/bffeg46/ddg22/5cg23/9g10/9ag10/3g23/5g10/dfffffdg11/7fffffdg35/dg11/",
  "7g61/dg29/dg38/dg17/dg17/dffdg20/bffdg29/effffffffdg19/effeg50/bg24/eg16/efffbffff7bff",
  "bffbfbffdg14/5dg20/bff9ffff1g26/7g12/bf7bf7ffffffffdfffff9g11/9fffdfdg15/bffbg11/dffff",
  "dfffffffffbg19/bfffdg118/7g25/dceg35/afcffffffd7fff5g32/dg17/7fffffdg22/dfeffff5eg16/5",
  "ff7g14/7g117/bfffffbfaffe77g34/b7g30/ag17/bg14/7fff9fdf7g37/bfefffffefffdg35/afffffff7",
  "fffffffd9ffffddg11/1g28/df9g22/bffffffff7g243/dfdg13/7g28/9dffffffdcfffd8fffffffffd71f",
  "f5g12/dfbg128/dg18/7g40/cffffff7ffff5fffff7g24/bg41/b7ffffbg23/bfffff7g17/bg55/bbg10/b",
  "eg16/ag17/aafffffeg118/bfffdffffdg36/ddg11/dfbfdg15/eg10/affffffaffffffffdfffffdg17/dg",
  "23/dffffffffeffbffbg29/bg13/7ffdffdg36/3f7fffdffdg20/bg17/5f7dff9f5ffffffff7g20/7g23/7",
  "g11/7ffffffbg32/bf7bf7fffffffdeffffddffdfffffff7ffffffdg28/7dfffffdffdg17/eg26/bbfeg14",
  "/7fff7f7g17/3ffeg24/7g25/7af7"]

/-- Packed bitset 71 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask71 : Nat := sunMask% [
  "g119/eg14/bg23/eg12/effbffeg17/eg135/dfffffdg11/7fffffdg17/7g17/dg11/7g61/dg26/dffdfff",
  "fffffdfffffdfffffdg17/dg17/9g17/dffdg20/bffdff9g11/dffdg11/cffffffffdg19/effeg48/bfbg2",
  "4/eg16/effebffff7fffbffbfbffdg14/5fffffffffbffffdbfbfffffffffbf1g26/5g12/bf7bf7g221/7g",
  "27/eg35/afffffffff7g18/bg16/ddg16/dg29/dfeg22/5ff7g14/7ffffffeg118/affef7g34/b73g11/3g",
  "17/ag15/bfbg14/7fffffff7g31/dfdfffbg11/dg11/dfffffffdfffdfdfffffffffbg15/d9fffffdg40/d",
  "f8g27/dfff5g17/7g227/dg13/5g28/ddfff7ff5fffffffffdfffffd75ff5g12/df7g200/7fffff7g66/bf",
  "ffffbfffff9fffffb5g10/bfffffdg11/9fffff9g37/7fffffffffbffbffbf3bffffffffbfbg11/7fffff2",
  "g15/bf3bfffffeg118/bfffdffffdg27/bfdffffffddg11/dfffdg12/ddfefdg15/bg32/dg17/bfffffdff",
  "ffffffeffbffbffdg26/bg13/7ffdffdg36/bf7bffdffdf7g14/7fffbg17/df7dff9f5ff7fffff7g36/bff",
  "fffff7fffffffffbf7ffffffbg32/bf7bf7fffffffdeffffffffdfffffff5g41/7fffdg17/dg17/dffffff",
  "fffbfeg33/bffffbg12/eg41/af6"]

/-- Packed bitset 72 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask72 : Nat := sunMask% [
  "g174/bfbg47/dbg20/7g26/bg10/9bffffdfff7f3g15/7fffffff7g52/7g17/dg11/7g55/dfffffdg23/df",
  "fdffdffffffffdg11/dg35/9g17/dffdg20/bffdffbg11/dg14/dffffffffdg71/bfbg45/3ffffffffbffb",
  "fbg15/7fddffffffffbfffff3fbfffbff9ff3f1fffffffffbffbffffffff7g17/bf7bg16/bg11/bg24/bff",
  "fffbg10/bfffbg148/7g32/bffffffbg33/7g35/ddg46/dg24/5ff7g14/7g129/7g35/bf3fffffffffbg11",
  "/bfffffffbg32/7fff9fdg15/dg17/dfdfffbg11/dg11/bg13/dg17/7fffffffd9g17/bg28/dfbg17/bfff",
  "fbffffdfffdg245/dg42/ddfff7df5fffffffffdfffffd75ff5g12/df7g147/7g47/7ffff7fffff7g31/dg",
  "16/ddg16/b7ffffbfffff9fffffbdg10/3fffff7g11/5fffffbg35/7g31/bfffbfffff7fffffffbg15/7g1",
  "27/bfffdffffdfffffffffbg17/bffffffffddg11/dfffdg12/ddg29/dffffddg16/dg23/ddg10/bdfbffd",
  "g35/7ffff7fffffdg36/3f7bffdffdg14/7f7fff9g17/5f7dffff7ff7fffff7g21/bg14/bfffffff7fffff",
  "ffffbf7ff7fffbffbffbg13/7g12/bf7bf7fffffffdfffffffffdg47/7fffffdg41/7fffbfffffff7fffff",
  "ffffbff7g19/bfffffffff7g11/7fffff7g26/bf7"]

/-- Packed bitset 73 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask73 : Nat := sunMask% [
  "bfff7ffffffeffbffbffffffff7f7e7fffff7fbffbbffbffffff7bffff7effbfff3f3fffffffff3f3fff7f",
  "7eg10/bffbffba7bffffffdffed8dfffdfffffffff9ff8g11/effffdfffeefefffffffffedbbfbeg12/dff",
  "ffefeg130/7ff9b8d9f99f79fffffff11f7dfddefcf7bffffbfbfffbbefff9f85ff31f5bf55f5ffffffff7",
  "5fdg20/7bffafffffffffeffffdg17/ccffdfdg18/effffccfffffeffffffffdfcg15/dfdfffdfffffbbff",
  "fffffeffd9ffdffffffff98fffddg10/b9g10/b9fcdffb9cdfbdffdg16/effffffffdddg17/effebbbffbf",
  "ffffffbfffbg13/bfbg15/bbffbffeeffffffffbbaffffffeffffffffbbbbfbffeefebfffffbfabfa9fbff",
  "9g12/5f4cff5f9ffa3fffff3f3f7f9ff8feff1cfbg12/1f0fff7f7f7g13/9f9bg110/bfff7fffaafeg13/3",
  "2f7f7f6efefbffff3bfbfffbaafefffa7eg18/372ffffffefeg12/b7aa7efbff7fffbbfb55ff5ffffffffd",
  "ff7efdccfdg25/b2efbb99affffffff97ffdg13/9199dd97db7bffff7ffffedg21/7ffff7fffffdffdffff",
  "efffdfedg20/77fdff77eg10/7g117/bbffff9dfff855g11/5fffcdffffcffffff3fffff33ffffd9fffeff",
  "fffff9g10/97g16/17fff9g10/7ffffffff3bg11/ef7eg13/9fddffbebfefffffefbfddff1bg11/efdff7f",
  "ffefffffff3bg16/99fd9fddf5g15/7g10/9f9fffffefff9f8fffb9cdbg13/bbfffff7g10/bfbfbff9f7bg",
  "222/99fdfd55dffdg11/9ffffff53fffb39f9ffffffff9df9ffff5cfff58fffffffff131g15/99bff9g122",
  "/effdg14/effe7f6fff7fffff7fffdfffeffeffffffff7fdfff6fdfffffff7f6fdfff7g11/7fddfffffffb",
  "ff7f998ff8g24/519ffa3bfbffbf2e7abbfa7ffb8eff310a5fffffffbf0fdff77e7ffffffff919d9df8ef8",
  "fbff7fffffffbbg16/7f7fff73bfffbbfbffb33a7fffffffffae7g15/2fffff7f7fffffff333bfffffeg11",
  "1/bfffffbbffbdfdfddfffffffbfff8g13/9fddfffffffd9ffdffffffffdfedg26/bbfffff8ef8ffffff99",
  "fbffddg11/9ffffdffefff9g10/bbfeffddfffffffeffbdfbffffffffbg17/bbfbffffffffbbffff9bcef8",
  "g18/dfcefe5fdffefbfbff3f7bfbdffcg20/33g16/575dfd97dbfbffff7g12/bg10/7ag12/3ffbffbffb7b",
  "bfff7efffefb7ffa7g13/7g17/bffafaffff7fddcefffddfddfffffff5ff7d7dcffeffdffffdffdfffffff",
  "dffe5ef7cf5f77dfdg13/77fefeffffff5fdfdddfdffdffffffbfbafafffffbffffffff7f7f7f7ffffffff",
  "affffffff3e7ebffafeffbe7bg12/3fffffff7f7g13/bfbafe"]

/-- Packed bitset 74 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask74 : Nat := sunMask% [
  "g119/eg38/effefffffffffeffbffeg155/9ffffdg42/8ffff5g17/5g41/dg42/effffdcfffffeffffffff",
  "dfcg21/dg17/dg13/dg27/bffdffffdfffbg20/eg28/effeg13/bg42/eefffffffffbfffffffeffffffffb",
  "ffbfbffeeffbfffffbffbffbffff9g23/bffffff3f7fffbff9ffff5g21/7f7g15/bffbg219/bg10/55g47/",
  "b7efffffaffffffff97g21/dg61/dfeg21/77fffff7g11/7g117/bbffffbffffe77g15/eg18/bg29/bg22/",
  "bg19/7g15/eg23/efffffeg55/9dffdfddg40/9f8fffbdcg22/7g14/bfffffbg223/bfdfdg17/9g11/bg12",
  "/9dffffff5cfff5cfffffffff935g20/9g125/dg66/7g30/bffff99fffcg25/bfffeffffffbffffebbfeff",
  "fbfeff75feffffffffbffffffffeg11/bfffffefeg13/bg23/bg11/37bg28/6fffff7g12/bfffffeg111/b",
  "fffffbffffdffffdfffffffbfff8g24/dbg11/dfeg34/eeffffffff9bfbffdg12/bg22/bbffffdffffffff",
  "effbffbg29/bffffffffbbfffffbdg39/3f7bffdffdg20/bbg16/7f7dff9fdg20/bg48/7ffbg32/bffbfbf",
  "ffffffdcffffddffdfffffff5fffdg31/7dffff7dg18/efeg11/dffdffdfffffffffbfefffffbg23/affff",
  "ffff7ffefffffffffeg14/7fffffff7g18/afe"]

/-- Packed bitset 75 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask75 : Nat := sunMask% [
  "bg35/7g29/3g11/3g40/dg375/dg14/dg23/dfffffbbg11/bg11/9g28/b9fdffffffffbg54/bg11/bg52/b",
  "bg16/bffbfbffffffbffffffffbfbfffffbg18/7ffffbffffff3g14/dg14/dfffff7g17/9ffbg110/bg24/",
  "bg11/bg11/bg28/37g22/b7g13/bg15/dg40/bffbffffffff97g21/dg43/7g17/dg23/7fffff7g130/bfff",
  "fffdfff9f7g11/dfffdg18/3g29/bg42/7g101/bg71/bg19/bfbg229/bfffff7g15/bfffffff3fffbg12/b",
  "g23/b3g21/bg125/dg24/7g41/7g150/bg23/3g11/3g49/bg117/bfffffbfffbg13/bfff9g24/dg161/bg3",
  "5/7g11/3fffffdffdg20/bg17/7ffdff9ffbg19/bg30/bg17/7g35/bg12/dg17/dfffdg24/dffffff7ffff",
  "7g17/77g15/dg17/bfffffbg23/bg60/bffbff"]

/-- Packed bitset 76 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask76 : Nat := sunMask% [
  "g118/dcg29/effffffffeg15/bffeg17/eg137/9dffffffbg39/affffdfffffdfdfffffffffdg84/effffc",
  "cfffffeffffffffdfcg15/dfdfffffffffbbg11/bg11/9eg15/b9g10/bffefffffcdffdg19/effffffffdd",
  "dg125/ebfeg29/ag21/eg16/6fffff7f7g16/bg219/bff7g20/dff7eg32/6effb9dag26/99d9ddfffb7g11",
  "/dg46/eg22/7fffff7eg10/7g117/bbfffffdfffff7g11/dg22/bg18/9g29/7g14/7ffffffff3g12/ef7g1",
  "4/9ffdffbg13/ddff7g12/eg16/7g17/bg35/bg11/bfbg28/7g10/bfffbg284/7efff7eg11/7g244/bff7f",
  "fddg48/b7fffdffff5df5fffffffbfdfffffff7fffffffffd9dffffffffbff7ffffffffbg23/bfffffbfbg",
  "42/7g10/bfffffeg111/bfffffbg17/bfffdg13/9ffdffffffffbg160/bfffffffcffeg29/efffbffbf7ff",
  "ffffeg38/df5dfdbffbffffff7g12/bg10/7g13/bfffffbfff7ffffffefffefffffa7g31/bffafffffffff",
  "dg17/dff7g14/dffdg23/dg25/dfffdg18/efffffbg10/7g23/7fbffafefffeg24/7g13/bffaff"]

/-- Packed bitset 77 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask77 : Nat := sunMask% [
  "g119/cg14/bffeg20/eg12/effbffeg17/eg135/9f9fffbbg10/bbffffddeg11/bfffbbffffbf8fffb1fff",
  "fddg10/75g23/bg35/cg29/cg15/dfcg21/dg47/bg11/bffcg29/effffffffdg19/effefbbffbfffffffbg",
  "35/bbg16/bfffffffeg16/effebfffffffbbffffbffbg14/5ffffffffbbfffffbf3g11/1g23/7g15/bfbbg",
  "219/bg11/7g11/dfffefdfefdg30/bffaffffffff97g18/bffdg61/dfeg21/77fffff7g11/7g118/bfffff",
  "dfffcf7g11/dfffcg18/b3ffffddfffeg36/9ffff9g19/3g12/effeg15/dfffbebfffffffefbfdffffbg11",
  "/eg17/bg16/99g23/7g12/dfffffffff9f9fffb9dg22/7g14/bg233/dg17/dg15/dffffffffddffffff7ef",
  "ff7cfffffffffd75g15/dffffdg143/eg79/bfffffbg34/bffbffbffffffffbfffbfffff5g10/bg20/bfbd",
  "ffffdg13/bg28/bffbffbffbg44/bffbfffffeg111/bfffffbbg16/bfffcg24/d9g48/ceg118/dg23/dg15",
  "/bf7bffdffdg20/bg17/df7dfd9fdg45/bg26/bg32/bffbfffffffffdeg16/dffffffeg29/eg24/effffff",
  "ffdfffffdffffdfffffffffbfefffffbg39/bfffffeg41/afe"]

/-- Packed bitset 78 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask78 : Nat := sunMask% [
  "g118/9cg14/bf9cg11/eg22/bfffffbbffdfdffffffdffeg47/bfbg11/bg11/bg15/3effffff7fffbfffff",
  "7f7g15/7f7ffd7fdff9f98ff39f7bfffffff1bf1ffddcdfffbfaffffffff77f6ffbf88efb9faaf5ff6fff7",
  "d5fff5fffffdceffffffff13fbbff3f3fffeg23/efffffceg23/efffffefffffeffffdfffffcg28/9efdff",
  "bbfeff9g11/9ffcffddfdg10/9dg10/8cffffccffdffefffcdfffffffffddccffffffffdffdffffffffb6f",
  "3fffafaff3ff7bg22/eefffbbff3ff2ffffffffb3f3bf76e6fffff6fffffffff6e6ffffffffbbfbbff6e6f",
  "ff6ffcffaffcg20/4ffcffffeag20/0e78ffffffff6fffff2ffeffcf7dg14/3bbg218/bafbefffffff99ff",
  "9fffffff9ff8cffffddffffbbg25/9b8a9ffffcfff9ff8g13/9f999fffbbffdffddfddfcff5dg20/dg16/e",
  "ffdfecg15/7fefff5fffff5efdffffffff7g118/9bffffd9f8cf5g11/5ffccf5cffcg13/3bfaff9ff8eff8",
  "f8cfbeff9ffffdfff8ff8fdcfddffffffffbf99ffbfefffff5ffffffff3g11/dff5g11/bffff99ff3fb2ff",
  "ffdcffbfd8ff3g17/dfd4g26/99fddfddf7ffffffff9fffdff5f5g11/5fffbbbff9f91ffb9f9g15/dffffd",
  "7g10/bffb9g121/dfdfff1g19/dg15/7fffffff9g11/9g29/9fffffbfffffffdg19/5fffdg15/dffffffff",
  "fdfdffff7efff7efffffcfffff5ffdg14/7ffdg223/bbf5dg19/5ff5dg20/bf3fffff7ffb9fbdf1b939fff",
  "fffffdffdffff5ffffffff9b9b9ffbfbffbg11/bg19/eg15/3fbfffffeg41/bfffffeg111/bbfbffbbfbff",
  "fdffdfffffff9ff9dffffffffbfbbffff9ffffffff9ff9g15/dg10/ddffdg16/bg111/6f3effcffeg14/ef",
  "2cffceffffffeeffff3fff7b7bfffcfeg14/4d6ffffffeg14/7dfdff7bffff6f7fffefeeffbffbffffffff",
  "af2effeeg12/bfff2b3bfffffeffaefaffaa2bffff6fff3fffffff7fffffffff7fffff2afffffffffdcfcf",
  "ffdffdfffffff5ff5ff5dfdfffffefffffdg15/cf4cf7fffdffcfcffffffffdcefdfffffff7ffdfffeeeg1",
  "0/beeffff7bg10/6fffff7effffefffff7fffff6bfffa6ffffeeafffb7bg16/7g16/a6f"]

/-- Packed bitset 79 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask79 : Nat := sunMask% [
  "g119/cg14/bg44/bg11/dg50/bg41/3eg10/bg23/7f7ffdffdff9ffdffbff7bfffffffdg23/7ff7ffbffff",
  "fffffafdg29/1fffbffff7g27/efffffeeg23/efffffefffffeg10/cg84/efffffcdg44/bff7ffffffff3f",
  "f7bg27/bg16/3f7bg31/bbffbff7f7ffffffcffaffeg20/6ffefffffag20/0ff8g38/3bg219/bfffefffff",
  "ffdg11/dfffcg11/bg25/9b8f9g11/bg13/9f9f9fffffffdffdfffffdg46/eg22/7g17/7g118/9fffffdbf",
  "fcf5g11/dfffcffeffeg13/3bffffbfffeffaffcg14/aff9g14/bff9ffbfffffff7ffffffff3g31/9fff3f",
  "f7g10/ddff7g47/99fdffddg17/7f7g11/5ffffffffbfbg39/bfff9g127/3g35/7g63/dg23/dg15/dg16/7",
  "eg16/5ffdg14/7ffdg223/bff7dg19/dfffdg22/7g12/df1fff9g25/9fff9g19/bg37/bg47/bfffffeg111",
  "/bfffffbbg20/dg16/dffffffffbg165/effcffeg20/eefffffffeffffffff7bfbfffefeg38/7dfdff7fff",
  "ffff7fffffffffbg11/affeffeg17/6f7fffffffffbefaffag29/7fffff2afffffffffdeffffffffdfffff",
  "ffdg20/dg15/efdcf7fffdg28/dfffeeg11/bfefffffbg28/7fffff7ffffbfffffefffffbfbg33/a7f"]

/-- Packed bitset 80 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask80 : Nat := sunMask% [
  "g118/dcg29/eg41/dg92/7eg36/7ffd7fdffff9dffffffbg10/7g20/77ffffffaffffdffff5g12/5g16/d7",
  "g66/eg11/eg10/cg28/9eg10/bg43/efffffffffdg29/dg123/cffeffeg29/ag38/6ffeg21/bg220/effeg",
  "35/bg25/9f8g13/dg13/9f9dffffbg59/eg22/7g136/dfffffdfffff7g35/3fffffbffffffffdg47/5ffff",
  "ffff3g14/7g16/bdfffff7g11/dff7g47/9ffddffff7g29/5ffffffffbfb7fffffdg32/bg125/dg41/7g12",
  "0/7ffff7eg11/7g244/bff7g53/7fffdffff1f9g10/dg16/9f9fffffffffbg11/bg85/bfffffeg111/bfff",
  "ffbg38/dffffffffbg162/6fffffcg32/effffffff7ffffffeg25/eg14/7dfffffbffffff7g12/bg10/7g2",
  "3/7ffffffefffffffffag35/afffffffffdg20/7g17/dg17/7g35/dg16/bfeg16/7g17/7fffff7ffffag11",
  "/bg35/eff"]

/-- Packed bitset 81 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask81 : Nat := sunMask% [
  "g118/dcg16/dg54/dg93/eg36/7fffffdg12/bg10/5g11/eg16/efeffffeaffff6g94/eg11/eg45/bg49/e",
  "fffffffffdg29/dg123/cfffffcg53/9g17/eg253/bfffbg10/dg12/bg25/9f8g13/bg13/9f9dffffbfffd",
  "ffddfdg49/eeg158/dfffffdffdff7g41/bg65/3g14/5g16/bdg17/cff7g47/9ffddg34/5ffffffffbffff",
  "ffffdg32/bg125/dg167/7g257/bff7g53/7ffffffff1f97g26/9f9fffffffffbg55/eg41/bfffffeg111/",
  "bfffffbg20/dg17/dffffffffbg164/7g23/7g11/eeg15/eg25/eg15/dfffffbg13/efffffbg10/6g36/af",
  "fff6g34/ag30/7g35/7g54/eg57/bg35/eff"]

/-- Packed bitset 82 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask82 : Nat := sunMask% [
  "g118/dcg14/bf9g35/bfffffbfffdfdffffffdg52/bg39/7fffffff7g27/7f7g17/7g11/bg30/effffbeg1",
  "0/7g23/bfffff7g27/efffffeg47/cg139/3fffbfbff7ff7g29/bfffffbfffffffff3f3g33/bfbfff7f7ff",
  "ffffcffaffeg20/6ffeg26/0ffcffffffffeg29/3g223/bg23/bg38/dffbdg25/dffbfffffbffdffdfffdf",
  "dg63/7fffff5g17/7g118/dffffffdffdf7g11/7ffdfffeffeg23/effeffeg10/dfffcffcg37/7g14/dg23",
  "/7g11/dff7g48/9fdfffdg17/7f7g11/5g33/dg148/7g99/dg19/7g36/7g11/cfffff7ffdg14/7g229/7g2",
  "0/7ffdg21/bg11/9ffdf5bffdffffffffdg16/dbfffffbg223/bfffbfbfffdffdg10/9fffffffffbffffff",
  "f9g11/bg15/dg149/cg23/eg17/7ffffffffeg14/4ffffffffeg14/7fffff7fffffff7fffffffffbg11/af",
  "bfffeg13/bg15/afffffbfbfffffffffbg17/7fffff2g11/eg16/7g36/effff7ffffffeg29/eg14/eg23/e",
  "g72/"]

/-- Packed bitset 83 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask83 : Nat := sunMask% [
  "g119/cg14/9f9g21/eg12/e9fffbeffffdfdfffffdfff8e9dg26/5b7g15/bfbfffff5fffff9g16/bg10/3a",
  "ffffdf5fffbfffff1f3g15/7f7ffdff1ffffffffdff77g10/9ffdffdefdff8fffff3fffff2ff7ff86ffff8",
  "efdfffeffff5ff7ffdg14/5ffa7ffff27ffffffffdg17/ccffffccffffdg18/cfffffcfffffeffffefffff",
  "cfffffeg25/5fffff7g17/dffffd7g22/8dffff8dg10/dffffffdffffcdg10/adg11/7fff7f7ff7ff77g27",
  "/bg16/3b77f77fffff7f7ff7ffffffff77ffffffffbfffff7f7fffff74ff2baeffbfbdg14/cff4g11/dffa",
  "fafffffffff0ff4ffffffffag13/75g14/3bf7g220/77g21/bbffffe77ffbfbg14/7ffe7ffffffff3afeff",
  "fffff7g18/aaeffffffffdff5ffddfdg16/efffffff5fddfedffff7fffffeff5ffcg15/7f6ff75fc5g14/7",
  "fc5fffeg111/dffbffd2ff5f5g14/effdeff4g14/3faff5ffb7ff2facffffffffbfbff7afb5fdefbdfffff",
  "fffafbdff3fbfffff76fdf9fff7ff7g10/cdg16/dfdffff6fffffdffff846f7fffffffd6ffffffdg13/7fa",
  "e7fffff6fffffffd9fdfffdg11/9dfffdff5dg10/5dfffffffdf9g16/bfbfffdffffd7ff7g11/dg127/7g4",
  "3/bg11/bg29/bfffffbffffff7fffff75g15/eefffdf75ffffedffff7ffffffff5ff77ff5fe5g10/7ff75f",
  "f5g14/7ff5g226/77fffff7g16/dg23/7ffffff7fffffdf5fffdg10/dfffff55fffffffdffd5g10/7g23/e",
  "g21/3bg10/2a2fff6fffff7fffff2fffff2f6fffffffff2afffffeg115/effbfbfffdffdfffffffffa8fff",
  "fffffdff8ffffb9dfffffffdff9ffffffffdfffdffcg10/dceedffffffffeeefffbbbg14/7g13/eg27/7ff",
  "fffffafff7fbfffffffff7g17/7fffffffefffffff7ffdg29/dffdffffffff7bfffffdf7g14/5dffff5g17",
  "/7df5ff7ff7ffff76ffffffffbfbfffffffffaaafffeeg12/bfff6f7fffffffffaefeffafffffffafffbfe",
  "fffff77ffffffff6fa7ff2bf6fffffffdef4fffff7dg10/dfffff5fffffdfffffddg14/efc5f7fffdffffc",
  "g20/7eec5ffefeefffff4fffbf6fffff5fffffffffafffffff4fffffffffbfdfffffffffbf7fffaf5fffbf",
  "dg17/7g15/af6"]

/-- Packed bitset 84 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask84 : Nat := sunMask% [
  "g224/5bg47/bg11/bffffdg29/7g70/dg11/7g55/dfffffdg23/dfffffdg77/dg23/dg17/dg11/dg82/bbg",
  "52/3fffffbg17/dg17/bg11/3g41/7bg256/bg104/5g19/dg24/5ff7g14/7g125/7ff7g23/7g14/3g29/bg",
  "32/7fff9g17/dg17/dfdg15/9g11/dfffffffdg23/7ffffffff9g17/bffffdfffdg19/dg29/dg15/dg233/",
  "dg20/dff5g19/dfff7ff5ff5g13/75ff5g14/7ffdg289/dg102/bbg10/7fffff3g17/7g125/bffffffffdf",
  "ffffffffbg17/bfdfffffffdg29/dfffdg81/bfffffbg43/7g44/7bfffffdg16/7g23/7dfdg11/7g21/bg6",
  "1/7g14/7bf7g17/dg47/5fffffdg29/dg11/7fffbf7fffff7fffffffffbg29/bf7fffbg41/bf7"]

/-- Packed bitset 85 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask85 : Nat := sunMask% [
  "g119/cg14/bfbg35/9fffffffffdfdfffffdfff9f9dg44/bfbfffff7fffffbg27/3effffff7fffbfffff3f",
  "3g15/7f7fffff7ffffffffdff7g11/bffffffffdff9fffffbfffff3fffff9fffffbffdffffffff5ff7ffdg",
  "23/3g27/efffffcfffffdg41/cg61/7g22/ddffffddg10/dffffffdffffcdg81/bg50/effaffeffbffdg14",
  "/cffcg14/bg11/0ffcg22/7dg14/3bg286/bag28/bbg16/dfdg24/dffdg16/dffdg17/7fff5fdg15/7ffff",
  "ffeg114/bffffffdfdg18/effcg14/3fbffdffffff2fbcg14/afbdfdffbdffffffffbffdff3fffffff7eg3",
  "9/dg17/c7eg17/dg15/bg16/9fdfffdg11/bfffffff7g11/dffffffffdf9g27/d7g14/dg226/7ffffffdg4",
  "3/dff7fff7g16/75ffdg14/7ffdg226/7g47/7g12/df5fffdg10/dfffff5dg11/dg10/7g45/7bg10/ef3ff",
  "fffffff7fffff6fffff7f7g10/bfffffeg118/bfbffffffdg10/bffffffffdff9fffff9ffffffffdff9g26",
  "/dfffdg14/bbbg64/efffffbg35/eg10/dg29/dg11/7bfffffdg16/7g23/7dfdff7fffffff7effffffffbg",
  "11/afbg17/bfff6f7fffffffffaeffffag29/7fffff2bg10/efdfffff7dg16/5fffffdfffffdg15/efddf7",
  "fffdffffdg24/dffeg12/bfeg23/efffffffffbg11/bfffffeg41/aff"]

/-- Packed bitset 86 in the quad geo3r10pos y certificate. -/
noncomputable def certificateQuadGeo3R10PosYMask86 : Nat := sunMask% [
  "g119/cg16/9g35/bfffffffffdfdfffffdfff9fddg46/bg11/bg35/7g11/3g15/7f7fffffdg11/7g11/9g1",
  "1/9g17/9effffbeg10/5fffffdg17/bfffff3g27/efffffefffffdg41/cfffffeg25/5g23/dfffff7g23/d",
  "fffffdg17/dfffffdg11/dg11/7g11/7g45/3f7g23/7fffffffffbfffff7f7ffffffcffaffeg20/effeg26",
  "/0ffcffffffffag13/7dg14/3g247/bg11/bg68/dffdg32/ddg16/dffdg21/5fdg15/7fdg116/dg30/effe",
  "g19/dffffffeffeg14/effdffeffdg22/7g11/7g11/dg23/7fffffdfffff5ff7g48/9fdfffdg11/bffffff",
  "f7g11/5ffffffffdg24/dfffff7g278/dg13/dffffff7g17/5ffdg14/7g229/7g23/dg36/df5fffdg10/df",
  "ffff5dfffffffdg60/7g23/7fffffefffff6g137/bfbfffdffdg10/9ffffffffdff9fffff9ffffffffdff9",
  "g27/dffdg14/bfbg117/dg29/dffdffffffff7g23/5g23/7fffff7fffffff7eg20/efbfffeg13/bg15/eg1",
  "3/bg11/7fffffffff7fffff6g11/eg53/effff7g36/eg14/eg23/eg72/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R10PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R10PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R10PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R10PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R10PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R10PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R10PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R10PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R10PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R10PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R10PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R10PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R10PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R10PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R10PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R10PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R10PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R10PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R10PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R10PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R10PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R10PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R10PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R10PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R10PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R10PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R10PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R10PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R10PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R10PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R10PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R10PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R10PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R10PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R10PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R10PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R10PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R10PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R10PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R10PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R10PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R10PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R10PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R10PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R10PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R10PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R10PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R10PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R10PosYMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R10PosYMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R10PosYMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R10PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R10PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R10PosYMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R10PosYMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R10PosYMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R10PosYMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R10PosYMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R10PosYMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R10PosYMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R10PosYMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R10PosYMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R10PosYMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R10PosYMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R10PosYMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R10PosYMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R10PosYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R10PosYMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R10PosYMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R10PosYMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R10PosYMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R10PosYMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R10PosYMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R10PosYMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R10PosYMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R10PosYMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R10PosYMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R10PosYMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R10PosYMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R10PosYMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R10PosYMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R10PosYMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R10PosYMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R10PosYMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R10PosYMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R10PosYMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R10PosYMask86
private noncomputable def m84 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [36308, 20090, 203122, 31656, 28292, 25358, 58974, 47096, 49, 51563, 59012, 123713, 154027, 116,
    38719, 76650, 118931, 28436, 20341, 47600, 31688, 118949, 185594, 95485, 48368, 76747, 20274,
    740, 20388, 214118, 70159, 59259, 29097, 36632, 20502, 79591, 244401, 150850, 175160, 168701,
    85179, 248223, 249733, 28568, 36429, 52024, 59462, 198580, 212069, 70789, 85455, 236056,
    52327, 121644, 118184, 204570, 122339, 110163, 33263, 60449, 240491, 311454, 189852, 192725,
    74800, 71672, 33321, 103117, 79609, 60015, 151176, 1567, 151114, 59965, 75978, 9280, 102626,
    1020, 247960, 25941, 165497, 47435, 70869, 9224, 36601, 59809, 138215, 9183, 211202, 46223,
    27700, 47355, 82427, 1463, 151995, 168953, 48778, 37225, 280330, 48793, 94536, 229540, 29030,
    10517, 102731, 21122, 232075, 86826, 93088, 26173, 27612, 52946, 146771, 95216, 237051,
    284792, 11768, 203557, 28984, 186015, 29581, 1865, 61504, 110841, 190592, 110860, 41645,
    204760, 228340, 26233, 10678, 185788, 1508, 46190, 10896, 77949, 156898, 21901, 33352, 222393,
    48119, 37204, 243999, 53537, 29589, 21919, 137805, 47761, 95312, 37299, 184075, 116498, 61599,
    224559, 23254, 156964, 63739, 304471, 199508, 13182, 75456, 147591, 163944, 51227, 96585,
    151654, 224859, 102150, 49642, 143075, 13535, 158692, 151710, 156705, 296865, 122181, 40356,
    46469, 87096, 4655, 146646, 41825, 5158, 188403, 47219, 53183, 173915, 232048, 184548, 35969,
    152182, 48016, 230479, 265554, 26765, 119170, 100680, 137944, 124891, 169337, 54816, 189239,
    12053, 40250, 23481, 224742, 40262, 3909, 230518, 163689, 30503, 243904, 13374, 217197,
    175676, 22668, 49022, 259625, 131947, 40840, 145034, 124473, 40852, 120567, 206666, 116687,
    249801, 224894, 46414, 193264, 22773, 72257, 105423, 147319, 307570, 182231, 269367, 239940,
    252518, 63579, 11628, 83904, 138892, 83385, 22512, 34093, 307458, 269299, 122634, 189836,
    87261, 152236, 143828, 62327, 40683, 78101, 236959, 182293, 246116, 87297, 36005, 72848,
    232476, 152363, 152375, 152397, 96667, 175353, 175705, 62618, 235581, 34356, 86647, 175579,
    121656, 55464, 12798, 46175, 276795, 71617, 14018, 216377, 118649, 199395, 152713, 3016,
    257197, 146667, 83920, 228298, 190794, 317890, 112798, 289265, 174280, 179595, 88338, 66306,
    310259, 119306, 235819, 298151, 261291, 207551, 56632, 313547, 249015, 239978, 276652, 326323,
    192142, 186997, 324625, 142480, 80086, 220371, 275788, 250546, 177076, 126049, 43476, 130117,
    177181, 207557, 197292, 206465, 126127, 317202, 66903, 302419, 323669, 155621, 220484, 285540,
    248037, 271352, 195194, 265324, 120952, 88729, 282007, 246891, 261307, 277794, 88782, 223774,
    279764, 250840, 120980, 16197, 226392, 126344, 275056, 126411, 88905, 266129, 302105, 321045,
    321421, 247079, 285039, 228598, 177390, 187281, 126480, 308228, 301360, 267388, 299432,
    126512, 242981, 81589, 270025, 126617, 255070, 56995, 268398, 285612, 228630, 231781, 187434,
    252239, 304047, 286177, 233950, 118439, 153406, 89662, 287947, 270219, 89819, 122906, 126886,
    134396, 293587, 177576, 24631, 260181, 220914, 290710, 220948, 226995, 296338, 267511, 295862,
    187789, 297322, 49271, 266565, 161750, 292362, 114730, 227068, 161809, 253032, 288543, 279899,
    46708, 44688, 129248, 90122, 260915, 260342, 270504, 119576, 119608, 267672, 271863, 217848,
    58061, 258534, 44844, 257540, 270558, 127251, 127267, 177994, 318102, 298785, 252580, 321110,
    321123, 273976, 324077, 173283, 245303, 167084, 90445, 167725, 99049]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [326580, 305799, 321162, 38429, 188019, 315916, 239766, 298265, 202430, 74255, 290112, 19211,
    107094, 234595, 183351, 108495, 307676, 230216, 251647, 135123, 107207, 192527, 263047,
    270923, 127895, 270936, 321189, 247822, 173583, 227904, 171618, 256935, 99927, 210951, 69551,
    108519, 285838, 292726, 253230, 127939, 247845, 107313, 104111, 156274, 165379, 120239,
    295140, 319744, 321209]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [58939, 20109, 27238, 74552, 25434, 115849, 94364, 48291, 58997, 25368, 115810, 35129, 203145,
    212484, 206550, 47958, 91123, 277974, 224034, 165411, 142198, 51631, 213925, 236043, 198505,
    102368, 393, 8491, 28453, 27453, 85149, 8570, 51937, 32870, 145184, 70395, 70119, 74683,
    241822, 39370, 271488, 28471, 121703, 59392, 293032, 154514, 75993, 145150, 21651, 141262,
    47232, 102565, 36567, 31913, 50895, 59839, 21118, 102414, 52764, 196334, 82673, 166049, 52286,
    74776, 122431, 52394, 151095, 102897, 25639, 131126, 191002, 70494, 70603, 151007, 273754,
    221588, 228870, 21077, 128290, 52788, 92396, 52692, 224116, 46206, 107495, 116131, 52625,
    70708, 21281, 75074, 130386, 21048, 77835, 9579, 230818, 294006, 191302, 196375, 10387, 71365,
    259572, 110800, 112477, 50027, 76835, 1401, 49980, 52934, 171938, 131109, 237028, 52315,
    60421, 36745, 75094, 138200, 294281, 110445, 244590, 50036, 3309, 110877, 171983, 180653,
    116850, 157784, 216891, 131552, 122367, 247970, 23135, 120516, 95501, 93621, 72035, 54052,
    61657, 123658, 108865, 12478, 111720, 141686, 14058, 151055, 52806, 59606, 52768, 145658,
    20848, 21751, 79707, 61370, 71421, 1831, 173840, 271715, 151507, 71893, 86255, 37268, 109574,
    116180, 45914, 245431, 110983, 121499, 318441, 23325, 75429, 217298, 218120, 194274, 29352,
    144538, 40634, 80959, 249197, 131505, 203631, 40739, 263430, 138696, 13434, 23561, 199099,
    111658, 121540, 77668, 63396, 242075, 32536, 158425, 63435, 105301, 11501, 97489, 12654,
    311608, 111889, 249909, 184609, 207739, 4462, 112661, 97706, 259648, 103059, 252536, 41612,
    116738, 63699, 165552, 37884, 222255, 209373, 141981, 136388, 275817, 205502, 181305, 166320,
    194046, 318229, 321235, 94023, 302447, 293440, 89055, 170904, 311911, 50580, 24649, 260245,
    149499, 312001, 328055, 212033, 218152, 327036, 57956, 202249, 294740, 273934, 289638, 185251,
    162220, 286362, 296475, 243823, 298997, 185508, 150588, 154315, 217935]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [25260, 47085, 28427, 79167, 25764, 222358, 189183, 153978, 8150, 27288, 141188, 47140, 82873,
    150886, 185048, 241240, 231971, 20641, 79841, 9166, 35516, 115886, 115935, 36391, 211193,
    75046, 52350, 22165, 154637, 70641, 48425, 297689, 76669, 206346, 33968, 151074, 38811,
    203276, 145328, 27473, 9874, 92834, 75246, 199452, 232232, 120765, 22711, 242252, 274233,
    63448, 39032, 97656, 72305, 246191, 300681, 92066, 126421, 67992, 287986, 155914, 309193,
    319304]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [51551, 140, 47085, 8121, 79167, 25764, 8150, 8191, 189183, 153978, 59033, 20193, 82873, 150886,
    47140, 20641, 38811, 110089, 178979, 52896, 27473, 154637, 9874, 70641, 11207, 86665, 115886,
    26036, 9951, 31793, 151074, 22165, 9166, 168754, 231971, 110450, 92834, 297689, 123888, 85919,
    123431, 123206, 137280, 246191, 87141, 158487, 321012, 309193, 44878, 74118, 319304, 123057,
    285191]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [51551, 47085, 74586, 154541, 79167, 28427, 189183, 25833, 153978, 231971, 141189, 82873,
    185048, 79841, 28861, 52350, 81941, 26036, 59564, 178979, 75046, 228314, 52896, 145328,
    110450, 115886, 100242, 206346, 163284, 70641, 297688, 30116, 214423, 166740, 108913, 86639,
    72305, 88335, 92066, 286023, 149316, 187600, 89902, 309193, 294478, 285191]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [51551, 25260, 47085, 74586, 92301, 189183, 28421, 47140, 82873, 185048, 35516, 76669, 25833,
    59192, 59564, 26421, 48425, 141188, 81941, 115935, 211193, 79841, 75046, 228314, 121740,
    110124, 85118, 91313, 52350, 145328, 163284, 9874, 92834, 75246, 297689, 53568, 108913, 86639,
    213602, 11580, 72305, 300681, 88335, 126421, 149316, 89902, 294478]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [51551, 20109, 74552, 8121, 20193, 140, 51572, 59033, 79167, 58997, 35129, 198001, 277974,
    91123, 165411, 51631, 212484, 102344, 236043, 198505, 109776, 102368, 393, 115914, 8491,
    142198, 153978, 36546, 589, 79640, 82236, 70119, 74683, 38757, 141189, 293032, 157494, 20811,
    20708, 28471, 74600, 52934, 145150, 26036, 31913, 52896, 221588, 70641, 52286, 102565, 59999,
    110089, 154637, 70494, 151007, 252450, 115886, 91163, 178979, 21651, 52625, 145658, 60421,
    27473, 77835, 231971, 180755, 91375, 61313, 224116, 46206, 1484, 76848, 191302, 196375, 11744,
    38971, 252257, 62102, 102940, 112477, 96247, 59839, 9667, 31793, 1551, 20832, 102847, 52764,
    21281, 237028, 21420, 52315, 110445, 3309, 297688, 10387, 2272, 30116, 2336, 282840, 259572,
    247968, 85924, 40590, 29071, 157880, 212139, 199017, 166740, 143627, 102085, 100842, 237106,
    296907, 123206, 40634, 156994, 311608, 207739, 282860, 4462, 259648, 79745, 30666, 249717,
    50895, 1386, 121685, 76835, 33234, 49980, 173770, 100416, 91340, 1199, 59606, 94468, 9108,
    52768, 20848, 118980, 2067, 180653, 116850, 3356, 244442, 71421, 138351, 40496, 123888, 61976,
    71895, 169004, 53656, 224349, 166710, 157866, 55800, 110983, 53104, 11304, 11868, 136783,
    299145, 213579, 194274, 34156, 277951, 80959, 131505, 103403, 203631, 54052, 179301, 138696,
    11501, 12621, 283550, 12654, 137280, 147279, 76331, 184613, 48697, 112661, 116738, 13746,
    63717, 321012, 322090, 56231, 222255, 276839, 141981, 200996, 246874, 302447, 276923, 155748,
    122801, 293403, 272919, 226614, 255033, 183866, 243008, 318691, 309193, 255520, 17545, 34816,
    218152, 273153, 57956, 129272, 7999, 74118, 316018, 58227, 247455, 18259, 286362, 197905,
    267935, 203068, 269023]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [47085, 115849, 25471, 192658, 28453, 203145, 47959, 25764, 8150, 20457, 70395, 39370, 51937,
    150923, 20641, 241822, 92401, 75993, 22165, 121703, 36567, 50031, 21118, 102897, 151206,
    11207, 144538, 141686, 14058, 69953, 9951, 85504, 52350, 151074, 9166, 22191, 21048, 36745,
    9579, 9874, 273754, 228870, 21077, 92834, 146041, 266722, 216891, 271715, 151507, 152219,
    116931, 123431, 318441, 224403, 12023, 87141, 67160, 228645, 325607, 16639, 312001, 294740,
    44878, 185251]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [38691, 115849, 58958, 25471, 51614, 74620, 192658, 25764, 47959, 203145, 104136, 135781, 59066,
    150923, 93085, 51937, 22191, 36205, 240403, 20641, 92401, 50027, 29430, 75993, 22165, 144324,
    273754, 168877, 224071, 9951, 116220, 85504, 27589, 151206, 91479, 145681, 9579, 40025,
    110603, 229119, 271715, 228386, 11207, 248288, 100391, 152219, 116931, 123431, 318441, 147018,
    36916, 62816, 158477, 262271, 67160, 16639, 44878, 185251, 313148, 285990, 81870]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [38691, 58958, 192658, 74620, 74586, 203145, 47959, 104136, 51838, 36381, 93085, 36205, 94364,
    240403, 20641, 121703, 92401, 29430, 21118, 71685, 22165, 273754, 21077, 147018, 168877,
    49935, 116220, 92396, 10054, 27589, 151206, 8966, 21267, 95278, 91479, 145681, 110603, 203583,
    184345, 100391, 152219, 123431, 71988, 214423, 185152, 185881, 204864, 4040, 62816, 56290,
    262271, 95433, 122940, 44878, 162102, 313148, 115175, 267765, 315757, 135169]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [115849, 25368, 74620, 74586, 203145, 28453, 207946, 39370, 241822, 20641, 150923, 36381, 51937,
    36567, 92396, 75993, 36205, 228870, 94364, 118661, 27453, 121703, 50027, 21118, 70708, 22165,
    21077, 216891, 245431, 10054, 1393, 141262, 102897, 71685, 228314, 95278, 75074, 91479,
    137999, 21048, 9579, 273754, 50036, 71866, 203583, 231464, 35923, 271715, 110800, 86247,
    10227, 100391, 152219, 318441, 224403, 71988, 214423, 12023, 185881, 229386, 249197, 4953,
    111889, 14058, 259829, 16639, 142064, 312001, 122936, 327036, 294740, 162102, 278894]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [51551, 92301, 8121, 94364, 203145, 79167, 58997, 74586, 35129, 82236, 69953, 49498, 51631,
    35854, 28453, 8491, 142198, 59192, 70119, 81941, 51838, 102344, 190766, 28359, 141189, 118661,
    20571, 39370, 59564, 38757, 70342, 145215, 20708, 82267, 121703, 110144, 32909, 102847, 70257,
    52625, 91354, 91479, 137999, 36205, 178979, 59999, 21420, 110089, 21077, 70641, 154771, 92396,
    21651, 31913, 1199, 145658, 52315, 224184, 77835, 163284, 246358, 52394, 10054, 20832, 20848,
    118980, 196375, 155207, 61026, 216891, 120386, 71866, 203583, 122431, 175747, 41046, 45792,
    1386, 76835, 151095, 116317, 1551, 100416, 228314, 52896, 29190, 297688, 3356, 242142, 266414,
    23085, 26608, 266649, 248595, 212571, 182097, 71895, 247970, 189930, 185091, 252257, 86327,
    214423, 166740, 143627, 100846, 185881, 276746, 121520, 112477, 76331, 147686, 282860, 4463,
    104952, 206690, 259648, 249717, 145671, 28683, 173770, 48470, 71685, 123880, 52768, 138274,
    3309, 77464, 194410, 197064, 244442, 30116, 231464, 204178, 120529, 85924, 184345, 29071,
    100391, 152201, 224411, 246368, 95544, 136783, 214409, 71988, 299145, 218120, 237096, 62149,
    135872, 229386, 107672, 249197, 103403, 4040, 263430, 87336, 259607, 13385, 86639, 266695,
    111889, 147279, 130027, 152610, 246171, 147338, 279528, 41098, 49099, 2937, 12810, 175760,
    105469, 12868, 103059, 124860, 322090, 56130, 172898, 112721, 200864, 222255, 56290, 180672,
    164554, 15681, 276839, 320834, 259829, 141981, 229898, 92066, 326705, 177299, 153321, 130155,
    303184, 16483, 321364, 183866, 16579, 44065, 149316, 270310, 326610, 244256, 264808, 255520,
    121194, 127140, 202061, 261461, 90182, 267589, 122936, 179905, 278771, 301487, 316018, 162102,
    219081, 106744, 313163, 107279, 315740, 326455, 231388, 219027]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [20099, 74552, 154541, 8370, 198001, 277974, 165411, 198505, 25368, 102368, 154514, 91123, 8570,
    26036, 25833, 207946, 28427, 74683, 241822, 102565, 79841, 51937, 293032, 212516, 150999,
    27453, 36381, 26073, 52934, 70708, 50139, 236043, 36546, 224116, 46206, 74854, 52764, 9108,
    21048, 9579, 70494, 221588, 110445, 191302, 274220, 282840, 245431, 156994, 224034, 145150,
    33185, 59839, 1393, 102897, 49980, 91340, 116131, 9196, 76848, 138180, 52286, 61370, 2336,
    173840, 77276, 10227, 284268, 53104, 23325, 199777, 108913, 194272, 12023, 232214, 277951,
    123206, 80959, 131505, 203631, 87030, 54052, 179301, 11501, 97489, 12654, 311608, 184613,
    207739, 11580, 72305, 112661, 278163, 308814, 255033, 89055, 267408, 309193, 218152, 327036,
    7999, 278894, 262742, 38461, 90520, 294478, 298531]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [20099, 58958, 8370, 104136, 59033, 20193, 145122, 192658, 198505, 277974, 198001, 165411,
    212484, 102368, 91123, 36546, 85202, 74683, 91163, 36381, 26036, 157494, 154637, 20811, 26073,
    50139, 49935, 293032, 71199, 224116, 27589, 52764, 252450, 191302, 2272, 282840, 112104,
    62102, 123206, 179301, 156994, 207739, 55684, 145150, 997, 100403, 32768, 50895, 91340,
    116131, 151206, 154805, 85592, 84847, 76848, 138188, 52286, 110451, 110603, 266287, 61370,
    172274, 146156, 40590, 241434, 284268, 53104, 86309, 268553, 213579, 194274, 80959, 204864,
    11501, 168877, 184613, 216650, 6674, 309611, 170707, 95433, 300346, 307281, 309193, 218152,
    7999, 74116, 262742, 267765, 135169]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [25425, 25307, 104136, 20301, 59385, 66, 79841, 171819, 154514, 150803, 91163, 26036, 150845,
    120314, 136060, 59657, 241822, 71199, 110114, 49935, 28427, 27453, 59544, 26073, 9914, 151060,
    47703, 33185, 50139, 310108, 110451, 27379, 36381, 60465, 27589, 75886, 266287, 39933, 146156,
    119137, 217531, 253456, 147707, 70430, 32768, 212081, 59719, 1356, 151206, 168336, 85592,
    198660, 172274, 155004, 23308, 86317, 277951, 228974, 124307, 62174, 151605, 204864, 40774,
    54065, 168877, 253405, 184613, 207739, 280271, 11580, 37864, 119072, 242736, 215220, 92091,
    283122, 285583, 126290, 95433, 234137, 177797, 17871, 293704, 74116, 318714, 127912, 294478,
    298531]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [20099, 25307, 91141, 8370, 20301, 25368, 171819, 59385, 154514, 25833, 102565, 8570, 79841,
    150803, 9032, 74683, 218096, 207946, 27453, 142815, 241822, 293032, 212516, 28427, 145150,
    26073, 75886, 110114, 47703, 33185, 151206, 50139, 85592, 252450, 151060, 70430, 52934, 1356,
    310108, 282840, 199777, 191332, 72305, 97754, 79225, 49935, 36381, 185615, 71210, 212081,
    74854, 70708, 9196, 52286, 110445, 191302, 71421, 173840, 157932, 146156, 228386, 169022,
    77276, 61135, 155004, 23325, 80959, 151605, 131505, 156994, 311608, 199714, 11580, 84457,
    170717, 279959, 234137, 307281, 17871, 293704, 179950, 318714, 294478, 135169, 298531, 154315]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [58939, 92301, 20099, 74552, 94364, 154541, 25368, 115810, 203145, 25785, 28427, 184421, 51631,
    213925, 8570, 79225, 49498, 236043, 27453, 25833, 51838, 157540, 59192, 79841, 76669, 141189,
    81941, 74655, 241822, 59385, 51937, 74683, 38757, 47703, 171819, 59564, 39370, 154514, 145150,
    145215, 185048, 28453, 70119, 70708, 102565, 50739, 121703, 293032, 151095, 141262, 76835,
    206346, 26421, 110124, 33185, 75046, 26073, 145509, 131003, 175186, 8491, 92396, 46206, 74854,
    82656, 9987, 47232, 21077, 154781, 168836, 10054, 102414, 31913, 116341, 52934, 52625, 228314,
    20848, 130386, 121740, 9579, 218535, 39727, 196375, 77276, 28683, 102897, 48510, 27588,
    107495, 9196, 52315, 224184, 60421, 163284, 136749, 52286, 110445, 21751, 191302, 254038,
    71348, 165851, 199777, 252779, 82267, 50895, 21651, 91313, 1356, 171938, 92488, 131109,
    137999, 196334, 21048, 138200, 118681, 29190, 110877, 157784, 216891, 244442, 71866, 131552,
    40510, 282840, 231464, 206638, 173840, 23135, 120516, 120529, 10227, 229325, 245431, 152219,
    75429, 116527, 208184, 32536, 143657, 191421, 80775, 62630, 105301, 156994, 12814, 72305,
    63699, 70887, 1393, 76100, 48470, 35892, 123884, 39600, 26410, 40469, 246078, 10138, 152085,
    285102, 144199, 11809, 50222, 119015, 53656, 146211, 29071, 156774, 151587, 23325, 31841,
    95501, 95544, 71988, 166740, 108913, 218120, 229386, 128433, 206155, 79996, 80928, 80959,
    249197, 131505, 111625, 263430, 13434, 23561, 237758, 72155, 111658, 61656, 121540, 77668,
    77695, 108979, 158423, 272354, 63435, 83762, 179156, 63490, 86639, 266695, 311608, 311393,
    111889, 175810, 34372, 138802, 76331, 40372, 155360, 199744, 11580, 83351, 78254, 259648,
    252536, 56130, 176918, 308814, 205502, 166324, 203880, 187079, 293016, 126421, 326233, 84457,
    279270, 84478, 255033, 89055, 16541, 149316, 311911, 319054, 290198, 291604, 313733, 291794,
    247288, 234137, 307281, 328055, 327036, 164970, 130259, 177965, 7985, 273934, 313163, 90520,
    123402, 230191, 162728, 171590, 156200, 294478, 312141, 185508, 150588, 298531, 154315]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [51551, 25260, 74586, 25434, 58997, 115849, 20220, 48291, 91123, 393, 47140, 102368, 198505,
    228870, 59108, 85118, 32870, 211193, 93417, 35516, 189183, 165411, 142198, 28471, 230822,
    221588, 3309, 53568, 93118, 97489, 105443, 118661, 224034, 31902, 271488, 59839, 27574,
    131126, 166049, 151507, 45914, 124278, 13314, 11501, 29987, 222255, 293440, 187600, 89902,
    212033, 218152, 308447, 307340, 326637, 253819]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [51551, 25434, 74586, 58997, 79167, 35129, 277974, 115849, 102344, 91123, 48291, 393, 28359,
    206330, 102368, 82236, 198505, 228870, 27379, 142198, 52764, 110089, 274220, 122431, 26608,
    97489, 165411, 32870, 28471, 271488, 131126, 116131, 52768, 145658, 70494, 221588, 70641,
    3309, 297688, 171983, 151507, 136783, 244763, 11501, 175747, 184609, 207739, 222255, 293440,
    212033, 218152, 278771, 202249, 316018]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [51551, 49424, 35565, 74586, 58997, 35129, 25307, 20220, 51708, 28359, 393, 85118, 33448,
    150803, 142815, 118661, 20708, 9032, 110390, 102847, 145285, 70216, 31902, 35943, 110144,
    219287, 3309, 77464, 297688, 11161, 26608, 169022, 136783, 124278, 13314, 175747, 279528,
    208412, 29987, 6880, 233986, 174583, 161947, 19591, 231388, 253819]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [25260, 49424, 25307, 343, 25434, 198460, 115849, 48485, 20220, 48291, 85118, 32870, 145184,
    20156, 51708, 118235, 150803, 70216, 142815, 102670, 118661, 110390, 35516, 165411, 59108,
    70766, 39787, 93417, 276673, 214155, 230822, 60362, 11782, 81064, 25474, 32723, 31902, 28471,
    464, 211193, 93406, 60094, 145285, 165515, 3555, 53568, 169022, 13314, 179133, 61665, 2889,
    175747, 27930, 29987, 236009, 238324, 238359, 275817, 128605, 174583, 321806, 294937, 307340,
    99680, 273317, 135235, 253819]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [51551, 39155, 58958, 25425, 51563, 69953, 35587, 84754, 39178, 27313, 59020, 123727, 82236,
    192658, 35129, 74620, 47959, 28359, 47602, 109776, 118522, 59033, 70027, 76679, 28396, 204096,
    165411, 144390, 49935, 141189, 95149, 740, 102344, 26036, 70257, 70216, 240403, 20708, 207911,
    20500, 188996, 51667, 91163, 32723, 39223, 118532, 104136, 36381, 95850, 70294, 82811, 50789,
    39473, 130991, 144165, 145256, 25669, 25721, 100261, 224085, 157494, 185048, 150845, 51966,
    85202, 70342, 288396, 52024, 121667, 135781, 213638, 82427, 21420, 119787, 28918, 184086,
    121685, 228240, 128233, 118964, 21442, 121644, 279991, 59809, 70785, 145681, 75978, 71199,
    178979, 116220, 211202, 91479, 100618, 84847, 52896, 75886, 9633, 39667, 47397, 21651, 27690,
    9183, 27589, 26107, 70745, 236056, 70855, 81961, 70641, 192725, 165497, 70917, 100416, 138226,
    224184, 33263, 36191, 189859, 1386, 31793, 151206, 48581, 45792, 32768, 60465, 21157, 145658,
    1199, 27498, 70869, 77815, 157606, 102731, 283229, 1020, 70663, 92807, 21267, 141230, 166601,
    311375, 29468, 198928, 96108, 138534, 36210, 237518, 110877, 120386, 53504, 30116, 185134,
    248595, 198780, 95278, 246205, 46014, 124146, 173798, 35296, 145764, 52946, 110572, 221709,
    79707, 110603, 203429, 75305, 266722, 10387, 147490, 11768, 124596, 216323, 118691, 218555,
    212571, 10517, 51483, 84960, 199499, 194274, 259607, 78189, 246258, 168877, 169653, 147686,
    184613, 280271, 259662, 4659, 124116, 145957, 142529, 145710, 166192, 304511, 197042, 25889,
    77464, 77089, 71305, 271891, 11802, 152068, 51359, 138358, 61976, 247968, 204178, 40590,
    29071, 257682, 100391, 86873, 208083, 36903, 86309, 11939, 166740, 143627, 307458, 144209,
    29745, 144512, 184018, 93496, 124921, 93709, 107670, 204864, 179293, 103403, 194310, 105226,
    46366, 81038, 179301, 163706, 13978, 147198, 120588, 111854, 47682, 152499, 128384, 11493,
    283550, 311393, 172598, 48697, 158479, 199744, 93810, 41120, 139061, 216377, 208252, 54221,
    138892, 13746, 56101, 37851, 135491, 72462, 155134, 144091, 147425, 221657, 86173, 246078,
    75384, 285102, 137805, 246255, 167187, 109575, 54590, 231339, 163353, 222414, 306462, 138920,
    213579, 136992, 108638, 112150, 105016, 53760, 93642, 163618, 93464, 103203, 163643, 3693,
    86485, 228976, 55023, 163903, 182149, 37460, 80720, 232404, 235064, 276746, 147074, 163689,
    79421, 4040, 87289, 83754, 13360, 221778, 143488, 86639, 266695, 62816, 168887, 130027,
    105423, 78254, 120844, 37788, 2978, 54155, 87155, 83920, 124860, 278163, 218741, 83067,
    145803, 61117, 157660, 179073, 163392, 230911, 55838, 199553, 55065, 72129, 55286, 191293,
    72218, 79714, 276064, 142347, 166802, 326663, 82059, 319459, 299837, 92882, 223932, 246400,
    231363, 301857, 225273, 232651, 73248, 144746, 94765, 214724, 316518, 321465, 318815, 310889,
    301097, 325561, 307712, 182387, 191578, 208904, 14412, 94794, 132336, 321500, 299919, 311626,
    225388, 208914, 293132, 263900, 238057, 321516, 223139, 240625, 5425, 42138, 166900, 287581,
    282796, 220103, 324888, 65540, 174119, 87898, 155559, 164402, 169997, 282944, 183819, 326689,
    268363, 246609, 160051, 209283, 176618, 257472, 170174, 266989, 56165, 222622, 306001, 222255,
    66239, 179595, 225936, 170351, 262040, 323948, 129535, 254641, 160312, 285216, 308709, 167553,
    164554, 160383, 312902, 112936, 240849, 118814, 82151, 226184, 226235, 192104, 259829, 43136,
    245924, 43291, 283746, 303965, 6572, 259866, 318742, 239990, 257495, 318649]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [302404, 220505, 280106, 285540, 126184, 321608, 148852, 242917, 272795, 245840, 136400, 220573,
    296675, 302447, 326705, 320178, 276959, 286023, 130452, 323456, 285583, 149042, 160722,
    121015, 122801, 293403, 294648, 67316, 7138, 164756, 285025, 239691, 284458, 318967, 218388,
    255053, 133982, 187382, 31254, 187393, 260052, 195377, 174457, 183866, 318639, 252043, 226735,
    217388, 38208, 233851, 75710, 75723, 73892, 229957, 226803, 233918, 326738, 323247, 240532,
    209983, 241655, 89458, 238800, 258314, 128656, 114210, 44065, 50515, 210032, 297274, 164869,
    314105, 16979, 261441, 282145, 261214, 323110, 302478, 47863, 287951, 270219, 318691, 321631,
    300009, 326610, 260909, 48234, 34816, 68329, 316697, 127130, 243415, 202045, 121178, 285696,
    90182, 127179, 284083, 142152, 294267, 57962, 129272, 294937, 236865, 115010, 251365, 129290,
    277915, 58061, 301487, 301732, 321664, 215824, 74116, 141139, 184357, 273247, 162020, 38389,
    249101, 79543, 247455, 282257, 313148, 219081, 38433, 99126, 18293, 134838, 134859, 270641,
    328481, 196057, 313460, 222564, 298309, 212435, 297888, 221352, 207608, 168583, 286362,
    245374, 245394, 282444, 99877, 171618, 285806, 162844, 45458, 222587, 256935, 301572, 292988,
    285011, 203038, 128106, 253241, 120239, 31635, 269009, 320727, 58835, 319744, 39136, 150782,
    203118]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [36308, 8121, 203122, 38691, 20193, 25457, 25358, 31656, 58960, 118152, 79167, 140, 51623,
    154027, 116, 109765, 154042, 8491, 118949, 198001, 91123, 95485, 58997, 70159, 142198, 31882,
    94435, 249733, 214118, 74600, 26021, 52531, 222635, 48368, 59272, 28568, 80444, 150850, 38757,
    49507, 59999, 82987, 189852, 76747, 70684, 224116, 60421, 110089, 93085, 29144, 266588,
    154805, 85491, 891, 212484, 151168, 31913, 1551, 85455, 52768, 28947, 95186, 60015, 103086,
    1647, 94468, 116367, 1567, 180755, 52286, 122498, 282840, 74800, 33289, 96247, 20832, 116131,
    20848, 70494, 2067, 2272, 268553, 111420, 269299, 37669, 199395, 1508, 138215, 9224, 198630,
    53130, 76848, 36135, 33321, 77949, 191304, 1792, 196385, 22321, 33697, 61370, 2218, 2336,
    146878, 281627, 190592, 204760, 62024, 253479, 75414, 71956, 11295, 120105, 152219, 240243,
    185733, 205953, 12053, 222642, 72798, 124746, 13535, 22773, 156705, 12623, 122181, 72257,
    86687, 55624, 3016, 13712, 5126, 55664, 155390, 29430, 46190, 173770, 39546, 116793, 1463,
    27700, 91340, 52764, 8966, 95288, 10896, 228891, 128326, 93571, 244590, 3309, 252211, 146041,
    297688, 50059, 280456, 223510, 2182, 110711, 30096, 40496, 123888, 40205, 276510, 271506,
    194254, 47761, 95312, 199215, 199227, 224349, 166710, 123431, 230918, 111373, 62117, 131618,
    34156, 189239, 228974, 296907, 137017, 230488, 93648, 131647, 212998, 87229, 117136, 297987,
    54980, 101776, 62262, 30440, 55095, 97259, 23481, 12249, 123206, 3909, 103355, 56009, 217197,
    80013, 135481, 40975, 137280, 246386, 174742, 246175, 203462, 182229, 62889, 152713, 116738,
    5158, 55684, 12985, 22138, 56185, 265630, 88294, 283683, 88338, 310259, 75677, 272689, 113002,
    56463, 125860, 309611, 133648, 262271, 292159, 177299, 282017, 16163, 316835, 165588, 76409,
    275056, 275073, 266137, 129221, 228606, 170707, 283827, 126480, 303184, 95433, 251113, 16712,
    270125, 7294, 161345, 226873, 226922, 187508, 138076, 136513, 297322, 17545, 90122, 306727,
    218152, 28225, 258534, 44878, 234314, 99049, 251403, 68711, 212831, 321162, 212836, 213267,
    106755, 202430, 310645, 197905, 315757, 153825, 296780, 253230, 251855, 293971]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20090, 74552, 20109, 58939, 51614, 49, 69872, 277974, 8316, 25764, 20174, 47096, 8394, 32762,
    59066, 198505, 102368, 59462, 85179, 293032, 70119, 74683, 22191, 61313, 102565, 145150,
    59839, 52806, 75993, 22165, 9166, 276703, 75246, 199508, 151710, 172615, 154755, 9951, 203341,
    247960, 50027, 33234, 1304, 52625, 237028, 204992, 199454, 194410, 244442, 71421, 206638,
    71895, 169004, 53656, 219560, 254092, 223428, 83857, 23710, 310480, 24255, 246874, 262294,
    261307, 126649, 195820, 106718, 270923, 298347, 46965]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [20109, 58939, 145122, 20174, 48291, 8316, 69872, 92365, 32762, 25764, 25481, 74586, 8394,
    198505, 25342, 59066, 59463, 123753, 82747, 102368, 293032, 100731, 39559, 8852, 59839,
    156442, 102565, 22191, 82611, 61313, 231896, 145671, 25956, 1304, 198681, 70604, 240988,
    37204, 169004, 172615, 62812, 154755, 22116, 217464, 91174, 198541, 9951, 96184, 203341,
    50027, 82925, 74829, 237028, 52656, 74745, 276703, 102696, 199454, 76235, 163496, 241916,
    71895, 11207, 45890, 229325, 26689, 171905, 112104, 169060, 254092, 173991, 111466, 208510,
    232385, 3724, 168480, 77774, 310480, 281868, 42714, 283721, 220517, 135802, 173034, 223775,
    134091, 217436, 156066, 106718, 267935, 46965]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47078, 20109, 145122, 69872, 168026, 66, 26310, 32762, 25342, 25481, 74586, 8206, 198505, 8394,
    51883, 123753, 39370, 39559, 85171, 8852, 145671, 82611, 171871, 169004, 147707, 95819, 59564,
    100731, 45941, 38867, 240988, 163613, 154753, 231896, 59243, 171830, 39535, 96184, 74829,
    52656, 74745, 131011, 71046, 36704, 276703, 224530, 163496, 241916, 146156, 29581, 30139,
    146190, 169060, 181532, 37493, 172615, 124570, 310480, 262073, 281868, 220517, 311078, 262294,
    315341, 134091, 234137, 263568, 312337, 318705, 202946, 99916, 46965, 135193]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [20090, 20109, 145122, 49, 26310, 47096, 198505, 20272, 20341, 74586, 59462, 25342, 102368,
    144324, 74683, 123753, 293032, 85179, 248223, 145671, 94536, 29581, 199508, 116013, 59839,
    36601, 1304, 25976, 85592, 36205, 194410, 11744, 37204, 169004, 112104, 151710, 154755, 997,
    203341, 247960, 52625, 237028, 168819, 59928, 279503, 244442, 203583, 231464, 71895, 30139,
    110860, 185788, 104978, 12013, 36157, 254092, 135452, 156994, 253456, 223428, 207739, 269367,
    141681, 30666, 220517, 246891, 261307, 223774, 89035, 270504, 253629, 312337, 270923, 203068,
    150675]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [69872, 8121, 47078, 58939, 25292, 92301, 20193, 25457, 31648, 79167, 118152, 66, 266588, 25481,
    74586, 109765, 116, 8206, 192637, 154042, 32762, 91123, 141165, 25794, 31882, 33273, 217464,
    145176, 51883, 74709, 94435, 51158, 163143, 39370, 248224, 8394, 141207, 8629, 82741, 74600,
    49540, 140, 214118, 108764, 31765, 32350, 198580, 25620, 28568, 26021, 198559, 137933, 59272,
    95485, 59179, 1107, 1508, 198660, 76972, 110331, 138215, 9224, 50899, 70684, 224116, 39559,
    1170, 1333, 36492, 116367, 29144, 33289, 39535, 60015, 96247, 59572, 122320, 1567, 181880,
    171871, 196911, 110089, 70604, 212484, 171830, 74800, 100731, 25941, 47434, 45943, 116131,
    38867, 85455, 836, 207134, 276703, 93085, 27754, 259502, 219321, 4926, 284805, 37669, 147707,
    261251, 22138, 96184, 29430, 74829, 53130, 91340, 103086, 8966, 52656, 74745, 180359, 131015,
    71046, 279483, 33321, 891, 236108, 39992, 2067, 146855, 2182, 291324, 240988, 2272, 241916,
    123888, 2410, 146190, 204760, 199227, 71956, 11295, 184076, 169060, 62116, 228974, 265396,
    212998, 137359, 246134, 128476, 111986, 203341, 184478, 154364, 39546, 116793, 91358, 76848,
    36704, 104618, 218680, 33771, 85681, 3201, 157748, 3271, 95288, 291299, 228891, 128326,
    206025, 93571, 3309, 252211, 191304, 50059, 83529, 163496, 229499, 22378, 53463, 30096,
    276510, 194254, 75414, 131606, 222739, 34156, 224590, 55917, 119195, 117078, 4879, 3724,
    297987, 54976, 263796, 224644, 55095, 155326, 12623, 40975, 137280, 86687, 172623, 104938,
    246175, 182229, 4416, 5062, 77774, 116738, 12985, 83995, 132228, 175885, 316809, 290847,
    65829, 319205, 85051, 138057, 88093, 319145, 135519, 160195, 310480, 220199, 242750, 281868,
    42842, 322028, 220517, 174794, 262271, 262294, 165588, 76409, 266137, 283827, 126480, 304460,
    270024, 161158, 251113, 134091, 16712, 270125, 226760, 136513, 234116, 234137, 263568, 8015,
    17808, 156066, 281268, 188009, 252077, 68775, 202946, 69480, 99916, 128038]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [35092, 36308, 25260, 51623, 154027, 92365, 79623, 20109, 8097, 25358, 58960, 59066, 198505,
    20400, 8491, 59392, 151168, 198681, 20832, 85491, 22116, 48368, 231896, 51946, 9546, 70887,
    1463, 59928, 70494, 110711, 169004, 54907, 208510, 117136, 152715, 297322, 251403, 46965]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [35092, 20114, 28273, 277969, 92365, 79623, 27271, 79300, 245078, 59066, 231896, 51946, 256864,
    85491, 156871, 47203, 20832, 59928, 9835, 150990, 274193, 204147, 243948, 22116, 59160,
    145141, 145413, 198681, 28947, 157693, 10107, 281627, 228340, 100329, 47679, 222421, 54907,
    30573, 34356, 249831, 241268, 249306, 66092, 225886]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [35092, 20114, 277969, 33419, 25358, 69938, 154027, 79623, 26310, 20388, 269029, 59243, 25855,
    249739, 51623, 59657, 156871, 70274, 256864, 274193, 243948, 230705, 22116, 71657, 59160,
    145141, 142844, 145385, 27394, 198681, 240113, 150990, 157693, 258742, 104188, 144983, 120461,
    3574, 47679, 137017, 253537, 30573, 34356, 249831, 95378, 71611, 311771, 315341, 90162]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [35092, 36308, 20114, 26310, 154027, 79623, 25358, 59243, 20388, 51623, 256866, 58960, 231896,
    243948, 281627, 22116, 145141, 51946, 145413, 198681, 110711, 271506, 91575, 228340, 100329,
    54907, 208510, 97259, 30573, 34356, 249831, 138851, 152715, 315341, 306727]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [35092, 69872, 84740, 20124, 25292, 8121, 92301, 69938, 25358, 74586, 141165, 168026, 118152,
    26310, 66, 154027, 25481, 31648, 109765, 20388, 31765, 92988, 59179, 198559, 108764, 248224,
    8629, 8206, 140, 25855, 39370, 51623, 25794, 32350, 229186, 59657, 26021, 288305, 269029,
    59243, 521, 145141, 94434, 95485, 141207, 70274, 235877, 276699, 212484, 51883, 59160, 31882,
    33273, 180359, 70986, 207134, 256866, 93085, 39535, 109962, 122334, 118200, 55624, 74800,
    52921, 145413, 91340, 198660, 116367, 52656, 60838, 3201, 171887, 110711, 241916, 243948,
    166538, 237524, 184076, 191333, 22764, 219421, 253456, 147391, 207019, 147707, 71611, 71657,
    22138, 203341, 100731, 166092, 45943, 39559, 59572, 234909, 103086, 38867, 25976, 76972,
    74745, 9477, 104618, 157693, 258742, 39959, 179021, 60773, 189887, 154867, 3267, 144983,
    229499, 266414, 203583, 144499, 156945, 21919, 155253, 91567, 199227, 191214, 26689, 130437,
    219630, 185152, 269298, 212609, 181534, 228974, 219664, 191486, 263796, 230705, 4926, 96489,
    143075, 30573, 32557, 34356, 12588, 86687, 48181, 62784, 175747, 154753, 188381, 4416, 5062,
    77774, 95378, 111996, 152693, 112028, 119294, 218267, 37155, 61851, 315238, 317475, 129484,
    132228, 269454, 184643, 164163, 319363, 87793, 105886, 290847, 311771, 85051, 172820, 308637,
    305340, 88093, 327717, 67575, 195410, 136513, 234137, 297332, 255603, 223320, 263568, 306727,
    202131, 156055, 251700, 69480, 19591, 99916, 99927, 212477, 128038, 231378, 123702]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [47078, 20193, 32762, 25457, 79167, 79623, 33419, 116, 249733, 181880, 33321, 29144, 214118,
    1508, 224116, 52768, 1567, 95986, 104567, 171966, 124033, 246134, 12985, 96247, 9224, 25941,
    29430, 27394, 1333, 52764, 76848, 33771, 219321, 274193, 173808, 39992, 48748, 123888, 271453,
    2410, 151492, 248149, 10539, 146190, 204760, 71956, 208172, 11295, 268553, 212998, 97259,
    183773, 175888, 218308, 257791, 105763, 319205, 319145, 251113, 234116, 90122, 328148]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [217011, 47078, 20265, 277969, 20193, 79167, 35565, 49450, 8097, 33419, 32762, 91150, 79623,
    168002, 28486, 249739, 25457, 154042, 70109, 33424, 214118, 1107, 181880, 33321, 29144,
    171966, 131183, 246134, 76092, 138217, 29430, 145385, 1333, 52764, 76848, 228871, 91234,
    224274, 120461, 2410, 151492, 10539, 146190, 208172, 11295, 224644, 143096, 183773, 175888,
    87547, 251113, 234116, 174559, 90162]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [217011, 25236, 47078, 20265, 277969, 184035, 79167, 33419, 49450, 35565, 91150, 28486, 249739,
    52105, 25457, 33424, 70109, 8145, 35654, 70173, 45979, 33321, 36205, 171966, 175257, 131183,
    246134, 59192, 76092, 71093, 84874, 52764, 228871, 91232, 224274, 120461, 222393, 271453,
    77242, 248149, 248711, 12722, 37179, 161799, 174559, 90162, 47051, 323716]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [217011, 20265, 277969, 184035, 25457, 49450, 163169, 32762, 91150, 32688, 28486, 35149, 47598,
    81941, 8145, 33424, 70109, 8394, 70173, 52105, 33321, 29083, 35654, 85179, 27700, 163297,
    29144, 104567, 171966, 175257, 246134, 62842, 95819, 59192, 76092, 71093, 59935, 156433,
    60537, 173808, 91234, 120461, 222393, 271453, 253479, 11419, 137359, 197679, 12722, 63536,
    55464, 4601, 124570, 290361, 182789, 234116, 90122, 174559, 90162, 328148, 303430]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [36308, 84740, 203122, 8121, 31656, 25358, 66, 58960, 26310, 51623, 58997, 109765, 8206, 154027,
    76650, 25342, 51790, 35149, 74586, 59243, 20388, 95485, 142198, 26021, 214118, 59272, 39370,
    81941, 74600, 48368, 150850, 52531, 222627, 20341, 51883, 29083, 20745, 136060, 20301, 31788,
    141207, 85171, 46223, 171871, 137999, 116087, 36205, 277682, 110089, 151114, 189852, 45941,
    168336, 198660, 33321, 29144, 59999, 151168, 1551, 59593, 91354, 25976, 197064, 29581, 74800,
    74829, 36601, 53130, 8951, 85592, 52768, 1567, 122339, 228368, 151952, 199471, 297688, 50059,
    224530, 111416, 169329, 137359, 175747, 253456, 62842, 4601, 96247, 52394, 10054, 9224,
    173770, 168819, 10896, 138274, 77949, 2067, 196385, 95216, 33697, 83529, 2182, 222393, 110711,
    241916, 94536, 271453, 110747, 146156, 29030, 61504, 47761, 33723, 75414, 61599, 23254,
    185152, 63125, 54816, 12053, 228974, 217197, 156705, 137280, 72257, 41046, 76331, 104938,
    100709, 232311, 147707, 117449, 5126, 185989, 76835, 116317, 232075, 27700, 228314, 92565,
    22329, 266287, 196413, 266414, 240988, 206777, 237590, 203583, 231464, 54453, 40205, 122377,
    30139, 276510, 248149, 30207, 85924, 229325, 96166, 10749, 224559, 185788, 71988, 214419,
    36157, 296906, 93648, 117136, 37493, 97259, 23481, 123206, 204689, 87261, 4137, 249516, 46429,
    183773, 253405, 147338, 4416, 55464, 4463, 141681, 147391, 41530, 152693, 118649, 138851,
    260743, 12985, 124570, 112721, 112736, 228510, 88338, 310259, 242736, 75677, 88382, 252476,
    281935, 222777, 56463, 226199, 15681, 276839, 320834, 325254, 84405, 66790, 220517, 196695,
    271352, 120968, 92091, 177299, 143345, 153321, 316835, 226392, 293434, 292863, 303184, 305496,
    73759, 299424, 67575, 95433, 170849, 195410, 95445, 247170, 323351, 210083, 234137, 143443,
    247369, 288543, 127140, 90122, 263568, 306727, 328148, 269184, 321100, 293704, 99053, 253629,
    321162, 213267, 115171, 312337, 192508, 196244, 153825, 99916, 296780, 212477, 314184, 231388]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [20099, 28292, 38691, 49, 203145, 47096, 20193, 145122, 92301, 116, 118949, 8491, 140, 28568,
    20272, 102368, 248223, 80444, 91123, 249733, 198001, 79167, 266588, 76747, 212484, 145671,
    224116, 32909, 93085, 21077, 207949, 71685, 85455, 156994, 31688, 31913, 47435, 52625, 103086,
    76848, 70494, 52286, 276483, 282840, 190592, 35969, 212139, 86327, 217531, 151710, 111889,
    60015, 247960, 49980, 1463, 91340, 20832, 52764, 60421, 180755, 118200, 93571, 3309, 72583,
    194410, 86219, 37204, 131552, 95312, 110860, 41645, 53656, 199227, 253479, 268553, 199508,
    131618, 34156, 229386, 237715, 104759, 34356, 269367, 12868, 152713, 3016, 5158, 22138, 56185,
    56290, 246891, 223774, 76409, 275056, 266137, 228606, 251113, 309193, 161809, 162102, 202430,
    310645, 270923, 315757]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [69872, 25457, 51571, 20193, 25481, 118600, 8491, 32762, 118152, 92988, 59158, 150912, 52544,
    116, 140, 91123, 70274, 8852, 249733, 33273, 59463, 59564, 266588, 51946, 85249, 59657, 71046,
    94434, 217103, 39535, 224116, 47434, 103086, 276699, 93085, 11743, 219421, 198001, 60015,
    38867, 116367, 52656, 282840, 11295, 169060, 62116, 181534, 32557, 122181, 22138, 46190,
    39546, 59572, 91340, 20832, 52764, 85455, 74745, 76848, 118200, 93571, 3309, 77073, 22378,
    266612, 243940, 190592, 95312, 199227, 155270, 253479, 191214, 116498, 268553, 111373, 163613,
    55917, 36986, 30308, 237715, 240164, 34356, 86687, 172615, 154753, 246175, 182229, 37771,
    55624, 152713, 296746, 42842, 321920, 311078, 262294, 246891, 223775, 16163, 76409, 275056,
    266137, 129221, 126480, 251113, 136513, 234116, 202131, 202430, 310645, 154483, 276348]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [35092, 20124, 92301, 140, 69938, 150912, 20274, 25481, 59564, 59657, 173678, 59192, 47261,
    32688, 116013, 145141, 212484, 70173, 52105, 76092, 39535, 93085, 156433, 521, 288305, 52656,
    271240, 22764, 219421, 111996, 207949, 71685, 91340, 144983, 120461, 172259, 37204, 165525,
    129859, 243948, 41645, 228340, 253479, 100329, 35969, 219684, 55306, 63324, 214373, 107921,
    32557, 34356, 86687, 111889, 87096, 207019, 12868, 22138, 136513, 297332, 174539, 202131,
    315740]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [20124, 28292, 51571, 203145, 49, 35854, 47096, 94364, 25481, 92301, 116, 20274, 118949, 118600,
    51838, 59192, 28455, 8491, 28568, 80436, 70274, 35654, 120314, 248223, 249733, 31688, 70173,
    79167, 76747, 217103, 59657, 150912, 92988, 266588, 171797, 59564, 207949, 39535, 47435,
    310108, 22378, 59158, 168673, 240921, 71685, 155207, 50011, 271240, 169005, 111889, 154771,
    145671, 59719, 47355, 20832, 118200, 3309, 242142, 172259, 37204, 243948, 95312, 41645, 35969,
    86327, 30308, 248713, 224742, 63324, 34356, 272372, 87096, 12868, 37864, 119072, 139906,
    229792, 319122, 246891, 213749, 275056, 266370, 255070, 187434, 126886, 244539, 161809,
    270923, 173583, 227940, 315740, 128967]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [31656, 8121, 92301, 25292, 84740, 35104, 20124, 25358, 66, 69938, 123727, 51571, 76650, 8206,
    154027, 51790, 20301, 35149, 51623, 51804, 49450, 20265, 25481, 168026, 51156, 245, 144390,
    76936, 70109, 198498, 70216, 20388, 20341, 318, 428, 8449, 94434, 35654, 95139, 59158, 32723,
    118600, 70173, 26027, 104136, 59192, 95819, 29083, 589, 76783, 224085, 85179, 33519, 52105,
    229186, 59564, 79587, 59512, 188998, 32284, 25855, 59243, 59280, 163169, 168673, 157494,
    39370, 121703, 178979, 70053, 166502, 74829, 59572, 84847, 168819, 59999, 116317, 35232,
    60465, 27700, 123880, 8951, 85451, 196329, 277682, 110167, 33263, 36191, 156433, 102731,
    52941, 76972, 145695, 70728, 207996, 277475, 47397, 234909, 168336, 21420, 25976, 85592,
    96052, 253922, 154351, 52252, 39725, 10054, 52603, 217979, 45941, 168787, 70855, 91354,
    198660, 283221, 116111, 135318, 145594, 75130, 116087, 151114, 9183, 52327, 259544, 71724,
    60715, 157693, 75173, 131278, 145696, 3267, 21772, 138274, 138293, 196385, 155207, 71272,
    119861, 108844, 96166, 154741, 61145, 163525, 60674, 124582, 157701, 258761, 142529, 144595,
    40435, 41178, 154867, 173808, 29468, 91234, 102780, 104567, 110444, 77073, 40465, 137083,
    120461, 110711, 271240, 248149, 47761, 91567, 96156, 229325, 30209, 23254, 235064, 299017,
    175331, 199266, 280482, 257285, 174005, 12845, 146589, 139061, 4577, 4601, 138851, 103539,
    124122, 71657, 317848, 72384, 258720, 219300, 240196, 279289, 216290, 141471, 60858, 10842,
    1754, 3252, 166192, 53229, 110595, 151952, 72611, 222393, 118691, 37204, 172274, 241916,
    216388, 189978, 237590, 271453, 75384, 54467, 213664, 129353, 29589, 122377, 157660, 85675,
    249631, 109575, 120529, 85924, 107591, 131440, 26237, 40590, 208268, 185788, 123967, 224411,
    72696, 100846, 307458, 228974, 62217, 86485, 252704, 3808, 192881, 46132, 219692, 79997,
    260423, 152232, 63324, 33901, 179293, 4137, 266712, 136256, 13960, 79914, 302869, 117333,
    179156, 81127, 92775, 224918, 168877, 121656, 111203, 147391, 147707, 108646, 208252, 119072,
    13772, 124570, 39959, 82483, 48748, 74776, 11782, 30118, 206777, 116432, 144499, 243948,
    287169, 229540, 41645, 228340, 155270, 45872, 265558, 224449, 191455, 214419, 205075, 185152,
    111416, 181534, 167211, 62174, 30332, 2473, 230839, 163626, 116586, 109599, 224623, 173901,
    105097, 163903, 41728, 232404, 37493, 248319, 30431, 97259, 105138, 23548, 204864, 13360,
    117278, 138696, 112360, 199093, 237758, 26872, 199121, 4260, 100950, 208314, 12481, 223089,
    222456, 83293, 143075, 172586, 22764, 169107, 152499, 139025, 48181, 111889, 168887, 4463,
    36826, 37155, 302944, 83033, 47756, 71373, 23085, 121518, 166720, 136769, 62079, 111372,
    214316, 103182, 35336, 11419, 269298, 296906, 124307, 229386, 137016, 3591, 192841, 86573,
    13310, 29376, 121520, 97423, 151654, 12439, 152485, 128373, 246275, 34356, 71617, 120844,
    37823, 49123, 158852, 306301, 64062, 124992, 306764, 232599, 290343, 129484, 298676, 319459,
    278208, 132252, 175938, 324732, 314672, 272288, 200130, 208821, 239577, 64655, 64690, 284313,
    147739, 179404, 78381, 81315, 186397, 311634, 108142, 323986, 5410, 105993, 274433, 186435,
    304356, 109179, 139452, 256883, 314736, 225582, 98434, 256717, 220062, 137511, 148015, 220071,
    141870, 106163, 232959, 242503, 254374, 280725, 238157, 141884, 280747, 132926, 273989,
    308636, 125392, 65911, 65954, 321955, 88075, 216578, 300417, 167550, 253892, 266989, 170198,
    212194]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [222622, 236009, 181247, 73595, 37953, 122704, 139906, 296024, 309543, 266107, 179622, 170442,
    122233, 88505, 66465, 42871, 262152, 181278, 233430, 6279, 328318, 274760, 299726, 259821,
    319122, 276839, 320834, 84399, 130068, 205414, 120900, 287797, 294166, 272710, 315853, 137663,
    235413, 326397, 236362, 142002, 66790, 310632, 213016, 289977, 37981, 193083, 314851, 277367,
    220517, 187159, 311078, 92091, 246891, 88740, 223043, 177299, 203933, 16217, 149042, 88920,
    247050, 38087, 285585, 292863, 143371, 239674, 136146, 7117, 67415, 302907, 305488, 56949,
    255031, 218388, 269966, 73759, 177425, 262365, 182789, 89493, 161569, 286177, 121570, 210032,
    306084, 255216, 261441, 257411, 207287, 303241, 247286, 136513, 234137, 264808, 292341,
    297332, 309206, 258432, 121194, 263568, 215658, 76539, 90159, 189641, 117831, 284083, 142116,
    279931, 180544, 268193, 215757, 76597, 321658, 303368, 134777, 33146, 141139, 243555, 313893,
    68813, 270659, 162286, 190338, 18433, 221228, 99368, 101953, 326443, 215977, 213842, 95458,
    293820, 44913, 213857, 205839, 108408, 34955, 321996, 322795, 288888, 178306, 286347, 18986,
    284155, 310368, 202797, 49746, 285757, 197884, 213999, 230656, 123402, 253108, 323591, 213463,
    69373, 302937, 279029, 165341, 303430, 313276, 150413, 210940, 99916, 247845, 99996, 162985,
    102535, 135267, 128967, 231388, 31635]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [203122, 69953, 25425, 58997, 58974, 74586, 204096, 20274, 82741, 35587, 28375, 27317, 35129,
    28396, 228184, 70257, 49935, 31688, 118661, 93268, 70274, 102555, 32688, 142198, 82236, 51667,
    31788, 75906, 20708, 26310, 39223, 118522, 36381, 207911, 141207, 79609, 20500, 248223, 20364,
    20734, 52024, 228314, 510, 223961, 82811, 59544, 51883, 52065, 76092, 118184, 240921, 547,
    36366, 168054, 9735, 20745, 74724, 232075, 150845, 36429, 224140, 1386, 46232, 31824, 47261,
    28455, 25609, 48510, 70785, 1199, 156697, 118964, 75886, 239918, 180808, 189852, 154771,
    249178, 151176, 27690, 59719, 165796, 110089, 79956, 150850, 39535, 60434, 36205, 228272,
    93549, 71199, 52394, 25996, 230698, 310108, 224184, 203276, 60255, 189867, 21442, 124146,
    60724, 194224, 83920, 59657, 45792, 1051, 151206, 52768, 80560, 75149, 246205, 143054, 301024,
    173798, 145764, 224421, 95300, 242142, 147490, 39933, 266414, 204178, 26670, 257682, 152201,
    199863, 117136, 93680, 72848, 279528, 72332, 206690, 105469, 259648, 152693, 12868, 30627,
    41156, 91479, 165692, 137228, 35296, 145999, 165741, 189049, 36210, 266287, 120386, 51359,
    156765, 75375, 248595, 29581, 217514, 3555, 237603, 100391, 169329, 29745, 135872, 4879,
    37439, 107825, 278141, 224494, 62327, 46326, 107672, 214373, 4040, 259607, 249516, 50093,
    77664, 143657, 152397, 63464, 83762, 80773, 72964, 111807, 221778, 62784, 62816, 253456,
    147686, 61830, 259641, 141681, 208396, 32564, 151095, 9059, 1551, 100416, 10079, 131153,
    311375, 143056, 77949, 77464, 297688, 29222, 83529, 2182, 216323, 144983, 172259, 11802,
    94540, 203583, 165851, 129859, 285102, 53026, 29010, 26608, 212571, 30139, 152103, 276510,
    75414, 10749, 230911, 119137, 112152, 105016, 36986, 30308, 144512, 221754, 96454, 182056,
    158560, 37023, 230719, 96489, 23481, 37556, 53983, 13314, 36226, 79421, 55322, 163946, 259627,
    61667, 232476, 97402, 102152, 100986, 186117, 117420, 139008, 248745, 47682, 280271, 232311,
    51046, 83349, 41530, 37788, 37807, 169180, 12985, 11640, 236206, 105593, 208802, 225332,
    176027, 316518, 167410, 248002, 191615, 219197, 137472, 274489, 278288, 147947, 318894,
    200403, 207517, 108242, 108262, 14884, 311771, 298394, 65941, 258939, 246609, 160051, 258024,
    194731, 263110, 296170, 328445, 310735, 310259, 262094, 209465, 192104, 322519, 327321, 6502,
    215220, 201079, 311047, 289352, 190833, 126049, 295937, 275795, 113415, 256568, 155657, 43604,
    242917, 121013, 293434, 275150, 299432, 252492, 16962, 165617, 255244, 177521, 326610, 255520,
    127140, 267589, 204019, 215783, 328148, 171441, 326643, 299565, 211745, 304895, 79067, 304205,
    19211, 45304, 319395, 216863, 153825, 212477, 121403, 121422, 135248, 269009]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [36308, 51551, 39155, 165449, 203145, 94364, 51563, 356, 184035, 49, 25307, 58958, 28427,
    141189, 150803, 154514, 51966, 144407, 27379, 27453, 33321, 81941, 240403, 95485, 91163,
    39258, 110114, 192658, 214118, 35223, 740, 79841, 70934, 53130, 47355, 138200, 279991, 50059,
    61026, 36771, 27940, 51838, 32768, 173770, 26077, 71685, 211202, 128233, 60449, 146750,
    205025, 181954, 52673, 59809, 1020, 76835, 144448, 102400, 31793, 70917, 47435, 35892, 11682,
    212104, 199471, 50011, 61504, 247968, 29071, 35969, 55023, 276746, 12351, 137359, 172598,
    87096, 12798, 116713, 112721, 164554, 229792, 27971, 183866, 281055, 187434, 323351, 244539,
    90122, 19948]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [36308, 35092, 51551, 39155, 184035, 165411, 33424, 58958, 51563, 109765, 269025, 109776, 70342,
    33321, 95485, 181867, 91150, 212484, 240403, 145141, 740, 207949, 279991, 81941, 521, 192717,
    26077, 71685, 52656, 75978, 219421, 32768, 1020, 102822, 21157, 211202, 36492, 9477, 240988,
    3574, 35969, 191333, 276746, 107921, 137359, 172598, 11524, 111996, 87155, 183866, 195410,
    323351, 264794, 90122, 174559, 189136, 222587, 256935, 92247, 323716]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [51551, 217011, 74519, 94130, 39155, 39178, 165449, 166044, 198460, 165411, 33424, 192620,
    91150, 8145, 28427, 28359, 154514, 47096, 150803, 79315, 70342, 92988, 224060, 108736, 269025,
    47117, 135850, 118547, 27379, 95481, 60127, 163297, 25660, 70414, 79841, 288305, 192717, 987,
    35943, 47355, 145619, 52656, 166601, 194179, 9265, 75165, 102924, 70869, 33234, 224115, 31793,
    230680, 110002, 70823, 36492, 211909, 82656, 9441, 110114, 36735, 33338, 75978, 163478,
    178998, 61024, 36771, 181954, 137855, 191333, 179100, 185611, 51838, 248638, 36566, 144448,
    102822, 84874, 53124, 9097, 116249, 39517, 180359, 70986, 9568, 26451, 74900, 146750, 29213,
    240417, 205025, 11768, 3574, 71468, 112182, 37390, 199240, 55023, 197950, 185921, 263804,
    248711, 86593, 103364, 290739, 103403, 152287, 32557, 11524, 147346, 241268, 4468, 111996,
    73084, 186155, 159052, 225388, 166876, 309266, 226125, 92013, 311005, 117525, 324057, 293448,
    188730, 275433, 297310, 264794, 89974, 294216, 90076, 48255, 174559, 256931]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [51551, 217011, 74519, 94364, 165449, 25307, 8165, 166044, 356, 35565, 49, 198460, 20320, 35516,
    28427, 47117, 47096, 28359, 27453, 51708, 141189, 150803, 108738, 91150, 70414, 59679, 655,
    33321, 20457, 224060, 27379, 39258, 154514, 81941, 102400, 235877, 110114, 33338, 25660,
    79841, 224115, 70934, 61026, 36771, 102924, 48327, 51838, 288305, 32768, 144448, 52853,
    110002, 71685, 39559, 987, 35943, 36492, 138200, 29127, 214189, 163478, 72475, 212104, 205025,
    112184, 179100, 192658, 248638, 36566, 77363, 1020, 76835, 48470, 47355, 70823, 20893, 194189,
    9568, 52455, 74900, 11682, 146750, 131199, 29190, 33352, 50011, 219161, 61504, 3574, 13206,
    242056, 263804, 12236, 193360, 276746, 86593, 236796, 103364, 12351, 156705, 147346, 152680,
    208708, 290847, 56613, 324057, 201278, 187183, 263533, 270310, 89974, 294216, 134577, 153666,
    322169, 321879, 262837, 35041, 100072]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [35092, 69872, 51551, 217011, 39155, 58958, 69953, 8145, 25425, 277969, 184035, 74586, 165411,
    192658, 39178, 35129, 204096, 28396, 33424, 35565, 28486, 92988, 8629, 28375, 20500, 154515,
    269029, 32688, 51667, 93015, 192620, 59033, 212484, 288305, 36429, 91150, 118522, 150845,
    47117, 95481, 70257, 70274, 59657, 60129, 287527, 26310, 31882, 33273, 248638, 9265, 47598,
    36381, 192717, 70823, 235877, 36735, 25609, 228315, 151206, 38867, 76946, 52656, 166601,
    180359, 70986, 93386, 39535, 52921, 102822, 145619, 36492, 116249, 9441, 75978, 2337, 51210,
    137855, 112182, 191333, 179100, 253456, 241268, 259648, 218261, 59179, 92410, 21650, 27394,
    92807, 84874, 9097, 122334, 9477, 83406, 75165, 87198, 144091, 22990, 74900, 145764, 266414,
    240988, 156765, 203583, 151277, 29010, 3574, 23135, 240994, 253477, 116489, 196938, 112150,
    105016, 212609, 157985, 48903, 4879, 197950, 278141, 248711, 62784, 62816, 219421, 11524,
    197679, 12722, 147686, 51046, 152693, 119294, 41156, 14292, 98062, 94775, 195410, 294216,
    255603, 174559, 44709, 256931, 212477, 128038, 269009, 323716]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [25236, 51563, 58974, 25794, 31765, 70342, 223961, 181867, 109776, 108764, 27690, 230698,
    279991, 36205, 70655, 102924, 740, 45792, 32768, 1020, 39667, 70785, 211202, 52768, 25996,
    138534, 165851, 77242, 152085, 30139, 241947, 26689, 32557, 188381, 77774, 200166, 127140]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [25236, 47078, 140, 51563, 118152, 82236, 25794, 31765, 27317, 141165, 108764, 109776, 36205,
    181867, 131183, 79167, 79194, 217490, 45792, 32768, 1020, 116365, 1661, 39517, 70478, 276699,
    228871, 70641, 138534, 77242, 156945, 21919, 45905, 112192, 102924, 32557, 188381, 208354,
    77774, 72379, 37179, 269454, 159233, 290847, 48255, 202131]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [25236, 118152, 74701, 25794, 47096, 168002, 27317, 108764, 223961, 79194, 109776, 253519,
    198648, 240189, 28578, 9877, 228871, 70655, 131183, 163377, 72379, 217490, 45792, 151229,
    116365, 1627, 1661, 240113, 9568, 276699, 9493, 245907, 77242, 26689, 224590, 112192, 102924,
    32557, 248745, 77774, 208396, 112672, 37799, 73084, 37179, 159233, 31384]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [25236, 58974, 47096, 223961, 70342, 27317, 230698, 28455, 253519, 198648, 27690, 52768, 25996,
    36205, 102924, 27379, 228184, 25660, 45792, 116365, 1661, 9568, 189049, 245907, 165851, 77242,
    30139, 152103, 37390, 37439, 32557, 188381, 208354, 77774, 208396, 37807, 73084, 159233,
    48255, 127140, 121403]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [51551, 217011, 74519, 47078, 94130, 8145, 25425, 47096, 198460, 35565, 165449, 277969, 192658,
    25785, 74701, 168002, 204096, 115924, 49935, 192620, 8349, 47117, 70257, 8267, 70274, 150907,
    33424, 79609, 91150, 28375, 82741, 510, 224060, 20379, 28427, 118522, 203195, 50789, 52065,
    26310, 145204, 231196, 8629, 27317, 27379, 269029, 39381, 240921, 36366, 100261, 8607, 35587,
    20502, 108736, 95481, 79664, 29097, 150845, 36429, 31688, 189186, 28508, 118547, 150850,
    100731, 194179, 150803, 60127, 228315, 70823, 1661, 60255, 118964, 228272, 52225, 25660,
    59657, 48510, 39848, 92432, 82656, 52455, 9265, 248638, 85338, 53124, 987, 52660, 74745, 9368,
    95202, 60434, 223961, 224140, 39535, 198648, 60008, 21650, 52409, 31912, 145619, 36492,
    116249, 77123, 1627, 28739, 39517, 808, 235877, 104477, 246008, 131085, 83406, 237577, 77949,
    29185, 112117, 102924, 197950, 93680, 185611, 25609, 76092, 36566, 77363, 92410, 102822,
    84874, 240189, 9097, 76946, 116365, 60129, 70986, 211909, 165692, 9568, 75978, 9493, 143046,
    163478, 83123, 143777, 178998, 86163, 104188, 1772, 95300, 131199, 205025, 36771, 39933,
    156765, 219161, 240994, 166559, 184345, 257682, 152201, 85965, 11345, 137855, 86451, 277345,
    185925, 278141, 224494, 97294, 103355, 13314, 214468, 290739, 244767, 224811, 37685, 241268,
    51046, 41156, 59179, 224115, 230680, 48470, 145413, 39559, 1443, 91475, 25753, 9196, 9441,
    84850, 94196, 284621, 166612, 72475, 26451, 145764, 100626, 110559, 143056, 2067, 29222,
    242142, 50947, 29564, 30096, 77242, 246350, 3555, 3574, 53063, 61135, 79400, 222414, 155004,
    13042, 269041, 218228, 208184, 166736, 54720, 138602, 208273, 112182, 191333, 112192, 229366,
    93122, 199240, 131633, 144512, 48903, 4879, 37439, 242056, 55023, 86536, 143808, 107825,
    230705, 189816, 2693, 86948, 37556, 204319, 55187, 108950, 62357, 214373, 152287, 32557,
    33951, 62784, 158479, 208396, 71611, 72332, 32430, 231358, 55581, 152680, 37807, 218261,
    73084, 186155, 23754, 225134, 302994, 325154, 249312, 287563, 316397, 261950, 250307, 226125,
    311005, 317571, 56574, 56584, 125981, 235387, 324057, 291139, 170693, 293448, 269936, 271629,
    277642, 57010, 188730, 272944, 184881, 17410, 264794, 89974, 294216, 149702, 90076, 44709,
    294400, 136196, 31384, 267672, 323211, 68820, 328855, 299565, 227421, 68956, 247524, 234402,
    305896, 162457, 216005, 234417, 181430, 291278, 134942, 255878, 196103, 239267, 19884, 69743,
    150617, 288236]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [74586, 165411, 58974, 20708, 93268, 70414, 69953, 207911, 92327, 31882, 28396, 79841, 47598,
    28455, 51966, 82866, 52394, 224176, 29127, 118309, 135872, 36381, 568, 93386, 151095, 33234,
    230698, 36735, 180808, 117136, 198700, 151176, 166601, 9877, 33338, 47261, 124146, 308517,
    189049, 77442, 36210, 173915, 266414, 30173, 230911, 317467, 80750, 208236, 11640, 181040,
    248002, 88425, 88487, 215220, 173406, 136930]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [69872, 25236, 74586, 165411, 266589, 35129, 93268, 28396, 31882, 52022, 47598, 76715, 228871,
    135872, 79194, 115886, 36381, 151206, 36735, 37179, 217490, 33273, 8814, 45792, 48553, 166092,
    8980, 38867, 122334, 188970, 9877, 231281, 194159, 135392, 36214, 163377, 51210, 100329,
    157985, 72117, 152544, 77774, 11640, 302091, 173406]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [69872, 266589, 70414, 35515, 92327, 79841, 91122, 31882, 120426, 25986, 47598, 76715, 188970,
    231281, 36381, 70372, 77388, 9877, 36735, 33338, 107443, 20443, 8814, 93386, 198700, 101682,
    52652, 38867, 122334, 96283, 194159, 135392, 36214, 173915, 163377, 30173, 79379, 199216,
    224595, 157985, 208236, 181040, 6332, 56838, 260024, 173406]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [38691, 58974, 70414, 20708, 28359, 92327, 27453, 79841, 91122, 135781, 28594, 25986, 47598,
    28455, 51897, 51838, 33234, 70783, 138153, 70372, 52394, 141262, 151176, 35943, 230698, 77388,
    110124, 9877, 36735, 33338, 180808, 29127, 107443, 94508, 32770, 144448, 22991, 194159, 36214,
    173915, 30173, 172325, 317467, 97338, 80750, 175499, 35351, 12351, 41098, 208236, 175761,
    199386, 166876, 319805, 6332, 305884, 173406, 270823, 150073]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [51551, 217011, 74519, 203122, 8145, 165449, 198460, 47096, 35565, 166044, 58974, 20274, 25785,
    8349, 82236, 32688, 70274, 28359, 47117, 79841, 28427, 192658, 82741, 51838, 70257, 91150,
    27453, 28375, 224060, 92327, 70414, 31688, 150803, 27379, 79609, 29097, 240921, 95481, 223961,
    108736, 547, 248223, 35587, 27317, 510, 189186, 36366, 154514, 81941, 135781, 245626, 150850,
    20979, 987, 185611, 655, 857, 235877, 110124, 180808, 59657, 119825, 28455, 141262, 60127,
    84874, 35943, 47355, 60434, 33338, 52455, 248638, 100731, 151176, 33234, 27690, 145619, 77150,
    221559, 204570, 9790, 118966, 29127, 25660, 20745, 77363, 48510, 52853, 110002, 59719, 212516,
    36492, 116253, 9368, 194179, 224176, 205025, 118235, 26077, 95202, 82656, 143046, 39933,
    40104, 102924, 158568, 93680, 37685, 63534, 224140, 52394, 144448, 9059, 224115, 230680,
    145413, 204131, 9196, 28739, 180359, 165692, 214189, 163478, 50933, 22991, 50202, 77949,
    245688, 36771, 242142, 173915, 266414, 224731, 156765, 219161, 3555, 30173, 257682, 181954,
    100391, 155004, 136328, 137855, 179100, 37439, 166755, 242056, 12136, 278141, 12236, 224494,
    230500, 80750, 12351, 55424, 33950, 11524, 12722, 138448, 208396, 72332, 30603, 4546, 175761,
    73043, 259648, 12868, 36566, 154781, 48470, 39559, 1443, 74745, 9568, 224522, 92549, 74900,
    100626, 104188, 1772, 11682, 143056, 131199, 36210, 29222, 33352, 144983, 51359, 165851,
    246350, 71876, 152085, 53026, 212571, 3574, 184345, 79400, 85965, 269041, 218228, 208184,
    166740, 194289, 86451, 229366, 86477, 48903, 63175, 163884, 37023, 3831, 92614, 263796,
    248711, 230719, 2693, 86948, 63267, 13314, 86593, 46328, 214468, 103364, 214373, 244763, 4040,
    224811, 152287, 32557, 156705, 62816, 245491, 93793, 37097, 147346, 61830, 41098, 208236,
    4468, 87122, 101036, 231358, 55581, 199386, 152680, 41807, 73084, 11640, 23752, 325154,
    125182, 144761, 265298, 248002, 317049, 249312, 309266, 92013, 143300, 6502, 324057, 215220,
    43604, 187183, 82581, 295365, 263533, 244481, 293434, 290017, 188730, 272944, 313726, 17410,
    264794, 294216, 255512, 255520, 134577, 48255, 127140, 202061, 291244, 174545, 90135, 149854,
    127277, 227421, 234402, 173406, 305898, 245376, 288907, 256931, 135169, 153919, 100072,
    298531, 196295]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [204282, 49, 94130, 25307, 20457, 35516, 20500, 8165, 25833, 69953, 49935, 20334, 76734, 51667,
    118661, 26310, 74598, 28706, 232079, 102400, 79664, 25996, 228272, 141189, 25609, 150845,
    32770, 102847, 70823, 282542, 145764, 146750, 112184, 117136, 54931, 77558, 47599, 192725,
    92396, 1393, 228314, 52768, 20893, 101746, 145999, 137090, 30179, 100823, 135872, 107825,
    236796, 282753, 55322, 78175, 62784, 249940, 105393, 208708, 225332, 263958, 233405, 192104,
    56613, 273663, 270764, 153825]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [25425, 25307, 94130, 39178, 168002, 69953, 8165, 74701, 20334, 51667, 74586, 28396, 93268,
    192620, 20500, 92988, 118522, 204096, 165411, 49935, 33424, 203195, 118547, 36429, 25369,
    26310, 231196, 145204, 8267, 118661, 76734, 269025, 102400, 70823, 36381, 20708, 150845,
    198648, 60008, 228315, 25996, 228272, 253519, 52768, 211909, 92432, 143777, 178998, 112117,
    135872, 117136, 41156, 79664, 52065, 151095, 53124, 76946, 70986, 9493, 101746, 26451, 145999,
    61024, 241408, 208273, 191333, 199240, 55023, 107825, 37556, 290739, 62784, 253456, 111996,
    152693, 250307, 311005, 293448, 90076, 136196]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [204282, 25307, 94130, 168002, 47078, 8236, 20334, 91122, 192620, 33424, 8165, 118522, 118547,
    28594, 74701, 8267, 39381, 49935, 26310, 231196, 76734, 52065, 102400, 10000, 138153, 150845,
    198648, 25986, 237577, 47599, 79664, 32770, 60008, 39848, 70823, 116365, 77123, 1627, 211909,
    282542, 131085, 228272, 72475, 143777, 178998, 112117, 59179, 25609, 70783, 53124, 76946,
    70986, 110238, 101746, 3181, 145764, 30179, 166559, 100823, 208273, 191333, 143808, 37556,
    290739, 62784, 250307, 88425, 311005, 56615, 215520, 68310, 68956, 247524, 305884, 270764]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [204282, 49, 94130, 25307, 47078, 8236, 20334, 35516, 8165, 25833, 192703, 10014, 74701, 8267,
    74598, 231196, 28706, 136059, 144180, 118661, 76734, 138153, 25714, 60008, 59258, 36630,
    232079, 102400, 1619, 25986, 228272, 237577, 79664, 288309, 32770, 70823, 211909, 282542,
    112184, 86017, 54931, 62342, 282753, 47599, 25608, 192725, 92396, 70783, 1479, 91479, 21536,
    240189, 116815, 20893, 70986, 280376, 145999, 137090, 30179, 96372, 100823, 208273, 191333,
    100901, 212626, 77558, 244031, 78175, 249940, 105393, 132196, 250307, 88425, 233405, 56613,
    215520, 270764]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [25307, 92301, 25294, 217010, 203122, 58960, 35565, 47096, 49, 25368, 70027, 102555, 25390,
    142198, 27379, 118661, 245, 141189, 198487, 236035, 27453, 150803, 70216, 20457, 28359, 76679,
    49540, 203203, 74709, 74598, 81941, 20424, 79841, 51838, 28453, 32723, 20500, 49498, 29097,
    79609, 25833, 173662, 39488, 25620, 85179, 36366, 85291, 244401, 8668, 47703, 192725, 48510,
    102414, 151168, 85451, 32284, 25669, 168675, 51967, 20745, 655, 52105, 59564, 59385, 25741,
    154514, 138215, 28683, 25941, 121703, 9059, 118235, 171819, 92488, 91479, 50139, 33234,
    141292, 60465, 1393, 232079, 166502, 91313, 47355, 59752, 151188, 154781, 92396, 1549, 131111,
    52531, 196986, 76835, 1443, 9196, 28739, 20893, 235883, 76983, 168054, 9735, 192776, 277682,
    198660, 28778, 80436, 191159, 137933, 214155, 180808, 198791, 48470, 25996, 310108, 224184,
    60434, 145509, 39725, 288246, 60362, 217207, 35943, 138200, 204584, 59719, 60421, 184086,
    70934, 11682, 212104, 54365, 205025, 216891, 50963, 216388, 71387, 48793, 26603, 259520,
    35923, 26608, 197042, 151995, 36781, 2182, 246078, 266414, 26547, 271240, 165851, 152085,
    285102, 53026, 266649, 198098, 29571, 1865, 229540, 261098, 232048, 169022, 204178, 120529,
    154078, 52816, 80560, 214189, 258761, 71775, 181976, 142240, 311361, 100495, 194224, 3267,
    21751, 172214, 11070, 40469, 33352, 180406, 246083, 48764, 71342, 51359, 34027, 144499,
    110841, 276510, 61135, 156774, 229325, 224411, 54661, 175319, 75429, 112152, 97058, 169329,
    240942, 100901, 212626, 237742, 30440, 224824, 51172, 239442, 102152, 199338, 130596, 175712,
    10079, 72435, 137169, 288993, 22991, 92508, 145999, 234925, 279489, 124592, 263735, 218555,
    3555, 30139, 53624, 248288, 40590, 30209, 75414, 26240, 110983, 155004, 230911, 265554,
    136328, 219713, 91613, 237096, 105041, 62149, 229386, 2473, 93464, 78046, 239481, 3617, 79979,
    158568, 54931, 251925, 2631, 182149, 124098, 224742, 206155, 55968, 232422, 276759, 286382,
    13314, 205093, 236796, 63303, 78120, 282753, 244763, 175506, 117254, 194318, 263430, 12351,
    163944, 61667, 252779, 96603, 108979, 111691, 236968, 180979, 80775, 100986, 4410, 186117,
    167256, 124518, 62661, 33950, 203447, 78252, 37757, 169195, 11628, 1974, 216290, 145696,
    207176, 3252, 175417, 1772, 49600, 10166, 96166, 166740, 54747, 165764, 36159, 29352, 230837,
    214443, 221754, 119213, 12098, 131662, 240164, 169101, 222664, 276380, 193360, 244031, 276746,
    53983, 124414, 128433, 225004, 30467, 54024, 179133, 199266, 46326, 103390, 146371, 199135,
    191421, 63464, 242218, 224859, 182310, 248745, 156705, 86639, 283550, 311608, 122181, 311393,
    164007, 272372, 62816, 175747, 111889, 27940, 104890, 112546, 145929, 48697, 279528, 41098,
    274258, 83349, 208396, 87122, 4577, 180307, 23692, 13711, 41839, 63699, 155390, 249713, 37864,
    119072, 13772, 61851, 192829, 258720, 248666, 61244, 131440, 124095, 119194, 183727, 204689,
    29877, 80928, 182192, 102996, 87289, 83219, 120575, 97423, 175682, 4330, 249608, 101036,
    105469, 37771, 97728, 55624, 138873, 228298, 297738, 261714, 261739, 139184, 315781, 268828,
    281651, 166842, 246400, 184159, 225250, 185228, 312461, 14275, 221861, 225299, 274332, 265298,
    223731, 200201, 282581, 290538, 293132, 207482, 256074, 302300, 249312, 322702, 323994,
    263958, 311482, 280617, 139437, 278272, 232879, 14764, 250114, 318894, 186477, 264084, 257587,
    148015, 244889, 30952, 316093, 290251, 106185, 108242, 232966, 106221]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [32620, 5728, 254374, 14884, 194731, 322088, 164506, 24207, 213170, 233327, 56300, 285216,
    303933, 160355, 194844, 242774, 279617, 118814, 143300, 284396, 56412, 299101, 233405, 42871,
    274718, 282817, 274760, 82566, 321402, 316175, 319122, 56584, 294166, 274826, 272710, 201034,
    324057, 313545, 215220, 56739, 66790, 142480, 318215, 250546, 326413, 6781, 287854, 192241,
    126127, 201229, 155636, 322118, 66956, 155657, 43604, 196695, 195194, 195204, 261119, 282003,
    143345, 220660, 16176, 286023, 262330, 117601, 293434, 179731, 304014, 92178, 233742, 78655,
    84457, 306062, 248620, 228606, 255031, 187300, 31246, 215350, 67538, 229933, 161104, 89095,
    281034, 57013, 286849, 220733, 122862, 235931, 265943, 251169, 275236, 314335, 195516, 233918,
    326739, 161392, 299471, 134198, 258964, 16870, 209979, 307705, 210014, 308912, 304795, 238831,
    215507, 7435, 128660, 317688, 89513, 266385, 263335, 258345, 255188, 142644, 210060, 283098,
    190197, 153406, 7537, 119473, 7572, 201688, 149316, 233986, 311911, 123525, 222828, 126896,
    134407, 195642, 7693, 34812, 201841, 304067, 68234, 243232, 322153, 279959, 89919, 234137,
    270374, 293627, 282213, 328055, 259258, 149737, 31303, 253034, 127140, 202061, 187856, 117831,
    142138, 149854, 293691, 76562, 315146, 294937, 270471, 322169, 216748, 234252, 215798, 313367,
    119612, 17871, 24813, 234271, 322192, 266071, 129677, 202309, 31410, 278836, 281279, 171244,
    171276, 300076, 31432, 175098, 221130, 247455, 162116, 115144, 297416, 219081, 99126, 243520,
    318714, 103903, 68775, 313163, 282314, 68791, 192392, 293735, 99190, 95594, 190336, 239043,
    127465, 322236, 319569, 262905, 178144, 310534, 215981, 297452, 192444, 81786, 290644, 127755,
    74255, 202787, 324344, 319077, 197884, 123402, 74265, 79808, 46906, 268432, 312096, 183351,
    245376, 189136, 150272, 282471, 74352, 19591, 256935, 294478, 19681, 121422, 69705, 162987,
    251831, 69715, 298531, 326455, 231388, 154315, 100086, 120269, 19948, 156364, 183561, 251866]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [20090, 49424, 20156, 198460, 94364, 20220, 123713, 184421, 76650, 28436, 20274, 115810, 118951,
    35516, 356, 432, 118931, 25785, 197995, 20800, 50739, 48368, 104157, 145174, 80401, 51708,
    31688, 28421, 33448, 35854, 39211, 59258, 115787, 192683, 185594, 203145, 464, 145150, 20388,
    95485, 74655, 70535, 20320, 115857, 39472, 150850, 108738, 701, 198580, 39370, 33435, 59192,
    597, 145256, 123778, 82656, 185615, 70430, 21536, 25971, 9759, 9987, 26421, 144407, 121992,
    130379, 163157, 185048, 248223, 20592, 82811, 189806, 33185, 71210, 206346, 205873, 47435,
    84891, 110124, 9280, 8570, 157540, 293032, 110390, 138226, 75048, 26073, 70708, 60208, 191002,
    151114, 21077, 59809, 1031, 1043, 21122, 46176, 93375, 74854, 228314, 21410, 155207, 95312,
    77276, 77668, 151095, 212081, 35643, 59593, 82427, 145285, 219287, 80819, 124219, 198436,
    29190, 80868, 61026, 230500, 167321, 78101, 80750, 243904, 63384, 152375, 116713, 77817,
    93406, 36601, 84875, 1356, 27588, 39787, 145553, 116815, 1567, 61866, 219314, 60518, 248349,
    154095, 239406, 146771, 138293, 237051, 197068, 76242, 168962, 237066, 131552, 145831, 10138,
    54459, 228386, 206085, 29030, 30169, 22440, 82288, 10668, 23325, 166720, 138920, 80892,
    137003, 157982, 143166, 107672, 151605, 237676, 96585, 112386, 131713, 232476, 32536, 62630,
    224894, 175579, 55486, 4534, 130881, 197628, 146646, 12939, 141699, 259152, 63719, 11640,
    35892, 171938, 96048, 46223, 218247, 279289, 60802, 76187, 81984, 93088, 138274, 53183, 85809,
    242142, 207848, 136254, 11782, 40510, 266612, 219161, 54541, 166541, 71927, 10556, 111250,
    190731, 204760, 29071, 185788, 11345, 208184, 237081, 100680, 104978, 191332, 266657, 163859,
    141538, 144127, 22585, 53958, 189836, 55214, 87261, 138975, 80957, 62342, 79420, 87297,
    111629, 54052, 78175, 13385, 72848, 204927, 22734, 96667, 147630, 152441, 2889, 151654,
    193264, 296865, 219414, 76331, 22849, 63543, 116735, 21634, 11580, 54118, 63579, 73032, 34391,
    79475, 71617, 259648, 138851, 46503, 188403, 261251, 329531, 30746, 261747, 272475, 299919,
    214774, 147788, 300267, 132548, 303028, 64975, 310777, 250090, 293207, 56130, 283671, 172898,
    289265, 236009, 130041, 225936, 214039, 226100, 160383, 261291, 81526, 56632, 319876, 176918,
    113358, 238436, 177181, 264443, 317620, 265316, 81559, 153321, 126290, 133791, 293367, 135579,
    88905, 126421, 326233, 289560, 233950, 323090, 262509, 114471, 122906, 126973, 291794, 296338,
    296356, 267581, 90182, 174583, 78829, 301445, 161947, 318102, 307563, 324077, 288270, 210392,
    38616, 311304, 310095, 19318, 74348, 285838, 127939, 150511, 185028, 315740, 45529, 150588,
    135235, 253819, 297556]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [36308, 74552, 25434, 123584, 20492, 28292, 740, 166044, 116, 25474, 49459, 109824, 31802,
    109812, 75978, 38719, 51631, 206, 93302, 70198, 31913, 46206, 110005, 52934, 123858, 70747,
    70159, 31902, 211193, 120014, 93324, 36429, 76100, 194189, 93417, 131003, 110877, 282840,
    81064, 40891, 241822, 150923, 247960, 102897, 9695, 1199, 211202, 84846, 196334, 47232, 77949,
    263747, 165515, 61504, 155253, 119015, 10176, 53656, 245431, 152219, 199777, 22512, 34093,
    172406, 269299, 230518, 151620, 105301, 107716, 63490, 37076, 172638, 71183, 72345, 232532,
    147404, 22139, 26294, 275817, 293020, 153357, 93233, 128605, 291808, 259016, 294762, 90313,
    273687, 323403]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [31656, 28292, 20301, 74586, 58997, 91141, 20492, 51631, 79225, 109824, 740, 38719, 74683,
    118184, 31802, 52934, 70747, 131003, 70050, 36429, 45792, 31913, 95986, 84795, 231281, 70159,
    20767, 241822, 59999, 100403, 47219, 47232, 75978, 110445, 29554, 11161, 268766, 81064,
    249801, 102897, 1199, 211202, 212516, 52768, 145957, 141332, 198875, 301024, 51338, 83108,
    181913, 77949, 52971, 297688, 48778, 61504, 29589, 48803, 154733, 47761, 53656, 23254, 199777,
    136783, 34093, 75456, 23481, 62319, 230518, 266719, 105301, 236993, 37076, 40356, 12798,
    228364, 64019, 64035, 299224, 239537, 159052, 277543, 254992, 67236, 48221, 260181, 260364,
    293704, 90313, 119741, 135169]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [240041, 66, 69953, 20492, 91141, 20301, 27317, 8211, 51631, 109824, 35587, 28375, 109812,
    70050, 207998, 151151, 31802, 151206, 70747, 118609, 70198, 25855, 28658, 31912, 76972, 93409,
    318, 178940, 224115, 52853, 104473, 95842, 20767, 104463, 93324, 224140, 45792, 207716,
    212516, 95986, 84795, 47232, 151793, 40891, 102596, 1199, 91499, 85626, 52768, 84846, 194189,
    301024, 280376, 77949, 297688, 129117, 71283, 304940, 222712, 146122, 155253, 154733, 23254,
    136783, 172406, 86593, 117220, 103366, 248833, 179136, 117367, 107716, 173535, 120788, 172638,
    246313, 55571, 22139, 26296, 159052, 133738, 153357, 291808, 260181, 295916, 180072, 255935]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [36308, 8327, 20492, 145122, 91141, 166044, 109824, 25474, 38719, 51897, 28375, 109812, 31802,
    70050, 70352, 110005, 93417, 207998, 70198, 104463, 123858, 150838, 151151, 31912, 224115,
    118609, 131003, 93302, 93324, 102596, 194189, 47232, 40104, 81064, 32421, 211193, 120014,
    76087, 247960, 102897, 9695, 151319, 85626, 1627, 84846, 77004, 60094, 129117, 252728, 165515,
    145791, 30087, 219431, 155253, 154733, 119015, 10176, 91445, 199777, 22512, 34093, 172406,
    23392, 63281, 23530, 103366, 179136, 40891, 124782, 105301, 108017, 107716, 172638, 71183,
    232532, 22139, 26296, 133738, 153357, 93233, 130173, 128605, 291808, 255248, 259016, 157359,
    260364, 117862, 197863, 180072, 255935]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [228149, 84740, 31656, 20124, 94364, 66, 69953, 115814, 58997, 76650, 28436, 51708, 51804,
    74586, 356, 20274, 20301, 35129, 154027, 48368, 35587, 8449, 28427, 203145, 35149, 51667,
    59192, 104157, 95485, 428, 20320, 159, 35223, 31688, 27317, 115857, 20388, 70294, 150850,
    47311, 185615, 82811, 198580, 39258, 35574, 36429, 39370, 70430, 180594, 59809, 76972, 70257,
    118184, 185048, 224140, 71210, 1043, 47435, 102847, 151206, 130379, 74724, 248223, 1020,
    102731, 31912, 228314, 123853, 197200, 223961, 144407, 9032, 26073, 27700, 1356, 1199, 207716,
    110390, 212516, 203276, 29127, 59657, 59572, 95986, 123819, 155207, 79301, 95819, 70274,
    224115, 212081, 36601, 35892, 91354, 145553, 84795, 116087, 151114, 110114, 145285, 45792,
    27589, 21410, 77150, 236056, 61026, 146156, 182097, 122377, 237603, 77668, 71672, 70785,
    85592, 60210, 80819, 93549, 144595, 60838, 86826, 29190, 237051, 197064, 203583, 29030, 61504,
    47761, 196938, 185788, 121520, 79914, 41046, 121656, 59999, 151095, 116317, 107495, 52768,
    1567, 163284, 301024, 3120, 137228, 93088, 138274, 77949, 146771, 77464, 11084, 242142, 39933,
    131552, 271453, 219161, 23085, 212571, 156944, 48803, 54541, 278074, 29071, 100391, 112184,
    172471, 80896, 82031, 36226, 37583, 105226, 232476, 83762, 96667, 224894, 179156, 296865,
    120788, 86713, 71617, 259648, 138851, 49123, 146646, 97754, 1386, 71685, 123880, 231964,
    75149, 279289, 60724, 1754, 40460, 185764, 96350, 297688, 222385, 53504, 185120, 152103,
    85924, 107591, 184345, 173864, 146983, 116502, 23254, 119137, 71988, 191455, 217531, 124891,
    185881, 30332, 173901, 96454, 105097, 3698, 199863, 117136, 3792, 158095, 278141, 279518,
    63216, 224492, 143166, 138975, 62327, 107672, 78101, 55322, 246258, 249516, 72848, 302869,
    151654, 225081, 34356, 48181, 183773, 76331, 307580, 246313, 63543, 21634, 54118, 235088,
    12868, 46503, 63719, 11640, 81228, 268796, 299224, 285332, 208708, 314222, 319791, 105578,
    159052, 299919, 200403, 315440, 98527, 190794, 170198, 282967, 225996, 254655, 139869, 310259,
    229792, 93206, 288837, 113311, 240352, 264443, 288683, 92091, 177316, 43771, 153321, 254992,
    284660, 293367, 135579, 88905, 252941, 247079, 301360, 188931, 289472, 187393, 95433, 113941,
    273663, 286177, 118439, 16962, 203948, 89666, 38263, 270310, 122906, 204408, 220914, 291794,
    296338, 68262, 264808, 89974, 266565, 247369, 149764, 153666, 215658, 267589, 164970, 293704,
    18344, 300375, 326643, 262837, 298457, 211745, 318385, 311304, 211816, 310095, 45308, 275675,
    305924, 127912, 107279, 150511, 325035, 121403, 99996, 135169, 69663, 315740, 211053]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [20090, 35104, 8121, 28292, 20220, 198460, 35854, 432, 25609, 118949, 123713, 35516, 50739,
    28706, 8570, 51631, 39472, 108738, 145174, 145150, 197995, 214118, 80401, 33185, 21536,
    185594, 121992, 52024, 206346, 70747, 740, 189806, 293032, 46176, 168143, 33321, 74655, 82656,
    26421, 48778, 145831, 228386, 23325, 39211, 20708, 104463, 47219, 93375, 173770, 70708,
    211202, 191002, 118980, 95312, 167321, 151605, 175579, 253456, 12798, 141699, 259166, 192683,
    21122, 93406, 137811, 116815, 77043, 21077, 219314, 60802, 74911, 154095, 138293, 80868,
    207848, 304940, 144199, 77276, 10668, 191332, 100846, 307458, 54816, 230500, 189836, 86593,
    80959, 237676, 112386, 152375, 199712, 116713, 11580, 34391, 4553, 64033, 239537, 300267,
    172902, 112721, 56632, 238442, 88729, 126290, 289560, 281093, 114724, 267581, 90182, 318102,
    310368, 74348, 127939, 253819]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [51551, 36308, 20090, 28292, 25425, 51563, 25358, 8121, 144390, 51571, 35854, 28396, 28375,
    51631, 168026, 52024, 59544, 51790, 49935, 70173, 120314, 214118, 118598, 740, 33185, 52853,
    123727, 36632, 173471, 173770, 71199, 46190, 211202, 33321, 21077, 120461, 206777, 167321,
    172598, 253456, 147707, 20708, 82267, 229186, 93406, 25976, 145658, 52327, 10896, 21772,
    110572, 172274, 11802, 246358, 95312, 77276, 87205, 100846, 54816, 12053, 175331, 151605,
    259607, 47682, 142582, 12798, 116713, 11580, 276795, 112721, 56632, 187434, 57468, 90122,
    263568, 90182]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [35104, 8121, 240041, 20220, 51571, 165449, 198460, 69938, 25358, 8165, 144390, 166044, 76936,
    228184, 318, 192658, 123727, 51790, 28375, 25609, 28706, 49935, 108738, 51623, 25660, 70173,
    119825, 49450, 20265, 48327, 20364, 70053, 103113, 35516, 224060, 59158, 293032, 157494,
    110002, 207996, 237453, 120014, 218170, 52853, 20979, 239918, 48778, 70109, 28658, 229186,
    173471, 144448, 52603, 217979, 52941, 39559, 25976, 228272, 131199, 100823, 117333, 22764,
    263701, 253456, 73032, 72332, 192683, 25855, 93361, 987, 234909, 1479, 21536, 145619, 116815,
    84847, 194189, 52455, 21772, 138293, 110595, 71283, 120461, 304940, 11782, 129353, 166541,
    109575, 173990, 100846, 23430, 179096, 182056, 4879, 166755, 230500, 86593, 103366, 259607,
    193488, 97587, 62784, 249940, 269369, 147707, 175761, 73043, 105593, 125568, 305404, 286675,
    88505, 66634, 326397, 37981, 210084, 17410, 292341, 279931, 321879, 58462, 313276]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [20090, 240041, 20220, 198460, 51571, 432, 25358, 318, 35854, 33435, 20364, 50739, 28375,
    123727, 76936, 28706, 145174, 8570, 51631, 39211, 237453, 80401, 108738, 197995, 70535, 39472,
    59544, 207996, 35516, 70173, 33185, 206346, 31802, 28658, 218170, 293032, 1031, 52853, 84891,
    168026, 25855, 121992, 173471, 93375, 82427, 26421, 48778, 145831, 70109, 70198, 93324,
    144448, 21122, 1479, 116815, 282542, 82656, 124219, 237577, 231823, 80868, 138312, 129117,
    304940, 10668, 23325, 100823, 167321, 237676, 112386, 152375, 117367, 175579, 219414, 116713,
    73032, 192683, 104463, 93406, 35643, 21536, 194189, 77043, 163237, 60802, 154095, 138293,
    71283, 11782, 189315, 144199, 77276, 62109, 191332, 80674, 173990, 144127, 230500, 189836,
    86593, 80957, 151605, 103366, 62342, 248833, 147616, 152441, 237556, 97587, 22817, 34391,
    73043, 4655, 22139, 125568, 172898, 286675, 226100, 56632, 176918, 215241, 297121, 81559,
    133738, 126290, 279257, 117699, 231618, 289560, 210084, 235867, 260181, 290484, 292341,
    321879, 161947, 318102, 119741, 313276, 74348]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [204282, 20124, 8165, 198460, 20220, 66, 123727, 115814, 25358, 35587, 154027, 27317, 318,
    76936, 76734, 28427, 70454, 20334, 76650, 8211, 49450, 20301, 20274, 166044, 47119, 70109,
    59158, 224060, 8349, 237453, 59192, 70414, 20364, 35516, 51804, 33435, 51708, 70274, 192658,
    192683, 47599, 59258, 74654, 31688, 95819, 39472, 31802, 108738, 28706, 163169, 597, 39370,
    31937, 198018, 121992, 150850, 136059, 47435, 8966, 213085, 204131, 29127, 103113, 25855,
    33531, 120014, 8919, 218170, 293032, 31912, 224115, 52941, 110390, 9759, 70630, 70257, 223961,
    95842, 70430, 192703, 91354, 857, 28658, 49507, 32770, 71210, 144448, 93361, 84847, 70173,
    104463, 203256, 212516, 165692, 145594, 52455, 155207, 70663, 52853, 207716, 21536, 145619,
    76972, 39517, 77150, 282542, 116087, 145285, 259544, 39933, 245907, 93324, 36566, 102596,
    59572, 987, 1479, 116068, 8951, 116815, 49579, 194189, 93549, 3120, 204972, 231823, 276488,
    204735, 71283, 61102, 243948, 110768, 219161, 80600, 137090, 152103, 146983, 166755, 138975,
    102731, 26077, 52768, 71750, 144595, 76187, 138274, 77949, 131199, 138293, 222393, 29564,
    224731, 304940, 214082, 156765, 212571, 26636, 96372, 185788, 218228, 199803, 141404, 100823,
    112184, 96431, 173901, 163635, 86485, 3808, 163903, 263796, 12236, 97259, 230500, 120738,
    80750, 248833, 105230, 55424, 111111, 146405, 79914, 30528, 40891, 244826, 22764, 22791,
    32557, 80791, 249940, 120788, 81165, 45792, 20979, 234909, 123884, 231964, 60715, 301024,
    173798, 142874, 102041, 163478, 154877, 173808, 26189, 197064, 242142, 71272, 271453, 40104,
    54541, 30179, 109575, 184345, 80650, 208184, 62109, 80684, 194058, 158524, 173990, 111473,
    167211, 214338, 86451, 204803, 244006, 105097, 252704, 249409, 237644, 278141, 224494, 124921,
    2693, 48133, 299017, 131886, 111029, 4931, 3954, 86593, 225015, 117242, 236142, 103366, 62342,
    78175, 138706, 268761, 62505, 72848, 204927, 147143, 206651, 208314, 175351, 147616, 117367,
    12439, 62630, 111187, 229621, 237556, 169107, 48181, 86745, 155350, 172638, 225166, 144761,
    225582, 14746, 176296, 200403, 293205, 235220, 98527, 125361, 106241, 125568, 322491, 307796,
    236009, 160289, 286675, 139934, 246735, 88505, 226213, 240314, 81526, 66634, 176918, 293344,
    113358, 37981, 128557, 277396, 272007, 177252, 297121, 262253, 81559, 126218, 93233, 43807,
    263533, 289486, 174457, 126649, 89219, 201556, 327069, 134188, 161336, 230582, 263320, 273663,
    183958, 233974, 134365, 235867, 230023, 260187, 264727, 227096, 162286, 327331, 101358,
    227421, 295518, 270764, 202829, 239183, 311304, 19182]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [84740, 228149, 74519, 31656, 75794, 165449, 28436, 20492, 8570, 39258, 432, 28597, 20629,
    20265, 115914, 109824, 52050, 173471, 20800, 20592, 9085, 21122, 135318, 79301, 206346, 75048,
    36601, 228314, 21410, 123853, 207996, 212511, 145831, 182097, 185048, 151095, 151151, 48060,
    74850, 27700, 151206, 168336, 145553, 203276, 151114, 175330, 77668, 219414, 70535, 33185,
    93406, 212081, 128233, 237577, 40460, 146771, 138312, 61026, 54390, 29030, 144199, 10668,
    107591, 23254, 124278, 191332, 185881, 141538, 117137, 82017, 55012, 158095, 237797, 279518,
    103303, 96489, 80957, 55322, 129807, 87311, 225081, 41046, 76331, 30746, 208708, 105591,
    152892, 289265, 250307, 226100, 229792, 94919, 153321, 254992, 288642, 95433, 231618, 289560,
    258362, 292341, 58462, 183231, 230118, 305924, 150511]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [84740, 228149, 35104, 74519, 8121, 69938, 31656, 25481, 165449, 51571, 51623, 25785, 428,
    91150, 35149, 39258, 8236, 510, 25660, 8449, 51790, 154351, 48327, 144390, 79301, 52050,
    74724, 221559, 20265, 229186, 145695, 196329, 117333, 70053, 110002, 25976, 207996, 203276,
    151114, 139008, 63534, 245491, 245626, 212081, 217979, 27700, 228314, 102847, 21420, 145553,
    9568, 236103, 21772, 110595, 61026, 119861, 61504, 3574, 47761, 107591, 23254, 191455, 102924,
    229366, 30332, 192841, 117136, 12136, 248319, 279518, 124346, 77558, 55322, 40824, 77668,
    179156, 83293, 37685, 93793, 208708, 326397, 254992, 286458, 188730, 292341, 90135, 305930,
    288907, 313276]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [51551, 84740, 74519, 47078, 8121, 69938, 25481, 165449, 31656, 25660, 217459, 25608, 25785,
    51571, 91150, 35149, 8236, 192644, 510, 48327, 231196, 221559, 189186, 790, 77026, 20265,
    144390, 70053, 144180, 1619, 85511, 102847, 9368, 70986, 163933, 175330, 245491, 100691,
    142825, 77363, 141236, 27700, 21420, 240189, 9568, 151114, 237577, 280376, 92549, 21772,
    218220, 119861, 3574, 191455, 102924, 229366, 192841, 117137, 82017, 163884, 194259, 248305,
    77558, 37685, 105393, 64237, 97851, 321919, 250307, 326397, 264304, 188730, 292341, 90135,
    171542, 305898, 305930, 313276]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [69879, 228149, 49424, 74519, 20156, 75794, 28436, 192644, 20492, 25785, 165449, 59057, 25608,
    217459, 79301, 74672, 91150, 190761, 51667, 28597, 253517, 221559, 128986, 219205, 20629,
    150908, 52050, 206346, 75048, 70535, 8570, 20763, 128233, 39880, 9836, 229250, 50840, 218220,
    185048, 151151, 21122, 48060, 21410, 145553, 91548, 119861, 145831, 40568, 163933, 224031,
    32708, 93406, 74850, 228314, 1619, 296844, 236103, 94195, 10311, 189042, 21772, 61026, 136671,
    189221, 10138, 230376, 82302, 310024, 192815, 196929, 92852, 102924, 117137, 82017, 55012,
    237797, 124346, 77668, 30746, 241017, 291692, 289265, 250307, 226100, 126072, 117582, 231642,
    16945, 31477, 58462, 183231, 300171, 305930]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [204282, 49424, 20156, 8165, 198460, 20220, 66, 109812, 31665, 432, 27317, 28436, 76734, 20320,
    51708, 35516, 115810, 20274, 70454, 217459, 20629, 70109, 70274, 20492, 25785, 76936, 237453,
    39211, 166044, 25474, 59258, 318, 109824, 79301, 70535, 20800, 74654, 59192, 115914, 28427,
    51734, 39472, 28597, 248224, 123843, 128986, 119781, 192683, 163169, 9324, 31912, 31802,
    31937, 108738, 214134, 71210, 207998, 212511, 8570, 597, 70430, 184433, 253517, 185048,
    206346, 224115, 9759, 198018, 163157, 93375, 145553, 77026, 253922, 9836, 29127, 25855, 28658,
    145256, 70352, 104463, 293032, 75048, 857, 93409, 33435, 20763, 70895, 21122, 212081, 1356,
    21536, 116815, 1627, 84846, 194189, 123858, 20592, 33185, 247960, 205873, 151151, 93406,
    212516, 25971, 121992, 93324, 36566, 52853, 26073, 59593, 35892, 144180, 21410, 39517, 145285,
    151793, 93549, 155207, 96455, 70169, 74854, 1479, 231964, 3120, 280376, 138293, 129117, 61026,
    119860, 54390, 29554, 145831, 10138, 168854, 80684, 163469, 173901, 204803, 117137, 82017,
    199635, 138961, 80957, 256997, 77668, 111111, 223961, 33531, 84875, 234909, 39787, 228314,
    85626, 197023, 71750, 60518, 237577, 235698, 248349, 60883, 29463, 93102, 197068, 71283,
    135954, 304940, 189978, 40104, 146122, 219161, 54541, 155253, 30179, 166541, 26636, 204685,
    96372, 191214, 151287, 218228, 11345, 208184, 141404, 194058, 11453, 141538, 103203, 53854,
    244006, 163903, 13253, 124346, 103303, 116653, 22585, 230500, 175330, 78101, 80750, 248833,
    152346, 112386, 179136, 30528, 22734, 22791, 172638, 102596, 27588, 123884, 207716, 301024,
    142874, 163478, 76187, 274045, 240141, 189042, 26189, 33644, 71272, 287103, 237066, 235735,
    266612, 199180, 199196, 212571, 206085, 29030, 144199, 11235, 230376, 82302, 10668, 192815,
    146983, 172406, 124278, 104978, 266657, 230488, 240153, 212998, 55012, 13235, 237640, 237797,
    92614, 63216, 193328, 2693, 48133, 111029, 117220, 107672, 236959, 208561, 236142, 103366,
    62342, 87311, 175538, 78175, 13385, 105275, 131713, 96667, 2889, 40891, 117367, 124782, 62630,
    111187, 229621, 22764, 296865, 199686, 173535, 97587, 80791, 48181, 138802, 231523, 105507,
    30746, 231741, 239532, 319791, 291692, 14251, 87657, 34480, 169688, 318785, 274337, 14493,
    214774, 284313, 303028, 64975, 264006, 250090, 14746, 200403, 293205, 307796, 289265, 88252,
    282671, 189381, 286675, 226100, 6041, 267136, 66456, 226213, 307539, 240314, 278409, 299726,
    81524, 140142, 293344, 117582, 264441, 272007, 81559, 133738, 153357, 126290, 201556, 326127,
    38184, 267441, 211550, 320600, 251185, 230582, 289522, 328196, 289560, 291808, 255216, 233974,
    258362, 189076, 179760, 134365, 134396, 264629, 290452, 136709, 313076, 284023, 126973,
    201904, 252054, 307563, 288270, 210423, 262762, 251428, 320778, 31477, 58462, 183231, 326881,
    298457, 305854, 101358, 227421, 212278, 296610, 299875, 239183, 74370, 150511]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [20090, 36308, 118951, 48368, 51897, 123713, 145122, 184421, 70050, 38719, 163142, 35854, 31688,
    39370, 9985, 94364, 219205, 185594, 464, 20308, 80401, 157540, 701, 150838, 110005, 60094,
    33669, 203145, 144448, 77004, 191002, 151114, 50840, 281619, 77276, 81064, 115857, 102368,
    120014, 76087, 59809, 35643, 151319, 70708, 168067, 120629, 219287, 138274, 146771, 198436,
    219332, 30087, 154733, 119015, 95312, 40568, 104683, 166720, 138920, 191444, 137003, 87261,
    23530, 55424, 236009, 225936, 214039, 56632, 93233, 44198, 17293, 259016, 210392, 296406,
    180072, 310095]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [20124, 228149, 20301, 48368, 35587, 203145, 76650, 28322, 39258, 8211, 51804, 35854, 8349,
    150850, 39370, 94364, 219205, 47311, 221523, 115787, 192658, 31688, 47119, 80401, 84891,
    224060, 115857, 180594, 120014, 110390, 49579, 282542, 191002, 296844, 145594, 237051, 178940,
    150838, 70663, 144448, 107495, 151319, 76972, 163220, 151114, 198436, 231823, 63384, 95842,
    49507, 1031, 151095, 35643, 52768, 219287, 60802, 60838, 204972, 138274, 77949, 146771,
    242142, 189315, 23085, 152103, 95312, 77276, 246255, 29071, 80650, 13206, 182173, 278141,
    224492, 96489, 87261, 86593, 108950, 105230, 55424, 175351, 241017, 300267, 235220, 125361,
    236009, 88505, 177316, 43771, 260187, 259016, 300375, 310368, 180074, 310095, 74348]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [69879, 20124, 228149, 75794, 59057, 192644, 20308, 76650, 25608, 35587, 47599, 85249, 51804,
    8349, 95819, 39370, 150838, 9985, 221523, 192658, 219205, 31688, 70414, 184061, 224060, 59158,
    120014, 52941, 145619, 50840, 52455, 70630, 25358, 47119, 32708, 95842, 145635, 144448, 987,
    120629, 231823, 310024, 40568, 72848, 190761, 49507, 32770, 77817, 70663, 48060, 151319,
    116068, 48568, 52768, 296844, 61175, 102041, 218220, 276488, 204735, 11742, 242142, 39933,
    245907, 152103, 111232, 196929, 224494, 304480, 268761, 191400, 175351, 241017, 147996,
    235220, 125361, 139934, 88505, 57110, 17293, 300171, 295518, 270764, 284173, 230656, 180074,
    310095]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [8081]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,8,-5) (1,0,1) R10.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,8,-7) (1,0,1) R10.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,8,-7) (1,0,1) R10.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,8,-5) (1,0,1) R10.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,8,-1) (1,0,1) R10.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,8,-3) (1,0,1) R10.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,8,-3) (1,0,1) R10.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,8,-1) (1,0,1) R10.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,8,7) (1,0,1) R10.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,8,5) (1,0,1) R10.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,8,5) (1,0,1) R10.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,8,7) (1,0,1) R10.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,4,3) (1,0,1) R10.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,8,3) (1,0,1) R10.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,8,1) (1,0,1) R10.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,8,1) (1,0,1) R10.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,8,3) (1,0,1) R10.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,4,1) (1,0,1) R10.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,8,3) (1,0,1) R10.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,8,1) (1,0,1) R10.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,8,1) (1,0,1) R10.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,8,3) (1,0,1) R10.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,4,1) (1,0,1) R10.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,8,7) (1,0,1) R10.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,8,5) (1,0,1) R10.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,8,5) (1,0,1) R10.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,8,7) (1,0,1) R10.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,4,3) (1,0,1) R10.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (5,2,5) (0,1,0) (1,0,1) R10.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (5,2,5) (0,1,0) (1,0,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo3.R10.PosY
