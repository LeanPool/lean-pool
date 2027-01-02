/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R05Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R05.NegZ
/-- Packed bitset 0 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask0 : Nat := sunMask% [
  "bfbbfbffffffbbbbfbg12/bbbbbbbbbbbffbbfffbbbbfbg18/bbbbbbg25/bbbbfbbbfbfffffff1f93ff959",
  "1d1179151f79f51ffffff159151ffffff159f559d99d9fffffff7f373fffffff5b951f5df75ffffff159f5",
  "5fd99d9f5915f37bbffffffffdffbf95991115f9511f99111ffffffd9999d59f1f55dd555d99999fffffff",
  "bbf337fb3337db951ddffdd5dfff5dd9f9dg18/7ff7f75fd7fd55d55577dd5ff5d555ffffffdddfdd55d55",
  "557dd55dddfddfffffff7f77755d55555fd5555df5577ff7755dff5fddfddddfddf77ff7f77f7775ff3fbd",
  "d999b5f9113f59113ffffff7f95135d9113f5b517fd99bbfffffff7b333ffffff5db95355df5775ffd7fff",
  "ffff5911f55911f77bbb777f77f1ff7f911f15113f1f5g12/11f11111f15111f5159bf999fffffff3f3b31",
  "5f11111f91155ff7555ff5537ff55f5f11171ff1f7fff77ffffff3ff7fb33b333fbbbfbffbf33ffffff77f",
  "77733b33333b7f7fbbbbbfffffff3b33337b37333bb33f7ff7777ff7f37bf37f7f777ffffff33bb77f7f77",
  "71ff3f91f91151f911ffff311ffffff1f91111f91111fb515df9999g18/1fbdf15fff555fff551f9f15ff9",
  "1135ff11f3fbf377ff7779f9bffd19b11939f11g12/919b11f19f1f919f15g13/3bbb7f59b3fd1bff1d5df",
  "55ffffff959f15f19b11d19b5fb3fb37f7ff779f93fd1199151b91f5fff115ffffff15911d1591151195fd",
  "bbbfbffffffff3bb3737bf3731f915d5df5555ff55559f15f9999d5f911f33bb3777f7f7g120/1f97f99f9",
  "5113ff511ff9511ffffff3fb7335fd75dff9515ff9d99fffffffff7771f95f11fbd1f5fdf557fff7ffffff",
  "fffd5d55f951f7fff777ff7771f9ff955d575fffffff1ff11ffffff13f151119111119d1d999f99fffffff",
  "3b33315d511ffffff55dff5ffffff159f15f191f351911f33fb37g126/1fd3f955d55513d111f1d3f1ffff",
  "ff11d11111d11f11f5f5fffbbbfffffff3f33315d11f11f91177ff7f55ff5515df95f1f51171f11f33fbf7",
  "77f7773fbffb15b1511393f1f5f177ffffff11f1511191f1999fdd9d99d9fffffff3b37715b15ff1f95155",
  "dfd555fff5159f55f1915151f9fffffffff7f7ff1f9ff9119711bb9b99f1f311ffffff119311ffffff1197",
  "f5d9fb99fffffff3b3339d9bfd11bf1155ff5577fff757df55ff9f9151931f33bb7777f7f7bfb3fb7fb3ff",
  "bfb3fbffb3f3ffffff3fbff33fb3f33fb7f7bffbfbg12/bfbbff7fffff7ffff77fffff3fbff7ffb3f37fb3",
  "ff7ffbf7fff7f71fb3f9159b99179719f5b319ffffff95971955931957971ddd9b9ffffffff7b33b159319",
  "15bf1f75dffd55ff5df59ffdf5939975935ffffffff7f77f3fb3ff33b3f733bbf7fbbff7ffffff77f7f773",
  "b3f733bff7bbbg10/3f3f777f7f77ffff777fff777fff737bff7f3b3f773b3ff33bff777fff71f9ffd1191",
  "951f91f5ff9195ffffff1191951191959595b59b99ddg12/15919759b99557dff55ffff5179f9ff391b551",
  "919g13/9f9fff9b999f9b999ffb9dbfffffff9b999f9b999f9b9dffffdddg13/bfbbbg11/dfdfffdf9fbfd",
  "fff999fffffffbbbbbg127/1f9fff55df5ffffffff19f1fffffff91df1f119f1f15bf1ff9ff9ffffffff3b",
  "f3fffffff99bf9fffffff77ff5f359f1ff5df5fffffff33bf3f77ff7f1f93f9319599139199f391fbfffff",
  "f119399f19f99b3bfbfbbbbbffffffffbb3bb55d5ddf1bd99d5dffd55fffdffffffffd5dd5191dff3bbbff",
  "fffff5ff7ffdfffdf5ff557g12/5ff557ffffff5ff557fffddg10/77f5ff5575ffd575fff575fff575fff5",
  "7fff5577ff55f7fff777ff7771f93fd13911557dfd5f1f115ffffff11d115119f151195f79f99fffffffff",
  "3f33735d115g12/55ff55959f1ff1911571931fffffff7ff7771f97ff119b3b13931ff19313ffffff11931",
  "333b333119717999b9bfffffff7bf33f593f375ff5755df5fdfffdfffff17f19313519f5f33bbf7f7f7f7f",
  "ffbf9f5b991f7b19ff5b111fffffffdb113f5f111f5bff5g13/7b3f3f5b111f5b911fdff55fdffdff5ff1f",
  "fffffff5b11ff7bbf7ffffff1f9bf91999193bbb3ff99f1fffffff199d311999f1ffffff99b999ffffffff",
  "bb331d991139b9317fff775dff55g10/7fffffff3bbbb77fff77"]

/-- Packed bitset 1 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask1 : Nat := sunMask% [
  "bfbbfbffffffbbbbfbg12/bbbbbbbbbbbffbbfbfbbbbfbg18/bbbbbbg25/bbbbfbbbbbfffffff1f93ff159",
  "151179151f79f51ffffff159151ffffff159f559d99d9fffffff7b373fffffff5b951f5df75ffffff159f5",
  "5fd99d9f5915f37bb77ffffffdffbf95991115f9111f99111ffffffd9999959f1f15dd555d99999fffffff",
  "bbf337fb33379b911ddffdd5dfff5dd9f9dg18/7ff7f75fd7fd55d55557d55ff5d555ffffffdddfdd55d55",
  "557d555dddfddfffffff7f77755d55555fd5555df5577ff7755dff5fddfddddfddf77ff7f77f7775ff3fbd",
  "d999b5f9113f59113ffffff5f9113559113f5b517fd99bbfffffff7b333ffffff55b91355df5775ff57fff",
  "ffff5911f55911f77bb3777f7771ff3f911f11113f1f1g12/11f11111f11111f5159bf999fffffff3f3331",
  "5f11111f91155ff7555ff5537ff15f1f11171ff1f77ff77ffffff3fb3fb33b333bbbbfbffbf33ffffff77f",
  "77733b33333b7f7bbbbbbfffffff3b33337b33333bb33f7ff7777ff7737bf37f7f777ffffff33bb3777f77",
  "71ff3f91f91111f911ffff311ffffff1f91111f91111fb5159f9999g18/1fb9f15fff555fff551f9f15ff9",
  "1135ff11f3fbf377ff7779f9bff919b11939b11g12/919b11f19f1f919f15g13/3bb33f59b3f91bbf1d5df",
  "55ffffff959f15f19b11d19b1fb3fb37f7ff771f93fd1191151391f5fff115ffffff1191151191151195f5",
  "bbbbbffffffff3b33737bf3731b91555df5555ff55159f15f9999d5f911f33bb3777f777g120/1f97f91f9",
  "5111ff511ff9511ffffff3fb7335fd755ff9515ff9d99fffffffff7771f95f11fbd1f5fdf557fff77fffff",
  "fffd5555f951f7fff777ff7771f9ff955d575fffffff1ff11ffffff13f111119111119515999f99fffffff",
  "3b333159111ffffff55dff5ffffff159f15f191f351911f33fb37g126/1fd3f955d55513d111f1d3f1ffff",
  "ff11d11111d11f11f5f5bffbbbfffffff3f33315d11f11f91177ff7f55ff5515df15f1f11171f11f33fbf7",
  "77f7773fbffb11b1511393f1f1f173ffffff11f151119171999fdd9999d9fffffff3b37315b15ff1b95155",
  "df5555fff5159f55f1915151f1ffffffff77f7ff1f9ff91193119b9b99f1f311ffffff119311ffffff1197",
  "f599fb99fffffff3b3339d9bf911bb1155ff5577ff7757df55ff9f1151931f33bb3777f7773fb3fb3fb3ff",
  "3fb3f3ffb3f3ffffff3fbff33fb3f33fb7f7bffbfbg12/bfbbfb7fffff7ffff77fffff3fbff7ffb3f37fb3",
  "ff3fbbf77ff7f71fb3f9159319179319f5b319ffffff15931915931917971d9d9b9ffffffff7b33b159319",
  "15bf1f75dffd55ff5df59ffdf5931975931ffffffff7f77f3fb3ff33b3f733b3f7f3bff7ffffff77f7f733",
  "b3f733bff7bbbbfffffffff3f3f777f7f777fff777fff777fff737bff7f3b3f773b3ff33bff777fff71f9f",
  "fd1191951f91f5ff9195ffffff1191951191951195b59b999dg12/15919711b99557dff55ffff5179f9ff3",
  "91b551919g13/9f9fff9b999f9b999ffb99bfffffff9b999f9b999f9b9dffffdddg13/bfbbbg11/dfdfffd",
  "f9fbf9ffb999fffffffbbbbbg127/1f9fff55df5ffffffff19f1fffffff119f1f119f1f11bf1ff9ff9ffff",
  "ffff3bf3fffffff99bf9fffffff77ff5f359f1ff5df5fffffff33bf3f77ff7f1f93f9119199139199f391f",
  "bffffff119399f19f9933b7bfbbbbbffffffff3b3bb55d5ddf1b99955dffd55fffdffffffffd5dd51919ff",
  "3bbbfffffff5ff7ffdfffdf5ff557g12/5ff557ffffff5ff557fffddg10/77f5ff5575ffd575fff575fff5",
  "75fff57fff5577ff55f7fff777ff7771f93fd13911557df55f1f115ffffff119115119f151195f79f99fff",
  "ffffff3f337359115g12/55ff55159f1ff1911571931fffffff77f7771f93fb11933313931ff19313fffff",
  "f11931333b333119717999b9bfffffff3bf33f593f375ff5755df57dfffdfffff17f19313519f1f33bbf7f",
  "7f777fffbf9f5b111f7b11ff5b111fffffff5b113f5b111f5bff5g13/7b3f3f5b111f5b911f5ff55fdffdf",
  "f5bf1ffffffff5b11ff7bbf7ffffff1f9bf91999113bbb3ff99f1fffffff1999311999f1ffffff99b999ff",
  "ffffffbb331d991139b9317fff775dff55g10/7fffffff3bbb377fff77"]

/-- Packed bitset 2 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask2 : Nat := sunMask% [
  "ffbg41/bfffbfbffbg18/bbbfbbg26/bffffbbfbfffffffffb3fffffffff7f37g26/7bf77ffbbfbfffffff",
  "7f373g13/7fff7ffffffffbff7ffffffffb3fff7bg28/bfbfffffffffbfbbffff3fffffffffbfbbfffffff",
  "fbff3g10/b7g17/bg25/dfdg17/dfdg13/dffddf77fff7fdffdffffffff7ff7755d5d75ffdd75ddfd7ffff",
  "ff5fdff7g12/77ffff7ff77g241/bffffbg11/bg18/3fffb33ff7f7ffffbbg11/37ff7f33fffb7fffff7ff",
  "ffff3fffb7g12/bffff7ffffff5ff7g11/33g15/9dff3ff33b1fb53fff99bbg18/1fbffb5g11/1f9f3ffff",
  "fff5ff1ff7fbf3f7ff7ff9fbbffffffffbbffbbg13/99b9g26/bbbbffddfffd9bfffdddfdffffffffd9f9f",
  "ffffffffdbfffbfbbg20/bfbg18/bffffbbfffbffffbbfbffffffffbbbbfffbffffbfbbg15/bfbffffffff",
  "fbbfffbbbbg127/9f97ffffffff3ff733ffdffbffffffffbf3fffff7fff97f7ff9dbbfffffffff7775f95f",
  "fffffff5ffff7g18/5f95ff7fff777ff777bf9ffbg13/9fffbfffffffbffff1fff33159f3g14/3ff3b55df",
  "f7ffffff55dff7ffffff7d9f37ffffffdffffff7g130/1fd3fbffffff7ff333ffdbfbfffffffffb3f5ff57",
  "f1ff5f7fffbbbfffffffff3335fd1ff1ff9f37g15/b7ffffff7ff1ff3ffbf77ff777bfbffbfffffff3fbf3",
  "fffbfffffffff1f95f97f9f3999fdfbfbbfffffffff7ff7755b9dff5fd57f5dfd7fffffffd9fdfffffffdf",
  "f9fffffffff7ffff1f9g16/9ffdffffffff19f7fffffff119ffff9ff9fffffffffbf3fdd9fffffffff55ff",
  "dfffffff5fdf5fffffff5f9ffff3bf7f77ffffbfb3ffffffffbffffbg14/bfff3ff3ff3fb7f7bffbfbg14/",
  "bbff7g17/3ffff7ffffffffb3ff7ffbf7fffff7g12/37f7fbg16/7f77f37bf7f73ffffbbffffffff7fbbf7",
  "ff7g32/7ff3fffffffff7ff7f3ff3ffffffff33fbf7fbg16/77f3f7ffffffbbbg10/7f3f777f7f77ffff77",
  "7fff7ffffff3fbff7ffffff7ff7fff3fff7f7fff71f9g18/bdffffffff59f9f17f19f9597ffbb99g14/55d",
  "7dff9b99f57dfffffffff1f9f9fffffff5f91g14/9fbfffffffffbffbbffbg12/b99f9fff9f9fbg24/bbg1",
  "1/dfffffff9fbfdg145/bfdg17/dfdfffffffffdf9fbfffbfbfffbfffffdg11/bfffffffbfffdg13/bfdf9",
  "g13/bfffbfffffff7fb3fbg13/bfbfbfffffff5dfdff7ff9bfbbfbffbbfbg14/df5dff1bdbbd5dg21/5fd1",
  "fff3bbbg127/1fb3g15/9fbdffffffff1f91fffffff33b7ffbg12/3f3377ff397g18/9dbf1fffffff7ff3f",
  "fffffff7ff7773ff7ffffffff37f3bfffffdbfffffff9bb9f37f3b795b797b9bb9bg13/db3f3g22/d7ffff",
  "ff5fbfff33bbg21/7g17/dfd5ff7ff57f5fff7g13/7fff7ffffd7f7fd57fdffd7fffffffdffdg25/dfdg13",
  "/bff9dg10/99fffdg12/9ff9fffffffffbfbfdd9f9fffbfbg32/bbfbfffffff"]

/-- Packed bitset 3 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask3 : Nat := sunMask% [
  "g72/bbbfbbg55/7ff7g29/7g48/7g43/bfbfffffffffbffbg26/bg14/7g45/dg17/dfdg13/dfffdg25/57d",
  "5df5ffff7g12/5fdff7g12/77g255/bg11/bg23/bfff7g23/7fbg23/7g27/7g11/3bg23/bf5ff57g25/9g1",
  "7/5fff7g13/7fff7f7ff7ffffbg10/bffbg14/bbf9g29/bfffffffdg18/ddfdg38/bg20/bg33/bffffbffb",
  "g32/bffbg130/7ffffffffbfffbg17/3g10/7g20/dff5g42/7fffff77ffbffbg25/bg63/7g13/7g132/d3g",
  "11/3ffffdbg12/3g10/5g17/bffffdg26/7g15/bfffff777g15/bfbg13/1fffffffffbfddg23/b9fff5g17",
  "/ddg22/7ffffff9g19/dfffffffff9g29/bfffdf9g21/dfdfdg27/bbffffffffbffffbg18/bfffff7ff7g2",
  "2/bfff7g35/7ffbg20/3ff7g18/7ffffffbfff77g16/bbf7ff7g45/7ff7ffff7ffffffff7ffbg50/7ff7g2",
  "0/7ffff7g23/7ff9g29/9fbf9fff9fdddg21/d5dfdffbbf9g13/5fdfdg44/bg14/9f9fff9g29/bg19/dfff",
  "dg147/dg29/df9g29/bg11/dg15/dfdg27/bbfbg13/bfbfbfffffffdffdfffffdg32/9bfbbg31/bffbg130",
  "/3g15/dfbdffffffff5ff1fffffff7ff7g20/7ff3g21/dff5g22/77ffff7ffffffff37f3bffffffbffffff",
  "f9bfbfbfffbffdf7g21/db3g38/33fbg21/7g17/dff5fffffdffdg26/dg20/dffdg27/dg13/bfffdg11/9f",
  "ffdg25/bfbfdf9fbfffbfbg35/bfffffff"]

/-- Packed bitset 4 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask4 : Nat := sunMask% [
  "g12/bbfffbg30/bfbffbg18/bbffbbg30/bbffbg50/dffdffdfddg38/dg31/bfbg13/bfbbbfffffffbbfbg",
  "12/7fbbbbbfffffffbffbbg10/77g11/7ffbfbg25/5fdg17/dfdffffffffddfdfdffddg11/dg13/77d5df5",
  "5ffd7fffffff7ff775fdff7g12/77g10/dff7g11/77fffffdfffffffffdfdfdfffdfffffffffddg24/5g12",
  "/7g27/7ffdffffbg25/9f9bfffffffdffdg15/bffbbfffffffdffdg13/bg29/3ff7fbfffffffffbfbffbff",
  "bffffff7ffffffffbfbfff7ffffbffbg12/7ff3f37ffff7ffffff7fffff3ffff7g12/bffbf7fff7f73ffbf",
  "bg10/bg13/7f9d7ffffbbbdfffffdf9dbbg18/9ffffbffffff5ffff71f9f37g12/3fff777fff77ffbg10/3",
  "bf3g14/bbf9g29/bfffffffd7fff7g14/bf37g16/77f7ff77ffd7fffffffffbf3ffffff9ffffffff59f1g1",
  "0/7fffbbg16/7bfb7f1ff1ffffffff5ff57fd9f77g13/3fb37f7fff7g120/9f97ffffffffbfff3fff9g11/",
  "bfbfffffffffd7f7g18/3f97g14/7fff7g19/7fff777fff77g240/dfd7ffffffffbff33fffdbg11/b3f9ff",
  "9ffdff5f7fffbbg10/bbfbfd1ff9ffff7g11/7ffffb7g12/bffbf7fff777ffbg10/3bbfbfdg11/1f95ffff",
  "9fbfdffdffddfdffffffffbbbfff5b9dff1g11/5fff7fd9f77g19/7g124/bfbffbffffffbffffbffbbfbg1",
  "2/bfffff7ff7ffbffbfbg12/bfbfff7g11/7fffff3fbff7g12/7ffbf7fffff7fff3fbffffffbff73g17/7f",
  "fffbbbfff7fffffbbg12/b3ff3fbf7ff3g38/7f7ff7ff7fffffffff3bbg23/bff7ffff7fbbg10/bffff7ff",
  "7f77ffff7g12/7fbff7g13/3fff7fffff73fbfffffffffbfb3ffff9f9fffffff7f9f9fbff99ffdd5f7bb99",
  "g14/359397fbff97ffffff7ffff77f9fbg25/9g19/9fbfffffffff999f9fff9fffffffffddg14/bfbfbg13",
  "/dfffdf9g17/bbfbbg129/9g31/bg11/dg15/bfbg11/dg11/dfffdg19/bfffffffbfbbfbg13/bfbfbfffff",
  "ff9ff9fffffdfffffffbbbfbg16/ddff9ffbbg31/bffbg10/7g29/dg11/5f7g41/7fffff7g17/7fffff71f",
  "f3g15/dg10/75f93fdfff9f5df7f7bffbg14/3ff197g12/57ff5fddff7g19/7ff7773fb7ffffffffb3b33f",
  "fbbbbbffffff79bb3fbffbbffdf7f7fdg17/5b3f3g36/33fbf7f7f7f7g31/dfd5ffffffffdfff7g19/7ffd",
  "7f5ff57fffffffdffdffdg28/bf9fffffffffbfbf3fffdg11/9g29/bfbf3f9f973fff3fffffff7fff57g18",
  "/3fffb77fff77"]

/-- Packed bitset 5 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask5 : Nat := sunMask% [
  "g50/bffbg54/bfffbg50/dfffffffddg38/dg31/bfbg25/bffbg16/bbbg22/7g65/dffffffffddfdg17/dg",
  "14/7dddg21/dg16/7g10/dg31/dfdfdfffdfffffffffddg24/7g43/dg41/dg77/bffffbg35/bg11/bg12/7",
  "ffbfbfffff7g12/7ffff7g12/bffbffffffff3ffbg12/bg23/bbdffffffffdg20/bffffbg12/5fdf77g12/",
  "3fff77g19/3ff3g14/bffbg59/7g17/77ffffffffdg10/bffffffffdffffffff5df1g14/bbg25/3g14/dff",
  "77g13/3fb37g126/dfdg13/7fff9g13/bfffffffffdff7g20/9g43/7g262/b3g16/b3ffff9fffffff7fffb",
  "bg16/9g25/7g37/7fffffdg11/dfd5ffffffffdffdffddfdg14/dfdg22/dg147/bfbffbffffffbffffbg18",
  "/bfffff7fffffbffbfbg12/bfbg39/7ffbf7fffffffffbfbffffffbfff3g17/7ffffbbbfffffffffbbg13/",
  "7fffffffffbg178/bffffdf9fffffffffdf9fffffdffddff7bbdbg14/37fbbffbffb7g12/7g51/bfffffff",
  "ffdddfffff9fffffffffddg18/bg19/dg271/bbfbg17/bg25/bbg22/bfffbg31/bg130/bg18/dg11/5g10/",
  "5dfff7bg17/3fffdg19/ddff7g25/7g11/bfff7fffffbbg10/3fbfffbg30/bg36/3ffff7g37/dfd7ffffff",
  "ffdfff7g28/77g13/dg30/dfffffffffbfff3g15/dg33/3fff9fbg35/3ffff7ffffff"]

/-- Packed bitset 6 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask6 : Nat := sunMask% [
  "g72/bbffbbg165/bfbg13/bffbbfffffffbffbg29/bbg10/7g63/dfdg16/ddg26/7d5dff5ffdg15/dg16/7",
  "g13/7g28/dg43/7g76/dbfffffffdffdg77/7fbg11/bfffffbg17/bfff7g23/7fbfffff7g17/7g17/7g22/",
  "bg15/bffffffbbfdg29/9g17/5fdf77g16/77ffffffffbg10/3ff3g14/bbf9g29/bfffffffd7fff7g16/7g",
  "17/77fffffffff7fffffffffbf3g15/7ff3g10/7g22/bffff3ff3g17/77g13/3fb37g128/97ffffffffbff",
  "fbfffdg11/bfbfffffffffd7g22/97g42/77g248/d7g11/33fffdg12/b3ffffdfffff5g17/bffffd1g25/7",
  "g15/bf7g19/3fbfbg13/1fbfffff9fbfdg17/bbbffffb9fff5g17/ddg149/bfffffffffbffffbg18/bffff",
  "f7ff7g20/bfbfff7g17/7ffff7g15/bf7g18/bff7g18/7ffffbbbfff7g20/3ff3fbg63/bg23/bff7g23/7g",
  "23/7ffff7g17/7ffffffffbfffffffffbfffffffdf9fffffffff9fbfbfff9ffddg21/b59f9ffbff9g13/7f",
  "dg47/dfbfffffffffdddf9fff9g29/bg19/dg183/bg29/bg47/bfffffffffbbfbg13/bfffbfffffff9g37/",
  "dfff9fffbg31/bg133/3g15/dg11/7fb3fffffff7ff7g20/3ff3g20/ddff7g28/7ffffffffb3f37ffbffbb",
  "fffffff9bb3fbffbbffdf7g21/db3g38/b3fbg39/dfd7ffffffffdg47/dg30/dfffffffffbfffbfffdg11/",
  "bg29/bfbfbf9f9fbfffbg31/bfffbfffffff"]

/-- Packed bitset 7 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask7 : Nat := sunMask% [
  "g163/dg79/bfbg13/bffbbfffffffbffbg29/bbg10/7g12/7g50/dfdffffffffddfdffffddg26/7dfdffdf",
  "fdg11/7fffdg16/7g42/dg43/7g12/7g30/dffffbg27/dbfffffffdffdg79/bg14/bffbg17/bfff7g23/7f",
  "bfffff7g17/7g24/3ffbg12/bg23/bfdg29/9g11/dffff75fdf77g16/77ffffffffbg10/3ff3g14/bff9g2",
  "9/bg12/7g16/7g17/77g19/bf7g15/7ff3g10/7g27/bff3g17/77g13/3fb37g128/dg13/bfff9g13/bffff",
  "fffffd7g22/97g42/77g261/b3g16/b3ffffdg29/1g25/7g15/bf7g19/7g17/dfffffffdfffdg25/dfffdg",
  "166/bfbfffffffffbfffffffbg21/7ff7g20/bfbfff7g50/bfbffffffbff7g18/7ffffbbbfff7g19/b3ff3",
  "fbg63/bg23/bff7g23/7g23/7g22/7g26/dfdfffffffffdg10/ddg22/5dfdg19/7fdg27/9g21/bffffffff",
  "fdddf9fff9g29/bg13/dfffdfdg17/bbfbbg129/bg59/bg59/bbfbg13/bfffbfffffff9g41/9fffbg31/bg",
  "105/7g17/7ffffff9g18/dg11/7ff3fdfff9f5dg22/3ff7g20/ddff7g25/7g11/b3f77ffbffbbfffffff9f",
  "f3fbfffbffdf7g21/5b7g38/bbfff7g37/dfd7ffffffffdg23/7g17/dfffffdg28/bfbfffffffffbfffbg4",
  "5/bfbfbfffbfbg35/bg11/"]

/-- Packed bitset 8 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask8 : Nat := sunMask% [
  "f88f89aaafafffffff98cf8fcccfdc98ff9ffc8fc8g13/aafaaaafffaccdffd8f8ff8aabfag32/c9f88ff6",
  "644afad88ff755dfff44fef6c4deffd44ff3f11af3428ffffffff3500af66f6ffffffaf2f00af362g31/af",
  "261ff0f33f80f118cdf5f4d8c99fc45d5c804914f40f308001f8fffffff8ff10eeeffec89b9c8f8b98a3f3",
  "3g31/891f90f00f2f95111bdd55ffd040afc44c4eb22a2ffc2f02802faafffffff80f02a26af2c21297860",
  "802eefeeg31/880202g122/120fcf454fcf444fff4f0fcf4c4f8f080fff4f4f8f012fffffffff232faf72f",
  "fcf129f8f680fafbaag31/8f0a0g122/622f290a1f8cf6cf4bf66ffc46dfc80a8fff53ff98021fafffffff",
  "a2bf2a2e2ffffffff8aa8f8a2b3g32/8c22f0f89a89ffffffdfddddd8d89fccfccd98f8ccfcdfcc889ca8f",
  "ffffff89988bbfbg10/dddfaabaag31/8f9f88fececea20f08ee4646g12/b20b04f71f11g13/af700a262f",
  "3fa9a9cffffffa2f22g31/ae0240f0f28f80f14fccf64fd4f44fc5fd4ffffc4ff7ff2f91f13ffffffffaf3",
  "2fa2f2ffc1f29ff2fc0fa2f26g31/aaf2aff2f622a3f72ffff777b3ff3ff6feeeaafe36f6ff22a6f6aafff",
  "ffffaf72aa2f6f2e2f6bfa2fe2fb7f73g32/ef62af0a680c465cccc64c498748fc4ecce802c84f52f9088a",
  "ca8fffffffce5c4e666f6c076908f2ff0a2f6ag31/9d3791f00208c4474cffffffb2622fdf5ddfd11d1dfc",
  "8f88a2222afffffff80108a266fad11399ffffffaabaag32/88208f04a88f04988cc4cf4dc4c4ff66e6ee1",
  "4804f44f48c04828fffffff849f2e2eff2ffffffca4a00e67a2g38/02f80e8ff08ffffff9f7f0fc47fcf80",
  "ff04f42f00802f38fffffff87f50ab6ff2f83fd0826f40a23f2g31/882ff0fc0610fe273afd5555f8601ff",
  "c4c5cf8081ffc8f10f800f8fffffffc1110fa62f2f812f0fa0af0fb3b3g32/802f0fffffff1014ffffffff",
  "2424ff44f4ef99fcef40ff2f0407afffffffc014ef6f2f2f01ffaf24a42f2366g32/9135ff04a00a0490ce",
  "c4c44f1480fecefcda04804f44f40b3593ffffffffc4d44ff7bf3e0fa90a24a00af7a2g31/ef4a04ffa200",
  "8f8548efcf44dfcf4fdfcc4c8ff8f4ff9f108ff0f8ffffffff8140ffe2f2cf92908f9800aff2g32/8f8a00",
  "ff0af09209f8eecdfc92ccffcf4cfc828ff4ff0ff08208f8fffffffa0ff0ffffffcf9af88298f0a23ag32/",
  "9a8ff8f103ff8101ffffffff9141ffe54dff8109fff50fff8103g10/1fffe767ffc113ff8309ffa33bg32/",
  "89f3fff44644c44f4fcc4444ffffffd55f5d820804ff8f008002aafffffff80100e2e3f2cff292f30f80a2",
  "322g31/880200f48f08c18f08eccf4cd0df0fc4cf4cc08f0cf6ff2ac28f28fffffffabf2ae2effac29f98c",
  "a8f09efbf3g159/4234ff416cffc464ff4f2fff4d6cff0a25ff4f24ff113dffffffff01a4fff2ffff9abcf",
  "f0824fffaag33/02f4g121/6466693111bef4454ffffffcf4ccc861b84ff0f20860028fffffffe4544ffff",
  "ffc212b482080fa2322g38/00200f00d88fc4545f4410ff4cc4ff119fdfffffff10228fffffff8f300f262",
  "f2f05f90fffffff2323g32/8020ff80f00800f08dd5ffdd35f1fc65fcd810f04f64f09801f29fffffffa2f",
  "62a26fffc01f90a22f22f77f7g31/880fc0"]

/-- Packed bitset 9 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask9 : Nat := sunMask% [
  "f88f89aaafafffffff98cf8fcccfdc98ff9ffc8f88g13/aafaaaafffaccdfdd8f8ff8aabfag32/89f88ff6",
  "644afad88ff7555fff44fef6c4deffd44ff3f11af3428ffffffff3500af66f2ffffffaf2f00af362g31/af",
  "261ff0f31f80f118cdf5f498c99fc45d5c800914f40f108001f8fffffff8ff10eeeffec89b988f8998a3f3",
  "3g31/891f10f00f0f91111bdd55ff90400fc44c4eb22a2ff40f02800f2afffffff80f02a262f2c01293820",
  "802eefeeg31/880202g122/120fcf454fcf444fff4f0fcf4c4f8f080fff4f4f8f012fffffffff232faf72f",
  "fcf129f8f080fafbaag31/8f020g122/222f28021f8cf64f4bf62ffc46dfc8028fff53ff18021f8fffffff",
  "a23f2a262ffffffff8aa8f8a233g32/8822f0f89a89ffffffdfdddd98d89fccdccd98f88cfcdfcc8898a8f",
  "ffffff89988bbfbfbffffffffdddfaabaag31/8f9f88fececca20f08ee4644g12/b20b04f71f11g13/af30",
  "0a262f3fa9a98ffffffa2f22g31/aa0200f0f20f80f10fccf44fd4f44fc5fd4ffffc4ff7ff2f91f13fffff",
  "fffaf32fa2f2ffc1f29ff2f80fa2f22g31/aaf22ff2f622a3f72ffff777b3ff3ff6fe6ea2fe36f6ff22a2f",
  "62afffffffaf722a2f6f2e2f6bfa2fe2fb3f73g32/af622f02680c465cccc64c490748fc46ccc802c84f52",
  "f9088aca8fffffffc65c4e666f6c036908f2ff0a2f6ag31/993791f00208c4454cffffffb2622fdf5d5f91",
  "191dfc8f88a2222afffffff80108a262fad11399ffffffaabaag32/80208f04a00f04908cc4cf4d44c4ff6",
  "6e6ec14804f44f00c04828fffffff849f0e26ff2ffffffc24800e27a2g38/02f0080ff08ffffff9f7f0fc4",
  "7f4f80ff04f42f00802f38fffffff83f10a36ff2f03f90822f00a23f2g31/882ff0f80210fa233afd5555f",
  "8401ffc4c5cf8081ffc0f10f800f8fffffff81110fa62f2f812f0fa08f0fb333g32/802f0fffffff1014ff",
  "ffffff0404ff44f4ef99fcef40ff2f0007afffffff80142f2f2f2f01fd2f20842f2326g32/9135ff04a00a",
  "04908ec4c44b1480feccfcda04804f44f00b1593ffffffffc4d44ff7bf3e0fa90a24800af7a2g31/af4a00",
  "ff82008f8108cfcf44dfcf4fdfcc4c8ff8f4ff9f108ff0f8ffffffff8100ffe2f2cf92908f9800aff2g32/",
  "8f8200ff0af08209f8cecdfc9248ffcf4cfc820ff4ff0ff08208f8fffffffa0ff0ffffffcf9af88218f0a2",
  "3ag32/9a8ff8f103ff8101ffffffff9141ffc54dff8109fff50fff8101g10/1fffe767ffc113ff8309ffa3",
  "33g32/89f3fff44644c44f4fcc4444ffffffd55f5d800804ff0f00800028fffffff80100a263f2cff290f3",
  "0f00a2322g31/880200f08f08c18f08cccf4cd0df0fc4cf4cc08f0cf6ff2ac08f28fffffffabf2ae2effac",
  "09f98c28f09efbf3g159/0234ff012cff4464ff4f2fff4d6cff0825ff0f24ff113dffffffff0124fff2fff",
  "f9abcff0824fffaag33/02f4g121/64644931119cf4454ffffffcf4c4c821904ff0f00820028fffffffe45",
  "44ffffffc2129082080fa2322g38/00200f00108fc4545f0410ff44c4ff119f5fffffff10028fffffff8f1",
  "00f262f2f01f90fffffff2323g32/8020ff00f00800f08dd5ff5915f1fc45f4d810f04f40f01801f29ffff",
  "fffa2f22a26fffc01f90a22f22f77f7g31/880f00"]

/-- Packed bitset 10 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask10 : Nat := sunMask% [
  "g19/dffdfdcffdfdfffdffeffceg25/eg11/effeg35/dg15/7ffffff6ffff6fffeg11/ef7g11/77fffff6g",
  "10/7fffff76g50/dffdffdddddff5fddfdddfdfff7fffd55dfffffffffdg23/7f7g34/5fdg488/dfdffffe",
  "cfffffffffdffffffefffffffffefeffeffffffffeffeefeeg11/dffeg37/effeg12/dfdddfffffffdcfef",
  "fdcffcefedfceccdceefffffffcddg16/dddg56/e6ef6g14/5fd7f75fdg14/efff6e7fef7fefefefffffff",
  "7g36/5fd7fffffffff7fffefeeff7f7fff7ffeffffffff7ffeg14/ef7ffeff6fff7f7ffffffffeefeeg46/",
  "7fffffffff7fffffefefefffffff6fffee6fefefffffffef7fef7fff7f6f6fffffffff7f7g35/eg14/defc",
  "eeffffffdffcfecfffeffffffeccfffefffffffcf5fee7f6fef6f6feg45/7g21/777fffffffffd5fdfffff",
  "fffe6eeffffffffd57fff776g15/efeeg46/ddfdf5cf6ffffffff6eeeffffffff4ffecffcfeffffffff4df",
  "6effff6g12/ef7eeg44/dffdfffffffdfffdfd4ffdfccffcff6ffffc4g11/efff7effff7fefff7f7ffd7e6",
  "ffeg36/7g14/5ff7ffffdfffcfdefd4fdfffcfdeff6g10/d5ff6ffffffff7ff6g44/7g12/ddfffffffff5e",
  "dffedffefffffff65ffef65dfefffffffe5dfffffff6fefffef77ff7feg36/5g22/76fffffeffffe6ff6f6",
  "fffef77g10/e6ff6ff7ff7fffff6ffffffff7g35/eff6fffffffff7dfffffe7ffffffdfffcedfffffffffd",
  "eg15/7fffffff6fff7f7ffffd7g55/ecffef6ffffff4efefecffeff4ffff6cefefffffffe4g12/efeffdff",
  "ff67g34/ecffefffffffdg10/ddfdfff57dffed7ffff7ffffc5eg11/7g15/d7fdffef7g36/7g15/eccceff",
  "fffff5ffdffe4fdeffdfcef76eeefffffffc55feffe7fefff6fef75fdff67eeg32/e7ffeg249/dg17/deg1",
  "5/5dg10/4ffffff7fffffefeff5df7g38/57f7g129/7dfff6fd7g12/eeffceff4ffef75g11/47f6ffffffe",
  "676f6f75g52/dfddffe4fc7fcfddfffffffffdg11/eeeefffffffff7fff7fef7ff7ff6fffffffef6g33/e6",
  "efffffffffdg10/dfdfffdedfffcfcffffeffffecdg10/effffffefffeeg48/cfff"]

/-- Packed bitset 11 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask11 : Nat := sunMask% [
  "g134/7g11/6fffeg11/ef7g29/7fffff7g51/dfffffdfdfdg19/d7g35/7g36/dg490/dffffffeg17/eg27/",
  "eg55/eg28/efffffeffefffffdfeddfeffffffffddg17/dfdg57/eg23/5g333/deffeg13/efffeg20/dfff",
  "fe7fffff6g71/77g11/7g11/6g11/dffff77g19/eg47/dfdfdg23/cfffcg17/eg17/efffeg55/dfffdffef",
  "fffeeffeff6ffffc5g29/7ffdfefffeg63/efffff7g22/dg60/7g47/7g95/7g10/efffffeffffff7g17/7g",
  "17/7g55/eg11/eg11/dg35/dg56/eeffff6ffffff6ffffeffffff6ffff7eg35/7g46/dg22/ef7ffff7ffff",
  "c5g29/7ffffff7g443/5g11/dg17/5g41/7g133/dfff6fdg14/effefff4ffff75g11/dg10/6fffff75g58/",
  "eefeffeg24/eg16/7g54/6g123/"]

/-- Packed bitset 12 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask12 : Nat := sunMask% [
  "g134/7g15/eg11/ef7g18/eg10/7fffff7eg50/dfffffdfdfdfffffdfdfffdfffffffd77g36/7g34/5g490",
  "/dfdffffecg16/efffffffffefeg11/effeffeeg14/eg65/dcfeffdcffcefedfceeddceffffffffcddg16/",
  "dddg56/e7ff6g14/5ff7f75g16/efffef7fff7g67/efeeffff7ffffffeg11/eg14/efffffffeg14/effeeg",
  "169/defceeffffffdffcfecfffeffffffeccg11/cfdfefffffff7g71/7f7fffffffffd5g10/e6effffffff",
  "fddffff776g17/eeg47/dfdfdg12/eg10/cfffcffcg11/dg20/effeeg55/dfffdff4ffdffcffcff6ffffc4",
  "g21/7fffff7f7ffd7efffeg36/7g26/cfdefd5fdfffcfdeg13/ddg11/7ff7g44/7g40/77fffff7g28/77ff",
  "7g61/7g11/efffef6fffef7g11/efffefffff7fffff7g57/7ffffffefffffffdfffcedg10/eg23/6fff7f7",
  "ffffd7g55/ecffff6ffffff4efffedfffff5ffff6cefffffffffeg18/dfffff7g35/dg30/dffff7ffff7ff",
  "ffd7eg28/7ffffef7g52/eecfffffffff5fffffe4fffffdffff76g10/eddg11/7ffff5fffff7eg287/dg17",
  "/deg15/5dg10/cffffff7g10/5df7g172/dfff6fdg14/effcefffffef75g11/cffeffffffff77f7f75g58/",
  "eefeg27/eeeg14/7feffff7g12/eg34/7g123/"]

/-- Packed bitset 13 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask13 : Nat := sunMask% [
  "g134/7g11/efffeg13/7g35/7g51/dffffffddffffdffdfdddfdfff7fffdddg10/dg60/5fdg488/dffffff",
  "eg10/dffffffefffffffffeg13/efffefeg191/eg23/7g20/7g312/deffefffffffdfffffcg24/cg11/eg7",
  "2/7g10/d5g11/6fefffffffffdfffff7g16/effeg47/dfdfdg23/cfffcg17/eg66/dg16/ddffffccfffffe",
  "ffffcdg11/efff7g11/7fffff7g41/7g31/d7fdg20/dfff7g11/7g44/7g47/7g29/7ff7g62/6fffffeffff",
  "eeffffeffffff7g10/eeff7ff7ffffffff7ffffffff7g55/efffffffdfffcfdfffffffffdg30/7ffffd7g5",
  "5/eeffffeffffffeffffeefffff6fffffeg10/eeg23/7g46/dg23/d7fffffffffcdg36/7g427/eg15/5g11",
  "/cg17/5ff7g38/7g133/dfff6fdg13/eeffcfff4fffff5g11/cfffffffffeeffffff5g52/dffdffeeffffc",
  "g24/eg26/7fffffffeg36/7g123/"]

/-- Packed bitset 14 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask14 : Nat := sunMask% [
  "g134/7g15/eg13/7g12/7fffff6g10/7fffff7g51/dfffffdfdfdg11/dfff7fffff5g71/5fdg488/dfdfff",
  "fecfffffffffdffffffefffffffffefeg11/efffffeeg189/e6ff7g14/5ff7ff5g16/efff7fffff7g50/5f",
  "f7fffffffff7fffefeeffff7g18/eg14/ef7fffffefffff7fffffffffeffeg46/7g15/efefefffffffefff",
  "eeefefffffffffef7fffffff7fff7g62/defceefffffffffcfeeg10/eccg11/cf5g11/7g47/7g33/d7g10/",
  "e6eeg15/7eg15/effeg47/dfdf5ff6ffffffffeefeffffffff4ffecffcg10/cdf7fffff6g14/7g46/dg10/",
  "dffffffdfffffcfffffeffffccg15/7fffff7fffff7fffff7feg39/7g22/dffffffffd6fdfffefdeg17/7g",
  "11/7g44/7g12/ddg11/dg15/5ffeff7g11/ddg16/7ff7g38/5g38/6fefffeg13/efff7fffff7fffff7g57/",
  "7g19/eg11/eg15/7fffffff7fff7f7g61/eeffffeffffffeffffeffffff6ffffeeefffffffffeeg23/7g57",
  "/dffdg10/7fffffffffdg37/7g36/7g16/ddfffffffffdg12/dfeeff7feffffffffed5ffffe7feg13/e7fe",
  "g286/dg17/dg16/5g11/cffffff7g10/5df7g171/7dfff6fdg13/eeffcefffffeff5g11/c7g11/7ffff5g5",
  "2/dfddffe4ff7g26/eeg17/ef7fffff7fffffffeg36/7g10/dg10/dfdfffffffffefcg10/ddg17/eg53/df",
  "ff"]

/-- Packed bitset 15 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask15 : Nat := sunMask% [
  "g18/dddfdffddfffbdff9fffffdg14/bbfbbbbfffffdffffdf9ffbbbbfbg33/9f9bffffffbfbfbbfff77g1",
  "7/77ffffbbbfbf7fffffffffb7b3bff7f7ffffffffbfbbbfbg45/9fff1bdff7ffdbdbdfffffffbbff9ff7f",
  "f3b93dg10/bff1bffffffdbfb9fdfdb9bbbffbg31/bbdfdbfffffff7911bfffffffff3fffdfdg12/1ff7bf",
  "bg14/7fbf3f7f7dff79993g38/9313g366/d9b9fbfffdg14/bbbffffffffb99b9fffffffffbbbfbbbfbfff",
  "fffffdbbffbbbbg33/bffbfbg12/dfdfdffffffffdfffff9ffdfffffffd99fbffffffffb9fbbfbg12/dfdg",
  "39/9f9fffffffb3ff1fffdff7g12/b39f17f7ff17g13/bff17b3fff7fbbfdg43/bf9f57fffffff3f37ffff",
  "77ffff77ff7g11/7ff7fb3f33ffffffffbf33fb7fbfff3fbbff3ff3fbbg34/bbf3bfffffffb3f73fffffff",
  "bbff7fffffffbbff37f7ff33b7f7g11/77ff3f7f3f3f7bfffffffbfffbg34/73fffffffd5f5g17/dffb3bf",
  "bff7ffb399bfbffffffffdf5f7fffffff1f7b3ffffffbbffbg31/bfb7f3fffffff5f77g16/dfff1bf7ffff",
  "ffff3b33ffffffff9b9bff3f7fbg13/bbfbg32/bb33bffffffffdb9bdfdff7dfdf5g11/37ffff5fdfdd3ff",
  "fffffffd9f3fffff3ffffffdfdfffffffbg44/9fffbffffff9ffffff5fffff1fffff7ffff91bg10/dfff3f",
  "ffff7ffbff3f3fff3bbbg33/bfbff3ffffffffbf3bfffffff9ff5ffddffffd9f3fffff13f99g10/d9f13ff",
  "fffff9bff3fffffffbg35/b9ff7fffffff7d55fffffffffd35ffffffffb9fdff7fffffbf37fffffffffddd",
  "ffffffffbbffbf3fb73fbbg34/b935g11/bg11/7g14/7ff7bf3ff3g18/bffffbbg46/3fffffffbfb77ffff",
  "f77ffff7fffffffbffff7ffff33g15/37bfffbf3fff7f7ffffffbg37/bf33ffffff9399ffffdfff9bfffff",
  "fddffb3bfffffffff939bg10/dfffffffffdfffffff99fffbbg33/bbbfffffffffd3g10/9bf3fffffffffb",
  "bfffffffff93f3g10/bg10/3f3ffd3fdffbg35/bbf3fffffffffddf5ffdd55ffffffff5dg13/1ff7bfbfff",
  "fffff9911ffff3fffff3dff3bfbffbbg525/93b31bfff557fffffffffdffbfbf9ffffff797b13g10/557ff",
  "fffffbb3b7d7fd5g50/5fd9ffdddd7fffffff5ddfff5bg10/59b3g10/b33f7fbf7ffff93g44/bb3fffffff",
  "9dbfffdddffffbdfffffffffb99fffffffff999g10/bffffbbg11/bbg39/bfdfff"]

/-- Packed bitset 16 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask16 : Nat := sunMask% [
  "g25/dffffffffdfffffdg217/dfdfdg11/dffffffff7dg562/dfdfffffdg56/dg59/dfdfdffffffffdffff",
  "fdffdfffffffdddg11/dg19/dg50/7fffffffff7g14/dfd7f7ffd7g19/7fff7g75/7g245/dg14/ddg11/df",
  "dfffffffff7g83/dg11/7g11/dfdfff7f7g53/7g12/dfdfdff7g22/dfdffdg10/ddfffffff7g61/dg10/df",
  "fffff5fffffdfffff7ffffd5g21/7fffff7f7fff7g41/7g26/dffffddfffffffd7g13/ddg14/7g47/7ffff",
  "fffffdg10/dg16/7g18/ddg15/7g83/7fffff7g85/7g31/7g23/7fff7f7g62/dfffdfffffffdg15/d7dg82",
  "/7g10/dg23/dg29/d7g43/7fffffffffdffdffffddffffffff5g14/dg14/dfdfffff7fffff7fff7g542/dg",
  "17/dffffff7f7fdg11/dg11/7f7g55/dfddfffdfd7g43/7fff7fffff7g55/dffffdfffffffdg11/dg10/dd",
  "g75/"]

/-- Packed bitset 17 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask17 : Nat := sunMask% [
  "g25/ddffffdffdfffffdg17/bbfffffffdffffffbffbg48/bfbffbfff7g26/bfbg12/7f3fff7f7g64/5fff",
  "ffffffdfdffffffffbff9ff7fffff3dg13/1ffffffffbfbbffffbdg50/7d55g10/7fffdfdg12/9ff7bfbg1",
  "4/7fff7f7f7dff7bbb3g408/d9f9fffffdg15/bg10/9ffdg11/bg14/dbg58/dfdfdffffffffdfffff9ffdf",
  "ffffffd99fbg80/3ff3ffffff7g13/7ff3ff7ff37g16/37f7fff7fbbg49/77g126/bff73g11/7g11/3ffff",
  "f33bg14/77ffff7f7fff7g48/7fffffffd5g23/bfffff7fff399bg14/7fffffff5g51/7g128/db9bffdff7",
  "g22/5ffffdg11/bf3fffff7g61/9fffbg13/5fffff1fffff7ffff91bg14/3fffff7ffbff3f7g56/7ffffff",
  "ffdff5fffdffffd9f3fffff17f99g13/17fffffff9bff7g47/7g31/bbg10/bg23/bbffff3g56/bg11/7g14",
  "/7ff7bf3ff3g23/bbg46/7fffffffbfb7g31/3g15/3fffffff7fff7f7g47/7ffffff9b9fffffdg11/dffff",
  "7bfffffffff979g21/dfffffffbg51/d3g13/7g10/bfffffffff9g29/d3g43/7fffffffffdff5ffff55fff",
  "fffff5g14/9fffffbg10/55ffff7fffff7dff3ffbg530/3bffbfff55g10/dffffbf9ffffff7f7fd7g10/55",
  "7fffffffbb3f7g55/dfddfffddd7fffffffdddfffdg11/5df7g11/77f7fff7ffffd7g56/bg11/dg10/99ff",
  "fffffff999g29/bg45/"]

/-- Packed bitset 18 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask18 : Nat := sunMask% [
  "g155/7g20/b7fffff7f7g74/dfdffffffffbffdfffffbfffdg10/bg11/bfbbg44/bdfdg11/5g14/dg14/dg",
  "446/9f9fbfffdg15/bg23/bfbg59/bfbg126/bbfffffffff7g13/bfff7fffff7g13/bfff7fffff7fbbg47/",
  "bff7fffffffff7g36/7g20/bffbfffff7g38/bg10/bbf77g11/7g17/b7g15/7fffff7f7fbf7bg76/dffbff",
  "fffffffb7ddg11/df5f7fffffffff7b3g45/7f3g31/9bg13/7ffffffffdb9fffff7g65/b9bdfdff7dfdf5g",
  "19/dffdg10/dbf7fffff7g61/9fffbffffffdffffffdfffff9g10/ddg15/7fffff7ffbff3g44/bff3g10/3",
  "bg10/5fffdffffd9f3fffff97fddg14/7g11/3g43/b9ff7fffffffffddg11/5fffffffff9fdg21/ddg10/b",
  "fffffff7g39/9bg12/bg11/7g23/7g23/bg47/7fffffffbff77g19/bffff7ffffb7g15/3fffffff7fff7f7",
  "g54/bffbffffdfffdfffffffdfffffbg11/dg11/dg17/dg41/bg10/bg10/dff7fffffffffbbfffffffffdg",
  "74/3g16/dddffffffffdg14/9g14/b91fffff7g542/bbf31bffffd7g12/bfbf9ffffff7fffd7g10/7f7fff",
  "ffffbb3f7fffd7g50/dfd9fffdff7g39/bf7fffff7ffffbbg45/b3g21/dg11/dg10/ddg10/bg60/dfff"]

/-- Packed bitset 19 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask19 : Nat := sunMask% [
  "g25/dffffbdff9g44/bffbg72/7g23/bfffff7g64/9bfffffffbdbdffffffffbff9g20/bff1bg19/bffbg3",
  "6/bfffffff7dfdg14/dg14/dg26/7ffffffffd7g40/77g366/d9f9fffffdg14/bbg23/bfbfffbfbfffffff",
  "ffbg40/bffbg128/b3fffffffff7g16/77f7fff7g13/bff77b3fff7fbbg49/77g126/b3f7bfffffffbbff7",
  "fffffffbbff37f7ffb7g15/77ff7f7f7g52/3fffffffddf7g20/bg10/7g13/df7f7fffffffff7f7g42/bff",
  "7f3g128/db9bffdff7ffdg19/dg16/bf3fffff3g61/9fffbffffffdffffff5fffff9g23/dfff3fffff7ffb",
  "ff3f7fffffbg36/bg22/9ff5ffddffffd9f3ffffff7g16/17fffffffbg11/bg35/bbff7ffffffffddg10/d",
  "g10/b9ffff7g19/dfffffffffbbffffbffffffbg35/b3g12/bg11/7g14/7g32/bbg46/3fffffffbff7ffff",
  "ff7g23/b7g15/37ffffbf7fff7f7g44/bf37ffffff979fffffdfff9fffffffdfffffbg41/9fffffbg33/bg",
  "12/3g10/9ff3g10/bg34/3ffffd3fdg38/bff3g15/dd55ffffffff5dg13/9g14/9f11ffff3g15/bbg525/9",
  "3b39bfff55g13/bfbf9g22/55ffffffffbb3g57/dfddffddff7fffffff5dffffdg29/7fff7g62/bg10/bdf",
  "ffffffffbfbg22/bg18/bg39/bfffff"]

/-- Packed bitset 20 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask20 : Nat := sunMask% [
  "g134/7f7fffffffefff7fefff7fffbfffff7f7g10/7ffff76g12/7fff7e7g33/373g13/dffdf5ffd9bffff",
  "dddffd9dfff7fb7ff5g24/bbg10/73g33/5f9fffffffffdfffff7fffff6fffffff7fffffffff6fe6ff7g11",
  "/cfffffeffefffff7g10/eg33/5f77g606/bffffbff7ff7g14/bfffff3ff7g15/7fffff3f3fffbg11/7g34",
  "/33f3ffffffbff3fffffe6ffff6eg17/ag16/3g23/eeg43/bff7g12/7ffffefeg10/e6efffeg10/7ffbff6",
  "f6fff6ffffff7g55/dffdc7ffffffeffcdeaffef7fffff6cfffeg16/7ffeff6b2dg44/79g21/6a2fffffff",
  "ff3dbdffffffef6f6fffffffffbbffff6ffag14/baeg45/dff9df4ef4fffe7ffffe7effffffff4ffccfffe",
  "fffffffffebfffffff2g65/bg12/eg13/7fffcg19/7ff3fffff3df7fffff7g35/3ff1fffffffff7fbfffff",
  "ffff43fffffffff2f5fffafb6g15/5g11/6f2ffffffffbg35/3ffbffffffffd5g11/66fffffffffdfceffd",
  "ff6ff7g11/ddg13/eff7f77ffffeg33/57g22/6f7fffffffff6ff6fffff7ff7g11/efffff7ff7ffffb6fff",
  "f7fff7f3g33/7f77ffffffbff5ffffff7g10/c5cbff8f6ffffb7dg14/1fffffff6ffffbag45/b1g10/9f9f",
  "feffcg11/cffaffeff2ffcffeg11/ag14/efffdffff3g35/bff9ffffffffddg10/5dg10/19ffff2fffcg13",
  "/dfffff6fffeg11/bf3g36/bg16/df7dg10/7dffffffff9facff4fefffffffff93ffffe3fag12/bf322g45",
  "/dfffffdfcfffdfefffffdfef8f9fffffbfcfcfefffffffffbg15/dfdfffffbg167/d5ffffdd77ff4f6fff",
  "fd7fff4e67ff4fefff5f7fffffffffc5fffff7fffffefeff5dg40/57f7g129/7ffff4f5cg12/efdfccff4f",
  "fedf5f7fffffffffc7ffffffffeff6fedf5f7g52/dffff4ffffff9g10/b9g10/eg12/bffff6affffffbg10",
  "/a3g33/1b3g21/dfffefffffefcg11/dg21/eg49/9fff"]

/-- Packed bitset 21 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask21 : Nat := sunMask% [
  "g134/7g15/eg13/7g12/7fffff6g16/7eg50/dg15/dfffffffff7fffff7g36/7g34/7fdg759/7g77/7ff7g",
  "147/eg14/eg14/7g11/6g62/dfffeg13/eg32/7fffff6g47/7g22/7g11/7ffdffffffef6feg15/7g18/eeg",
  "45/dffddfdffdfffefffffeg10/cffdefffeg115/cg28/7g47/5g21/eg10/6g36/ef7g44/7g11/dg12/eg1",
  "6/dfffff7g11/dg17/7ff7g38/5g23/6g11/6ff7ffffffff7g11/efffff7ffffffff7ffffffff7g35/7ff7",
  "g28/ddg12/dg14/7g60/dg12/dffeg14/dffefffff6ffdffeg11/eg23/7g38/dg42/cg37/7g53/dffdg11/",
  "dffffffffdfedff6g11/d7ffffe7g304/dg23/4fe7ff4fefff5g11/cffffff7fffffeffff5g41/77f7g129",
  "/7ffff7ffdg12/effffdff4fffff5g11/c7ffffffffeffeffff5g59/6g29/eg18/eg17/eg34/7g23/dg11/",
  "dg11/dg71/dfff"]

/-- Packed bitset 22 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask22 : Nat := sunMask% [
  "g134/7g29/7g12/7ffff77g16/7g54/dfdffddfffffdddffdfdfffffffff5g36/7g34/5fdfffffffffdfff",
  "ff7g29/7g11/dg677/7ff7g23/7g23/7g50/7ff7g129/7g31/7g15/7fffffff7fff7g65/df7fffffffffdg",
  "13/7dg26/7f7g45/7g34/7ffdffffffff7g17/7g65/dffdff7ff5g24/dg22/7g96/dg19/7ff7fffff7ff7f",
  "ffff7g35/7ff5g21/dg10/7g38/7g44/7g11/ddg22/dfdfffffffff7g11/ddg58/5g35/7ff7ffffffff7g1",
  "7/7ffffffff7ffffffff7g35/7ff7fffffffff7g25/7fffff7g15/7fffffff7g71/dg11/dg11/dg38/7g38",
  "/dfffffffffdg11/dg10/7fffffffffdg37/7g68/dg11/dff7g11/d7fffff7g304/ddg17/dffff5ff7ffff",
  "ffff5g11/dffffff7g10/5dg40/57f7g129/7ffff7g19/ddffffffff5g11/d7g11/7ffff5g54/dffff7g10",
  "1/7g23/dg11/dg11/dg71/dfff"]

/-- Packed bitset 23 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask23 : Nat := sunMask% [
  "g144/efffffeg26/7fffff6g16/7eg34/77g30/ddg14/7g36/7g34/7fdg15/7fffff6g19/efff7g11/cfff",
  "ffeffffffff7g10/eg33/5ff7g867/eg14/eg14/7g11/6g66/dfffffffeffedfeffff7g27/7ffefffffdg4",
  "4/7dg21/7g11/7ffdffffffef6feg15/6g18/eeg45/dffdff7ff5fffefffffeg14/efffefffffffffeg87/",
  "eg17/cg19/7ffffffff7dfffffff7g35/7ff5g21/eg10/6g36/ef7g44/7g11/dg12/eg10/dfcfffffffff7",
  "g11/dg59/7g35/6ff7ffffffff7g11/efffff7ffffffff7ffffffff7g35/7ff7g27/efffffff7g21/7g76/",
  "effdg11/dffeffffffffdg14/eg23/7g38/dg42/dg37/7g68/dg10/edff7g11/d7ffffe7g64/dg11/dffff",
  "fffdfefcfffffffffcfcfeg201/dg23/4ee7ffffefff5g11/cffffff7g10/5g41/77f7g162/df5g11/c7ff",
  "ffffffeffeffdf5g59/7g29/eg18/eg17/eg34/7g23/dg11/dg11/dg71/dfff"]

/-- Packed bitset 24 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask24 : Nat := sunMask% [
  "g136/7g11/7g28/7ffff77g12/7fffff7g33/777g16/df5fffdg11/dfffffff7g39/77g33/7fdfffffffff",
  "dg11/7g35/dg59/df77g614/7ff7g23/7g23/7g50/7g19/7g40/7g84/7g18/7g15/7fffff7f7fff7ffffff",
  "7g58/ddg10/ddg42/7dg44/7dg21/7g11/7dfdg26/7g65/dffdff7ff5ffff7fffff7g36/7g116/7ff7ffff",
  "f7dg43/7ffdg21/d7fffffffff7ffffffff7g15/5g11/7f7g44/7g11/dg13/7fffffffffdg23/ddg18/7g3",
  "9/77g34/7ff7g26/7ffffffff7g10/7g33/7ff7g16/7g11/7ffffff7fffff7g15/7fffffff7g52/7g18/dg",
  "11/dg11/dg33/dg43/dffffffffdg12/dg34/dfffff7g17/7g55/7g11/7dg11/dg14/d7fffff7g311/d77f",
  "f7f7ffffd7fffff77g21/5fffff7g52/77f7g154/ddg21/7g11/7ffdfff7g57/7g18/dg82/5g23/dg11/dg",
  "83/dfff"]

/-- Packed bitset 25 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask25 : Nat := sunMask% [
  "g135/77g11/7ffffff7ffffb7g18/bff7f7g10/bfffff7g31/bff73ffff3g11/5fdffd9dfffffffffdf1df",
  "fffbdg16/1fffffffffbbbg10/73g33/dfdfffff7fffdg19/dfffff7fffffdg15/dfdg17/d7g38/df57g12",
  "8/dg11/dg11/dg35/bfffffffffbfbg162/7fb9ff9f9fffdf5bff7g19/dg15/bfffffbg11/9fdfff7g32/9",
  "ff3f1g126/bg10/7g14/bff7fffff7g18/bffff7ffbg45/bfbffffffbbfbff3ffffff5fdfffdg17/bg19/b",
  "g15/1fffff7g40/73fbff7ffffffffbfff7fffffffbffff7ffffb7g15/77fbff7f7fff7bfffffbg40/73bf",
  "ff7bbdff5fdfff5f5fffffffffdffbffffdffffb5g27/7b3dffff5bff7bg31/9ff7bfffb33bfff7g11/77f",
  "ffffffffbfbdffffbdg14/b9fffffffbg14/bbbg40/bfbffdff9fffff5dfdd5fffff7g11/dg15/dfffffff",
  "f3g59/bfffff9ffffffdg46/3ffbff3dg41/dfbff9fff77fffb7fbfffffffff55fffdd5dff9f1fffffb7g1",
  "5/d1g10/7f3ffbff7ffbg35/9ff5ffffffff91g11/3g10/9g23/ddg10/bfffffff7fffbf7g33/b37ffffff",
  "fbg15/7fffffffbffff7g22/7g11/b3g10/3g36/7ffb33fbff7ffffff7g11/7fbffff7ffffb7g15/37ffff",
  "ff7g51/b37ffbbff9fd9fffffdfd9fdfffffddfdffbffffffffdg14/bg11/bbffdf99ffbfbg33/9f9ffdff",
  "b7ffdfd5ffffffff9fd1g10/dg23/9ffffff7ffffbfffffffffbfbbg32/9ff3fffff77g10/55fffffffffd",
  "f5dg10/95g14/911ffff3f3g12/bfb37g281/7ffff5fdfff575fffffffffd7fffff75fffff5g15/5fffff7",
  "g53/7f5g124/7f9fb1fbfff55dg12/bfbf9dfffffdg15/55fffffffffb3ffdfb91g47/7ffffdf9fffff7g1",
  "0/7fffbffdg21/bbffffbf7ffffbbfffffffffb3g33/9b3fffbf3fffbffffffffddfdffffffffdffdff5ff",
  "ffbdg14/bg17/bf37ffff7g31/9fdff7"]

/-- Packed bitset 26 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask26 : Nat := sunMask% [
  "g155/7g27/7g53/73g18/dffdbdfffffffffdfddffffbg17/1g11/bg10/7bg33/dfdfffffffffdg19/dg11",
  "/dg15/dfdg17/d7g38/df57g606/bg10/7g17/7fffff7g18/bffff7g50/bg12/3ffffff7g23/bg85/bff7f",
  "fffffffbfff7fffffffbffff7ffffb7g15/77ffff7f7fff7bg47/bg16/df7fffffffffdffbg10/7g27/7b3",
  "fffffffff7g35/7bg10/7g22/bffdg20/b9fffffffbg14/bbg46/dff9fffff5dfff5fffff7g27/dfffffff",
  "f3g65/bffffffdg46/7fffff3g44/bff9g11/bg10/5fffffddffbf3fffffb7g16/1g12/3ffffffffbg35/b",
  "g11/d5g11/3g10/9g23/ddg18/7fffbg35/b3g24/7g12/7g34/b7g10/bg36/7ffffffbff7ffffff7g11/7f",
  "bffff7ffffb7g15/37ffffff7g51/b3fffffffbfd9ffffffff9fffffffddffffbg23/bg15/dfddffbfbg35",
  "/bg12/dffffffff9ff1g34/bg21/bffbg35/3g18/7g11/7dg10/bdg14/933ffff3fbg14/b3g527/7ffffff",
  "7g17/ddfffffdg15/77g10/7ffdfff7g52/df9fffff7g10/7fffbffdg21/bbffffbf7ffffbbfffffffffbb",
  "g33/9b3g21/dg11/dg83/dfff"]

/-- Packed bitset 27 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask27 : Nat := sunMask% [
  "g155/7ffffbg24/7g10/bg37/bfff3ffff3g11/7ffffdbdg11/9fffffbg17/1g22/7bg33/dfdg249/dg11/",
  "dg47/bg11/bg162/7ffdffffffffdf7g39/bfffffbg17/7g32/9ff3f7g126/bg10/7g17/7fffff7g18/bff",
  "ff7g177/73fbg11/bfff7fffffffbfffffffffb7g15/77ffff7f7g10/bg40/73ffffffbdg23/bg10/7g27/",
  "7f7fffffffff7g32/9ff7g125/bfbfffffbfffff7ffdd5g17/dg24/3g59/bfffffbffffffdg46/7ffbff3g",
  "42/dfbfffffff7fffbg13/5fffdfffff9f3ffffff7g16/1g57/9ff7ffffffffdg23/dg24/dg18/7g40/77g",
  "23/7g12/7g34/b7g10/bg36/7fffbbg11/7g13/bffff7ffffb7g15/b7ffffff7g51/bb7ffbfff9fdffffff",
  "fff9fdfffffdfffffbg35/bfffff9fffffbg33/9g11/dfdfffffffff9fd1g10/dg23/bg11/bg11/bbg32/9",
  "ff3fffff77g10/55fffffffffdg13/9g15/b11ffff3fbg14/b3g522/7f9fbffbfff55g13/bfbf9g22/55ff",
  "fffffffb3ffdffd5g47/7g12/7g14/bg24/bbffffbf7ffffbbfffffffffbbg33/bb3fffbfffffbffffffff",
  "fdfdg19/bg15/bg17/bfbg37/9fdfff"]

/-- Packed bitset 28 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask28 : Nat := sunMask% [
  "g148/7g12/7g21/7g18/7g34/73g16/dfdffd9g12/dfffffbg17/1g22/77g33/dfdfffff7fffdg31/dg15/",
  "dfdg17/dg39/df57g128/dg69/bfbg405/bg129/7g109/bg15/7fffffffbfffffffffb7g15/77fbff7f7g6",
  "9/dfdfffffffffdfffffffdfffffdg29/7dffff5fff7g35/7ffffbf3g27/bfbdg20/bffffffffbg59/bfff",
  "ff9fffff5ffff7fffff7g36/3g59/bfffffbg53/3fffff3dg43/bff9ffff7ffffffbfffffffffd7ffffd5d",
  "ffbf3ffffff7g16/9g10/7f3ffffffffbg35/bff7ffffffffdg23/dg23/ddg18/7fffff7g34/7g37/7g22/",
  "7g11/b7g10/3g36/7ffff7g11/7g11/7fbffff7ffffb7g15/37ffffff7g51/bbfffbfffbfdffffffffdfff",
  "ffffffdfdffbffffffffdg14/bg12/bffdfddffbfbg35/9ffdffffffffdg11/ddg34/9ffffff7g14/bfbbg",
  "35/7ffffff7g11/7g11/7dg10/bdg14/93fffff3fbg14/b37g292/d77fffffffffdffffff77g21/5fffff7",
  "g53/7f7g244/7g23/7fffbg24/bbffffbffffffbg10/b3g33/9b3fffbg17/dg19/bg15/bg19/7fffff7g33",
  "/dfff"]

/-- Packed bitset 29 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask29 : Nat := sunMask% [
  "g148/7g31/bg21/7g31/bfff3ffff3g11/7ffffdg13/9fffffbg17/1g22/7g34/dfdg249/dg11/dg47/bg1",
  "1/bg405/bg53/bg182/7bfbg23/bfffffffffbg16/77fbff7g53/7bg244/bfbfffffbg16/7g36/bg122/bg",
  "45/dfbg31/5fffff7g93/dg23/dg24/dg18/7fffff7g34/77fffffffbg23/bg27/7g11/bg11/3g40/bg24/",
  "7fbfffffffffbg16/b7g58/bbfffbfff9fdfffffffff9fdg11/bg23/bg11/bfffdfdfffffbg33/9f9fffff",
  "b7ffdfdfffffffff9fdg35/bffffff7ffffbg11/bg33/dff7fffff77g10/7g12/5g11/9g15/bffffffffbg",
  "14/b37g641/7ffffffbg16/7fffbg24/bbffffbffffffbbfffffffffb3g33/9b3fffbfbfffbfffffffffdf",
  "dg19/bg15/bg57/9fdfff"]

/-- Packed bitset 30 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask30 : Nat := sunMask% [
  "ffdf5f99b51799d113999113b9dd13b995179df917ffffff9f99fbffffff99b393f991139b9113f9b997f9",
  "9ff3dddfd7g12/bbb333f99113f79d1b15951337f73bfd9f13bfb733ffffff95fd131d9d33f5951315b5f3",
  "15b717f59ff39f9d9f5d9517f7ff33f5ffd7g12/37b73315d513f3d11b11911b95d1fb19911b3bfb3b31f1",
  "1f95f91b19993b99999f13b11b15b35bffffff13911b59919ff7bffb55df5g19/91d11bf3951f139153fff",
  "fff1f9113b9b99b3391179ff91319bf3331b113ffffff9dbbbb33911f139113599157f1bf1357df77g12/3",
  "3b3f3119313f391fbf595f3f5d5f7f9f9f7f991f3f191f7fdfbf3f999fbf191f3f5b1f3f1b3f3f9fff3f7d",
  "5fff991f7f59ff3f5fff7g13/bbbfbf191f3fb911b15911355d5771f99f3b9d9fb31b117d5fd571f913b11",
  "911b11b31313b3133f91f71391135991f7f19f1377ff77g12/77f77799999g122/3f51f11f1171ff917fff",
  "fff3fff3731f157d5f9171df13f73f33799f99ff1f317ffffff9bff9f59f117f5fff755ff57g12/73f3371",
  "1f1f7ffbf1f199f1311df13199f1f399ff3b19f17ffffff199f33919f1757ff7f11bf13ffffff57dff7d99",
  "f9ff1df1375df5g13/3bbf73319f13f3b73f33f3373bf3373bb337ffffff37ff37ffffff3fb33733b377b3",
  "b33733b3373bbbb733b337fbb337f3bf3f77ff77g12/33b37733b337g121/3913f31913fb9d9bfb991373d",
  "9137339137f5f937fdd137ffffff75f57ff9b337319137fffffff9b137f19f3777df77g12/73bf7f319f37",
  "fb99fb55d5f7g12/3f95f33191ff95f9f39999fbffffff15b1f31fb3ff75d5f71393f35991f7f5dff755df",
  "f7g12/33f3ff3191f3g122/911bfff113ffd313ff9113ff9113ff911ffffd5fff9533ff9113ffb333ffb35",
  "3g14/b337ff9f13ffdfd7g14/b333ffb337f3d9fb5999f351dbf35f9ff3f999f371fbf7d5f9f3599ff355d",
  "dff51b9f359bbf7ff99ff57ddffd999f7f19ff3d5dff7g18/5199f3f3951fd5f557ffd53719f5177995173",
  "1953795fff7199d3791951711bd1799bf9f31951fffffff59b517ffbf97d7df5g13/33b77f11b5f7f3911b",
  "1f911399d9fbbbbbfb3bbf3f319917b5f95b1991f31191f3ddfddf5fff57f191f777f77f5f9117f19f1355",
  "df57g12/33b373159113fff77fbffbbb33f3337fff77bbf3f33ff337f7fb333bf33333f337ffffff33f37f",
  "3bf333ffffff7ff337fbff3f77ff77g18/3bf333ffb39f1fb3171ff317bffb9f3fb3177ff7579ffb373fb3",
  "3f1fb3179fff5f1fb3177ff757ffffff5fb317ffbf175fff57g15/337ffb317ff9f3f119fff13df1f1f9ff",
  "f399fff359f3f95ff1f199f3f119f1f91bf1fdfff5fb19f1ff39f1f599ffff59f1f55df5g13/3fbf3f99ff",
  "9ff3919f55d5dfffffff1f919f3bb3ff71919f9df99fffffff11959f51b1bf1fb39f339f9f53919f5f999f",
  "f19fdf55dfdg13/33b3bf11919ff7d55fffffff55d557599113799f13ffffffd5ff17dd913351f11351b11",
  "359f313719113fffffffbb377f19ff355df57g12/73b3335191g123/bbbbbddfddff9dddbbbfbfbb9bb9bb",
  "9d99fddf99b9999bbfbbfbb9dff9bdfbb9fb9999b9bb99bd999fff99f9ffddfdg13/bbbbbff99f9bg121/3",
  "b11b1bf11311ff1b5ff75779b1f331b11795ff131fb33333b33333b33351b31331f3f7g13/1bf13d5ff5g1",
  "3/77f777f1b113f7f55f11b11311f11399b99bbfb11339b117d7f93399b13355f5f711f113ffffff39b1f7",
  "33b9135fb1f7f5bf9755ff57g12/33b333fffffff7d55ffdfddff5d5d7fdd557fdd557fdf557f5fd57fdd5",
  "77fffffff5f557f5f757f5df57f7f557fdf557f5ff57f5dfd7g15/777ffd55ffb999f99b9df9dd99f999b9",
  "ff9999fb999ff9ff99f9999bf99999fddfddf99bb9fb9999fbfbbbfd9bd9ff99f9fddffdg13/bbbbbf99df",
  "df"]

/-- Packed bitset 31 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask31 : Nat := sunMask% [
  "ffdf5f99b11799d113999113b99113b991179df917ffffff9f99fbffffff99b313f991139b9113f9b117f9",
  "9ff3dddf57g12/bbb333f99113f7951b15951337f733fd9f133fb733ffffff95fd131d9533f5951315b5f3",
  "15b717f59ff39f9d9f5d9517f7ff33f5ff57g12/37b733159513f3911b11911b11d1fb19911b3bf33b31f1",
  "1f95f91b19913b99999f13b11b11b31bffffff13911b59911ff3bffb55df5g19/11911bf3911f139113fff",
  "fff1f9113b9b99b3391179ff91319bf3331b113ffffff99bbbb33911f139113599117f1bf1357df77g12/3",
  "3b3f3119313f391fbf191f3f5d5f7f9f1f7f991f3f191f7f5fbf3f999fbf191f3f1b1f3f1b3f3f1fff3f7d",
  "5fff991f7f19ff3f5fff7g13/bbbfbf191f3f3911b11911355d5771f91f3b999bb31b117d5fd571f913311",
  "911311b31313b3133f91f71391135991f7f19f1377ff77g12/77f77799999g122/3f11f11f1171ff117fff",
  "fff3fff3731f11795f91719f13f33f33799f99ff1f317ffffff9bff9f59f117f1fff755ff57g12/33f3371",
  "1f1f7ffbf1f119f1311df13199f1f399ff3319f17ffffff199f33119f1757ff7711bf13ffffff57dff7d99",
  "f9ff19f1375df5g13/33bf33319f13f3b33f33f33733f3373bb337ffffff33bf37ffffff3fb33733b33733",
  "b33733b33733b33733b3377bb337f3bf3f77ff77g12/33b33733b337g121/3913f31913fb9d9bf39913739",
  "9137339137f5f937f99137ffffff75f577f1b337319137ffffff79b137f19f3777df77g12/33bf3f319f37",
  "fb99fb55d5f7g12/3f91f33191f795f9f39999fbffffff11b1f31fb3f775d5f71393f35991f7f5dff755df",
  "f7g12/33b3ff3191f3g122/911bfff113ffd313ff9113ff9113ff9117fffd5fff9133ff9113ffb333ffb31",
  "3g14/b337ff9f13ffdf57g14/b333ffb337f399fb5199f351dbf35f9bf37999f371fbf7d5f9f3599ff355d",
  "dff51b9f351bbf77f99ff57ddff5999f7f19ff355dff7g18/5199f3f3951f55f557ffd53719f5173995173",
  "1953795fff719953711951711b51799bf9f319517ffffff59b517ffbf1757df5g13/33b73711b5f7f3911b",
  "1f911399d9fbbbbbfb3bbf3f319117b5f9131991f31191f3ddfddf5fff57f191f777f77f5f9117f19f1355",
  "df57g12/33b333119113f7f77fbffbbb33f3337ff7773bf3f33ff337f7fb333bf33333f337ffffff33f33f",
  "33f333ffffff7ff337f3ff3f77ff77g18/33f333ffb31f1fb3171ff317bffb9f3fb3177ff7579ffb373fb3",
  "3f1fb3171fff171fb3177ff757ffffff5fb317ffbf175fff57g14/b337ffb317f39f3f119fff13df1f1f9f",
  "ff399fff319f3f95ff1f199f3f119f1f11bf1f5fff5f319f1ff39f1f599ffff19f1f55df5g13/3fbf3f99f",
  "f9ff3919f55d5dfffffff1f919f3bb3ff31919f95f99fffffff11919f11b1bf1fb39f339f9f13919f5f919",
  "ff19f9f55dfdg13/33b3bf11919ff7d55fffffff55d557599113799f13ffffffd5ff1759913351f11351b1",
  "1351f313719113ffffff7bb337f19ff355df57g12/73b3335191g123/bbbbbddfddff9d99bbbfbfbb9bb9b",
  "b9999f9df99b9999bbfbbbbb99bf9b9fbb9fb9999b9bb99bd999fff99f9ffddfdg13/bbbbbff99f9bg121/",
  "3b11b13f11311ff135ff75739b1f331b11795ff131fb33333b33333b33311b31331b3f7g13/1bf1355ff5g",
  "13/77f777f1b113f7f55f11b11311f11399b99b3fb11331b11797f93319b13355f5f711b113ffffff31b1f",
  "733b1135fb1f7f1bf1755ff57g12/33b333fffffff7d55ffdfddff5d557fdd557fdd557f5f557f5fd57fdd",
  "577fffffff5f557f5f757f5df57f7f557fdf557f5ff57f5df57g15/777ffd557fb999f99b99f99d99f999b",
  "9fb9999fb999ff9ff99f9999bf99999fddfddf99bb9fb9999fbfbbbfd9b99ff99f9fddffdg13/bbbbbf999",
  "fdf"]

/-- Packed bitset 32 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask32 : Nat := sunMask% [
  "ffffffbbff3fffffffbffff3g10/3g30/3ffffbbbbbfb3fbbfb7g31/bbf33ffffff35fdd337ff7g19/b7fd",
  "5f3dff7fffffff7ffdf337fff7f5g10/7fffd7fffffffdfff7g12/b7ff7f3fff7ff3fbfbf7f31bfffffffb",
  "d35bfffffffbff9ff7fbfbfb9bg12/1bf7bffbfffffff7ff5ffbff9fffffffffdf5g20/3f37bf39fff57d5",
  "5fffffff5fd3d3fdfdffffffffdff91f3fbfbg13/bfbbfb77d5df13b993dfdfdfffffff5fdf77g12/33bbf",
  "f33b333g122/dfff5fdd5f5ffd7f1fdbffffddff7fbf1fffff7f1f993fffffff7ffb9f7fffff7f99ff1fbb",
  "1f5fbfffffffff7fff7g13/7fff7fbfbbbg122/7f7ff15f977fff937g11/775ff7ff7fb3f1ff1g11/bfff7",
  "f3f7ffffff9fffbf5fffb7ffffff5dff77g12/77ff3f37f3f7ffbffffbbfbbd9df9bd9dfdffddffff9ff9f",
  "ffffffd99fbfffffffdffffffbg10/dfffffdb9f9ffffffffddfdg14/bffffffbfbffffffffbffbffbfff7",
  "g13/7ff3g11/3g11/37f7fff7ffbffff3bf37fbffb7g10/77g13/3bf7ffbff37g123/7ff3ff53fbffdbfbf",
  "fff7fffdff7fff3fffff37fff7ffffffff7ff57ffff7f77ff5g13/7ffffff7fff77g12/7fff7fffff37fb9",
  "ffb55dg17/dff771ffff97fff3999fffffffff5ffff7fffffff5dfffffffff5b9ff7ffffff7ddff7g12/33",
  "ffff37bff3g122/d3fbfff313ffd333ffd3ffffd5f7ffff3ffffd5fffd5bg10/333fffff3g16/b7g10/d7g",
  "15/b3ffff337f3dffb59f9f37ffbf35ffff7fdddfff1ffffd7f9ff599fffffffff5ffdf37ffff7ff99fff7",
  "fdffdb9ff7ffffffddg23/3bbffff9fffdfff57ffffff19ff57fddff77d9f3fffffff199f3fffffff7fff3",
  "7bbbfff7d9fffffffff5bff97ffffffdfdf5g14/bbf7f3bbff7f7f3ffffbbffbfffffbffbg10/bfffbffbf",
  "f7ff7g22/b3ff77ffff7fbg27/77bbff37bg13/bbf3f7f3ffff77fff7f7fffffff7fb7bfbf33g16/3fffff",
  "3bbg23/7g21/337fff3ff3fb3373ffb37bg17/bffb37g16/7ffff3f77ff7ffffffff7ffff7ffffff7fff77",
  "g16/3fffbf37ff9fff119fffbfdfff1fdfffffdfff759fffd7ffff1d9fffffffffdg12/59ffff3bfff5b9f",
  "ffffffff5fdg17/bfffbbfffff39fff57d5dfffffff1fd3dffff7ff779f9f9ff99g13/5fffbfffffff77bf",
  "bf57fdff5f9f9fffffff5fdfdg13/33bfbf33b3bff7d7ffffffff55d55f59ff5ffddg13/1fffffbg10/15f",
  "7bf3fff5d5fffffffffbg28/73fbbg128/bbbfbg12/bbfbfbfffffff9df9fffff9bbbbbbfffffffdfff9bf",
  "ffffffddddffbb9bfdb9g27/bbbbbg128/3f3ff1fff17ffffff5ff7dffff5f773bf3fd7ff173fb33ffffff",
  "f7ff33773fbf7fff3g20/ddff5g21/b33ffff7ff13b11b15f11b9fffdffff5ff79bf1ff7fb3f9db13fffff",
  "ff5ff11bffffff7db1g38/33bb3fffffffffdffffdfddff5ddd7fffffffdddf7fdfffff7ff77fddf7g14/7",
  "fff7f5dfdg11/d7fffffffddff7g16/7fffffffffdfffffbfff9ddfbfdbdg10/bbfff9fffbf999fbffffff",
  "fdfffffffbfffffffffbfbfbg13/ddg22/bbffff"]

/-- Packed bitset 33 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask33 : Nat := sunMask% [
  "g34/3g30/3ffffffbfbff3fffff7g34/7g13/7fff7g25/3fff7g12/bfffff7g12/7ffff7g24/bg30/bfbfb",
  "fffffffbffbff7g20/3bf7fffbg49/7g24/dbdg17/1f3fbg18/bfb77d7dfb3bbb3dfdfdg25/33bbg383/dg",
  "26/1ff5g11/bg14/9fffff5g29/7fffff7ff7g14/dfdfdg14/9ff9fffffffd99fbg14/bg16/dfdfdg26/bg",
  "27/7g13/7ff3g23/37f7fff7ffbg14/7g25/3bfffffff77g154/3fffff37fff7g11/57ffff7f77ff7g13/7",
  "g24/7fffffffff7g32/bfffff7fff3999g14/7fffffff5dfffffffff5fdff7g24/77ffff7ffff7g134/d7f",
  "7ffdbg12/3fffff7ffff5g11/3f3fffff3g17/7g27/bg39/1fffff7fffff99g12/df3fffff7ff9bfff7fdf",
  "ffffff7g55/9ffdffffffffd9f3fffffff399g13/37fffffffd9fffffffff7ffff7g26/bfff7ffff7g32/b",
  "g12/7g22/bbg40/bbg21/7g23/7ff7bfbff3g23/bbg46/7g13/7ffff7g23/7g21/3f77ff7ffffffff7ffff",
  "7g35/7g14/dg16/59fffffffff1d9g22/ddfffffbfff5fdg29/bg41/bg45/dg53/d7f55g23/9g16/15ffff",
  "3fff5d7g39/3fbg390/dg19/3fb7g11/bbff3fbf7g51/77g13/57f55g14/dbf9fffff3f9db53g10/11bfff",
  "ffffdb3g38/33bbg21/7dddg14/dfffff7ff77fddf7g14/7fff7ffdfdg11/d7g55/bdg10/bbfffffffffd9",
  "9fbg27/bfbg43/"]

/-- Packed bitset 34 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask34 : Nat := sunMask% [
  "g34/3g30/7ffffffbbbfb3g165/bfbg13/bfbfbfffffffbffbg23/3ffffffbg10/7g45/bg17/dbdg13/dff",
  "f9fbfbfbg15/bbffffdddf9bb99g31/bbfbg140/dffdg18/9fffffff9ffdg12/9g13/9ffbbg166/7g11/9f",
  "7g24/1ff5g26/9g49/bfffffffffdbdf9bg13/9ff9ffffffffbbfbg25/dg60/bfff7g13/7ff3g11/7g11/3",
  "ff7fff7ffbffff3ff3g32/3ff7g130/7ffffffffbffdbg17/3fffffbffff7g11/57ffff7f7fff5g42/7fff",
  "ffffffbffbg25/bffffbffffbbfbg14/7g182/d3fbffffffffd3f3ffdbg12/3g10/dg11/733fffff3g45/b",
  "g23/bf3g13/1g11/99g14/3ffffffffb9fff7fdg46/dg16/dffdffffffffddg34/ddg54/7g38/7ff7g26/7",
  "g60/3g27/bfbf73g22/3fbg60/7ffbf7g47/77g55/9fffffffffbfdfffffdg10/59fffdfffff1d9g22/59f",
  "fffbbg47/bg31/df9fff9g17/bg11/bg62/7f55ffbffdg17/9fffffbg10/55ffbf7fff7f5g39/3ffbg370/",
  "3g18/dffffffff7bf3fffffff3fb7g15/3fbf7fff3g62/17f11fffffdffffffff9bf1fffffbf9db53g10/5",
  "1ffffffffdb3g38/b3fbg21/7dddg14/dg11/dff7g14/7fff7f7dfdg51/dfffffffffbfffbfffdg11/bfff",
  "9fffbg21/bfffffffffbfbfbg43/"]

/-- Packed bitset 35 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask35 : Nat := sunMask% [
  "ffffffbbffbg23/3g30/3ffffbbfffffffbffbg32/bbf3bffffffbffffbg47/b3ffff7g12/7g35/3fff7ff",
  "3fbfff7f71bfffffffbdbdffffffffbff9g23/1bf7g14/dffbff9g32/7fffbfb9fffdfdddg10/bfffffdg1",
  "2/9g19/bffbffffffffdbb99fdfffdg26/bbfffbbbfbbg122/dfffdfdd5fdffd7fffdfffffddffffbf1g22",
  "/bbf7fffff7fbbffdffbbf5g35/bfbbbg122/7f7ff9df9fffffdf7g13/dg25/bfff7f3ffffffffdfffff5g",
  "35/37f3f7g127/bfffffffff7g16/7g23/77f7fff7ffbg40/3bfffffff77g123/7ff3ff73fffffffbg15/3",
  "fffffbg16/77ffff7f7g52/3fffbffb5dg23/dg27/7g18/7g35/3fbff3g122/dbfbfffb9bffdff7ffdg13/",
  "3fffffdg18/3fffff3g45/bfffffffff3dfff7ffffbffffff5ffffffddffff9g27/37ffff7ffbffff7ffff",
  "dbg35/7ffffff9fffffff7fffffff79ff5ffddffffd9f3g23/37fbffff7fbfffffffff7bg30/bfff7bbff7",
  "f7f7g105/7fffff7g14/bg11/7g47/bg47/bffffbffbfbb7fffff7fbg21/bg17/7ffffff7g50/bfb7ff9ff",
  "f179fffffdfff1fdfffffdfffffbg35/bffff7bfff5g35/bffffff3bfff57f5ffffffff1ff3g44/77bfff5",
  "7fdff5g35/33f3fff7d7g10/d55fffffffffdg13/9g16/15ffff3g15/bg29/3fbg494/13b11bfff55f9g12",
  "/dbf9g22/11bffffff7fb3g39/3g12/dffffdfdfffdddf7fffffffdddfffdg29/7fff7f7g54/dfffffbfff",
  "ffffffdfdg11/bfffffffbg33/bfbg37/bfffff"]

/-- Packed bitset 36 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask36 : Nat := sunMask% [
  "ffffffbbffbg12/bg10/3g30/3ffffbbg87/ddg24/7g17/7g39/bfbfff73bfffffffbfbfbg10/bg23/3bff",
  "fffbg296/dfffffff7ffffdg11/dff7fbf1g19/7ffb9fffffff7ffbffdffbbg166/7ffbffbfffff9f7g11/",
  "77ffffffffbg21/7f3f7ffffffdg36/7g12/bffffbbfbbffffbbg16/bg26/bg65/bffbffbfff7g16/3g23/",
  "37f7fff7ffbffff3bf37fffff7g25/3bg132/7fffff73ffffdbg17/3fffffbg16/57ffff7f7g17/7g38/bf",
  "fbg23/7ffffffbg17/7ffff7g23/7g25/bg132/d3fbfff3bbfff3f3ffdfffffddf7ffff3ffffdg19/3ffff",
  "f3g45/bg17/bfbfffbfbfffffffdfdg11/9g19/3ffffffffbbfff7fdfffffff7g38/dg16/dfffffddff77f",
  "dg50/7g39/7g65/7ff7g57/bff3g15/7g40/bg58/bfffffbf7g21/bg25/7g56/9fffb3bfffbfffffffdfff",
  "ffdfffff9fffdg17/dg13/bffff7bg47/9g17/dg11/dfdf9ffb9g17/bfffffffffbfbfdffdffffffdg27/b",
  "g22/7f55fffffffffdg13/9g16/55ffbg47/3g373/3ffbfff3g25/dfff9g20/3fbf7fff3g56/bbbbbbf5f1",
  "1bg14/bf9ffffbbg13/5ff11bffffffffb3g39/3bbg21/5fdf7ffffffffddg33/7fff7f7g15/7g38/dffff",
  "fbfffbfffbfffdg11/bfff9fffbg33/bfbg43/"]

/-- Packed bitset 37 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask37 : Nat := sunMask% [
  "fffffffbff37bbfffffbfffbg10/3g29/bfffbfbfffff77g43/7fffff7ff77g24/dfffdfddfdg15/7ff77f",
  "dg17/7ff77g33/bfbffb33ffffffffbfbbbfffffffbf33ffffffbg16/3ffffffbg10/7g12/bg32/b7fffff",
  "77fffffffff9b9ffffdffff9f1ffff99fffbf3g15/bbbfffd5dffffd5g11/3fffdg18/3g11/7fffff7f7g1",
  "4/ddf7ffd5g29/7f7fffffffffdg13/7g32/9ffbb7b3f3d7f5f7fffffffffdff77b53fffffff1f91ffffff",
  "ff3ff79bf7fff7ffffff9bbbbbfffffff3ff3fffff77g15/7f7g132/bffbf7fff9b7g12/7ffffffffbbf9f",
  "f93g11/bffffbf7ffffff9fffbg12/75fff77g15/b37ffffffffbffffbbfb7f1df1ffffffffddffffbbf9f",
  "ffffff7bbf3fffffff7fff7ff1ff9fffffff57fff7fffffff9ff9f7fff7g17/77fffffff7f7fffffffffbf",
  "3f7g13/7ff3fffffffffb73g11/3ff7f777ffbbfff3bb3g17/77g13/3fb77g128/97fffff73ffffdbfff9f",
  "ffffdff7ffb7bfffffbfffd73g10/57ffff777g22/3fffdf7g17/7fffffffffbffbg23/7fbffffbffffbbf",
  "bfffffffff3ffff7g12/7ffff7g12/7ffff7g13/bg132/d3fbfff333ffdb73ffdbfbffd7f7fff33ffffdff",
  "ffddbg10/733fff373g29/7g15/3f7ffffffffdffffffbf3f3fbf3ffffffffddfff1fbfffffdfff99g14/3",
  "f9bbffffb9fff7fdfffffffff3fff3fdg151/7g30/7fffffff7ff7g18/77fff7ff7fff7g46/7fffffbbbb3",
  "g13/7f7fff77ffffbbbfbfbbg14/bf77f3ff3bbg16/3g40/bf7fffbf7g21/bff7fbbg19/77g23/7g20/bf7",
  "ffffffff9fffb7bfff9fdfffffdfffffdfff759fffbfffff1d9fffffffffdg11/b59ffff3bg15/5fdg29/d",
  "g17/9fbffffffffddddf9fff9g17/bffffb9fbfbfbg14/9ffdfddffdg13/bbfbbg20/7d5dffbdf9fffdg13",
  "/9fffddbg10/75ffbf79ff7f5bg14/3g23/3f73g129/bbfbg13/bfbfbfffffff9df9fffff9fbbbbbffffff",
  "f9ffffbffffdffdfddf9bb9bbfffffff9g23/bffbg128/7f3fffbff779fff1fffffdffffdff77b33fdfff9",
  "f1fb33g14/1b337bff3g15/5ff1fddff5g26/7f7ffbbbbbb91f15bfbfb9bffffff79b31ffffbbff9f53g20",
  "/db3g20/dg17/b3fbg11/7fffffffff5d5f7ffffffffddf7fdf57ffffffffdf57g14/7f777f5dg16/dffff",
  "fddff7g26/bfffffbfffbfffbfffffbfffffffffbfffbfffbfbfbg17/bfbfbfffbfbfbfbg11/bg31/"]

/-- Packed bitset 38 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask38 : Nat := sunMask% [
  "g19/bfffbg10/bg208/bfbg13/bfbfbfffffffbffbffffffbg16/3ffffffbg10/7g45/bg17/dbdg16/99ff",
  "fbf3g15/bbbfffd5dfffffdg11/3fffdg18/bg11/7g28/dg99/dffdg18/bfffffff9ffdg12/9bg12/9bffb",
  "bfffffffbffbg166/dbg22/bbf9fff3g25/9g17/5fff77g16/77ffffffffbg10/3df1g14/bbf9ffffffffb",
  "bfbfffffff7fff7fffffbfffffff57fff7g16/7g17/7g20/bg17/7ff3fffffffffbf3g11/3fffffffffbff",
  "ff3ff3g17/77g13/3ff77g129/7g11/dbg17/bfffffbffff7g11/57g29/3fffff7g17/7fffffffffbffbg2",
  "5/bg10/bfbfffffffffbffff7g35/7g13/bg132/d3g10/db7fffdbg12/3ffffdfffffdg11/737g35/7g15/",
  "bf7g21/bfbg13/5fffffffdfff99g14/3fbbbffffb9fff7g11/7fffffdg190/7ff7g26/7g60/3g25/bbbfb",
  "ffbg19/3ff3bbg16/bg46/bg23/bffffbg68/7ffffffff9fffffffffbfdfffffdfffffffff759fffbfffff",
  "1d9fffffffffdg11/b59ffffbg16/5fdg47/dg11/dfdf9fff9g17/bfffffffbfbfbg14/bffdfdfffdg267/",
  "bbfbg13/bfbfbfffffff9ff9fffff9fbbbfbfffffffbffffbfffffffffddffbffbbg31/bffbg130/3fffff",
  "fffdfff5g13/77bf3fdfff9f3fb7g23/3g15/5ff1ffdff5g28/7ffffffff93f17ffbfbfbffffff79bf3fff",
  "fbbff9f53g20/db3g38/b3fbg23/dg15/dg11/dg41/dfffffdg30/bfffffffffbfffbg15/bfffbg25/bfbf",
  "ffffffbfffbg11/bg31/"]

/-- Packed bitset 39 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask39 : Nat := sunMask% [
  "g12/bbfffffbfffbg132/dfffdfddg79/bg54/7g17/7g45/bg17/9fdfffffffffdfdffff9dfffbg17/bfff",
  "ffdfdg17/7g22/bg40/dg32/7g23/7g35/bffffffd7f5g17/dffffffff1ff7g11/7fbf7fff7ffffff9bfff",
  "bfffffff3ff7fffff77g17/7g141/dg14/7g11/dfff7g18/7ffffffdg16/75fff77g16/77ffffffffbg10/",
  "1df5g17/dffffffffbbf7g11/7fffffdfffffffdffff7fffffff9ffdfffff7g17/77fffffffff7ffffffff",
  "fbf3g28/b77g11/7ff7ff77fffffffbff7g17/77g13/3fb77g128/d7g16/bg23/d77g10/77fffff77g26/d",
  "f7g17/7g249/d7g10/db7fffdg12/bfffffdg17/777fffff7g29/7g15/bf7g19/3fbg17/bfffffdfff9bg1",
  "4/3fbbfffffb9g15/7fff3fdg190/7ff7g23/7ff7g59/b3g25/bfbfbg17/bffff3ff3fbg63/bg23/bff7fb",
  "g20/77g23/7g20/bf7g18/9fdfffffdfffffffff7fdfffbfffff1ddfffffffffdg11/b5dffffbg16/5fdg5",
  "9/dddf9fffdg25/bfbg16/9ffdfdg17/bbfbg21/7ddffffdg23/dg13/7ffffffff7g41/7g132/bbfbg13/b",
  "fffbg18/bbbg24/dff9bfffbg31/bg133/7ffffffff9fff5g13/7fffffdfffdf1fbg21/bff7g21/dff7g28",
  "/7fffffffff1f57ffbfffbffffff7g12/9f7g21/db7g38/bbg43/dfffffffffdg41/dfffffdg30/bffffff",
  "fffbg53/bfffffbg47/"]

/-- Packed bitset 40 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask40 : Nat := sunMask% [
  "fffffffbff37fffffffbfffbg10/bg35/bg56/7ff77g28/dg82/bffffb33g11/bg11/bg23/3g17/7g166/7",
  "fffff7f7g15/df7ffdg30/7f7fffffffffdg46/dg24/dff7fbg21/3fff9g13/9ffbg203/bbg24/7ffffff9",
  "g17/5fff77g16/77ffffffffbffffbbfb7g20/bfbg19/7fff7ff3g15/7g16/7g17/7g41/bg23/3ffffffff",
  "fbfffffff7g17/77g13/3ff77g129/7fffff73g29/bg16/57ffff7g30/7g17/7g249/d3fbfff333fffffff",
  "fdfffffdff7ffffbffffdg18/b3fffff3g29/7g15/bf7g15/bf3g15/dg11/dg19/3fbbfffffb9fffffdfff",
  "ffffffbfffffdg151/7g65/7ff7g176/bf7g53/7g47/7ffffffff9fffb7bg11/dfffffdfffff9fffbg17/d",
  "g11/b5bg21/5fdg29/dg17/9fbfffffffffdfdfdfffdg17/bfffffffbfbfbg14/bffffdfffdg13/bbffbg2",
  "6/bffbfffdg13/9g16/75ffbg47/3ffbg130/bfbg13/bfffbg10/9fffff9g18/bfffffffdfddffff9fffff",
  "ffffbg23/bffbg130/3fffbff77g24/dfff9g20/1fff7fff3g15/dff9ffdff5g31/bbbbbbfffffffbffbff",
  "fffff7fbf9ffffbbg26/db3g38/bffbg34/ddf7g31/7fff7ffdg16/dfffffddg29/bfffffbg13/bfffffff",
  "ffbfffbfffbg21/bfffffffffbg15/bg31/"]

/-- Packed bitset 41 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask41 : Nat := sunMask% [
  "g10/77fffffffbfffbg44/bg58/7fff7g24/dfffdg44/7ff77g33/bffffbb7g47/7g17/7g174/7g15/df7f",
  "fdg32/7g23/7g36/b7fbg17/dg30/dff7fff7ffffff9g12/3ff7fffff77g17/7g156/7g34/7ffffffdg17/",
  "5fff77g16/77ffffffffbffffbbg23/bg21/7fff7g18/7fffffffbffffffff7g17/7ffffffff7g56/7g17/",
  "7g17/77g13/3ff77g136/7g18/7g27/d7fffff7g29/7g17/7g249/dbfffffb77ffffffffdfffffdff7ffff",
  "fffffdg19/7fffff7g29/7g15/bf7g17/7g47/3fbbfffffbbg15/7fff7g214/7fffffff7fff7g52/bg29/b",
  "g21/bffffbg62/bf7g53/7g45/bf7ffffffff9fffb7bg11/dfffffdfffffbfffbg17/dg11/b5bg21/5fdg5",
  "9/dfdfdfffdg25/bfbg16/bffdfdg17/bffbg34/dg31/7g184/bfbg13/bfffbg35/bfffffffdfdffdffffb",
  "g31/bg131/7fffffbfff7g15/dff7fbfffdg24/1bff7bg18/5ffdffdffdg31/bbbffbfffffffbg10/7fbg3",
  "4/dbg39/bg38/dg39/dg17/dg36/bfffffbg23/bfffbg35/bg47/"]

/-- Packed bitset 42 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask42 : Nat := sunMask% [
  "ffffffbbf7bfbbfbbfbfb33fffff7fffbf3fffffbg19/bbf3fbfbb7bbfffffffbfbbg32/bb33bg28/7g31/",
  "7g21/7g31/7fff7ff3f1fbfff73bfff1fbf999g12/1ffffdbg14/3ff1ffdg11/b9b9ffff79g33/df5bg121",
  "/bb3fbfff7g11/bg10/bffffffbg16/bfffffb3fbfffffbfffffffbf3g28/bffffbb3fbffdfffdfdffffff",
  "fff1f9fffffffff3fbg21/7fbfff7fffff7fbfffdg41/9fbg124/3f71f99f9ffbff99fffffff7fff7f3fff",
  "ffddf9bg14/bfffff1f3ffffffffdfff9ffbf31g26/bffff1ff3g123/bbfffb3ff3ffbff3g17/3g20/3ff3",
  "f33fffffbbfff73bf3fffff7g26/3bfff7fbf3g122/3f53fb3f53fbbfdbfbbfd3fffffff3ffffffffdbg13",
  "/7ff57ffff7g17/7g27/3ffffffff3g243/99fbfffbbbfffbfbffdd3fffdf7fff9f1ffffddg15/bfffffbf",
  "fbg45/bfffffffff3f9fffff9fbfffbfb5fbffffdfdffffffffddf9g21/bbbffffbbfff7fffffbfbg32/5b",
  "fffbffd5dfdff5ffffffff5df5ff7ddfdf7fdfffdg23/ddffff7ff7g44/5ffffffff57ffff5fffdg18/dff",
  "ffdfdg15/dfdfffffffff7f7ff7ff77fffff7g26/7f7ff7ff77fffffffbfffbffbffbf7fff7fffffff3fff",
  "ffffffbg26/bffbg11/3g31/7ffffffffbbfffbb7fbffb3ffffbbfffff7fffffffbffbbg17/7fffbg48/bf",
  "fffbbbfff9fff979fffbfffff1fdfff7fdfffffbfffdg17/d7ffffdfffffffbffff79g39/9ffffff39fffd",
  "7d5ffffffff1f91g10/dfff9ff9g14/73bfff1fb3ff73bfff5391g34/bfff5fd7ffffd75g10/55ffff57ff",
  "fdf5g11/9g14/bf51ffbfffbg13/bf77g26/bf7g369/3b11f9bf53fffffff5ff77g13/9dffbg14/bbbffd9",
  "bbfff3f7g39/7f7g12/7f91b13bfff11b99bfbfffffdf7fbf9fdff9bg13/d1f11fffffff7fb3ff73b95g34",
  "/7g12/7ffdfdfff5g11/dfd7g32/5fffff7g14/7g33/dfffff9dbfffb9fffff9ffdf9bffffddffffffff9f",
  "fbbg21/bbg10/bbbg37/9fdfff"]

/-- Packed bitset 43 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask43 : Nat := sunMask% [
  "ffffffbbg26/3g30/bfbffbbfffffffbffbg32/bbf3bg60/7g53/7fff7ff3f3fffffffbfffffffbdbg12/9",
  "fffffbg14/bff1g22/79g33/dfdbg242/dfffffdg11/dg11/bg35/bg174/7ff99fffffff9g14/3g24/bfff",
  "ff3fbg50/1ff3g128/b3fffffbg20/7g20/bff7f77fffffbg41/3ffffffff7g124/73fbfffffffffbg13/3",
  "fffffffffbg16/77ffff7g17/7g36/3g243/dbfbfffffbfffbfbffdg19/dg24/bg45/bfffffffff3ffffff",
  "fffbfffffb5ffffffdg11/dg30/bffff7fffffbg34/5bffffffdfdfdg11/5dfffffddfff7fdg33/7g47/5f",
  "fffffff77g27/dffffdg17/dfdfffffffff7ffffffff7g32/7fffffff77g14/bffffffff7g44/bffbg11/b",
  "g40/bbg10/b3g23/bg17/7g58/bbfff9fff979fffffffff1fdfffffdfffffbg35/bffff79g39/9ffffff39",
  "fffd7dfffffffff1fd3g10/dg23/bfff3ff3ff73bfffdb99g38/5ff7ffffd75g10/55fffffffffdg13/9g1",
  "6/51ffbg17/bf7g27/bg494/7f91bffbfff11b9g13/bf9g22/55fffffff7fb3g54/7ffdfffffdg11/dg35/",
  "7fffff7g54/9fbfffbfffffffffdfdg19/bg33/bfbg37/9fdfff"]

/-- Packed bitset 44 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask44 : Nat := sunMask% [
  "ffffffbbffbfffffffbfffbg11/3g30/bffffbbg10/bg97/7g21/7g38/7fbffffff3fffffffff9bg12/1ff",
  "fffbg14/7ff1g15/dfdg166/7g59/7g17/7g40/dg15/9f9fffffffff7fbg21/7fbfff7fffff7fbfffdg168",
  "/7f7ffbffbfffff9g14/7ffffffffbg21/5f3ffffffffdffffffffbg164/bbffbffbg20/3g20/7ff3g13/7",
  "3ff7fffff7g26/3g133/7ffffff3ffffdbg22/dbg16/57ffff7g17/7g280/dbfbfffbbbfffbfbffdfffffd",
  "fffffff3g30/bg45/bfffffffffbfffffffbfbfffbfbg43/bbbffffbbfff7fffffffbg40/dg15/ddfffffd",
  "dfff7fdg27/ddffff7g56/7g65/7ff7g60/bg26/bg29/bg58/b7ffffb3fffffbg17/bg17/7fffbg59/9fff",
  "b7bfffbfffff9fdfffffdfffffbg21/dg13/bffff79g46/b9g15/9f9g11/dfff9ffbg20/bfbbffffbfffdb",
  "99g34/bg11/d7g11/55fffffffffdg13/9g14/bf51ffbg19/77g26/bg371/3f3ffbfff3fffffffdg17/ddf",
  "fbg19/d9fbfff7f7g65/15b9fbfbfffffffffbf9ffffbg14/d1f11fffffff7fb3g63/7g13/dg33/5fffff7",
  "g14/7g39/9fffffbfffffffffdf9g15/9fffbg21/bg11/bg45/"]

/-- Packed bitset 45 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask45 : Nat := sunMask% [
  "ffffffbg25/bfffffffbg19/bfffffffbfbg11/bg525/dg11/dg11/bg35/bg175/dfdfffffffff9g23/bg3",
  "5/dg37/dg131/bg53/bg182/7bfbfffffffffbg13/bfffffffffbg16/7fffff7g299/bfbfffffbfffbfbg2",
  "2/dg24/bg45/bg26/dg49/bg45/dfffffffffdg13/dfffffffffdfffdg81/dffffffff7g28/dg93/bg23/b",
  "g39/bg11/bg40/bg11/bbg23/bg81/bfff9fdfffffffff9fdg11/bg35/bfffff9g39/dfffffffbfffdfdff",
  "fffffff9fdg11/dffffffbg16/bfffbff3ffffbfffdf9g39/dff7fffff7dg10/7dg11/dg11/9g17/9fffff",
  "fbg15/7g29/7g503/39b9g13/bf9ffffbg17/7dfffffffffb3ffffbbdg34/7g124/dfffffbfbfffbffffff",
  "fffdfdg19/bg33/bg39/dfdfff"]

/-- Packed bitset 46 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask46 : Nat := sunMask% [
  "ffffffbbfffffffbbfffffbfffffffffbg35/bfbffffffffbfbbg97/7g60/7fbg15/ddg13/9fffffbg14/7",
  "ff9ffdg20/bg279/dfffdfdg11/9g11/bg21/7fbfff7fffffffbfffdg197/7g30/dg179/bfffff3fffffbg",
  "20/bg20/7ffbg13/77g35/7g134/bg11/bg23/bg321/dffffffffbg14/dfffffdg23/bffffffffbg55/bg1",
  "8/bg40/bbfffffbbfff7fffffbfbg40/dfdg13/dg11/7fdg27/dfffff7g85/dffffdg17/dg16/7g53/bfff",
  "fffbg16/bfffffffffbg29/bg52/bg18/bg17/bg21/bg48/bg10/9fff97g10/9fdfffffdfffffbg21/dfff",
  "ffdfffffffbffff79g46/39fffd7dfffffffff9f9g11/dfffdg17/7fffff1fbfff7fbfffdb9g35/bg11/df",
  "dg11/dfffffffffdfdg11/9g17/9ffbfffbg13/bg401/3ffdf9g11/dg17/ddffbg19/d9bffff7g41/7g25/",
  "bdf9bffbfffffdf7fbf9ffffbg14/d9fb9fffffff7fbbff73bbdg50/dfffff7g47/5fffff7g54/9fbfffbf",
  "ffffffffdf9fffffdfffffffff9fffbg33/bg45/"]

/-- Packed bitset 47 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask47 : Nat := sunMask% [
  "ffffffbbff37ffffffbbffbbffff77ffbfbg18/bffffffffbfffffbfbbg52/7ff7ff77g16/77g55/7ff77g",
  "32/d95fffbf3fffffffffbfffffff7fffff9fffffbg11/9fffbd1fffbg11/df5g17/5g146/7dffffffff7g",
  "15/df7ffdg24/dfffffff7ffffffffddfffffffff7fff7g32/dffff7fff7ffffff9g11/7fbg21/13bfff77",
  "fff7ffffff9g12/3g23/7fff7g127/3g26/777ffffffffbbg12/7bbfffff9fff7ffffff9g12/5ffff5dff7",
  "7g13/3ff77g10/7ffbbfbffffffffbffbfffffffffbfbg19/77ff7f73fff3g11/7fffffffbffbf7fff7g17",
  "/77fffffff3bf7ffbffbg19/7fffbg19/b7bf3fffffffbfbfff3fbg10/bffbf7fff77g12/b3ff77g129/9f",
  "ffffb3g17/77fffffffff9bg16/d7g30/7ffff77g16/7g249/9fffffff33ffffffff9fffffdff7ff9fbg17",
  "/33ffbfffffbff3g29/7g14/bfb3fffffffbfffffffbf7ffffffffbg40/bbfffffbbff7g12/7fff7g32/dd",
  "dff7fff7ffffffddfffffddff77fdg27/ddffff75dfdg18/7dfdfdg27/dd7g27/dffffffdg14/dffdg10/d",
  "dff7fff7ffffffff7g43/bg29/bbg11/3fffffffbfffffffffbg58/b77g10/bg17/bg11/37ffff7fffbff7",
  "g28/7g16/b37ffffffff9fffb7bfffffffff9fdfffffdfffffbfffbg17/ddffffdfffffbfbfffff9g11/df",
  "ffdfdg28/b9fdg13/9f9fbfffffffffdfdfdfffdg11/dffbffbfbfbfffbfbfbfdf99fffffffffbdfffdfff",
  "dg13/bbbbbg33/df7g11/bg16/d3ffbg24/dfffffdf7g14/bffbg128/bfbfbg13/bfffbffffffffdf9ffdf",
  "f9g11/bbddffffdffffffddddfdfb9fffffffffbdffffddfdg14/bbg130/3f9dbbbfffbffffffdg17/ddff",
  "bg11/bfffffff51bff3f5fbg15/5ffb3fdffdg14/7fff7g24/9bffbfffffdf7fbf9ffffbbg13/13fd1ffff",
  "fff3db9ff3fb95g31/bfbbbbffffffffdd7g21/dd77fffffffdg17/dfdfff5fff7fddfffffff77fffffff5",
  "ff7g23/7fffffffff9dffffbbffffffff9f9fffffddffffbfff9ffdbg13/dffdffdfbfffffffffbfbg13/b",
  "g31/"]

/-- Packed bitset 48 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask48 : Nat := sunMask% [
  "fffffffbff3fffffffbffffbg10/bg35/bbg58/7g112/bffffff3fffffffffbg13/bfffffbg15/bf3fffbg",
  "13/7g285/dffff7g22/7fbg21/3fbffff7g10/9g168/7g28/7ffffffffbg21/dg10/9g12/dffff7dg35/bb",
  "fbg21/bfbg23/7ff3g32/7g17/7ffffffff7g28/7fffbg21/bf3g13/3fbg15/7fff7g13/b3g140/3g28/db",
  "g16/d7g35/7g17/7g249/9fffffffbbffffffff9fffffdfffffbfbg21/bfffffbffbg46/bg16/bg51/bbff",
  "fffbbg52/dg15/ddfffffddfff7fdg28/dffff7ddg23/dfdg97/7g87/bg29/bg58/bg101/bg10/9fffb7bf",
  "ffffffff9fdfffffdfffffbfffbg17/dg11/bfbfffffbg11/dfffffdg29/dg15/9f9fbfffffffffdfdfdff",
  "fdg17/bfffffffbfbfbfdfb9fffffffffbdfffffffdg13/bbbfbg33/dg13/bg17/3ffbg24/dg22/bffbg36",
  "8/7fbfbbffffbffffffdg17/ddffbg20/9fffbfffbg19/bfdffdg43/9bffbfffffff7fbf9ffffbbg13/1ff",
  "d1ffffffffdb9g38/bfffbfffffffffdg24/dg33/5fffffdg17/dg26/7fffffffff9fffffbfffffffff9f9",
  "g11/bfff9fffbg21/bfffffffffbfbg45/"]

/-- Packed bitset 49 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask49 : Nat := sunMask% [
  "g10/77fffffffbfffbfffff7g38/bg58/7ff77g17/7g93/bffffbf7g47/7g17/7g174/7g15/df7ffdg32/7",
  "g23/7g37/7g46/7ffffff7fff7ffffffdg12/7g27/7g127/7g28/7g34/7ffffffdg12/5ffff5dff77g13/7",
  "ff77g13/bbg23/bg21/7fff7ff3g23/bffffffff7g17/7ffffffff7g56/7g35/77g13/3ff77g129/dfffff",
  "f7g18/7fffffffffdg17/d7g35/7g17/7g257/73ffffffff9fffffdff7ff9g29/bff3g29/7g17/7g26/bg4",
  "0/bbfffffbbg15/7fff7g189/dg14/dffdg10/ddff7fff7g52/bg29/bg89/bf7g53/7g45/bf7g12/bfbg11",
  "/dfffffdfffffbfffbg17/dg11/bfbg21/dfdg59/dfdfdfffdg25/bfbfffdffbfffffffffbdfffdg17/bff",
  "bg34/dg31/7ffbg47/bg133/bfbg13/bfffbg43/dfdffdffbfffffffffbdffffddg16/bg131/7fdfbfffff",
  "bg24/dg24/1bff3g19/5fffbfdffdg44/bg10/7fbfdg19/1ffd5ffffffffdbfff3fff5g31/bg14/dg22/dd",
  "g57/dg42/bg23/bg29/bfffffffffbg47/"]

/-- Packed bitset 50 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask50 : Nat := sunMask% [
  "ffffffbbg10/bfffbfffffffffbfbg33/bfbbg171/ddg29/9fffffbg17/9g15/dfdg17/dg272/7g10/9g35",
  "/53ffff77g10/dg36/7g131/7g28/7g30/dg23/dffff7dg149/3fffffbg26/bg20/7ffbg13/7g36/7g133/",
  "dg35/dbg330/bg14/dfffff9fbg21/bffffffffbg44/bg10/bg18/bg40/bbfffffbbg53/ddg13/dg11/7fd",
  "g27/dfffff7fdg23/dfdg28/dg28/dg24/dg10/ddff7g87/bg29/bg58/bg12/bg17/bg21/bg48/bg14/b7b",
  "fffffffff9fdfffffdfffffbfffbg17/dfffffdfffffbfbfffff9g11/dfffffdg28/bg16/9fbfbffffffff",
  "fdfdfdfffdg14/bffbfbfbfffbfbfbfdf9g10/bdfffffffdg15/bg35/dg13/bg16/dbffbg24/dfffffdg38",
  "8/3fddfbg11/dg17/ddffbg19/d9bffff5g23/dffdg14/7g28/9bffbfffffdf7fbf9ffffbbg13/dbfd9fff",
  "ffff3fb9ff7fb9dg70/dg33/5g23/dg37/dffffbfffffffff9f9fffffddg32/dfbg11/bg45/"]

/-- Packed bitset 51 in the quad geo6r05neg z certificate. -/
noncomputable def certificateQuadGeo6R05NegZMask51 : Nat := sunMask% [
  "fffffffbg10/bbfffbffffffffbg29/bfffffbg233/bg304/7g46/57ffff77g10/dg12/7g23/7g131/7g28",
  "/7g30/dg23/5ffff7dg35/bg46/77ffff73g23/bg35/7g28/7g23/bg11/bfffff3g35/b7g133/9fffffbg2",
  "9/9g331/bffffffff9fffffdfffff9g32/bg74/bg40/bbfffffbbg15/7g37/dg14/dg11/7fdg33/7fdfdg2",
  "1/dfdg57/dffffffdg17/dg10/ddff7g107/bg68/bg101/bg14/bfbfffffffff9fdfffffdfffffbfffbg17",
  "/dfffffdfffffbfbg23/dg45/9g13/dfdfdfffdg11/dffbffffbfffffbfbfffdff9fffffffffbdg21/bg37",
  "/dg34/bg30/dg150/bfbg13/bfffbg13/dg17/dffffdffffffdfdffdff9fffffffffbdffffddg148/7fdfb",
  "fffffbffffffdg17/ddg22/d9bffbf5g17/7fffbfdffdg43/9bffffffffdf7fbfdffffbg14/9bfddffffff",
  "f3db9ff7fffdg31/bffbfbg33/dfffffffffdg23/5g23/5g37/dffffbfffffffff9fdfffffdg33/dfbffff",
  "fffffbg47/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3600/"])
private noncomputable def m2 : Nat := certificateQuadGeo6R05NegZMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo6R05NegZMask1
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := (sunMask% ["g3600/"])
private noncomputable def m5 : Nat := certificateQuadGeo6R05NegZMask2
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := (sunMask% ["g3600/"])
private noncomputable def m8 : Nat := (sunMask% ["g3600/"])
private noncomputable def m9 : Nat := certificateQuadGeo6R05NegZMask3
private noncomputable def m10 : Nat := certificateQuadGeo6R05NegZMask4
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R05NegZMask5
private noncomputable def m13 : Nat := certificateQuadGeo6R05NegZMask6
private noncomputable def m14 : Nat := certificateQuadGeo6R05NegZMask7
private noncomputable def m15 : Nat := certificateQuadGeo6R05NegZMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo6R05NegZMask9
private noncomputable def m16 : Nat := certificateQuadGeo6R05NegZMask10
private noncomputable def m17 : Nat := certificateQuadGeo6R05NegZMask11
private noncomputable def m18 : Nat := certificateQuadGeo6R05NegZMask12
private noncomputable def m19 : Nat := certificateQuadGeo6R05NegZMask13
private noncomputable def m20 : Nat := certificateQuadGeo6R05NegZMask14
private noncomputable def m21 : Nat := certificateQuadGeo6R05NegZMask15
private noncomputable def m22 : Nat := certificateQuadGeo6R05NegZMask16
private noncomputable def m23 : Nat := certificateQuadGeo6R05NegZMask17
private noncomputable def m24 : Nat := certificateQuadGeo6R05NegZMask18
private noncomputable def m25 : Nat := certificateQuadGeo6R05NegZMask19
private noncomputable def m26 : Nat := certificateQuadGeo6R05NegZMask20
private noncomputable def m27 : Nat := certificateQuadGeo6R05NegZMask21
private noncomputable def m28 : Nat := certificateQuadGeo6R05NegZMask22
private noncomputable def m29 : Nat := certificateQuadGeo6R05NegZMask23
private noncomputable def m30 : Nat := certificateQuadGeo6R05NegZMask24
private noncomputable def m31 : Nat := certificateQuadGeo6R05NegZMask25
private noncomputable def m32 : Nat := certificateQuadGeo6R05NegZMask26
private noncomputable def m33 : Nat := certificateQuadGeo6R05NegZMask27
private noncomputable def m34 : Nat := certificateQuadGeo6R05NegZMask28
private noncomputable def m35 : Nat := certificateQuadGeo6R05NegZMask29
private noncomputable def m36 : Nat := certificateQuadGeo6R05NegZMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo6R05NegZMask31
private noncomputable def m37 : Nat := certificateQuadGeo6R05NegZMask32
private noncomputable def m38 : Nat := certificateQuadGeo6R05NegZMask33
private noncomputable def m39 : Nat := certificateQuadGeo6R05NegZMask34
private noncomputable def m40 : Nat := certificateQuadGeo6R05NegZMask35
private noncomputable def m41 : Nat := certificateQuadGeo6R05NegZMask36
private noncomputable def m42 : Nat := certificateQuadGeo6R05NegZMask37
private noncomputable def m43 : Nat := certificateQuadGeo6R05NegZMask38
private noncomputable def m44 : Nat := certificateQuadGeo6R05NegZMask39
private noncomputable def m45 : Nat := certificateQuadGeo6R05NegZMask40
private noncomputable def m46 : Nat := certificateQuadGeo6R05NegZMask41
private noncomputable def m47 : Nat := certificateQuadGeo6R05NegZMask42
private noncomputable def m48 : Nat := certificateQuadGeo6R05NegZMask43
private noncomputable def m49 : Nat := certificateQuadGeo6R05NegZMask44
private noncomputable def m50 : Nat := certificateQuadGeo6R05NegZMask45
private noncomputable def m51 : Nat := certificateQuadGeo6R05NegZMask46
private noncomputable def m52 : Nat := certificateQuadGeo6R05NegZMask47
private noncomputable def m53 : Nat := certificateQuadGeo6R05NegZMask48
private noncomputable def m54 : Nat := certificateQuadGeo6R05NegZMask49
private noncomputable def m55 : Nat := certificateQuadGeo6R05NegZMask50
private noncomputable def m56 : Nat := certificateQuadGeo6R05NegZMask51

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9068]
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 30 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [38265, 29809, 9093, 22286, 37266, 126983, 52750, 54380, 22476, 40809, 50722, 221451, 75539,
    100619, 63225, 127119, 214874, 257558, 127163, 63272, 54946, 31015, 34205, 40906, 119930,
    40882, 127037, 232486, 153136, 119863, 119907, 103387, 27773, 63365, 55051, 164295, 31320,
    83155, 75994, 9486, 111938, 75647, 546, 63638, 206979, 22870, 314617, 236172, 155094, 152859,
    27522, 55120, 40973, 172712, 170166, 242839, 243010, 86841, 89545, 76796, 63840, 98618,
    196725, 176329, 22991, 155470, 49898, 243115, 261702, 31383, 265793, 28406, 175464, 63809,
    35676, 297608, 41221, 50920, 38585, 120300, 10704, 134095, 10600, 1360, 51686, 76364, 164749,
    226115, 226142, 23549, 237908, 170983, 1675, 100891, 100908, 206311, 214372, 181339, 64653,
    37982, 164514, 41121, 1386, 120636, 112242, 243066, 10284, 27984, 181356, 10814, 48358, 48387,
    263196, 38144, 80551, 80390, 160480, 51679, 56151, 1143, 24290, 134149, 40410, 51289, 222019,
    28156, 100927, 28426, 56009, 211802, 282965, 166090, 224855, 81212, 12279, 120983, 28539,
    56519, 80918, 64002, 1021, 111558, 76121, 236610, 12130, 284396, 173380, 12307, 1890, 215456,
    80478, 266305, 85925, 77381, 262318, 162742, 181437, 56455, 226218, 240274, 78230, 112399,
    241205, 35986, 220171, 32266, 41369, 285172, 28922, 3360, 247096, 287105, 92176, 38972,
    251735, 134624, 92216, 99741, 87051, 102437, 184230, 222273, 173486, 252840, 143300, 121256,
    83765, 120802, 56841, 165375, 65871, 90083, 171241, 185929, 134233, 40370, 24032, 83832,
    35783, 28243, 316371, 252352, 112570, 36233, 132381, 57269, 211324, 98886, 153618, 222427,
    66801, 138499, 273006, 143216, 251688, 43387, 122257, 43425, 93758, 201333, 66873, 235120,
    43819, 15397, 110151, 235539, 90230, 265403, 252951, 106307, 253057, 82677, 348534, 156663,
    186083, 114958, 68422, 94066, 41991, 94084, 94099, 251182, 136774, 112302, 135133, 147513,
    283081, 105974, 159431, 40496, 37395, 36267, 112620, 12638, 207431, 57310, 77565, 110043,
    14392, 267387, 31968, 66843, 210759, 57333, 105326, 37699, 352705, 261500, 119134, 232870,
    186261, 78356, 122317, 161709, 93215, 156239, 249353, 121686, 166344, 58496, 165644, 147635,
    37743, 53172, 14702, 43570, 59011, 211874, 68060, 323606, 42665, 135309, 24649, 119269,
    258865, 119791, 41902, 303822, 118130, 127913, 165786, 122481, 67130, 293998, 13743, 78592,
    155983, 209211, 171575, 41925, 84311, 211404, 175834, 106690, 192374, 81556, 68373, 12895,
    104040, 102560, 216129, 198130, 82464, 92839, 105914, 12563, 190142, 159224, 119147, 209264,
    57200, 25548, 32303, 92308, 231502, 192290, 87478, 279824, 114546, 36076, 3752, 276387, 36373,
    271312, 253405, 159518, 295176, 14676, 106292, 261505, 265315, 303775, 68102, 287268, 131447,
    223730, 159615, 253431, 4116, 87630, 81497, 183652, 317281, 201594, 238308, 112928, 48925,
    81544, 235716, 39680, 68451, 285044, 48940, 264039, 298154, 132647, 160178, 251271, 241588,
    26279, 79285, 254248, 300939, 128764, 350603, 59607, 267097, 208367, 123547, 160865, 123593,
    328441, 349458, 284269, 344882, 193361, 322313, 361362, 204635, 295596, 193538, 299837,
    283357, 311202, 271768, 210478, 330634, 174409, 217416, 167908, 212618, 71854, 298327, 343193,
    183419, 172041, 342541, 323708, 45717, 273700, 349547, 168076, 327799, 265921, 335715, 100197,
    84830, 221702, 285938, 298477, 239255, 72291, 283521, 322491, 168296, 289721, 158079, 291950,
    353799, 349554, 289748, 187228, 336692, 124360, 268646, 332895, 259771, 140811, 72486, 145790]
private theorem eq2c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -1, -2) (1, 1, 0) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [124479, 343868, 46259, 190866, 60243, 293355, 86199, 18618, 295839, 141013, 202314, 276164,
    349604, 351429, 349623, 124943, 270991, 96316, 262076, 259907, 60691, 158365, 283742, 36817,
    241426, 324707, 214317, 198949, 198968, 349666, 231859, 325043, 168571, 61351, 312787, 96636,
    168594, 168634, 231577, 335811, 218061, 160361, 346505, 289988, 300011, 203033, 344647,
    254920, 351190, 141275, 158571, 168762, 84959, 275545, 168877, 315830, 344907, 168886, 174790,
    294448, 174842, 197475, 19724, 331703, 73405, 269303, 303554, 218300, 97026, 152673, 187731,
    19947, 150982, 229194, 218446, 169188, 338396, 358341, 20197, 33224, 97338, 290137, 256834,
    314283, 73694, 255185, 274208, 61920, 175031, 218644, 213279, 187967, 62108, 337846, 107930,
    110805, 79972, 296619, 74103, 194516, 182812, 301435, 318027, 108161, 304721, 180404, 202406,
    260381, 239804, 248514, 281186, 326418, 234455, 324850, 235610, 352183, 274717, 188298, 20952,
    74359, 205897, 188315, 223482, 265705, 126374, 49299, 175124, 213443, 52381, 110951, 239989,
    175177, 74646, 169580, 316325, 142617, 278526, 281607, 301555, 242110, 278991, 117596, 321397,
    75127, 322851, 272772, 361376, 49381, 331255, 299375, 260685, 188550, 321961, 133961, 126962,
    98367, 75367, 337494, 175406]
private theorem eq2c450 : m2c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -1, -2) (1, 1, 0)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -1, -2) (1, 1, 0) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [9068]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -1, -4) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9068]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -3, -4) (1, 1, 0) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [230811, 27462, 88375, 22381, 34190, 30936, 27489, 98407, 75523, 224845, 224047, 50218, 129396,
    160455, 232525, 9380, 230856, 158873, 163378, 203529, 35502, 225695, 91491, 206057, 63406,
    612, 225994, 63389, 489, 318938, 49518, 33731, 206924, 49546, 33598, 275229, 23821, 22552,
    30031, 27607, 164371, 99577, 111071, 104197, 9854, 98579, 127999, 35831, 82339, 23603, 279013,
    88726, 55035, 86907, 64115, 265280, 197388, 127600, 104270, 202241, 235956, 376, 55622,
    104377, 64624, 55456, 10326, 279729, 53957, 28176, 83752, 101432, 55729, 127681, 22911, 23138,
    181385, 89127, 127384, 247026, 120515, 314638, 65407, 235777, 35578, 88702, 129475, 166711,
    128074, 279753, 200882, 155291, 1093, 170373, 219645, 23919, 23935, 81057, 120319, 53325,
    224879, 173774, 85941, 39246, 37905, 137697, 295145, 24450, 129603, 221513, 51653, 27728,
    63932, 55690, 170360, 23689, 234906, 41629, 76914, 144340, 285154, 173424, 236873, 243483,
    130335, 43190, 302068, 12444, 57191, 232814, 78279, 77543, 257887, 176621, 36035, 66931,
    313358, 57510, 39562, 170844, 32066, 42897, 339796, 30272, 15500, 29334, 32086, 68887, 198092,
    161854, 53254, 154420, 293301, 135391, 128664, 91855, 117875, 103458, 166068, 131101, 120654,
    271301, 272349, 121097, 28560, 293965, 211822, 135116, 153003, 247491, 135171, 256291, 176552,
    163532, 78297, 186015, 33971, 242362, 213806, 2793, 134263, 184214, 240402, 36353, 262588,
    232747, 90206, 66898, 230090, 101774, 177508, 224096, 36396, 171378, 94210, 2924, 266974,
    14773, 156317, 28592, 176629, 153819, 289163, 128512, 52052, 224380, 41905, 153281, 232953,
    48848, 24815, 67297, 115426, 67318, 165057, 248792, 132550, 114872, 114887, 122772, 43723,
    78764, 251152, 32104, 14104, 49018, 256611, 95359, 214052, 209659, 71606, 332099, 344456,
    212562, 324261, 157815, 145140, 193804, 95832, 179120, 158147, 294277, 245411, 273894, 18785,
    354488, 130672, 201890, 269165, 274063, 296871, 331688, 230316, 46542, 158459, 160377, 282213,
    155011, 46704, 239430, 53762, 261151, 79726, 145481, 187696, 357119, 277484, 337351, 150973,
    290110, 151001, 73541, 169137, 285014, 237551, 343508, 180254, 326912, 143863, 292771, 36982,
    180551, 358912, 47518, 279228, 330178, 235437, 355850, 321922, 225645, 333233, 319897, 277945,
    169846, 278581, 48048, 109413, 219388, 336652, 188579]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -1, -4) (1, 1, 0) c5 =
  m5 := by decide +kernel
private noncomputable def c6 : List Nat := [9068]
private theorem eq6 : m5 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -1, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [9068]
private theorem eq7 : m5 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -3, -8) (1, 1, 0) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat := [9068]
private theorem eq8 : m5 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -1, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [29838, 35275, 40260, 246897, 100636, 258485, 164285, 40302, 136883, 9200, 55011, 89206, 28022,
    222117, 113774, 215015, 271102, 252533, 63291, 63415, 55100, 242882, 82223, 22701, 202228,
    30000, 86284, 31215, 257541, 40954, 27671, 9641, 203225, 131374, 103487, 39270, 129413, 49593,
    103392, 136205, 49576, 127463, 175420, 28205, 58476, 89230, 38373, 85858, 170997, 55751,
    113803, 23902, 30062, 181323, 76166, 134110, 231041, 281766, 236579, 134659, 159417, 129996,
    57921, 78327, 3714, 263449, 122743, 86477, 251609, 54045, 171011, 51016, 117870, 76438,
    236605, 55432, 86711, 183506, 250943, 151984, 30457, 11880, 105058, 220137, 247483, 84162,
    226990, 106052, 101686, 181755, 92363, 289272, 83722, 67888, 105482, 173965, 333543, 24992,
    266218, 172050, 182429, 179059, 286950, 153045, 280660, 140766, 264321, 273910, 340824, 96287,
    334969, 361398, 259973, 304548, 150597, 312808, 306802, 141288, 168916, 283971, 260156,
    275732, 278952, 158810, 108407, 357663, 49373, 316175]
private theorem eq9 : m5 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -3, -8) (1, 1, 0) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [230805, 27462, 35275, 88375, 40260, 49461, 76, 100636, 75523, 164285, 246897, 98407, 75767,
    232525, 9380, 230856, 40920, 160455, 30966, 163378, 202228, 75813, 222117, 55035, 225687,
    86284, 49518, 86263, 30000, 109561, 584, 318942, 89230, 63406, 120110, 175644, 22701, 206057,
    37877, 48252, 33731, 9641, 235661, 9854, 104197, 271102, 103392, 30031, 49560, 9494, 185118,
    219701, 248910, 64575, 290769, 155291, 63300, 55729, 98579, 55751, 1223, 120608, 114166,
    23603, 86905, 279013, 64115, 257541, 23197, 3519, 88726, 85844, 136205, 35831, 127463, 23935,
    131374, 181385, 10326, 86711, 146987, 49592, 376, 22552, 10856, 76438, 23902, 181323, 183506,
    55548, 128074, 188943, 39270, 28137, 10266, 22911, 49576, 51016, 35578, 23689, 76252, 236605,
    89127, 303599, 222245, 314638, 144870, 98673, 30101, 247395, 65450, 243483, 78219, 122743,
    51653, 234832, 55622, 117870, 55690, 63993, 91855, 63839, 243093, 2354, 166068, 234906,
    261473, 41629, 76914, 144340, 236579, 65901, 171229, 134659, 2072, 54433, 130335, 171269,
    51483, 11880, 220137, 38693, 104880, 226990, 267401, 257887, 2811, 36353, 224096, 66931,
    313358, 94210, 101820, 53201, 153281, 339796, 33817, 24992, 165977, 50940, 98595, 103458,
    172854, 28228, 65936, 151984, 11803, 36220, 100328, 166781, 163561, 57231, 267653, 231487,
    66085, 176530, 78279, 106052, 101686, 235009, 192283, 33971, 31966, 42455, 78308, 14486,
    213806, 39492, 134263, 251620, 110084, 240402, 203260, 203799, 36048, 58402, 232747, 83720,
    175743, 67888, 105482, 223708, 3862, 67974, 84264, 267647, 177595, 148073, 271213, 266974,
    289163, 128533, 148168, 41905, 153210, 195385, 105629, 256356, 211381, 4195, 173965, 67297,
    67318, 287347, 132550, 156484, 41976, 114887, 112494, 43723, 29334, 39675, 67431, 53254,
    14104, 293301, 127961, 128664, 256611, 189493, 238950, 283293, 209659, 271691, 17717, 143637,
    212562, 324261, 299907, 304346, 182429, 18013, 7305, 157815, 145140, 172154, 179059, 286950,
    225458, 193808, 153045, 145168, 280660, 140729, 299449, 131272, 310066, 334898, 158147,
    316540, 194028, 273894, 273910, 340824, 334969, 308121, 354488, 60891, 217951, 304548, 294379,
    274063, 331680, 150597, 312808, 158459, 158464, 182567, 279359, 160377, 340132, 306802,
    282219, 174705, 125272, 141288, 73119, 19388, 168916, 275557, 358251, 85019, 35471, 73333,
    275732, 277484, 333467, 284088, 229257, 90887, 246018, 158810, 299039, 300224, 320066, 269519,
    194489, 143863, 292775, 205461, 108407, 151385, 97909, 347909, 47794, 265909, 169645, 319897,
    49373, 213639, 169846, 75296, 205632, 29767, 130249, 221422, 336652]
private theorem eq10 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -3, -4) (1, 1, 0) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [9068]
private theorem eq11 : m10 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -5, -8) (1, 1, 0) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [219407, 30928, 9081, 37552, 63095, 9196, 40302, 38285, 27948, 313803, 55011, 113808, 33837,
    242882, 203207, 38529, 27489, 224844, 260738, 91471, 242808, 234866, 226165, 935, 10492,
    54345, 152874, 136623, 76212, 82339, 1618, 207018, 3385, 39246, 83687, 235752, 226206, 86780,
    612, 243072, 159332, 241176, 32185, 170360, 117875, 145522, 89348, 257842, 155503, 272802,
    120502, 134110, 120319, 103487, 165329, 226344, 232790, 137753, 31553, 272349, 2127, 129603,
    223674, 224219, 106856, 9370, 37322, 99577, 251609, 1238, 1458, 76431, 237116, 76265, 211760,
    279729, 53957, 234989, 145917, 93640, 24029, 57034, 92005, 206377, 191601, 293965, 57191,
    90119, 33963, 210082, 202668, 66952, 171378, 4716, 110247, 177045, 198320, 225921, 42897,
    270143, 122663, 272953, 82716, 121905, 270521, 344414, 7169, 217564, 248108, 158291, 252109,
    96821, 316613, 248434, 235586, 234348, 299040, 355794, 141936, 327108, 322923]
private theorem eq12 : m10 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -7, -8) (1, 1, 0) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [29838, 30928, 9081, 258485, 40302, 113774, 158873, 129413, 55011, 242882, 113808, 27489, 91491,
    33837, 206924, 612, 91471, 224845, 252533, 63415, 203225, 54345, 55100, 83277, 64103, 265280,
    65407, 203529, 85858, 127681, 82339, 1093, 23138, 76166, 200902, 232790, 226206, 86780,
    170997, 76265, 89348, 120352, 279729, 83624, 53325, 12303, 165329, 78327, 36035, 263449,
    272953, 235956, 34788, 251609, 170360, 134110, 53957, 109651, 196275, 173774, 295145, 93640,
    272349, 24029, 24450, 221580, 129603, 293965, 57921, 66637, 135171, 176552, 42897, 114872,
    59621, 266218, 214052, 193561, 276995, 264321, 130672, 361398, 252109, 161525, 261151, 260156,
    305710, 322631, 169137, 235586, 180177, 225645, 98019, 316175]
private theorem eq13 : m10 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -5, -8) (1, 1, 0) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [29838, 9081, 103760, 40302, 38285, 158873, 91491, 271060, 113774, 55011, 113808, 55100, 313803,
    22617, 242882, 33541, 33837, 203207, 38529, 54345, 80263, 252533, 129413, 63415, 55907, 91471,
    224844, 612, 203225, 64103, 265280, 320087, 86780, 252296, 83277, 54389, 85858, 76212, 89348,
    207018, 76166, 120502, 935, 200902, 226206, 235956, 34788, 170997, 127681, 1063, 76265,
    120352, 134110, 84091, 12303, 165329, 232790, 24029, 81290, 78327, 36035, 203346, 39533,
    263449, 219409, 159332, 1584, 28385, 103915, 251609, 54588, 211760, 151953, 83624, 247326,
    243421, 145917, 295145, 93640, 31553, 2127, 121505, 57921, 90119, 66637, 13157, 33963, 223674,
    58237, 210082, 267498, 66952, 278040, 224219, 128585, 177045, 114872, 284636, 313030, 106856,
    59621, 266218, 214052, 280374, 193561, 217564, 361398, 252109, 161525, 96821, 305710, 322631,
    169137, 235586, 331126, 189753, 141936, 50537, 85121, 347927, 327108, 316175, 322923]
private theorem eq14 : m10 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -7, -8) (1, 1, 0) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [90910, 35275, 27462, 80203, 30936, 29838, 261388, 22337, 37838, 75460, 34190, 75509, 40809,
    40841, 85306, 246922, 136883, 232009, 30976, 127131, 251506, 258485, 54570, 35502, 31015,
    27640, 9486, 63415, 9531, 242683, 119972, 384, 214898, 33731, 55051, 91514, 75647, 23208,
    88427, 63291, 88726, 164295, 86263, 48315, 75651, 83216, 50248, 35556, 206924, 158980, 34813,
    200882, 83297, 31306, 159010, 38737, 176289, 183235, 297192, 275229, 49546, 185077, 23030,
    55120, 146674, 31227, 104197, 318938, 226063, 240145, 88414, 173129, 203225, 134849, 41088,
    10067, 131585, 314617, 120580, 170187, 55859, 153579, 56048, 76842, 28406, 55890, 41376,
    56047, 55751, 76796, 202555, 88928, 64308, 86050, 22911, 100927, 38592, 50313, 164206, 927,
    23307, 181395, 11007, 91066, 85545, 34504, 64092, 213699, 175563, 232141, 134195, 223613,
    10600, 10526, 81057, 144746, 155525, 290769, 223553, 222261, 11016, 173096, 10341, 64608,
    127463, 219551, 184881, 243115, 38612, 55518, 10964, 33699, 240201, 213724, 313000, 28847,
    77989, 226189, 232681, 99998, 134659, 247412, 2731, 185151, 81082, 202471, 1762, 315114,
    184897, 11546, 238203, 36158, 206216, 161729, 250301, 147254, 103829, 147266, 252713, 29003,
    121019, 56519, 24029, 232165, 130335, 175720, 86968, 82531, 65104, 287342, 51211, 215394,
    154255, 4365, 328359, 100382, 252982, 128063, 120654, 28503, 262318, 241574, 132241, 226378,
    147171, 36205, 78189, 190239, 87247, 28270, 109945, 57134, 28302, 276328, 325552, 138399,
    284183, 189039, 13363, 231502, 143365, 226416, 175779, 48582, 53180, 4655, 253227, 215906,
    343903, 115347, 224180, 209211, 186069, 114872, 172906, 34351, 87387, 156072, 349947, 77290,
    89755, 215440, 120916, 82279, 130442, 215493, 137715, 293854, 103857, 155907, 48556, 105036,
    11882, 43208, 197451, 263328, 43253, 101064, 87461, 252352, 232814, 222355, 234926, 144995,
    290851, 189103, 135193, 159461, 153334, 31783, 31986, 36330, 198266, 185723, 93133, 3724,
    284596, 224096, 93887, 115309, 243630, 41838, 313358, 147635, 176984, 266974, 133772, 14847,
    128565, 41902, 41905, 266129, 53221, 122616, 83981, 42895, 36456, 93289, 122716, 320266,
    263470, 132580, 133815, 57540, 58595, 35888, 144887, 146966, 82410, 235050, 152921, 236301,
    87051, 83854, 84162, 25548, 101645, 110031, 189072, 198222, 147860, 132385, 12638, 32310,
    152068, 37707, 93759, 144025, 311085, 36048, 226597, 93195, 195464, 90206, 257621, 177533,
    119210, 209330, 260928, 263382, 165668, 253080, 25759, 262707, 223730, 207285, 51573, 24096,
    265413, 106538, 48834, 3081, 30526, 170861, 156651, 43667, 242063, 92447, 192059, 51633,
    231217, 12840, 115464, 67364, 84405, 105831, 347638, 118479, 32144, 247491, 106033, 112620,
    109957, 112772, 78492, 219855, 49734, 173999, 77747, 284635, 155989, 237339, 210147, 350014,
    69132, 341016, 148401, 106955, 285338, 238485, 320614, 338122, 207646, 320626, 139205, 311967,
    259015, 181949, 302497, 285436, 94506, 339155, 350029, 212030, 323450, 32676, 148593, 296990,
    354970, 110492, 189285, 192715, 167115, 343908, 343095, 263692, 116259, 207871, 209479, 90592,
    221919, 297890, 198529, 279669, 203286, 207932, 44297, 257737, 208028, 110568, 224543, 233351,
    183987, 5492, 110606, 227452, 351006, 208060, 174201, 318775, 113185, 119422, 350081, 116588,
    116599, 167364, 203478, 291370, 339282, 193061, 300434, 116791, 330542, 81694, 287692, 193136,
    178419, 227798, 167641, 263971, 16851, 16885, 225274, 313439, 163811, 36699, 335616, 332620,
    233442, 139981]
private theorem eq15c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 1, -2) (1, 1, 0)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [117029, 319221, 359519, 285722, 17281, 129788, 17352, 315522, 274582, 336986, 140139, 350183,
    71314, 259435, 208438, 178922, 268297, 95442, 87946, 271622, 220685, 268389, 193456, 249876,
    272427, 323311, 334837, 309101, 71604, 272264, 280372, 307941, 86536, 341945, 315580, 167952,
    161484, 146239, 178993, 326276, 145135, 348106, 153051, 172165, 221702, 278993, 124287, 99323,
    245044, 145648, 344831, 81866, 217827, 206879, 7808, 268746, 72528, 202880, 264329, 201870,
    18594, 351401, 295837, 60454, 179325, 271931, 286108, 282438, 46350, 350232, 350247, 261120,
    338878, 308139, 269165, 294379, 274035, 344324, 96525, 154909, 81906, 61307, 288278, 310808,
    308204, 218044, 350260, 340132, 150672, 213049, 158549, 351190, 313127, 19482, 168877, 8562,
    205016, 168886, 350286, 326164, 315887, 125484, 224679, 223177, 350300, 150884, 321114,
    274138, 264597, 125603, 310309, 187652, 133077, 34691, 305864, 266567, 187696, 332754, 350311,
    334321, 20035, 277515, 229207, 79838, 303112, 297088, 160417, 350344, 194476, 348920, 151100,
    350363, 292645, 9035, 277666, 223212, 351993, 73959, 135860, 234406, 326955, 326219, 119441,
    230952, 321584, 249032, 361414, 270859, 328483, 210556, 339023, 231614, 180551, 360107,
    282429, 213405, 297506, 288588, 250910, 288594, 74359, 99904, 21063, 282356, 314371, 214563,
    324548, 319807, 194703, 330178, 296303, 211004, 110951, 319135, 223339, 151611, 322713, 21492,
    339643, 313198, 347583, 136546, 108958, 307355, 180985, 361433, 288883, 85207, 292939, 236536,
    338017, 199972, 339952, 299488, 142758, 299341, 296378, 21865, 47960, 270258]
private theorem eq15c450 : m15c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 1, -2) (1, 1,
  0) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 1, -2) (1, 1, 0)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [88363, 27425, 40781, 88375, 54813, 22381, 158851, 80341, 63121, 127065, 163378, 235632, 235473,
    127076, 9200, 83142, 225687, 232095, 119817, 33598, 219480, 203529, 53983, 234826, 50883,
    48278, 53944, 267316, 37241, 153119, 9576, 278672, 129964, 235924, 712, 102368, 318454,
    164371, 9585, 33640, 127199, 55852, 170508, 29912, 158959, 48373, 263231, 176329, 224974,
    101432, 30205, 30048, 63809, 23702, 31598, 104340, 127384, 111935, 40472, 242839, 27844,
    98538, 225905, 55464, 155502, 23567, 51399, 360, 251609, 41369, 64624, 56001, 160542, 1613,
    86933, 100892, 89092, 63389, 63335, 109579, 159321, 1021, 37902, 51134, 111953, 215094, 85900,
    89701, 184867, 33667, 55574, 120345, 86923, 10608, 80615, 275338, 118025, 27757, 35351, 34736,
    76554, 51104, 127681, 23821, 37606, 76121, 248714, 89415, 197676, 120161, 300127, 41416,
    92065, 104813, 185883, 170620, 173832, 11992, 115378, 52064, 93372, 91023, 241196, 23689,
    127698, 64780, 80630, 159395, 224074, 257356, 152738, 279799, 131806, 120939, 281773, 251702,
    2465, 1888, 83807, 130357, 65509, 316371, 112205, 114427, 111195, 222392, 105217, 243592,
    43463, 110129, 176940, 68544, 57423, 105473, 220206, 14737, 249384, 238136, 106442, 111337,
    66238, 110257, 191737, 52089, 66257, 232953, 127915, 42897, 24815, 101380, 215940, 156495,
    50028, 49898, 98579, 226162, 230679, 37948, 28433, 111999, 261617, 171063, 102825, 162398,
    56768, 120656, 131852, 65382, 247121, 121984, 185348, 143300, 236176, 121256, 251669, 293631,
    134004, 241299, 185968, 13273, 89016, 201335, 43447, 110151, 256337, 101784, 29160, 165640,
    121720, 42617, 57497, 144728, 293979, 4108, 24713, 198060, 42832, 186289, 170819, 270306,
    266752, 38124, 29327, 248792, 123246, 32547, 41960, 29407, 41989, 14059, 272952, 3156, 50036,
    135372, 4313, 159778, 69181, 203958, 297808, 328739, 346538, 342724, 81653, 100127, 222743,
    267035, 99148, 116068, 210281, 183956, 110531, 257718, 332670, 244312, 349108, 287558, 253874,
    297976, 16502, 333849, 113955, 227755, 361440, 282805, 341734, 174288, 5790, 6268, 273567,
    6751, 360656, 324940, 210417, 350392, 347292, 217633, 288172, 308007, 360306, 262449, 153511,
    245301, 62013, 85820, 110924, 337404, 151331, 250699, 246530, 130911, 180788, 313637, 304860,
    315021, 337410, 136054, 142617, 142631, 29699, 40732, 275671, 98066]
private theorem eq16 : m15 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [75386, 22, 37266, 27537, 219429, 75454, 164245, 52741, 37311, 214786, 131334, 111945, 127119,
    209081, 214252, 38346, 111843, 109526, 9959, 237278, 249192, 111866, 1005, 10453, 243013,
    104574, 303602, 265251, 50328, 172734, 219588, 1178, 1506, 175571, 80600, 242231, 261294,
    98441, 55035, 75928, 236702, 232147, 282528, 41497, 65751, 121322, 166254, 200862, 278017,
    214033, 35990, 183633, 122262, 249323, 131468, 144414, 340126, 123155, 211829, 84337, 3134,
    312024, 237365, 359728, 26086, 201820, 360276, 331052, 345130, 217447, 140481, 245170, 168446,
    223509, 52441]
private theorem eq17 : m16 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 7, -8) (1, 1, 0) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [50690, 131334, 37311, 75454, 214786, 164231, 127119, 99538, 209081, 27607, 113774, 109526,
    9959, 52758, 31124, 35537, 23499, 241053, 134095, 303602, 160584, 1005, 113803, 104574, 31618,
    137303, 119534, 235956, 219645, 85567, 114704, 98441, 38373, 215055, 279720, 219588, 82352,
    1506, 103458, 261294, 66990, 131464, 185827, 172734, 75928, 77165, 111558, 136905, 247049,
    37961, 118906, 137264, 120515, 55535, 64873, 266032, 155580, 267344, 121322, 336660, 57908,
    200862, 171304, 214033, 185959, 36267, 307489, 67939, 58976, 202700, 243685, 220296, 68294,
    105721, 162433, 105866, 312024, 237365, 349771, 359728, 26086, 201820, 333898, 315446, 345130,
    233735, 223467, 217447, 223037, 242085, 245170, 168446, 62259, 117392, 201451, 278337, 223509,
    52441, 98004, 225645, 255989]
private theorem eq18 : m16 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 5, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [75386, 82031, 80217, 37266, 94, 75454, 214786, 63709, 52741, 127119, 38410, 214252, 252535,
    37311, 164231, 99538, 158873, 109526, 175571, 111843, 31239, 127265, 249192, 232481, 38346,
    146690, 10453, 250943, 1005, 219588, 243013, 64188, 219647, 226120, 200862, 278017, 214033,
    183633, 210203, 131468, 24297, 219927, 1506, 137264, 82514, 41497, 154168, 11529, 121322,
    336660, 166254, 241619, 317384, 122262, 290696, 144415, 129538, 340126, 123155, 211829,
    263453, 84337, 305279, 271233, 160985, 237365, 26086, 201820, 99170, 167852, 223509, 27238]
private theorem eq19 : m16 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 7, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [80217, 94, 50690, 214786, 164231, 63709, 119907, 50856, 27607, 242702, 113774, 214252, 252535,
    52760, 2155, 63225, 111945, 31239, 175571, 134095, 303602, 28854, 175644, 146690, 160584,
    247049, 137303, 249192, 235956, 98441, 9905, 100859, 113803, 250943, 86688, 114704, 38373,
    279720, 24297, 111558, 219588, 102540, 64188, 103458, 219647, 241053, 231388, 261400, 226267,
    185513, 210203, 77165, 170997, 23834, 10163, 219927, 82352, 240188, 819, 83428, 137264,
    120515, 82514, 64873, 11529, 232593, 247116, 317384, 122262, 58976, 102261, 220296, 340126,
    123155, 165851, 84337, 132550, 271233, 185827, 359593, 160985, 265530, 307771, 359728, 100485,
    94661, 99170, 281857, 233735, 223467, 276973, 242085, 168459, 327947, 201451]
private theorem eq20 : m16 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 5, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [38267, 27425, 29809, 88375, 63121, 22381, 27489, 163378, 63225, 232525, 119907, 50856, 9200,
    119817, 91491, 252535, 33598, 225695, 113774, 83142, 203529, 31124, 113819, 235924, 153119,
    37581, 236758, 175644, 111071, 35537, 50776, 164371, 235956, 489, 77165, 37606, 49593, 75944,
    86865, 88662, 2155, 55464, 303602, 64653, 31383, 109577, 38373, 9854, 279013, 127384, 33640,
    712, 170997, 247049, 134095, 120345, 172821, 360, 1021, 127681, 23821, 111558, 30048, 63809,
    219645, 63840, 137264, 231388, 181337, 183516, 109651, 120515, 34736, 101432, 49898, 98579,
    23237, 1093, 55877, 23919, 137303, 53957, 120983, 185929, 80918, 37902, 111953, 113803, 64624,
    28433, 238050, 31892, 137697, 133727, 252326, 257887, 14737, 41369, 98538, 219927, 102540,
    103458, 152738, 93608, 131806, 56768, 120939, 185513, 41629, 221808, 85941, 226554, 188791,
    2718, 171295, 43226, 121984, 112205, 143300, 130063, 78279, 306193, 112599, 43447, 226925,
    110151, 177508, 58976, 36396, 119256, 87592, 87613, 270306, 42897, 24815, 263453, 266752,
    132550, 93368, 192070, 55690, 23689, 3374, 128074, 127632, 247116, 295145, 197852, 236873,
    243483, 11322, 316371, 258628, 173809, 171304, 251669, 267653, 13245, 291000, 105267, 226413,
    58177, 57333, 145899, 176621, 36035, 276387, 220206, 165644, 118095, 68655, 177627, 131447,
    287288, 128512, 78516, 144415, 220296, 68180, 52081, 232953, 198060, 42832, 170823, 114887,
    115498, 43723, 53254, 41989, 14059, 30553, 162433, 185827, 128664, 103214, 95359, 332099,
    233735, 95567, 223467, 350424, 276973, 259689, 254440, 72146, 298477, 288172, 327356, 289692,
    150285, 251640, 292105, 250979, 319532, 140922, 273894, 326137, 284470, 290342, 282820,
    130672, 60981, 8012, 332174, 298700, 199161, 228968, 144203, 332873, 144209, 125717, 153866,
    292457, 146394, 150973, 206141, 290569, 281076, 191042, 351577, 205278, 9048, 208707, 199325,
    352759, 361071, 292771, 201163, 314970, 196043, 118740, 188298, 113446, 321602, 201451,
    225645, 255989, 113574, 169715, 344778]
private theorem eq21 : m15 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 1, -4) (1, 1, 0) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [88367, 40781, 54813, 131334, 37311, 54380, 127065, 29912, 119534, 235473, 278672, 40973, 9576,
    9585, 127076, 55729, 55852, 236610, 89415, 83155, 22598, 242839, 30205, 248714, 155502, 40472,
    23567, 251702, 51134, 86923, 55535, 170620, 281773, 101380, 127199, 172734, 159321, 1005,
    251609, 226162, 136905, 91855, 1613, 48373, 170508, 85900, 23935, 37961, 89701, 83807, 65382,
    165504, 11992, 243213, 102673, 57170, 57200, 36267, 317384, 93166, 57423, 307489, 42617,
    57497, 202700, 66990, 115378, 279842, 115426, 248792, 32547, 41960, 156495, 25012, 345130,
    350392, 217633, 308007, 360306, 262449, 278337, 293584]
private theorem eq22 : m21 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 3, -8) (1, 1, 0) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [50722, 52750, 75539, 126983, 155138, 54380, 126998, 50755, 40867, 224845, 160455, 127119,
    27773, 376, 158873, 31320, 63335, 129413, 40973, 230856, 232486, 83155, 22598, 172734, 63389,
    40954, 27671, 546, 9576, 55729, 51134, 247026, 76166, 55535, 92229, 55011, 242839, 136202,
    30205, 236610, 91744, 93166, 55622, 48369, 258098, 1890, 173774, 173424, 230709, 165023,
    34962, 34549, 57170, 57200, 201335, 43819, 202700, 115426, 165869, 128684, 55039, 1106, 86841,
    23935, 64428, 282965, 266064, 31910, 165504, 235777, 185348, 12444, 101234, 236776, 243213,
    102673, 105914, 226990, 39015, 222392, 36267, 317384, 273006, 251688, 43387, 232747, 83722,
    307489, 33769, 303822, 170844, 323397, 112953, 350492, 343193, 308007, 293355, 241426, 230316,
    261151, 152687, 277484, 337351, 19939, 194636]
private theorem eq23 : m21 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 1, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [80217, 246906, 75539, 103799, 214786, 235473, 155138, 94, 126998, 127076, 98441, 232095,
    119959, 111889, 127065, 75952, 242939, 376, 224974, 136202, 231709, 9576, 63335, 9585, 159321,
    215094, 196772, 89701, 158873, 63267, 111945, 242839, 23597, 51134, 111577, 48369, 55852,
    127698, 248714, 89415, 155502, 76178, 23567, 251702, 261643, 80261, 219480, 27671, 24297,
    251609, 55610, 10163, 226038, 120161, 86945, 91818, 1888, 51844, 247121, 12025, 89016, 57423,
    253319, 63389, 170508, 85900, 89092, 64443, 251715, 2028, 220125, 275354, 226990, 317384,
    85478, 251688, 122262, 51517, 201335, 43463, 34566, 210203, 2843, 42617, 57497, 115378,
    191737, 340126, 143279, 165851, 101380, 32547, 112953, 68478, 261524, 4787, 135372, 128676,
    6268, 6713, 350492, 350392, 242085, 217633, 324542, 308007, 360306, 262449, 346363, 103277,
    305596, 218155, 168929, 261151, 288347, 190990, 187987, 73970, 352778, 296230]
private theorem eq24 : m21 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 3, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [75401, 52750, 126983, 94, 63267, 54380, 50755, 160455, 127065, 242873, 111889, 9559, 242939,
    83155, 119959, 376, 158873, 127199, 137185, 129413, 278686, 55729, 76178, 40954, 27671,
    100859, 55610, 1414, 226038, 146842, 250943, 55011, 155285, 241196, 48369, 236610, 127698,
    91744, 214372, 247026, 76166, 226142, 91818, 231041, 31393, 1890, 80261, 219480, 10163,
    230679, 91855, 89148, 196275, 230907, 134233, 34549, 220125, 84158, 57170, 105914, 214097,
    15397, 67888, 25696, 128684, 1106, 32173, 251609, 55622, 226162, 63993, 170508, 23935, 252576,
    121412, 173774, 173424, 87449, 127535, 275354, 243213, 226990, 135170, 317384, 66123, 251688,
    43819, 266105, 210203, 83722, 176966, 42617, 223447, 210882, 66166, 4060, 24118, 99006, 14920,
    170844, 32073, 317295, 165851, 123246, 32547, 41968, 112953, 166635, 185812, 3156, 94116,
    50036, 261524, 4787, 82300, 350492, 199073, 218155, 261151, 288347, 339988, 283986, 277484,
    19947, 187987, 62165, 348991]
private theorem eq25 : m21 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 1, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [38, 27425, 22381, 29850, 246906, 94, 158851, 83123, 103799, 80341, 164231, 235473, 127065,
    214786, 33556, 113752, 100735, 113774, 163378, 63267, 249192, 232095, 252535, 203529, 235924,
    235632, 232481, 200150, 219480, 2155, 9319, 33640, 119959, 127167, 103387, 48274, 119817,
    119836, 53944, 111889, 63709, 109587, 48369, 158873, 63453, 31239, 242939, 109577, 52760,
    54983, 9585, 77165, 9905, 231709, 175644, 224974, 214252, 129964, 98441, 158959, 530, 242861,
    10163, 111953, 98538, 49514, 251609, 215094, 219647, 297608, 34736, 113819, 32173, 170997,
    170508, 64188, 31598, 89701, 145705, 175571, 38202, 101432, 27844, 100859, 76331, 30048,
    10740, 120515, 83613, 86688, 51104, 24297, 55610, 111558, 249220, 1093, 55852, 103458, 104340,
    33667, 114091, 86933, 120468, 100892, 258524, 250943, 159162, 28854, 55962, 23821, 37606,
    37948, 102540, 257201, 111999, 241053, 231388, 89148, 111935, 300127, 51399, 121412, 130357,
    143300, 132318, 138033, 317384, 34566, 106134, 210203, 105473, 144415, 115378, 263475, 91023,
    243064, 10023, 164678, 219588, 219927, 85900, 28433, 89413, 226040, 184875, 819, 155297,
    226108, 64443, 53957, 10497, 164514, 154168, 93572, 11529, 131802, 267344, 297616, 120656,
    1888, 23780, 238050, 85941, 261643, 247121, 65509, 317098, 220125, 121984, 278017, 102689,
    226990, 114459, 306193, 185968, 226413, 89016, 145899, 122262, 43463, 243807, 226925, 57423,
    144732, 4060, 4108, 195507, 111337, 110257, 340126, 127913, 127698, 76056, 137264, 261617,
    49610, 41497, 224074, 261400, 66465, 102596, 309563, 173359, 102825, 162398, 185513, 127632,
    2499, 131852, 121338, 251715, 2028, 2616, 144177, 267430, 92802, 243483, 171295, 53136,
    185348, 112205, 171304, 173832, 100047, 58017, 159431, 92928, 105155, 276214, 105262, 85478,
    43350, 237187, 51513, 43447, 4594, 43829, 106234, 256337, 101784, 154325, 102261, 121720,
    42617, 57497, 68655, 222486, 290696, 293979, 238136, 253319, 232953, 165786, 87592, 144569,
    272952, 305279, 50036, 271233, 162433, 185827, 4787, 164081, 128676, 82300, 238474, 297808,
    119623, 144605, 148587, 240496, 261548, 259097, 259187, 257718, 184756, 16405, 287558, 253874,
    319378, 227458, 146098, 206792, 271530, 59482, 6268, 249793, 360656, 6880, 279444, 281889,
    350392, 140477, 276973, 341568, 352370, 254440, 262449, 168463, 236461, 18635, 325522, 254828,
    296871, 346363, 350520, 242543, 348871, 194213, 317804, 19369, 168929, 360447, 62013, 300179,
    304710, 180254, 20707, 292771, 200670, 97726, 20782, 352778, 196543, 202040, 142239, 117392,
    130907, 313637, 213560, 136054]
private theorem eq26 : m15 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 3, -4) (1, 1, 0) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [88363, 40781, 82031, 40287, 63121, 54813, 52741, 234826, 38410, 53983, 164312, 260724, 76121,
    127384, 173083, 55489, 10608, 9200, 109526, 63389, 55063, 102368, 10453, 1613, 55464, 40472,
    23567, 185883, 35351, 1021, 41369, 23702, 226120, 120161, 266032, 183633, 249384, 66238,
    127265, 49898, 51134, 243013, 38758, 31445, 104813, 104631, 215293, 120943, 183059, 52805,
    121256, 105217, 101664, 68522, 148279, 138554, 2946, 106442, 131468, 24713, 41991, 14059,
    100127, 110531, 349108, 167852, 347292, 151331, 250699, 313552]
private theorem eq27 : m26 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 7, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [38267, 88363, 40781, 232525, 63121, 63225, 127262, 279720, 9200, 38373, 127384, 55489, 52741,
    82097, 136202, 55464, 23567, 80261, 1021, 260724, 23702, 155502, 120161, 109651, 131751,
    49898, 41369, 113803, 247049, 76121, 226120, 120939, 235002, 121256, 267653, 135170, 57269,
    112599, 13331, 148279, 206467, 249384, 24713, 41989, 294197, 6751, 302741, 142023, 361071,
    151331, 250699]
private theorem eq28 : m26 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 5, -8) (1, 1, 0) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [88363, 40781, 82031, 40287, 232525, 52741, 22392, 234826, 27578, 127262, 38410, 127265, 164312,
    63225, 260724, 91789, 127384, 173083, 82097, 10453, 76121, 55489, 55063, 35351, 1030, 41369,
    76383, 23567, 185883, 266032, 36277, 106146, 67934, 249384, 23099, 80263, 51134, 83341, 38758,
    23702, 64047, 226120, 104809, 226267, 303830, 147058, 120943, 183059, 52805, 314803, 13331,
    68522, 148279, 138554, 138641, 215901, 206467, 106442, 24713, 52118, 100127, 84501, 307771,
    116532, 195618, 343127, 167852, 316477, 73949, 62281, 151331, 250699, 135981, 313552, 278388]
private theorem eq29 : m26 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [38267, 88363, 75401, 232525, 27578, 63121, 10705, 63225, 91789, 38373, 215077, 82097, 127262,
    200186, 260724, 38758, 279013, 173083, 155539, 80261, 91830, 148279, 103989, 113803, 87098,
    247049, 23919, 64047, 120449, 267653, 135170, 57269, 112599, 13331, 235009, 138554, 266105,
    67934, 66972, 66166, 295006, 316477, 300572, 296102, 269444, 142023, 326205, 361071, 62281,
    286570, 321288, 199515, 52392, 234685, 321883, 357352, 265010, 313552, 278388]
private theorem eq30 : m26 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38267, 38, 29809, 75401, 63121, 94, 127065, 214786, 83123, 33556, 127053, 63225, 63267, 232525,
    163378, 9200, 85830, 127167, 203531, 252533, 38298, 242939, 98441, 206979, 137185, 37581,
    111889, 9905, 77165, 127262, 175644, 119959, 82097, 38373, 224974, 109577, 376, 489, 251609,
    2155, 158873, 27671, 55464, 10705, 38202, 120515, 101432, 100859, 55610, 23349, 48369, 219647,
    120449, 80261, 24297, 170997, 10163, 37606, 247049, 89701, 55432, 279013, 89148, 219480,
    113819, 224318, 55962, 103989, 23237, 111577, 30048, 89350, 137264, 153987, 231388, 206311,
    214372, 250943, 109651, 155539, 220093, 51104, 32173, 127681, 76331, 111953, 170508, 226040,
    279285, 10324, 181337, 10497, 300127, 121412, 261643, 51839, 87197, 57921, 102689, 111558,
    113803, 164678, 37948, 219927, 102540, 103458, 31598, 127698, 56295, 297616, 127632, 92758,
    121338, 197917, 23780, 243452, 188791, 232790, 121074, 38005, 171295, 43226, 87449, 12025,
    48715, 138033, 226990, 135170, 306193, 185968, 13331, 235009, 145899, 226925, 93771, 211078,
    67888, 105473, 115278, 66925, 253319, 87592, 128676, 85890, 131806, 2499, 83676, 238050,
    200902, 133727, 102914, 221580, 11333, 220125, 285189, 173809, 171304, 275354, 65608, 281781,
    58017, 267653, 57269, 112599, 317384, 122170, 163532, 251688, 100409, 176904, 43447, 34566,
    266105, 36358, 58822, 37715, 210203, 98739, 87515, 43829, 101784, 154325, 176966, 42617,
    115312, 144732, 66166, 4060, 232935, 68180, 340122, 24118, 87613, 185812, 3156, 94116, 261524,
    4787, 135372, 160962, 59153, 140121, 178763, 294197, 268280, 312762, 233735, 223467, 316477,
    217348, 358800, 276973, 178989, 261116, 254440, 292105, 140922, 18635, 326137, 284470, 125054,
    241857, 242543, 199073, 19369, 298792, 325737, 228968, 312483, 350445, 125340, 301229, 218155,
    91318, 84978, 360447, 19595, 141438, 260156, 275087, 296054, 296102, 269444, 187987, 142023,
    361071, 292771, 240705, 108273, 352778, 196543, 296274, 117392, 126360, 175117, 316691,
    321700]
private theorem eq31 : m15 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 1, -4) (1, 1, 0) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [27425, 29850, 27489, 200150, 232095, 103799, 111071, 249192, 33640, 33598, 22381, 9585, 145705,
    119817, 235956, 231709, 241053, 100892, 127384, 242861, 175571, 235924, 34736, 49898, 98538,
    55877, 89415, 155297, 137303, 111935, 131751, 173419, 247121, 712, 23821, 41369, 249220, 1093,
    82352, 252576, 258524, 64443, 162398, 120656, 85941, 137697, 252326, 121984, 143300, 132318,
    251669, 105155, 89016, 43463, 243807, 24614, 68655, 191737, 232953, 263475, 41989, 50036,
    271530, 6268, 337068, 95359, 350424, 251638, 325522, 254828, 8012, 346363, 144203, 332873,
    261151, 191042, 205278, 62013, 20707, 314970, 229539, 324646]
private theorem eq32 : m31 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 3, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [88375, 27578, 126983, 27489, 52750, 54806, 50856, 119836, 111071, 129413, 33598, 91491, 40954,
    242873, 209107, 9518, 155285, 63854, 76166, 231041, 120983, 34736, 23821, 49898, 1414, 23689,
    145522, 137303, 247026, 111935, 83624, 177508, 223447, 48274, 55011, 41369, 252576, 91744,
    64437, 181323, 152738, 196275, 173424, 137697, 226554, 121984, 143300, 236776, 211822, 105914,
    105267, 214097, 231781, 131447, 220296, 53254, 41989, 50036, 95359, 193740, 71985, 234254,
    191042, 290144, 9048, 62165, 300075, 269576, 314970, 108437]
private theorem eq33 : m31 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 1, -8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [63105, 29850, 27578, 119884, 232095, 232481, 35308, 103807, 249192, 33640, 119836, 54983, 9585,
    297608, 129876, 38322, 530, 200186, 241053, 113752, 231709, 215183, 119817, 9518, 34736,
    242861, 1414, 155285, 98538, 155297, 175571, 111935, 2028, 247121, 130530, 231781, 121709,
    48274, 713, 23821, 38758, 1093, 87098, 164748, 252576, 89413, 258524, 64443, 162398, 120656,
    196275, 225102, 43160, 92802, 78194, 65509, 112374, 143300, 132318, 105155, 114459, 276214,
    105262, 238293, 89016, 214097, 43463, 81440, 145981, 67934, 68655, 220296, 232953, 263475,
    305279, 50036, 271530, 302741, 281889, 193740, 71985, 228852, 254828, 346363, 310202, 351800,
    290144, 304710, 326205, 300075, 62281, 269576, 20707, 321288, 199509, 191543]
private theorem eq34 : m31 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22296, 88375, 63105, 76, 29850, 126983, 52750, 27489, 54806, 27578, 91471, 22496, 103807,
    119836, 129413, 76291, 98407, 33580, 50896, 33598, 209107, 113752, 91491, 9518, 528, 155285,
    231041, 130530, 115291, 1414, 76045, 83624, 225102, 43160, 53158, 48274, 55011, 38758, 155297,
    137303, 64437, 181323, 162398, 196275, 56941, 43463, 220296, 263475, 41989, 115004, 193740,
    71985, 228852, 254828, 310202, 218007, 234254, 290144, 269576, 330154, 218868, 359769, 108437,
    234639, 191543]
private theorem eq35 : m31 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [38265, 88375, 29809, 35275, 27462, 27489, 63121, 126983, 52750, 75460, 40302, 22476, 160455,
    91491, 30000, 163378, 158873, 119863, 80282, 258485, 252533, 40954, 75748, 63415, 225687,
    129413, 49593, 232525, 55011, 34788, 119930, 75647, 235956, 27671, 612, 22967, 209107, 226080,
    34805, 275229, 242873, 31146, 131585, 144842, 85844, 175644, 9905, 206989, 184142, 35537,
    271102, 111867, 75944, 55242, 185079, 113828, 109651, 200882, 120608, 127698, 38206, 155525,
    37982, 27607, 155470, 100859, 98579, 86865, 241196, 23919, 10324, 214372, 247026, 181339,
    76166, 314638, 111973, 155285, 22911, 202555, 2155, 89127, 55574, 145519, 89148, 48387, 23821,
    127999, 279013, 181323, 206333, 197681, 55751, 28406, 35578, 30062, 23689, 127463, 63854,
    64115, 214017, 51016, 261251, 40410, 51289, 170997, 127681, 251609, 120580, 249245, 38772,
    55690, 56047, 134157, 80390, 76438, 290447, 287105, 38972, 243333, 188791, 3519, 65450,
    161574, 11588, 166090, 240324, 65375, 171194, 134659, 173424, 2659, 133727, 165023, 243487,
    166190, 51831, 56519, 24029, 232173, 87435, 240274, 11880, 38013, 315185, 220125, 171295,
    137813, 166781, 57921, 130063, 241540, 328357, 131806, 137428, 166068, 303407, 2436, 3414,
    155539, 66548, 173774, 282987, 185929, 226537, 247395, 235050, 134624, 3538, 34549, 121074,
    173253, 263352, 173809, 307432, 275354, 236776, 243213, 166699, 53305, 183253, 173380, 92758,
    144340, 188772, 295145, 201622, 87051, 11803, 165474, 57152, 263328, 345598, 159457, 78295,
    250506, 78308, 13383, 52590, 153797, 98928, 251688, 78327, 39480, 4495, 135210, 176904, 14532,
    214097, 99685, 98956, 176940, 289272, 98974, 226597, 156200, 83722, 67888, 132447, 175779,
    109957, 43574, 123129, 263449, 153011, 170911, 13901, 66368, 115456, 99023, 333539, 43723,
    53254, 94116, 100006, 93465, 24236, 231215, 211822, 284523, 12555, 177279, 112568, 267653,
    135170, 12612, 156142, 33971, 210759, 87478, 273006, 250839, 279824, 51517, 240402, 78351,
    66141, 93800, 3752, 122976, 177508, 224096, 171375, 177542, 51532, 14676, 265403, 42568,
    94210, 263382, 118095, 253057, 2974, 223447, 129681, 13687, 41902, 220296, 127913, 195385,
    33787, 77617, 93240, 161723, 170823, 99006, 171603, 284873, 38124, 67297, 13912, 287345,
    87356, 132550, 51633, 93368, 41968, 156661, 114872, 77054, 114887, 105804, 81544, 133815,
    29334, 176719, 24942, 49963, 122840, 251182, 77900, 80951, 152772, 283081, 336472, 66637,
    181696, 57200, 226990, 192256, 92928, 25555, 256291, 25597, 66085, 57269, 32318, 207431,
    189103, 4559, 186261, 37715, 29160, 43540, 122425, 161316, 132109, 322993, 144732, 225156,
    243685, 78516, 52081, 153281, 153210, 87592, 12780, 87613, 132132, 36456, 170844, 67318,
    105714, 173979, 115498, 29357, 30553, 127946, 59113, 293301, 304245, 345519, 45002, 350477,
    103214, 208446, 274634, 266218, 95359, 310561, 273567, 103683, 273573, 6470, 45396, 214052,
    350492, 306591, 271691, 307907, 193561, 59935, 271754, 262179, 71654, 311202, 233735, 123843,
    334871, 17835, 259520, 209722, 276953, 145643, 351600, 298270, 324261, 167952, 276973, 193740,
    322419, 150011, 254440, 332117, 352228, 305450, 157815, 168076, 26528, 145140, 217572, 153045,
    256990, 72146, 72162, 278995, 193890, 239237, 45880, 189564, 283521, 289692, 150235, 291934,
    140780, 46094, 268646, 334898, 18339, 152808, 347871, 304428, 60317, 189588, 292152, 264321,
    18545, 293355, 60395, 18618, 319558, 60454, 18658, 316817, 268865, 72741, 124836, 346089,
    350812, 286108]
private theorem eq36c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -1, -2) (1, 1, 0)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [88043, 124943, 236034, 96291, 349249, 79627, 284470, 311263, 60890, 361398, 259973, 338878,
    217951, 315778, 331688, 343404, 179608, 8077, 340883, 295937, 158459, 133027, 199161, 150666,
    19300, 8375, 306802, 179748, 223146, 335865, 306825, 325737, 141304, 228968, 350445, 125340,
    155011, 179772, 19434, 344905, 240688, 322582, 130792, 298867, 261151, 85006, 86226, 260156,
    334141, 339988, 350685, 213156, 322621, 264617, 360810, 19913, 305708, 332219, 301356, 245882,
    292457, 332764, 183739, 337351, 19947, 252207, 290110, 347387, 187766, 162334, 269407, 306881,
    169137, 277564, 317898, 351293, 184975, 290137, 297104, 262110, 158810, 151056, 97385, 237007,
    97402, 277644, 231325, 62165, 180254, 199325, 73957, 189801, 237037, 188038, 74036, 33296,
    361071, 342245, 230952, 143863, 281186, 326357, 276077, 350715, 326416, 218868, 142081,
    188242, 356545, 188298, 108437, 319807, 361459, 126294, 126335, 175117, 344677, 151385,
    255529, 343605, 277730, 169548, 172546, 269770, 30829, 211004, 350744, 276090, 47794, 194977,
    225645, 169645, 98019, 200754, 360149, 299488, 109130, 113574, 278991, 117596, 319897, 75127,
    142832, 47960, 277932, 337454, 169798, 312637, 322868, 49381, 151796, 129248, 151817, 281675,
    256090, 299375, 316175, 188528, 347619, 185002, 360887, 82005, 205620, 133586, 48048, 310877,
    359702, 22114, 117758, 48097, 343953, 343697, 324218, 229949]
private theorem eq36c450 : m36c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -1, -2) (1, 1,
  0) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -1, -2) (1, 1, 0)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [29838, 30936, 34190, 40841, 54380, 40906, 119907, 40809, 9200, 40871, 257558, 35502, 127119,
    30976, 376, 113774, 27773, 388, 225994, 55035, 50856, 38373, 9531, 88427, 33731, 63291, 63300,
    33598, 88726, 34736, 30031, 31130, 80261, 63225, 489, 206924, 584, 55120, 170166, 230856,
    83155, 263178, 164371, 22870, 55729, 50755, 111071, 50776, 49546, 90956, 31215, 242882,
    170381, 9854, 49898, 120515, 104197, 1093, 55432, 86907, 226142, 10600, 144143, 170246, 40973,
    64624, 23935, 243115, 183516, 250943, 10526, 236174, 77165, 3228, 23603, 81057, 184895,
    181356, 80580, 231041, 85858, 240890, 203225, 41369, 247049, 103458, 137303, 303602, 28228,
    92229, 314617, 164754, 98515, 23237, 63993, 219645, 64524, 240216, 12279, 120939, 147293,
    91952, 267524, 77383, 78189, 48358, 120636, 101424, 55622, 113803, 243010, 56048, 134095,
    80900, 1924, 31892, 137697, 200902, 147142, 14208, 43819, 115309, 319960, 128664, 104377,
    91855, 3360, 56768, 162402, 120916, 128074, 91039, 247096, 234906, 196275, 12303, 41629,
    247116, 29003, 266064, 39270, 272349, 130335, 221580, 87247, 84158, 165504, 276328, 143300,
    111180, 258628, 83854, 57170, 105914, 284183, 306193, 112599, 98879, 37669, 37707, 176621,
    101294, 144025, 93133, 226925, 15397, 36035, 110159, 276387, 232747, 119210, 121686, 41838,
    252951, 152196, 265315, 223730, 303822, 106538, 53221, 224180, 171539, 339796, 43667, 15500,
    86477, 112953, 67364, 270233, 32086, 94066, 41989, 105831, 77820, 128684, 1106, 111558, 10989,
    82352, 23138, 53325, 121392, 13046, 226378, 155907, 129996, 129603, 302068, 175720, 48715,
    247483, 253178, 147860, 57280, 77543, 152068, 176564, 138499, 242362, 153334, 66123, 43387,
    203797, 36373, 271312, 58496, 58976, 165644, 2924, 53172, 57510, 37441, 266974, 210882, 68110,
    278040, 176629, 131447, 159615, 253431, 49734, 147422, 41905, 165786, 36419, 42825, 209211,
    83981, 297714, 156630, 317295, 165869, 122716, 323397, 195397, 231217, 192374, 12853, 68825,
    138803, 174026, 14059, 136774, 185827, 256611, 186958, 123512, 329487, 335700, 344456, 295596,
    223467, 211250, 287993, 217479, 245044, 193949, 308045, 179134, 85785, 134025, 7808, 202880,
    250979, 295837, 273894, 179382, 276164, 326137, 130672, 7930, 128950, 269165, 96540, 277196,
    194186, 300011, 264518, 326297, 8533, 303077, 168916, 283971, 79726, 96903, 150884, 325116,
    187696, 152687, 255075, 277484, 146394, 150973, 205192, 151001, 289013, 218446, 206671,
    305872, 246018, 79934, 158816, 194476, 350363, 61922, 229348, 142023, 326955, 255284, 314330,
    201108, 269609, 292771, 269644, 301443, 97724, 180551, 246360, 288594, 108380, 188315, 142298,
    342789, 213443, 213458, 231632, 334244, 219218, 312613, 272772, 62846, 48023]
private theorem eq37 : m36 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -1, -4) (1, 1, 0) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [230811, 80203, 22381, 27425, 50722, 37824, 22286, 85306, 232486, 75547, 98407, 131572, 127131,
    136883, 251506, 54946, 119972, 109577, 153136, 224845, 9380, 242683, 63365, 159010, 31320,
    214898, 48315, 23030, 242839, 82339, 1252, 197696, 86284, 546, 35556, 63809, 127600, 203529,
    111938, 83297, 234873, 153579, 127384, 258098, 184198, 1021, 24290, 55781, 28426, 38737, 1458,
    28080, 28176, 31383, 10391, 1890, 224879, 262318, 28270, 143365, 43425, 93758, 270306, 42897,
    86841, 236610, 38592, 28433, 181385, 85941, 166169, 197451, 316371, 78230, 87449, 65581,
    112205, 12444, 251669, 111667, 153618, 192290, 145899, 36330, 68522, 201333, 235128, 3724,
    90206, 66166, 128512, 232953, 273018, 42832, 152237, 316413, 266752, 30272, 92447, 284635,
    94099, 45134, 343193, 298477, 124876, 358313, 289988, 29603, 350311, 274229, 316124, 136566]
private theorem eq38 : m37 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -1, -8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [230805, 9081, 40260, 80203, 37824, 22286, 232486, 100636, 127131, 98407, 22504, 136883, 40882,
    75767, 119836, 246933, 224845, 89206, 75994, 54946, 82223, 214898, 175464, 153136, 9380,
    31320, 236149, 546, 83277, 202228, 242839, 215015, 203529, 63365, 86284, 63789, 63809, 28426,
    82339, 252576, 127384, 185134, 83624, 31393, 281766, 120781, 65407, 22701, 111938, 713, 24290,
    219701, 1458, 56088, 23733, 222193, 86711, 22991, 1890, 224879, 262318, 232790, 30457, 49936,
    106052, 14392, 43425, 3714, 51653, 164749, 236610, 181385, 53957, 103487, 112027, 120802,
    236579, 162742, 316371, 184916, 87449, 252723, 57231, 138455, 111667, 153618, 36267, 14486,
    201333, 251620, 210082, 105482, 177559, 115312, 128512, 105581, 87630, 173965, 94099, 59621,
    284269, 59831, 45601, 212618, 343193, 223037, 276995, 225458, 335759, 350884, 340824, 141073,
    357062, 150635, 289988, 141288, 315830, 357119, 275732, 312566, 47518, 199681, 278526, 30859]
private theorem eq39 : m37 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -3, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [75401, 80203, 22337, 37824, 94, 85306, 100636, 127065, 246933, 131572, 119836, 127131, 136883,
    100776, 232009, 104123, 251506, 119972, 246922, 224845, 109577, 91514, 55518, 203529, 214898,
    146674, 31227, 278686, 37877, 159010, 226162, 153579, 242683, 146842, 54570, 22701, 35556,
    37581, 173129, 83297, 127384, 76178, 91818, 83624, 31393, 48315, 242939, 234873, 89350, 23307,
    28080, 774, 41148, 2499, 118479, 713, 226063, 10163, 1414, 23733, 134195, 64437, 31383, 99998,
    1890, 240342, 28270, 325552, 65608, 145899, 143365, 90206, 249142, 137185, 80551, 32173,
    236610, 38592, 252576, 11037, 188906, 82279, 127632, 147266, 238050, 241574, 232790, 103857,
    29041, 197451, 316371, 87449, 112205, 87461, 251669, 234926, 317384, 13363, 43447, 3724,
    276507, 207468, 66925, 154350, 4655, 115312, 253227, 272874, 82666, 316413, 266752, 173999,
    323270, 59621, 45134, 72528, 160281, 340824, 154909, 302980, 96671, 125320, 239396, 8562,
    248358, 283986, 350311, 274229, 269576, 269595, 270859, 99904, 255408, 348991, 169948]
private theorem eq40 : m37 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -1, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [75401, 9081, 54806, 80203, 37824, 33534, 100636, 232486, 75547, 91483, 127065, 50898, 131572,
    9373, 54946, 98407, 119836, 40882, 100776, 22504, 129900, 109577, 31227, 153136, 9380, 31320,
    214898, 37877, 226162, 63789, 22493, 89206, 202228, 242683, 22617, 528, 83250, 1252, 64437,
    83624, 104123, 86284, 37581, 226063, 76045, 23733, 222193, 86711, 31397, 114387, 22701,
    111938, 242939, 35556, 10163, 164723, 164749, 56088, 89348, 213699, 234859, 232790, 240342,
    28270, 87449, 112205, 143365, 3724, 66925, 80551, 51104, 32173, 1414, 153579, 63809, 252576,
    181385, 41148, 14202, 100368, 144937, 78100, 236579, 35964, 197451, 78230, 184916, 28302,
    12444, 85622, 65608, 198222, 145899, 235539, 53158, 105482, 177559, 3885, 154350, 43561,
    115312, 14814, 24119, 87630, 342084, 92458, 249144, 192071, 94099, 261524, 323270, 59621,
    123808, 261116, 340824, 46632, 289988, 205006, 125320, 141288, 8562, 278932, 284005, 73900,
    324068, 99904, 255408]
private theorem eq41 : m37 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -3, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [9081, 29838, 40260, 49461, 40841, 33534, 40906, 98407, 100636, 119836, 33541, 153136, 40871,
    257558, 9380, 202228, 30966, 127119, 31320, 27522, 388, 113774, 89206, 54946, 27773, 232486,
    27954, 63365, 9494, 113808, 50856, 225994, 55035, 230856, 31130, 88726, 376, 30031, 55120,
    242882, 235661, 86780, 86284, 584, 55729, 33731, 713, 129900, 51322, 50755, 170166, 83277,
    89348, 40920, 9854, 236149, 185095, 37877, 1414, 83624, 50776, 40973, 23733, 10600, 22701,
    314617, 24290, 219701, 63789, 181385, 86905, 22991, 111938, 85858, 63809, 23603, 181356,
    250943, 55548, 231041, 31397, 22617, 104197, 1458, 222193, 243115, 86711, 28228, 320087,
    77381, 200902, 63225, 63300, 48358, 50940, 28385, 203225, 164749, 76265, 120352, 183506,
    12279, 290652, 39270, 232790, 93640, 240342, 14208, 236174, 51653, 120636, 3228, 10549, 1584,
    22884, 55622, 114166, 23935, 56088, 240216, 144870, 120777, 12303, 197839, 31892, 146987,
    272980, 166230, 30457, 129996, 83832, 172884, 84158, 114387, 57170, 261505, 112494, 10856,
    63993, 103458, 252576, 112031, 3360, 226320, 144937, 120916, 78100, 247096, 234906, 41629,
    12307, 76914, 1924, 91952, 163484, 134233, 267437, 92229, 81288, 77433, 165504, 252723,
    104880, 235697, 81388, 13242, 106052, 101686, 31948, 14392, 31966, 83869, 235100, 114537,
    251620, 36035, 110159, 36076, 257895, 66895, 121686, 252951, 66931, 154350, 43561, 319960,
    165786, 84311, 339796, 192374, 94099, 24992, 14104, 128664, 80551, 1667, 28137, 91855, 10989,
    247326, 98673, 28922, 155729, 56333, 78084, 243421, 165329, 236579, 226554, 130335, 129613,
    24032, 326526, 105058, 184916, 87449, 12444, 111180, 11970, 51267, 317106, 112302, 25466,
    119147, 57231, 57256, 138455, 147862, 66717, 57280, 252911, 31968, 51493, 243570, 105335,
    210082, 43819, 267498, 15397, 203797, 57345, 235539, 105482, 3862, 177559, 260911, 41838,
    177595, 241354, 53172, 265315, 68060, 278040, 176629, 289163, 340225, 253431, 52052, 148168,
    49734, 105581, 201712, 303822, 41905, 128585, 106568, 13743, 24119, 53220, 36419, 87630, 4195,
    155983, 41925, 156631, 94008, 156484, 92458, 195397, 231217, 249144, 192071, 81556, 132603,
    136782, 77917, 128684, 58687, 12945, 272966, 256611, 59621, 123512, 208371, 238950, 284269,
    335700, 59831, 323311, 268406, 344456, 212562, 295596, 272264, 193538, 336684, 174407, 45601,
    212618, 182429, 261116, 217479, 276995, 280660, 341312, 140729, 85785, 202935, 295839, 284460,
    350884, 273894, 273910, 276164, 351626, 234041, 340824, 141073, 7930, 359829, 274063, 252109,
    358217, 326846, 150597, 150635, 266369, 284542, 279359, 160363, 160377, 161525, 289988,
    300011, 141288, 168762, 135785, 168916, 275557, 340071, 150836, 46946, 283971, 73333, 172356,
    325116, 152673, 357119, 275732, 322631, 180055, 169259, 246018, 189753, 255244, 306975,
    187967, 205329, 129064, 314330, 312566, 310383, 235610, 352183, 301443, 200671, 205461,
    246368, 108407, 102076, 296820, 169449, 74501, 97866, 151400, 357444, 199681, 85121, 316325,
    30859, 142664, 113649, 308588, 175316, 318192, 224831, 75296, 133961, 29767]
private theorem eq42 : m36 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -3, -4) (1, 1, 0) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [230805, 37266, 164285, 22286, 9200, 75767, 206193, 222117, 63291, 40809, 203529, 38373, 75994,
    546, 489, 9641, 1093, 257541, 48252, 40882, 127176, 222019, 49576, 65407, 31015, 76081,
    242839, 131374, 134095, 41148, 175420, 75813, 83155, 55276, 206924, 22870, 234832, 23237,
    49662, 41369, 175464, 159417, 56455, 226206, 311888, 43425, 176621, 86477, 94066, 49898,
    28426, 23138, 307384, 53325, 120802, 162742, 221580, 78219, 316371, 293965, 143300, 14237,
    36267, 143216, 201333, 226925, 36373, 271312, 119210, 58496, 101820, 266974, 43667, 173965,
    114958, 173296, 198092, 174026, 173670, 293219, 283293, 143637, 343193, 172050, 18013, 225458,
    193808, 7808, 334969, 128950, 329579, 125272, 353203, 141600, 292775, 278526]
private theorem eq43 : m42 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -5, -8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [90921, 230805, 22286, 91483, 76, 219409, 206193, 272458, 313803, 318942, 222117, 75813, 152874,
    28103, 9641, 49576, 38529, 48252, 63382, 546, 241046, 257541, 91471, 33627, 33837, 75994,
    22870, 203207, 55907, 50920, 40882, 76081, 100955, 131374, 935, 260738, 10828, 173965, 31015,
    104134, 120108, 234832, 23594, 76212, 175464, 63839, 243093, 213699, 104297, 203346, 177045,
    173670, 323270, 80263, 31098, 136215, 103915, 76796, 49662, 41369, 23138, 195282, 252805,
    35947, 65936, 54433, 2127, 220137, 36267, 85647, 43433, 148073, 271213, 101820, 220218,
    266974, 118308, 53201, 175667, 114958, 173296, 160962, 273544, 283293, 343193, 18013, 7305,
    225458, 193808, 334708, 353203, 269611, 200645, 97682, 50537, 347927]
private theorem eq44 : m42 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -7, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [75401, 257022, 54806, 30976, 9200, 91483, 48147, 76, 272458, 48221, 9373, 109577, 63291, 48248,
    63382, 38373, 120009, 134596, 40882, 75706, 104134, 163289, 10163, 10295, 38465, 9531, 528,
    22870, 1252, 23268, 78189, 222019, 226162, 23237, 100830, 213699, 134095, 120317, 120515,
    170246, 41148, 42198, 118050, 42862, 297552, 80261, 83155, 31098, 55276, 240890, 136215,
    164723, 184895, 252805, 222032, 166147, 221580, 173794, 252744, 293965, 258628, 14237, 147513,
    253178, 37669, 84209, 93771, 189157, 36373, 271312, 53158, 119210, 66925, 68617, 115312,
    159615, 156434, 43667, 173296, 198092, 94066, 174026, 114968, 261524, 71791, 172050, 217471,
    287993, 174503, 225458, 179382, 334969, 128950, 277196, 287083, 303077, 347059, 260241,
    269609, 264787, 142298, 299380]
private theorem eq45 : m42 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -5, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [75401, 90921, 257022, 219407, 54806, 91483, 76, 272458, 9200, 48221, 52942, 9373, 63291, 28103,
    206193, 222117, 48252, 63382, 257541, 38529, 33627, 75706, 33837, 75995, 134596, 241046,
    10295, 98493, 91471, 76081, 100830, 10654, 118050, 104134, 38373, 528, 234832, 226162, 134095,
    935, 120317, 41148, 266709, 191860, 177045, 42862, 173965, 173670, 80263, 31098, 261762,
    240890, 103915, 23237, 10163, 76212, 23268, 131374, 78059, 127632, 42198, 80918, 258646,
    14237, 200942, 14658, 53201, 342095, 156434, 118428, 226715, 173296, 114968, 261524, 160962,
    146127, 244868, 71791, 217471, 287993, 18013, 179382, 311773, 287083, 334708, 347059, 81989,
    260241, 269611, 200647, 264787, 75191, 299380, 22018]
private theorem eq46 : m42 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -7, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [22296, 29838, 75401, 54806, 30936, 80203, 76, 94, 37824, 40841, 257558, 119836, 30984, 9200,
    127065, 91483, 202228, 203531, 22504, 100636, 38298, 80541, 376, 131572, 104123, 50896, 38373,
    388, 85830, 9531, 100776, 119972, 22701, 63291, 63225, 109577, 713, 170181, 129900, 89350,
    22493, 63558, 153117, 226063, 37877, 134849, 49546, 104420, 170381, 55432, 234859, 120515,
    55518, 184577, 226162, 10163, 38512, 10600, 83624, 83123, 246922, 242683, 76109, 83250, 90948,
    76178, 231041, 528, 263178, 242939, 1414, 76045, 1252, 56048, 120449, 213699, 23733, 222193,
    252462, 236174, 37581, 88427, 104197, 77165, 83297, 85858, 247049, 134195, 99672, 64437,
    10654, 10526, 41148, 120916, 43160, 184198, 51104, 32173, 203225, 23237, 164723, 134095,
    181356, 240216, 241574, 28270, 215337, 65608, 3724, 87509, 211078, 115309, 41838, 265315,
    173999, 86477, 192071, 137189, 101424, 41376, 102540, 219647, 252805, 100368, 56768, 143193,
    91952, 238050, 200902, 261643, 272850, 78189, 170725, 29041, 28302, 84158, 276328, 258628,
    325552, 232690, 56641, 175720, 235009, 66123, 143365, 226925, 93771, 267498, 90206, 2895,
    260897, 2924, 115312, 224180, 42862, 342084, 43667, 112932, 249142, 67364, 41989, 3156,
    261524, 4787, 128676, 80551, 111558, 219927, 103458, 76265, 252576, 236605, 56333, 144937,
    80900, 196275, 127632, 28503, 226554, 232790, 221580, 240342, 197451, 109945, 184916, 87449,
    185348, 171304, 83854, 87457, 48715, 31948, 145899, 226416, 36358, 287325, 98739, 83883,
    271312, 258796, 101784, 25658, 53158, 119210, 66925, 3885, 154350, 43561, 42617, 272874,
    238134, 49734, 343895, 53221, 42825, 209211, 186298, 82666, 50014, 138748, 165053, 171620,
    172832, 93343, 68825, 118428, 303661, 174026, 297560, 105831, 59137, 162433, 185827, 4805,
    323270, 293219, 244874, 346896, 178922, 86525, 95442, 289510, 272427, 354371, 59938, 336685,
    29525, 223467, 45482, 268467, 265572, 316477, 217348, 315580, 178989, 261116, 287993, 288001,
    72244, 308045, 85785, 72528, 340824, 326137, 361478, 130672, 318338, 128950, 280734, 154909,
    96540, 8104, 302980, 218007, 242543, 282160, 282196, 96671, 46632, 61487, 205006, 223130,
    125320, 290010, 239396, 350839, 8562, 350533, 340071, 274112, 91342, 79726, 96903, 264597,
    283986, 205105, 187652, 264649, 269382, 205192, 297088, 234254, 131560, 79934, 33271, 194476,
    296091, 332243, 355395, 290144, 201127, 269576, 360107, 213405, 108407, 296230, 99904, 255408,
    287049, 85103, 194703, 342789, 348991, 342805, 272789, 311023]
private theorem eq47 : m36 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -1, -4) (1, 1, 0) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [22337, 34190, 27578, 136883, 33556, 214898, 251506, 50856, 88726, 27773, 55729, 40809, 33731,
    91514, 206924, 9854, 111071, 159010, 55610, 127131, 82097, 34736, 55120, 489, 35556, 88414,
    48369, 9518, 23935, 279285, 146842, 50776, 33598, 22870, 121019, 11311, 54570, 48315, 153579,
    81057, 243115, 197917, 243452, 39270, 15500, 211421, 160962, 118479, 235654, 31130, 314617,
    173129, 1106, 63993, 303602, 234906, 247116, 99998, 101539, 137697, 152921, 56941, 130335,
    114256, 112205, 143300, 105914, 13363, 43447, 15397, 203797, 36035, 110159, 36373, 93887,
    176966, 253227, 41905, 24118, 211949, 166492, 242063, 166635, 185812, 77067, 153400, 269165,
    312481, 303077, 84978, 325116, 305872, 126072, 270859, 108380, 108587, 126360]
private theorem eq48 : m47 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -1, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [9081, 33534, 98407, 40906, 30966, 54946, 50856, 33731, 10038, 214896, 27773, 55729, 127119,
    52942, 88726, 22617, 9854, 55193, 144143, 55120, 170166, 9518, 22870, 23935, 243115, 246981,
    100691, 50776, 120009, 584, 64700, 63789, 81057, 234906, 63382, 83155, 303602, 86711, 247096,
    176479, 41629, 28228, 39270, 118050, 14208, 110159, 15500, 31130, 242832, 314617, 48358,
    100927, 243010, 63993, 137303, 243421, 247116, 121392, 267437, 56941, 130335, 166230, 302068,
    112205, 43447, 15397, 36035, 36373, 175759, 53172, 211874, 68060, 159615, 41905, 165786,
    106568, 24119, 242063, 92458, 12853, 128664, 12945, 123808, 95872, 252109, 179618, 287083,
    289988, 141288, 303077, 168938, 283971, 325116, 324757, 305872, 246018, 108587, 231632,
    219218, 293815, 308588, 133961]
private theorem eq49 : m47 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -3, -8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 20 30 m49 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [38, 40778, 40287, 261388, 75484, 22337, 34190, 50723, 27578, 251506, 91471, 22748, 54363,
    33556, 91514, 88726, 206924, 113752, 82097, 489, 35556, 98441, 33731, 9518, 48369, 10038,
    279285, 40809, 127131, 129924, 33598, 120009, 314617, 39139, 76291, 243115, 131085, 121019,
    235654, 131718, 1341, 55962, 170508, 81057, 147266, 56941, 43447, 36035, 36373, 307494, 93887,
    115291, 253227, 263475, 24118, 185812, 160962, 118479, 269165, 230311, 310202, 131489, 287083,
    84978, 141438, 126072]
private theorem eq50 : m47 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [40778, 219407, 40287, 9081, 34190, 214896, 10040, 27773, 98407, 33556, 22617, 134596, 55610,
    144141, 91471, 27578, 170166, 82097, 52942, 9518, 250775, 22793, 22748, 242950, 63789, 89373,
    246981, 63382, 129924, 242832, 120009, 237858, 181385, 131085, 234906, 209254, 39270, 42198,
    230046, 243492, 11311, 118050, 242063, 160962, 118479, 75509, 1341, 10023, 63993, 23935,
    10059, 935, 86711, 247096, 243421, 297616, 147266, 121392, 197820, 267437, 103857, 56941,
    215346, 112058, 300137, 43447, 36035, 110159, 307494, 200291, 122391, 68060, 293979, 263475,
    106568, 24119, 309405, 166492, 92458, 77775, 12852, 211421, 185812, 77067, 220396, 307862,
    45667, 140533, 140729, 230311, 252109, 282093, 310202, 202980, 172226, 287083, 168938, 239571,
    150836, 141438, 283971, 294562, 325116, 324757, 305872, 246018, 126072, 219218, 142697,
    293815, 133961]
private theorem eq51 : m47 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [9081, 75401, 40260, 257022, 219407, 54806, 40841, 76, 33534, 30984, 91483, 100636, 9222,
    114061, 119836, 98407, 257558, 202228, 30966, 22504, 52942, 9200, 203531, 388, 85830, 119896,
    202, 9373, 27773, 48221, 376, 83123, 30031, 230856, 54946, 63291, 134596, 22701, 85329,
    272458, 63225, 31130, 31098, 38298, 584, 242882, 83277, 129900, 63621, 163289, 10163, 89348,
    50776, 9854, 236149, 10040, 55432, 713, 120009, 170166, 85858, 181385, 155168, 234859, 63382,
    22617, 159332, 63789, 23268, 241046, 23733, 10295, 75706, 22793, 76311, 240890, 226162, 23237,
    76045, 86905, 98493, 80261, 528, 104197, 28385, 76291, 120317, 86711, 250943, 38373, 219701,
    104420, 1252, 56048, 219651, 56088, 120449, 134095, 120350, 120352, 183516, 41148, 91952,
    77383, 242939, 50940, 28137, 22884, 1414, 100830, 76364, 63993, 164723, 240216, 10654, 120916,
    234906, 236579, 39270, 200902, 226554, 42198, 30457, 172884, 118050, 14208, 137189, 80551,
    10549, 111558, 243010, 10989, 247049, 78059, 3360, 144937, 247096, 243421, 28228, 232790,
    272850, 78181, 221580, 166230, 173794, 81288, 240342, 184916, 84158, 87449, 39338, 53378,
    111180, 258646, 13242, 250944, 222564, 114537, 143365, 14527, 136748, 252951, 177595, 265315,
    39591, 112902, 42862, 84311, 156651, 43667, 174026, 297552, 88726, 1584, 114166, 102540,
    236605, 222193, 76186, 28892, 98673, 172854, 56333, 166107, 196275, 127632, 162668, 266709,
    222032, 146987, 181433, 267437, 185303, 129613, 326526, 252744, 109945, 77433, 243159, 276328,
    112058, 147511, 159222, 81388, 57231, 122113, 147860, 66717, 37669, 300137, 83869, 51493,
    243570, 237956, 226925, 93771, 226436, 36358, 15397, 203797, 287325, 113878, 87509, 271312,
    57444, 175759, 154350, 43561, 68060, 220218, 176629, 29211, 290687, 128585, 106568, 24119,
    156630, 192033, 94008, 156434, 172832, 92458, 231231, 249144, 106741, 68825, 138803, 226715,
    4250, 173296, 136782, 261524, 128684, 12945, 220396, 256611, 186954, 244874, 178923, 307862,
    272427, 212562, 123808, 59938, 265572, 174407, 71791, 261116, 217471, 287993, 174503, 153400,
    140729, 95872, 202935, 179384, 351626, 286113, 334969, 128950, 326846, 154909, 179618, 150597,
    202988, 311773, 172226, 287083, 223130, 125320, 290010, 141288, 174730, 168916, 168938,
    340071, 168952, 300046, 91342, 283971, 347059, 79726, 361500, 172356, 325116, 340602, 324765,
    206671, 305872, 246018, 141842, 189753, 133231, 81989, 260241, 62298, 312566, 269611, 350919,
    214214, 20722, 213405, 304831, 191543, 274720, 143966, 219218, 142697, 293815, 338590, 299380,
    272789, 133961, 22105]
private theorem eq52 : m36 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -3, -4) (1, 1, 0) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [22296, 37824, 29838, 48147, 40906, 40871, 153136, 50856, 127119, 9380, 31320, 55729, 80541,
    33731, 185095, 55120, 163216, 38364, 214896, 10600, 109577, 40973, 236174, 3228, 63809,
    164749, 144143, 10526, 272980, 339796, 94099, 83155, 242683, 86284, 48358, 222019, 203225,
    41376, 252462, 236094, 100368, 56768, 41629, 247116, 163484, 166147, 130335, 29041, 24032,
    215337, 37707, 57345, 2895, 138260, 159615, 340225, 49734, 41905, 165786, 224180, 12852,
    198092, 155989, 4271, 99796, 181860, 272966, 268406, 178989, 85785, 295837, 302980, 239396,
    350839, 172291, 303077, 205037, 73333, 205192, 203086, 99904, 316325]
private theorem eq53 : m52 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -5, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [90921, 49461, 219442, 232486, 29838, 40871, 48252, 206193, 153136, 40906, 33541, 50856, 55035,
    9380, 28103, 242815, 185095, 235661, 75732, 33837, 31320, 256895, 38529, 40920, 241969, 1136,
    10600, 9494, 236174, 48360, 3228, 89335, 10059, 935, 80918, 177045, 339796, 94099, 33731,
    111938, 86284, 136215, 55923, 103915, 55810, 63809, 155729, 163484, 272980, 24032, 11970,
    57256, 200942, 260911, 101820, 289163, 340225, 148168, 49734, 53201, 105614, 41905, 342095,
    327540, 12852, 198092, 114968, 160962, 58687, 146127, 59831, 323311, 268406, 85785, 172291,
    205037, 275557, 150836, 182741, 255244, 316325, 240124]
private theorem eq54 : m52 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -7, -8) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [40778, 22296, 37824, 94, 219442, 29838, 48147, 131572, 33556, 80541, 37581, 163216, 237858,
    90948, 55810, 89373, 181356, 100776, 9518, 38364, 10600, 144141, 109577, 75995, 236174, 89335,
    935, 10526, 100368, 56768, 215337, 215346, 307494, 263475, 246922, 214896, 22748, 242683,
    41376, 10059, 134195, 99672, 252462, 236094, 143193, 166147, 241574, 261643, 284403, 29041,
    215544, 37707, 2895, 41808, 41838, 84271, 293979, 49734, 224180, 138748, 12852, 41989, 185812,
    155989, 4787, 160962, 59750, 178989, 45667, 300572, 302980, 358586, 239396, 350533, 150836,
    308314, 205192, 131560]
private theorem eq55 : m52 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [90921, 40778, 22296, 219442, 48248, 9380, 28103, 242815, 185095, 235661, 80541, 33837, 163216,
    237858, 89373, 129940, 40906, 241969, 55810, 109577, 35512, 9494, 242683, 89335, 935, 10526,
    100368, 56768, 120988, 215337, 215346, 177045, 75732, 9518, 111938, 86284, 48360, 136215,
    55923, 63809, 164749, 10059, 134195, 236094, 143193, 261643, 272980, 284403, 29041, 215542,
    147492, 57256, 2895, 41808, 93978, 101820, 289163, 340225, 293979, 224180, 256371, 12852,
    198092, 114968, 160962, 58687, 272966, 146127, 45363, 268406, 172051, 178989, 45667, 150264,
    273841, 84909, 358586, 205037, 275557, 150836, 308314, 240124]
private theorem eq56 : m52 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,1,-2) (1,1,0) R05.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done3 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-1,-4) (1,1,0) R05.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-3,-4) (1,1,0) R05.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done6 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-1,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-3,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-1,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-3,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done5 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-1,-4) (1,1,0) R05.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-5,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-7,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-5,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-7,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done10 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-3,-4) (1,1,0) R05.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-1,-2) (1,1,0) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,7,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,5,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,7,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,5,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,3,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,3,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,1,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,3,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,1,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,1,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,7,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,5,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,7,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,5,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done26 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,3,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,3,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,1,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,3,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,1,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done31 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,1,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,1,-2) (1,1,0) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-1,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-3,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-1,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-3,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done37 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-1,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-5,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-7,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-5,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-7,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done42 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-3,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-1,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-3,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-1,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-3,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done47 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-1,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-5,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-7,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-5,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-7,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done52 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-3,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-1,-2) (1,1,0) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 19 29 dirs19 dirs29 (2,5,5) (0,0,-1) (1,1,0) R05.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done36

theorem complete : Certified 19 29 dirs19 dirs29 (2,5,5) (0,0,-1) (1,1,0) R05.union 0 :=
  done0

end Sun273568.Quad.Geo6.R05.NegZ
