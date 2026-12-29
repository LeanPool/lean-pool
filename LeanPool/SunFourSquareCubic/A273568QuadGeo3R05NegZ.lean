/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R05Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R05.NegZ
/-- Packed bitset 0 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask0 : Nat := sunMask% [
  "bbffbbg18/bfbbfbg25/bffbbffbfbbfbbbfbfffffffbbbbg13/bbbbbbffffff15f1519df1fd159153df99",
  "ff1fb955fdd55g13/15b355959f51f79151f591f317915955915g13/9f99d9ffbbfb5ff111ddf1115991f9",
  "db99995fb9115dff55g18/d99f135fd555f9f1f15b91395fb919g12/59bf115f931f55f755ddfdfdf7f555",
  "dfdddd5fff5555d5f5g18/d7dfdf57dd5df5d5f557d55d55f55dg13/7f7775fd5dd5ff113ddf153d5b15bd",
  "ff99f5ff91fddddg15/5b313d59f53fffffff5f3f35f911b55951g13/5d919b5fb11b11f111dbf73199f99",
  "99bfb995ffd1155ff55g12/11f311b3ff3373f111f1fff19bf99951f119g12/33f3331ff119b3f733bbf3b",
  "333b337bfbbbb3fbb33g18/bbbfbbffffff77b333f7b3f333f33b73b33bg12/33b3333fb33f1ff111bff33",
  "35fd5f59f9f991fb911dfddddg12/1fb31f9f9f51ffbff3ffd5ff1f93195f91g14/1f911f1f9119d5ff559",
  "ffb51919b11bbbffb9fbb91g18/91bb11999f11d39b11fbbbff939b1bdfdf5dg18/9fdb1999f99f9ff117f",
  "fffff9b999f9fb99d55f557g12/11b317d1ff35fffffff195f5g24/33b33f1f971dg108/1ff51fbff733bf",
  "b7339f9db91fbd115ff555g18/9fdf19df9511ff95f11f9599ffd51bg12/1fb51f7fd51b7ff5559df11111",
  "d1119f99991ff99155d555g12/55ff5599bf115f9911f191f1f3991d519119g13/191111f9919g108/11f1",
  "51b9f11133f733dbff991ff91155f5f5g13/3f31991df9177d113f1d5f913d11d51f119g12/77f77f1fd13",
  "933f3739ff1511391519f99d99fb95355df55g12/1fb351919f51fffffff391f3fb915953915g13/119171",
  "1f9f5931f351d9f31133b733ffffff7ffff555d7f5g12/31f311f19f11f39391f193f11f9b19519339g12/",
  "1193115f9b19bffbffbffff33ff3ffbfbbfb3fbbf3g18/bff3f3bfbff37ff3f3fff7f73fb3fb7fb3fbg12/",
  "3ff3f33fffff15f31f9df399159b1b9f9bf9fffffff5d75g13/55f7dd95bf19579f19f593f97ff77f55931",
  "dg12/15bf591ff319ffffffbbf3f7b7bfffbbbbffbfbbff77f7f7g12/33b3f7b3bff7f3b3fff3b3ffbbf3f",
  "ffbb3g14/bbfbffffffff11ffb599f19511fff59b999d1fb995g18/1ff39591bf9f539195f191f513f1dd5",
  "199ddg12/1591951f959dbbfbbfdffddf9b9f9f9bbb9fffb9dfdfdddg19/9f9f9fdb99bffb99g26/bbf99f",
  "dfddg110/13ff1f99ff1f1f9f1f9bffbf3fbf1f55ff5g14/1bf1f91ff1f5b9f1ff99fff139f1f519f1g13/",
  "119f1f1f9f1f11f1d9bbf3bf1f999ddfdddd3fbbbf5dd5ddg12/11b3ff919f9fdb99bdf191f91391995f91",
  "9g13/3191bdffffff5ff557dff5575ff55fdffddf5ffdf75ff5f7g12/5ff757dfff575ff557fff5f75ff55",
  "f5ff75g13/5fffd7dfffff11f11599f9df119115ffffff1fb9f5g19/3b33f9f9f1d53911ff191f533b33ff",
  "191g14/1191151f951d11f3139ff3f31193179b9b9fffffff55d757g12/d9bb9ff7ff77539313f193f3g24",
  "/1193533fb33bfffffffdf113f5b1f1ffbb99ffbd11f5f55dg13/7ff55f5bf11f7b111f5f5f5fff11df5b9",
  "19g13/5b111ffb1f959f911d9f9111999119b9bfd1fb9115ddf55g12/19bb1199df915b9911fb99f33bbf1",
  "d59f919g12/199931bfbb3b"]

/-- Packed bitset 1 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask1 : Nat := sunMask% [
  "bbffbbg18/bfbbfbg24/bbffbbfbbfbbfbbbfbfffffffbbbbg13/bbbbbbffffff15f1519df1f51591539f9",
  "9ff1fb955f5d55g13/15b355959f51f79151f591f317915955915g13/9f99d9ffb3fb5ff111d9f1115991f",
  "1db99995fb9115dff55g18/d99f135fd555f9f1f15b91395fb119g12/59bf115f931f55f755ddfdfdf7f55",
  "5dfdddd5fff5555d5f5g18/d7df5f57d555f5d5f557d55d55f55dg12/77f7775fd55d5ff113ddf15355b15",
  "3dff99f5ff91fddddg15/5b313d59f53fffffff5f3f357911b55911g13/5591135fb11b11f1119bf33199f",
  "9999bfb991ff91155ff55g12/11f311b3ff3373f111f1fff19bf99951f119g12/33f3331ff11933f333bbf",
  "33333b337bfbbbb3fbb33g18/bbbfbbffffff73b333f3b3f333f33b73b33bg12/33b3333fb33f1ff111bff",
  "3335fd5f59f9f991fb911dfddddg12/1fb31f9f9f51ffbff3ffd5ff1f93195f91g14/1f911f1f9119d5ff5",
  "59ffb51919b11bbbffb9fbb11g18/91bb11919f11d39b11fbbbff939b1bdfdf5dg18/9f9b1999f99f9ff11",
  "7ffffff9b999f9fb99d55f557g12/11b31791ff35fffffff191f5g24/33b3371f931dg108/1ff51fbff733",
  "3fb7339f9db91fbd115ff555g18/9f9f115f9511ff95f11f9519ff951bg12/1fb51f3f951b7ff55599f111",
  "1191119b99991fb91155d555g12/55ff5591bf115f9111f191f1f3911d519119g13/191111f9119g108/11",
  "f151b9f11133f3339bff991ff91155f5f5g13/3f31191df1173d113f1d1f113d11d51f119g12/77f77f1fd",
  "13933f3739ff1511391519f99d91fb95355df55g12/1fb351919f51fffffff391f3f3915953915g13/1191",
  "711f9f5931f35199f31133b333ffffff7ffff555d7f5g12/31f311f19f11f39311f193f11f9319519339g1",
  "2/1193111f9319bffbffbffff33fb3ffbfbbfb3fbbf3g18/3ff3f3bfbff37ff3f3fff7f73fb3fb7fb3fbg1",
  "2/3ff3f33fffff15f31f9df31915931b9f9bf9fffffff5d75g13/55f75d95bf19579f19f593f97ff77f559",
  "31dg12/15bf591ff319ffffffbbf3f733bff7bbbbffbfbbff77f7f7g12/33b3f7b3bff7f3b3fff3b3ff33f",
  "3fff3b3g14/bbbbffffffff11ffb599f19511fff59b999d1fb995g18/1ff39591bf9f539195f191f513f1d",
  "d5191ddg12/1191951f919dbbfbbfdffddf9b9f9f9bbb9fffb9dfdfdddg19/9f9f9fdb99bffb99g26/bbf9",
  "9fdfddg110/13ff1f99ff1f1f9f1f9bffbf3fbf1f55ff5g14/1bf1f91ff1f539f1ff99fff139f1f519f1g1",
  "3/119f1f1f9f1f11f1d9bbf3bf1f919ddfdddd3fbbbf55d5ddg12/11b3ff919f9fdb99bdf191f91391995f",
  "919g13/3191bdffffff5ff557dff5575ff557dffddf5ffdf75ff5f7g12/5ff757dfff575ff557fff5f75ff",
  "55f5ff75g13/5fff57dfffff11f11599f9df119115ffffff1fb9f5g19/3b33f9f9f1553911ff191f533b33",
  "ff191g14/1191151f911d11f3139ff3f31193179b9b9fffffff55d757g12/99bb9ff7ff77539313f193f3g",
  "24/1193533fb33bfffffffdf113f5b1f1ffbb99ffb911f5f555g13/7ff55f5bf11f7b111f5f5f5fff11df5",
  "b119g13/5b111ffb1f919f91199f9111999119b9bfd1fb9115ddf55g12/19bb11999f115b9911fb99f33bb",
  "f1d59f919g12/1999313fbb3b"]

/-- Packed bitset 2 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask2 : Nat := sunMask% [
  "bbfffbg18/bfbffbg28/bbffbffbg13/bffbg26/7f7g11/37fffbbffffff7g21/bb77ffbf7ff7fb77fffff",
  "ff7f3fff7f37g28/7ffffff7g10/bfffffb3g26/bffbg16/bfffffbbg25/55f7ffddffffffff57dfdddf7f",
  "ff77f7d5f7g18/dfdfdf57fd5g13/5df55g19/5ff7dg217/bff7fbbfffff7ff7f7bffffb3fffb3g18/bfff",
  "bbg11/bffffff7ff7ff7ff7bg19/7ff7ff1ff1fbbfff3b5ff5ffdf9ffbffffffdfddg14/bfb7ff9fff7bg1",
  "4/d3fbfff1g24/7fddffff9fffdbdfffdfffffff9ffb9bg18/bbfbbb999fdbdbbbdbffffff9fdbg42/bfff",
  "fffffbbbffffbfbg20/bbbbfffffbg157/1ff5ffbfff33fff777ffffff5ffd7f5ff7f7g18/9fffbbdfbdfb",
  "ffffff1fd5fbfff7bbg21/d7f7fffff9fff733ffff39f9ffb3fffb35ffff7g16/77ffffffdfbf7ffffffff",
  "7dfff71ff3bg18/5fdf7g109/5ff5ffbfff333ff73ffffffbffffff7ff7f7g15/33b9fdff37ff1f3g12/7f",
  "ff3bg18/5ff57f33ffff9fff53ffffff9f99dbdffdff55dfd7g12/bfbbf3d5fff7g14/dbfb57fd5g19/5fd",
  "f5f31ffffddff3f3fff3fffffff7fffff77g17/bffbff19f1ffbbfdfffffff1fffff51ff3g19/5fdf5fbff",
  "bffbffff33fffffbfbbfb3ffbf3g21/7f7bfbff37ff3f3ffffff3ff3ff7ff3fbg24/37f3ffffffbbffffff",
  "bffbfbfffffff7g22/bfff3bfffffbffffff7ff7ff7ff33g19/7ff77fffffffbbfff7bfffffbbbbffbfbg2",
  "8/7fff7f3f3g17/7g26/55ffff99ff9f1g11/1fb99g22/3bg19/1ff9ff51f9dg19/dfdddfffffffdfffdfd",
  "fff9fffffffffb9dg25/9fbf9g43/dffdg110/bg11/bfff9fffffffbfffbfffffdg23/9g13/bfdfffffff9",
  "g21/dfdf51f1fbffffbfdffddfdfdddffffffffdd5dg19/d19f9fdbf9ffffffff57d1fbfff7dg140/dffdf",
  "1ff157ffffff1fb9f7g24/9fbfbf5fbf5fffffff37g28/7ff77f19f3fbfffff71ffb9ffbbbdfffffff55f7",
  "d7g19/7fff7g42/7ff7g12/5ffffff7ffffdffffd57fffddg17/77fffffff7fdf7fffffffffdg29/dffdbf",
  "fffdfff9fffffffdb9fffdfbf9fdddg17/bffffbdf9fdbbfdg43/"]

/-- Packed bitset 3 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask3 : Nat := sunMask% [
  "g24/bffffbg32/bg16/bffbg41/7g11/7g23/77fffffff7g11/7fffff7g31/7g23/bbg52/bbg25/ddffffd",
  "dffffffff57ffffff7fff77ffd5f7g25/7fdg14/5fffdg23/dg220/7g11/7f7g11/3g23/bg21/7fffff7g2",
  "3/7ff3ff7ffffff3f5ff5ffdg11/dffdg14/bff7g23/3fffff7g26/ddffffdfffdfdfffdfffffffdffffbg",
  "30/dbg10/dfdg61/bg187/9ff5ffbfffbffff77fffffffdfffffdff7f7g24/dffdffffffff9ffffffff7g2",
  "3/d7fffffffbg17/bg10/7g26/bg10/7fffff3fffbg135/5ffffff3fffffbg34/b3g10/1g18/bg22/5fffb",
  "g18/ddfffffffffdfff7g14/bff3g21/bfff7fdg26/bfffffffffbfbfffbg45/bg19/bg23/dfbffbffbfff",
  "ff3g11/3ffbf7g23/7g18/bffbff7ff3fbg27/3ffffffbg61/7ff7ff7ff3bg23/7g64/3g17/7g26/dfffff",
  "9fff9fdg11/1fffdg23/bg19/1fffff55ffdg21/dfdg17/9g10/9g77/dg126/9g11/bfffffdg39/dffffff",
  "fbg21/dfffd9f9fbffffbfdffddfdfdddg37/dbf9ffffffffdfd9g147/dffdfdff9ffffffff3ff9f7g32/b",
  "g10/7g31/77f9dfbfbffffff1fffbg88/7g19/7ffffdffffddffffddg26/7g13/dg32/dg17/dfdfffffffb",
  "fdg19/bfffffffffdg47/"]

/-- Packed bitset 4 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask4 : Nat := sunMask% [
  "bbffbg19/bfbffbg28/bbffbffbfbbffbg37/dfdfffdg13/dg41/ddffdfffffffddffffddg28/77fffff77",
  "ffbffbffffffffbfb3fffff7g19/bbffbfffffffbf7f3fffffffffbbbg24/5df77fddffffffff57ffffff7",
  "fff77dffdg27/7fddffdffff77d55f5fffdg29/7fffff57dff55fdffddfdffdffdfddg17/777ffdg12/7ff",
  "dff75g28/55ffbfbbbfbffbf9ffd9bffffffdffd9bddffdg14/bfbbbffffbbfbfffbf9fffbfffdffdbf99b",
  "g24/bff7ffbffff77ff7f7ffffff3fbbf3g18/bfbffbffffffffbbfbffb7f33ff7ff7ff3fbg21/7ff1ffd3",
  "bffff37dffdffdfdfffffffffdfddg14/bfbf7g19/9ffbg28/dfffdfff7fdfff57df9f13ffffffdfbf9bg1",
  "9/7ff33f99fbbd3ff53fbbfffd7ff5fdg25/df5ffffdffffff5fffffffffdfdfffbd9ffdf5f7g13/3b337f",
  "9ffbffffffff99g35/d7g110/1ff73fbfffb7fff77fffffff5ffff75ff7f7g22/bfffb7f7ff9ff75ff7fff",
  "fffbg21/d77g217/dff5ffbffff7bff73fdg32/33fffdfbffff17ffff7g11/3g23/5fffbfffbfffffffff9",
  "5bffdddfffbbfbfddfd7g14/bff3f9fffbfffffff39ff3ffdb5ff7fddg21/df5g109/bffbffbffff73ff3f",
  "fffffff3fbbf3g23/7fffffbfffffffff7f73ffbff7ff3fbg28/3fffffbg47/bffffffbf7fffb7ff77f77f",
  "fbg23/7ffffffffbfff7g14/bbff7ff7f7g13/7f7f7fffffff3f3fffbbbfffffffffbf3g30/bfbbff97fff",
  "fffffdfdfbfb9dg22/3b7fffffffbb9fff7b3f73ff9df77fdg22/d5dg15/9f9fdfffdfffb9ffdfddg24/bf",
  "dbb9g40/ddg114/bfffff9fffbf9fffffffffbf9fffffdg15/bfbfffffbfffbfdfffbfffffdf9fffffbg21",
  "/dfffbbfbfbbfffbfdfdddfffffffbffbg20/bbbbfffb9fbfdbf9fff9fffb9fd99g34/dg11/5fffffdffff",
  "fdf7fff5f7g15/7g13/7fff7f7fffdg38/b9ffdg13/1ff9f7g28/bfffffdff9fbfff7ff3g28/55f9dfbfbf",
  "fffff1fbf7g50/5f7f7g33/77g11/57fff7f7ffffdffffd57fff5dg14/7ff7ffdfffff7fff7f5f7f7fff55",
  "g28/dff7fff3fffff5fff9f37ffdfff3fff177fdfd7g14/bff7ffffff7fffdfff9ff73fff3g29/7f"]

/-- Packed bitset 5 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask5 : Nat := sunMask% [
  "bfffbg53/bbffbffffffffbg43/dg13/dg41/dg11/ddffffdg30/7fffff77g16/b7fffff7g23/bfffffffb",
  "fffbg52/5g11/7g32/7fddfffffffffdd5fffffdg29/7fffff57fffd5ffffddg29/77g18/dfffdg29/7g16",
  "/ddg10/ddg46/dg49/7ffffffffbff7g32/bbfbfffff37g35/bffd3bfffffffffdffffdfffffffffdfddg1",
  "4/bfbf7g22/bg36/7fffff77ffff77ffffffffbfbg23/33fbbffff7ff73fbffffffff7g34/dffffff5ffff",
  "fffffdfdfffbd9ffdfdf7g19/9ffbg157/9fff3fffffb7g17/7dffff7g22/bfffbff7ffffffdg254/dffff",
  "fff7ffffbg35/3fffffbffff97g16/bg41/ddfffffdffffffffddg22/dg11/7ffffffff7ff7fddg23/7g13",
  "5/bff7g29/bg11/77fffff7ffbfbg28/3fffffbg47/bffffffbf7ffff7fff7f77g26/7g120/7ffffffffdf",
  "dffffbg23/bf7fffffffbfbfff7fff73ffbdf77g50/dffffdffdfddg24/bg314/bbbfffbbg166/9ffdg18/",
  "7g34/dg11/7g31/9ffffbg10/7g54/7g46/77fffff7fffffffffd77fffdg18/7ffdfffff7fff7f5fff7fff",
  "d7g35/7fffffffffbff7ffdfffffff1f7ffff7g14/bff7ffffff7fffdffffff73fff3g29/7f"]

/-- Packed bitset 6 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask6 : Nat := sunMask% [
  "bbg22/bffffbg32/bg156/7g13/bg10/bbg81/7g12/5g11/7ffffdg27/7fddfffffffffdfdfffffdg35/7f",
  "fff57ffffdg10/ddg17/777g22/7g28/77ffbfbfbfbffbffffd9bffffffdfff9bg19/bfbbbfffffffbg13/",
  "dffdbf9g29/7g11/7f7g11/3g23/bg21/7fffff7fbg21/7ff3fffffffff3ffffdffdfdg27/bfbg24/bg32/",
  "dfffffdfff5fffff57g11/bg22/33ffffffdbffdfffffffdfff5g41/7g17/bffff7f7g15/77g52/7g110/b",
  "fffffbfffbffff77g16/7f7g26/b7g40/d7g221/5g11/7bg34/b3g10/1g17/3g23/5g17/9ffffddfffffff",
  "ffdfff7g14/bff3g21/bfffffdg22/dg111/bffbffffffff7ff3ffffffff3ffbf7g23/7g18/bffbff7ff3f",
  "bg34/bg61/7ff77f7fffbg23/7g28/bff7ffff7g17/7fffffffffbg50/bfff9fffffffffdfdfbg27/bg19/",
  "3fffdf77g24/dfdg17/9g10/9g32/dff9g40/ddg126/bg11/bg53/bg25/bbfbfbbffffffffdg32/bbbbfff",
  "fffffdbf9g159/dffdg13/3ff9f7g34/dg11/7g28/ddf9dfbfbffffff7fff7g88/77g18/7fffffffffdg24",
  "/7ffffffff7g13/d7g41/dfffffffffdfffbfff9g21/bg13/dfffffffbfffbg31/"]

/-- Packed bitset 7 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask7 : Nat := sunMask% [
  "bg67/bg46/dg55/dg11/ddfffffdg28/7g10/bg13/b3g41/3g39/7fffdffffffff5g11/7ffffdg33/dffff",
  "ffd55fffffdg35/7ffff77ffffdfffffdg24/7g23/7g32/bfbfbfbffbfffff9g11/9bffffdg14/bfbbbfff",
  "ffffbfffffbfffbfffdfffbffbg40/7f7g11/3g20/bffbg14/bff3g11/bg24/bffdffffffbffffdffffdg2",
  "7/bfbg21/9ffbg32/dfffffdfff5fffbf13g11/bg19/7ff3bffffffdffffffbbfffdfff5fdg39/7g17/bff",
  "ff7f7g31/bg158/bg22/7f7g26/b7g263/5g12/bg35/7g10/1g59/dffffdg46/7dg265/bg56/7ffff7ff77",
  "f77ffbg52/bff7ffff7g27/bffffbbg58/dfdg44/7ffff7fffdf77g42/dfdg10/9ffdfddg26/dbf9g166/b",
  "g35/bg17/bg66/bg20/bbbbffffffffdbfbg47/dg17/dfffffdfffff5g17/7g19/7fffdg38/b9ffdg16/df",
  "7g46/3g31/9dfffbffffffffbf7g54/7g51/7f7fffffffffdfffff7g15/7ff7ffffffff7fffff5fff7fff5",
  "7g59/bg39/bfffbfffbg31/"]

/-- Packed bitset 8 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask8 : Nat := sunMask% [
  "888f88g12/8cffc88c8ff88b9f88ffff88888fcf8c8f98999f99cccfccf99ffdcecfcc888f88afafaa88af",
  "cc99dfffffffffafa600ffffffafec88ffacfabfe604af3f00fff401afa440af2400ff3f11ff6464ff35f9",
  "ef6444ff2500af26eaafaf88afeff8af6440800150ffffff8043588e89d8828110821f1ff4f110c4ddf4c2",
  "0f10911991c445dcf911f1f45d54800190a223baa223b28041f0844154g12/804003fc88ca98c88ac21f02",
  "fff002808042c00042d55d57c4f447f999fbcc4446c44546a6222ad061828040f2844046g108/cf000ffff",
  "fffaf400fcfcccf8f800fff1f8ffff80f8f844f8f0f0fdf5d5fcf444fff33ffcfcdcf8f81ffaf232fcf64c",
  "fbf73ff8f404g109/91b5f1ffffffc464fccca8f890a1f082fff0ffffff80e0f0c020f0ffffffe666f6f93",
  "1f1ff77f7ffffffa2f2fa88a8f8f060f0f4e1f0899888ffffffccda8cffffff88d8888a9f88f8f8888f9ad",
  "888d9889999fbdcdcccf999f9g12/abbaab89bf8888dcf88cd8d8b28200ffffffa2430faefaccaa8f14a21",
  "f40fafbaaa28250af0200f31b11e66644fb13f9f75755a20300a3222ba2f2c0a242f0a7525080f02ffffff",
  "f80f00faefaefffffff93ff1ff0f0ff80f04f80f00f91f91fc4f44ff9f1ffe4f45f80f10fffffff82f08fc",
  "0f0ff85f44fa2f622ffffffa2ff22ffffffa2f622a2ff22f2f623e6f666a2ff22ffffffe6f6f7fffffff6f",
  "66ff6f722a2f62af2f6a2e2f6ffe6f66680ffb0ffffffa0e4f08cacc980a480823fc0ffffff84a4c182248",
  "89f3f91fffffff935f1c464c4fffffff337bb8034888a65f08464c08f800fffffffa0f0088c88c8809048d",
  "33f19f1f5fb888048800008ffffffc444fcf911f9ff544f80ff0ef2222a8021888040f8dcf268g12/d0480",
  "8cce8c8fffffff75f11f0f800c0c8f0c04848d1f951e44cc4f9f9f1c45c44c04f20e26b2bc46cc4c048f0c",
  "44c4fc46fccffffff8f6ff8afafea8cef0f9f3f00ffffff80af61802f00d57f55c46f44fb7ff3d57f55ec6",
  "f44a22f2a802f8084eg10/8f01cfffffff94410fefffaff91f9fa1f10f8f010f88470fffffff93911fe677",
  "6f911f1fd5555f90310faaf3afa22b2fffffffe6051ff9042fffffff04042ff88caf2b2e2fa9fcaf0f04ff",
  "481f2f000f2f11953f44f46f957f3f4c45ff00342f2326af02ac6f042f2f4404fa4c8f0ffffffa4c8f4acc",
  "cc8a0c800a27ff2f0f848e6cdc4e26a22ff5913e44c44f95bf5e4cc44a0f900a26e2aaf7880b148f0f4484",
  "0cff44fffffffcfc4449f99d98f8000fffffffff2228f80518f81109f991fcfe544fff1f9ffffffff8180f",
  "fffffafa0908fc8f89fd15193f9f1ffffff8248f0ffffff939ff1a2bffaf2f8f28699f0820af09b19f1cf4",
  "cf4fb59ffc64cfc820df1a26aff8228f48648f086caf0a115ffffffff81d9ff9f9fff8f8g10/df1ffc581f",
  "f8181ff9f1dffd555ffffffffe545ff81fdfffffffffd65ff854fff8541ffcf4c44fffffff04f008c8ff88",
  "08000821f00f0ff00808fff801004911911d55575fd57f7e444fc9041f0f3333ff020808048f0f67666c08",
  "f28ffffffc4cf08cd8fc9eaaf2ac2ff18f0ff08e2ef6ac4cf4cd19f19c4cf4cf99ff9f5df5dc09f88f3fff",
  "bc4fffce2effac4cf4g111/0024ffffffffdaacff99fdffdf24ff1f24fff8acff88ecff88acff1935ff466",
  "4ff11f5ff54e4ff0325ff6a3fff20fcffc0f4ff4064g108/8ff000ffffffc644448e8cc8ffffff931f31f2",
  "f008e2a662c644449319f1c64444fb99fbc64c4fc24500bf3f3b826f8082c2f0864050g13/8f022fc88cff",
  "29000ff1f40fffffff191d1f80040f99999fcccfcfd11fffc4446f00100f2222af8a888f040fff44041800",
  "f00ffffffa05f008c9fc8808ff09f1ff1f0ff0f80af5fe6ff66b33f33c4ff44fffff3c44f4484ff00a22f2",
  "a803f90904ff0844f6f"]

/-- Packed bitset 9 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask9 : Nat := sunMask% [
  "888f88g12/8cffc8888ff88a9f88ffff88888fcf888f98999f99cccfccf99ff9cccfcc888f88afafaa88af",
  "8899dfffffffffaf2400ffffffafec88ffacd8afa400af3f00fff401afa440af2400ff3f11ef6444ff35f1",
  "ef6444ff2500af262aaf2f80afeff8af6440800110ffffff8041108c89d8808110821f1ff0f110c4c5f480",
  "0f10911911c44554f911f1f45554800110a2233aa223b28041f0844150g12/804003fc88ca88888a821f02",
  "fff002808042800002d55d57c4f447f999fbc44446c44546a2222a8021828040f2844042g108/8f000ffff",
  "fff8f400fcfcccf8f800fff1f0ffff00f8f804f8f0f0fdf5d5fcf444fff33ffcfcdcf8f01ffaf232fcf64c",
  "fbf73ff8f404g109/9131f1ffffffc464f48ca8f880a1f082fff0ffffff80a0f08020f0ffffffe666f6f93",
  "1f1ff77f7ffffffa2f2fa88a8f8f060f0f461f0889888ffffff88d888ffffff8898888a9f88f8f8888f98d",
  "88899889999f9ccdcccf999f9g12/aabaab88bf8888d8f88cd8d8a20200ffffffa2430faefac8a28f10a21",
  "f00fafb88a28250af0200f31b11e64644fb13f1f75755a20300a2222ba2f280a242f0a6525080f00ffffff",
  "f80f00faefaefffffff93ff1ff0f0ff80f04f80f00f91f91fc4f44ff9f1ffc4f45f80f10fffffff80f08f8",
  "0f0ff84f04fa2f622ffffffa2ff22ffffffa2f622a2ff22f2f623e6f666a2ff22ffffffe6f6f7fffffff6f",
  "66ff2f722a2f62af2f6a2a2f6ffe6f66680ff90ffffff8064f08cacc980a480823f80ffffff80a4c180248",
  "09f3f91fffffff935f1c464c4fffffff337bb8034808065f08464c08f000fffffff80f0088c88c88080089",
  "31f19f1f1f9808048800008ffffffc444fcf911f9ff544f80ff08f2222a8021888040f884f048g12/c0480",
  "0ccc8c8fffffff35f11f0f800c0c8f0c04800d1f911c44c44f9f9f1c45c44c04f00e26b2bc46cc4c048f0c",
  "4484fc46f44ffffff8f6ff0afafea80af0f8f3f00ffffff80af41802f00d57f55c46f44fb3ff3d57f55c46",
  "f44a22f2a802f80806g10/8f010fffffff84010fefffaff91f1fa1f10f8f010f88050fffffff91911fe677",
  "6f911f1fd5555f80110fa2f3afa22b2fffffffc4051ff0042fffffff04042ff88caf2a262fa9fcaf0f04ff",
  "081f2f000f2f11953f44f46f911f3f4445ff00142f2326af020c2f040f2f4404fa048f0ffffffa048f0acc",
  "8c8a0c800a27ff2f0f800e4cd44a26a22ff5911e44c44f959f1e44c44a0f900a26a2aaf7880a048f0f4484",
  "0cff44fffffffcfc4449f99d98f8000fffffffff2228f80518f81109f991fcfc544fff1f1ffffffff8100f",
  "fffff8fa0908fc8f89fd15193f9f1ffffff8248f0ffffff939ff1a23ff2f2f8f08289f08208f09319f1cf4",
  "cf4fb19ffc64cf48209f1a22aff8228f08248f08648f08101ffffffff8141ff9f9fff8f8g10/1f1ff8181f",
  "f8101ff9f19ffd555ffffffffc545ff81f1fffffffff565ff814fff8541ffcf4444fffffff04f008c8ff88",
  "08000821f00f0ff00808fff801000911911d55555fd55f5c444f48001f0f3333ff020808040f0f67666c08",
  "f08ffffffc0cf08cc8fc9e2af2ac2ff18f0ff08e2af6ac4cf4cd19f19c4cf4cf99ff9d5df5dc09f08f3bff",
  "bc4fffce2effac4cf4g111/0024ffffffffc8acff99fdff8f24ff1f24fff8acff88ecff88acff1935ff446",
  "4ff11f5ff5464ff0125ff223fff20f4ff40f4ff4064g108/8ff000ffffffc644448e88c8ffffff931f11f2",
  "f000a2a262c644449319f1c64444fb99f9c6444f820100bf3f3b822f808240f0864050g13/0f000fc88cff",
  "08000ff1f00fffffff19151f00000f99999fcccfcf911fff44444f00100f2222af8a888f040fff44041800",
  "f00ffffff804f008c8fc8808ff08f1ff1f0ff0f808f5fe6ff66b33f33c4ff44fffff1c44f4480ff00a22f2",
  "a803f90804ff0844f4f"]

/-- Packed bitset 10 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask10 : Nat := sunMask% [
  "fffffeg19/effffdg11/dfffcffcffdg14/dffffdefffefefffeffffefffffeeg12/eff6g17/effffe6g14",
  "/efe6ffff66g11/6g16/77ffef7fffefefffeffffffff7fff7g11/7f7ffdfdddfffffffd7g10/d5ddg10/7",
  "fffd55ffffff5fff57dg10/77fff777fff57g454/dfdffffecfeffeg15/edecfefffdffffffffefeffeg21",
  "/efefffffffffefeffedfefffefeffffffddg13/defceffeeffffffcfdefefcddcfffffffddddg30/eefff",
  "fffcfdddef6eef6fffffff7ffdfeefeceefefffefffeeffffffe6fedefffffff77ff7feeeffff7ffff7fff",
  "fe66ff6ffffffe6ffe6e7fef6ffffdff6f6fffffffff7f7ffeefeeffffffff7g10/e6f6eff6f6eff7ffffe",
  "6fefffff7ffe6feg14/e6f6ffe7fffffff7ffe6f6f6fffffff7g11/6f6ffe6fff6ffffffe6f6feg12/eef7",
  "f7g15/7feeefefef6fff6fffefffff7feg15/7ffddg10/c6fffeffffffc7f4eff6f6eg14/df7ffc4fffeff",
  "fffff7f7fff6ffeefffdfecff5eeffe6fffffffff5ffdffefedff4f4fff7g11/cf5cff555dffffffff766f",
  "ffd7fffff74fff6fffff777ffff67eff57ffffff7g20/cfefeeg11/7ffffffefccffffefefffffffef4ff7",
  "fffdf7cffcfeff6ff6ef7fffef6ee6cf7cffcf4dcfe6g22/ecffffffffe7g19/7fff7c4fff7fffff7dffff",
  "feffff7f7g10/cg16/eg29/7fffffffdfffeffffffff7ff7ff7ff6fd7ff7fdg15/eff6ff6ffffffff6g16/",
  "7fdfffffeeef6feeffeffeffffffff6ddfef6fffff77ff7f67ffffffff7fffefff6fff6fffffff67ee6f7f",
  "fffff5fcff6eff6fffffff7ffffffeffefffffffefff6fffffff6effef66fffff7ff7ffffffff7ffff7fff",
  "ffffff6f6fffefffff7f77ff6ff6ffeg12/dff7ffdfffdfdff6eg13/dff7g14/dffffffff7g13/6fffffff",
  "ffefedfffffdff7dg14/7g11/7fffffefffefffffff6dffefefeg16/7g10/66ffff77efff76efef7ffffff",
  "cffeeg17/dg23/c5e5g10/7fffd575fffffffff7g18/67ffc57g11/7g16/ccffff5e4eff7ffeefffffff5d",
  "ffff454dff77ffff7fdfffdf7fff464fff66ffff7f7fff766eef77cfeff77eeg218/66f6g14/dg14/6ffff",
  "ffffccfeffccfffffff7ffffffff75f7fffcfeff6g11/6ffefffcf6ff47eeg121/7f7dffececefffffff7f",
  "ff7ffffffe6e6eef6cfeff7fff7f7f7f7ffffffff6efff667feff7ffff66fe6e7fef6ff67feg15/7ffffee",
  "eff6f4g15/5d5dffe66fffffffffdccfefd75fffc74fefffffff676fefeeeeefd7cffff45cg14/dffffccd",
  "fffddffffdg11/cceffffeg10/ccg10/ecefffeeffffeeffffefffffddffffefefff"]

/-- Packed bitset 11 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask11 : Nat := sunMask% [
  "g108/eg49/6g35/7g51/dg13/dg15/dfdg503/eg16/dg16/efeg58/dg14/efeeg10/dfdg16/ddg39/efdg2",
  "9/eg53/6g273/c6g10/dfffffffffeg19/d5g11/7g35/5ffdffffffff6fffff7g11/dffdfff5fdffffffff",
  "f6g16/6fffff77fffff7g59/dg15/efefffffffffdg31/dfffeeg22/efffffffffeg25/cdg10/dg12/7g65",
  "/dg12/7g16/dg18/7g11/6g65/7g29/7g11/7ffffeg29/eg18/7fffff7g47/7g15/dg11/dg35/dg60/7g17",
  "/eg53/77g17/eg59/7fffdd7g10/7g18/7g341/7g41/dfffffcg29/6g11/7g11/cg124/7ffdg14/7g18/cf",
  "eg26/6ffffff7fffff7g40/7g24/7g11/eg10/e7g11/7g17/7g111/"]

/-- Packed bitset 12 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask12 : Nat := sunMask% [
  "g108/eg20/efffffeg14/efeeffff6eg11/6g20/ef7fffefeg16/7g16/dfffdfffffffd7g10/dfdg11/7ff",
  "fd75g11/7g11/77fff777g459/dfdffffecfeg18/edecfefffdg35/efeg14/effefffffeffffffdg15/efc",
  "effeeffffffcfdefefdfdeffffffffdddg30/eeffffffefddfeg19/eg23/efffeffffffff7g16/7fffff67",
  "g10/efffeg15/7g11/7g35/6efffffffeffeg26/eef6g11/7g128/dg11/c6fffeffffffdffdg26/c4fffef",
  "ffffff7ffffffffeeg14/e6fffffffff5fffffefefff4fcfff7g13/deffd7dfffffffff76eg10/7dfff6ff",
  "fff777ffff67eg10/7g20/cfefeg19/efccg14/efefffffffffcffcffffffffefffffefeeefffffffffddf",
  "fe6g23/cffffffffe7g23/7e5g10/dg12/7g27/eg29/7fffffffdfffeffffffff7ff7g32/6ff6ffffffff6",
  "g28/7g35/77g16/7g11/77g11/7ffff6fffefffffff7fffffffffefffffffefff6fffffffefffeg11/7g23",
  "/ef6fffeg17/eg12/dg11/dg17/dg17/dg22/eg11/efffffffff7g15/7g11/7fffffeg12/dffffffeg27/6",
  "7ffff77effff6g11/cg45/cg13/7fffd775g28/67g34/effffdecg15/ddffffd7cfffffffff7fdffffffff",
  "f46cfff67ffff7f7fff766g10/77g220/66feg29/6ffffffffcffeffecfffffff7g15/cfeff7g11/7g11/d",
  "g124/7f7dg26/eeeeeffefeffffff7f7f7f7g13/6f7feff7ffff6ffe6ffffffffeffeg50/6eg10/eefefff",
  "fffff7efffffffff6fefefeeeeeffffffff7g111/"]

/-- Packed bitset 13 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask13 : Nat := sunMask% [
  "g158/6g39/efffffeg41/dg25/7fffdd5g11/7g478/dg46/efeg158/7g12/efffffeg37/efffff7fffffff",
  "ffef6ff7ffffffeg252/dg10/ceg20/eg19/ddg47/dg11/eg24/5g11/6fffff7g29/7g29/efeg29/efffff",
  "ffefeg17/efffffffffeg13/dffffeg22/eg10/7g23/7ccfff7g30/cg67/7ff7fffffffdfffffdg30/6g65",
  "/7g41/7fffffeg17/eg10/efff7g14/6g32/7feg18/6g15/dfffffffffdg60/7g55/eg48/7g23/eg21/dg4",
  "1/dd7g33/cf7g335/7ff7g29/7g23/7ffffffff7ff7ffffffff6g23/5g127/dg33/cfeg21/6ffffe6g10/e",
  "ffffefffffffeg23/efeg27/6g10/dfffffdfffffc7g141/"]

/-- Packed bitset 14 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask14 : Nat := sunMask% [
  "g111/6g17/efffff6g14/eff6ffffeeg11/7g20/efffffefeg33/dfffdfffffffdg25/7fffdf5ffffff7ff",
  "ff7g12/7ffff77g488/effefffffdffffffffefeffeg21/efeg17/eg113/7g12/efffffeg36/eefffff7ff",
  "fffffffeeg10/eeg31/7fffefeeg22/7fffff7eg20/efeg14/eef6g15/efefeg19/ef6ffeefff6ffffffef",
  "fefeg12/eeg21/efffffffefffeg11/eg15/7ffddg10/cefffeffffffeff6effff6eg14/dffffeefffefff",
  "ffffff7ffffffeeffffffefffeeffeg22/cfcg18/effdfdg10/6effff7g23/6g37/eeg11/7ffffffeffeg2",
  "5/7fffcfefffffeffffffef6eeeffffffcf4fcffeg23/cfffffffff7g23/7fcg51/eg41/effffffff7ff7f",
  "ffffefdg21/eff6ffeffffffff6g59/7ff7ff7g20/effffffff7ffeffffffff5fdffffff6g25/efff6g11/",
  "eg35/efefffeg17/eg45/7g37/efffffffffefeg43/eg36/7g10/efffffffeffff7eg10/eg21/dg41/df75",
  "g28/67g33/ceffffdf5ffffffeg14/d54g11/dfffdf7fffc6cfffefffffff7ffff66eeffffffff7feeg218",
  "/77f7g29/7fffffffffefeffccfffffff7fffffffff7f7fffcg16/7g11/5g130/efeceg18/eff6eeffcfeg",
  "21/6efffefffefffffffeffeeg11/eg20/eeeffffcg34/ccfefd7ffffc7cg11/efeg36/ceffffddffffdg1",
  "1/eg17/ccg10/eeefffeeffffeeg16/efefff"]

/-- Packed bitset 15 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask15 : Nat := sunMask% [
  "g18/9dffdb9dfffb9bffbfffffff9fffdf9dffbfbbffbbg12/dfdfff999f9bbfbfbbg21/7g12/bbg10/7g1",
  "0/777bff7ffbfbfbfffbf33fffff7fffffffff7ffffb7b3bfbfffbffffbg12/97fffbffffff93ff5b9ffbd",
  "ff7fb1b93ff9ff7f77fdg11/b3ffbfd7f7fffffffff7dfff93f39bf3f3bbb3f3bbg25/df313fffffffffbb",
  "bf7ff93fffd77fff353f5f17ff7ff7ff5f5f7g13/5d55ffff33bfff3b3g10/5g325/bbbffbffffffddfdff",
  "dff9fbffffff9ffffbffffff9ffbfbdbb9g35/bfbbbbbfbfffffffffdffdb9ffbffffffdfff9fffffffdbf",
  "fbbdbff9bfdffffdffffbddfffffbbffbddg30/bfbbffffffdfdfdfbfbfffffffffb7ff1fffffdfbbff97f",
  "fffd7ffffffbfff57fffffff3bfb7fffff7fffffff7dffff3ff37ffbf3fb3fff7ffffffffdf5fb3f7fffff",
  "fffb7f33fbg12/3ffbff7f7ffbff37fb3f3bffffffff7g11/7f7fff3ff3fffffffb3f3bg11/7fb3f7fbfff",
  "ffff7ff77fffffff7ff7fb3ffb3f7ff77fff77ffbffbg20/7f7fff7f7fbfffffff3f7f3g10/7f93g10/b3f",
  "7f39dfffbffffffd7fff7ffffff9ff7f3b3f5bffffff7g12/d5f7fffffffff3f7bbbfb7bbffffffdffdfff",
  "fb1fffffffff1f13bfdf9fff1f97bf3fffbf5f5fffff37bf5f57ffffffff5f5g11/5fff3ff7ffbbfbbf3b3",
  "bbg10/7g13/dff99bdff9fbg11/3fffd7fdffff3dff97ffffbf3fffdf7g12/dfff33fffbfbfffff7ffffff",
  "dfdd5fd7g16/bffffbddffff9ffff3g12/91bffff7fff7f5g10/d5fffffdfff7f3bffbg19/bg11/bff9bg1",
  "3/bffb3fdff77ffff73fffffffbbf33g19/99f1ffbbf3bffbfb3g10/7fff91fffffffff3f153fffddbf3fb",
  "f3fbffdbf7f57ffff3f3f3fffff3bf73f7fff7fffffff7d5fff39353f3b37bf3fbf7ffffffffdf5ff7fffb",
  "fffffff7g14/7ff3fffbffff7g17/3bg22/3bf3ff3bffffbbg10/7g17/7fbffbfbbffbbbfffffffff7f7bf",
  "f373g15/7f7g15/7f7g24/93g10/93g10/97ffffb3fffff7fdff9ffbffb3fbffbbbbg14/d7ddff939dffbf",
  "fbfff7g10/dfdfffb3b5ffffffff93f9ffffffffbg14/5ffdg17/d7f5g14/93fdg11/7ffffffffdffdffff",
  "ddfffffffff1ff3ffdfffff9f91fffffbff5ff7ffffffff1b1bffffffff5f5fffffffff5d5fff1d9fff3bf",
  "3ff3b3bg11/7g433/9ff1fbffffffd7ff57fffddbffffff93ffb3fff57ffff777d7ff7fb3bbf7fffdfffff",
  "fffdffdffd7f5fffffffff3ffb3g10/7g14/dfbf3fffbfffff91fffffd3fffffffffbdbfff9ffffbbbbfdf",
  "dfffffffffdfdfffffffff7fbfbffbbbbfffffffffd5fbbdfffffffffb9ffff9fffff99ffff9ffffffdfff",
  "fdg11/bbbfffddg11/ddfffddffffbbg22/"]

/-- Packed bitset 16 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask16 : Nat := sunMask% [
  "g18/dfffdfddffffdg17/ddg22/dg38/7g71/7g32/dg12/7ffffdfffdfffffffd7g23/7ffffdg24/7f7fff",
  "7f7g458/ddfdffdffdffffffffdg17/dffdg56/dfdfffffffffdg11/dfffffdg17/ddg10/ddg59/7ffffff",
  "ffdg32/7fff7g13/7fffff7fff7fffffff7fff7g15/7g47/7g23/7g17/7g135/7ffffdg11/d7g41/5g11/7",
  "g16/dffdfffff5fffffffff5g11/5fdfff7g17/5fdfffffffff7f7g11/7fff7g13/7g26/dfffdfdg16/7g2",
  "9/7g17/7g11/7ffffffdfddffdg23/ddfffffffff7g19/7fff7f5g10/dg10/7f7g57/7g23/7g35/7g14/dg",
  "10/7fff7fffffff7fff7g19/7g11/7fff7g13/7fff7fffffff7g12/dg16/7g71/7g105/7g24/dg11/d7g10",
  "/dg54/7g11/7g10/dfdffffff5g11/dg44/d7f5g29/7g11/dg27/dfdg21/5f5fffffffff7f5fffffffff5f",
  "5fff7fffff7fffff7f7g449/5fffffffff7ffd7fffddg32/7fff7g31/7fff7g29/7fffffffffdg33/dfdg1",
  "1/dfffffffff7g19/ddfffdg10/dffffdfffffddffffdg29/ddg11/dg34/"]

/-- Packed bitset 17 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask17 : Nat := sunMask% [
  "g18/bfffdfbffffbbbffbg13/bg29/bfffbfbfbfbbg21/7g13/bg30/bfbg14/7fffffffff7fffffffbbfbf",
  "ffbffffbg25/bff7ffffbdffffb1ff3ff9g38/7fffffffbbff3f3bfffffbg29/33fffffffffbbbf7fff7g2",
  "5/7fdg25/bfffff7g10/5g325/bbg16/dff9ffffffffbg17/dbf9g35/bg20/db9ffbg18/dffffbg18/ddg4",
  "2/bfbg15/bg13/7g11/bffffff7g29/7fffffff7fffff3ff37ffbf3ffffff7g120/bg15/77g10/7fbfffb7",
  "g39/7fffff7fbg11/3g10/7g13/bbfff79ffffbffffffd7fff7g12/bbg23/5g11/3fffbbfbffbg135/bbbf",
  "ffbfbg11/7g15/97g10/df7g16/3ffffbfffffff7g10/7g19/bffffbdg10/7g12/91bg10/7g10/d5ffffff",
  "fff7fbbffbg19/bg11/bffbg14/bffb7g43/bff3ffbbf3fffbfb7g14/bbfffffffffbfffffffffbfffbf7g",
  "19/7g15/7fffffff7f7fff3f3f3f3b3fbfffff7g40/7ffbg53/3ff3fffffbbg10/7g19/bffbffbffbfbg51",
  "/7f7g24/dg11/bbg10/9fffffbbg16/b3g22/dffffff3ffffbg19/dffffff7ffffffffbbfbg44/d7f5g14/",
  "b3g31/dg23/b1fffffbg14/3f3bffffffff7f5fffffffff5f5fff7fffff3ff3fffffbg11/7g436/1fbg10/",
  "77fffddffffffff7fff7g59/7g10/7g18/7fffffffffd5fffffdg28/dg11/dg30/5fbbdfffffffffbbffff",
  "9fffff9fffff9g29/dg12/dg34/"]

/-- Packed bitset 18 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask18 : Nat := sunMask% [
  "g111/7g35/7fffff7g19/7g14/bfffbfbfffbffffbg25/bff7fffffdg11/9ffff77g14/bg23/bfbbffff7f",
  "ffbf3bg29/77g34/7fffff7ffffff7g22/7g17/5g326/bfffbg24/bg11/bffbfbfbf9g35/bfbg138/bg16/",
  "7g12/bg13/bff7g26/bfffbbg17/bg10/bff33g17/bffff7ffbff37ffff7g23/7fffbffbfffffffbbfbbg3",
  "0/7g10/7fbffff3fffff7ffff7ffbffbg30/bfffffffbfffbg10/7g16/7f7ddg10/dg11/bffffbfff5bg34",
  "/7bbbff7bbg14/b3fffffffffbff3ffdfdfff9fdg11/5fffff3fffdf5fffffffffdf5g15/bg12/b3g12/7g",
  "19/dg16/3fffdfffffff3fff97g49/dfdf5g26/dfffffffff3g23/7fdg23/bbffbg19/bg11/bfffbg17/7g",
  "10/73fffffffbbg28/bbf3bffbfbg15/bbg11/b7g17/dffffd7ffffbg10/bf7g16/dfffffbg22/df5g29/7",
  "g11/7g44/bff3fffffbg11/7g40/7f7bff377g90/bg11/bffbfffffbg26/bfbfffbffbg14/dfdffffbb7ff",
  "ffffffbffbg23/7g20/dff5g63/dfffffdfd7fffffbfffff7ffffffff9f1bg10/dfffffffffdf5fffbfbff",
  "fbff3ffbb7bg11/7g449/77fffddfffffffbfffbbfffffffff777ffff7ffbfbf7fffdg11/dg30/7g16/bg1",
  "1/dffffffd3g21/bbbfffdfffffffffdg13/bfbg19/bg11/bffffdffffffdffff9g23/bbffffddg11/dg34",
  "/"]

/-- Packed bitset 19 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask19 : Nat := sunMask% [
  "g18/dfffdffdfffbbbffbg43/99ffdfffffbbg46/7g36/7g18/bfbfffbffffbg13/7g20/dfffff9bf3ff9g",
  "38/7fffffbff9bf3ffbbffffbbg43/7ffd7g25/5fff7g16/dfffff7ffffff7g10/7g355/bg56/bffbg160/",
  "7g37/7g12/bfffbffff7g150/b3ffb7g37/7f7fffffffbg11/3g10/7fdg17/dg11/dg58/bbffffbg141/dg",
  "13/7g51/bfbg16/7ff7g23/dffffdffff7g25/5g10/dg12/bbffbg49/bffb7g49/bbf3fffbfb7g14/d7g21",
  "/3g47/7fdfffbfbfff7g50/7g56/3ff3bffffbbg10/7g29/bg34/7f7g43/7g28/b7g46/dfffffbg24/7f7g",
  "56/d7f5g15/bfdg29/dg21/dff7fffffbg26/5fdfffffffff5f5fff9f9fff3bf3fffbfbg11/7g433/dffdg",
  "26/dg50/dg24/7g29/5fffffd7g27/dfffffffffdg11/7g24/dg15/dffffffdffff9g29/ddg11/dfffffdg",
  "28/"]

/-- Packed bitset 20 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask20 : Nat := sunMask% [
  "g111/677g15/effffffffbffffbffffffaff673g15/777ffffffefffffffbfffffbffbafefbfaffffbbfff",
  "f3g15/37bdfffddffffffdfff3g15/dfbfff7fb3df7fddfff7ffff7fffdfd99ffff7ffff73bg29/77g16/6",
  "6g10/eeffcfeg11/67ffdfffffefffffdfefffff6eff7fffff4ff6ffdfe6g543/3f3ffffffbff3g14/bfff",
  "f3ffffffbff3f3g20/77ffffffffbg11/bg10/bff7ff3fffbbfffffffbff33ffffeeg11/3fffffffeffaef",
  "ffffefbffb3ffff7g11/effffffafffffffaff6bfeff3ffbffffffffefeffffffbffff3g12/affff2fffff",
  "feffe66ffffefffffffeg22/efffffffff7efefffffffffe6g15/7f7ffffdfffffffdffff7ffffffaff6e3",
  "fffcag19/effeg11/7bfdff5affff7faefffe6ffabag11/39g12/dfff3fffffffeffafag12/cf6dffff7g2",
  "3/2bbfdf7ff9dffffag20/effcg10/3bffffffeffaf3ffcaeg18/5fffefecfcffcffffffef6eefcf4af4cf",
  "4fcfff6g32/1g14/efffff7ff7cf6ff5g12/efeffdeffffbffffffdg14/6fefffffffff5f9g27/67afffff",
  "fff7ff3ff777efffffdg20/26bfffffffff6ffffff66g10/5dfffffceg10/eefffffffff7f7ffdfffff7f7",
  "7ff7f4fff77fffffeffffffceffffffff7fcfffdffeff5fcfffeg14/7ffeffeg11/6g11/6ffefbg15/7g14",
  "/effffbeff7fbfffffffff6ff6g18/dffdddg18/bff373ffffbfbfff3ffffffefffffdg10/ddffffffbff0",
  "ff9ff8ff9fffd3fffbfbg11/dg17/ag11/bfffbg11/dfcff7g11/ag11/39fffffdf9ffeffeff3g15/dg31/",
  "c9ffffffffdf7dg10/eg17/6dffcf4fffff4fffffff6eg14/effeg10/2g16/abg11/7dffd7ffff6effffcb",
  "fffff33fff26afff5efeff7feeffafafffffffdfff9fdfffdg19/efffffffefefffffbfcg19/9f8g13/efe",
  "fffdfdfdg112/7f7g15/dg12/67fffffffffeg12/77ffffffffd7f7fffefeffcfefffffffff77ffffccfef",
  "f5ff7g120/dfff5defeeeeg11/dffffffeff66effcfefffffffdff75fffdfffef6effffcfdeg12/cfcefcc",
  "fdfdeg15/b3fffefeg11/6g21/bbffffedffffdfffff7effff999ffffa3fffffffff4cg20/bfffffcg11/9",
  "g11/eg11/bfbfffcg11/efefffefffffefffffdfffff9fffffafefff"]

/-- Packed bitset 21 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask21 : Nat := sunMask% [
  "g111/6f7g15/eg41/7g26/efffffeg10/7g15/7ffdfffdfffffffdg25/7fffdf7g11/7g12/7g673/7g62/7",
  "g38/7g111/eg13/7g12/eg76/7g15/7g14/dg20/eg35/7g18/efffeg14/dg12/dg29/df6g33/df7ffdg26/",
  "effdg27/eg19/dfffeffffefffffffffeffeffffdeffdfffdg36/dg23/7cffff7g30/dg14/eg52/7ff7ff7",
  "ffffffffdg21/eg64/dfffff7ff7ff7g12/eg22/dfffffffcfffeg17/eg29/eg56/7g22/ddg47/dg21/7ff",
  "ffffffdffff7g101/dg24/dg31/efffffffffdf7g11/eg21/cf7g29/eg13/eg16/eg17/7ffff6effffefff",
  "fff7fffff6ffff5effffffeg251/eg24/7fffffffff7f7fffeg17/7ffffdefffffff7g125/dg17/dg14/cg",
  "12/7g10/6effffeg15/efdeffeg25/efeg51/7eg11/eg11/eg38/dg29/dg35/dg11/"]

/-- Packed bitset 22 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask22 : Nat := sunMask% [
  "g111/7f7g57/7g43/7g15/7ffdfffddffffffdg25/7fffdffffdffffffff7fffdfdfdffff7fffff7g31/7g",
  "47/7g14/dg20/7fffff7g545/7g101/7g125/7g17/7g87/7f7g12/dg56/7fffff7g13/7g62/7dg37/dg29/",
  "dg54/dfdffdg12/dfffffdf5fffff7g32/5g20/7ff7ff7ff7g17/dg12/dg67/7fffff7g101/7fffff7g19/",
  "dg21/5fdg108/7g93/7g13/7g101/dffffffff7g15/dg41/df7dg40/7g83/dffffff7fffff7g10/7g222/7",
  "f7g29/7g23/7g20/dg12/7g10/5ff7g143/dg44/dg23/dfdg64/dg10/7g24/dg26/dg11/dg29/dg35/dg11",
  "/"]

/-- Packed bitset 23 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask23 : Nat := sunMask% [
  "g111/6f7g15/eg41/7g26/efffffeg26/7ffdfffddffffffdg25/7fffdfffddffffffff7g12/7g84/e7ffd",
  "g32/7ffffeg760/eg26/eg92/7ffffffdfffffffdg56/7ffdff7fffff7ffefffefffeg14/dg12/dg29/cf6",
  "g33/dffffdg29/dg47/7fffeg14/effefffffeg10/6g32/dg23/7cf6ff7g30/dg14/eg13/dg38/7fffff7f",
  "fffffffdg21/eg76/7fcg10/eg18/dg11/cfffeg17/eg180/7g79/dff7g57/dg41/df7g11/eg21/eg45/eg",
  "33/dffffffeg11/7fffff6fffffeffffffefffefffffffffdfffdfdfffdg37/cg35/efffffdfffdg143/eg",
  "24/7g15/eg17/7fffffeg134/efeeg38/dff7ffffdfffff6eg20/dfffffcg25/efeg51/7g24/eg38/dg29/",
  "dg29/dfffffdg11/"]

/-- Packed bitset 24 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask24 : Nat := sunMask% [
  "g171/7g59/77fffffddg10/7g21/7ffffffffdffffffff7fffffffdg41/77g16/7g30/7g35/7g688/7g64/",
  "7g25/7g105/7f7ffffdfffffffdg68/7g24/7g13/dfff7g25/df7dg32/dffffdg29/dg10/7g43/dfdg15/d",
  "ffff5g41/dg26/7ff5g17/dg12/dg26/7g40/7fffff77g59/7g40/7f7fff7g324/dfdg33/dfdg66/df7dg7",
  "8/7g310/dg12/7g23/7g173/7g18/dg24/dff7g32/dffffddfffdg64/dg10/7fffffdddg16/dg26/dg11/d",
  "g29/dg35/dg11/"]

/-- Packed bitset 25 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask25 : Nat := sunMask% [
  "g110/b733g22/7g10/73fbff77fffffffffbf3bfff7f7g11/7ffbfffbfbfffbfffbbg11/7ffff7bg16/ddf",
  "fffd9ff9f1ffff13bg10/bfff9ff9fffffdg14/df9dffbffbffbfbbfff5fdg28/dg11/57g10/77ffffffff",
  "df5ffffff7g11/7g17/7fffff7ffdf57g110/bg29/9fffffffffbfffffffbfffffdg21/bfdfffbfbg17/dg",
  "114/7f3g21/5f1bg11/bffffbfffbg11/7f7g11/7fffffffffbfbbffffbfffdfdfffff7g137/7bfbff7fff",
  "fffbg13/bg20/7bfbfffffbfffbffff7g11/7fffbbg29/1fffffffbff37g13/dff7g18/bfffffffbfffbfd",
  "ff7g38/bfff37ffff33ffff77ffffbg40/7f3g10/7fffffb3g12/dffdfffffdfbdffffdffffffbffffbg10",
  "/b9g29/bbff7bbdff7f5fffff7ffb3bg13/dffdfdfff57ddfbf3dfff5fbfff3fbg12/dff5g28/b7fbdffff",
  "ddfff7g19/dffdfdg10/15fff99g10/bfffffb59g18/dfdffffffbfbffffffdffdf5dfdf7g31/dfbff5g18",
  "/dffffdfffff5g17/dfffffbffffffdg14/73g27/bf37fffd99fff773ffffffffbd9ffff7g22/bffbffb7f",
  "7g11/7ffb37g22/7ffff9ffffffdfffff7fffffbffff9f7g45/df7ffffff3g22/73bffff7ffff7ffffff7f",
  "fffbg31/bffffbffffbbfffff7ffff77ffff7g35/77bffb77fffbbg10/7f7g27/7g17/bg25/dbfbffffffb",
  "ffbffbffffbbffdfdffddffdfdg12/9f9dfdbffbffbfbfffdffdfddfdfffffb7g35/1g11/bffdfddffdff5",
  "g14/9ffdg22/dfffffff77g24/bf9f15ffff3g10/bbg10/df7g12/bff9ffffbbffffb7b3g10/77g219/7f7",
  "g15/dfdfffff7ffff75fffdg17/d7dg17/7fffffdfffffffff7g12/77g138/9fbfbdffff1bfff77bffffff",
  "9ffbf9dff5fdg15/dg14/dffffddfff5g22/dffffff7fff9f75g15/bffffddfdfffdfdg11/7fffffffffbf",
  "bfffffffffdfffffff7ffbf37g12/dffffdfffff59fbff5g10/7g13/dffff5g11/7fffffdg11/7dffff5df",
  "ff7f"]

/-- Packed bitset 26 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask26 : Nat := sunMask% [
  "g147/77fbff7g17/7f7g14/bfffbfbfffbfffbg35/ddg10/3ffff77g24/dg14/df9dg10/bg71/7ffffff7g",
  "35/7ffff7g570/7fffff7ffffffbg13/bg21/bg11/bg16/7g34/3g10/bg36/bfffffffbfffbg43/bffff7f",
  "ffff7ffff7g91/dg11/bffffbg42/bfffbg12/7g21/dfdfffffdfffffdfff5fffff3fbg15/5g28/bffffff",
  "ffdffff7g19/dffffdg10/7g43/dg17/dffff5ffff7g36/5g29/5g17/dfffffbffffffdg52/dffff73g38/",
  "bffbffbg14/7g27/7g11/dfffff7g10/bf7g47/7g29/77g10/7ffffff7g46/bffffff7ffff77g41/7bffb7",
  "7g90/bg11/bg17/dffdg14/9f9fffbffbffbfbfffdffdg68/dff5g78/3fffff7g40/bfffffbffffbfbg11/",
  "7g463/dffffdffff7ffff77g13/dffffdg30/dg45/75g27/dfdg21/bfbfffffffffdg26/dg11/9g29/dg47",
  "/"]

/-- Packed bitset 27 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask27 : Nat := sunMask% [
  "g136/7g11/7g24/7g11/7ffffffbfbfffbfffbbg34/dfffffdbffdf9ffff77g41/9ffffffbffffbbg260/9",
  "fffffffffbg35/bfffffbfbg159/bg11/bg34/7fffffffffbg19/7g137/7fffff7ffffffbg34/7bg11/bff",
  "ff7g150/bfffb7ffff77ffff7g48/7g10/7g19/dg11/dg59/bffffbg11/7g129/dg13/7g51/bfbg16/7g31",
  "/dffff7g29/7g74/bfb7g10/77g38/bfffffbff7g11/7g32/dffffffdfffff7g12/7g47/7g29/77g10/7g5",
  "3/bg11/77g40/77bffbf7g17/7g72/bfbfffffffffbg35/dg68/7g20/dff5g17/dg58/bfbg28/dg17/9g10",
  "/bfbbg10/7g473/7ffff77g34/dg24/7g22/dg10/9ff7g27/dg13/7fffffffffbfbg17/7g18/dg11/9fbg2",
  "7/dg47/"]

/-- Packed bitset 28 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask28 : Nat := sunMask% [
  "g147/77fbff77g11/7ffff7g16/bfffbfbfffffffbg35/ddffffffffdf3ffff57g24/dg14/df9dg10/bfff",
  "fdg42/7g30/7g35/7g146/9fffffffffbg35/bfdfffbfbg375/bg47/bg63/7g28/7g35/7g38/bg10/7ffff",
  "77g90/dffffdg63/7f5g24/dffffdffffffdfbf3ffff5fffff7g14/dff5g32/dffffdg29/dg10/3g61/dff",
  "ff5g36/dfbffdg29/5g30/dg74/7g22/bg53/dffffffdfffff7g12/7g89/7ffffff7g46/bffffff7g46/7f",
  "bffbf7g15/7f7g72/bfbfffffffffbffbg14/dffdfdg12/9fdg87/dff5g76/9f3g46/bfffffbffffffbg25",
  "0/dg12/7ffffdg18/7g297/9f7g28/dg23/bg11/dg26/dg11/9fbg13/7g13/dg35/dg11/"]

/-- Packed bitset 29 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask29 : Nat := sunMask% [
  "g148/3fbfff7g37/bfbfffbfffbg35/dfffffffff9f9ffff33bg14/dg25/9fffbffbffbfbg261/9fffffff",
  "ffbg13/dg21/bfffffbfbg387/bg35/bg167/bfffffffff3fffff7g335/dg28/bfbg48/dg23/dg193/dfff",
  "fffdfffff7g10/dg91/7g43/bfffffffffbg53/7fbffbg92/bfbfffffffffbg17/dg17/bg85/ddffdff5g1",
  "7/dg58/9fbg46/bg10/bfbg574/dg10/9g23/ddfffffdg23/bfbfffffffffdg26/dg11/9fbg27/dg47/"]

/-- Packed bitset 30 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask30 : Nat := sunMask% [
  "99911f999f5fffffffdfdddf9ff193b9913ffd9113ffffffbfb3f3ffffff99b1d7ffffffddd55799ff1bf9",
  "9913bbbfbffffffffddffff5951b1d9f5f1d951357ffdf17f51bfffffff5951fffffff77f7f7ffffff15ff",
  "57ffffff55d55f15f513959d973fb73bg12/11911bffffff19911b5fdfdf13f11b11911ff1911bffffffbf",
  "f33fffffff99b9dfffffff55dd5f99ff9bf39f1bb3b73bffffff75df5fddd55f199f1f199f1357dddf13f3",
  "13139117f19913ffffff33b333ffffff11b157ffffff55d75711f113119f133bb333fffffff5df5ff19ffb",
  "f99ffff995f3ffddfff3f1fbf193fff191fbfffffff3b7f3fffffff1f1f7fffffffdf5f7fffffff199f3ff",
  "b3f3fffffff5dfff11911b3bbf3f1d991b57ddff17ff13119197f19153ffffff33bb33ffffff11b55fffff",
  "ff55d5d711f113119f1373b333ffffff75ffdg110/3f73ff9ff1f5df55757fdff33f33793f15ff1f117fff",
  "fff33f3f7g18/5ff55711f1179ff91733f3b7ffffff75ff5f119f1b5fdf5f9b9f9b57dfff13fff3159f17f",
  "19f57ffffff37ff33ffffff19ffd7ffffff55df5f1fff13119f1333bf33ffffff75df5fbfbbbf3fbf3f3ff",
  "337f7ffff33f73ff3b377fbb337ffffff77f777ffffffbff377ffffff77f77737f3377bbb3733f337fffff",
  "f77g112/31913f399f3f3b9137fffdff33f1373193b7f19137ffffff33b33fffffff31b177ffffff75d577",
  "31f1f7ffffff33b337ffffff75ff7f1191fb199fff1991f357ddff13f1f35195f7ffd5f7ffffff33bbf3ff",
  "ffff1fb1f7fffffff5dff711f3f39999f333b3f3ffffff75dg113/d55fff9f1fffb19bfffddffff99bffb1",
  "f7g14/b333ffffffffb1g17/33fff9993fff3f3ffffffffdf7f77ffff599ffff999fbd7ddffdbfbfb51f9f",
  "7g12/73bbf3fffffff7fff7ffffff55fdf75dfdf7f999fbg18/11951ff99f1f199517ffffff33f7b7b3b73",
  "7f19517g18/91b5d7g12/11f51733bf3733b737ffffff7fdf5f15911b199f1f19911357ffff13f1171f911",
  "7f19313ffffff77f777ffffff11b157ffffffd5d55751f113119f5333fbf3ffffff7ddf5f33f33bfbffbg1",
  "3/33f3337ff337f3f373ffffff33f3f3ffffffbbg10/77f77733f33333fb333ffb3bffffff7fff7fffb31f",
  "5fff5f1fbf5f5fffdf9ffb9f1fb317ffb357ffffff7ff777ffffff9ff357g15/797fffb1ffff77g13/119f",
  "1f1f9f1f199f1f57dfdf13ff1f119f1ff19f1fffffff3bbf3fffffff91bfffffffff5fdf5f11ff1f9f9f9f",
  "77ff7ffffffffddfdf37b7bf5fdfdf19919fffffff1bf19ffffffff1b19fffffff77g10/15b1dfffffffdd",
  "dddff1fdff11999f33b3bfffffff7ddfdf55d55f59df1f799113ffffff5bf11377b337f99f9bfffffff3b3",
  "33ffffff51f157ffffff75d557d1f153519f1373b333ffffff75df5g109/99999b999f9f999fdbdfdddf9f",
  "f99bbbbbbffb999fffffffbbbbbbffffff99b9dfffffffdddddfffffff99999fbbbbbbg120/51b11b7dff5",
  "f59f11357ffdf3bf1131fb3f7f1b533ffffff73b333ffffff11b557fffffff5ff57f1f1131ff99b33b33bf",
  "ffffffdffdf11b11b99bf1f19b51fffffff33f1fffffffff1b113ffffff73f333g18/55fd575df5g20/75f",
  "f5ff5d55fffdffffdd557ffdddff7f55ff5f557f5d557fffffff7f7f7fffffff5f5d7fffffff5f557f5f5d",
  "g20/5dfff99999fdf9f9f99d9bfdfdddfbbf9ff99b9dff999g10/bbbfffffff99b9dfffffffdddddf9df99",
  "g20/dffdf"]

/-- Packed bitset 31 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask31 : Nat := sunMask% [
  "99911f999f5fffffffdfdddf9ff193b9913ffd9113ffffffbfb3f3ffffff99b1d7ffffffddd55799ff1bf9",
  "9913bbbfbffffffffddffff5951b1d9f5f1d951357ffdf17f51bfffffff5951fffffff77f7f7ffffff15ff",
  "57ffffff55d55f15f513159d973fb73bg12/11911bffffff19911b5fdfdf13f11b11911ff1911bffffff3f",
  "f33fffffff99b9dfffffff55dd5f99ff9bf39f1b33b73bffffff75df5f55d55f199f1f199f1357dddf13f3",
  "13139117f19913ffffff33b333ffffff11b157ffffff55d75711f113119f133bb333fffffff5df5ff19ffb",
  "f99ffff995f3ffddfff3f1fbf193fff191fbfffffff3b7f3fffffff1f1f7fffffffdf5f7fffffff199f3ff",
  "b3f3fffffff5dfff11911b3bbf3f1d991b57ddff17ff13119197f19153ffffff33bb33ffffff11b55fffff",
  "ff55d5d711f113119f1373b333ffffff75ffdg110/3f73ff9ff1f5df55757fdff33f33713f15ff1f117fff",
  "fff33f3f7g18/5ff55711f1171ff91733f3b7ffffff75ff5f119f1b5fdf5f9b9f9b57dfff13fff3159f17f",
  "19f57ffffff37ff33ffffff19ffd7ffffff55df5f1fff13119f1333bf33ffffff75df5fbfbbbf3fbf3f3ff",
  "33777ffff33f73ff3b377fbb337ffffff77f777ffffff3ff377ffffff77f77737f3377bbb3733f337fffff",
  "f77g112/31913f399f3f3b9137fffdff33f1373193b7f19137ffffff33b33fffffff31b177ffffff75d577",
  "31f1f7ffffff33b337ffffff75ff7f1191fb199fff1991f357ddff13f1f35195f7ffd5f7ffffff33bbf3ff",
  "ffff1fb1f7fffffff5dff711f3f31999f333b3f3ffffff75dg113/d55fff9f1fffb19bfffddffff99bffb1",
  "f7g14/b333ffffffffb1g17/33fff9993fff3f3ffffffffdf7f77ffff599fff7999fb57ddffdbfbfb51f9f",
  "7g12/73bbf3fffffff7fff7ffffff55fdf75dfdf7f999fbg18/11951ff99f1f199517ffffff33f7b733b73",
  "7f19517g18/11b5d7g12/11f51733bf3733b737ffffff7fdf5f15911b199f1f19911357ffff13f1171f911",
  "7f19313ffffff77f777ffffff11b157ffffff55d55751f113119f5333fbf3ffffff7ddf5f33f33bfbffbg1",
  "3/33f3337ff337f3f373ffffff33f3f3ffffffbbg10/77f77733f33333fb333ffb3bffffff7fff7fffb31f",
  "5fff5f1fbf5f5fffdf9ffb9f1fb317ffb357ffffff7ff777ffffff1ff357g15/797fffb1ffff77g13/119f",
  "1f1f9f1f199f1f57dfdf13ff1f119f1ff19f1fffffff3bbf3fffffff11bfffffffff5fdf5f11ff1f9f9f9f",
  "77ff7ffffffffddfdf37b7bf5fdfdf19919fffffff13f19ffffffff1b19fffffff77g10/15b1dfffffffdd",
  "dddff1fdff11999f33b3bfffffff7ddfdf55d55f59df1f799113ffffff5bf11377b337f99f9bffffff73b3",
  "33ffffff51f157ffffff75d55751f153519f1373b333ffffff75df5g109/99999b999f9f999fdbdfdddf9f",
  "f99bbbbbbffb999fffffffbbbbbbffffff99b9dfffffffdddddfffffff99999fbbbbbbg120/51b11b7dff5",
  "f59f11357ffdf3bf1131fb3f7f1b533ffffff73b333ffffff11b557fffffff5ff57f1f1131ff99b33b33bf",
  "ffffffdffdf11b11b19bf1f19b51fffffff33f1fffffffff1b113ffffff73f333g18/55fd575df5g20/75f",
  "f5ff5d55fffdffffdd557ffdddff7f55ff5f557f5d557fffffff7f7f7fffffff5f5d7fffffff5f557f5f5d",
  "g20/5dfff99999fdf9f9f99d9bfdfdddfbbf9ff99b9dff999g10/bbbfffffff99b9dfffffffdddddf9df99",
  "g20/dffdf"]

/-- Packed bitset 32 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask32 : Nat := sunMask% [
  "g10/7g17/b3bbffbg13/bffff3ffffffbbbg16/bff7ffbbf33g19/dfddb3dg16/7fff5g19/77fff7ffffff",
  "37g10/75fdfff5fd53b7fff7bffffbg14/d7dg17/dfffff1bf3ff9g38/7dfffffff9bf3bf3bffbfbbg18/9",
  "9g10/dffddf7fff33f3dfd7g12/33f373ffffff33f1g14/51f1133fbf333fbfb3ffffffffdfdg109/9f9b9",
  "f3fff3fffffffdffdff5fff1g19/7fbb3fffffff3fbg11/dfff5ff9ffbfbf7g17/dg112/7bffdff3ffffff",
  "fdffdff7fff379g17/37f3g20/5ff7f7f5f17fbffb37g16/7fd99f9bdfffdg13/dffffbdddf9g25/dbg10/",
  "dddg10/bffbbffbfbfffffffffdfdg11/3g17/bff3fff7g13/7ff7g32/bbf37ffffb7g120/3ff5bf3fff3g",
  "13/7fff7f3fffb7g12/bfffbfffffffbffdffffffff7ff5f7fff7f7g10/b7g10/7f399fff1bg10/dfffff7",
  "ffff351fff7g12/33fff3ffffff1fbg10/5dff7f1fff3fbfff33fbff3ffffffffdg114/5dfffff1g10/ddg",
  "12/7g15/333fffffffff1g18/3ffffbf3g16/7f7fffff5g17/dfffff51fff7g12/73bbf3g18/55fff77dfd",
  "f7fbbbfbg18/399f9ffbff1g19/bbffb7g24/bbbg15/59ff173bff373fbfb7ffffffffdf5fbfb3ff3g17/7",
  "fffff3g18/7f7ffffffff3ffbfffffffff7f7ff77f3ff37bfff3g20/3fbfbffbg17/33fffff7g25/bg13/7",
  "f7f7f7f7f3ff3fffffbbg10/7fffffff7fff7g17/bf3ffff7g12/7ff777ffffffbff3g17/7f7g24/199fff",
  "9g11/dfffff5fffff11dg15/3bg22/5fdfff51ffffbfbg17/dfff7ff7ff5fffdg13/5fff9g31/17b1g15/3",
  "fdffffffff3fbfbfffffffffdfdf5ffddf5fff5g17/1f77ffbg14/3f33fffffff53f1ffffffff75d5ffd1f",
  "17ff3ff3fffffbg11/7g109/99999b9fff9fffffffdffddfdfff9bbbffbg13/bbbbbfffffff9bf9fffffff",
  "fddfdfffffffffbbbbfbfbfbbg120/59b19ffdffdfffffffdfffdf7fff97g31/3b5fffffffff5fff7fffff",
  "ffffbbfbfbfbg11/df1ff19b9g41/77ff7g25/ddfdg24/7g22/ddfffff5fffffd7g13/7fff7fffffff7g11",
  "/dfdf7f5fdg26/9b9fbfdfffbfffffffdg11/99g18/bfffffffff9bg10/dddfffddg28/"]

/-- Packed bitset 33 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask33 : Nat := sunMask% [
  "g29/3bbffbg44/bff7g53/7g31/7g21/7g28/7g24/3bf7ffbg38/7ffffffffbbg52/bbf3fff7g24/77fdg1",
  "4/d9f99bg22/dg328/7g14/dffdffffffffbg44/7fffff1g26/d99ffbg18/dffffbg30/dg11/dddg61/bff",
  "ffff7g180/bffdg24/7f3fffb7g27/dffffffff7ffffffff7g24/7f3g17/dg10/3d3fff7g24/dg12/5dff7",
  "f1fff3g20/dg146/7g27/5g18/3g23/7g32/3fff7g37/dfffffffdg26/399g27/bbfff7g42/79ff17g26/b",
  "bg71/7fffff3g132/7g64/7g17/7f7g24/5dg22/dg47/5fdfff51g24/dg63/dffdg44/dffdg24/1fffffbg",
  "25/d7g11/5d5ffd5g26/7g326/9b1g57/7f5g44/1ff1fbg100/7g23/dfffff5fffffdg40/df7g30/dbdg15",
  "/dg11/dbg28/dg11/dddg33/"]

/-- Packed bitset 34 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask34 : Nat := sunMask% [
  "g10/7g18/3g32/bg16/bff7g53/7g20/7fff7fffffff7g11/7fffff7ff7g28/7g24/3bg52/bbg30/9bg10/",
  "dffddfffffbfffdg28/bfbg15/bf99g23/dg109/9ffbffffffbfffffffdfffffdfff9g22/bbg25/dff9g13",
  "7/7g14/dg29/bff7g20/5ff7fffff3g26/ddffffdfffdg13/dffffbg30/dbg10/dddg29/dfdg11/3g17/bf",
  "fffff7g16/7g163/bff5ffbfffbg24/7g27/dg17/7f7g22/7f7fffffbg17/7fffff7ffff7g17/7ffffff7g",
  "18/bfffbg135/5ffffff3g10/dg29/33bfffffffff1g18/7g56/dfff7g14/bbf3g19/dfffffffdg27/dg76",
  "/ddffdg23/dg25/7fffff7g20/7g23/7ff7ff7g29/3fffbffbg50/bg13/7fffff7g24/7g31/7ffff7g17/7",
  "fffffffffbg44/5fffff9g17/5ffffffddg16/bg22/5fffff55g24/dfffffffffdfffdg17/bg31/dfb9g47",
  "/dg24/1g20/3f7g21/7d5fffff7g357/dffdfffffffdfffdf7ffff7g31/bbg10/7g34/9ffbfbg100/7g23/",
  "dfffffdfffffdg14/7g11/7g13/dfff5fdg26/9g17/dg11/dg29/dg47/"]

/-- Packed bitset 35 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask35 : Nat := sunMask% [
  "g29/3bbffbg44/bffffffbf3bg46/7g31/7g11/7g10/bbfffffbffffbg14/d7g18/dfffff1bf7ff9g47/9b",
  "f3ffbbffffbbg33/ddfffffbbfbffdg44/bfbbbbfbfbbffffbbg120/dg17/dffdffffff1g31/7g17/dff9f",
  "fffff7g130/7g14/dffdffffffffbg41/7ff7f7ffffffbffbg163/7g49/bbf7ffffff7g150/3fffb7g59/7",
  "g10/7f7dg16/dg10/3dg58/bbfbffbg141/ddg12/7g51/bfbg16/7f7g29/53fff7g36/55g34/7ddg28/bff",
  "b7g48/7bff3fffbfb7g15/7g71/7fffffffff7g107/3ff3fffffbg11/7g29/bg79/7g30/7g40/5fffffdff",
  "fffbfbg21/7ff7g56/57f5g15/bfdg29/dg24/1ff7ffbg28/5fffffffff7f5fffbf9fff3ff3fffffbg11/7",
  "g514/dg24/7g22/dffffff7ffffff7g37/dfff7g30/dfdg15/dg11/9g29/dg17/dg29/"]

/-- Packed bitset 36 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask36 : Nat := sunMask% [
  "g29/3g30/bbg17/bff7fffff7g22/dg56/7g11/7ffdfffffd57fffff7g21/7g24/3bg64/bbg228/dg17/df",
  "fdffffff1g31/3fbg15/dff9ffffff7g130/7g14/dffdfffffff7g42/5ff7fff5fbfffffff7g79/bg30/bf",
  "bg41/bg59/7fffffb7g123/dg31/7g47/7g11/7g12/7g59/3g18/bfffbfffff7fffff7g141/dg60/7fffff",
  "f7g53/7g37/dfffffffdg27/dg76/5dffd77ffff7fffff7g42/7g44/7g67/7g25/bg17/7fff7ffff7fffff",
  "bg48/7g27/bg44/5g31/dg39/5fffff53g56/bg31/dfb9g28/bfbg16/dg24/9g34/dfffffffff7f5g12/7f",
  "ffffbg355/dfffdffffff7g31/bbg27/bfffbg142/dg13/7g25/7g11/dfdfff5fdg26/dg17/dg11/dg29/9",
  "g47/"]

/-- Packed bitset 37 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask37 : Nat := sunMask% [
  "bbffffffbf7g50/bg14/7ffbff7bffff7fbfbfbg16/dffddg10/dg30/7fff7ffffffd7g10/d5fd7ff7fd57",
  "fdfdg23/7g47/bg36/7fffff3bg15/7ffff9g23/dddg16/3bfffffffffbbg10/d75ffff55fffff7fffbf3g",
  "21/dg11/ddg10/d7g17/7f7fffffffff5g25/7fffff7g12/3bfbfbfbbf3g19/7fdfd7g13/3fb33fffffff3",
  "b7fffffffff7ddff53f117ffff57ffbf33g130/3fffffffdg29/bffbg20/5g15/77g18/5fffffdfdf5ffff",
  "fffdfdfffffffff5ddfd7g13/7ff3bffffff5bg10/55df5f5fff33fdff57ffbf33g20/bf3g22/7f7g15/77",
  "7g34/7fffff37g123/dffff9fbg22/7f7g26/b5g10/dffffff5f7ffffffffbf37g12/3bffffbbbg21/7g17",
  "/bbfff3ffffff7g17/7bfffbfffff7fffff7g123/5ffffdg12/dg29/33bfffffffff1g17/37ffffdf7g25/",
  "ddg11/ddfffffffffdfff7g13/7bbf3g27/dfffdg140/7g19/7ff7g18/77g21/77f7ff7f7g25/bf3fffbff",
  "bg24/7g15/7fffffffffbg10/7ff77f73ff33g10/bg43/7ffff7g17/7fffffffffbg44/dfffff9f9ffffff",
  "fffdfdg10/ddg16/bg10/dbbfffffffff5fdfff57g34/dfdfdg49/dfb9ffffffffddffdffffffffdfddg22",
  "/dg45/3f77g20/7d5fffff7ffffffdfffffbg121/bbfbfbbfbfbfffffffdfdddg25/bbbbffffffffdbbbg2",
  "6/bfbfbbg127/dffdfffffffdfffdg37/7bbg10/7ff7g13/bfff3g13/9dfbfbg43/7f77g75/dg12/7f7g13",
  "/7f7fffffffff7g11/5f57ff7f5g34/bg73/bg25/"]

/-- Packed bitset 38 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask38 : Nat := sunMask% [
  "bbg77/bg139/7g107/7g28/ddg29/bg10/dfdffff55g46/dg10/d7g17/7f7g54/bbfbfffbffbg23/dg14/b",
  "fbbbfffffffbg16/dbf9g144/3fffffffdg29/bg23/dg35/5fffffdfff5g19/5fdfd7g13/7g10/5g11/55d",
  "f5g41/7g24/7g16/77g165/dffffffbg22/7f7g27/5g17/7f7g30/bg72/bfffbg135/5g17/dg29/77g10/1",
  "g17/37g46/dfffffffffdfff7g14/bbf3g27/dg164/7ff7g19/7g21/7fffff7f7g25/bfffffbffbg24/7g1",
  "5/7fffffffffbg10/7ff77f77ff77g59/7g17/7fffffffffbg44/dfffff9g11/dfdg10/ddg27/dbbffffff",
  "fff5fffff57g88/dfb9g260/bbfbfbbfffbfffffffdfdddg25/bbbbffffffffdbfbg159/dffdg51/bg10/7",
  "ff7g31/9ffbfbg177/dfffffdg134/"]

/-- Packed bitset 39 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask39 : Nat := sunMask% [
  "bbg109/dffddg10/dg41/dg11/dffdffffffdg28/7g47/bg59/7ffffbg24/ddg16/3g11/bg10/d75fffff5",
  "g33/dg12/dg10/d7g17/7g57/bfbfbfbg22/7fffd7g13/3fb7bfffffff3f7g11/dfff3ff77g150/dg53/dg",
  "35/dfffffdfdfdfffffffdfdfffffffffdfdfd7g13/7ff7bffffffdg11/dfff5fdfff77g57/7g215/7f7g2",
  "6/b7g10/dffffffff7g243/5ffffdg12/dg29/77g10/1g18/7g46/dg13/7g14/bffbg192/7ff7g41/7g33/",
  "bfffffbg53/bg10/7ff7ff73g58/7ffff7g72/dfffff9g11/dfdg39/dbg10/5fffff57g34/dfdfdg49/dff",
  "9ffffffffdfffdg34/dg45/7ff7g21/ddg141/bfbfbg12/dfddg26/bbbbffffffffdbbbg159/dffdg65/7g",
  "31/9dfffbg177/dg140/"]

/-- Packed bitset 40 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask40 : Nat := sunMask% [
  "g61/bg14/7ffbff7bffff7g22/dg57/7g11/5fd7ff7fdd7fdfdg23/7g90/3g142/dg10/d7g29/dg25/7fff",
  "ff7g12/bffbg26/7fdfdg27/bg11/dfffdff95fffff5fffbf3g139/dg53/5g15/77g48/7ffff7g24/7bg10",
  "/77ff7f7fff77ffff77ffbf37g100/7fffff37g123/dg29/7f7g47/7g10/37g231/7g17/dg59/b7ffffdf7",
  "g49/dfff7g45/dg164/7ff7g41/7g33/bg59/bg10/7fffff77g63/7g72/dg30/ddg27/dbbfffffffff5fdf",
  "ff57g88/dff9g117/7d5g12/dfffffbg122/bfbfbg12/dffddg37/dbg30/bfbbg138/dfffdg67/bfffbg15",
  "6/7g25/7g11/dfd7ff7fdg134/"]

/-- Packed bitset 41 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask41 : Nat := sunMask% [
  "g61/bg14/7ffbff7bffff7g22/dg14/dg30/7g10/d7g10/d5fd7ff7ffdffdfdg71/bg42/7g141/ddg10/dg",
  "30/dg25/7g19/bfbg26/7fffd7g13/3fb7ffffffff3g17/3ff57ffff57ffff77g138/dg69/77g48/7ffff7",
  "g13/7g10/7g11/77ff7f7fff73ffff77ffff73g106/77g123/dg31/7g47/7g10/7g250/dg30/7g29/7ffff",
  "df7g53/7g13/7fbfbg192/7g21/7g23/7g32/bfbg57/bg10/7fffff77g63/7g72/dg17/dfdg10/ddg27/db",
  "g10/7fffff77g88/dff9g96/7g21/ddg141/bfbfbg12/dfddg38/dbbg29/bffbg138/dfffdg50/7g16/bg6",
  "6/7ff7g128/dfdg140/"]

/-- Packed bitset 42 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask42 : Nat := sunMask% [
  "g33/7fffff3fbg18/bbf3g14/bbfffbffbfbbg36/7g21/7g19/7g11/7g21/7g35/dff7ff5ff7d7dff1d11b",
  "g19/9bbg15/9ff9bf39fbbf3bf3bg157/bf3fbg19/bfbg21/bbbfbffbg33/5g11/5fdfffffdg21/1fbg15/",
  "9fffff1f9fffffbg141/57fdfff7ff7ff7fffff1f31g31/7ff7fff9f99f9ffb9fbbffbg140/7fffff7g11/",
  "bffbg19/bg11/77ffffbfffbf7bbfffb3ff3g151/7ff7fff3ff7g32/7g17/3ff3g250/ddg63/b9fbg48/57",
  "fdg38/77fffffffdg59/7g29/7g20/7g41/7g13/dffff5d77g32/7f7fffdfffff5dg46/7ff7f7fffffffff",
  "7g20/bg10/77g10/33ffbfffff3g53/7g22/bg63/7g10/57dg27/9fbfffffffff7fffff9fffff9f9ffff7g",
  "53/bf3g20/17b1g15/bfdfffffffff3bg48/7g29/dg11/7fffbfdfbfbdf9ffbffbbg354/57ffdfffff5f5f",
  "f7ffffff7g21/b5g17/99ffff99fb3ff3g50/1ff1bg39/dg47/dg11/dg27/7g17/dfdg44/dg11/dffdffff",
  "d9g20/dff9g14/dffdg26/"]

/-- Packed bitset 43 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask43 : Nat := sunMask% [
  "g41/bg18/bbg17/bffffffbfbbg58/7g19/7g11/7g57/dfffffdff7dfdff3f33bg19/bbg19/9ff3bfbbffb",
  "fbbg288/3fbg21/bfbg166/1f7g32/7ff7ffffffffbffbffbg162/bg22/bg11/77g10/7bffffbg165/7g30",
  "4/ddg64/bfbg48/57g41/7g118/7g55/dffffdg35/7f7fffdfffff7g50/7g11/7g20/bg23/3ffbfffffbg5",
  "3/7g22/bg75/7g46/dg66/bf3g20/17b1g15/bfdg89/dg11/7fffbfdfffbffbfffffbg482/5ff7g40/dg47",
  "/dg57/dfdg44/dg11/dg29/dg47/"]

/-- Packed bitset 44 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask44 : Nat := sunMask% [
  "g41/bg18/bbg17/bfffbg84/7g11/7g57/dfffff5fffdfdff7f3bg21/bg23/dfffffbfbg160/7g86/dg11/",
  "5fdg27/3fbg15/dfffff5fdfffffbg141/dg18/7f7g35/7ffffffffdfffffbg162/bffbg19/bg23/7fffff",
  "ffffbg467/dg64/dg92/77g118/7g60/7f7g35/7g60/7g32/bg10/7g11/7fffffffffbg76/bg74/5fdg27/",
  "9fbfffffffff7g11/dfdg58/bfbg20/dff9g28/bg78/dg11/7fffbfdffffdfdfffffbg355/dfffdfffffdg",
  "33/b5g23/ddfffffbg50/7g43/dg87/7g17/dfdg44/dg11/dg29/dg17/dg29/"]

/-- Packed bitset 45 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask45 : Nat := sunMask% [
  "g60/bg17/bfffffffbg485/dg27/bfbg15/bfffffbg171/9g53/bg181/bg17/bg483/dg64/bfbg48/dg217",
  "/dg159/bfffffffffbg76/bg104/9fbg15/bg89/9fb3g138/bg485/9bg192/dg11/dg29/dg47/"]

/-- Packed bitset 46 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask46 : Nat := sunMask% [
  "g39/bg20/bbfbg15/bg46/7g53/7g57/dfffffdffffffff5fb9g20/dbg23/dfffffbfbg247/5g41/1fbg15",
  "/dfffffdfffffffbg141/dg18/5g197/7g17/bffbg19/bg11/7g11/7fffffffffbg215/bg410/7g118/7g6",
  "0/dg41/dg89/bg22/7g86/bg63/7g40/9fbfffffffff7g72/bg22/57fbg123/bffffffdfffffffbbg354/5",
  "7ffdfffffdg33/bg31/bg50/1ff9bg127/7g17/dg46/dg20/bg20/dffbg44/"]

/-- Packed bitset 47 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask47 : Nat := sunMask% [
  "g34/7ffffffbg18/bbg14/7ffbff7bffff7g37/77g40/77g10/77ff7f77fff7g46/dfffffffffdd5ffffbb",
  "g21/bg29/bf3g153/dffff7g23/7fdg11/dg11/df7g48/7fdff7g24/93g11/7dfffd3fff75ffff7ffbff7g",
  "138/d7g14/7ffbffbg34/dffffffffdfff77bfffb7g46/77g24/7bg10/77ff7f7fff77ffff77ffbf37g31/",
  "7g14/7ffbffbg19/bg23/7fff7fffff37g155/7g40/7ffffff7g10/37g310/7ffffff7g90/77ffff7ffff7",
  "g59/7g24/ddfdg20/7ffff7fffff7g30/d7g10/7fdf7ff7g34/dffd7ff7g62/7ffbfbg21/bg10/7fff7f77",
  "g14/bg48/7g27/bg63/7g10/5ddg27/9fbfffffffff7fdfff77ffffdg60/bfbg20/dff9g78/7g28/dg10/d",
  "dfffbg14/bg139/dfffdg16/bbg19/dbbfffffffffddfddfffffffdffddfffbfbbg138/57ffdfffffff5ff",
  "ff7g25/5bdg30/bbg49/3ffbbg30/dffddg65/77f7g23/7g11/dfd7ff5g46/dg11/dffdfffffbg20/dff9g",
  "14/dg29/"]

/-- Packed bitset 48 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask48 : Nat := sunMask% [
  "g41/bg18/bbg17/bfffbg42/7g41/7g11/7g74/bbg21/bg29/bf3g289/b3g12/dfffdbg12/bg141/d7g70/",
  "bg77/7bg10/77g18/bf3g32/7g17/bffbg53/3g215/3g410/7g287/bg23/bg10/7g21/bg140/7g40/9fbff",
  "fffffff7fdg70/bfbg20/dff9g107/dg11/dg18/bg355/57ffdg71/bbg49/3ffbbg103/7g23/7g11/dg52/",
  "dg41/dg17/dg29/"]

/-- Packed bitset 49 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask49 : Nat := sunMask% [
  "g60/bbg17/bff7bg85/7g17/7fff7g86/bg31/7g184/dg25/7g79/7g17/7fff7fffff7fffff7g138/dg69/",
  "77g78/7g17/7fff7fffff7fffff7g32/7g68/7fffff77g203/7g10/7g311/7ffffff7g403/bg16/77g155/",
  "7g40/9g17/77g88/dffdg107/dg170/dg41/dbbg171/57ffdg72/bg336/"]

/-- Packed bitset 50 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask50 : Nat := sunMask% [
  "g41/bg18/bbg17/bg46/7g53/7g57/dg16/bbg21/bg29/bfbg289/93g16/dbffff5g149/dg216/7g17/bff",
  "bg19/bg23/7fffffffffbg215/bg410/7g94/dffdg20/7g42/7g149/bg10/7g162/7g40/9fbfffffffff7g",
  "72/bg22/dffbg107/dg15/bg14/bg355/57ffdg39/bdg30/bg50/3ffbbg127/7g17/dg46/dg20/bg20/dff",
  "9g14/dg29/"]

/-- Packed bitset 51 in the quad geo3r05neg z certificate. -/
noncomputable def certificateQuadGeo3R05NegZMask51 : Nat := sunMask% [
  "g41/bg18/bbg17/bfffbg171/bg22/bg29/bg292/7g172/dg149/7bg65/7g17/bg778/dffdg62/dg150/bg",
  "173/7g40/9fbg82/bg22/dg110/dg170/dg42/bg172/57ffdg122/3fffbg103/7g23/7g64/dg20/bg20/df",
  "fdg14/dg29/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3240/"])
private noncomputable def m2 : Nat := certificateQuadGeo3R05NegZMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo3R05NegZMask1
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := (sunMask% ["g3240/"])
private noncomputable def m5 : Nat := certificateQuadGeo3R05NegZMask2
private noncomputable def m6 : Nat := (sunMask% ["g3240/"])
private noncomputable def m7 : Nat := (sunMask% ["g3240/"])
private noncomputable def m8 : Nat := (sunMask% ["g3240/"])
private noncomputable def m9 : Nat := certificateQuadGeo3R05NegZMask3
private noncomputable def m10 : Nat := certificateQuadGeo3R05NegZMask4
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := certificateQuadGeo3R05NegZMask5
private noncomputable def m13 : Nat := certificateQuadGeo3R05NegZMask6
private noncomputable def m14 : Nat := certificateQuadGeo3R05NegZMask7
private noncomputable def m15 : Nat := certificateQuadGeo3R05NegZMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo3R05NegZMask9
private noncomputable def m16 : Nat := certificateQuadGeo3R05NegZMask10
private noncomputable def m17 : Nat := certificateQuadGeo3R05NegZMask11
private noncomputable def m18 : Nat := certificateQuadGeo3R05NegZMask12
private noncomputable def m19 : Nat := certificateQuadGeo3R05NegZMask13
private noncomputable def m20 : Nat := certificateQuadGeo3R05NegZMask14
private noncomputable def m21 : Nat := certificateQuadGeo3R05NegZMask15
private noncomputable def m22 : Nat := certificateQuadGeo3R05NegZMask16
private noncomputable def m23 : Nat := certificateQuadGeo3R05NegZMask17
private noncomputable def m24 : Nat := certificateQuadGeo3R05NegZMask18
private noncomputable def m25 : Nat := certificateQuadGeo3R05NegZMask19
private noncomputable def m26 : Nat := certificateQuadGeo3R05NegZMask20
private noncomputable def m27 : Nat := certificateQuadGeo3R05NegZMask21
private noncomputable def m28 : Nat := certificateQuadGeo3R05NegZMask22
private noncomputable def m29 : Nat := certificateQuadGeo3R05NegZMask23
private noncomputable def m30 : Nat := certificateQuadGeo3R05NegZMask24
private noncomputable def m31 : Nat := certificateQuadGeo3R05NegZMask25
private noncomputable def m32 : Nat := certificateQuadGeo3R05NegZMask26
private noncomputable def m33 : Nat := certificateQuadGeo3R05NegZMask27
private noncomputable def m34 : Nat := certificateQuadGeo3R05NegZMask28
private noncomputable def m35 : Nat := certificateQuadGeo3R05NegZMask29
private noncomputable def m36 : Nat := certificateQuadGeo3R05NegZMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo3R05NegZMask31
private noncomputable def m37 : Nat := certificateQuadGeo3R05NegZMask32
private noncomputable def m38 : Nat := certificateQuadGeo3R05NegZMask33
private noncomputable def m39 : Nat := certificateQuadGeo3R05NegZMask34
private noncomputable def m40 : Nat := certificateQuadGeo3R05NegZMask35
private noncomputable def m41 : Nat := certificateQuadGeo3R05NegZMask36
private noncomputable def m42 : Nat := certificateQuadGeo3R05NegZMask37
private noncomputable def m43 : Nat := certificateQuadGeo3R05NegZMask38
private noncomputable def m44 : Nat := certificateQuadGeo3R05NegZMask39
private noncomputable def m45 : Nat := certificateQuadGeo3R05NegZMask40
private noncomputable def m46 : Nat := certificateQuadGeo3R05NegZMask41
private noncomputable def m47 : Nat := certificateQuadGeo3R05NegZMask42
private noncomputable def m48 : Nat := certificateQuadGeo3R05NegZMask43
private noncomputable def m49 : Nat := certificateQuadGeo3R05NegZMask44
private noncomputable def m50 : Nat := certificateQuadGeo3R05NegZMask45
private noncomputable def m51 : Nat := certificateQuadGeo3R05NegZMask46
private noncomputable def m52 : Nat := certificateQuadGeo3R05NegZMask47
private noncomputable def m53 : Nat := certificateQuadGeo3R05NegZMask48
private noncomputable def m54 : Nat := certificateQuadGeo3R05NegZMask49
private noncomputable def m55 : Nat := certificateQuadGeo3R05NegZMask50
private noncomputable def m56 : Nat := certificateQuadGeo3R05NegZMask51

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [8092]
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 30 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [36313, 25302, 74516, 28297, 25234, 27233, 35154, 115799, 49822, 115815, 198473, 59113, 115919,
    198490, 236038, 115835, 59080, 31676, 234881, 192678, 25487, 204100, 51746, 28343, 232, 28441,
    95131, 51867, 145143, 25565, 59189, 70063, 29080, 76723, 109864, 20964, 92465, 198420, 59375,
    150823, 47698, 288397, 70538, 8478, 102642, 20566, 20723, 120003, 248236, 20787, 171814,
    277748, 245986, 85588, 151098, 141251, 26061, 1137, 75053, 71669, 230676, 116057, 272328,
    76090, 110156, 163244, 189863, 197460, 110375, 52648, 92708, 84835, 26112, 207982, 180805,
    39782, 70952, 33580, 93420, 39877, 9848, 224203, 21181, 35966, 91514, 9902, 203362, 52520,
    118164, 241836, 207987, 9408, 60285, 219252, 36192, 240486, 157577, 116782, 102601, 26344,
    204571, 163291, 145506, 28807, 39649, 21503, 217210, 217975, 48424, 1367, 75967, 218203,
    93091, 230726, 222196, 197061, 116903, 23061, 186012, 232034, 146885, 52684, 151054, 131114,
    95284, 76211, 53153, 198441, 219337, 110625, 156929, 155210, 173931, 30052, 165510, 168975,
    29254, 48638, 234938, 29004, 300999, 122373, 155246, 137794, 46064, 40561, 192810, 116302,
    147540, 100572, 10324, 175276, 203528, 72586, 180641, 223972, 29544, 61039, 74941, 2329,
    129351, 257617, 131595, 146242, 192785, 129880, 119865, 71353, 37222, 75341, 248100, 11854,
    72673, 173876, 151290, 109446, 182036, 268551, 86330, 217527, 141543, 169357, 12091, 86914,
    72768, 91662, 237729, 229407, 276379, 199255, 138972, 199287, 214507, 151699, 46453, 111896,
    151728, 249605, 152592, 63567, 94397, 94732, 29972, 232337, 53621, 169304, 216415, 119183,
    208181, 78030, 213553, 11369, 11387, 167144, 214426, 138586, 163373, 54787, 71537, 237119,
    212621, 11440, 117148, 30337, 218487, 107652, 163915, 63212, 12192, 32078, 206114, 30391,
    185932, 3863, 103306, 63821, 21959, 224743, 55203, 117225, 80952, 194307, 105218, 175543,
    37065, 80765, 103432, 55412, 143636, 224837, 207337, 61676, 79453, 302877, 51012, 4279, 63438,
    117382, 240452, 108000, 213601, 158707, 97518, 104201, 96771, 204196, 307583, 83324, 132007,
    179194, 41510, 61827, 77351, 94717, 50322, 257703, 152663, 144718, 199398, 169186, 146662,
    124843, 188428, 180940, 219604, 11356, 141522, 96960, 306449, 55876, 30282, 304474, 231490,
    169584, 53775, 72041, 180966, 76292, 37047, 141576, 62331, 111584, 33872, 236131, 62413, 4183,
    4197, 51177, 34334, 131724, 146391, 146413, 152384, 287185, 116672, 158657, 79470, 40886,
    179160, 4363, 265595, 40977, 46433, 97592, 146556, 188512, 72306, 29963, 96900, 323829,
    236008, 194779, 160216, 279588, 181786, 282664, 318479, 88278, 186685, 281846, 209361, 94839,
    209400, 303922, 326488, 286680, 15607, 300734, 128507, 196603, 229788, 226112, 279628, 314070,
    42807, 317144, 233392, 196608, 174316, 94894, 324773, 266218, 117551, 327326, 280292, 122757,
    133444, 81529, 140131, 313818, 246806, 176986, 186978, 84422, 209558, 279704, 289349, 31142,
    318218, 312279, 140250, 195051, 326400, 6776, 50457, 254787, 180822, 148702, 241089, 279198,
    6843, 43575, 317224, 233613, 113425, 160616, 303144, 81560, 311113, 43738, 153344, 93244,
    195256, 242950, 128581, 240972, 6936, 261128, 316982, 128592, 267338, 265849, 149149, 201524,
    292967, 201538, 265886, 161003, 187305, 123283, 170771, 89064, 283308, 287122, 161138, 251070,
    284702, 304761, 271129, 255117, 231631, 228627, 184716, 290028, 140663, 277048, 233831,
    121050, 89329, 233901, 182891, 229978, 73922, 228710, 308306, 278717, 307213, 289535, 67962,
    187513]
private theorem eq2c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -1, -2) (1, 1, 0) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [289557, 137720, 272960, 134290, 283101, 89628, 288469, 89833, 189536, 44258, 134352, 206487,
    177542, 73969, 294545, 140939, 201785, 167062, 237395, 267514, 157257, 134525, 303257, 306481,
    114733, 234149, 288545, 44699, 262665, 17648, 188824, 255675, 195902, 141067, 177952, 271864,
    316713, 68578, 256831, 286995, 295202, 8064, 101236, 281248, 31429, 171334, 197866, 181358,
    326585, 210485, 58332, 115200, 221170, 317284, 165126, 18341, 202465, 300157, 31511, 210554,
    259204, 326882, 101347, 18503, 234415, 326592, 185300, 287320, 317301, 258632, 314171, 321687,
    117939, 270826, 31539, 18780, 317359, 285130, 162576, 58627, 183408, 127874, 45414, 285001,
    244388, 19576, 178684, 183426, 282488, 293876, 31615, 166454, 253247, 189704, 31641, 234828,
    19969, 302622, 319999, 35836]
private theorem eq2c450 : m2c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -1, -2) (1, 1, 0)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -1, -2) (1, 1, 0) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [8092]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, -1, -4) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [8092]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, -3, -4) (1, 1, 0) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [74549, 79159, 81895, 20205, 32254, 8186, 25345, 203, 35532, 82202, 185593, 8340, 198007, 25373,
    221, 207890, 85107, 144386, 47134, 142199, 141193, 207914, 207711, 206335, 33454, 198607,
    59261, 20440, 223597, 692, 31891, 189001, 31790, 48401, 80370, 28731, 85447, 245800, 100341,
    165707, 38877, 168072, 118259, 1490, 59278, 392, 188272, 253504, 206567, 91324, 118250, 52432,
    9574, 228258, 70660, 110127, 76904, 39752, 47295, 52888, 70812, 128315, 151087, 82615, 243872,
    26416, 51851, 157554, 76844, 1287, 93372, 163225, 184945, 110019, 217492, 70795, 207726,
    76137, 52427, 75087, 80443, 181724, 116160, 287166, 141266, 206781, 145834, 80610, 223383,
    146144, 146175, 25815, 116228, 257649, 50837, 95918, 77918, 154086, 53349, 75374, 71428,
    258783, 62008, 30134, 53653, 36875, 11274, 3936, 260426, 169144, 82262, 192761, 71068, 102663,
    118230, 241237, 116120, 197003, 80873, 50006, 172261, 304941, 219434, 266642, 228399, 137103,
    169284, 204746, 85917, 110837, 80638, 245434, 261597, 11992, 185159, 266668, 167206, 214351,
    2592, 82028, 12118, 34303, 34310, 93720, 194328, 158625, 219483, 234997, 169450, 40365,
    156484, 96758, 77762, 112656, 217687, 185205, 4686, 1536, 26352, 60083, 77963, 118349, 29522,
    286544, 230978, 29590, 36785, 100530, 189337, 45865, 219451, 181928, 37319, 254015, 230943,
    278081, 83586, 62158, 124319, 54962, 29799, 248361, 263779, 212639, 122458, 37549, 147594,
    26911, 23578, 236964, 77697, 236611, 249921, 154405, 104866, 194372, 156559, 104936, 203463,
    206684, 142563, 194384, 190625, 155379, 323979, 94862, 82367, 140094, 309558, 125916, 56553,
    204395, 317383, 215185, 298177, 316610, 113301, 181304, 249032, 196706, 121858, 295160,
    160839, 149124, 316425, 252672, 84480, 269971, 187359, 217760, 89389, 57268, 226882, 184723,
    278700, 119484, 177518, 281172, 260636, 134454, 291196, 230047, 149696, 157300, 251299, 84666,
    120148, 68553, 281244, 68604, 317342, 106749, 299775, 327343, 298455, 178217, 282379, 221251,
    270840, 255864, 128891, 178301, 128919, 298342, 255959, 207676, 285859, 293975, 290497]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -1, -4) (1, 1, 0) c5 =
  m5 := by decide +kernel
private noncomputable def c6 : List Nat := [8092]
private theorem eq6 : m5 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, -1, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [8092]
private theorem eq7 : m5 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, -3, -8) (1, 1, 0) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat := [8092]
private theorem eq8 : m5 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -1, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [8107, 32302, 277981, 51647, 75919, 51626, 79852, 32312, 118181, 82742, 27440, 231893, 51827,
    51948, 346, 26022, 107498, 184932, 39226, 154527, 156444, 208150, 70018, 25447, 95136, 85286,
    59749, 36651, 212305, 95199, 206627, 214297, 82798, 47145, 20509, 59239, 185045, 33247, 39799,
    80247, 166050, 168476, 59131, 208109, 92485, 52536, 120046, 236053, 129104, 61324, 104671,
    212134, 123992, 37379, 245137, 279507, 107853, 29876, 246166, 41540, 146622, 190773, 55700,
    36570, 1404, 145396, 156835, 163259, 70598, 207191, 122400, 172283, 2448, 91444, 194287,
    144646, 230485, 87216, 188340, 13262, 86561, 193369, 286375, 80939, 87333, 4969, 79293, 32533,
    2888, 152516, 253841, 12934, 122667, 37846, 116759, 172961, 291555, 66577, 43384, 130683,
    190844, 193397, 160824, 181620, 67371, 164849, 307142, 209974, 238828, 184979, 244238, 89889,
    317435, 261470, 171179, 219071, 243527, 299254, 215968, 270723, 18758, 134906, 18842, 196078,
    256514, 219030, 135287]
private theorem eq9 : m5 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -3, -8) (1, 1, 0) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [74549, 81895, 60, 47093, 32302, 203, 277981, 70036, 8340, 25373, 70213, 198007, 165416, 70263,
    184932, 28422, 144386, 142199, 221, 47134, 207703, 27440, 79831, 82798, 79852, 231934, 51997,
    31891, 49545, 20509, 189001, 95136, 144414, 217040, 198599, 80370, 223597, 28719, 91482,
    51851, 28731, 85446, 1490, 59278, 157545, 692, 85286, 70660, 38877, 192669, 70018, 107498,
    8486, 123767, 245800, 224181, 277695, 60447, 9574, 392, 20440, 188272, 52888, 236053, 52236,
    47144, 59140, 121706, 185045, 154527, 82615, 163259, 287166, 206567, 39752, 1404, 102908,
    33247, 59749, 92485, 80247, 166050, 146144, 21224, 206337, 54248, 91324, 8936, 21272, 36651,
    163225, 80441, 204581, 47256, 26587, 266642, 62008, 91578, 204757, 82262, 157554, 76844,
    102663, 118230, 151193, 21400, 50134, 145564, 60083, 266593, 21101, 33349, 11765, 263738,
    94533, 71428, 223383, 258783, 228399, 85917, 36785, 46087, 241377, 10663, 53653, 11274,
    146984, 123992, 154768, 151083, 3117, 241237, 77963, 158157, 199457, 80873, 138315, 92577,
    129104, 122400, 304941, 156740, 75374, 79895, 30134, 154056, 82291, 249292, 116511, 245434,
    261597, 224406, 175322, 86028, 63774, 2592, 186045, 287119, 30445, 224764, 107853, 93720,
    82315, 286375, 13327, 80939, 260426, 232443, 87333, 158625, 219482, 112357, 199094, 108980,
    77697, 108028, 253841, 41540, 190773, 155379, 12934, 55700, 102403, 39844, 120046, 207191,
    21835, 10337, 151990, 158199, 157764, 36768, 29590, 54528, 71441, 306270, 110986, 48861,
    91444, 240572, 23362, 138917, 194287, 277950, 266668, 83601, 29349, 242040, 144646, 93461,
    230485, 12111, 244005, 79974, 93479, 86935, 158069, 100898, 222661, 93665, 212639, 13262,
    158781, 163921, 37549, 204700, 93729, 219694, 54032, 218002, 77604, 263681, 147594, 96598,
    217727, 236168, 32533, 23578, 143654, 185945, 194337, 191408, 80778, 165755, 152516, 104866,
    169450, 249945, 194372, 175823, 40365, 104936, 87093, 55557, 259651, 190625, 118640, 116759,
    123492, 75022, 294897, 56386, 42947, 172961, 93190, 317383, 293308, 43384, 298177, 287843,
    117571, 238441, 203885, 140334, 164648, 264438, 88722, 196706, 121858, 260844, 164688, 136427,
    56839, 304003, 252672, 24562, 165991, 235926, 299445, 161356, 209974, 275282, 238828, 184979,
    297206, 164875, 307229, 260125, 281074, 244238, 119484, 281172, 311914, 315551, 260636, 89889,
    317435, 195671, 291807, 27123, 195845, 34828, 261470, 68604, 187965, 134818, 179939, 243527,
    319285, 134837, 103952, 211723, 271403, 215968, 270723, 162468, 18758, 282379, 134906, 230648,
    18842]
private theorem eq10 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -3, -4) (1, 1, 0) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [8092]
private theorem eq11 : m10 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, -5, -8) (1, 1, 0) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [203135, 224040, 166045, 361, 35552, 36349, 8330, 20313, 168017, 25345, 28378, 110326, 51161,
    77818, 104144, 8264, 218173, 1287, 82980, 8820, 31909, 138239, 257649, 206627, 76682, 31885,
    576, 253504, 36430, 22158, 48499, 144459, 36600, 76016, 120075, 50837, 76923, 79700, 146175,
    80412, 25836, 36493, 249762, 84910, 239362, 110127, 95199, 234916, 116395, 26535, 229312,
    268082, 34303, 224642, 87062, 169144, 35226, 51827, 207937, 232070, 151322, 21423, 1622,
    52904, 236546, 191162, 110256, 1223, 9996, 212101, 254033, 266286, 120679, 252725, 71382,
    80597, 26611, 198111, 169538, 204746, 281618, 94214, 157877, 175455, 29733, 185140, 217701,
    169340, 13197, 2478, 214438, 87230, 213694, 163678, 104775, 12235, 30464, 12296, 63342,
    117404, 156525, 246166, 34394, 61846, 94334, 282828, 280871, 276653, 187082, 153159, 16000,
    307044, 89038, 84480, 233907, 7430, 142649, 167042, 233999, 270386, 293686, 84666, 305784,
    134854, 251433, 305834, 299570, 270763]
private theorem eq12 : m10 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, -7, -8) (1, 1, 0) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [79159, 8107, 35532, 85107, 25345, 51647, 346, 118181, 207890, 185593, 141193, 231893, 51948,
    51626, 51161, 104144, 77818, 626, 59239, 82980, 60199, 51827, 32756, 36612, 76808, 95199,
    206627, 76682, 283508, 253504, 22158, 207726, 76016, 243872, 110019, 207345, 80412, 31885,
    100341, 52427, 128315, 257649, 181724, 100307, 77918, 61324, 80610, 146175, 169284, 71898,
    281622, 111265, 104671, 142303, 245137, 169144, 217492, 71068, 156835, 70598, 84910, 110432,
    154086, 257677, 234916, 110864, 266286, 229545, 94214, 152214, 94231, 240931, 214438, 87216,
    29799, 12118, 263789, 34303, 279507, 29876, 276762, 263439, 2888, 154405, 97500, 246166,
    37095, 245835, 280871, 193397, 244482, 67371, 299892, 233792, 164849, 75698, 134168, 184723,
    306427, 155955, 327343, 192419, 299570, 196078, 290100, 174664, 256514]
private theorem eq13 : m10 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -5, -8) (1, 1, 0) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [25255, 8107, 361, 35533, 20287, 95472, 168017, 36349, 85107, 51647, 141193, 51626, 346, 181818,
    32312, 20393, 31685, 231893, 104144, 59378, 77818, 51161, 59239, 51948, 110326, 82980, 74599,
    118181, 8820, 60199, 135313, 206627, 169538, 76682, 48499, 144459, 232070, 120075, 76808,
    207345, 26535, 229312, 80412, 35226, 51827, 22158, 27742, 21423, 110256, 243872, 84910, 76923,
    79700, 237046, 120679, 61973, 217515, 104671, 212132, 245137, 86650, 217492, 32756, 36430,
    128315, 156835, 194176, 70598, 36673, 1223, 234916, 212101, 110864, 266286, 37209, 246226,
    26611, 198111, 229545, 310021, 96376, 152214, 123976, 268082, 179236, 175451, 104741, 158534,
    230281, 13171, 13197, 12118, 279507, 224642, 29876, 276762, 12296, 263439, 232485, 105295,
    97500, 51058, 61846, 6511, 276653, 140213, 43411, 229903, 209590, 126171, 244482, 117698,
    89038, 233792, 16528, 291607, 32177, 306319, 270386, 293686, 303416, 45166, 290100, 174664,
    256514]
private theorem eq14 : m10 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -7, -8) (1, 1, 0) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [20096, 240044, 20161, 35870, 69940, 32254, 93, 39182, 59007, 8219, 74569, 198473, 28333, 188,
    109800, 51450, 31672, 203185, 33454, 28343, 70063, 20872, 81947, 8478, 59239, 8571, 223963,
    31891, 51867, 85130, 25416, 109876, 400, 198530, 204100, 82262, 59131, 145143, 79831, 45771,
    70083, 138142, 51435, 157545, 130477, 20829, 217040, 39349, 48401, 26326, 52648, 38877, 21439,
    120646, 59655, 122003, 48012, 50791, 109897, 123609, 174826, 193971, 104457, 36479, 145396,
    84835, 206339, 71068, 22958, 36570, 173772, 100426, 21153, 75087, 204645, 9298, 70713, 59860,
    31944, 80808, 121731, 203247, 9429, 36580, 116228, 76137, 9117, 863, 60412, 213549, 9784,
    154632, 168767, 168385, 9848, 138197, 221593, 59936, 181585, 27657, 52863, 118250, 145086,
    9727, 84826, 196323, 10020, 47993, 9934, 151054, 9960, 1353, 144177, 20923, 156699, 205901,
    52206, 25945, 266593, 31955, 79929, 129690, 163203, 79858, 9676, 224203, 54248, 207726, 52847,
    151087, 3125, 208006, 185745, 151809, 108800, 294525, 216386, 189217, 145834, 144202, 224257,
    33761, 102863, 49996, 77420, 151868, 124016, 179057, 82491, 77195, 50041, 83499, 85659, 92569,
    179221, 135396, 213104, 118349, 207391, 304941, 206781, 246226, 301203, 182081, 80309, 71898,
    104232, 232072, 141298, 168448, 131166, 198902, 198917, 185075, 72559, 74916, 54267, 22272,
    156724, 219335, 168952, 72604, 21895, 204172, 121453, 71299, 280429, 222718, 157806, 256534,
    54454, 248601, 300995, 180272, 94653, 219557, 231828, 100395, 72673, 23240, 217281, 191257,
    94560, 112095, 112101, 120717, 182278, 23414, 100817, 158534, 118763, 108939, 158039, 142303,
    182174, 263789, 208532, 12176, 13265, 237806, 29871, 2720, 4012, 22621, 131516, 55347, 13915,
    61676, 62544, 112373, 26917, 117410, 151687, 112533, 213630, 48693, 207732, 141337, 204964,
    53153, 85778, 3321, 2181, 223067, 53565, 46064, 131589, 172030, 10661, 10689, 10711, 53711,
    30261, 268551, 55854, 138408, 179270, 204777, 34122, 137841, 182117, 135440, 229388, 131649,
    37423, 166753, 251935, 172538, 169396, 55019, 124709, 32074, 80688, 34310, 166231, 142721,
    248828, 206140, 214460, 93748, 143843, 152255, 83744, 63886, 256054, 105255, 107936, 257004,
    108876, 232478, 32533, 165545, 124948, 4375, 107985, 111177, 222462, 131738, 82322, 97596,
    271909, 237009, 147270, 158135, 130017, 193744, 40365, 155356, 41030, 86096, 100998, 142573,
    55494, 122221, 72316, 55635, 164029, 23712, 101710, 151409, 129943, 213652, 128303, 157781,
    257631, 63091, 116515, 172437, 212597, 23334, 199572, 185189, 117135, 2592, 86935, 163676,
    37447, 143139, 53918, 147040, 3936, 23508, 197648, 224785, 77626, 13928, 229601, 236170,
    97382, 193358, 130581, 109474, 224898, 304304, 146448, 124801, 93765, 137286, 104915, 26988,
    111969, 62849, 208369, 12829, 94717, 246180, 199774, 63977, 13752, 199472, 222419, 214481,
    63318, 152316, 12665, 241992, 146556, 54108, 54125, 118369, 211978, 175836, 235094, 47811,
    41598, 305955, 261691, 305136, 214550, 218289, 296946, 64136, 269390, 219755, 14159, 158956,
    35759, 175883, 321905, 223126, 87489, 261769, 269464, 245814, 237140, 87593, 175944, 261817,
    64427, 82130, 30796, 303832, 141828, 5243, 205226, 200174, 214761, 109075, 252560, 250043,
    190014, 311624, 274390, 280549, 166249, 147755, 283481, 256066, 237152, 281714, 317064,
    319505, 132555, 167472, 314570, 147840, 105980, 314307, 139431, 145050, 209005, 193870,
    304563, 147893, 264057, 109215, 109679, 78428, 109692, 244882]
private theorem eq15c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 1, -2) (1, 1, 0)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [65207, 317535, 291755, 176338, 42338, 305173, 301114, 188593, 148112, 232974, 204380, 23897,
    193880, 225704, 186518, 292596, 259456, 179528, 174110, 191854, 87945, 316561, 319686, 93180,
    316589, 139638, 24089, 176519, 15200, 160009, 209285, 310233, 170133, 176600, 266957, 106540,
    286114, 245202, 200858, 160216, 256749, 15432, 66205, 166985, 197260, 15492, 244129, 160340,
    112895, 186791, 262127, 133277, 317985, 94334, 42893, 238249, 306981, 276830, 266218, 125839,
    6319, 266441, 6324, 298402, 33395, 240347, 298154, 294023, 133446, 120904, 302371, 209533,
    43318, 300778, 122770, 265707, 43366, 282712, 43411, 193037, 276897, 261432, 190845, 277710,
    289374, 50472, 277521, 296241, 250612, 323860, 311076, 313480, 235617, 237244, 260820, 317640,
    126226, 297159, 250869, 43869, 250911, 250923, 56808, 16308, 267300, 316982, 149181, 238648,
    157197, 201490, 117727, 245038, 266513, 315318, 247093, 308861, 305539, 161112, 16528, 89108,
    270085, 304761, 170947, 308867, 251164, 189511, 217645, 209948, 57106, 134184, 189531, 275250,
    311147, 114139, 259171, 279176, 161488, 292274, 288330, 318318, 317691, 7465, 233943, 317703,
    317736, 306382, 50535, 283421, 281088, 203957, 114392, 161625, 243141, 270276, 140894, 189536,
    215647, 89891, 134421, 241291, 17062, 210124, 44322, 308948, 205652, 197390, 294057, 74028,
    291196, 114582, 317774, 315612, 260228, 230047, 295463, 17280, 316999, 134525, 127028, 312030,
    170996, 305732, 44538, 31309, 153564, 179887, 303276, 222288, 255597, 296830, 304103, 68340,
    316936, 17627, 300991, 34839, 284074, 90151, 57819, 301431, 215682, 271855, 165000, 295082,
    90251, 295129, 137918, 78816, 130301, 210348, 68553, 234256, 318111, 255748, 161956, 255775,
    94084, 162033, 267738, 101895, 322221, 115076, 326589, 219064, 300107, 321153, 115140, 213277,
    179939, 38462, 312349, 317284, 74207, 319301, 284714, 18405, 213813, 241528, 180004, 215888,
    327343, 258584, 304172, 268978, 312072, 68974, 165264, 162468, 281288, 270794, 44947, 213430,
    321699, 221251, 257365, 101410, 162595, 45176, 181485, 239151, 300234, 74239, 287478, 313203,
    115383, 324447, 74263, 289760, 45285, 115496, 127802, 162743, 294966, 19387, 25051, 245785,
    327359, 107180, 282420, 19395, 292499, 213898, 248538, 227852, 180174, 285987, 173577, 46963,
    298595, 306208, 165344, 273367, 156248]
private theorem eq15c450 : m15c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 1, -2) (1, 1,
  0) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 1, -2) (1, 1, 0)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [81883, 81895, 39165, 51565, 25234, 20205, 58961, 20322, 165445, 203141, 25312, 154532, 217024,
    192678, 76694, 32694, 20250, 144386, 25779, 109817, 207703, 204289, 82202, 32312, 207890,
    31790, 50815, 31752, 115903, 50760, 108582, 59223, 376, 244575, 203224, 198566, 193233,
    121989, 214142, 35532, 744, 190979, 92479, 51981, 120002, 9648, 157577, 33534, 168355, 21487,
    45750, 32672, 47306, 59375, 190691, 85365, 181852, 94171, 52310, 185593, 25661, 39262, 100263,
    80533, 207809, 102623, 217460, 33271, 9205, 76844, 92531, 91302, 95988, 31923, 241887, 204572,
    110249, 110161, 118620, 59261, 192761, 245993, 9218, 217975, 52913, 39538, 218191, 102591,
    273759, 184468, 9686, 74863, 38806, 28617, 138238, 82660, 80491, 166627, 100721, 198627,
    80239, 1269, 116057, 1897, 52440, 38728, 138512, 86145, 79873, 146805, 70755, 85617, 154801,
    168829, 116120, 249776, 258738, 279285, 169202, 175235, 21722, 265279, 92512, 32934, 218219,
    265550, 82443, 174856, 157913, 100530, 53653, 199204, 38843, 242165, 116672, 217676, 184090,
    116783, 60117, 70812, 110375, 1592, 1375, 214183, 60699, 246203, 207360, 144316, 60834, 72515,
    288966, 92506, 100483, 131406, 95284, 192785, 146744, 221719, 144474, 53295, 280450, 93440,
    230978, 224323, 241943, 10557, 228403, 146961, 11319, 219612, 29705, 80687, 122475, 217171,
    53944, 167243, 55260, 87014, 194095, 30509, 37065, 4117, 141611, 75539, 22714, 37627, 138726,
    236964, 158671, 37645, 241680, 141647, 301850, 105329, 72984, 154405, 297720, 14014, 158438,
    169128, 249846, 83868, 63567, 63705, 145544, 48476, 118160, 168072, 218253, 172156, 85770,
    157839, 29046, 120290, 26740, 194438, 96981, 175455, 30282, 157964, 189250, 231299, 188348,
    112305, 208655, 246106, 100925, 12192, 212638, 194257, 102945, 232402, 55082, 63821, 26785,
    22602, 276537, 55183, 63825, 103335, 158598, 179121, 80944, 191376, 254068, 137261, 22666,
    72162, 135470, 12430, 117308, 158400, 249813, 13461, 197104, 137958, 102158, 22742, 97500,
    152532, 156525, 242227, 109495, 249864, 138827, 37732, 12675, 41064, 253846, 206684, 265582,
    138460, 155374, 286273, 81189, 135386, 23738, 286574, 225128, 282569, 214604, 225191, 269408,
    87504, 93920, 316900, 142932, 311416, 91819, 239565, 64508, 64531, 186311, 14575, 98221,
    307738, 214856, 238084, 159554, 104306, 186508, 301701, 290942, 272534, 184656, 223188,
    191803, 297762, 307809, 42476, 292629, 159803, 291978, 172774, 308615, 321569, 94299, 297017,
    311773, 47543, 125396, 228485, 102249, 269584, 92653, 42660, 125502, 207259, 273581, 297866,
    180488, 76397, 113097, 236344, 240522, 276857, 32634, 325963, 317587, 269877, 130540, 172996,
    223547, 140434, 223771, 16161, 246920, 261129, 312303, 67383, 273819, 195931, 195939, 46833,
    294127, 325525, 293830, 295760, 122996, 307647, 312091, 304902, 245335, 322332, 49340, 108454,
    273314, 251624, 305929, 202991, 156193, 45436, 231869, 150436, 19712]
private theorem eq16 : m15 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [69882, 22, 35154, 92299, 27325, 74549, 47155, 69934, 92699, 35183, 49813, 79159, 51653, 102649,
    36458, 198450, 115782, 192649, 100214, 93317, 243891, 74633, 184920, 79200, 48104, 91177,
    51851, 82947, 218654, 277666, 92306, 115919, 74797, 39374, 245971, 26053, 197212, 145955,
    143109, 47793, 120590, 111952, 25405, 175137, 1260, 35629, 1532, 96205, 71697, 28745, 219327,
    108817, 311373, 22241, 268533, 137243, 141378, 268751, 248096, 224343, 171902, 61646, 34334,
    33924, 77321, 111814, 41470, 235589, 22056, 83341, 11597, 271929, 257837, 65065, 218846,
    273410, 257942, 326231, 241204, 126432, 279137, 127766, 301582, 307451, 253648]
private theorem eq17 : m16 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 7, -8) (1, 1, 0) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [74549, 35183, 69934, 79159, 92306, 115782, 198450, 192649, 51649, 100214, 25815, 59428, 109358,
    21407, 91177, 51855, 82834, 253518, 110019, 20727, 198420, 39374, 115919, 217492, 36629,
    74633, 150821, 21003, 123840, 52223, 289004, 29494, 28452, 175137, 204553, 80370, 26053,
    205879, 1532, 102659, 28626, 108602, 123863, 277666, 223393, 86138, 555, 277748, 240082, 1260,
    27695, 75967, 145947, 145955, 143763, 46004, 143109, 311373, 22241, 189055, 241365, 248100,
    206785, 224343, 86280, 78117, 63345, 120752, 97476, 27945, 87093, 25405, 153982, 92389, 59730,
    85447, 128315, 85588, 71697, 156508, 71758, 221613, 10943, 154086, 111263, 261532, 269054,
    172422, 199798, 54730, 232229, 72041, 72788, 2794, 62388, 55412, 219483, 2831, 47793, 158426,
    199319, 33924, 62718, 40981, 46433, 41470, 86736, 246397, 112655, 245495, 236808, 137449,
    254220, 274465, 65065, 82551, 307020, 160600, 252906, 327364, 326231, 294671, 18006, 223657,
    69139, 234455, 255864, 294471, 307451]
private theorem eq18 : m16 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 5, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [69882, 74537, 75791, 28302, 35154, 69934, 78, 45726, 35183, 49813, 198450, 92306, 100214,
    51653, 92699, 108752, 280352, 36458, 100255, 21407, 35842, 91177, 230831, 173473, 346, 27285,
    74633, 71189, 123840, 206749, 74797, 142845, 39581, 1532, 46195, 96205, 213635, 145955, 77407,
    26676, 224343, 51048, 26992, 115919, 231895, 224154, 39589, 21107, 1260, 145637, 35629, 70443,
    59730, 183664, 22160, 207992, 197212, 145947, 219327, 205951, 311373, 22241, 268533, 2104,
    253963, 94480, 137243, 241365, 96313, 101772, 131572, 54552, 151579, 11451, 61646, 63401,
    193498, 158681, 77321, 111814, 97476, 120590, 41470, 111952, 83341, 158457, 11597, 83879,
    199415, 257942, 257989, 294671, 167072, 255785, 104362, 267843, 101475]
private theorem eq19 : m16 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 7, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [74537, 74549, 36331, 78, 198450, 25769, 76742, 51577, 33430, 25815, 59428, 80208, 25379,
    100255, 280352, 110019, 59113, 82834, 221580, 91177, 102649, 204553, 71189, 39595, 70683,
    180353, 346, 27285, 217492, 36629, 144414, 70888, 22160, 76980, 35629, 183664, 230831, 145951,
    1712, 289004, 268533, 555, 96205, 123863, 277666, 46004, 141459, 143109, 102878, 22241,
    189047, 277432, 26676, 189337, 36875, 241424, 80654, 120752, 83879, 87138, 26992, 231895,
    240082, 39581, 21107, 208109, 145637, 212092, 46195, 70443, 237033, 94473, 197212, 212508,
    75967, 167159, 219327, 190611, 76194, 10943, 2104, 241365, 249292, 35703, 237609, 204680,
    151579, 169302, 158214, 172422, 163607, 163450, 2794, 87333, 219483, 61646, 152406, 185954,
    4363, 107729, 111814, 97476, 120590, 246397, 103526, 87093, 78260, 271929, 252533, 172640,
    315760, 34476, 208773, 125160, 109120, 314696, 254299, 188582, 225542, 65740, 176575, 82551,
    92049, 309627, 67195, 255785, 104362, 210409, 18889, 49326, 273690]
private theorem eq20 : m16 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 5, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [36315, 81895, 27233, 74549, 79159, 20205, 58961, 25345, 165445, 154532, 27297, 33430, 8186,
    35532, 144386, 109817, 32694, 59113, 85107, 25379, 82202, 204289, 346, 192678, 76694, 31790,
    207711, 32312, 36629, 185593, 28452, 217492, 376, 231895, 744, 240104, 47145, 104155, 20727,
    28537, 76844, 207890, 188272, 555, 223597, 92479, 85367, 217460, 217076, 59375, 31752, 157522,
    204553, 136655, 217975, 28807, 32672, 150821, 123863, 166060, 94169, 80370, 70888, 85447,
    163289, 203335, 212092, 47430, 70812, 116057, 20851, 123840, 110249, 60285, 100307, 21674,
    102601, 36640, 277666, 50837, 154341, 110019, 61954, 192761, 70755, 47295, 1536, 52913, 39538,
    151193, 52440, 75967, 192785, 3420, 172261, 75374, 54445, 282837, 223383, 258783, 70660,
    168072, 80873, 146805, 94639, 122087, 120062, 206078, 85887, 110837, 169011, 204680, 36875,
    30509, 208109, 100341, 128315, 241237, 116120, 212508, 95284, 77213, 53295, 230978, 61324,
    61092, 208150, 219434, 224323, 156769, 241424, 169302, 289874, 112140, 80659, 173994, 78035,
    231299, 34162, 87216, 91662, 53972, 175472, 194095, 2794, 87333, 199287, 219483, 214499,
    22666, 97476, 219514, 263218, 154405, 86736, 242227, 87093, 138867, 4686, 52684, 92389, 85344,
    237033, 1375, 110564, 85740, 147479, 53349, 197003, 83048, 11148, 154694, 80610, 53653,
    189337, 75416, 212134, 138586, 138592, 131631, 116549, 83586, 237119, 53775, 2539, 54962,
    188348, 208655, 249415, 63821, 193369, 167243, 105208, 166582, 103005, 254070, 55412, 2831,
    123677, 34334, 131714, 287189, 158657, 285964, 22742, 128468, 139035, 14014, 46433, 164010,
    86084, 199727, 246397, 12675, 120814, 37134, 286273, 63574, 72320, 87138, 146655, 252533,
    4718, 223990, 196636, 250487, 76397, 278447, 24299, 298177, 43426, 157130, 113301, 326400,
    311111, 223763, 126247, 67195, 313311, 252906, 261129, 303999, 155815, 67383, 177395, 215359,
    226680, 299952, 170931, 277007, 307128, 7215, 312747, 228669, 190180, 138087, 38266, 270289,
    17013, 38272, 135720, 267460, 187652, 293601, 326559, 288751, 234070, 7775, 264659, 38309,
    149543, 149567, 237361, 255619, 212057, 304116, 280191, 187879, 294229, 202135, 318999, 17716,
    216761, 195931, 195939, 300067, 210409, 18126, 317342, 115214, 101337, 270708, 271666, 326169,
    68921, 314130, 106860, 165294, 162533, 270840, 247651, 81833, 294467, 150442, 150504]
private theorem eq21 : m15 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 1, -4) (1, 1, 0) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [81887, 39165, 25234, 28297, 25312, 51565, 35183, 109358, 190979, 154523, 153982, 51981, 21487,
    52223, 39260, 277748, 76723, 92531, 74863, 38728, 80491, 77918, 27695, 85631, 218219, 265550,
    157913, 230373, 100530, 228403, 38827, 224343, 86280, 4117, 169128, 20358, 116783, 26053,
    28731, 145536, 1897, 1592, 28617, 154086, 79873, 82443, 93440, 224446, 237528, 41242, 199204,
    40561, 120290, 146961, 173876, 147008, 269054, 80687, 86028, 55082, 103335, 87014, 37065,
    194328, 137261, 141611, 72984, 40981, 158438, 41470, 211932, 94724, 81189, 12929, 196603,
    276857, 33093, 269877, 192136, 318604, 140434, 292770, 234455, 288591, 45436, 231869]
private theorem eq22 : m21 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 3, -8) (1, 1, 0) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [28297, 8107, 115799, 25234, 49822, 25312, 51577, 20348, 25487, 142199, 76656, 392, 52121,
    150839, 115919, 25565, 141193, 59261, 153982, 171814, 154527, 26344, 76742, 221, 277981,
    20358, 60460, 76723, 59223, 51855, 190979, 70952, 70598, 52223, 39226, 118181, 25447, 277748,
    85631, 228258, 62008, 263192, 29080, 51827, 1513, 77918, 23018, 120402, 2237, 252722, 119112,
    204746, 155238, 230373, 100530, 41242, 228403, 38827, 40561, 34080, 212621, 96458, 63212,
    143155, 194328, 158625, 81189, 247957, 26061, 28731, 110375, 85600, 213485, 79873, 207359,
    286544, 119865, 173931, 71859, 71428, 146175, 119018, 120290, 173876, 182036, 80654, 118722,
    96956, 96960, 141551, 189250, 86028, 34225, 245137, 63839, 147594, 40977, 104866, 72268,
    72280, 81152, 94732, 124843, 196603, 113256, 201538, 197515, 164849, 255117, 285600, 300516,
    243068, 255127, 231245, 17447, 327388, 27123, 90218, 171334, 210485, 127416, 285130, 156211,
    231869]
private theorem eq23 : m21 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 1, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [74537, 198450, 78, 25312, 51577, 25769, 32302, 59075, 27285, 91177, 74597, 36331, 20250,
    109831, 129304, 203143, 354, 392, 59223, 102649, 25661, 59261, 190979, 150941, 100255, 59931,
    21487, 76742, 100721, 70850, 136223, 240064, 39595, 85498, 45816, 9218, 198714, 198627,
    145536, 48476, 74863, 85617, 154801, 212117, 206514, 35932, 25447, 1513, 116783, 92531,
    145637, 35629, 70683, 46195, 1301, 21379, 151322, 1897, 110161, 82660, 197460, 277432, 82443,
    208057, 219348, 3561, 63081, 228403, 169035, 289014, 27862, 11286, 138570, 189242, 169357,
    63803, 100925, 4117, 81189, 141193, 203224, 33196, 1269, 9686, 165707, 76115, 94473, 138238,
    80449, 10943, 79873, 118326, 135868, 144099, 252722, 2329, 152084, 2449, 156955, 249616,
    199204, 38827, 184072, 86280, 146961, 80654, 158214, 34094, 213555, 97035, 191335, 189250,
    41298, 100908, 3816, 4909, 87242, 194257, 213586, 121758, 53944, 93703, 242164, 249185, 37065,
    117308, 185945, 197104, 278100, 111814, 72976, 237004, 109495, 155377, 12956, 179647, 309627,
    140434, 292770, 305527, 164843, 243068, 235926, 114264, 7677, 89982, 149696, 228721, 114825,
    204025, 141076, 304135, 308067, 297448, 211779, 325525, 18889, 300218]
private theorem eq24 : m21 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 3, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [58934, 47072, 28297, 8107, 25234, 115799, 228161, 25769, 166045, 32302, 49822, 78, 20348,
    76656, 221, 354, 59075, 52121, 392, 20290, 190979, 142199, 74597, 76723, 109831, 198627,
    47339, 141193, 118181, 277748, 211156, 45816, 131098, 29137, 239422, 119112, 39226, 51827,
    1513, 26061, 92531, 70683, 21400, 228258, 70598, 70850, 212305, 144099, 252722, 152084, 38827,
    86280, 152212, 30227, 80654, 169128, 138815, 49117, 203224, 25447, 115903, 96250, 28731,
    197460, 207982, 85498, 82684, 11027, 207359, 119865, 173931, 119018, 199204, 34080, 213555,
    96960, 237093, 169357, 86028, 40283, 83711, 93703, 26844, 97500, 152515, 72268, 81152, 211932,
    109495, 103526, 276790, 108654, 179647, 318604, 130821, 309627, 16274, 272910, 272916, 235926,
    308909, 89982, 228721, 90218, 304135, 262809, 18377, 134897, 325525, 300218]
private theorem eq25 : m21 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 1, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [38, 27252, 25234, 20205, 78, 27274, 198450, 20322, 136944, 165445, 36331, 59036, 32694, 76742,
    25769, 203141, 32302, 51603, 20254, 204289, 8279, 129782, 25379, 217024, 31752, 109831, 82202,
    207888, 27285, 217460, 183654, 50760, 144386, 109788, 231895, 91177, 109817, 115839, 51879,
    95131, 104155, 185593, 203224, 28520, 94169, 280352, 45746, 32672, 141193, 240082, 59075,
    47306, 223597, 204553, 555, 51981, 144414, 245616, 59375, 21350, 70683, 168363, 198714, 70888,
    91302, 183664, 235873, 115974, 39589, 198627, 212092, 25959, 154801, 31923, 80533, 230831,
    39457, 21107, 94473, 28745, 145506, 102623, 273759, 80208, 47130, 45816, 203335, 48476, 70443,
    95988, 272328, 110212, 59931, 9588, 118620, 71189, 192761, 9218, 9540, 184468, 96205, 213635,
    85617, 38806, 104475, 71016, 130489, 204572, 137985, 197212, 207964, 50837, 82684, 110019,
    142845, 116783, 46195, 145544, 165707, 76115, 212514, 1375, 28617, 102591, 237484, 9873,
    76797, 218253, 166627, 268533, 94480, 92531, 39538, 45955, 36640, 168072, 36138, 145947,
    185699, 141459, 175209, 190718, 86145, 53406, 157913, 85852, 208057, 212125, 206514, 156955,
    110837, 119005, 101772, 26676, 228403, 53653, 199204, 219440, 80654, 26740, 163450, 213586,
    2915, 63567, 48559, 184090, 21366, 35629, 60117, 52913, 755, 123840, 212508, 214183, 246203,
    207360, 131354, 46004, 248783, 219327, 204437, 21722, 1712, 131406, 189047, 95284, 10943,
    143064, 158184, 79873, 146805, 94639, 172261, 61092, 2329, 35932, 206078, 2449, 96313, 35703,
    36875, 55785, 289014, 254014, 158214, 163547, 71503, 29705, 80883, 97084, 11451, 72726, 53844,
    230764, 63803, 3816, 87242, 72831, 2710, 276537, 167243, 30483, 30509, 26844, 4117, 199108,
    213709, 138726, 236964, 278100, 116672, 107729, 46173, 11597, 108654, 207209, 72320, 26992,
    21674, 145637, 1269, 47408, 1301, 102816, 118164, 222637, 156659, 167159, 39905, 72433,
    221603, 172156, 138908, 32934, 144617, 197003, 93440, 230978, 229495, 229507, 11138, 252722,
    203581, 271451, 116461, 63085, 241361, 154720, 157839, 111263, 21949, 29046, 111265, 54552,
    249292, 151579, 96236, 154749, 86280, 214314, 208447, 122563, 122582, 96981, 29673, 219456,
    175451, 36952, 248810, 231299, 87216, 213695, 112305, 188475, 22602, 121758, 206431, 103335,
    175472, 55189, 101732, 48677, 194095, 63856, 138683, 37065, 254068, 87333, 137261, 121765,
    49016, 135470, 37612, 117308, 158400, 249813, 4255, 22714, 37625, 197104, 137958, 4281,
    266683, 61753, 111814, 206684, 13586, 158457, 83879, 78260, 271929, 87398, 81189, 199415,
    172640, 12956, 318816, 237899, 34476, 225191, 208773, 109620, 316900, 125160, 142932, 311416,
    105746, 239565, 208910, 293074, 282578, 14575, 249212, 276395, 314696, 254299, 188582, 282802,
    296126, 147977, 104306, 322896, 186508, 272534, 311773, 102249, 317892, 250302, 88267, 181604,
    223990, 125766, 76397, 128532, 209493, 297090, 325963, 326330, 241056, 6812, 16274, 277843,
    170721, 286838, 133878, 243068, 67844, 309671, 306064, 89541, 114264, 323075, 223253, 138087,
    267460, 187652, 315059, 326559, 189614, 168327, 38309, 206932, 217427, 319315, 68425, 301443,
    236777, 178007, 255785, 104362, 81697, 212829, 288093, 58348, 106762, 251445, 294250, 127475,
    58556, 297448, 247586, 310847, 35425, 325525, 295760, 18889, 241162, 122996, 49326, 322332,
    49340]
private theorem eq26 : m15 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 3, -4) (1, 1, 0) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [81883, 28302, 75791, 39165, 51565, 38703, 206549, 25316, 45726, 58961, 49813, 145160, 50815,
    85318, 51911, 108752, 108582, 33534, 110161, 52177, 154532, 32312, 35532, 100214, 59261,
    33296, 74797, 21487, 9648, 182012, 198566, 224154, 52826, 116120, 38728, 145955, 193498,
    51048, 33271, 247947, 100263, 52411, 39581, 21134, 25691, 224121, 116057, 52486, 1592, 168829,
    52440, 207992, 1935, 77407, 168382, 205951, 76194, 231996, 199443, 92762, 38843, 219612,
    141396, 129007, 246106, 232402, 217171, 53944, 63401, 13461, 83341, 265582, 254220, 125396,
    132996, 300670, 279605, 250337, 281859, 248458, 56866, 294671, 267843, 101475]
private theorem eq27 : m26 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 7, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [36315, 81883, 39165, 79159, 28302, 8244, 51577, 45726, 59113, 47080, 58961, 154532, 49813, 376,
    52177, 32312, 76844, 110161, 36629, 138238, 21487, 219612, 74597, 100263, 151322, 52440,
    116120, 100307, 10965, 82443, 204680, 38827, 146961, 31852, 141396, 138570, 212145, 129007,
    34162, 21959, 53944, 83711, 12392, 141611, 72895, 87138, 300670, 160237, 279605, 250351,
    196603, 317587, 113301, 304135, 312234, 285775]
private theorem eq28 : m26 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 5, -8) (1, 1, 0) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [81883, 28302, 28286, 75791, 39165, 47080, 206549, 8244, 45726, 38703, 49813, 32658, 59113,
    85318, 145160, 20216, 108752, 35532, 35551, 51911, 190701, 224136, 52177, 20539, 74797, 70900,
    52826, 168829, 165822, 219604, 72895, 51048, 28494, 74599, 33271, 247947, 224154, 52411,
    247956, 47339, 47295, 198775, 21134, 224121, 52486, 151322, 207992, 100307, 21487, 205951,
    76194, 10965, 228888, 199443, 92762, 38827, 38837, 141396, 138570, 232402, 53944, 93703,
    63401, 77706, 12467, 4363, 55442, 265582, 98073, 254220, 164520, 250337, 248458, 56866,
    238637, 307405]
private theorem eq29 : m26 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [36315, 81883, 79159, 28302, 32658, 8244, 207118, 51577, 45726, 59113, 32312, 47080, 58961,
    8606, 85318, 154532, 206549, 241811, 392, 28494, 211156, 110193, 85558, 23292, 36629, 155077,
    27564, 47430, 128315, 241237, 154667, 10965, 199443, 38827, 261597, 34094, 141396, 204858,
    21959, 83711, 72895, 77706, 29939, 55442, 87138, 196603, 302045, 43481, 293830, 285775]
private theorem eq30 : m26 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [36315, 38, 27233, 58934, 79159, 78, 198450, 25373, 136944, 36331, 203143, 154532, 58961, 32302,
    76742, 145135, 25769, 51603, 28494, 59113, 346, 354, 144386, 32312, 59075, 8186, 115839,
    141193, 185595, 36394, 79670, 52121, 82194, 25379, 36629, 241811, 32694, 109831, 245616,
    27285, 8244, 20250, 231893, 91177, 392, 240082, 74597, 223597, 204553, 85136, 212092, 115974,
    150941, 211156, 240064, 273759, 100307, 76844, 47430, 33979, 230831, 104155, 198627, 110193,
    163289, 94169, 203224, 46179, 151193, 38806, 82982, 52440, 207964, 257317, 189863, 203335,
    21107, 1301, 85344, 21400, 137059, 241237, 9409, 9572, 197460, 75358, 75374, 25447, 33196,
    192761, 145674, 39595, 45816, 21674, 198714, 91302, 70683, 46195, 21379, 52536, 123840, 36138,
    82684, 53349, 144099, 94639, 61954, 172261, 206514, 282837, 11286, 169302, 152212, 80654,
    11409, 131631, 173994, 249185, 52684, 1513, 70888, 27564, 224121, 76115, 9873, 110019, 77064,
    207359, 239422, 11148, 252722, 61092, 35932, 174920, 63081, 96313, 91565, 169035, 86858,
    229556, 171916, 30227, 158214, 138570, 37370, 12000, 80667, 191335, 100908, 232144, 2710,
    83711, 166582, 182298, 2794, 236088, 22666, 117300, 199382, 146655, 96250, 21366, 208109,
    145637, 70660, 47339, 102816, 240804, 128315, 10943, 10965, 155185, 135937, 80873, 120062,
    203581, 23058, 206637, 271451, 2372, 206078, 223383, 154724, 119005, 101772, 249616, 53653,
    199204, 38827, 184072, 86280, 100572, 31852, 71503, 34094, 80883, 97035, 112174, 169357,
    180966, 41298, 87216, 3816, 124357, 21959, 12248, 63277, 225000, 175472, 107858, 282756,
    50225, 103005, 83187, 146369, 26844, 2831, 37612, 197104, 152406, 278100, 151633, 23598,
    158657, 111814, 22742, 147364, 286273, 108654, 72320, 87138, 5103, 321830, 250302, 160237,
    253414, 135891, 316159, 318940, 267096, 56315, 223990, 196603, 302045, 311014, 76397, 128532,
    325963, 140168, 56667, 215211, 326330, 189422, 157130, 43481, 193397, 241089, 140325, 292770,
    16274, 305527, 215359, 170901, 187466, 7215, 235926, 283471, 260882, 38266, 275386, 135720,
    267460, 201764, 315081, 50612, 294229, 165054, 18006, 81697, 304135, 74166, 317342, 262809,
    270708, 227388, 181403, 310847, 211779, 325525, 27165, 18889, 265364]
private theorem eq31 : m15 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 1, -4) (1, 1, 0) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [207118, 165445, 27274, 204289, 27297, 47080, 25345, 166045, 59036, 31752, 183654, 8606, 20205,
    51981, 217492, 376, 59375, 48476, 31790, 157522, 100263, 116783, 145544, 70443, 1897, 237484,
    50837, 102623, 109817, 85107, 744, 32672, 151322, 85365, 130489, 204572, 137985, 123863,
    59931, 208057, 54445, 228403, 55785, 289014, 249415, 87242, 4060, 71189, 92389, 184468, 36640,
    10954, 135868, 197003, 146805, 212125, 241361, 204680, 185095, 11886, 214314, 138592, 163450,
    212145, 63803, 194257, 206431, 63856, 254068, 34334, 63567, 81189, 252533, 199415, 300670,
    231064, 228669, 7677, 326559, 189614, 301443, 178007, 18126, 288093, 296807, 314130, 106860,
    99351, 298817, 305054, 293830]
private theorem eq32 : m31 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 3, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [81895, 207118, 115799, 74549, 165445, 121, 47072, 27297, 51558, 49822, 25345, 166045, 221,
    85107, 188272, 8606, 20290, 118181, 144172, 107498, 102623, 31790, 157522, 28731, 59925,
    70598, 50837, 212305, 8558, 745, 32672, 51827, 102663, 147479, 3420, 163915, 49117, 109788,
    39226, 92389, 100721, 121694, 50022, 100341, 198686, 35897, 52636, 85365, 85447, 85600,
    123863, 228258, 163259, 76808, 135870, 54479, 247983, 214314, 212145, 54962, 101779, 53972,
    2888, 252533, 7677, 90218, 141076, 162121, 18126, 162359, 314130]
private theorem eq33 : m31 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 1, -8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [207118, 58945, 27252, 165445, 32658, 47080, 27297, 59036, 121, 27274, 166045, 85318, 31752,
    8606, 118516, 45726, 33228, 51981, 59373, 51879, 8558, 667, 116783, 207305, 70443, 272328,
    237484, 228886, 35318, 109817, 745, 32672, 144172, 121694, 137985, 50837, 77963, 208057,
    55789, 289014, 87242, 109788, 50022, 145544, 198686, 35897, 36640, 59931, 102623, 135870,
    197003, 146805, 212125, 175620, 86232, 219440, 185095, 111360, 208445, 141396, 163450, 97084,
    101779, 206431, 51389, 254068, 135470, 63567, 26992, 199415, 231064, 235312, 50594, 90473,
    99351, 311259]
private theorem eq34 : m31 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [20120, 81895, 207118, 115799, 58945, 25255, 60, 47072, 49822, 27274, 121, 45681, 20512, 27252,
    221, 51558, 118181, 25345, 59036, 31790, 52021, 35901, 8606, 212305, 131909, 8558, 745, 51827,
    198686, 137985, 237484, 123863, 80856, 3420, 163915, 49117, 109788, 85107, 121694, 50022,
    70924, 207305, 59925, 163259, 76808, 224336, 184351, 35318, 101779, 87242, 199255, 53972,
    2888, 111206, 73051, 252533, 309380, 267290, 7679, 251348, 162359]
private theorem eq35 : m31 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [36313, 74549, 79159, 8107, 28297, 81895, 27233, 25345, 58961, 115799, 49822, 69940, 8186, 8219,
    32302, 154532, 25365, 203, 203185, 85107, 27440, 142199, 144386, 141193, 51647, 221, 346,
    76742, 231893, 39226, 70276, 59239, 207703, 51827, 32756, 118181, 47145, 135299, 52121,
    192669, 223597, 70390, 80370, 74678, 277748, 74638, 198607, 211156, 28558, 150839, 248236,
    85306, 70063, 217492, 25447, 21674, 70890, 107498, 151193, 9117, 207726, 28731, 102693,
    102663, 104164, 189853, 181857, 45816, 1513, 145396, 82615, 208109, 1353, 35897, 156835,
    52310, 196897, 35966, 239907, 82684, 100307, 25815, 1404, 60083, 130399, 36612, 36142, 138197,
    287166, 102908, 197460, 163291, 70598, 203335, 247957, 241237, 9572, 228258, 163259, 92389,
    116228, 70660, 240804, 128315, 118164, 71428, 152106, 52359, 21400, 151928, 156911, 147479,
    53349, 119865, 120062, 296861, 206627, 146144, 144202, 53653, 36570, 39595, 36770, 173931,
    61324, 3420, 61954, 94533, 165846, 213666, 300999, 169284, 129351, 261099, 71898, 30134,
    100530, 38827, 55797, 169302, 261597, 100572, 76090, 52684, 110503, 245118, 61010, 304941,
    71408, 173957, 281622, 80638, 120521, 189931, 119018, 111263, 245434, 120107, 102800, 295000,
    163915, 101806, 245137, 302792, 263439, 158625, 199094, 46416, 128468, 213615, 104201, 249904,
    81152, 12803, 63574, 77351, 49117, 72316, 37846, 116759, 12984, 269076, 237033, 77963, 230472,
    104678, 34094, 191337, 100834, 277950, 169357, 105061, 181017, 53806, 34162, 40609, 87216,
    93479, 237717, 30360, 12118, 34225, 232144, 12184, 279507, 53972, 124403, 197647, 143155,
    40283, 83711, 93720, 242164, 131516, 229436, 55412, 2888, 13981, 151687, 83816, 219514,
    104866, 12657, 164010, 151746, 155343, 138815, 96758, 246166, 276786, 41540, 94732, 252533,
    55741, 128338, 95541, 22527, 72015, 136325, 230943, 138913, 199517, 169578, 116549, 237093,
    242040, 188340, 12151, 76288, 241732, 212652, 117225, 117244, 194422, 40839, 107936, 50080,
    72847, 131714, 79293, 37627, 111686, 30535, 236964, 111717, 266683, 246276, 259672, 72280,
    151310, 156555, 154207, 307583, 83324, 87093, 117438, 218567, 37134, 87138, 259655, 259155,
    196603, 274707, 196636, 248449, 93190, 318020, 245835, 327407, 215159, 313542, 215185, 249018,
    43384, 246806, 302393, 326330, 140213, 189422, 316610, 78545, 117571, 50504, 193397, 6817,
    241089, 318036, 250612, 195124, 265338, 136007, 250839, 196706, 246967, 252904, 121858, 56808,
    272910, 181620, 273642, 67371, 126464, 92959, 252672, 215359, 126656, 89125, 113905, 164849,
    308893, 267452, 7374, 114139, 296666, 16859, 161449, 161488, 323232, 228685, 57405, 16956,
    238851, 44109, 126804, 306382, 306427, 317411, 281074, 7577, 179754, 44250, 281168, 35386,
    177533, 215647, 89891, 135720, 134454, 317435, 177596, 291196, 50612, 221001, 17318, 289610,
    128722, 170996, 89982, 155955, 157300, 34828, 24775, 153600, 114793, 282225, 263128, 316936,
    280191, 301062, 202066, 127166, 318055, 294229, 149847, 177952, 7996, 251348, 251361, 171179,
    256831, 161942, 58116, 165052, 18006, 255767, 197844, 38369, 326624, 262718, 99021, 102502,
    74166, 212841, 270611, 317342, 115200, 179939, 38448, 179954, 165163, 106785, 58407, 195985,
    326652, 18405, 127394, 241528, 327411, 58451, 210554, 192419, 325870, 296619, 68974, 202561,
    295695, 299570, 99398, 270794, 213430, 321699, 221251, 270840, 150056, 18856, 247651, 99611,
    74291, 316791, 81831, 150257, 282455, 90890, 248538, 244388, 174664, 45436, 234724, 19676,
    294467]
private theorem eq36c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -1, -2) (1, 1, 0)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [285827, 301595, 123092, 58696, 273464, 58730, 298864, 256514, 69716, 251844, 178792, 178807,
    211048, 19912, 100131, 118125, 276344, 79144, 19985, 228142, 135287]
private theorem eq36c450 : m36c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -1, -2) (1, 1,
  0) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -1, -2) (1, 1, 0)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [58934, 25234, 59007, 32254, 20290, 188, 33454, 232, 25487, 82194, 115919, 236038, 76656, 20348,
    192678, 32312, 404, 198473, 70337, 8571, 25565, 392, 165432, 92371, 32672, 154527, 51626,
    81947, 51851, 28458, 76723, 171814, 59113, 74597, 207914, 109864, 174826, 39752, 204553,
    188272, 52888, 277981, 31891, 36629, 82262, 59131, 9676, 47295, 31790, 26061, 1536, 76016,
    120646, 52536, 168399, 166060, 59140, 100341, 84835, 207982, 129103, 36785, 141251, 71068,
    102601, 39782, 1375, 20851, 80443, 277666, 163244, 9848, 75124, 110019, 151014, 212305, 9934,
    252722, 145834, 192761, 52393, 27657, 85344, 38877, 123863, 221528, 224203, 122087, 29254,
    62008, 156769, 142303, 229407, 37047, 146622, 185205, 96250, 1137, 217975, 294525, 199457,
    80873, 72604, 71859, 208150, 129421, 122373, 85917, 94653, 230373, 36875, 151290, 118722,
    261544, 103298, 3936, 143843, 139035, 40365, 96771, 104936, 204196, 86096, 208369, 147387,
    112656, 55557, 272273, 50884, 75045, 52648, 151087, 75087, 75967, 230831, 192785, 83499,
    29522, 11148, 172261, 80610, 223383, 219428, 146197, 173876, 109446, 219573, 78030, 96960,
    94231, 217527, 83586, 222641, 86911, 72095, 208532, 29871, 48956, 105192, 80939, 194095,
    147594, 50261, 62517, 294580, 32533, 152384, 165547, 285964, 175559, 83775, 107734, 158707,
    46433, 72268, 124551, 100998, 54125, 118369, 94717, 246180, 278344, 266218, 204395, 317383,
    81529, 311053, 157130, 274102, 6843, 296269, 259933, 327424, 128573, 295160, 250911, 160839,
    92187, 292967, 201538, 197515, 309344, 80330, 119413, 7217, 308909, 57268, 311147, 129572,
    293601, 189599, 234070, 221039, 284074, 57872, 327452, 273276, 18341, 127416, 18591, 150010,
    45176, 227852, 298992, 289812, 325783, 135187, 31641, 327465, 268178]
private theorem eq37 : m36 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -1, -4) (1, 1, 0) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [74516, 47072, 20096, 25302, 74569, 35856, 20205, 35532, 28562, 185593, 79852, 203362, 8340,
    51746, 45771, 70952, 263192, 198530, 94169, 92708, 9271, 109876, 223963, 109897, 76844,
    151098, 9243, 76137, 28807, 232099, 204746, 63839, 102642, 59189, 157554, 116782, 21439,
    26416, 116160, 2018, 77918, 257723, 286544, 23240, 80654, 213553, 72768, 29876, 86600, 131738,
    242227, 132007, 169144, 261386, 204289, 29080, 52793, 118250, 116120, 26128, 207359, 110837,
    104232, 208093, 182036, 208181, 23334, 11440, 189250, 158039, 107652, 63212, 80688, 222462,
    154405, 40977, 86736, 124843, 186978, 113301, 113425, 38309, 17447, 247410, 195939, 287010,
    210485, 285130, 285001, 267974, 293975, 69804]
private theorem eq38 : m37 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -1, -8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [74516, 25302, 35856, 115823, 228181, 35533, 28441, 20964, 82742, 79852, 185593, 745, 20520,
    51746, 70263, 70018, 75919, 1490, 198530, 185045, 206567, 8340, 109788, 20509, 288397, 59189,
    26344, 70952, 92708, 95199, 184932, 29080, 70538, 102642, 151098, 218203, 204625, 76808,
    29137, 102635, 23061, 156706, 116782, 110375, 85447, 198665, 163225, 9805, 168734, 28807,
    21835, 155246, 137792, 40561, 123992, 37379, 72768, 29876, 260426, 86600, 311605, 151728,
    253841, 41569, 154768, 157554, 33247, 92485, 118250, 116120, 21045, 21503, 141266, 198441,
    122400, 246226, 137103, 276509, 104671, 152214, 182036, 72689, 208181, 213553, 194287, 11440,
    158039, 63212, 80755, 79453, 232166, 154405, 97500, 40977, 147270, 203463, 190625, 54200,
    124843, 122667, 128507, 172961, 309558, 306042, 66577, 6511, 186978, 209558, 136885, 190844,
    113301, 293422, 316425, 235926, 38243, 73922, 238828, 119484, 234149, 295202, 187965, 215859,
    326589, 210485, 299254, 326169, 270723, 285001, 251705]
private theorem eq39 : m37 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -3, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [47072, 20096, 228161, 25769, 74569, 35856, 20161, 78, 354, 228181, 166045, 185593, 745, 45771,
    123609, 35532, 190979, 198530, 198627, 20509, 50022, 92708, 38806, 11011, 51450, 109876,
    223963, 109897, 47275, 26326, 206339, 47339, 76137, 82982, 131098, 886, 109788, 94169, 76844,
    70683, 22958, 21439, 21045, 121731, 50837, 70850, 85498, 28807, 3321, 121453, 138266, 80654,
    242227, 85130, 85447, 118250, 20923, 59925, 76808, 29137, 21835, 156724, 207359, 10183,
    104232, 152214, 23334, 80688, 93703, 29876, 222462, 77330, 124801, 158697, 97500, 311605,
    4494, 108654, 211972, 6511, 140325, 144926, 272916, 7215, 235926, 241291, 247410, 115023,
    161956, 287010, 304135, 262809, 284714, 304914, 203075, 69804]
private theorem eq40 : m37 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, -1, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [47072, 20096, 154022, 228161, 51558, 35856, 115823, 25255, 354, 8333, 82742, 35533, 20520,
    70018, 51746, 223963, 745, 8340, 79852, 79256, 185045, 1490, 28433, 109788, 184932, 198530,
    20509, 20393, 190979, 293029, 92708, 38806, 47275, 151098, 70683, 82980, 121731, 41216,
    156706, 94169, 102642, 116782, 22158, 9243, 211211, 21439, 204625, 216267, 29141, 37379,
    72768, 29876, 260426, 311605, 41569, 29080, 109897, 9221, 157554, 33247, 224121, 92485, 52636,
    52339, 163225, 21045, 59925, 80247, 76808, 39772, 21835, 207359, 10183, 152214, 182036, 80654,
    84976, 71995, 72689, 208181, 219652, 158035, 80688, 259622, 111092, 232166, 105295, 97500,
    62849, 51058, 77793, 172961, 306042, 66577, 7215, 235926, 270459, 215859, 162134, 304135,
    284714, 211756, 325531, 285001, 251705, 128120, 69804, 150771]
private theorem eq41 : m37 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, -3, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [58934, 25234, 27252, 154022, 25255, 115823, 47093, 35533, 28433, 236038, 115919, 76656, 31685,
    20348, 8340, 82742, 198473, 104144, 32312, 277650, 109788, 25565, 25602, 154527, 70018, 404,
    20964, 206567, 51626, 8486, 47275, 288397, 206337, 184418, 29080, 109864, 39752, 188272,
    185045, 184932, 79852, 20393, 171814, 52888, 51746, 28458, 80412, 207914, 82262, 745, 121706,
    145564, 1490, 28422, 293029, 141251, 26061, 392, 198665, 59189, 77818, 110375, 76808, 59113,
    31891, 102642, 51851, 151098, 218203, 39782, 82980, 80441, 110256, 52236, 212305, 155210,
    145834, 234938, 168841, 1387, 22158, 1137, 118230, 92485, 3117, 36651, 84835, 163225, 21045,
    204625, 9848, 224203, 166050, 29141, 102639, 33349, 41216, 36785, 37047, 59140, 20509, 96248,
    138218, 28678, 9221, 116782, 33247, 71669, 221528, 198441, 234916, 199457, 110864, 207345,
    11765, 71859, 216393, 246226, 137792, 123992, 182036, 158035, 131651, 261544, 30437, 103306,
    224764, 29876, 276762, 80939, 260426, 86600, 105218, 156706, 311605, 253841, 55557, 41569,
    55700, 75053, 151083, 1375, 163244, 230831, 21503, 248678, 123943, 122400, 62008, 85917,
    146197, 184553, 146920, 94653, 253995, 204757, 96376, 146984, 151290, 91444, 84976, 71993,
    72689, 208181, 194287, 163590, 217527, 222641, 2537, 313503, 97179, 63774, 30337, 128444,
    206150, 158598, 30506, 87308, 194317, 80755, 259622, 111092, 75539, 32533, 232166, 105295,
    116672, 285964, 175559, 175823, 147270, 104936, 100714, 147364, 246180, 190625, 169186,
    214244, 56386, 300760, 192030, 266218, 261284, 306042, 81529, 145056, 6511, 186978, 136885,
    289349, 277546, 164688, 56839, 117698, 161051, 233792, 309345, 255127, 235926, 308909, 38243,
    238828, 149431, 325678, 149728, 114850, 177827, 261470, 327452, 295202, 8064, 187965, 215859,
    326585, 282268, 252601, 304135, 310322, 31511, 95589, 202532, 270723, 69101, 134955, 128891,
    271416, 45176, 290100, 69268, 19546, 285001, 251705, 102538]
private theorem eq42 : m36 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -3, -4) (1, 1, 0) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [25302, 74516, 232, 70263, 35154, 185593, 189153, 70213, 71068, 156444, 28343, 76723, 70538,
    102601, 26344, 252722, 61973, 23061, 40561, 36629, 59131, 230676, 52520, 75079, 129104,
    208150, 155246, 111265, 142303, 112357, 70177, 157554, 116057, 39772, 82291, 96960, 119879,
    63212, 105192, 79453, 165547, 240452, 40977, 169450, 111900, 151728, 139040, 204196, 203463,
    86096, 51058, 146622, 204395, 148776, 184979, 119484, 189599, 270386, 234149, 219071, 327472]
private theorem eq43 : m42 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -5, -8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [25302, 74516, 60, 20287, 84745, 76682, 189153, 70213, 59378, 100224, 48424, 70538, 151173,
    8936, 26311, 28343, 95814, 230676, 52520, 224181, 196323, 239362, 28807, 95945, 9644, 79700,
    3320, 61973, 217515, 229312, 112357, 75022, 31739, 74599, 31885, 70177, 36673, 237046, 29544,
    165510, 40499, 138254, 122373, 82291, 96960, 219652, 152229, 79453, 96598, 165547, 40897,
    240452, 107721, 223095, 266698, 111900, 151728, 139040, 204196, 51058, 78243, 63037, 155641,
    123283, 244238, 245006, 198354, 234149, 230648]
private theorem eq44 : m42 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -7, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [47072, 20096, 51558, 8333, 60, 8571, 79256, 204553, 38806, 95814, 36529, 70122, 94169, 59131,
    9676, 102601, 151173, 70683, 168399, 122087, 36416, 9243, 224121, 20851, 9447, 110125, 110019,
    165508, 74597, 59254, 76723, 36629, 50022, 151014, 39772, 72604, 11751, 11148, 252722, 219652,
    105192, 2739, 152229, 51058, 77793, 204395, 88636, 197515, 212236, 189599, 245006, 90561,
    284714, 101330, 213972, 227852, 128120]
private theorem eq45 : m42 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, -5, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [20096, 203135, 84745, 51558, 8333, 60, 20287, 59378, 189153, 38806, 49934, 70539, 70796, 70122,
    59131, 9676, 102601, 151173, 9447, 26311, 95814, 36416, 70683, 20851, 110125, 91197, 9470,
    122087, 61973, 78253, 169151, 31739, 74599, 59254, 31885, 70177, 224121, 222630, 39772, 3296,
    11751, 252722, 40499, 208150, 204191, 229312, 213553, 219652, 105192, 2739, 152229, 123661,
    79453, 138727, 105351, 111900, 51058, 75022, 88636, 170662, 245006, 7755, 289650, 58164,
    284714, 101330, 327472]
private theorem eq46 : m42 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, -7, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [207118, 58934, 47072, 20096, 20120, 51558, 139, 25255, 136944, 115823, 78, 60, 25769, 35856,
    20290, 354, 236038, 109788, 32312, 185595, 8571, 20520, 404, 145195, 36394, 82194, 75037,
    184932, 79670, 8606, 47275, 9676, 392, 188272, 59113, 36629, 222321, 224121, 85136, 745,
    50022, 100426, 207305, 94169, 20509, 223963, 204553, 33247, 198686, 109897, 110193, 9470,
    9934, 231806, 81947, 109876, 198627, 70683, 91339, 82982, 92440, 163244, 59925, 122087, 59131,
    52536, 21045, 75967, 110019, 76808, 83499, 207359, 11148, 252722, 249185, 103005, 169453,
    183760, 147387, 146622, 27657, 52636, 33979, 121731, 36736, 204625, 221528, 70850, 212305,
    39772, 72604, 22445, 72673, 288695, 152212, 231299, 236605, 261648, 11488, 199727, 112656,
    77793, 96250, 9243, 168280, 75053, 211211, 151087, 9848, 216267, 52206, 135870, 172261,
    144508, 174920, 146197, 94653, 131589, 23157, 204759, 100395, 172331, 72726, 158035, 93694,
    225000, 3936, 29876, 80939, 248845, 119245, 259622, 32533, 105295, 124815, 158697, 97500,
    311605, 40365, 112559, 242227, 26988, 146556, 62849, 147364, 208369, 274271, 108654, 94717,
    211972, 29963, 267147, 125958, 204395, 325963, 249000, 319529, 279681, 238362, 176986, 318086,
    309627, 250911, 247113, 289465, 119406, 235926, 308909, 279817, 308932, 305732, 57961, 129277,
    165295, 308085, 325525, 213972, 99817, 227852, 298595, 301577]
private theorem eq47 : m36 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, -1, -4) (1, 1, 0) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [20161, 59007, 32254, 20348, 188, 198530, 198473, 31891, 174826, 109800, 25487, 82262, 32672,
    109864, 206339, 257317, 25565, 245616, 100341, 277666, 131098, 131337, 229556, 157522, 121694,
    76016, 3321, 144099, 28458, 31790, 85130, 8558, 52393, 92531, 123863, 224203, 121453, 104232,
    30227, 158707, 124551, 94390, 16274, 7215, 205617, 155865, 19538, 325783, 203075, 302604]
private theorem eq48 : m47 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, -1, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [154022, 123724, 20348, 198473, 188, 190548, 28422, 198528, 174826, 22158, 115919, 51746, 31891,
    82262, 109864, 185045, 173460, 39752, 206337, 25565, 79645, 293029, 131337, 49934, 28458,
    59254, 116782, 1137, 39782, 228213, 20393, 141251, 277666, 129103, 199457, 189337, 116185,
    143833, 22013, 208238, 111206, 169151, 169186, 267290, 7215, 155865, 270459, 18591, 19538,
    304914]
private theorem eq49 : m47 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, -3, -8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 30 m49 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [38, 69964, 240044, 38703, 20161, 39162, 59007, 32254, 20652, 82262, 28494, 257317, 45681,
    109800, 118596, 91177, 31891, 240082, 121694, 206339, 119837, 3321, 131909, 59036, 31790,
    8558, 245616, 224203, 204451, 144099, 121453, 280429, 229556, 184195, 111206, 267290, 7215]
private theorem eq50 : m47 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [154022, 8114, 38703, 39162, 203135, 20348, 32254, 198528, 22158, 109800, 109864, 173460, 25565,
    293029, 39752, 206337, 28494, 59254, 118596, 121694, 9221, 21366, 228213, 11301, 20652,
    245616, 92412, 141251, 163225, 129101, 119837, 204451, 82291, 23171, 229556, 143833, 131909,
    184195, 22013, 296876, 147222, 208238, 111206, 94390, 226431, 267290, 313047, 270459, 304914,
    325783, 319747]
private theorem eq51 : m47 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [207118, 58934, 27252, 47072, 20096, 51558, 203135, 154022, 25255, 115823, 123724, 60, 20348,
    20287, 236038, 32312, 8333, 145187, 185595, 190548, 49934, 109788, 70018, 51626, 109912,
    47275, 25565, 109864, 76656, 404, 29098, 20520, 392, 185045, 79670, 8898, 293029, 206337,
    184932, 79645, 39752, 59113, 28422, 28458, 745, 204553, 198625, 70122, 20509, 20393, 9221,
    51746, 141251, 102601, 33247, 110256, 20713, 36394, 59131, 138218, 9676, 9243, 168280, 1466,
    52536, 82980, 21045, 137920, 74597, 59254, 168841, 1137, 123885, 3117, 222630, 110193, 80441,
    70858, 216267, 9470, 21835, 122087, 22445, 146622, 36629, 82262, 96248, 28678, 116782, 22158,
    224121, 198686, 171951, 75087, 163225, 110254, 9447, 110125, 166060, 39772, 3296, 110864,
    207345, 252722, 165508, 116185, 2739, 143833, 108654, 51058, 169151, 55556, 77793, 75053,
    70683, 91339, 9174, 207305, 92485, 75967, 204625, 221528, 80247, 91197, 11148, 146197, 184553,
    147511, 253995, 204757, 189337, 84976, 71995, 72689, 219652, 72726, 2537, 158035, 131649,
    236605, 72095, 128444, 29876, 80939, 249184, 103005, 259622, 294580, 21996, 32533, 22013,
    105295, 63503, 158697, 311605, 147666, 146552, 208238, 147364, 111206, 169186, 41609, 267147,
    319529, 88719, 309627, 174793, 92071, 170662, 160882, 117698, 197515, 118835, 235926, 308909,
    136041, 279817, 155865, 7703, 44557, 57961, 270459, 129269, 58164, 310320, 284714, 127416,
    162293, 101330, 95589, 227852, 19538, 304914, 90969, 99930, 25130, 285192, 128120, 102538,
    319747, 234854]
private theorem eq52 : m36 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, -3, -4) (1, 1, 0) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [8114, 25769, 35856, 20120, 82194, 277650, 222321, 151173, 115919, 75037, 31891, 223963, 83499,
    198528, 102642, 26061, 231806, 8340, 94169, 79852, 121706, 71669, 129103, 199457, 131589,
    93703, 152229, 72895, 156706, 81527]
private theorem eq53 : m52 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, -5, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [31653, 8114, 25234, 84745, 277650, 47093, 31685, 224047, 151173, 70148, 150863, 102639, 189153,
    31885, 102642, 198702, 8340, 26311, 8486, 79852, 51851, 121706, 1387, 38891, 79702, 199457,
    40499, 94653, 11301, 208181, 206150, 123661, 111092, 138727, 156716, 208347, 289650, 99193]
private theorem eq54 : m52 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, -7, -8) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 30 m54 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [8114, 25769, 35856, 39162, 136944, 20120, 78, 223963, 75037, 198528, 231806, 169453, 94169,
    70539, 245616, 92412, 121694, 100426, 83005, 92440, 163244, 129101, 119837, 131589, 23171,
    229556, 11301, 152229, 131909, 199727, 94390, 272705, 226431]
private theorem eq55 : m52 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [31653, 8114, 25769, 84745, 20120, 39162, 277650, 224047, 151173, 150863, 75037, 26311, 31885,
    102642, 8486, 223963, 198702, 102639, 8340, 94169, 33544, 121706, 47320, 1387, 71669, 27705,
    83005, 79702, 199457, 11301, 131909, 156716, 199727, 272705, 325505, 189599]
private theorem eq56 : m52 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,1,-2) (1,1,0) R05.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done3 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,-1,-4) (1,1,0) R05.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,-3,-4) (1,1,0) R05.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done6 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,-1,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,-3,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-1,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-3,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done5 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-1,-4) (1,1,0) R05.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,-5,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,-7,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-5,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-7,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done10 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-3,-4) (1,1,0) R05.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-1,-2) (1,1,0) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,7,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,5,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,7,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,5,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,3,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,3,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,1,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,3,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,1,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,1,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,7,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,5,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,7,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,5,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,3,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,3,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,1,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,3,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,1,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,1,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,1,-2) (1,1,0) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-1,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-3,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,-1,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,-3,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-1,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-5,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-7,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,-5,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,-7,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-3,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,-1,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,-3,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,-1,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,-3,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,-1,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,-5,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,-7,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,-5,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,-7,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,-3,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-1,-2) (1,1,0) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 29 dirs17 dirs29 (2,5,5) (0,0,-1) (1,1,0) R05.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done36

theorem complete : Certified 17 29 dirs17 dirs29 (2,5,5) (0,0,-1) (1,1,0) R05.union 0 :=
  done0

end Sun273568.Quad.Geo3.R05.NegZ
