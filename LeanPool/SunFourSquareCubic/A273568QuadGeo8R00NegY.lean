/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R00Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R00.NegY
/-- Packed bitset 0 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask0 : Nat := sunMask% [
  "dd51f37b31f19999f93911f1f91ff11911f1ffffff9f99f9fb11f11911f9ffffff3b73f3fd75f5993ff9ff",
  "fffff999fbfffffff911f15fd5f59913f11bd1f11f91f13bfbfbffffff1ddfbf39ffff999ffff91fbffd1f",
  "bf19ffbf5d5fffffbfbff99fbfffffffbb3fbf3b3fbg13/191g16/91fbf7f7fff999fbf1b1fff3f9fff19f",
  "fbfffffff9fd9db3931f1d999ff5911b1fd3ff119f195ff55dffffffff9119119119b3b73bb3b33b3f9319",
  "fbf31d919119g14/911f9ff55d59913911b51d13f919139f19bffffff5ddfb37b3ff1f9fff9fffffffb3fb",
  "37f3ff35ddg10/99fb9ddfffdfbbfbb7f3fb3fb3fb3d97ff97d5ffff99fbdfffffff91ff1ffdff5f91fb3d",
  "f1ff1ffffff5bfffdffffff5dff9379b1f3d999fb59119bf9f193591593fd55dfff999bf91f9379119b7b3",
  "bbf7b37bbf93193d935dbd9999ffdddg10/1193ffffffd913935b39d35f91f359f19bg12/3b7ff39b9ff91",
  "b1fb1fbffb3fb9f915f5fdf9fbf99fb9f991b1f993b3fbb3b3fb3fb3f919f3fd91b1f9ffb9f99fffffffbb",
  "fbb5f5fd5ffffff1b1fd11f9f91g12/1d51df39f1ffd99bff19519ffd119ff9999f5dd5df9f9f9ff9119f1",
  "9919fbb33bffffffff931bf9931dff911bffbbbbffffffff91f9fdfdfdf99139fffffff3f91ff19f19ffff",
  "fff3f55933971f1b9f9fd395f91fb5391ffffff7d55ffbfdb99f95191f951993b73bfff77fff9f191b971f",
  "939519ffdddddfffffff951997f55d5b95391g12/7df5ddffffff9f51d3f97ff19999f91b11d1f911d1fff",
  "fff7ff5df9f99d9fb33f31911d9ffffff7f77f7fd75d59931fb1911dff999d9g12/5f55d59913df1f11d5f",
  "f99d919f1d9ffffff1df19ff9b1f19999f9fffffff9919919f1915dd5df9f9999f999991b919f3fb3bffff",
  "ffff9b1b199b1d9199fbff999d9ffffffffd5f5fff5d5fddfd51b91f11f919119f999ffffff3f73b33b73f",
  "3fbbbfb3b33b3fbb7bb3b73b3ffffffbfbbbffb33b37f77ff3bf7bf3b37b3fb33b3ffffff7b73bffbbg11/",
  "33b37f77f7bbf3b33b33f37ff7f73bf3bbffffff3f73fb3b33f3bbbbfbbbf3f3fb33f33b73f37ff7ffbffb",
  "fbffffff3b33fbfb33fbffffffff77f7bfbbfb3b33fffbbffbfffffffb3bf37f77f7bfb3ff7b3ff33fb3f3",
  "3bf3fbffffffff73fb7b33fbffbffb7b37fbfbb3fb7f77ff7f77ffffbffbff33fb7b33fb7b33fffb33fbfb",
  "bbfbfbf3fb7b33fffbfbfbfffffffb37fb7f77fffbbbfb7b33fb7fb3fb7bg10/9dd99f3f31fffbbbff1915",
  "bffd119f19119f5d55df9ff99ff911bf1911ff3b3bbffffffff9ff9f9931df19119g14/b33bf5fd7df9913",
  "9f5f55df5fd5ff19f19fffffff3f73f33b33fbbbbbfbbb33f3ffffff3f33ffff7fffbfbbfbffffff3b33fb",
  "bbbffb3b37f3fbb3f3bb33ff3b3ffffbbbfbfffffffb33fb7f77f7bf33f33b33f33fb3f3g12/1d51973971",
  "f3ffffff19ff9fff51bf1955f15d55ffffd9f9fb75911951993bffbf3b73b3f973919971db59519fffdbdf",
  "fffffff971917f77f7d9d391ffffff1fd19119f9b9ffffff1d53bf39b3f9bbfbfb1f1bb9f9bbbff913b9dd",
  "57ffbf9bb9f913b91f13b93b3bbbfffffffb33b99933f93913bffbfbbbfffffff913f95f57fdf913fd1b13",
  "f91f93b999fbb9ffffff5f55f77f77f7ffffffdf55f5ff57f5ffffff5f75g10/ddfdg12/7f77f7ff75f5df",
  "75fd5f55ffffddfdffffffff5dff5f5df5ffdff7dfdfffffd5f55ff5fdffffff1df19bf9f1f399fffb19f5",
  "d3f9ff93f9f593ffffff9ff99bfff19f19f19b3bf3bb3bf3b3fff5dfffffff19f1dffbfbbbfffffffff193",
  "5ff5d7f9f393dbf9db3ff19319ff9bffffff7d5f9ff9fff9ffdffd791f9ff9ff91f99f997d5fdfff9f99f9",
  "1fb1791f997b3fbb7b3fb3f93fd9f9bff9f9ff9fff9f99fffffffb3fb3ffdfddf91f917f1fd17f9f9979ff",
  "ddffffff1d5193393ff3fbbbfbfffffff911ff99999d5df5dfff9d99f9119919119b3b33bf3b33bff93191",
  "9f31f919519ff99f99fffffff93991ffffff9913911b19d51f919119f199ffffffbf7bf33d3ff9d999f919",
  "1ff1ffffff1ff9f15d5dfffffffff919f15d5dff3b3bfbfffffff9b9f9f939f9ddf9fffbfbf9fffffff919",
  "f95f5df5991ff11b19f93f99f55ffdfdffffff1d5f97b9b9ff9f99ff19f197f9119ffd55d75d55df9f999f",
  "f9f19f19159fbbbbbf7f77f7fd77d79939df59f59ffb999ffffffff9b1b7df75d7f91ff71b11d73f919719",
  "f5dfffffff3ff7f33f71f59f99f9fffffffd11d13d11d17f7fffdffdfdfd11d11df1d93ff3fb3f33f3ff33",
  "f79d3fd9fd11dffd99d9fffffffd13f15f55f5bd9bdf9fd9f91f91d11df1dfffffff5f51937b31f1dbb9ff",
  "db9191fb11917b33b35f55dfdf9999fb1ff15b1399fb33bf7f77ffff3191db31df5ffddffff99bfffffffb",
  "33bb5f75d5db13915b1fd1ffffff5bf199ffffffbd5193fffffff999f9f931f1fb33f33919917d55dfbf99",
  "99f911913f15993f33bb3b33b3f935d1b93fd93911fff9f9dffffffff911917f75d5b913913f11d13fb191",
  "b9ff99g150/bdd9ff7b3fffffffff39159ff93f9f79319f7d55fffffffff9119f39f19f3b33bf3b33bffff",
  "fffb9b9df3911bfff999ffffffff9119f7f55dfbb33bfffffff3f919f39f19fffffff9df993b9fff9bbfbf",
  "b1df9f1f9f991ffffff5dfddffffffff9fd995dffdf3bfbbbffffb3f9f9d1d9f9f9fffffffbffb9fffffff",
  "9f9b1g12/1bf9f11ffdd119f9ddffffff3f73f339f1f19999fd191399f9f1d9191191dfd5dfbfbbfffb119",
  "51911993b33bbfffffff9f19f9939d95915fff999f9fffffff911b1ff5dd59913911b51d39f999b19f199f",
  "fffff"]

/-- Packed bitset 1 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask1 : Nat := sunMask% [
  "1d51f33931f19999f91911f1f91ff11911f1ffffff9f99f9f911f11911f9ffffff3b33f3fd75f5993ff9ff",
  "fffff999f9fffffff911f15f55f59913f11b11f11f91f13bf3fbffffff1d5fbf39ffff999ffff91fbff91f",
  "bf19ffbf5d5fffbfbfbff91fbfffffff3b3fbf3b3fbg13/191g16/91fbf7f7fff991fbf1b1fff1f9fbf19f",
  "fbfffffff9dd99b3931f19999ff191191f91ff119f191fd55dffffffff911911911993b33bb3b33b3f9319",
  "f9f31d919119g14/911f1ff55d59913911b11d11f919119f199ffffff5d5fb3793ff1d9fff9fffffffb3fb",
  "37b3ff35d5g10/91fb15dfffdfbbfbb7b3fb3fb3fb3d93ff95d5ffff99fb9fffffff91fb1ff5ff5d91fb15",
  "b1ff1ffffff59fff9ffffff5dff937931f3d999fb591193f9f193591193fd55dfdf999bf91f9359119b7b3",
  "3bb7b33b3f93193d931dbd9999ffddddfffffffff1193ffffffd913935b11d35f91f359f19bg12/3b3ff19",
  "b9ff91b1f91fbffb3fb1f915f5fdf9f9f99fb9f991b1f993b3fbb3b3fb3fb3f919f3fd91b1f9ffb9f99fff",
  "ffffbbfbb5f5fd5ffffff1b1fd11f9f91g12/1d519f39f1ff9999ff19119ff9119ff9999f5d55df9f9f9ff",
  "9119f19119f3b33bffffffff9319f9931dff9119ffbbbbffffffff91f9fdfdfdf99139fffffff1f91ff19f",
  "19fffffff3d51933971f1b9d9f9395f91f95191ffffff7d55ffbfd999f95191f951993b73bf7f77f7f9f19",
  "1b971d939519ffdddddfffffff951917f55d5b95391g12/7df5ddffffff1d51d3f93ff19999f91911d1f91",
  "1d1ffffff5df5df9f99d9fb33f31911d9ffffff7f77f7fd75d59931d91911dff999d9g12/5f55d59913df1",
  "f11d1ff99d919f1d9ffffff1df19ff9b1f19999f9fffffff9919119f1915dd5df9f9999f9999919919f3bb",
  "3bffffffff9b19199b1d9199f9ff99999ffffffffd5d5ffd5d5ddd7d51b91f11f919119f199ffffff3f73b",
  "33b33f3bbbbfb3b33b3fb33b33b33b3ffffffbfbbbffb33b37f77ff3bf3bb3b33b3fb33b3ffffff3b33bff",
  "bbfbfffffffff33b37f77f7bbf3b33b33f37ff7f73bf3bbffffff3f73f33b33f3bbbbfb3bf3f3fb33f33b3",
  "3f37ff7ffbfbbfbffffff3b33fbfb33fbffffffff77f7bfbbfb3b33fffbbbfbfffffffb33f37f77f7bb33f",
  "f3b3ff33fb3f33bf3fbffffff7f73fb7b33fbfbbffb7b33fbfb33fb7f77ff7f77ffffbbfbfb33fb7b33fb7",
  "b33fb7b33fbfbbbfbfbf3fb7b33fffbfbfbfffffffb33fb7f77fffbbbfb7b33fb7fb3fb7bg10/9dd99f393",
  "1ffbbbbff19119ff9119f19119f5d55df9ff99ff9119f1911ff3b33bffffffff9ff9f9931df19119g14/b3",
  "3bf5f55df99139f5f55df5fd5df19f19fffffff3f73f33b33f3bbbbfb3b33f3ffffff3b33ff7f7fffbfbbf",
  "bffffff3b33fbbbbffb3b33f3fb33f3bb33fb3b3ffffbbbfbfffffffb33f37f77f7bf33f33b33f33fb3f3g",
  "12/1d51933971f1ffffff19ff9fff519f1951f15d55ffffd9f9f951911951993bffbb3b73b3f971919971d",
  "919519fffd99ffffffff951917f77f7995391ffffff1fd19119f199ffffff1d53bf3933f9bbfbfb1f13b9f",
  "99bbff913b95d57ff9f9bb9f913b91f13b93b33bbfffffff933b99933f91913bffbbbbbfffffff913b95f5",
  "7fdf913f91b13f91f93b999fbb9ffffff5f55f77f77f7ffffff5f55f5ff55f5ffffff5f55g10/ddfdg12/7",
  "f77f7ff75f5df75fd5f55ffffddfdffffffff55ff5f55f5df5ff5dfddffffd5f55ff5fdffffff1df193f9f",
  "1f399fffb19f193f9ff93f9f193ffffff9ff99bfff19f19f19b3bf3bb3bf3b3fdf5d7ffffff19f19ffbfbb",
  "bfffffffff1935ff5d7f9f3939bf9db1ff19319ff9bffffff7d5f9ff9bff9fddffd791f9ff9ff91f99f997",
  "d5fdfff9f99f91f91791f997b3fbb7b3fb3f93f91f93ff979ff9fff9f99fffffffb3fb3ffdfddf91f917b1",
  "fd17f9f9179ff99ffffff1d5193393ff1bbbbfbfffffff911ff9999995df5dfff9999f911911911993b33b",
  "f3b33bff931919f31f919119ff99f99fffffff91191ffffff9913911b11d11f919119f199ffffff3f7bf33",
  "93ff19999f9191ff1ffffff19f9f15d5dfffffffff919f15d5dfd3b3bfbfffffff9b9f9f939f999f9fff9f",
  "9f9fffffff919f15f5df5991ff11b19f11f99f15ffdfdffffff1d5f97b9b9ff9f99ff19f197f91197fd55d",
  "75d55df9f999ff9f19f19119fbbbbbf7f77f7fd75d79931df19f19ff9999ffffffff911975f55d7f91ff71",
  "b11d71f919719f19fffffff3ff3f33d31f19d99f9fffffffd11d11d11d17f7fffdffdddfd11d11df1d93ff",
  "3fb3f33f3ff33f39d3fd9fd11dffd99d9fffffffd11f15f55d59d9bdf9f99f91f91d11df1dfffffff5f519",
  "37b31f1db99ff5b1191fb11917b33b35f55dfdf9999fb1ff15b11997b33bb7f77f7fb3191db31df5ff5dff",
  "bf999fffffffb33b35f55d5db13915b1fd1ffffff5bf199ffffff3d5193ffffffb999f9f911f1fb33f3391",
  "1917d55dfbf9999f911913f11993b33bb3b33b3f93191b93fd93911fff9f99ffffffff911917f55d5b9139",
  "13f11d13f919139ff99g150/bdd9ff3b3fffffffff39119ff91f9f39119f7d55fffffffff9119f39f19f3b",
  "33bf3b33bfffffffb9b9df39119fff999ffffffff9119f7f55dfbb33bfffffff3f919f39f19fffffff1df9",
  "93b9fff9bbfbfb19f9f1f9f991ffffff5dfddffffffff9f9995dfddd3bfbbbfbfbb3f9f99199f9d9ffffff",
  "f9ff99fffffff9f991g12/1bf9d11ff99119f999ffffff3f73b339f1f19999f9191191f9f1911911915d55",
  "dfbfbbbff911911911993b33bbfffffff9f19f9931d91911fff999f9fffffff91191ff55d59913911b11d1",
  "9f999919f199ffffff"]

/-- Packed bitset 2 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask2 : Nat := sunMask% [
  "fffffffff3f5fffffffff7f7fffffffffbf7g11/dfffff7g17/7g21/bg29/3f7fff7f5g156/dfdfdffffff",
  "fdfffff5f77f5ffffffdg20/7d5ffffffff77ff7ff7g11/7ff5f77dg21/77d7df7fd77ff7f77ff7f77ff7g",
  "36/bg35/bfffffbg61/dffffdg17/7ffbg12/b9fdf9fbg11/dfff3fffffffff7ffbbf7ff7ffffffffdff7d",
  "ffffb9g29/d7ffffffdfbbg25/7ffffff7ffff5ffffbg17/dg13/7fffbg12/dffffdd1fffdfffff9dg12/5",
  "g11/7ffff7ffffb7g12/7ff7fffff3ffdfbfff5f77dfff1f9fffbfffffffffdfffdfff33g10/b3bfffffff",
  "ffbbffdg13/bbbg19/dfdbdg25/7f77fffffffdbffbg10/7bbg15/dfddff53fdg30/3ff3g20/7f7fddff5f",
  "dg16/7fdffffffdfffd7ffffffbg10/7ffffdg37/7ffff7g12/1fffdg19/dfffdfffffdffffff7ffffdg15",
  "9/77g14/7f77ffffbg23/bg15/3ff7ffffbbffffffff7f77ffffbg15/7ff7ffbffbff3g14/7g16/77ffbff",
  "ffffff7ffff7g35/37g14/bfffff7f77g22/77ffbff7ffffffff7ff7g16/7fffff77g20/7f7g17/7g18/7g",
  "11/7ffff77g38/7ff7g328/7fff7ffff7g14/77f7ffffff7fffff7ff7g11/7ff7f77g20/7f77f7fff7f7ff",
  "ffff7ff7f7g24/bfffff7f7ffdffbg23/9ffdffffff7fffbfffffffffbffdfffffdg10/bg13/5f7ffdff5f",
  "ffffffff3f9fbfdffffdffffff7f7fffff7g17/7g39/7g17/7f7g21/7f7g21/7g11/dfffdg13/dff7d7fff",
  "f9fffffb7ffffffdfffdg16/3bffff3g17/bdg19/dfffdffffbf7fffbffbffb97dg11/7f5fdfffffffffdf",
  "ff7f7fffffff9fffffbg15/5ffdffffff7f7fbf7fffbg45/5fffffffff7fdf9d7ffffdffffff5fd7dfff7f",
  "f7ffbg11/1g17/dfddfffffdffffff7f37ff3g20/7dg37/1f9fddg14/7ff7ffffffdfffff5f7ff5ffffff1",
  "ffbf7g14/3ff7ffffffffbbg11/bfdfffffddg23/5f7ff5ff7ff7ffffffbfbbff5ffffdg32/7fffff7ff7g",
  "26/bfbg23/bfffbfbg15/7ff7ffffffbfffffffffb77g19/77f5g14/dfdfff5ff7g15/7ddffffff7ff7ff7",
  "ff7f7ffffffdfffddffd7dfffffddg12/dg17/5fd7df5g11/5f57ffffffffdfffffdffff7ffffff7fbg17/",
  "1ff5ffffffffb7ff7ff7ffffbfffdfffff5g23/5f7ff5g21/7fdg52/dffffffdg23/dg34/dfffffdg11/dd",
  "fffffdg158/7fffffffff7f7fffff3fffff3fbg15/1fdg35/bg27/7fffffffff3fbg170/dffdbff5f7fddf",
  "ffbffff1fb7g14/1bd5ffffff7f3g29/bbg16/7fd5fffffffff3f79fbb9f7ff7ffffffff"]

/-- Packed bitset 3 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask3 : Nat := sunMask% [
  "fffffffff3f5g11/7g11/7g11/dg45/bg29/bf7fff7g160/dfdg13/5f7ff5ffffffdg20/7dfffffffff77g",
  "20/df77dg21/77d7dfffd77ff7f77ff7f77ff7g72/bfffffbg84/7g15/b9fdfbfbg11/dfff7fffffffff7f",
  "fbbg13/dfffffffffdg29/d7ffffffdfbbg25/7ffffff7ffff5ffffbg17/dg13/7fffbg12/dfffffd9fffd",
  "fffffbdg12/dg16/7fffff7g32/7fdfff1f9fffbg17/7g13/bg13/dg13/bfbg19/dfdfdg36/dg14/7bbg15",
  "/dg39/bff3g22/7fddff5fdg16/7fdg312/7f7fffffbg59/7fffffbg21/bfffff3g49/7g35/bg15/bfffff",
  "ff7g23/7g15/7g19/7ffffff7g40/7g35/77g38/7ff7g332/7ffff7g14/77ffffffff7g25/77g22/7ff7g1",
  "2/7ff7f7g30/7f7ffdffbg33/7fffbg18/dg10/bg15/7fffff5fffffffffbfffbfdffffdg32/7g105/7g15",
  "/dg13/dfffd7ffff9fffffb7ffffffdg20/3bffffbg17/bg20/dfffdffffff7fffbfffffb97dg13/7g15/7",
  "f7g13/bg15/5fffffffff7f7fbg51/5fffffffff7fdf9dfffffdg17/7g32/dfddg12/7g27/dg37/1f9fddg",
  "14/7ff7g12/dg11/9g19/7g11/bbg11/bfdffffffdg25/7ff5fffff7ffffffbfbbffdffffdg70/bg23/bff",
  "fbfbg25/bfffffffffbg24/dg20/7g19/dfffffff7g27/dfffffddg30/7fffdf7g13/57g14/dg11/7g19/5",
  "g12/7g14/dg29/df7ffdg21/7fdg312/7f7fffff3fffff3fbg15/5g65/7g315/"]

/-- Packed bitset 4 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask4 : Nat := sunMask% [
  "fffffffffbg119/7g176/7f7ff5ffffffdg20/7dfffffffff77g20/df77dg21/77d7dfffd7fff7f77ffff7",
  "g40/bg35/bfffffbg66/dg17/7g16/bfdfffbg11/dfff3fffffffff7ffbg14/dfffdfffffdg29/d7ffffff",
  "ffbbg25/7ffffff7ffff5ffffbg31/7fffbg12/dffffdf9fffdfffffbdg12/5g11/7ffff7fffff7g12/7ff",
  "7fffff3g10/7fdfff1f9g13/dfffdg16/3bfffffffffbbffdg13/bfbg19/dfdfdg36/dg14/7bbg15/dffff",
  "f57g32/bff3g24/ddff5fdg18/dffffffdg83/9g23/dg197/7g89/7g44/7g16/7g35/b7g14/bfffffff7g2",
  "3/77ffbg11/7ff7g23/7g40/7g35/7g39/7ff7g332/7ffff7g14/77ffffffff7g25/7g21/7f7ff7fffff7f",
  "fffff7ff7f7g35/dg36/7fffbg61/bfffbfdffffdffffff7g25/7g59/7g21/7g35/dfffdg17/d7ffff9fff",
  "ffb7ffffffdfffdg16/3bffffbg17/bg20/dfffdffffff7fffbfffffbf7dg11/7g17/7f7fffffff9fffffb",
  "g15/5fffffffff7f7fbg51/5fffffffff7fffbg24/7g32/dfdg13/7f3g63/3fbg45/1ffbf7g26/bbg11/bf",
  "dg32/7ff5fffff7ffffffbfbbffdffffdg41/7g28/bg23/bfffbfbg15/7ff7ffffffbfffffffffb7g21/7f",
  "5g23/7g16/dfffffff7ff7fffffff7g10/dffff7dfffffddg30/7ff7g44/7g19/3g12/7g10/bg33/5f7ff5",
  "g23/dg52/dg65/dfffffdg187/7f7g13/bg15/3g65/7g182/dg15/bffffffb7g14/9fdfffffff7fbg29/bg",
  "19/d5fffffffff7f7bfbbbg13/"]

/-- Packed bitset 5 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask5 : Nat := sunMask% [
  "fffff7ff37fdffbbfffff7f7ff3ff5ff3ff7g11/dff7ff7fff7g11/7fffffffdg14/bg11/33f7ffffffff7",
  "3f7fffbf7fffff5g207/7f7fff7ffff77fffff7g14/7f77g17/7ffff77f7ff7ff77ff7f77ffff77g22/dg4",
  "1/dg10/bfffffbg47/bg33/bfffffbfffff77fffffb975f7ff7g10/dfff7ff7fff3bf7ffbbffff7fffffff",
  "fdf37ffdffb9fffdg12/7d7fffffffff7f7ffffff5fbg27/9fdffdff7ff5g22/9g13/7fffbg12/dffffff1",
  "f5fdfffdf9dg12/df7g14/75fdf95g16/dfffffffdf9fffff7fffff1f9fffbg11/bg19/bg13/df7g11/bfb",
  "fffffffff1fdfffffffff7fbg27/77f7fffbfdbffbfdffffffff7bb7g14/dfdfffffddfff3bf7ff3bg16/3",
  "fd7f57dg16/3ffff77d5bf7bb7g12/7ff7ddg159/7fffffffdg10/9d5ffff7ffffffdfff9dffffddfff7ff",
  "7ff7bg12/dbff7fd5fffbg16/7f7ffffd7fffffffff7ff1fff955fff9dg14/7g11/7fffffbfffff7fbffff",
  "fffffbfbg13/7fffbg19/7f7g17/bfffffffffbfffff3g11/3fffbg10/7ffff33ffbffbfffff7ffff3bffb",
  "f7g29/bbg14/bfffffbf33ffffbg11/bbffff77fffff3ff7g25/77ffff77g20/7f7g17/7ffffff7g11/7g1",
  "1/7g23/7g20/7g31/bbffff77ffff7fff3f3fbg10/bbfff7ffffff3ff7f3bbg13/bg25/33g14/7ff7ff7g1",
  "9/77f7ffb3ffffbbfffff7f7ffffff7f3g36/7g14/7fbfffffbbg10/bfffff77f7fff3f7fff3f7ffbg24/7",
  "g20/7ffff7g14/77f7fff7ff7ffffffff7g10/77ff7f77g16/7ff7ff77f7fff7ffffffff7ffff7g20/bfff",
  "bfffffff7ffdffbfbg15/bfffff5fffffffff7fffbg12/ddf7ffd7f5fffffffbfffffffff1fffff7fffff7",
  "g15/9ffffdffffffff77g16/77ffff7g54/7g22/7g27/7ff7g12/dg16/7d7ffff97ffffb7ffffffdffbg11",
  "/7g11/3bg16/3dg18/7dfffdffffbb7fffbffbfff97bfff9fffffffff5fdffffffdffdffdff7fffffff9df",
  "fdfbfffffffffdf9dff5ffdffffff7f7fbfffffbg21/dffdffffffff7g11/7fbfffffff7fdf9dffffddg14",
  "/3g17/1fff9f9g11/dfddffffddg24/df7fffff5fdfff9fdg11/d5ffffffbf7ff7ffffff9f9fddg17/7fff",
  "fffdffffdff7ff5ffffff9g19/5ffdg23/dff3ffddg23/df7ff5ff7ff73fffffbf9ffddffffdg14/bg19/9",
  "fffdg11/9fbg11/bfffbfbg13/dfffffdfff9g15/bg15/bfffffbfdfbf9fffdg15/7ffdg16/dd7f5g19/dd",
  "ffffff7g17/df7fffff5fdg15/5ffdg18/5fffdd5fffdfffffffff57f7ff77fddg10/dffffff7g11/dffff",
  "fff5ff5fff7fffff7fffff7fffffffddf77g26/dffffdg21/7fdg302/3g11/77ffff7fdf7f3fbg15/57fff",
  "ff3g11/3bfffffffffbbg22/9bg10/77ffffffffbf9g303/"]

/-- Packed bitset 6 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask6 : Nat := sunMask% [
  "fffff7ff3ffdffbffffff7f7ffbfffffbg36/7fffffffdg14/bg12/7f7g23/5g225/7g14/7ff7g17/7ffff",
  "f7f7fffff7fff7fffffff7g23/dg140/bfffffbfffff77ffffffff5ffff7g21/bff7ffffffff7ffffffffd",
  "fbfffdffb9g16/7dg12/7ffffffdfbg27/dfdffdff7g25/bg13/7g16/dffffffffdfffffff9dg30/5fdf9d",
  "g16/dfffffffdf9fffff7fffff9fffffbg11/bg33/dg13/bg13/dfffffffff7g32/7fffffffffbg12/bg17",
  "/dg10/bbg24/d7ff7dg16/3fffff7f5g216/dfffdg37/dg27/dg13/dfffdfffffdg15/7g17/bfffff7fbff",
  "fffffffbg15/7g53/bfffffbg11/7g23/bffffffff7ffffffffbg47/bfffffbfb3ffffbg12/bfffff7g40/",
  "7g21/7f7g36/7g56/7g62/bg11/bg47/7g17/7ff7g19/7fffffbfffffbbfffff7f7ffffff7f7g36/7g14/7",
  "g34/7fff3f7ffbg45/7ffff7g24/7ffffffff7g14/7ff7g23/7f7g12/7ffff7g20/bg14/dffbg17/bg15/7",
  "g17/dffffdg10/bg21/7g20/dffffffff7g18/7g110/7ff7g29/7d7ffffdg13/dg26/7g17/7dg18/7dfffd",
  "ffffff7ffffffbfffd7ffffdfffffffff5fdg15/7fffffffdfffdg11/dfddg80/dfddffffddg155/7fffff",
  "fdffffdff7ff5ffffff9g46/dfffffddg31/7ff7bfffffbf9ffdg40/bg15/bfbg41/bg37/bfffbg21/7ffd",
  "g16/dg31/7g17/dfffffffffdg18/dg18/5fffddffffdfffffffff5fffffffffdg10/dffffff7g11/dg26/",
  "7fffffffdg30/dffffdg21/7fdg314/7g11/7fbg35/bg45/7g315/"]

/-- Packed bitset 7 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask7 : Nat := sunMask% [
  "g15/bfffff7f7ffbffdff3ff7g14/7ff7g23/dg14/bg11/33f7ffffffff7ff7g11/5g464/77ffffffff5ff",
  "ff7g10/dfff7ffffff3ff7g17/dffffffffb9g16/7dg12/7ffffffdfbg29/dffdff7g25/9g13/7g16/dfff",
  "fff9fdfffffffbdg30/5fdfddg16/dfffffffff9fffff7fffff9fffffbg59/bg11/1fdfffffffff7g30/7f",
  "7ffffffbffbg11/bg18/dg10/3bf7ff7g17/bfd7ff7dg16/3fffff7f5bfffbg13/7ff7ddg320/bfffff7fb",
  "g11/bg39/7g17/bfffffffffbfffff7g11/bfffbg10/7g17/7g10/7g53/77g23/7ffffffff7g26/7g26/7f",
  "7g17/7ffffff7g68/7g47/3f3fbg11/bfff7fffffffff7g17/bg25/3g21/7g19/77g10/bbfffff7f7fffff",
  "f7f7g71/bffffff7f7fffffffff7g50/7ffff7g14/77f7ffffff7g23/7f77g16/7ff7fffff7g42/bg10/df",
  "fbg23/7fffffffff7g22/d7fffffffffbfffffffff1g11/7g15/bffffdg27/7g110/7ff7g29/7d7g10/b7f",
  "fffffdffbg23/bg17/3dg18/7dfffffffffb7ffffffbfff97bfffdfffffffff5fdg15/7ffffffffdffdfbf",
  "ffffffffdf9dff7fffffffff7g43/7g23/df9dffffddg155/7g11/dff7ff5ffffff9g19/7g26/dfffffddg",
  "23/dffff5ff7ff77fffffbf9ffdg100/bg15/bg25/bfbg40/d7f5g27/7g17/dfffffff7fdg15/5ffdg18/5",
  "fffdf7fffdfffffffff57f7ffffffdg17/7g11/dfffffff7ffffff7g19/dg30/dffffdg21/7fdg314/77g1",
  "0/7g17/77fffff3g12/bg10/bg22/9bg10/7g11/dg303/"]

/-- Packed bitset 8 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask8 : Nat := sunMask% [
  "fffffffff7fdfffbfffff7f7g11/7g11/dfffff7g23/dg45/bf7fffff5g353/dg10/bg87/bg11/77fffffb",
  "ffdg15/dfff7fffffffff7ffbbg13/dfffffffffdg30/7ffffff5fbg29/dfffff7ff5g22/dg13/7fffbg12",
  "/dffffff9f5fffffffbdg12/df7g14/7dfdfd5g16/dfffffffdfbfffff7fffff1fdfffbg45/dg13/bg53/7",
  "7fffffffdbffbfdffffffff7bbg15/dfdffffffdg56/77ddbg17/7ff7ddg314/7fffffbg59/7g27/bfffff",
  "3g26/7ffffb7ffbffffffff7ffff7g35/bg15/bfffffbf37g22/77g34/7fffff77g20/7f7g17/7g75/7g31",
  "/bfffff7fffff7fffff7g17/7g11/3g255/7ffff7g14/77f7ffffff7g25/77g22/7ff7g50/7ffdffbg23/d",
  "fffffffff7fffbg18/dg10/bg15/7fffff7g15/dffffdg32/7g105/7g15/dg16/7d7ffff9fffffb7ffffff",
  "dffbg23/bg17/bdg19/dfffdffffff7fffbffbfff97ffffdfffffffff5fdfffffffffdffdff7g13/bfffff",
  "ffffdf9dff5ffdffffff7f7fbfffffbg55/7fdf9dffffddg14/3g17/3g65/bg21/bf7ff7ffffffbfbg20/7",
  "ffffffdffffdff7ff5ffffff9g19/7g26/dfffffddg25/7ff5ff7ff77fffffbfbfffdffffdg14/bg55/bg2",
  "3/bg31/bfffffffffbg21/7ffdg20/5g19/ddffffff7g17/dfffffff5fdg37/5fffdf5fffdfffffffff57f",
  "fffffffdg17/7g19/5g12/7g13/dg30/dffffdg21/7fdg302/3g11/7fffff7fffff3fbg15/5g19/bg45/7f",
  "ffffffffbg305/"]

/-- Packed bitset 9 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask9 : Nat := sunMask% [
  "dfdfff7bbfffb99ffdf93ff7f91ff5191ff5ffffffbfdffdff7ff7g14/7ffffdfffdg13/bbg10/d5ffffff",
  "fffbf7ff75fdff55fdfff3bg12/dfff3fffff9fdfffff3fbfff1fff1g19/dg17/bfbg39/7fffbfffbf5fdf",
  "ff3f9fff5g161/7bfffffbg16/7g18/dfffdfffffffbffbffffffffbffffddfffffdffffffffbdfffffff9",
  "fffffffffdffffbffffffdg18/5ffff779bff7fffffff9b99ff9f9f7593f97ffffffffdddfff7g10/bbbbf",
  "fbffbfffffffd9fffff9999ffdg12/37g12/b7ffffff5fb3f7f9f39g13/7bfff7fb9ffdff7ff5fffff7fbd",
  "f95ffffff9fff9dg12/3bffbffbbfbffbbffdffffff9b9f9ffbbfbdfffffffbbfffdf5fffffffff7fdff55",
  "f9fd5g12/9fdfff7ffffffd9ffffd7ffffd1fffffbg17/dfffffffffbg12/dbfff9dg12/bg10/d9fffffff",
  "ffbf7fffffffff3g17/3f77bf3ff3fdb9f9fdf97f9ffb5b9dg14/dfdffd5dddffffff3b73bfff7ffffffbf",
  "fffffffb9d9g15/951dfff5fddbf7fbg13/7df7ddffffff9f59dff97ffd9d99fdfbf9ddf999ddg12/bffbf",
  "fff77g21/dfdfdf9f9ff9913fffdfdddg12/df5dddff7fff5fd5fdff9bddf9ffddg156/3ffff7ffbfffffb",
  "ff7ffbfff3f7ff7ffffffbfffbfff7ff7g14/bfbfffbg11/7fbg15/bfffffffffbfffb77fffff7ffff7bff",
  "fbfffffff7f77ff3bb7ffbbbffffbf7fffb3fff7f7fffffffffbg18/bbg15/bfffffbb3g16/b3fffff77g1",
  "6/b7ffbbg12/77ffff77g20/7f7g17/7fffffffff7f7fffff7g17/77g16/77g20/7ff7ff7g17/3f3g11/3f",
  "ffff3fbf3f3fbfffffffbfffbfff7fffffffff3f3fbg19/bf3fbg31/7fffff7g17/7f73ff7b37fffbbbfff",
  "f77f7ffffff7f7g35/3ff7fffffffbfbfffb3ffffbbbg10/33ffff77f7ff7ff77g23/7f77ff7ff7f7g14/7",
  "fff7ffff7g14/77f7ffffff7g10/7g14/77g17/7ffff7ff7fffff7g30/7df7fdbbfbfffffbbdfdfbbffb7f",
  "bfffffffbffbbffdf7fdffffff3f7bbg14/dfffdbf53fffbfbbffffffff953fffff7fdff7fffdff7ff3ff3",
  "bf99ffbdffffff5ffdf7g14/75f5ff5ff5g20/ddfdg14/7ff7fffdfdfffdffff7ffffffdfdffffffff5dff",
  "ff7ffffffff7dfdffffff7ff5ff7fdffffffdff99ff9f1f7fffffffff5d7f9ff97f9ff97ffffffdff9bfff",
  "f5ffffffff7bf3bffbfbg15/9f9dg16/1dfdffdffffffb7dffdff7ffb9759ffdfffffff7f5f9ffbfffdffd",
  "ffdf97fbff9fffdfbff9dffffffffdf9dfd5ffdffffff7b3fbffb3fbffdg18/bf9dfffffffb3g20/d7f9f9",
  "dffffddg12/393ff7fbbg16/d9f9fffffffffdfddffdfddffffff3bffbffb3fbff9fffffffffddd5f9ffdf",
  "fddfffffff9ffdfffffffbf7fb7ffffff1f9f9d39ff9dfffffffffbf77f7ffdfffffffb3ff5ffffff9ffff",
  "5g14/ddf7ffffff3b3bfffffffff9b9fdf9f9ffddf9fffbfbfffffffff919ffff5df5bf7ff75fddfd3f9bf",
  "5dffffdg12/bdbfff9f9g10/d9f9ffd5fd7ffffffffdg15/bfffbfff7ff7fdffffbffffffdff9fffbf9fff",
  "ffffffbfffdf7fd7ff7ff7dfdfffffdf9f1dffdfffffff7ff7ff7f77fdbffbfdg13/d5ffdg13/df7fdffff",
  "ff7ff7ffff3bffffbbff9dfffffd13fffdfbfdfffffffd13ffdf57fdffffffdfdffd1ff3ff1df3ffffffff",
  "5f55f77f75f5dffdg10/5df77f7ff7ffffffdffffdff5ff5ffffffff77ffff7ffffffdfdg26/7fffdf75fd",
  "fffff7g12/5ff7fdffffffbff99ffffffff9f9fff9fffffbfbffbbff9fffffffbffd9ffdfdffffffffbffb",
  "bffbfbbffdffffb9g11/bfbfffffffff9g10/bfffbffffdffbfff9fbfffbg151/bff9ff7b3g10/9bf9ff93",
  "f9f7d7fdg15/55ffffffff3fffbffb3bbg14/99fbg14/913dfff77ffbf7g19/bfffffffbfffffb9g11/dg2",
  "9/dffdfffffff3bffbfffffbff9ffffd9g11/bg28/5fffff5fffff19ffdg151/"]

/-- Packed bitset 10 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask10 : Nat := sunMask% [
  "g23/7ffffff5ffff7g11/dfffff7g23/dg42/7ffff7dfffff7g329/7g33/bg48/dffffbffffffdg29/7g15",
  "/bff5f3fb7g10/dfff7g12/bffffffbfffffffdfffffffffdg30/7ffffff5fbffffff7g19/7fffffdfffff",
  "5g22/dg13/7fffbg12/dffffff9fffdfffffbdg12/dg16/5dffff5g26/bfffff7fffff1fffffbg45/dg13/",
  "bg53/77fffff3fdbffbfdffffffff7bbg15/dfdfffdfddffffffff73g20/bffbg22/5ffdbf7fbg13/7ff7f",
  "dg320/bg19/bg39/7g27/bfffff7g11/bg13/77fffff7g16/7g35/bg15/bfffffff3g23/77g34/7g47/7g7",
  "5/7g314/7g16/7fff7ffff7g14/77f7ffffff7g25/77g22/7ff7g42/bg10/dg29/dffffff7fffbg18/dbf5",
  "fffffffbg18/dff7fffffffff3fffbf9ffffdg138/7ff7g30/d7ffff9fffffb7ffffffdffbg14/7ff3bfff",
  "fbg17/bg20/dfffffffffb7dfffff7fff975g13/5g11/dffdff7g13/bfffffffffdf9dff5ffdffffff7f7f",
  "bfffffbg54/d7fdf9dfffffdg17/7g20/dg11/dfddffffddffffff7g25/5fdg25/bf7ff7ffffff1f9fddg3",
  "2/7ff7ffffff9g31/bbg11/bfdffffffdg25/7ff5fffff75ffffdbfbffddffffdg32/df9fffdg11/dg19/b",
  "g23/9g31/dfffffffffbf9g22/dg20/5g20/dffffff7g17/dfffffff5g23/dffdffffffdffffdffffff5g1",
  "3/57fffff7f5dg17/7g11/dfffffff5ff5fffffffff7g44/dffffdfffff7g15/7fdg316/dfff3f9fff7g17",
  "/5fffffffff7fffffffffbg43/bf7g315/"]

/-- Packed bitset 11 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask11 : Nat := sunMask% [
  "g29/d9g46/dg36/bfffffdffffdffffffbg363/bg53/bffffffdg48/dfbg13/dg17/bfffffbfffffffdfff",
  "ffffff9g37/dfbfffffffdg21/dffdfffffdg22/9g17/bg12/dffffff9fdfffffffbdg29/ddfdfddg26/9g",
  "11/9fffffbg59/bg11/9g51/bffffdg28/dg17/bg48/dbfffbg17/ddg320/bfffbg15/bg23/bg33/bfffff",
  "ffffbg17/bfffbg325/bfbfbg11/bg15/bfbg93/bg53/bg17/bfffffbg11/bg195/bg10/dg40/bg18/dbfd",
  "fffffffbfffffffffdg15/dg11/9ffffdg32/dffdg74/dg27/dffffdg28/dg11/9fffffffdg45/dg19/dff",
  "fffffffbfdfffffffff9fffffdfffffffffdfdfffffffffdg14/dffff9fffffffffdf9dg16/bg63/df9dff",
  "ffddg173/dffffff9g46/dffffffdg19/dffffffffdbfffffdffffdbf9ffddffffdg38/dfdfffffffffdg1",
  "9/bg23/9g15/bfffdg11/dfffffffdfbfbfffdg39/dg45/dfffffffdg17/dffffffffdg11/ddfffffdg13/",
  "dg23/dg50/dg35/dg23/dg358/bfffffbg33/dfffffffffbg21/bg71/bfffffbfffffffdg41/dg11/dfffd",
  "g151/"]

/-- Packed bitset 12 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask12 : Nat := sunMask% [
  "ffdfffffffffbffffdg11/ddfbfffffffffbfdg32/dg14/bg11/dg15/dg11/bg125/bfffffdfffffbg222/",
  "bffbffffffffbffffddfffffdfffffffffdfffffffbfffffffffdffffbg182/bfffdfffffdg22/9g13/bbf",
  "fbg12/dffffff9bffdffbffbdfffffffbffffdg37/dg10/d9g11/bfffffbg45/bdg12/bg197/dg72/dfffb",
  "ffffbbbffffdfdg14/dffdffffffffdffdffffbffff9g180/bg15/bfffbg23/bfffbg13/bg15/bffffffff",
  "fbg17/bfffbg20/bbg11/bg35/bg15/bffffffbbg16/bbg23/bfffbg610/dfdg16/bfffbg13/bfffbg14/d",
  "fffdbfdffffbffbffffffffbdffffffffdg16/bf99ffbdfffffffffdg22/dffdg74/ddg14/dg11/dffffdf",
  "ffffffffdg18/dg11/9fffffffdffdg18/bg40/dffdffdffffffbfdffdg12/dg32/bffffffffbg11/bg14/",
  "bffbffbg26/bffffffffbg26/bg26/bbg17/9fdfffffffffdfddg12/bbfffffbbffffbfffffffffddfdfff",
  "ffffddfffffffbffdg25/bbffddg29/dffffff9g30/bg15/dfbffffdffffffbg11/bfdfffffdfdbg11/bff",
  "fffdffffdg31/d9fffffdfdfffffffffdg15/bfffbffffffffdg11/dff9fffbg11/bfffdfffdfffffffdff",
  "fffffffbfbdffdg24/dg14/dg41/bfff9ffffffd9ffffdfffdfffffffd9g27/9dg12/ddg11/dg31/dg27/d",
  "fdg33/dfdg23/dfffffffffddg10/dg26/bffd9g13/bfffbfffffbg52/dffbfffbfbfffbg176/9g34/bfff",
  "ffffffbg32/9g10/bg21/bg26/dg41/bffbfffffbfffffffddg40/dg11/d9ffdg151/"]

/-- Packed bitset 13 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask13 : Nat := sunMask% [
  "g12/bg16/d9g11/bffffdg29/dg78/9g17/9g83/bfffffdg216/dg23/bffffddfffffdg27/dffffbffffff",
  "dg37/dffdff9fbffd9bf9fffffffffdfdg20/bffbfffffffd9g48/bbg31/dfffffdg18/9fffddg29/dffff",
  "ff9fff9fffffbdg12/dg16/dg20/dg10/dbg10/d9fffffbg40/dbfffddg12/bg55/bfffffffb9fbfdf9ff9",
  "ffbfbbg15/dffffddg33/b9dbg22/dfddg32/dfffffffffbf9g64/bffff999ffffdg16/dfdfffffffffdfd",
  "g185/bfffffbg15/bfffbg23/bfffbg39/bg42/bbffffbffffffbg51/bffffffbbg656/dfdg53/dfffdffd",
  "g33/dg170/b9g17/dff9fffff9ff9fffffffdffbbg20/bg17/9fbg20/dfffffffffbfdffffffffbbg32/bf",
  "fbffbfffffbffbg11/bg45/bg35/bfbg26/bbg17/dfdfffffffffdfffffdfddg13/bbffffbg12/dg27/bg1",
  "1/bfbg34/bg10/9g42/dfbfdf9ffffddfffffbg21/dg11/dbffbg26/9f9g10/ddf9ffddfdfffffffffdg28",
  "/dffffbffffffdff9fffbf9g25/dfdfffffffbg28/bg15/ddg16/dfffdg15/bffffffff9dg11/dfffdg12/",
  "dfdffdffffffdfdffdg20/dg44/dffdffdg23/dg35/dg337/9bf9ff9bf9g21/dg16/bbbbg14/99fbg25/bg",
  "78/dg23/9ffffd9g40/dg167/"]

/-- Packed bitset 14 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask14 : Nat := sunMask% [
  "g15/bfb7ffbf3fffff51ff7f3ffffffdffffdfff7g19/7fff7ff9g16/bg15/7f5g12/bff3ffbffffbfffff",
  "fffdfff3fffff9fffffff3fbfff1fff1fffff7g13/9fbg17/bg43/9f9fbf9g11/bg11/dfdddfffffffdffd",
  "ff7f7df5ffffffdffddfff7g12/7g19/7fff5ffffffffdf57dg21/55d7dfffd5ffd5f57ff7f7fff7g34/3f",
  "bf7f3fff7g15/bg17/bfffbfbfdffffbff5g23/dfffff1fbbffbff9g11/dffffffdffff77ffff7g15/9f75",
  "f3593ff7fdfffdddfff7fbg17/bbff33b7dfffdbffffdffffdg22/5fd75fbfffffbbffdffffbg12/7ffff7",
  "fffff93ffff1ffffb7fffff7ffffffdfffddg28/d5ffffdd9fff9fffffb9g12/5fffdfffffff1ffff1bfff",
  "f3g12/5fd7df3ff3ffffbfffff7bdfff1b9fffbfffffffdfdfdfdg27/33bfdfffdfff33bfffbfbg13/dfdf",
  "df9f9fdfffffff3fb3g16/dfffbffbf9bffbfdbfff9bfffbbg15/dfffffdf9g22/bbfffffffbffbffffffd",
  "dg14/dfddbfff9bg17/dffffffdf5ffffffff19f9df97f7df5g12/7g13/bg20/7fff5f5fffffb9f1g21/5f",
  "5dffff1fffff95f5fffffbbff7fbg168/7g55/7g11/7g21/7f7g15/7g19/77ff7ff7f7ffbffbbffff7ff7f",
  "f7ffffff7g37/77f7bffffbff7g21/7f77ffbfbfffffbff37ff7f7g14/7fff7ffbfbfffffbg18/7f7g11/7",
  "g18/bfffffbfffffffbff7bfffffffbg23/b7ffffb7g331/dfff7f57f77f7fffffdfffff77dg21/77dffff",
  "fdfff57dg19/7f7ff7ffdfd7ffffff7ff7f7g12/5f5fff7g11/bfbfb9ffbfffff7fffff7g35/3fbfffffff",
  "bf1fbfffffbbg14/7fffff5ffd9f9ff9bfffbb9ffff9ffffff7ff7ff7ff7g16/7fffffffff7f7g35/7g11/",
  "7g21/7f7g18/7fffff7ffffffff5fffdffffff7dffffbffffd7ffff97fff593ffffffdffddg22/bf3fff5d",
  "g10/bffffffbbg12/dffddfffff93dff9fb7ffbb3dffffbffffff7f5g14/d7f7fbfffffffffbf9f7f7fdff",
  "fffffff1fbg18/7ff7fdg15/bg23/1ff17f9ff17fbfbffffffdg12/3ffff3ffbffbg14/dfdf7fffdfffdfd",
  "fffdg25/dfffffffff5fdg25/9f1fd33ffff73fbffbfffffdffffffff7fff7ffffdffb9fbbfbffbffffff1",
  "ffdf37f7g11/3dg23/9fdfffdg28/7df5dfbff1ffffff3fbbf7dffffdg12/bfffff9f9fffffff9fff5ffff",
  "fdfd7ff7fdfdfdfffffffbg23/d7g10/bfffbf9g15/7ff7ffffff9f9fffffbfb79g11/7ff7f7fff5f5g20/",
  "55d77f7g12/5dg18/7ffffffdfffddfffffffffdddg12/dfddfdffdfdfdfddfdffffffdff7g14/7ff1f1df",
  "b9g10/1fff7fb3f7ff7g11/3g23/39f7g17/bg12/5f75f5df1ff15f9ff1fffffffff7fdffffffffdddffff",
  "fffffdffffffdfffffbffbfd99fffffdfffdfdfffdf9g22/ddfbfffdg28/ddfbfdf9fffd9ffbffbbfbg161",
  "/7g11/3f3f9fff3fffff3fbf7f7g11/1fbg31/bf9fbfffff9g15/5fffff3fbg171/7ff7bffdfdff99fdff3",
  "b9dfff9fdff1f97ffffdfffffffff159g22/19g15/bg18/dd5ff5fd5ffd5f7bfbbbfdg11/"]

/-- Packed bitset 15 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask15 : Nat := sunMask% [
  "g18/7ffff7g11/7g35/7g23/bg15/7f5g15/7g34/3fffff1g23/dg65/dg27/dfffdg13/7f7ff5ffffffdg2",
  "0/7g23/7ffffffffdf77g22/57d7dfffd5ffd7f5fffff7g38/3g47/bffffffffbff5g29/1ffbffbff9g18/",
  "dffff7fffff7g18/dg15/dfff7g27/dfffdbg32/7fd77fbfffffbbg32/3ffff5g22/dg30/5ffffdd9g10/d",
  "g12/5g11/5ffff5fffff7g12/5ff7dg15/7fdfff1fdg13/dfffdg27/33ffdg13/bg21/df9fdfffffff3fb3",
  "g25/bg10/dffffbg16/dfffffdg33/bffbffffffddg14/dfddffffdg25/dg10/bg11/7g47/7fffff7fffff",
  "fbg23/dg16/7fffffbg174/7g89/7g44/7ffffffffbfffffff7g47/77ffbffffbff7g23/77ffbfbfffffbf",
  "fb7ff7g64/7g18/bfffffbfffffffbff7ffffffffbg23/bfffffb7g340/7g14/77g22/77g10/7g21/7f7ff",
  "7fffff7ffffff7ff7f7g30/bffffbffbg47/3g35/7fffff5ffdffffffbffffbg12/7ff7g104/7g20/7g14/",
  "dfffdg17/d7ffffdffffff3ffffffdfffdg22/bg17/bg20/dfffdffffff3dffbfbfffbg14/7g17/7f7g29/",
  "7g23/7g41/1ff97f9ff9ffbg26/3g32/dg69/9f9fd33fffff3fbffbg32/bfffffffff9ffff7g14/bg24/bf",
  "dg32/7ff5ffbff5ffffff3fbbf7g38/7ffffffff7g74/7ff7ffffffbfbffffffff7g12/7ff7f7fff7f7g23",
  "/7g35/7g11/dg11/dg14/dg11/dffdg51/bg16/3g44/bg14/7ff5ff1ff1ff9ff9g45/bffbffbg12/dg31/b",
  "g33/dfbfffdffffbffbffbg176/3f3g29/3g33/bg31/3g192/bfffffbg22/9fdg22/bg16/bg19/ddffffff",
  "ffdfffbfbg15/"]

/-- Packed bitset 16 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask16 : Nat := sunMask% [
  "g23/7ffffff5ffff7g35/7g74/dg17/7fffff1g23/dg19/bg45/dg296/dg18/dffff7fffff7g15/bffdfbf",
  "bg11/dfff7g27/dfffdfffffdg29/d7ffffffffbbffdg22/7g11/5ffffbg17/dg30/dffffff9fffdfffffb",
  "dg12/dg11/5ffff5fffff7g12/5g13/bfffff7fffff1fffffbg45/dg13/bg21/dfdfffffffff7fbg26/dbf",
  "fbfdfffffffffbbg15/dfffffdg33/bffbg22/dfddbfffdg18/dffffffdg11/bg71/9g23/dg265/7g66/7f",
  "fffbg11/7g51/bfffffff7g23/77g10/bffffff7g16/7g47/7g35/7g39/7g335/7f7ff7g14/77g34/7g23/",
  "7ff7fffff7ffffff7ff7f7g35/dffbg59/1fffffffbg21/5ffdffffffbfffbf9ffffdffffff7g25/7g59/7",
  "g23/7g18/7fffff7ffffffffdfffdg17/d7ffff9fffffb7ffffffdfffdg22/bg17/bg20/dg10/7dffbffff",
  "fbb7dg11/7f5g14/dff7g13/bg15/7g74/d7fffbffffffdg17/7ffbg29/dg43/dg25/9f5fd7ffffff3fbff",
  "ffffffdffffffff7g27/1ffff7g14/3g24/bfdg32/7ff5fffff5ffffffbfbbffdffffdg32/7ffffffff7g5",
  "2/bfffbfbg15/7ff7ffffffbfbfffffffb7bg11/7ff7f7fff7f5g20/7ff7g16/dg18/7ffffffdfffdg11/d",
  "dg12/dfdfffffffffdfdffdffffffdg20/7f5dg17/7g19/7g57/df7ff5dffff5g15/7fdg314/7fdfff3fff",
  "ff3fbg15/1g37/bg27/7g315/"]

/-- Packed bitset 17 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask17 : Nat := sunMask% [
  "g30/dg119/7fffff9g17/9fffff7g77/9fffff9g193/3fffff3g41/bffffffffbffdg23/dfffff3ffbffbf",
  "f9g23/7fffff7g15/bffdfbfdfff7fdfffdfdfff7g20/bffffffdfffdbg34/d75fffffffbbg31/dfffff1g",
  "11/7ffffffdfffddg29/dffffff9g10/dg12/dg11/5ffff5fffff3g12/7g19/7fffff1bffffbg41/bfffdg",
  "13/bg21/9f9fffffffff3ffbg23/bffbffbfdffffdffffbg16/dfffffdg24/bffffffffbffbffffffddg14",
  "/dfddbfffdbg26/7fffffffff9ffffdff7ffdg12/7g47/9f9g29/1fffffdffdg308/7ffffff7fffffffbff",
  "ffffff7fffffffff7g41/bffffbg26/7fffbfbfffffbffbg20/7fff7g10/bg32/7g18/bfffffbfffffffbf",
  "ffbg37/b7g337/7ff77f7g11/77g61/7fffff7g24/7f7fff7g25/7fffff7g47/dg29/5ffddg23/7g35/7g9",
  "2/7g25/7g10/d7g10/d3ffffffdfffdg22/bg17/bg20/dfffffffffd3dffbfb7ffbg14/7f7g14/dff7g13/",
  "dfffffdg51/bg23/9ff9ff9ff9ffbg21/7ffff7fffffbg14/dfdf7fffffffdfffffdg35/dg27/9f9fd37ff",
  "ff73fbffbg14/7fff7ffffffffbfbfffffbffffff9ffff37f7g36/bfdg32/7ff5dffff1ffffff3ffbf7g24",
  "/9fdg11/5fffffdfd7ff7fffffdg47/bfdg15/7ff7ffffff9f9g26/7fff7f7g20/5ff77f7g39/dg29/dfdf",
  "fdffffffdfdffdg24/7ff3fffffbg16/bff7g14/7g59/77f5ff9ff1ff9ff1g45/bffbg15/dg35/dg29/dfb",
  "fffdffffbffbg167/7g13/bfdfffffffff7fff7f7g11/5g33/bf9g29/3g315/"]

/-- Packed bitset 18 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask18 : Nat := sunMask% [
  "g150/7g23/9g83/dfffff9g43/7ff5g10/dg40/7ffffffffdg25/57d7dfffd5ffd7f5fffff7g38/3g47/bf",
  "fffffffbffdg29/3ffbffbff9g23/7fffff7g15/bffdfffdg11/dfff7g20/bff77f7dfffdg33/7fd75fbff",
  "fffbbg37/1g18/dfffdg35/ddbg10/9g12/dfffdfffffff1ffff1bffff3g12/7g25/1g47/b7ffdfffffffb",
  "bffffbg15/dfdfff9f9fffffffff3fb3g23/bfbg10/dffffbg16/dfffffdg33/bffbffffffddg14/dfddbf",
  "fffbg35/bffffffff7ffdg59/bbf9g29/1fffff9ffdfffffbg309/7g13/7ff7g47/77f7bffffbg26/7fffb",
  "fbfffffbff37ffff7g21/bfbg38/7g18/bfffffbfffffffbg11/bg29/b7g340/7ffffffffdfffff77dg21/",
  "77ffffffdfffdg26/7ffdff7ffffff7ff7f7g12/7fffff7g103/7fffff5ffddfdffdg18/7g128/7g36/d7f",
  "fffdfffffd3ffffffdfffdg22/bf3g15/bg20/dfffffffffd3dffbfbfffbg34/7g13/dg36/7ff7g41/1ff1",
  "7f9ff1ffbg21/7ffff3g102/bfbff33ffff73fbffbg35/bffffff9ffff3g39/bfdg32/7ffddffff1ffffff",
  "7ffff7g38/5fffffffd7g56/bfdg25/9f9fffffbff7g17/7fff7f7g23/7g35/7ffffffdg29/dfdffdfffff",
  "fdfdffdg24/7ff3fbg14/1ffffffff7g14/7g44/bg14/77f5ff1ff1ff9ff1g45/bffbg13/dfffffdfdg25/",
  "bfffdg29/dfbfdfdfffdbffbg167/7g13/3g29/7g33/bg31/3g315/"]

/-- Packed bitset 19 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask19 : Nat := sunMask% [
  "899b885f1511fdf988f5d5448fbf8911151bffffff11510f233f22fffffffbbf88f1110ff15151999bf99f",
  "9fc811310f1115f03111510f9500237fa28bf989cfdf4429115ff1110g145/8193800f33808bdbf9fddfcc",
  "899bfd113393g12/3333f38313800f3382f1138ff597c1ffffff575fc5113b841113f033f3d1f99780237f",
  "a2f3f38fffdf80a99f88ffffff99f9bd9ff139d9f9b9f5fd7dg18/55f57d33f37b91f13993f139f7f5fff3",
  "f17b99fdfb11ff3911f1bd15f3f933f37b19f53f33ffbb13f1399fff3f3bf37bf1f1ff333ff39f999df999",
  "9df55575ffffff111113ffffff7555553333739111f1133115f1111ff111719999f9111f11117f1d11f1f1",
  "31f15911d513337fb71ff1119f9f11f9f119f1111f036f880fff088bcf88f75ffcfffffffbfffbffffff8b",
  "cf88e36f2affffff037f0cf3cf0ff34f49ffffff9bdf88136f0c534fffb35f59ffffff2f6faa23ff8ccfcf",
  "4cfffffff34fffb10f876f0f02b98f8af74fffbd9ffbf11f13ffffff236f2233bff3a1ff02fffffff10f0f",
  "f18f43a98ffaff3f32312f07310ff2f11f53238f02636fag13/694f0af98f8f23f7a20ff18089f9f8fffff",
  "f9bf99df1f193g12/affbaaf1f19113f98ff1f38ffff1e989f9f819ff8173f7e611f1f031f1d101f5f023f",
  "fb203f188ffff8f29f188f1f18f8989899f9f99898989ffffff899989g12/89cb89afababg13/99b9ff9a9",
  "f989cff9bbbfab99a98dddcdfdb99ff989cd89ebefebdffdcdaf8f8ff98f89f9898fffffff4f4ffcefcfcf",
  "ff4f4ccfcfdc5f5f5fffffff5f4f4dffffffcf4f4c5f6f4cffcfcfff6f6fefcffc5f5ffc5f6f4f5f4ffc7f",
  "5f5d4fcf4c6f6fee4fff4dcfff4c6f4f5fffdf5f410f804f0f00fffffff5cf44898f88111f13ffffff814f",
  "0023af22810fc003ff04f9ff8fffffff8faff8333f22ffffff118ff0f99fd901ef0f236faaf3ff00cfcf44",
  "290f09fb3fff0311f81f91f389f9f8f555f48999f83111f3ffffff0151f23333f3fffffff331f8f9d9fffd",
  "55f5899ff8911ff43733f69999f83111f1f1f5f0f37ff203f1f4ffffffa911faf111ff4f65ccff47ccedcf",
  "cg13/55555fffffff4545fc6767fec5474c4765ccfdcdcfffffffcdfdfcfddfcc7565fc5545fc75555dcfc",
  "fcff7efee4ff5cccfffccffffffff454ff141af2f456fabc9afffffffa9cbaf337b3fffffff25412fa363f",
  "faf51ff636f3fff513fffffffa9c9ff315f3f31692f7545ff31717g13/67f56fafff2fa9416fff412f6323",
  "ba6f2732efabbff7f776ebafba777777ffffff636332632332e32f3f6f2f3aff233ff72373ebabfaf3ff32",
  "ffffff7323f673337363a732636fb2eff332g13/3237f2323ef0f0141ababeaf55544a989c8119553fffff",
  "fff4150333373810540332362f1014ff903418989fa511f42ffffffdfcdfcffffff018d5073ffff83f140f",
  "fffffff0168f1515fffffff0f0f10898f88fdcfcc898f88119ff3ffffff236f23232f229f1f1103ff04f10",
  "f0ff32f6389aff8111ff0312f24112ff0311f51fffffff36faa83ff00ffffff291f08f50f4f5189804fc54",
  "4cfefccf5c54cc98988g12/71c13063ab2fe7e76643a184f9c98ff18141f989f8739f2251a9465181f4719",
  "15143a50f63efa243ff80ff8f227f9119f9911f8989a81f9111a98988f5c54489898811b513ffffff91d1b",
  "fafabaa99898f03a100f1818ff181419f99f9f19f0057f56455e5f435b551018d0423efa60bf9808f8f012",
  "9cf4ff181ff0f05880f0108c989c8f5456fb98f89999d9bffffff01410823232a91010923232af10f4ff14",
  "14f8f89ff111ff891210c1301f831115901a708fffffff3f148af8f8cef454dffffff2323e20f0f408989c",
  "8f54f6f99f9cf9999dffffffff545443333f38303f203f151f3016ff11151f999f9951f401121445181f03",
  "1f151f18540236fe2ffffffcfcf44290948f3115f2ff3a30f01118f8989ff45f59f9f9f9f111fffffff8ff",
  "1013f232bcf0101ff3301fff10fff4141cfcdfd1f1f03ff21079f01f1bf99d92f85012f6fa30ff1018f8f0",
  "12f05fdff410fafabba8ff9dag12/8f8f9aff9d9bffffff8fd99affffff9f89da8fa99eff999fff89dbcfc",
  "dff9f9f9a9fa9fedfcdfebfbbfb8f8ffaffffbb9ff99aff8f9abf999bff89df4311a81f111989fd8cf5c54",
  "cb9f98811511bffffff01414c23a33a8141086f654dfdf98ff3a36b899bf8111f8899a98c1181f8311f79f",
  "1d508ffffffabf9888fff09690108f9f98f6745f46f45f4efcdfcff45f4ffddfd7757f7ffffff67f5f4676",
  "7f6ef45f4efeffcf745fff76df5efcdfcffffff7767f6ffcdfc7755f567c5fc676ff6ffffffefcff4ef55f",
  "cf7c5fffff1913ff111bff999fff555bffbbb3ff113ffffff3ff5113ffbf3bff1113ff111fff11ffff757f",
  "ff9fd3fff113ff315ffffff7ff1517ff7337ffff73ff111bfff993ff139fff31f8101f85f45fdad8ffaf54",
  "5f49d8ff81111f3ffffff4541f02b23f29101f18323f0f101fff105f1898fff15fff4532bff110ff03f11f",
  "f0985f0636ffff3fff0cf8ff0290ffff989ffffffff2f33228bd9a8f555fc99bfb9111133ffffff0151202",
  "333229151208ff9a8f3133ff11171a999f8333f225f75641111f03111f1019520237fa213f131ff9ff83f3",
  "f3bf1152f232fa20f0f00a9af88f54f44ffffff111f13g12/3f2f2ac74f4403ff00f10f0fff2f63cdcffdf",
  "11ff0113f04111ffff99fd9ffffff676fa203fff0cfcf44290f08f14f1g145/"]

/-- Packed bitset 20 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask20 : Nat := sunMask% [
  "8999881f1111f99988f55544899988111113ffffff01510f233322fffffffbb988f1110ff111419999f999",
  "9f8811310f1111f03111510f9500237fa28bf988cfdf4429110ff1110g145/0113800f1380899bf8fddfcc",
  "899bf8111393g12/3333b3811380033380f1138ff113c1ffffff555fc41133841113f031f3d1f19780237f",
  "a2f3f38fff9f80a99b88ffffff99f9b91ff13999f9b9f5f57dg18/55f57d33f33b91f13913f139f5f57ff1",
  "f17999f9f911ff3911f13d11f1f933f37b11f53f33ffbb13f1399fff3f3bf33bf1f13f3333b39f99999999",
  "99f55555ffffff111113ffffff5555553333339111f1133111f1111ff111519999f9111f11113f1511f1f1",
  "31f151119511337fb313f1119f9f1139f119f1111f034f880fff088bcf88f74ffcffffff9bdf9bffffff8b",
  "cf88236f2affffff036f08f34f0ff34f49ffffff9bdf88136f0c134fff335f59ffffff236faa03ff08cfcf",
  "4cfffffff34fff210f822f0f02a98f8af54fffb99f9b311f13ffffff236f22333f33a1ff02fffffff10f0f",
  "f10f43a98ffa333f22312f06310ff2311f53218f02236fag13/290f0af98f8f23f3a20ff18089f9f8fffff",
  "f99f999f1f193g12/abfbaa91f19103f18ff1f18ffff1c189f9f811ff8033f3a611f1f031f1d101f5f023f",
  "fa203f180ffff8f29f188f1f18f8989899f9999898989ffffff898989g12/89c989abababg13/9999ff989",
  "c98989f9bbbfab99a98dddcdfdb999d9898d89abefabcffdcd8f8f8fa98989f9898fffffff4f4ffccfcfcf",
  "ff4f4ccfcfcc5f5f5fffffff4f4f4cffffffcf4f4c4f6f4cffcfcfff6f6fcfcffc5f5ffc5f6f4f5f4ffc7f",
  "5f5d4fcf4c6f6fee4fff4ccfcf4c6f4f4fff5f5f010f800f0f00fffffff54f44898f88111f13ffffff014f",
  "00232f22810f0003ff00f9ff8fffffff898ff8333f22ffffff110ff0b99fd9018f0f236fa2f3ff00cfcf44",
  "290f08f32fff0111f01f11f18999f8f555f48999f81111f3ffffff0151f03333f3fffffff331f0f999fff5",
  "55f58999f8111ff03333f69999f83111f1f195f0f37ff203f1f0ffffff2911f8f111ff4545ccff454ccdcd",
  "cg13/55555fffffff4545fc67676ec5454c47654cfdcdcfffffffcdcdfcdddfcc5565fc5545fc75555dcdc",
  "dcf676fee47f54ccfcf4cfffffff5454ff141af2f412fa9c9afffffffa9c9af33733fffffff21412f2363f",
  "faf41ff236f2fff513fffffffa9c9ff315f2f31612f7545ff31517g13/67f56fafcf2f29412fff412f6323",
  "b26f2332ebabbff76776ebabba777777ffffff636332632332e3233f632332f3233ff32373ebabfa733f32",
  "ffffff7323f273337363a732636fb263f332g13/3233f2323ef0f0140ababeaf545448989c8111153fffff",
  "fff4140333373810140232362f1014ff101418989f8111f40ffffffddcdfcffffff018540337fff03f140f",
  "ffffff90148f1115fffffff0f0f00898f88fdcfcc898f88111ff3ffffff236f22232f229f1f1103ff00f10",
  "f0ff32f63898ff8111ff0112f04110ff0311f51fffffff36fa203ff00ffffff290f08f10f0f4181804fc54",
  "4cdcdccf5c544c98988g12/41c10063a32fe7e76643a100f9898ff18141c989f8519f0051a1045181f0719",
  "15141850f63efa243ff00cf8f00799119f1911f8989881f9111898988f5c544898988119113ffffff11d11",
  "fababaa89898f03a100f1810ff181419999f9f19f0055e54455c5f431915101850023efa203f1008f8f002",
  "98f0ff181ff0f01880f0108898988f5454f89898899999bffffff01410823232a81010823232af10f0ff10",
  "14f8989ff111ff811210c1101f8311159018508fffffff3f1088f8f086d454cffffff2323e20f0f408989c",
  "8f5454f89f9cf9999dbfffffff545443333738101f003f140f1014ff111519999f9111f401121441101f03",
  "1f151f18540236fe2ffffffcfcf44290148f1115f2ff3a30f01018f8989ff45f59f999f1f111fffffff0ff",
  "1012f23238f0101ff2101fff10fff0141cfcdfd1f1f01ff21051f01f1bf99d90f85012f6fa30ff1018f8f0",
  "12f01f9ff010fafabba8ff99ag12/8f899a9f999bffffff8fc99affffff8f899a8fa99aff899fff89dbcfc",
  "dfe9f9f9a9fa99edfcdfebfbbfb8f8d9abfffbb8ff99aff8f9abf999bff899f0101881f111989f988f5454",
  "c89f98811111bffffff01410823232a81010847654cf9f98ff3236b8989f8111f0899a98c1101f8311f59f",
  "18508ffffff8bf9888fff08290108f9f98f6745f46f45f4efcdfcf745f4ffddfd7755f7ffffff67f5f4676",
  "7f6e745f4efedfcf745fff745f5efcdfcffffff7767f6ffcdfc7755f567c5f4676ff6ffffffefcff46f45f",
  "cf745ff3ff1913ff111bff999fff555bffbbb3ff113ffffff3ff1113ff333bff1113ff111fff11ffff555b",
  "ff9f93fff113ff115ffffff3ff1513ff7337ffff73ff111bfff993ff119fff11f0101f04f45f48989f8f54",
  "5f48989f81111f3ffffff0141f02323f28101f00321f0f101fff101f18989ff11fff01121ff110ff03f11f",
  "f0185f0236ffff3fff08f8ff0290ffff989ffffffff2f33228999a8f555649999b9111133ffffff0151202",
  "333228111208bb9a8f1112ff111618999f8333f225575641111f0311171019520237fa213f131ff9ff03b3",
  "33bf1112f232fa20f0f00898f88f54f44ffffff111f13g12/232f22c54f4403ff00f10f0ff32f63cdcffcf",
  "11ff0112f04110fffb99fd9ffffff236fa203fff0cfcf44290f08f10f0g145/"]

/-- Packed bitset 21 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask21 : Nat := sunMask% [
  "899b885f1511fdf988f555448fbf8911151bffffff11510f233f22fffffffbbf88f1110ff15151999bf99f",
  "9fc811310f1115f03111510f9500237fa28bf989cfdf4429115ff1110g145/0113800f33808bdbf9fddfcc",
  "899bfd113393g12/3333f38313800f3382f1138ff517c1ffffff575fc51133841113f033f3d1f19780237f",
  "a2f3f38fffdf80a99f88ffffff99f9bd1ff139d9f9b9f5f57dg18/55f57d33f37b91f13913f139f7f57ff3",
  "f17b99fdfb11ff3911f13d15f3f933f37b11f53f33ffbb13f1399fff3f3bf37bf1f1ff333ff39f999df999",
  "9df55575ffffff111113ffffff7555553333739111f1133115f1111ff111719999f9111f11117f1d11f1f1",
  "31f15911d513337fb71ff1119f9f11f9f119f1111f036f880fff088bcf88f75ffcfffffffbfffbffffff8b",
  "cf88636f2affffff037f0cf34f0ff34f49ffffff9bdf88136f0c534fff335f59ffffff2f6faa23ff0ccfcf",
  "4cfffffff34fff310f876f0f02b98f8af74fffbd9ffbf11f13ffffff236f22333ff3a1ff02fffffff10f0f",
  "f10f43a98ffaff3f32312f07310ff2f11f53238f02636fag13/694f0af98f8f23f7a20ff18089f9f8fffff",
  "f9bf99df1f193g12/affbaaf1f19113f18ff1f38ffff1e989f9f811ff8173f7e611f1f031f1d101f5f023f",
  "fb203f188ffff8f29f188f1f18f8989899f9f99898989ffffff899989g12/89cb89afababg13/99b9ff9a9",
  "f989cff9bbbfab99a98dddcdfdb99ff989cd89ebefebdffdcdaf8f8ff98f89f9898fffffff4f4ffcefcfcf",
  "ff4f4ccfcfdc5f5f5fffffff5f4f4dffffffcf4f4c5f6f4cffcfcfff6f6fefcffc5f5ffc5f6f4f5f4ffc7f",
  "5f5d4fcf4c6f6fee4fff4dcfff4c6f4f5fff5f5f410f804f0f00fffffff54f44898f88111f13ffffff014f",
  "00232f22810f4003ff04f9ff8fffffff8faff8333f22ffffff110ff0f99fd901ef0f236faaf3ff00cfcf44",
  "290f09f33fff0311f01f11f389f9f8f555f48999f83111f3ffffff0151f23333f3fffffff331f8f9d9fff5",
  "55f5899ff8111ff43733f69999f83111f1f1f5f0f37ff203f1f4ffffff2911faf111ff4f65ccff474cedcf",
  "cg13/55555fffffff4545fc6767fec5474c47654cfdcdcfffffffcdfdfcfddfcc7565fc5545fc75555dcfc",
  "fcff76fee47f54ccfff4cffffffff454ff141af2f456fabc9afffffffa9cbaf33733fffffff25412f2363f",
  "faf51ff636f3fff513fffffffa9c9ff315f3f31612f7545ff31717g13/67f56fafff2f29416fff412f6323",
  "b26f2732efabbff7f776ebafba777777ffffff636332632332e32f3f6f2f3aff233ff72373ebabfa73ff32",
  "ffffff7323f673337363a732636fb26ff332g13/3237f2323ef0f0141ababeaf55544a989c8111553fffff",
  "fff4150333373810540332362f1014ff103418989fa511f42ffffffdfcdfcffffff018550737fff03f140f",
  "fffffff0168f1515fffffff0f0f10898f88fdcfcc898f88111ff3ffffff236f23232f229f1f1103ff04f10",
  "f0ff32f6389aff8111ff0312f24112ff0311f51fffffff36faa03ff00ffffff291f08f50f4f5181804fc54",
  "4cfefccf5c544c98988g12/71c13063a32fe7e76643a104f9c98ff18141f989f8739f2251a1465181f4719",
  "15143a50f63efa243ff00ff8f227f9119f1911f8989a81f9111a98988f5c54489898811b513ffffff11d13",
  "fafabaa99898f03a100f1810ff181419f99f9f19f0057f56455e5f435b55101850423efa603f1008f8f012",
  "9cf4ff181ff0f05880f0108c989c8f5456fb98f89999d9bffffff01410823232a91010923232af10f4ff14",
  "14f8f89ff111ff811210c1301f831115901a708fffffff3f148af8f8c6f454dffffff2323e20f0f408989c",
  "8f54f6f99f9cf9999dffffffff545443333f38303f203f151f3016ff11151f999f9151f401121445101f03",
  "1f151f18540236fe2ffffffcfcf44290148f3115f2ff3a30f01118f8989ff45f59f9f9f1f111fffffff0ff",
  "1013f232bcf0101ff3301fff10fff4141cfcdfd1f1f03ff21071f01f1bf99d92f85012f6fa30ff1018f8f0",
  "12f05fdff410fafabba8ff9dag12/8f8f9aff9d9bffffff8fd99affffff9f89da8fa99eff999fff89dbcfc",
  "dff9f9f9a9fa9fedfcdfebfbbfb8f8ffaffffbb9ff99aff8f9abf999bff89df4311a81f111989fd8cf5454",
  "cb9f98811511bffffff01414c23233a8141086f654dfdf98ff3236b899bf8111f0899a98c1101f8311f79f",
  "1d508ffffffabf9888fff09690108f9f98f6745f46f45f4efcdfcf745f4ffddfd7757f7ffffff67f5f4676",
  "7f6e745f4efeffcf745fff765f5efcdfcffffff7767f6ffcdfc7755f567c5fc676ff6ffffffefcff46f55f",
  "cf745fffff1913ff111bff999fff555bffbbb3ff113ffffff3ff5113ff3f3bff1113ff111fff11ffff757f",
  "ff9fd3fff113ff315ffffff7ff1517ff7337ffff73ff111bfff993ff139fff31f0101f05f45f5ad8ffaf54",
  "5f49d8ff81111f3ffffff4541f02323f29101f10323f0f101fff105f1898fff15fff45323ff110ff03f11f",
  "f0185f0636ffff3fff0cf8ff0290ffff989ffffffff2f33228bd9a8f555f499bfb9111133ffffff0151202",
  "333229151208ff9a8f3133ff11171a999f8333f225f75641111f0311171019520237fa213f131ff9ff83f3",
  "f3bf1152f232fa20f0f00a9af88f54f44ffffff111f13g12/3f2f2ac74f4403ff00f10f0fff2f63cdcffdf",
  "11ff0113f04111ffff99fd9ffffff676fa203fff0cfcf44290f08f14f1g145/"]

/-- Packed bitset 22 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask22 : Nat := sunMask% [
  "fdfffdffbfddfdf9ddf7f557ffbfddff3fdfffffffff715g21/777ff9f9fdffffffffbffdf33f5ffb3ffdf",
  "b3377fffffff37ff7fffbffffff55ff3dg160/bbfffffbffffffffbfbfff3f3fb7g19/3b3b77ff7fffb73b",
  "fffbfffffffff77fff7fffffffb33fff3f3fffff7f7b3ffb7f3f3ffffffb7ffbg10/dfdfdfff9fdfffffff",
  "7fd7dg31/9ff7ff7fffffff7fffbfbg17/5fdfffffdf3ff7ffff57ff3ffbffff3g174/dd9fdf9dff7g25/b",
  "g13/7fff7g12/dffffff9fdffdffff9dff5g15/bf7fbfffffffdfdfddg13/5ffdfffbfffbd9f9fff7fffbd",
  "9fffff9fffffffff7f7g10/3ff1g32/33f3ffffffff11f5fffff7ff37fbg28/7f7fff9dffdf9g11/bbg26/",
  "df195g25/dffd5fff7f7fffffffff3f7fff5f7fbffbffbffbfffff9ffdfffdg166/dfffffdfdfffdfffffd",
  "fffffff5fffdg11/df7g23/5fffffffffdg13/dfffdg13/dfffdf7g19/bffdfffffff7fff5dfbffd1f5f77",
  "ffffffdf7f7ffffffff33ff777g22/33bf77fffffffb9ffdff9ffddfff7fb3fffff3ff7fdfff753f1ffdff",
  "ffffff57fdfffdffdffffdff75fddfddfdg12/7f55g29/dfdffffffdffffdff7ffffffdfdff5dfdfff7fdg",
  "20/75g11/5ddffffddfddfdg13/7f5fffffffff7f55fdffffffff77fdg25/ddfddfd75ffff55ffff7f5dg2",
  "2/ddg28/bffffffffddfff3f7f3fffffff7f593fffffffff71g26/37ffbff7ff3fff57fff7737g14/7f77f",
  "ffff7g15/7fffffbfffffbbbffff777ffffff7f7f77ffffff7f7337g12/7fff7ffffbg15/bff3ffffffffb",
  "b3ffffbffffff777f77fb7fff337g19/7f7g26/7fff77ffffffff7f77fffffff7777f77ff7fff777g13/7f",
  "ff77g22/77f7g18/77g16/bffdbfbfbfffffdd9d9f9f1g11/7f7f3fffffffff3f5d77ffffff7f7g13/75ff",
  "fff33f3ffbfffdff1f5ffffffff37g15/bd9ffdfffffff5dddffffdddfffffff7f55fddddfdg12/7fd13dg",
  "19/bfbbfffb9g10/bf7ff7ffdfffb1fdffd95ddffd5fffffbffbffbfffbf3f7f95fdfffffffffdfdffffdd",
  "fffffff7f555fffdfd9fff17ffffffdff5fffffffffbfd9g10/7bffbfffdfffffff3ff55f7f575fff5fdff",
  "f757dffdfdf3ffbffbffff9fff153g13/55fffffddffffffff7757ffdffdddfdfdfffffffff5f5dfffffff",
  "57f7dffffffff7f7ffffdg17/55fff55fdf777fffff77g15/dfddffd5fdg155/7ffffffdfdfddff7ff5fff",
  "fff9f1f9g11/55ffffffff3f15g17/dffffff5fdfdfffff17g16/55bf7fb7bfffff9f9ffd3f7g18/9dg13/",
  "dfff9fffdfdfffffffffd99fffffffffbfdg10/bbg13/9f9f9ffffdffffddffffbg13/bffffbbfffdfbfff",
  "fdfffffffff7fdfffffdddfdfdddffffffbdf99dg12/5f597dfffffff57ddd7fff7ffffbbffbbbg10/bfdd",
  "fffffffb99fdf15ffdfffd7dfffffffbfbff9fff1d7d1ffdfffffff755f5fffdfdfffdfdfffffdffddfd7f",
  "5g12/5g10/77f5ffffffff77fffffdfdg15/7f7g15/dfdg20/d5fdg314/77ffffffff3f7f3fffffffffd33",
  "g10/1g10/773g27/55ffffd9g10/7fffbff33fffdfffff7g10/7g10/bfff9ff7ff5fffffff9g29/77ff7ff",
  "fff3g20/1ff5ffffffff9g11/7ffffbbg166/"]

/-- Packed bitset 23 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask23 : Nat := sunMask% [
  "fdfffdffbfddfdf9ddf7f557ffbfddff3fdfffffffff715g21/777ff9f9fdffffffffbffdf33f5ffb3ffdf",
  "33377fffffff37ff7fffbffffff55ff3dg160/bbfffffbffffffffbfbfff3f3fb7g19/3b3b77ff7fffb73b",
  "fffbfffffffff77fff7fffffffb33fff3f3fffff7f7b3ffb7f3f3ffffffb7ffbg10/dfdfdfff9fdfffffff",
  "7fd7dg31/1ff7ff7fffffff7fffbfbg17/5fdfffffdf3ff7ffff57ff3ffbffff3g174/dd9fdf9dff7g25/b",
  "g13/7fff7g12/dffffff9fdffdffff9dff5g15/bf7fbfffffffdfdfddg13/5ffdfffbfffbd9f9fff7fffbd",
  "9fffff9fffffffff7f7g10/3ff1g32/33f3ffffffff11f5fffff7ff37fbg28/7f7fff9dffdf9g11/bbg26/",
  "df195g25/dffd5fff7f7fffffffff3f7fff5f7fbffbffbffbfffff9ffdfffdg166/dfffffdfdfffdfffffd",
  "fffffff5fffdg11/df7g23/5fffffffffdg13/dfffdg13/dfffdf7g19/bffdfffffff7fff5dfbffd1f5f77",
  "ffffffdf7f7ffffffff33ff777g22/33bf77fffffffb9ffdff9ffddfff7fb3fffff3ff7fdfff753f1ffdff",
  "ffffff57fdfffdffdffffdff75fddfddfdg12/7f55g29/dfdffffffdffffdff7ffffffdfdff5dfdfff7fdg",
  "20/75g11/5ddffffddfddfdg13/7f5fffffffff7f55fdffffffff77fdg25/ddfddfd75ffff55ffff7f5dg2",
  "2/ddg28/bffffffffddfff3f7f3fffffff7f593fffffffff71g26/37ffbff7ff3fff57fff7737g14/7f77f",
  "ffff7g15/7fffffbfffffbbbffff777ffffff7f7f77ffffff7f7337g12/7fff7ffffbg15/3ff3ffffffffb",
  "b3ffffbffffff777f77fb7fff337g19/7f7g26/7fff77ffffffff7f77fffffff7777f77ff7fff777g13/77",
  "ff77g22/77f7g18/77g16/bffdbfbfbfffffdd9d9f9f1g11/7f7f3fffffffff3f5d77ffffff7f7g13/75ff",
  "fff33f3ffbfffdff1f5ffffffff37g15/bd9ffdfffffff5dddffffdddfffffff7f55fddddfdg12/7fd13dg",
  "19/bfbbfffb9g10/bf7ff7ffdfffb1fdffd95ddffd5fffffbff3ffbfffbf3f7f95fdfffffffffdfdffffdd",
  "fffffff7f555fffdfd1fff17ffffffdff5fffffffffbfd9g10/7bffbfffdfffffff3ff55f7f575fff5fdff",
  "f757dffdfdf3ffbffbffff9fff153g13/55fffffddffffffff7757ffdffdddfdfdfffffffff5f5dfffffff",
  "57f7dffffffff7f7ffffdg17/55fff55fdf777fffff77g15/dfddffd5fdg155/7ffffffdfdfddff7ff5fff",
  "fff9f1f9g11/55ffffffff3f15g17/dffffff5fdfdfffff17g16/55bf7fb7bfffff9f9ffd3f7g18/9dg13/",
  "dfff9fffdfdfffffffffd99fffffffffbfdg10/bbg13/9f9f9ffffdffffddffffbg13/bffffbbfffdfbfff",
  "fdfffffffff7fdfffffdddfdfdddffffffbdf99dg12/5f597dfffffff57ddd7fff7ffffbbffbbbg10/bfdd",
  "fffffffb99fdf15ffdfffd7dfffffffbfbff9fff1d7d1ffdfffffff755f5fffdfdfffdfdfffffdffddfd7f",
  "5fffffffff7ff5g10/77f5ffffffff77fffffdfdg13/7f7f7g15/dfdg20/d5fdg314/77ffffffff3f7f3ff",
  "fffffffd33g10/1g10/773g27/55ffffd9g10/7fffbff33fffdfffff7g10/7g10/bfff9ff7ff5fffffff9g",
  "29/77ff7fffff3g20/1ff5ffffffff9g11/7ffffb3g166/"]

/-- Packed bitset 24 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask24 : Nat := sunMask% [
  "fffffdg20/bffdffbg36/7fffffffdffffffffbfffffbg12/7f7ffffffff7ff7g11/5g182/bfff3fffb7g2",
  "2/b7fffffffff7bfffbfffffffff7g20/7fffff7f7bffff7fff7fffffff7g17/dg63/7g41/7g11/7g176/9",
  "fdffdg28/bg13/7g16/dffffffffdfffffff9dg18/bf7fffffffffdfffddg16/dfffffffbf9g11/9fffff9",
  "g25/bg33/bfbg11/dfffffffff7g32/7g22/bg29/b5g28/dffff7f7fffffffff7fffff7f7g16/9g179/dg1",
  "9/dfffdg13/7g23/5fffffffffdg37/7g37/bfffff5fffffffffdg17/7g23/7g23/dfffffbg11/dfffff7g",
  "122/7g62/7f7g60/7g76/dfffff7fbfffffffffdfbg58/7g17/7g22/7g11/bg15/7f7g86/7fff7g50/7fff",
  "f7g24/7ffffffff7g14/7g28/7g52/ddff9g57/7g31/7g20/dffffffffdfdg17/dfffdffdg14/dffdg58/d",
  "fdfffdg19/7ff7fdg28/ddfffffdg12/dg26/7g18/dffff7f5g11/7dffffdg12/bfffddg14/5g26/dffdg1",
  "1/dfddg82/ddfffffdg155/7ffffffdffffdfffffdffffff9g46/dg10/dg27/7ff7bfffff9ffffd7g39/bf",
  "ffdg11/df9g37/9f9f9g35/bfffffbg42/dg17/dg12/7g27/dg18/dg18/dfffddfffffdffffffff5ff5g17",
  "/dffffff7f5g26/5fffffffff7fffffffdg15/7f7g17/dg21/7fdg324/7f7fbg34/7bg45/7fffbff7bg307",
  "/"]

/-- Packed bitset 25 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask25 : Nat := sunMask% [
  "fffffdffbffdfdfdfdffffffffbffdffbg40/9fdfdffffffffbffdffbg10/bg11/bg15/dg303/dfdfffdfd",
  "g11/dg31/bg17/bg19/dfdfffffdfbfffffffdg321/dffffffbfffbd9fffffffffbf9fffff9g25/bg32/bb",
  "fbg20/bg56/bg101/bg181/dg59/dg67/bffdg14/bg57/bbbg10/b9ffdfffffddfffffbg11/dffffdfffff",
  "dffffffffdffdg11/dfffffdffdg48/dfdg11/dfffffffffdfdfffdfffffffdg21/dg11/dfdfffffdfddg1",
  "7/dg26/dg25/ddffdfffffffffdfffffffdg23/dg46/bg117/bfffffbg83/bg197/bffdg11/dff9g65/bff",
  "ffffffdg43/dddg20/dfdffdg37/bffbg36/ddffdg16/bfbffffffdg17/dg17/d9g26/dg19/dg11/dfffff",
  "dfffdfdffffffdffdfdg12/9ffffdg14/ddfffffdg19/dffdg60/dffffddg35/dfdg162/dffffdfffffdff",
  "ffffdf9fbg23/bdg17/dg35/dg12/9ffffdg21/dg14/dfffbfffdg51/bfbfbffffdfffffdg30/bffffdg17",
  "/dfdfffdfdg11/dg29/dg29/dffffffffddfdfffffdg18/dffffdfffffdg11/dfffdfdfffffdffffffffdf",
  "fdffdg26/dg15/dfdg35/dg23/dg351/dg12/bg34/dg326/"]

/-- Packed bitset 26 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask26 : Nat := sunMask% [
  "fdg11/dfffdffffffffbffdffbg40/bfffdg11/dffbg10/bg11/bg15/dg301/dfdg19/dg31/dg17/bg19/d",
  "fdfffffdfbfffffffdg190/dfbdg59/dffffffdfdffdfffffdffdg19/bfffffffdfdffdg13/dg10/bd9fbf",
  "ffffffff9fffff9g25/bg32/bbfbg20/bffbg480/dffbfffbg11/dg12/bbg40/b9ffdff9ffddfffffbbg10",
  "/dffffdbf9ffdg153/dfffffffffddg17/dg11/ddfdg11/dg25/ddffdg17/dg23/dg28/bg17/bg123/bfbg",
  "68/bffbffffffffbbfffffbg13/bg181/bfffbffffffdffdfffbg28/dg25/dg11/bffffffdg27/bg37/dff",
  "dg71/dffdffddffdg23/dfdg35/d9fffbfffffffdffdg11/dbg30/dfffffdfffdfdffffffdffdfdffffbff",
  "fffffdffffdg14/dg26/dg14/dg53/dg35/dffdg180/bfffbg21/bfbg117/dg11/ddg10/bg27/bfffbffff",
  "dffffddg18/bfffffffffdfbffffdg25/dg11/dg29/dg10/bffbbg14/dffffffff9ffdfbdffdg22/bdff9g",
  "32/dffdffdffdg12/dg13/dg15/dfdg33/dfdg23/dg351/dg12/bg33/ddg22/dg85/bg20/9g196/"]

/-- Packed bitset 27 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask27 : Nat := sunMask% [
  "g26/bffdffbg44/dffffffffbfffffbg11/bg26/dg303/dg89/dg17/dg188/bfdffdg28/bg30/dffffffff",
  "dfffffffbdg18/bfffbfffffffdfdfddg16/dfffffffbf9g11/9fffffbg59/bg11/9fdg94/dfdg28/dg22/",
  "dffffffbg11/9ffffffdg320/bffdffdfffffffffdg61/9ffddfffffbg11/dffffdbffffdg324/bfffbg11",
  "/bg111/bg89/bg195/bfffffffffddffbg77/9fdg25/bffffdfffffffffdg22/dffdg45/dg28/ddg29/dfd",
  "g28/dg11/dfffffffdffdg11/dg30/dg19/dffdg14/bfffdg15/dg26/dffdfdfffffffffdfddg46/dg33/d",
  "fddfffffdg167/dfffffdffffff9g46/dg35/dg12/bf9ffdg44/dfdfffffffffdfdg37/bfff9g15/bg23/d",
  "fbg42/dg29/dg44/dffdg18/dffffdg14/ddg11/dfffffffdffffffffdg26/dg15/dfdg33/dfdg21/dfdg3",
  "51/dg12/bg33/ddg22/dg303/"]

/-- Packed bitset 28 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask28 : Nat := sunMask% [
  "fffffffffdfdfdfdfdffffffffbffdffbg10/bg29/9fdfdg11/dfdbg10/bffffffbdfdfbfffffffdffffff",
  "fdfdfdg305/dbdg11/dg30/99fdbdg13/bfdg15/9fdfddffffdfbfffffdfdbg10/dff9g313/afaeg12/bf9",
  "fffffdfffffffffbbg10/effffeg28/befdg16/ab8fbefbefbg465/afedg14/bfffbg11/99efffffffff8b",
  "8ffdffffeg31/d98ffdf99ffd89ffefbbefffffffffcfefedbd9ffdg18/cffdffffffffcfdffeg17/eg17/",
  "efffffffffdffffffffdffffefffffedffdfeffddfffffffeffffffdffdfeffffffffddg16/efecfdefeg1",
  "3/dg11/ddedffffffffdfeffcffffeeg19/dfffcffeffeg11/dffefffffefeffffdfedfffecg22/efffffe",
  "fffffffafffafffffbfffffffbg42/dg17/dg22/afffag21/effeefbfffffffffeffffeg14/effeg14/eff",
  "effffffffeg10/bg12/affeffbg191/afbcafefecfffffdaf8fafbg11/bfeg19/eeffffffffeg17/bffdbf",
  "fffdffdffdffffffffeg15/afbg18/dfdffefeeffffffdf9facg13/beg28/bag10/bffffffeffeddeffcff",
  "dffddffdafffefefffffbeffafaeffbdfdg159/dg19/dffdg10/ddg30/dfffffffffdfffdfffdffffddfff",
  "dddfdddg24/ddfdg162/afag15/bfbfbfffffffbg11/efafbg15/eg13/efffag15/afbfeg11/bfefffffbg",
  "20/dg14/dfffffff9fffffffffbfddg10/ddg16/bfffffffffbffffffffdffdfddffffbfffff9g17/bffff",
  "ffdg17/dbdeffdfcg11/cg12/9fddfcffffffcfcdfcffeg10/bbfffffffffdffffcg13/bdffdfbffbeffff",
  "ffbffdbeffffbdefbffcg15/dfdg11/dffdffdffdg12/dfdffffffeffffdffeg11/edfdg14/eg11/dfffef",
  "cdfdg12/efeffdeffdfdg304/af9g29/9fddffffffffbffdg35/defffffffffddffafffbfffffef9ffdbff",
  "fffffbg19/bfffbfafeg13/9f9g31/efffffffffag16/bbfffdddffff99g11/efaf9fffffffefeg157/"]

/-- Packed bitset 29 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask29 : Nat := sunMask% [
  "g11/dfdfdfdffffffffbffdffbg40/9fdfdg11/dffbg10/bg11/bg19/dg305/dbdg43/9g17/bfdg17/dfdd",
  "ffffdfbfffffdfdg328/afbg13/bf9g83/effffbg468/afedg14/bfffbg28/dffffeg31/db8ffdfffffdcf",
  "ffefbbg10/cfefedffdffdg30/dfdffeg35/efffffffffdg13/efffffedffdfefffdfffffffeg20/ddg18/",
  "ecfdg16/dg28/cffffeeg19/dfffcfffffeg11/dg17/edfffedg22/eg23/bg50/dg17/dg22/efffag21/eg",
  "53/effeffffffffeg10/bg12/affeg194/afbcg12/af8fafbg33/eeffffffffeg17/bfffbffffdg14/eg51",
  "/dfdffcg62/effeddeffcfffffddfffeg15/afaefffffdg159/dg19/dffdg42/dg17/dffffddfffdfdfdg2",
  "6/ddfdg182/bfbg23/bg15/eg13/eg19/efffeg13/eg26/dg14/dg59/bffffffffdffdffdg53/dfdfffdfd",
  "g11/dg29/dg29/dg17/dg23/dfffffdg15/dfdg14/dffdffdg26/dffeg11/edfdg32/ddfdg23/dg304/ag4",
  "6/dg47/dg326/"]

/-- Packed bitset 30 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask30 : Nat := sunMask% [
  "g11/dfdfffdffffffffbfffffbg40/9fffdg11/dg23/dfbg325/dg44/9ffdbg34/dffdg14/dg328/bfbg15",
  "/9g83/dffffbg468/afedg14/bfffbg33/eg31/d9bffdfffffdcdffeg13/cfefedg27/dffffffffdfdffeg",
  "35/efffffffffdg13/effffffdg37/ddg18/ecfdg45/cffffeg24/efffffeg11/dg15/dfeffffedg22/eg1",
  "3/efffffffffbg50/dg40/efffag21/eg15/effffeg44/eg10/bg12/bffeg194/afbg13/af8fafbg33/eff",
  "fffffffeg21/bg19/eg38/dg12/df9ffeg65/eddfffcfffffddfffeg17/efffbffdg159/dg22/dg42/dg17",
  "/dffffdffffffffdddg331/dg14/dg32/dg26/bffffffffdffdffdg54/bffffdfdg11/eg24/cfddfcffeg1",
  "0/bbg14/cg17/dfffffeffffffbffdbffffffdffbffcg15/dfdg14/dfffffdg26/dffeg11/edfdg32/cdfd",
  "g23/dg304/ag43/bffdg35/deg25/bffdbg27/bfffffbg15/9f9g41/bg16/bffffdddg21/9g167/"]

/-- Packed bitset 31 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask31 : Nat := sunMask% [
  "g11/dfdfffdffffffffbfffffbg40/bfffdg11/dfdbg10/bffffffbffdfbg15/dfdg307/dg83/dg17/dbg1",
  "3/9g313/bfbg15/9g61/bg19/bb9fbffbffbg468/dg18/bg66/9fffdf9fffd99g16/dffffdg87/dg28/dg2",
  "9/ddg19/dfdg45/dg47/dg15/dfffffffdg36/bfffffffffbg50/dg17/dg125/bg12/bfffffbg193/bdg11",
  "/dbfdfffbg64/dfffffdffdffdg47/dg12/dfdg46/bbg10/bg11/dfffdffdffddg25/bffdg159/dg65/dff",
  "fffffffdfffffffdffffdffffddffdddg24/ddfdg303/dg14/dg32/dg26/bffffffffdfffffdg197/dfdg1",
  "1/dffdfffffdg26/dg15/dfdg32/ddfdg23/dg304/bg43/bffdg35/dg14/bfffbfffffffbffdbfffffffbg",
  "19/bg21/9f9g41/bg16/bfffffddfffffdg13/bf9g167/"]

/-- Packed bitset 32 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask32 : Nat := sunMask% [
  "g11/dfdfffdffffffffbfffffbg10/bg29/bfffdg11/dfdbg10/bg11/bg15/dfdg307/dg63/bfdg17/dfff",
  "ffffffbfffffdfdg11/dg316/bfbg15/9fffffdg10/bg71/bg468/bffdg14/bfffbg11/dbg10/9f9ffdg37",
  "/b9ffdfb9ffddfffffbbg10/dffffdbf9ffdg30/dfdg48/dffffffffdg14/dffffddg14/dffdg10/ddg19/",
  "dfdg29/dg15/dg47/dg15/dfffffffdg46/bg50/dg17/dg22/bfffbg98/bg12/bfffffbg193/bdg11/dbfd",
  "fffbg70/dffdg27/bg20/dfdg12/dfdg16/bg29/bbg22/dfffdffdffddffdg22/bdfdg468/bfbfbg21/bfb",
  "g33/bg60/dg14/dfffffffdg11/dg11/ddg26/bffffffffdffffddg10/dg44/dfffffdg36/dfdffdg13/bb",
  "g14/dg13/bdffdg23/dffbg18/dfdg11/dffdfffffdg26/dg15/dfdg32/ddfdg23/dg304/bg33/dfffffff",
  "ffbffdg46/ddg17/dffffffffbg19/bg21/df9g41/bg16/bbffffddfffffdg13/bfdg167/"]

/-- Packed bitset 33 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask33 : Nat := sunMask% [
  "b9fffbdffffffdfffdffdffdbfbffbffbfffffffff99dg28/bfff9ffffffdffffdfdbg10/9fff9bfbffbbb",
  "ffffdfffffffdffdb99fffffbg291/b9fdffdffdg32/ddg31/dfffffffffdfffffffdbffdg10/99fdbg10/",
  "dff9fffffbbfffffffdg152/dfffffffdff9ffdffdg36/dffffdg11/9ffffffdffffdfffffdg11/bg18/df",
  "fffdg12/b99fffffbfbbg12/bfbffbfb9fbbffffffbbg10/bfffbg14/9bffbg30/bb9fbbfbg17/ddffffbg",
  "149/bffffbfffbfbdg10/bg17/99g31/dg17/dbffffffffdffff99fdbg13/bfffbffffffff9fdg152/dfbf",
  "f9g11/dffbfffbffffbffffff99dff9ffffff9f9ffddg36/9bff9fd9ff999ffffbbg10/dffffdbd9ff9fbb",
  "fffffddffdfffffdfffffffdg42/dg11/dffffffffdg14/dffffdg29/ddg19/dfddg17/dg10/dg12/dffdf",
  "ffffdg31/dfffdffdffdg23/dg24/bg11/bffffffbffbg50/dfffffbffbffffffffdg28/b9ffffffffbfff",
  "bg95/bffffbbffbg32/bffffbbfffffbffbfffffbffffffffbffbfbdffbffffffffdg10/dbdg27/dg13/dg",
  "10/9dg11/dg10/9ffbf9fdffffffffbfffbbbg11/bffffbbbfffbg22/bg14/bfffbg19/bfffffffffbffff",
  "fffbg16/bbfffbfffffffbfffbdffffdg14/bffbg13/bfffbg12/dffffdfffffffdfffdg19/dfffdffdff9",
  "dbbg23/9ff9f9g150/9fffdfbfffdddffbffffffffbffbdbfffbffffffd9dfffffffffdf9ffdg13/9g10/d",
  "dfffff9bffdfbbffbfddffddfbff9g14/9fffffdffdg150/bffffb9fffb9fffff9fffffdg18/9ffffdffff",
  "ffdfffbdg17/9g29/9fffff9g17/9g12/bfbfff9ffdg14/bfbfffff9g11/dg11/ddfffffdg29/dfffffdff",
  "ffbfffff9g17/9ffffffdffffbdg149/dfffffdfdffffffffdffdffffffffdg14/dg11/dfffffdffffffff",
  "fdfdg21/dfdffffffffddfdg14/dffdfffffdfffdg296/bfffbbbfdff9g11/bg12/bfdff9ffffffbfddbg1",
  "6/dg17/dfdffffffffddf9bfffbbbffffffffdffffffffbffffbffffffbbfffb9fbffbbffffbffdfffffff",
  "ff9b9ffbg24/dg13/bffbfffffffdfffffbfffffdffffffdg13/bfdfffffffdfffbfbffbf9ffbg145/"]

/-- Packed bitset 34 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask34 : Nat := sunMask% [
  "fdg11/dfffdfffffdffbfffffbg10/bg29/bfffdg11/dfdbg10/bg11/bg15/dfdg299/dfdg71/dg17/dfff",
  "dg11/dfdbg10/dff9g178/dfffffdg53/dffffffdffffdfffffdg30/dffffdg13/dg24/bfffffdffffffff",
  "fbbg10/bg53/bfbffffbg247/dg17/dbg16/dbg17/bg180/dffbfffbg11/ddfffdffffff9f9ffdg37/9bff",
  "dfd9ffd9dffffbbg10/dffffdbfbg11/dfffffffffdg62/dffffffffdg14/dffffdg29/ddg21/dg18/dg10",
  "/dg12/dffdg47/dg23/dg46/bg50/dg162/bg213/bg101/bg54/bg29/dfffdg19/dfffdffdffdg26/bffdg",
  "247/bg232/bg15/bg117/dg11/dg11/ddg35/dfffffdffffbfffff9g17/9ffffffdg175/dffffffffdg14/",
  "dg11/dg15/dfdg32/ddfdg14/dffffffffdg306/bg31/dffdffffffbffdg35/dfdffffffffddfdbfffbfbf",
  "fffffffdffffffffbg41/dfdg41/bg16/bfffffdffffffdg13/bfdfffffffdg159/"]

/-- Packed bitset 35 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask35 : Nat := sunMask% [
  "g13/dfffdfffffdffbffbffbg10/bg29/bfff9g13/dbg10/bfffbffbffbfbg15/dfdg307/dg32/ddg49/db",
  "g13/d9fdbg13/9g313/bfbg15/bffbffdfbfffffffbbg64/bbbfbbfbg182/bffdg10/bg50/dg17/dbfffff",
  "fffdfffff9ffbg17/bg168/dg18/bg11/ddfffdffffff9ffffdg37/9fff9fdfff999g16/dffffdg87/dg28",
  "/dg29/ddg19/dfdg29/dg15/dg47/dg23/dg36/bfffffffffbg68/dg28/bg115/bffbg190/bg13/bffffbb",
  "g76/bg24/bffffbg49/bg29/dg23/dg10/dg25/bg161/bg17/bffbg13/9dg28/bg18/bffdfbfffbfddffdd",
  "fbg17/bfffffdffdg303/dg22/9g11/dg11/ddg35/dg10/bfffff9g17/bg168/dg13/dffffffffdg14/dg1",
  "1/dg15/dfdg32/ddfdg23/dg304/bbfffff9g24/bfdff9ffffffbfddg35/dg10/dffdbfffbbbffffffffdf",
  "fffffffbffffbg14/bg21/9f9g41/bg16/bg12/dg13/bfdg167/"]

/-- Packed bitset 36 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask36 : Nat := sunMask% [
  "f9g15/dfffffdffbfffffbg10/9g29/bfffdg13/dbg10/bfffdffbffffbg15/df9bg297/b9g41/dg31/dg1",
  "7/dbg13/ddfdbg13/9ffffffbg299/99g21/bfbffbfb9fffffffffbbg10/bg18/9bg33/bfbffffbg17/ddf",
  "fffbg149/bg22/bg18/9g31/dg17/dbffffffffdffff9dg16/bfffbg180/dffffffbffffbfffffffdg10/b",
  "g42/9fffffffff9fdg21/dfffffffbg24/dg54/dg28/dg29/ddg21/dg18/dg10/dg124/bffffffbffbg98/",
  "9g12/bg100/bbg35/bffffbg15/bg11/bfbfffbg63/dg11/dg11/dg44/bffffbbg27/bg48/bg29/bffffff",
  "fbg95/dg12/bg23/bffff9g150/bg10/dfffbffffffffbffbg12/d9g29/dg17/9bffdfbfffffdfffddfbff",
  "9g14/bffffffffdg155/bg11/9fffffdg18/9g15/bg18/dg35/9g17/9g12/bfbg21/bfbfffff9g11/dg48/",
  "dg16/9g17/9ffffffdg172/dffdffffffffdg14/dg29/dg23/dffffffffdffdg14/dg320/bg26/dfffffff",
  "ffbg38/dfdffffffffdffdbfffbbbffffffffdg13/bffffffbffffbg24/dfdg41/bg29/dg13/bfdg13/bff",
  "bffffbg145/"]

/-- Packed bitset 37 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask37 : Nat := sunMask% [
  "fdg15/dffdffdffbfffffbfffffffffb9dg28/bfffdg13/dbg10/bfffdffffffbfffffdfffffffdffdf99g",
  "298/dg40/ddg31/dg17/dbg14/dfdg14/9g175/dffdffdffdg36/dffffdg29/dg30/dffffdg14/dg23/bff",
  "fff9fffffffffbg11/bg53/bfbg219/99g31/dg17/dbg13/9g21/bg180/dffffffbg11/ddfffdffffffbff",
  "fffdg36/9fffdfffffdfdg16/dffffdg14/dfffffffffdfffffffdg42/dg11/dg23/dffffdg29/dg22/ddg",
  "17/dg10/dg60/dg287/bg213/bg66/bg89/bg16/dg36/dffffffdfffffbg23/9ffffdg239/bfffffbg207/",
  "dfffffdg18/dffffdg10/bg18/dg29/dfffffdg17/dg38/bfffff9g11/dg18/dg29/dg10/bfffff9g17/9g",
  "179/dffdffffffffdg14/dg17/dg11/dg23/dffffffffdffdg14/dffdg312/bg31/dfffffffffbfffbg16/",
  "dg17/dfdffffffffdffdbfffffbffffffffdg40/dfffffffffdfdg27/dg13/bg16/bfffffdffffffdg13/b",
  "fdfffffffdfffffbffffdg148/"]

/-- Packed bitset 38 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask38 : Nat := sunMask% [
  "dddg10/dfffdfddffdffbffdffbfffffffffb9dg22/bfffffbfffdffffff9f9ffdfdbfffff9ffdb9fffdff",
  "ffffbbffffdfffffdfdffdb9bg297/ddfdg15/dfffdg36/9bfdbdfffffffbfdffddfdg11/dbdfdfffdbbff",
  "fffffdbg10/dff9fffbg171/dffdffdffdg19/bff9g13/dbff9dfbffbffbffddffffffdbdffdfbffbdfbdf",
  "fffbg14/bfffffffdfdfddg13/dg11/d9g10/d9fffff9fffffffffbbg10/bg24/99g10/bbffff99ffffbbf",
  "ffbfbffffbg172/ddfddg20/bg16/99ff9g20/bffbffffdff99ffffbbffbffffd9ffdg10/9ffd9ffbg14/9",
  "ff9ff9g170/ddffdf99ffdbfbfbfffffff99dfbdffffff9b9ffd9bffbffbffbfffffffdfbffffbbfbfffff",
  "fff99ffdfd9ffd9fffbfbbg10/dffffdbfbfbdffffffdfddffffffffddfffffddffffdffffffdfffffffff",
  "dfddg17/dfffffffffdfdffdddfffddg17/dddfffffdg11/dfffffffffdg14/dffffffffddg17/dfdfffff",
  "fffdfffdfffffffdfffdfffffdg13/dfffdfddfddfdfffdfddfffffdfddg22/ddg24/bg17/bfffbfffffff",
  "fdffbg32/ddfffbddfbfffffbfffdg59/bg40/bbg11/bg10/bbffffbg11/bbfffffbg94/bfffffbfffffbf",
  "ffffbg11/bg29/bg40/bffffffddfddf9fffd9fdfffffffffbfffbfffffff9fdfdd9fff9dfbg10/ddfffdb",
  "9dffdfbffbffbffffbbdfdffffffffbffbfdg11/b9ff9dffffffddddffffffffdffffdfddfffffdffdg13/",
  "bg16/dfbdfdfbg11/99dfdfb9ffffdfffff99ffdff9dfdffbffffbffffdg13/bdfdffffffdfddg16/dfdff",
  "fdfff9fbf9fffffff9fddbfffffff9f9d9fffffffffbfbfffbfdfffffffff9fdg10/dffbfbddf9f9dbfbff",
  "fbfdffdffdfdfdfffffdg32/bbfffffffbg11/bfffffffffbfbffbbfbffbbg11/bg11/bfbfffbffffbbfff",
  "ffbfbg15/bfbg171/9dfdffdffdffffff9fff9g19/df9d9fffbf9dg10/dddfddfdffff9fffbddfffbfffff",
  "9dfdff9d9dffffffdffdffbf9ffdfffdfdg32/9fffffdfdfffffffffdddfffffffbf9ddfbfbfbfffbfbfff",
  "ffdfdfddffbfbf9fffbdffffddffbfbfffdf9fffffffbfdfffffff9f9fbfbd9g19/9dfffdfffffffbfffd9",
  "fdf9g19/9dff9dffffddffffbffbbfff9b9ffff99fddf9ff9df99ffdb99ffdffffbg13/9fff9df9bf9g10/",
  "dg11/dffffdffdffdffdffdg12/dfdffffffffddfdfffffdfffffffffdfdg21/dfdffffffffddfdg14/dff",
  "dfffffdfffffffffddfffffffbffdfdffffdg11/9fffffffbffd9dffffffbffd9fbffd9dffffbfffffdfff",
  "fdfdg23/dg15/dffbfff9dbffdbdg175/9fffdg24/bdddbdbfffbfffffbg13/bbffbffffffffdddffb9ddf",
  "dbfffbfbbfffffffdffffdffdbfffbg21/bffffddfdg31/dfffffdbff9ffbbfbfffbfffdddg10/9bg11/df",
  "dg13/dfffffdfdfffffbf9g151/"]

/-- Packed bitset 39 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask39 : Nat := sunMask% [
  "g13/dfffdfdffffffbffdffbg10/9g29/bfffdg14/bg10/bg27/dg303/dg69/bg19/dfdfffffffbfffffff",
  "dg11/dg178/dffdfffffdg22/9g30/dffffffdfdfffffffbdg22/bfffffffdfdfddg25/d9g10/d9fffff9g",
  "10/bg47/bbg10/bbg496/b9ffdbfffbfffffffdbffbg23/bg14/bffbg15/9ffddfffffbg11/dffffdbfffb",
  "dg154/dffffffffddg17/dg10/dfffdg11/dg25/ddfdffdg12/dfddg22/ddg42/bfffbg11/bg37/bfffbg6",
  "9/bg40/bbg11/bg16/bg18/bg195/bfffffffffddfdg32/ddg24/b9fffffbffbfffffffffdfdg13/dg11/b",
  "dffddfffffffffdg22/dffdg56/dg17/ddg14/dg14/dfdfffffffffdg18/dg11/9fffffffdffdg11/d9g11",
  "/bg17/dg19/dffdffbfffbfdffdffffffdfffffdg32/bffffffffbg11/bg11/bffffffffbg26/bg35/bg18",
  "0/dffffff9g26/dg19/dg26/9dfdfffdfdffffffdffdffbf9ffdg44/dfdfffffffffdfdfffffffffbfdg25",
  "/bfff9g15/bg23/dfbfbfffdg36/dffdg22/dfffdg14/bg10/dbg16/d9ffdg18/9ffffdfdg13/dg11/dfff",
  "ffffdffdg18/dg13/dg15/dfdg33/dfdg23/dg351/dg12/bg33/ddffffffffbg13/dfffffffbg26/dg50/b",
  "g20/9g28/dg167/"]

/-- Packed bitset 40 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask40 : Nat := sunMask% [
  "fdg11/dfffdffffffffbfffffbg10/bdg28/bfffdffffffffdffdfdbg10/bg11/bg12/dffdfdg299/dfdg6",
  "9/bfdg17/dfffdg13/dg11/dff9g175/dffdfffffdg53/dffffffdfdffdfffffdg30/dfdffdg13/dg11/dd",
  "g11/9fffff9g10/bg10/bg60/bg175/dg71/dg17/dbffdg13/dfffbg14/bg180/dffbfffbg11/dbfffdfff",
  "fff9f9ffdg37/bbffdff9ffddfffffbbg10/dffffdbfbffdg163/ddg17/dg10/dfffdg11/dg25/ddffdfff",
  "ffffdfffffffffdg23/dg46/bg206/bbfffffbg195/bg10/dffffffbg25/dffdg25/dg11/bffffffdg10/b",
  "g16/bg37/dg16/bg42/dg10/dbffdffddfdg26/bdfdfffffffffdg26/dfffbfffffffdffdg11/dbg40/dff",
  "fffdffdffdffffffbfdffdffdg322/dfffffdffffff9fffbg19/dfbfbg18/dg26/bffdfffffdg17/dg44/d",
  "g11/ddg10/9dg35/dfffffdffffbfffffdfffffffbfffffffffdfbffffdg20/bffffdg36/dg18/bbg14/df",
  "ffffffbbffdfbdffdg22/bdffbg12/dg19/dffdfffffdg12/dg11/dfdg15/dfdg21/dfdffffffffddfdg23",
  "/dg348/bffdfdg44/ddfdffffffbffffffffdffffdffdbg85/bg16/bbg11/dg15/dfffffffdg159/"]

/-- Packed bitset 41 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask41 : Nat := sunMask% [
  "fdg11/dfffdfffffdffbfffffbfffffffffb9dg28/bfffdg13/dbg10/9fffdffffffbfffffdg11/b9bg298",
  "/dfdg71/dg17/dbffdg13/dg14/9g175/dffdfffffdg36/dffffdg11/dffffffdfdffdfffffdg30/dfdffd",
  "g13/dg11/ddg11/bfffff9g21/bg53/bfbg219/99g31/dg17/dbffdg10/9ffdg18/bg183/bfffbg11/99df",
  "fdffffff9f9ffddg36/9ffffff9ffdffffffbg11/dffffdbffffdffffffffddffffffffdg50/dg11/dffff",
  "ffffdg19/ddg51/ddg17/dg10/dg53/dffffffdg124/ddg154/bffffffbg213/bg11/bg48/bffbffbg34/b",
  "bg11/dddffffffffdffffdg25/bg16/dffdfdg20/dg10/dffffffddffffbg23/bffdffffffffdg27/dfbfb",
  "fffffffdfdfffffffffdf9fbg15/bg29/bfffdf9fffffffbfdfffffffdg320/dfffffdg30/dfffbffffffd",
  "g11/dg29/dfffffdg17/dfffffdg32/bfffffdg11/dg11/9dg35/dfffffdffffbfffff9g17/9fffbfbg176",
  "/dg23/dffffffffdffdfffffdg11/dg35/dg14/dffdfffffdfffffffffdffffffffbffdfdg24/bffffdfff",
  "fffbffdfffffdfdg41/dg15/dffbffffdbffffdg204/bfddbg40/dffffddfdbfffffbg89/dg13/bg16/bg1",
  "2/dg15/dfffffdfdfffffbg153/"]

/-- Packed bitset 42 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask42 : Nat := sunMask% [
  "dfdg10/dfffdfdffffffbfffffbfffffffffb9dg28/bfffdg13/dbg10/dg10/bfffffdg11/bbg298/dffdg",
  "56/bbffbg29/bfffffffbbfffffffdg14/9fffbg171/dffdfffffdg19/bg23/bfffffffffdffffffdbdfff",
  "fbfffdg30/dfdffdg25/ddg11/bfffff9g47/bg11/bg11/bg183/dg41/99ffbg20/bffbffffdffbbffffbb",
  "ffbffffdg14/dffdg18/bff9ffbg177/bfffbfbfffffffffbfffbg23/bg17/bg15/bfffffffffbg17/bfff",
  "bg164/dg18/dg10/dg11/dg29/ddffffdg12/dg124/ddg125/bg10/bfffffbg18/bg100/bg11/bg11/bg81",
  "/dfbffffdg11/bfffbfffffffffdffdbfffbg19/b9dffffbffbfffffffbbdg15/dg11/b9ffbdffffffdffd",
  "ffffffffdffffdg68/dg17/ddg14/dg16/dffffffdffdg30/bfffffffdffdffffffffdffdg12/bg34/dffd",
  "ffdffffffbfdffdg45/bffffffffbg11/bg14/bffbffbg26/bffffffffbg26/bg180/dffffff9g23/dffdg",
  "19/dg26/ddffffddfdfffffffffdffbfdffdfffffdg32/bfffffdg11/dg11/dfffbfffbg19/bfffbg13/bf",
  "bfffdfdfffffffbfffffffff9fbfbg23/bffffdg14/dg21/ddg18/bfffbfbffffd9ffffdfffdfffffffd9g",
  "28/dg13/dg11/dfffffffdg21/dg10/dffdg15/dfdg33/dfdg23/dfffffffffdg11/dfdg24/bffdbdfffff",
  "ffffdffbfffbfffffbg52/dffbfffbdbfffbdg175/bg29/dfdffffffbfffffbg31/bffdffffffffbg21/bg",
  "26/dg34/dffffffbffbfffffbg20/dg28/dfffffdfffffffffbg151/"]

/-- Packed bitset 43 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask43 : Nat := sunMask% [
  "88f08affffff88d8a81f91fdfa22abfb119faf88a81911d9f8f088fd11fdffffff4c44fc88f08c9f13f999",
  "9fd9f88a8af8f08849fa883f22fb1d919f4c45fe0f00a9c88a88880fa8g144/afb2f2ffffffaffafa3f3bf",
  "3ff32f27ff3f32f3ff2fffffffff3f3af32f63f32f2ffffffaff2f6af3ffa7f3ff3fff6f6fffafb6ffaf23",
  "f32ff2fb2ff6f77f62f32f3efbafaaf3ff21991d3g12/199199ffffff1991919f99f9199191f9f9d9g12/5",
  "fd5d599b195ddd5fd199ff3f99f95f9f191f991f15ff1f1bfb3bf7dd7f71991b3d99ff9bbbfb3g13/8c98f",
  "9db99fffffff191f9f0f018f4c45eff8f1cf8cf19ff8898f5f55dfec67ef8981ff191f9fff978ff8f18f49",
  "118ffff1ff0c118f4c4dff080fafc88b8f880f8f4c44f6fffffff8c8f8dbdff9fefff2d951f16f40f0d8e1",
  "f0f8f0f0ffffff5840ffcccffdc8e0f4ff4cfc595ff1f8c2f1f9f1f16950f2g12/6cf5f64c40f1f8caf8c8",
  "4ff01d11f3fffffffddg10/e3ffa1d11f30f10ff0c11f6fcf0f30c30feffffff7c54f68c30f69d11fbffff",
  "fffc92f2fcfff2ffffff3f32f34c31ff4f55f6ffffffdc9afaacfff2eaaaaaffffff88c888fffffffaaeaa",
  "f9b9999fb999cccffcf8f8888ca88c988f88cccecc88b8fe8888f8999f99f88e88f8f888f9988f9f88f98f",
  "888fccedfe88c8abc89a8f888f8faabeag20/abebfb99d9f9f9c8f99bd9ffeffaf9c9c8f989c8fccdecf88",
  "bd8f889cff99dfbffcde8ff8ff8fcddecf9ffcff8c9c8fccddff89fcafccdecf8a9fcg13/88c9cc19bfd9f",
  "b33fb1d9fdb0f01cc1801c9f8f1c80f41cc1c01c8cccfcc8821dcaea3fafffffffa83e9ffffff5911f9ff0",
  "1fbfcf1cf4c45fef901e9cc8bcf880fc8e80c83g12/391191fa32a33f33f72f22a3a80191f9f1932c21857",
  "e66e76cf4d5a86295ec44f9f91f91f88281f9f889ef9889ff44f12c01ff6c45f72cf0a5e88a89a82f814cc",
  "4f6ffffff88cff91911f1fb33f31911f10f08f0fffffff8f0f00c20ff9f88f84c44f4c824f4880ff8191ff",
  "5fcc6f4faf2f04910f8ffffff1c00fffc55f6ffffffc88af8880ff4ff0a82ffffff88caa9591391fa22aa5",
  "d57d50f82804cf7c4f8f280cc46c41802a0ccceccffffffa842f8195f91f982c0f8fa8aff1680ffffff1c0",
  "28fecffff080ab1ffffffbf3fb36c4cc6ffffffeeeeee7d5df5fe6eef7ffdd56f4ce46c5dc4fffcc46f5cf",
  "47cfcf46c4cc4fffffffc4cff7d5fd5fecec4fcfec4g12/7f4ccf6c4df66c4ce5ecceccec6fc44af482fff",
  "fffccfcde59f5d3ffffff5df5934ff6a2f8f582fffc8a6cfcf65fff8a5cffc6c8f496c8fcfa59ff93fffff",
  "ffff48259f6825ff4ff6ef6ag13/c8fe8eeaffa22a3fa2ffffffaafaaag12/7bf3f3ff33e22f33a6fbf3b3",
  "2e33a63a32e26e7fe6ea3fa6fb33fb3b3fbg10/2a2ffffff3f33ff2f33affe77f73ff3f3eabaaaaa3fa208",
  "4f8affffffc8cf88191f99fa2faa191f9f8fcf890c1f88f9ff9bfc1f8cffffffcccfccce6fcc982ff8191f",
  "f9fbafaaf8ff88595f88ffffff0c2f8ffc4ffef80fafc88f88991f991800f2ffffff88c8f81911f1fa22f3",
  "ffffff2f00f02801f0f9f1ff0c20ff1803f04c44f5ffffffcc44fc1f1ff5fffffffdfffc4990f03f22f3fc",
  "00ff4c55f608f0f7f99bf9880ff1cf88afffffffcfc88fdfdddfffaaafdf999fcf888fff898ffff88fcf88",
  "8fdf888fcfcfdfcfa8cfcf88ffffbf9fffeaeffff8cfcf9c8fdf99ffcf888fefefffefccefef8a8fffffff",
  "6e2fafffffffeeefeaffbfbbff2fa27f3fb36f2fa26e2fa2feffa27f3ff77f2fa26e6fe6ee6fe6ffffff7f",
  "3fb3feafb6feffa37f3faa7f2ff3ffffff6e6ff66e3fa3eeafaaff3fb3083282ffffff88d88ad9119ffa32",
  "a31931bf8f98882c1588fbf19f6fb2a61810824c5cc59931958811f8191fd9fcd6c5f9f19f6910801f90ff",
  "5d119ffffffff810abc89ef8881f811f599bffffffffd9b91f59f1g12/1f5b9f5f5dd5fff9991f79959f5b",
  "91ffffff9f7f959f59f93fffb3ffdb91fffb91dfd999ff59f19f599fffddff1f5ff1dfdfddbf7fb31f808f",
  "ffffff9ff8889ff9f9ffafa21f91910f88804fc5cffff08fff80cc3f8080cfd4c4ffe0848fc0f83fbfb3ff",
  "8282fff0824fbfa01f80f10f808f4fc5f64f80a1df9b999f8f80fa22a2ffffff99fb9999f39ffaf6f21913",
  "910f02f04c47c4fcf6800c8a8f1c4fc0cccfcc8822849a02f8f99f99f88a88fcfa884912903f22f3ffffff",
  "4c47f6f802a1c88a8fa80f81081082ffffff99d9b9d991f1faf6a23913910f10800f11a0f8f2f04c54c498",
  "90804c54c4983084881ff81fff91f8f282ffffff7fb2a25f31f1fc128fffffff0810e5c89a888c1f8098fd",
  "8bffffff88c8ad191191fa22a35911918f8889191591f8f1810c008599f1915f55d5ae26aff800f99f9f99",
  "f88281f8ff8149f2f31f80f10d019f4c65f70820b1ca8aadaa2fa7g156/88c8f8fffffffa22f25911f50f0",
  "0f04c45f4f8f0f00c00ff3e22f2cf54f48820fcf80ff83bbff3ffc6f4f8f8f24910f03f22f30c0fff6e45f",
  "6fffffff99bf988fff808048affffff88cc88999dfdfa3faa1d159b4f44ccfffffffcfcc81f159f98048a4",
  "c44ccaf26aecc44fc591f99f88e88f8f4a8cfdcfcff1ff98c8c8f4c45fe0804a9c88f88880f882a0f82fff",
  "fff88cf889b1ff1fa2fa25b5ff1afbfa2181f80f8ff801c0fc4988f804d4fc4acffd48a2fff19fff1f88fa",
  "0f9ff9149fff03f0ff1fc0fff6cfff6090fa1cfff88880ff0"]

/-- Packed bitset 44 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask44 : Nat := sunMask% [
  "8f08affffff88c888191199fa22aaf9119f8f8888191199f8f088fd119dffffff4c44cc88f08c9911f9999",
  "f99f88288f8f08849f0883f22fb1d119f4c45fe0f00a9c88a88880f88g144/2f32f2ffffffaffafa3f33f3",
  "ff32f23f33f32f3ff2fffffffff3f32f32f63f32f2ffffffaf32f6af3ffa3f3ff3fff6f6fffafa6f32f23f",
  "32ff2f32ff6f77f62f32f3efbafaaf3ff2199193g12/199191ffffff1991919f9999199191f9f999g12/5d",
  "d5d599b195ddd5fd199ff1f99391f9f1915991f11f91f13fb3bf5dd5f71991b1d99bf9bbbfb3g13/8c98f9",
  "9999fffffff191f9f0f018f4c45cff8f18f0cf18f98898f5d55dfcc65cf8801ff191f9fff838ff8f18f491",
  "18ffff1ff0c018f4c45ff080fafc88b8f880f8f4c44f6ffffffc8c8f8d9d9f9fa6ff25951f14f40f04841f",
  "0f8f0f0ffffff5840ffccccfcc860f4cc44fc595ff1f8c2f0f9f1f14950f0g12/4cf5f64840f1c8caf8c84",
  "ff01d11f3ffffff9dd9fbfffffffe3ff21d11f30f10ff0c11f2fcf0f20c10f6ffffff4c54f68c30f69d11f",
  "bfffffffc92f2fcfff2ffffff3f32f30c10ff4c55f6ffffffcc9afa8cfff2aaaaaaffffff88c888fffffff",
  "aaaaa9999999f9999cccdccf8f8888c888c988f88cccccc88a8fc8888f8999f99f88a88f8f888c9988f9f8",
  "8f98c888fcccdfe8888a9c88a8f888f8faabeag20/abeaf999d9f8f9c8f999d9ffafeaf8c9c8f989c8fccd",
  "ccf88bc8f889cff999f9ff89e8ff8fc8fcddccf9f9cff8c9c8fccddff889cafccdecf889f8g13/88c9c819",
  "1fd9fb33fb191fd90f01c80801c8f8f1c80c01cc1801c8cccdcc8821ccaa23fafffffff883c8ffffff5911",
  "d9ff01f9fcf1cf4c45fef801e9c88bcf880fc8280083g12/391191fa22a33b33b32f22a3280181f9f1912c",
  "00857e66e76cf4c5a82085a800f9391f91f88281f8f889e998893f00f12c00ff6c45f728f0a1e88a89a80f",
  "814c44f6ffffff88cff81911f1fb33f31911f10f00f0fffffff8f0f00c00ff9f88f84c44f48820f4880ff8",
  "191ff1fcc6f4f8f0f04910f0ffffff0c00fffc45f6ffffffc88af8880ff0ff0282ffffff88ca88191391fa",
  "22a25d57d50f02804cf7c4f8f2804c46c4180280ccceccffffff8802f8191f91f88280f8fa88f91280ffff",
  "ff0c028fcccffe0802a1ffffffbb3fb36c4cc6ffffffeeeeee7d5dd5fe6eef7d5dd56f4cc46c4dc4fcfcc4",
  "6c4cc47cfcc46c4cc4ffffffec4cff7d5fd5fccec4fcfcc4g12/6c4ccf6c4df66c4ce5ecceccec4fc448f4",
  "82ffffffccfcce59f593ffffff59f5934ff482f8f582fffc8a4cf4f65fff824cffc6c8f486c8f4fa59ff93",
  "fffffffff48249f4825ff4ff6ef6ag13/c8fe8aeaffa22a3fa2ffffffaafaaag12/3b33b3ff32a22a33a2f",
  "bf3b32e32a63a32a26e76e6aa3fa6bb33fb3b3fbffffffffaf2a2ffffff3f32ff2e32af6e77f63b33b3eab",
  "aaaaa3fa2080f8affffff88cf88191f99fa2faa191f9f8f8f88080f88f9ff99fc0f8cffffffcccfcccc6fc",
  "c880ff8191ff9faafaaf8ff88491f88ffffff0c0f8ffc4ffef80fafc88f88991f990800f2ffffff88c8f81",
  "911f1fa22f2ffffff0f00f00801f0f9f1ff0c00ff1800f04c44f4ffffffcc44fc191ff1fffffffcfff4491",
  "0f03f22f3fc00ff4c45f608f0f1d99bf9880ff0cf888fffffffcfc88fdfdddfffaaafdf999fcf888fcf898",
  "ffff88fcf888fdf888fcfcccfcfa88fcf88ffdf9f9fffaaaffff88fcf988fdf99ffcf888fefefffcfccefc",
  "f8a8fffffff6e2fafffffffeeefaaffbfbbfe2fa27f3fb36f2fa26e2fa2feffa27f3fb77e2fa26e6fe6ee6",
  "fe6ffffff7f3fb3feafa2feffa26f3fa27f2ff3ffffff6e6ff66e2fa3eeafaaff3fb3081082ffffff88d88",
  "819119ffa32a219119f8f9888081180f9f19f2e32a61810804c54c49931958810f8191f91fcd6c4f9f19f4",
  "910801f10ff1d119ffffffff810a1c89af8881f801f5993ffffff9fd9991f5991g12/1f599f5f5dd5fff99",
  "11f59951f5991ffffff9f79959f59f93f7fb3ffdb91fff991dfd999ff59f11f599fdfddff1f59b1dfdfddb",
  "f7fb30f808fffffff8fc8889f9999ffafa21f91910f80804fc5cffff08fff80841f80804fc4c4ffa0848f8",
  "0f83fbfb3ff8280fff0804f9f801f80f10f808f4fc5f60f80a1df9b998f8f80fa22a2ffffff99db9919f39",
  "ffaf2a21913910f02f04c47c4f8f2800c028f180f80cccecc8822848802f8999f99f88a88f8fa884912803",
  "f22f3ffffff4c47f6f802a1c88a8f880f80081082ffffff99d999191191fa32a21911910f10800f1180f8f",
  "0f04c54c41810804c54c4883084881ff819ff91f89280ffffff6b32a21f10f1fc108fffffff0810a1c89a8",
  "8881f8088f88bffffff88c889191191fa22a31911918f8889191191f8f0810c008519f1915d55d5aa22a7f",
  "800f9999f99f88281f8ff8149f0f11f00f10c008f4c45f70800a1c88a89aa2fa3g156/88c8f8fffffffa22",
  "f21911f10f00f04c45f4f8f0f00c00ff3a22f24c44f48820f4f80ff83b3ff3fcc6f4f8f0f04910f03f22f3",
  "0c0fff4c45f6ffffffd99bf988fff008048affffff88cc88999d99fa26aa1915994f44ccfffffff8f4881d",
  "159d1804884c44ccaa26aecc44fc191f99f88688f8f488cddcfcff0ff98c8c8f4c45fe0804a9c88e88880f",
  "88080f82ffffff88cf88191f91fa2fa2191f912f2fa2080f80f8ff800c0f84180f804c4fc488ff84880fff",
  "19fff1f88f80f9ff9149fff01f0ff1fc0fff4cfff6080fa1cfff88880ff0"]

/-- Packed bitset 45 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask45 : Nat := sunMask% [
  "8f08affffff88d8a81f11fdfa22abfb119faf88a81911d9f8f088fd11fdffffff4c44fc88f08c9f13f9999",
  "fd9f8828af8f08849f2883f22fb1d119f4c45fe0f00a9c88a88880fa8g144/2f32f2ffffffaffafa3f33f3",
  "ff32f23ff3f32f3ff2fffffffff3f32f32f63f32f2ffffffaff2f6af3ffa3f3ff3fff6f6fffafb6ff2f23f",
  "32ff2f32ff6f77f62f32f3efbafaaf3ff21991d3g12/199191ffffff1991919f99f9199191f9f9d9g12/5f",
  "d5d599b195ddd5fd199ff3f99f95f9f191f991f11ff1f13fb3bf7dd7f71991b3d99ff9bbbfb3g13/8c98f9",
  "db99fffffff191f9f0f018f4c45eff8f1cf0cf19ff8898f5f55dfec67ef8901ff191f9fff978ff8f18f491",
  "18ffff1ff0c118f4c45ff080fafc88b8f880f8f4c44f6fffffff8c8f8dbdff9fefff25951f16f40f05861f",
  "0f8f0f0ffffff5840ffcccffdc860f4ff44fc595ff1f8c2f1f9f1f16950f2g12/6cf5f64c40f1f8caf8c84",
  "ff01d11f3fffffffddg10/e3ff21d11f30f10ff0c11f6fcf0f30c30f6ffffff7c54f68c30f69d11fbfffff",
  "ffc92f2fcfff2ffffff3f32f34c31ff4f55f6ffffffdc9afaacfff2aaaaaaffffff88c888fffffffaaeaaf",
  "9b9999fb999cccffcf8f8888ca88c988f88cccecc88b8fe8888f8999f99f88e88f8f888f9988f9f88f98f8",
  "88fccedfe88c8abc89a8f888f8faabeag20/abebfb99d9f9f9c8f99bd9ffeffaf9c9c8f989c8fccdecf88b",
  "d8f889cff99dfbffcde8ff8ff8fcddecf9ffcff8c9c8fccddff89fcafccdecf8a9fcg13/88c9cc193fd9fb",
  "33fb1d1fdb0f01cc1801c9f8f1c80f41cc1c01c8cccfcc8821dcae23fafffffffa83e9ffffff5911f9ff01",
  "fbfcf1cf4c45fef901e9cc8bcf880fc8280483g12/391191fa32a33f33f72f22a3280191f9f1932c21857e",
  "66e76cf4d5a86295ac44f9f91f91f88281f9f889ef9889ff44f12c01ff6c45f72cf0a5e88a89a82f814c44",
  "f6ffffff88cff91911f1fb33f31911f10f00f0fffffff8f0f00c20ff9f88f84c44f48824f4880ff8191ff5",
  "fcc6f4faf2f04910f0ffffff1c00fffc55f6ffffffc88af8880ff4ff0282ffffff88caa9191391fa22a25d",
  "57d50f02804cf7c4f8f2804c46c41802a0ccceccffffffa842f8195f91f982c0f8fa8aff1680ffffff1c02",
  "8fecffff0802b1ffffffbf3fb36c4cc6ffffffeeeeee7d5df5fe6eef7ffdd56f4ce46c5dc4fffcc46f5cf4",
  "7cfcf46c4cc4fffffffc4cff7d5fd5fecec4fcfec4g12/7f4ccf6c4df66c4ce5ecceccec6fc44af482ffff",
  "ffccfcde59f5d3ffffff5df5934ff6a2f8f582fffc8a6cf4f65fff825cffc6c8f496c8fcfa59ff93ffffff",
  "fff48259f6825ff4ff6ef6ag13/c8fe8eeaffa22a3fa2ffffffaafaaag12/3bf3f3ff33e22f33a6fbf3b32",
  "e33a63a32e26e7fe6aa3fa6fb33fb3b3fbg10/2a2ffffff3f33ff2f33affe77f73ff3f3eabaaaaa3fa2084",
  "f8affffff88cf88191f99fa2faa191f9f8fcf890c1f88f9ff9bfc1f8cffffffcccfccce6fcc982ff8191ff",
  "9fbafaaf8ff88595f88ffffff0c2f8ffc4ffef80fafc88f88991f991800f2ffffff88c8f81911f1fa22f3f",
  "fffff2f00f02801f0f9f1ff0c20ff1803f04c44f5ffffffcc44fc1f1ff5fffffffdfff44910f03f22f3fc0",
  "0ff4c55f608f0f7f99bf9880ff1cf88afffffffcfc88fdfdddfffaaafdf999fcf888fff898ffff88fcf888",
  "fdf888fcfcfdfcfa8cfcf88ffffbf9fffeaeffff8cfcf9c8fdf99ffcf888fefefffefccefef8a8fffffff6",
  "e2fafffffffeeefeaffbfbbff2fa27f3fb36f2fa26e2fa2feffa27f3ff77f2fa26e6fe6ee6fe6ffffff7f3",
  "fb3feafb6feffa37f3fa27f2ff3ffffff6e6ff66e3fa3eeafaaff3fb3083282ffffff88d88a19119ffa32a",
  "31931bf8f98882c1580fbf19f2f32a61810824c54c59931958811f8191fd1fcd6c5f9f19f6910801f10ff5",
  "d119ffffffff810a3c89ef8881f811f5993ffffffffd9b91f59f1g12/1f5b9f5f5dd5fff9991f79951f5b9",
  "1ffffff9f7f959f59f93fffb3ffdb91fffb91dfd999ff59f11f599fffddff1f5ff1dfdfddbf7fb31f808ff",
  "fffff9ff8889ff9f9ffafa21f91910f80804fc5cffff08fff80c43f80804fd4c4ffe0848fc0f83fbfb3ff8",
  "282fff0824fbfa01f80f10f808f4fc5f64f80a1df9b999f8f80fa22a2ffffff99fb9919f39ffaf6f219139",
  "10f02f04c47c4fcf6800c028f1c4fc0cccfcc8822849a02f8f99f99f88a88fcfa884912903f22f3ffffff4",
  "c47f6f802a1c88a8fa80f81081082ffffff99d9b91911f1faf6a23913910f10800f11a0f8f2f04c54c4181",
  "0804c54c4983084881ff81fff91f8f282ffffff7f32a25f31f1fc128fffffff0810e5c89a888c1f8098fd8",
  "bffffff88c8ad191191fa22a31911918f8889191591f8f1810c008519f1915f55d5ae26a7f800f99f9f99f",
  "88281f8ff8149f2f31f00f10d019f4c65f70820b1ca8aadaa2fa7g156/88c8f8fffffffa22f21911f50f00",
  "f04c45f4f8f0f00c00ff3e22f24f54f48820f4f80ff83b3ff3ffc6f4f8f0f24910f03f22f30c0fff6e45f6",
  "fffffff99bf988fff008048affffff88cc88999dfdfa3faa1d159b4f44ccfffffffcfcc81f159f18048a4c",
  "44ccaf26aecc44fc191f99f88e88f8f4a8cfdcfcff1ff98c8c8f4c45fe0804a9c88f88880f882a0f82ffff",
  "ff88cf881b1ff1fa2fa21b5ff12f3fa2181f80f8ff801c0fc4180f804d4fc4acffd48a2fff19fff1f88fa0",
  "f9ff9149fff03f0ff1fc0fff6cfff6090fa1cfff88880ff0"]

/-- Packed bitset 46 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask46 : Nat := sunMask% [
  "d9fffbg11/dffbffdfbbffbfbbfffffffffbbfffbfdg23/bfffd9fbff9fffffffdbfffffffffd9fffdbfbf",
  "fbbfffffddg10/d9bfffffbff9g288/99f9g15/dg22/bbfbbffdfdg23/9bfddfdff99ffffffffbffffffff",
  "9f9fffff9fffffffffdffff9ff9bffffffffbg148/ddg15/9fbfff9fffffffbfff9fffffffbg16/dg12/df",
  "ffdfffffff9fff9g31/dffffdffffdfdfffdf9fff9fdf9g22/bffbffbffbg13/dfdffbdb9g15/dbdffbdbf",
  "fbfffffffdbbg14/bfbbfbfffffffffdfffffffffdfffffdfffbg169/bbg15/bbffbfffffff9dbdbg15/bd",
  "bfffffffbbffbffdffbg13/9ffdffffffbg10/dbfddfffffbbg148/dg18/bffbfbfffbbfbfffffffffbbff",
  "bbfdffffbfbfbdg13/bfffffdfff9f9bfb9g14/bfbdffffffbffffffdfffffffffdffbfb9f9bff9dffdfff",
  "fffff9ffffbf9bffffbbbfbdg18/dffff9fb9ff9fbbfbfffffffdfdffd9bffbbbbg15/d9b9ffffffffbfff",
  "fffdfdffffffffddfbfbfdg53/dfffffdfffffdg17/dg11/dg29/dg57/dg17/dfffffffdfffdg13/dfffff",
  "dfffdg47/dfdfffdfbfdffffffffdffdg14/dg44/dffdbfdfbfbfffbg53/bfbbg12/bfbg13/bfffbffffff",
  "fffbg10/bffffbbg10/bbffffbbbfbfbbg23/bbg22/bbfbfbfffbbfffbbg11/bfbfffffbfffbbbg10/bfff",
  "bbg10/bg19/bbffffbbfffbfbffbffffffffbg14/bg11/bffbffbbffffff99bdfbffffffdffdfdf9bff9fb",
  "bffbg19/dfdff9dfdff9dbff9g13/dfdfdbffffdg12/dfbdfdbfbfffffffffddffff9ffdfffbbff9f9bff9",
  "dfb9bg10/9g11/bffdfbfbg10/bbffffdffdfb9bfdff9bg21/bfbffffbffffffffdfbdbfdfb9ffffffbg15",
  "/bg11/bfbg12/bffbffbffbffbffffbg11/bfffffffffbfffffbfbbg26/bfbfffffffffbfffffbffbg14/b",
  "fbbffffffffbfbg13/9ff9fbfdbfffffffff9bbg18/dffffbbff9bb9fffffffff9b9fff9bbf99dfff9fdff",
  "fdfffffff9f9fd9fb9g17/dffd9bff9f9bff9fffbbbfffffffffbfbfffff9g27/dfddffdfddffbb9g10/bd",
  "dff9fdbfffbbfffbffffffffdff9bdfff9f9bffffffffdffbffff9dffffdffffbbg12/9ff9g10/bffbffbf",
  "b9g20/b9fdbff9b9fffffffffbbdfff9ffbfbfbbffbbg10/bfbfdfbff9bfffbfffffffffb9b9ffbfb9ffff",
  "fdg147/dg11/dfffdfffdg25/dfffdfdfdfdfffdfdfffffffffdfdg11/dg21/dfdg15/dfdfdfffdfffffd9",
  "ffdbbffffff9ff9fdfffffbfffbfbg12/bfffbbfffdfdffffff9ff9b9g15/bf9fffffffffbfdfffffffffb",
  "ffbffbfbbfffbfdffdff9ffdb9dffbbdffffbg170/bfbfbfffffdg13/dfdfdbdf9ffbg12/9fffdffffffbb",
  "fffbfffffdfffffffff9fdbffffbbg20/bfbg25/9bg30/dffdffdffdbbdbbg12/ddfdg20/dffdffffbffbf",
  "fffbfddffffdffdffd9bfbbfbffbbg144/"]

/-- Packed bitset 47 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask47 : Nat := sunMask% [
  "d9fffbg11/dfffffdfbfffffbbfffffffffbffffbg25/bfffdg13/dbfffffffffddg10/bfffffdg12/bg29",
  "8/99fdg38/bffffffdfdg24/bfddfdffddffffffffbffffffff9fdfffffdg14/bfffbg174/9fffffdfffff",
  "ffbfffbg41/dg11/dg47/dfffffffdg24/bfffffbffbg13/dg23/dbfffbdfffbffffffffbg15/bfbffbg21",
  "6/bfffbfffffffddfdg17/dg32/9ffdg18/bfddg184/bfbfffffffffbfffbg36/bg20/bfffffffffbg21/b",
  "bffffffdffdffffffffbffffffdffffffbg27/dffdffffbffbfffffffdfdffd9fffbg18/d9bdffffffffbg",
  "17/ddfffbg61/dg23/dg11/dg105/dg25/dfffffdg51/dg85/bfffbg61/bg15/bg13/bg29/bg11/bfffffb",
  "fffbg53/bg150/dffdffffffffdffffdfffffdg27/dg29/dg20/dffdg14/dg16/dffffffdfbdbg27/bfbg1",
  "1/bffffdffdffdffffffbg37/dfbdffdfbdffffffbg29/bg21/bfffffffbg11/bg15/bffbg26/bfbffffff",
  "fffbg23/bfbg30/bg12/dfbg27/bbg11/bbffffbfff9dffffdfffffdfffffffbg29/bfff9g11/bg11/bfff",
  "ffdg30/dffdfffffffbg12/dffdg20/dffffffffdf9fffffffffdffbffffbdffffdg18/9g13/bg33/bfffb",
  "g27/bg11/bfffdfbffbffffbfffffffffbfbbffffbbg153/dg11/dfffdg29/dfffffdfdg17/dg35/dg21/d",
  "g10/bfffbg10/dg26/bfffbffffdffffffffbfffbg49/bfffbffffdffbfffbfffffbg176/bg25/dfffdfdf",
  "fbg12/bg31/dffbfffffbg48/dg31/dfffffdfffbffbg40/dg14/dg11/dfffbg151/"]

/-- Packed bitset 48 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask48 : Nat := sunMask% [
  "d9fffbg11/dfffffdffbffffbbg10/bg29/bfffdg13/dbfffffffffd9fffdffffffbfffffdg12/9bg297/9",
  "9g73/dbg17/bg16/dg14/9fffbffffffffbg165/9fffffdfffffffbfffbfffffffbg16/dg65/dffffdg38/",
  "bfffffbffbg18/bfbg17/bfffbfbffbffffffffbg15/bfbffbg217/bffbg28/dbg17/bg13/9g21/bffffff",
  "ffbg149/dg28/bfbg10/bffbbffffffbfbfbg24/bg20/bffdg23/dffffbbfbffffdg11/dg60/dfdg26/ddg",
  "35/dg285/dfdg83/bfffbg61/bg15/bg13/bfffbg101/bfbg34/bg15/bbg10/bg19/bg15/bg41/bbffffff",
  "99bffbffffffdg10/dg30/bfffff9fbff9g36/dfbfffbfbfffffffffdg13/bff9f9ffffdfbg27/dfbfbg11",
  "/bfffffffffbfbfdfffbg37/dfbfffdfbfffffffbg15/bg11/bg23/bg29/bfffffbffbg26/bg11/bfffffb",
  "ffbg14/bg164/bg11/bfffffdg40/b9g10/bg25/dffffdfffff9g17/9fffffdffffbg27/bfffffbg23/bff",
  "fbffdg28/bg11/bfffffbg17/bfffffbg297/bffffbffffffbffdfdg29/bg12/bffdf9g29/dg17/bbfffff",
  "fffdffbffff9fffffdg204/bg18/dg21/dg11/dbffffbbg22/bg66/dffdbbg54/dfffffdfffffffbfbbfff",
  "fbg145/"]

/-- Packed bitset 49 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask49 : Nat := sunMask% [
  "fdfffbg11/dfffffdfffffffbbg10/bg29/bfffdffbffbfffffffdbg10/bffffffbffbfffffffdg11/dg34",
  "4/bg28/dbg17/bg16/dfffffffffdffffffffbffffffffbg149/dg15/9fffff9fffffffbfffbfffffffbg1",
  "6/dg60/dg48/bfffffbffbg38/bfffbfbffbffffffffbg15/bfbffbg217/bffbg29/bg14/dffbg13/9ffff",
  "fffffbg11/bffffffffbg149/dg21/bg59/bg20/bfbdg26/bfbbfbbffdg12/dg13/bfffdg31/bffbg13/bg",
  "22/dg18/dg15/bfdg285/dfdfffdg15/dg129/bbg14/bg13/bfffbg26/bg16/bbffbg26/bg23/bffffbg14",
  "8/bdbfffffffffdg10/dffbg33/9fbff9g36/dfbffdbfbfffffffffddffffbfffffffbff9fdbffdg148/bg",
  "12/bfffffbffbg19/bg15/bfbg27/bfbfffffffffbg23/bfbbffffffffbfbg31/dfbg27/bg19/bg10/dfff",
  "dg11/dffbdg21/dbffbfdbffdffffbbg11/bg46/b9g10/bg29/bffffdfbfffffffffdfffffffbfffffdfff",
  "fbg13/9ffdg10/bfffffbg27/bffdfdg26/bg17/bg17/bfffffbffdg294/bfffbfffffffbffdg30/bg16/d",
  "bg43/bfffffbfffbffffdffbfffbfffffbfffffbg218/dfffdg17/dg17/bbg22/bg66/dfbfbg37/dffffff",
  "fbffbffffbfdg13/bfbbg150/"]

/-- Packed bitset 50 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask50 : Nat := sunMask% [
  "f9g15/dffbffdfbfffffbbg44/dg13/dbg17/bg22/dg587/dg15/9fbfff9fffffffbfff9g37/dfffdg55/d",
  "fffdfffffffff9g22/bfffffbffbg38/bdffbffffbffffffffbg15/bfbbfbfffffffffdg210/bg27/bfbg1",
  "4/dg26/bg11/bffdg174/bffbg22/bg36/bg20/bfbfffffffbg21/bbg25/bffffffbbffdg31/bbffffffff",
  "fdfdffd9g22/dbbbffffffffbg20/bfbg185/dg17/dfffffffdfffdg13/dg57/dfffffffffdffffffffdff",
  "dg62/dffdg63/bbg14/bg13/bfffbfffffffffbg16/bg10/bfffffbfbfbg26/bbg22/bbfbg150/bdfdffff",
  "ffffdffdfffdbff9g27/dg27/dfdg20/dfbdffbfbfffffffffdfffffbfffffffbff9g154/bg18/bffbffff",
  "fffbg11/bg15/bg29/bfbfffffffffbg23/bfbg30/bffbg40/bbg16/bfffdg11/dfffffffbffff9fbg22/b",
  "bff9fffffffffbfbfffffffffbfbg45/bfdg12/dff9g20/dffbfffffdfbg23/dg18/9g13/bg37/bg27/bg1",
  "5/dfbff9bfffbfffffffffbfbfffbfb9g153/dg11/dfffdg29/dg13/dg11/dg35/dg32/bfffbg10/9g11/b",
  "g18/bffffdg11/9bg16/bg23/bfffffbffbfffbfdffdffbfffbg182/bg25/dg21/9g40/bg80/dg12/bg40/",
  "dfffffffbffffffdg15/bbg150/"]

/-- Packed bitset 51 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask51 : Nat := sunMask% [
  "99fffbg11/ddfdffdffbffbfbbfffbfffffd9dg28/bfffdbfbg10/d9ffffffffdd9fff9ffbffbbfffffddf",
  "fffdfdffdf99g297/99g16/dg11/dbffffdffdfffdg31/dbg17/bff9ffbfffffffdffdg14/99fdbffbg154",
  "/ddg11/dddf9dfdffdg14/ddfdd9fff9g12/dffdg27/9dffdfdfffffbfffbg13/dffffddddf9g38/bffbff",
  "9ffbbg17/bfbg17/bfffbfbg11/9g15/bfbg23/dg153/bbg34/bfffbfd9ffbg28/dbffbg14/bfffffbfddf",
  "fff9fffffffffbfffffff99fdbffffffffbg149/ddg17/dffdg12/bfbffffddfffffffffbfbg34/bbffff9",
  "ffffff9ff9g18/bdfffdff9ffbfbbg15/dddfffdfdfffffffffdfffffdfddg23/dg27/ddfffffffffdddg1",
  "6/dg12/dffffdfffffffffbfffffffddffbffdffdffffffffdfffffdffdfdfffdg13/bffbdg13/bg17/9ff",
  "bfffdff9g10/bg11/b9g10/bg48/dg53/dg31/ddffdfffffdg13/dfdffdg11/dg42/dfdfffbg19/dffd9g2",
  "9/bg11/bg15/bg13/bfffbffbg17/bfffffbffbg44/bg23/bffbfbbg32/bbfffffbfffffffffbbg10/bg19",
  "/bg15/bg11/bbg29/bffffbf999ffbffffffdfdffffffffdffbfffffffffbf9ffdg12/bfffff9fbff9g31/",
  "dfffddb9ff9bfbfffffffffddffff99fffffb9ff9f99ffdg146/bg14/bffffffffbffbffffffffbfbfffff",
  "bfffffffffbfffffbg29/bfbfffffbfffbfffffbffbg14/bfbbffffffffbfbg150/bg11/9dffffdg12/9ff",
  "fbfdffffdg10/bfffffbbg10/bg23/bdffffbffffff9g17/9fffffdffffbf9fbg23/bfffff9fff9f9dffdf",
  "dg15/bfbdg28/9g17/9g17/9fffff9g153/b9fffbffffffbddfffffdffdffffffbbdffbbffffdfffff9g12",
  "/bfbff9fffffff9bffdbbg11/9g12/bffbfffff9g12/bf9ffdfbbffbfddffdg300/9ddff9g11/bdfdfff9f",
  "dffddddfffffffffbg18/dfffffbg12/dffdf9fdffdfdffdfffffbbffffffffdg13/bfbffffdf9ffbg14/d",
  "fffffffffdf9ffbdfddg20/dffdbbffffffffbfbg17/bfffffffdfdg13/bfdfffffdfddffff9fbbg150/"]

/-- Packed bitset 52 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask52 : Nat := sunMask% [
  "d9fffbg11/dfffffdffbffbffbg10/bg29/bfffdg13/dbg10/9fff9ffbffbbfffffdg12/dbg297/99g73/d",
  "bg17/bg16/dg14/9g161/dg16/9fffffdg23/bg12/dg65/dffffdg38/bffbffbffbg18/bfbg17/bg33/bfb",
  "g177/bbg41/bg31/dbg17/bg13/9g18/bffbg158/dg52/bg42/bfffffffff9g23/dfffffbfbg16/dg126/d",
  "g285/dg151/bg15/bg13/bfffbg101/bg35/bbg16/bg10/bg35/bg12/bg29/bffffbfbbbfffffffffdg13/",
  "bg27/bfffffdg47/bfbg16/bffffffbffff9bg149/bg14/bffffffffbffbg26/bg35/bg17/bffbg14/bffb",
  "ffffffffbg152/bg11/9fffffdg34/bg17/bg36/9g17/9fffffdffffffbfbg23/bfffffbg30/dg28/bg17/",
  "bg17/bfffffbg226/dg65/dg304/bffffbg11/bg24/bg18/dg21/dfbfffffffffdfffffbbffffffffdg13/",
  "bfbfffffffffbg24/dg29/dffdg10/bfbg17/bg23/bfdfffffdfffffffbffbg150/"]

/-- Packed bitset 53 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask53 : Nat := sunMask% [
  "f9g15/dfffffdffbfffffbg10/9g29/bfffdg13/dbg10/9fffdffbg10/dfffffffffdfdbg298/9g16/dg24",
  "/dg31/dbg17/bg13/dffdg14/9bfffffbg154/ddg11/dfff9dfdffdg19/9fff9g12/dg30/9fffdfdfffffb",
  "fffbg13/dffffdffffdg301/bg40/d9g31/dbg17/bffffffffdffff9g17/bbfdbg200/dg53/9fffffffffd",
  "g23/dfffffffbg16/dfffffdfdg42/dg40/dg29/dg22/ddfffffdg11/dg10/dg74/bg11/bg11/bg48/dg53",
  "/dg31/dfffdg19/dfdffdg84/9g41/bg15/bg13/bg141/bg64/bg11/bbg29/bfffffffbg10/dfdg11/bg33",
  "/dg36/dg12/bg16/bffffff9ffff9g150/bg14/bffffffffbffbg62/bg20/bg14/bffbffffffffbg152/bg",
  "11/9dffffdg18/dffffdg28/bg29/bffffff9g17/9g12/9g25/bfffff9g11/dg18/dg28/bg17/9g17/9g15",
  "9/b9g18/dffdfffffffbdg14/dg25/9bffdg13/bg12/bffffffffdg12/bf9ffdfbbffffdg304/bffffbg24",
  "/dfdg50/dfffdffffdffdffffffbffffffffdg13/bg11/bg26/dg27/dg13/bfbg27/dg13/bfdfffffdfddf",
  "fffbffbg150/"]

/-- Packed bitset 54 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask54 : Nat := sunMask% [
  "fdg15/dffdffdffbffffbbg40/bfffdg13/d9g10/bffffffbg10/dffffffdffdfddg315/dg12/bfffffffd",
  "g35/dbg17/bg16/dg15/9fdfffbg154/ddg13/dfbffdffdg15/dfdg79/dffffddddfdg300/bbg38/bg34/d",
  "bg31/9g17/b9fdbg158/dg89/bg15/dg18/bg12/bg16/dfffffdfdg18/dg62/dfdg29/dg287/dffdg21/df",
  "fdg83/dg30/bg11/bg29/bffffffbg23/bg47/bg23/bg103/bg11/bbg29/bffffffbbbfffffffffdg25/bg",
  "21/9fbg45/bfbg15/99fffffb9ffff99g149/bg14/bffffffffbg13/bg21/bg29/bfbfffffffffbg23/bfb",
  "bg161/bg11/9g22/bg23/bbg10/bg36/dg17/9fffffdg295/9fffbg14/dffdg17/dg32/bffdg13/dg12/bf",
  "fbfffffdg12/bffffdfbbffbfddg303/9ffff9g23/dg31/dg21/dg18/bffffffffdg13/bffffffdf9ffbg2",
  "6/9fffffddg20/dfffbbg10/bg25/dfdg13/bfdfffffdfddffffbffbg150/"]

/-- Packed bitset 55 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask55 : Nat := sunMask% [
  "fdg15/dfffffdffbffffbbg10/bg29/bfffdffbg10/dbg10/bffffffbg10/dg11/dg373/dbg17/bg16/dg1",
  "7/dbg157/ddg15/bfffffdg19/bg16/dg60/dffffdffffdg38/bfffffbg41/bfffbfbg11/bg15/bfbg220/",
  "bffbg29/bg17/bg13/9fffffffffbffffffffbfdbffffffffbg149/dg89/bbg11/bffdg26/bffbfbbg15/d",
  "g89/dg322/dg21/dg63/bg65/bg15/bg13/bg30/bffbg44/bg23/bg39/bg16/bg30/bg15/bg11/bbg29/bf",
  "fffbfbbbfffffffffdg10/dffbg33/9fbff9g36/dffffdbfbfffffffffddffff9bfffffbbff9f9bffdg146",
  "/bg14/bffffffffbg35/bg29/bfbfffffffffbffffffffbg14/bfbbg161/bg11/bg46/bbg10/bg29/bffff",
  "ff9g17/9fffffdffffbfdg62/dg363/dg304/bffffbg55/dg21/dg17/bbffffffffdg13/bfbffffffbffbg",
  "24/dg29/dfffbfffffffffbfbg25/dg15/bfdfffffdffdffffbfbbg150/"]

/-- Packed bitset 56 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask56 : Nat := sunMask% [
  "fdg15/dffbffdfffffffbbfbfffbfbg32/bfffdffbg10/9bfbffffffffbffbfffbfffffffbffdffffffbfb",
  "dfdg586/ddg15/bdffff9g14/75f5g18/7f7g10/bffffff7dg39/dfdf75d7df1g326/bg11/bdbg19/99bdb",
  "ffffffff9bfbg14/dffbg13/9fffffffffbffffffffbfdbffdffffbfbg148/dfff7g12/bf35f9ffffffff7",
  "7f7ffbfbg33/7ff7fdg11/dfff5ffffffffbfbdff75f5ff7dfffff7f7bff5bfffbffbbb3ff7dffff7fffff",
  "fdfffff5ff5f1ffbfff5f37f7ff3df5g14/77g16/bffdg17/7ffffff5ffffdg17/7ffffffffbffbdfbg149",
  "/7ff7g12/7f7fffffffff7ffffdff7ff7g14/7ff7g19/dg15/7g41/dff7ff5dg14/dff5ff5g11/7fffff7g",
  "39/bg28/5ff5g21/bg10/bbffb7ffffffbg18/bf7f7ff37f7g14/77ffbf3ff7ffffffff7ff7fb3g27/bf37",
  "ffff7fbffff7f7fffff7ffbg11/7g15/3f7ffbffffff3fffbg21/7g17/7fffbf7g13/bg11/bbffffffbf7f",
  "bfffffffff7fffffffbbbf7fbf99fff7ffffffdg10/dg14/b7f5g15/7ff1dbff1g36/dbbff93fb7f7fffff",
  "fddfff719f7fff9bff9b9bff1g146/bfbg12/bffbffbffbg11/bfbg18/77fbg14/7g14/bfb7ffffff7fbfb",
  "f7fbff7g12/7fbfb3fffffbffffff9f3fbbg14/3fffffffff7f3fbfffbdbg18/73f3fb3g12/bf3g10/dfff",
  "dffffff7f3ffdffbdffdf7dbffffffffd7dfffdbffbffffffdfffbbg11/9bg21/bg23/bbg10/bfdg16/dg1",
  "0/bffffffdg17/9fffffdbfffbbdg11/dffdfdg12/5ffff5g24/7ffdf5g11/5fff7g13/7ffffffdfffff7f",
  "fffffffdffffffff5ff7fdg157/bfffbg11/bffbg19/bg35/bffbbg13/bfffffffffbfbbg18/bbfffffbbf",
  "bbffffbbg300/9ffff9g12/dff7f5fffffdg15/7g15/dfffdg17/5g15/7f79ffffffff5f7fffffff9fff9b",
  "bfffb9fffbbg24/9ffffffff5g20/dfffbg10/7bg25/dg11/9ffdbffff7ff5ffdffffffbbg150/"]

/-- Packed bitset 57 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask57 : Nat := sunMask% [
  "fdg15/dfffffdfffffffbbfffffbg34/bfffdffbg10/dbg10/bffffffbg10/dg11/dg587/dg15/bfffff9g",
  "15/dfdg79/dg350/bg35/bg14/dffbg23/bffffffffbffbffdg155/dg16/bffffbg14/bfbg50/dfffdffff",
  "ffffbfbdg18/bfffbfffbffbfbbg15/dfffffdffffbffbg11/bdg62/dg34/bffbg226/dg57/dfffffdg15/",
  "dg63/bg28/dffdg21/bg11/bg29/bffffffbg23/bg47/bfffffffbg15/bg27/bffffbg54/bg15/bg11/bbf",
  "fffffbfffbg17/bbffffbfbdg10/dg10/dg14/bffdg18/9fbff9g36/dfbff9bfbfffffffffddffffbfffff",
  "fdbff9fdbff9g161/bfffffbffbg11/bfbg21/bg29/bfbfffffffffbg23/bfbbg44/bfffffbg21/bfbffbg",
  "14/bg10/dfffdg11/dffbg22/dbffbg11/bg11/bbg21/bg23/bbg10/bfdg52/bg10/bbg12/dffdfdg45/df",
  "dg11/dg654/bffff9g23/dg31/dfffdg17/dg18/bffffffffdg13/bfbfffbfffffbg33/dg20/dfffbg37/d",
  "g15/bg17/bbg150/"]

/-- Packed bitset 58 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask58 : Nat := sunMask% [
  "g17/dfffffdfffffffbbfffffbg34/bfffdffbg10/dbg10/bffffffbg10/dffffffbffdfdg609/9g15/dfd",
  "g39/dg39/dfdffddfdf9g340/bg35/bg31/9g20/dbg175/bffffbg14/bg40/dg11/dfffdffffffffbffdg1",
  "8/bfffffffbffbfbbg15/dfffffdffffbffbg11/bdg34/bg59/bffbffbg226/dg57/dfffffdg15/dffdg60",
  "/bg53/bg41/bffffffbg23/bg47/bfffffffbg15/bg103/bg11/bbg29/bg18/dg25/bg69/bfbg15/99ffff",
  "f9bffff9bg164/bfffffbffbg11/bfbg21/bg29/bfbfffffffffbg23/bfbbg174/bg21/bg23/bg11/bfdg6",
  "3/bg329/bg35/bffbg14/bfffffffffbfbbg18/bbfffffbbffbfffffbg300/9ffff9g23/dg31/dg21/dg18",
  "/9ffffffffdg13/bfbfffbg39/dg20/dfffbg11/bg25/dg11/dffdbfffffffdffdg158/"]

/-- Packed bitset 59 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask59 : Nat := sunMask% [
  "g17/dfffffdfffffffbbfffffbg41/bg10/9bg28/dffffffbg614/9g15/dfdg79/dfffffffffbg340/bg19",
  "/9ffdbg11/bg53/bfffffffbg167/bf7ff9g14/bg35/7g29/bffdfff7g14/bff7ffffbfffbb3g15/dfffff",
  "5ff5f1g15/df5g15/7g37/7g29/7g12/dg167/7f7g20/7g37/dg15/7g44/7ffdg15/dff7g20/7g39/bg28/",
  "7ff5g63/bffffff37g17/7ffff3g11/7fffff7g29/b7ffff7fbg15/bg27/bf7ffbg10/bg21/7g23/7g13/b",
  "g11/bbg30/bg17/dg10/dg14/b7f5g15/7g50/3fb7f7g12/3bf7ffffbfffb9bffdg161/bfffffbg14/bfbg",
  "18/7ffbg29/bfb7ffffffffbg23/bfb3g32/7g11/bfbffffdg19/73f3fbbg14/3g10/dfffdffffffff3ffd",
  "ffbfffdffdbfffffffff7fffffbg27/bg21/bg23/bg11/bfdg59/bfffbg306/bg22/bg35/bg17/bg31/bbf",
  "fffffbffffffffbg300/9ffff9g17/dfffffdg31/dg21/dg18/9g23/bbfffbg39/5g20/dfffbg10/7bg37/",
  "dffdbg169/"]

/-- Packed bitset 60 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask60 : Nat := sunMask% [
  "g17/dffbffdfffffffbbfbfffbg38/dffbg10/9bfbg11/bg14/dg11/dg604/dffff9g15/df5g79/dffffff",
  "fff7g338/bdbg20/9g12/bfbg14/dffbg32/bffbffdffffbfbg165/bf3ffbg50/7ff7g26/bfffff75f5g12",
  "/bff7ffffbfffbb3ff7g12/dfffff5ff5f1g14/3df5g14/77g19/dg17/7g29/7g12/dfbg188/7g14/7ff7g",
  "19/dg15/7g44/7ff5g15/dg23/7g39/bg28/7ff5g21/bg22/bg18/bffffff37g16/77ffff3g11/7ffffb3g",
  "27/bfb7ffff7g17/bg27/bf7ffbg32/7g17/7fffff7g13/bg11/bbg20/7fffffffbfbf7fbg13/dg10/dg14",
  "/b7f5g15/7ffffbg41/bffb3fb7f7ffffffddffff3ff7ffffbfffbdbff1g161/bffbffbg14/bfbg18/7ffb",
  "g29/bfb7ffffffffbg23/bfbbg32/bg11/bfbfffbfbg21/bg17/bg23/bfffffbg23/bg27/bg21/bg35/bfd",
  "g59/bfffbg16/dfdg45/dg17/7g13/7g12/7g17/7ff7g175/bffbg19/bg35/bg17/bfffffffffbfbbg25/b",
  "bfbfffffbbg471/5g24/bg71/bg151/"]

/-- Packed bitset 61 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask61 : Nat := sunMask% [
  "fffa8efffffffffbfcffbbfdfeeaaffbbb9fffbbfdfbbffffffeeeg19/cfafcffbffdfffffff9bf9g11/bc",
  "ffaaffffffdffceffefffffffdeeccfdbffcg144/affbg11/bffbffbfffffbfffffbg20/effffffffbg11/",
  "bffag23/efffffbffbg14/bffbg179/ddffffffffbff9ffffb9fffefeg14/ba98fffffffffefeffbabg21/",
  "bbffffff9fffdfdfffdfdffffefafffefcfffffffeffffeg11/9dbfff9fffffedbf9f9fffffdfafbg15/cf",
  "8fffffffffcfcfcg43/cfdfefffefff8faf8fffffffffdg25/e9fb9fbffbbg14/effeg16/b9ff9fbffbfff",
  "fffffbg15/bfbbfbffffffdffdfeg17/ag169/ebebfffffffffbf9ffbbfbfffffeffefffff9feg10/bfag1",
  "4/dffdg23/cffcfdfffffeaffcfeffffbg15/cfedfcdffffdg10/dfffffddfffffffdfdceefffeffcedcdg",
  "12/eeeg14/dg11/dffedfffcffcfdcedffffefeffcffcffdffccefbc8bg12/bbbfbbfefaafffffffffbbbf",
  "fafbbbfdfddg20/efbfffffefdg10/9dffffffefbfa9fffcfdfdfdfffffdffbffabfffba9bffbf8deffcfe",
  "ffffff8fffff9bf9f9ffbbffdffdfdffbffdfffffffffefeeeffffffbafcfffffffcfcfceag22/dbbff9g1",
  "3/cfffefffffffffaf8fdbfffffeefeffffffefeeg27/effeffffeeeeefefffefeeeg12/efeeg24/eeg13/",
  "effffffeeg14/efecceffffffefeefeffffffffeeeffffdddfffffdfffffeffffdfeffeg21/dfcg34/eccf",
  "feedfeffeeeffffffdfdffcdeffc9affffffcffcfefbfffbfffffffffdg30/8efffffffefcffcefdg29/ef",
  "ffefeeg14/efeceffffeaefbfaaffffffeffffag13/bfbfbffbbffffbbag15/bfeefffffffbffaefbbbfbg",
  "26/bbg22/bafeffffaaefffaag12/bfbfbbffbfaebfbfffffffbfffbfeag29/ebfbg11/bfbg11/aeg20/bf",
  "efffbfbaffbfbfbffefeffffff8feefabfbffdfeag11/bffdg12/eefffffceffcg12/cceefdg18/cfbff8b",
  "faefffcfeffdcffffbffeffffbff9fdbff9g148/afffffffeffffaffbfbbffbfffffbfbfffbfbffeafaaff",
  "ffeeffffffffafeeffffffffefeg15/bfbfffffffffbfabg20/bfbg13/afbe9ag12/dbb99ffffffffbbbbf",
  "ffbbbffeffbffffddfeffefffabbbeg14/bbfdfffffffdffddffffffebbff89fb8fffdffdfffffffffbebf",
  "f8bffafdbf99fff99bfffffffffbfbbff9g17/b9g10/ddg10/bfdg10/bf9ff9f9g22/bffffdfbfffddffff",
  "dg13/dffffbbffaaffffffff9ff9f8ffffffffaffebfbbfbffffffffeg17/a8fcffffffffe8ffaffbfbfff",
  "fffffbfffffffffcffffe9fbff9dfffffdfedfeffaag160/bafaffffffbffbfbfbbbfffefeaefffffffffb",
  "bfffffaafffefefffffffabefefffffffffaag17/bfffffffffbfabffbbfbg15/eeffeffeeffbfaabfffaf",
  "ffffff9fe8ffffbfbffeaaafffffffffbbffffbfbffffdeffffffffdf9bffffffffeaeaffcaafffffffffd",
  "bfffffffffcfffff9fa8fffdfffffcfdffbfbfbfffeaefffbfag157/9g12/efaffdff9fffffffffeffffff",
  "fcffeefeg15/8fag38/ddfffffeg11/9g13/ccbffffffcffcfeg10/eeg21/ceeg10/8g42/efffffbdffccf",
  "fffffeg10/9bffffaag144/"]

/-- Packed bitset 62 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask62 : Nat := sunMask% [
  "fffa8efffffffffbfcffbbfdfeeaaffbbb9fffbbfdfbbffffffeeeg19/8fafcffbffdfffffff9bf9g11/bc",
  "ffaaffffffdffceffefffffffdeeccfdbffcg144/affbg11/bffbffbfffffbfffffbg20/effffffffbg11/",
  "bffag23/efffffbffbg14/bffbg179/ddffffffffbff9ffffb9fffefeg14/ba98fffffffffefeffbabg21/",
  "bbffffff9fffdfdfffdfdffffefafffefcfffffffeffffeg11/9dbfff9fffffedbf9f9fffffdfafbg15/8f",
  "8fffffffffcfcfcg43/cfdfefffefff8faf8fffffffffdg25/e9fb9fbffbbg14/effeg16/b9ff9fbffbfff",
  "fffffbg15/bfbbfbffffffdffdfeg17/ag169/ebebfffffffffbf9ffbbfbfffffeffefffff9feg10/bfag1",
  "4/dffdg23/cffcfdfffffeaffcfeffffbg15/cfedfcdffffdg10/dfffffddfffffffdfdceefffeffcedcdg",
  "12/eeeg14/dg11/dffedfffcffcfdcedffffefeffcffcffdffccefbc8bg12/bbbfbbfefaafffffffffbbbf",
  "fafbbbfdfddg20/afbfffffefdg10/9dffffffefbfa9fffcfdfdfdfffffdffbffabfffba9bffbf8deffcfe",
  "ffffff8fffff9bf9f9ffbbffdffdfdffbffdfffffffffefeeeffffffbafcfffffffcfcfcaag22/dbbff9g1",
  "3/cfffefffffffffaf8fdbfffffeefeffffffefeeg27/effeffffeeeeefefffefeeeg12/efeeg24/eeg13/",
  "effffffeeg14/efecceffffffefeefeffffffffeeeffffdddfffffdfffffeffffdfeffeg21/dfcg34/eccf",
  "feedfeffeeeffffffdfdffcdeffc9affffffcffcfefbfffbfffffffffdg30/8efffffffefcffcefdg29/ef",
  "ffefeeg14/efeceffffeaefbfaaffffffeffffag13/bfbfbffbbffffbbag15/bfeefffffffbffaefbbbfbg",
  "26/bbg22/bafeffffaaafffaag12/bfbfbbffbfaebfbfffffffbfffbfeag29/ebfbg11/bfbg11/aeg20/bf",
  "efffbfbaffbfbfbffefeffffff8feefabfbffdfeag11/bffdg12/eefffffceffcg12/cceefdg18/cfbff8b",
  "faefffcfeffdcffffbffeffffbff9fdbff9g148/afffffffeffffaffbfbbffbfffffbfbfffbfbffeafaaff",
  "ffeeffffffffafeeffffffffefeg15/bfbfffffffffbfabg20/bfbg13/afbe9ag12/dbb99fffffffbbbbbf",
  "ffbbbffeffbffffddfeffefffabbbeg14/bbfdfffffffdffddffffffebbff89fb8fffdffdfffffffffbebf",
  "f8bffafdbf99bff99bfffffffffbfbbff9g17/b9g10/ddg10/bfdg10/bf9ff9f9g22/bffffdfbfffddffff",
  "dg13/dffffbbffaaffffffff9ff9f8ffffffffaffebfbbfbffffffffeg17/a8fcffffffffe8ffaffbfbfff",
  "fffffbfffffffffcffffe9fbff9dfffffdfedfeffaag160/bafaffffffbffbfbfbbbfffefeaefffffffffb",
  "bfffffaafffefefffffffabefefffffffffaag17/bfffffffffbfabffbbfbg15/eeffeffeeffbfaabfffaf",
  "ffffff9fe8ffffbfbffeaaafffffffffbbffffbfbffffdeffffffffdf9bffffffffeaeaffcaafffffffffd",
  "bfffffffffcfffff9fa8fffdfffffcfdffbfbfbfffeaefffbfag157/9g12/efaffdbf9fffffffffeffffff",
  "fcffeefeg15/8fag32/bfffffddfffffeg11/9g13/ccbffffffcffcfeg10/eeg21/ceeg10/8g42/efffffb",
  "dffccffffffeg10/9bffffaag144/"]

/-- Packed bitset 63 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask63 : Nat := sunMask% [
  "g17/dffbffdg53/dfffffdffffffffbg17/bg26/dg500/bfbg16/bg22/bffffff9g11/dffffffbg30/dfff",
  "ff9ffffffdffff9fffffffffbg31/dg57/bf9fffffffffdg26/dfbffbg38/bdfffffffbffffffffbg15/bf",
  "bbfbffffffdffdg210/bg29/bg53/bg177/bffbg22/bg47/bfffffffffbfbg29/bbg29/dffbbffdg71/dfb",
  "g30/bf9g185/dg101/dfffffffffdffffffffdffdg416/bg16/bffbffdg78/dfbfffbfbfffffffffdfffff",
  "bfffffffbff9g167/bffffffffbfffffffbg11/bbg14/bg29/bfbfffffffffbfbg21/bfbg33/bg41/bg45/",
  "bfbg23/bffbfffffffffbfbfffffffffbfbg60/dff9g29/dfbg23/dg18/9g13/bfffffbg59/bg15/dfbff9",
  "g14/bg161/bbfbfffffffffbfbffbg26/bg27/bg28/bfffffbbfbg30/bfffbg10/bg11/bg36/bg16/bg26/",
  "dffbg14/bfffbg352/dg12/bg48/bg22/bbg150/"]

/-- Packed bitset 64 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask64 : Nat := sunMask% [
  "g17/dffbffdfffffffbbg10/bg33/dffbg10/dbg17/bg10/dg11/dg603/9fffff9ffffffdbfdf9fffffffb",
  "g19/dfffffffffdfdfdg43/dfdg52/bdfbg38/bfffbfbffbffffffffbg15/bfbffbfffffffffdg19/bg170",
  "/bg16/bffbg14/bg12/bfbg14/dg38/bffdffffffbg167/bffbg80/bfbg19/bfffbfffbffbffbg15/dg10/",
  "bffbfffdffdg28/bg16/bg22/dg34/bfdg181/dfdg43/dfdg41/dg13/dfdfffdg15/dg17/dg112/bfbbg11",
  "/bg13/bfffbg10/bg15/bg16/bbffbg26/bg23/bg153/bg11/dg10/dffbg34/dfffdg36/dfbff9bfbfffff",
  "ffffddffffbfffffffbff9fdbff9g148/bg12/bffbffbffbg35/bg29/bfbfffffffffbg23/bfbg33/bg11/",
  "bg18/dg10/bg17/bg10/dfffdg11/9ffbdg21/dbffbffbff9ffffbbg11/bg47/dg10/bfdffdg24/bffffdf",
  "bfffffffffdg18/bbg12/dffdg47/dfdg227/bg14/bg26/bg56/bffbg35/bbfffbfffffff9ffdffffbg42/",
  "dbfffffffffbfffffbg27/bfbg12/dffbfbfbfffffffffbfbg196/dg21/9g121/dg12/bg48/bg22/bbg150",
  "/"]

/-- Packed bitset 65 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask65 : Nat := sunMask% [
  "g17/dffbffdfffffffbbfbfffbffdffbg32/dffbffdfffffff9bfbg15/bg10/dg11/dg172/bg59/bg230/d",
  "g89/dg49/9dffff9ffffffdbfff9fffffdfbg19/dfffffffffdfdfdg43/dg336/bg11/bfbfffbfbg14/dg1",
  "2/bfbg14/dg38/bffdffffffbg165/bfbffbg19/bffbbfdfdg52/bffffffdfdg12/bfffbfffbg32/9ffbg1",
  "1/bffdg35/dg62/bg182/dfffffdg101/dg15/dg145/bg13/bfffbffbfffffbfbg15/bg16/bbffbg26/bg2",
  "3/bfffffffbg24/bffbfffffbg11/bffbg32/bg11/bfbg11/bg21/bfffffffbfffbfbg24/dg14/bffdg36/",
  "ddfffdg20/bfffbfbfffffffffdfffffbfffffffbffffdbff9g161/bffbffbffffffffbfffffbfbfffbg17",
  "/bg29/bfbfffffffffbg23/bg35/bg11/bfbfffbfbg21/bg17/bg23/bfffbfbg23/bfffffbfbbg17/bbffd",
  "g18/bg35/bfdffdfdg22/bffffdg30/bg13/bffdf9ffffffffbfffbfbg29/bdg28/bg15/9fbg17/bg176/b",
  "ffbg19/bfffffbbg28/bg27/bfbg35/bbg12/9fffffffbg17/bg25/bfffffffffbfffffbg11/bg15/9fbg1",
  "5/bfbfbfffffffffbfbg340/dg12/bg71/bg151/"]

/-- Packed bitset 66 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask66 : Nat := sunMask% [
  "g17/dffbffdg20/bfffffffeg24/dfffffdffffffffbg17/ag11/effeffffffffefeg151/bffbg23/bg26/",
  "eg20/bffag23/eg206/dg22/eg17/adg10/efeffffbg29/9g16/efefffffeg24/9fffff9ffffffdffff9ff",
  "fffffffbg17/dg11/dfdg47/efffffffffbg11/dg26/9fbffbg18/eg19/b9fffffffbffffffffbg15/bfbb",
  "ffffffffdffffeg206/bfffffffeg65/eg11/eg25/cfedfffffffdg27/defffffffffedg14/eg16/dg14/e",
  "fffffffefdfefffffefefffffefffffffffbffbg14/bffbfffbg17/bfbg54/efbfeg19/bffbfffffbg31/9",
  "ffbbg50/eg25/bg20/eg30/efeg37/efeg23/eg49/eg27/effffeg17/dg11/eg70/efffeg24/dfbfffffff",
  "ffdfefffffbg94/eg17/eg19/effffeg58/eg197/eg13/bg16/afffffdg30/eg23/eg23/efffffbg11/dff",
  "fffbg173/effffaffffffffbg17/affaffffefffffffffag11/efeg15/bg11/bfeg21/bg17/bg17/bg33/e",
  "g26/bg22/bfffbfbbg22/bg12/9fbg11/bfffdg56/9ff9f9g27/dfffffdg38/9g13/bfffbfbg11/eg36/bg",
  "10/bfffffffffefffff9fbfffdfffffffeffeg164/bbfbg11/bffbg26/ag56/bfffffbbg32/bg19/bfffff",
  "bbg24/eg21/afeffffbg26/dfbbg14/bfbfffffeg309/effdfeg33/deg61/dffdeffffffeg162/"]

/-- Packed bitset 67 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask67 : Nat := sunMask% [
  "9f9f99ffffff898f88f98ff8c98f88999f99ed8f8cbbcf8acdcfceffffff899f88fd8f88f9df99ffffff99",
  "9ffcfbafaeffffffcddfdf8f8f898d8f8b998fc8afafabf98f88fffffffffdfdabfffa89fdfffbfdf8f9fd",
  "f899fff9c9ffff8bfdfbcdfdfcddfdfcfffffff9fdf9ffffff89fff8g18/89fdffcffff98dfff899fdf9ef",
  "fffef9fdf8ffffff9f9999abfbab89898ff99989ffffff999f99f98f8d8bf98fffffffcffdcd8df989f999",
  "99f99b9989fdf9999b8df98d8dffffff89999f8f89898d8f89fbabfbffabafffafabffffff9f9b99effbaf",
  "fffffff98b888d8b88999f99f98ffe9fcb8aefefeeffffff899b88fdcfccf99b9989fb8899df8cfbabaeff",
  "ffff899b8fff9b998fab8899fbc8afabaag12/df99dbebffaafffffffd89cac989fad9bf9fc98f8ecfc9aa",
  "ffffeecdfdcef9998af9898afbbbbbc9f98ad99f8ef9898fffffffebbbag13/d989caefabaaf9998afffff",
  "f9ff9f9abfbabf9f999fbf98889f98ab9ffd9c9ff8f8bfb8affffffddfdcc89f989f9f988fdfdddf9fd889",
  "9fb8cf9fd8cffffff89f98fcfff89ffffff99f9c8bffbfbf9f9f8ffffff9f99fdaffbfafd89f9fdcdff8d8",
  "df89d9ff9cdcffeffffffcdcdfccdddfc8d99f8fd99f9fd99f98df9f89f9bfcfd89fcg12/8f89f98d8bf8f",
  "fffffafabfafdddfdffffffffd999fbfbaaa9c9a8f9c98fa9d988b9df99e9cf8dabc9ffedddecedfddce9d",
  "988f9c9f8fbffbbb9f999b9dbacf9c98cffffffa9d98fafcf89adcb9cb9c9c8ffffffffc988g12/abfffbe",
  "fcffcfdcdfcfffffff99fffed8ffcabcdfbefcdfcfdddfdbbbffff99df9f9bdf9ebfffab99ffefdcdfcfff",
  "fffadbfffffffffbf8ff8f9cdf8ffaffbf98ff8g15/baa89a98ffb8ffca98d88b9ff99c98f8c9fdb9bcdcd",
  "cccdddce89d988f98988ffffff89f988df9b8cf9f98cffffffc9d98fcf89898d8b8a9989c8ffabaaf99f88",
  "g12/afffaeffffffffafeabfafaaffffffefefeeafefaaefefeeg14/bfbbffbfbbafffaabfbfaeffafaeff",
  "ffffafbfafffafabbffffbffeffbafafbaffffbaffffffdf9dd9bbffeaf99dc8f9fddd8f9dd8dddfdfc99f",
  "cd8bfdcaffffffcddddc8f9dc8f99dc8fddddfc9fdc8999fccfd9dccffffff999ddf8f9dc98d9fc8f9bfc8",
  "afbfeaf99fc8ffffffff9f9babffaa898faafffd8a89f9ffffffffc9cf8e8be98acdcdcecdfdff89998afd",
  "89aefffbdba9f98a99db8ef989ceffffff899d9f8f898bffffffb989cbefefeef9898effffffdfdfddffff",
  "fecfffccffffffddcfccdddfddcddfcccfcfcecdcfecdddffdcddfccfffffffddfddcdfffcddffccfdcfcd",
  "g12/cfcfcdcdcfccdfcfccefefeefddfccffffff9ff99fabfbaa89f988fbf98889fda8fdffddcfff8c9bf9",
  "9bffffffcdfddc89ff88f9fd88ffffff89f98899fb8cf9f9ffffffff89f98fafffabaffbaa99f9c8affbeb",
  "fdfdccffffffffdffdefffeeefffeefddfcdeddfecffdffdeddfccffdfcefddfccedffcceddfccffdfccfd",
  "dfdfedffccfddfcffddfddffffffedffffefdfcdeddfccfddfddefffeefddfecffffffdfdfdfefffefcdcf",
  "cefdcfccddcfcfdddfddcdcfcccfdfcefffffffddfcccddfccfffffffddffdcdffccdfdfddffefeeffffff",
  "cddfcfcfcfcdedcffcdfffcdefefeefdcfdcffffffdffdddffffffcdcdcefdddedcdcdccfddfddcdcfcecf",
  "cdcecdcdeccdfdefefffeefdcdccfdfffdedfdcefffffffdcdccffffffcdddcfefefefcdcfccddcdcfefef",
  "eeffcdccffffffdf9999ebfbaac98998fdcfccf98f8cf99f99ffffffdbc98acdcdcccfddcccf99a8f98988",
  "f9fb9fc9ff88d99bfcf98bacffffffd999ffcf898dcf8b88d989c8efabaef98988ffffffbf9999affbaaed",
  "cdccfd8988bd8989bdff9ded8f8cafc98aefffeefdfdccad99c8fd8ff8ffd99faffbbfbdfb8cff898cffff",
  "ffad998fffffffad8bf8bd89c8afabaefdddccffffffbfbfbfeffffecb8b88fb8b88ffffff9f9f99cfaf8e",
  "cfcfefcfcfcccfdfcf8b9b8ffb8b88fb9b99fbfb889b9bfcffefccffffff8bfb8f8f8b899f9f9bdbfbd9af",
  "afaafb8fc8ffffff9ff999abfbaafbebaaf9f98889e98f9fff99d9ff9d8be9faefefeeddfddd89f9a8f9f9",
  "8ffdf999a9f9af99fb9cfbebeeffffff89fbafcfe9898deb88f9eff8bfebaef9ed8dg12/abffba8f8f9fff",
  "ffff898ff8b99f99cb9ffcdfcfdeffffffcddfdcabffbaf98f98fd9fdfbbff9ff99f9cf99f9dffffffafbf",
  "bfcfaf998d9f98998ff8afafbaf99f98ffffffff99b9abfbaf99b999f9ff88fffffffddfddc9cffc8bc98a",
  "cdfdcccdfdcc89d988f99988f999f989f98a9f9f8cf9898cffffff89998f8f89898dab989989c8fffffff9",
  "899cffffffff99f9ebfbfaf999f9f989ffe9f9f8ffbffbf99fffebf9faedcdfcedddfce999f8f98df8ff99",
  "f9f9f9fff99ffdf99bfcffffffe9bbffef99f9ef8bf8f989f8ffbbfbfdcdfcffffff9fd99ffffffff9c9af",
  "f9c9ff89cbaf99dffff9cf8f8bd98fcdcdcfcdddcf89d98ffff98ffddddf89fb8g10/bafffffff89d9ffcf",
  "c98fbddb9ff9c9cfafebafffc98fffffffdfffddbffbab898988f99b8f8999c899bf99c98f8fcfcfceffff",
  "ffcdddcc899988fda988f99f99a9ffa8999b9cf9f98fffffff89998f9fd9998dcb8a9989c8ffabbaf98d88",
  "g12/abfbbffffffff9899f8b8f9fdddfdfd99fff9bc99fffcdffcddddfabfbfff999bffd9dffffffffb99f",
  "9ff98b9fffffff89bb9f8f8bbf8d8f9g14/98d9g13/ebffaae9f98cf9f9fcc9f9a8ffffffedfffcdbff9bc",
  "dfdcccdfdccc9f98ff9f988fff999c9fd88d9fb9dg12/c9f98fcff989ffffffddfdcceffbaaf9f988g150/"]

/-- Packed bitset 68 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask68 : Nat := sunMask% [
  "9f9f99ffffff898f88f98ff8898f88999f99c98f8c8bcf8acdcfccffffff899f88f98f88f99f99ffffff99",
  "9ffcfbafaeffffffcddfcf8f8f898d8f88998fc8afafaaf98f88ffffffdffdfdabfffa89fdfff9fdf8f9fd",
  "f899fff9c9ffff8bfdfacdfdfccdfdfcfffffff9fdf8ffffff89fff8g18/89fdff8ffdf98dfff899fdf8ef",
  "fffef9fdf8ffffff9f9999abfbab89898ff98989ffffff999f99f98f8d8bf98fffffffcdfdcd89f989f999",
  "99f9999989f9f9999b8df9898dffffff89998f8f89898d8f89bbabebffababffababffffff9f9b99abfbaf",
  "fffffff98b88898b88999f99f98ffc8bcb8aefefeeffffff899b88fdcfccf99b9989fb88999b8cfbabaeff",
  "ffff899b8fff9b998f8b8899fbc8afabaag12/df999bebffaafffffff9898ac989fad99f9bc98f8ecbc98a",
  "efefeecdfdcef9998af9898afbbbbbc9f98ad99b8ef9898fffffffebbbag13/d989caefabaaf9898afffff",
  "f9ff9f9abfbaaf9f999f9f98889f98899ff99c9ff8f8bf98affffffcdfdcc89f988f9f988fdfdddf9f9889",
  "9fb8cf9f98cffffff89f98f8fff89ffffff99f9c8bffbfbf9f9f8ffffff9f99f9affbfafd89f8fdcdff8d8",
  "9f89d9ff9cd8ffcffffffcdcdfccdddfc8d99f8fd99f9fd99f98df9f89d9bfcfd89fcg12/8f89f98d8bf8f",
  "fffffafabfafdddfdffffffbfd999fbfbaaa9c988f9c98fa9c988b9df99e9cf8cabc9ffedcdccedddcca9d",
  "988f9c9f8fbfbbbb9f999b9db8cf9c98cffffffa9d98fafcf89adcb88b9c9c8ffffffffc988g12/abfffae",
  "dcffcfdcdfcffffffb99fffe98ffcabcdfaedcdfcfdddfdabbffff98df8f99df9abfffab99ffcfdcdfcfff",
  "fffa99fffffffffad8ff8b98df8ffaffaf98df8g13/bfbaa89898ff98ff889898899ff99c98f8c9bd99bcd",
  "cdcccdddcc899988f98988ffffff89f9889f9b8cf9f98cffffff89998f8f89898d8b889989c8ffabaaf98f",
  "88g12/afffaaffffffffafaaafafaaffffffefefeeafefaaefefeeg14/bfbbffbfbbafffaabfbfaeffafae",
  "ffffffafbfafffafabbfffbbbfaffaafafaaffffaaffffff9f9dd9abffeaf99dc8f9fdd98f9dc8dddfdfc9",
  "9fcc8bfdcaffffffcdddcc8f9dc8f99dc8fddddd89fdc8999fccf99dccffffff999ddf8f9dc98d9fc8f99f",
  "c8afbfeaf99dc8ffffffff9f9babffaa898f8afff98a89f9ffffffffc98f8e8bc98acdcdcecdddff89998a",
  "f9898afff99b89f98a999b8ef9898effffff89998f8f898bffffff9989caefefeef9898affffffdfdfddef",
  "fffecdffccffffffcdcfccdddfddcdcfcccfcfcecdcfccdddffdcddfccfffffffddfddcdfffcdddfccfdcf",
  "ccg12/cfcfcdcdcfccdfcfccefefeefdcfccffffff9ff99fabfbaa89f988f9f98889f988ddffddc9ff8c9b",
  "f99bffffffcdfdcc89ff88f9f988ffffff89f98899fb8cf9f9ffffffff89f98faffbabaffbaa99f9c8affb",
  "aafdfdccffffffffdfddefffeeefffeefddfcceddfccfddffdeddfccefdfceeddfcceddfcceddfccfddfcc",
  "fddfdfedffccfddfcffddfddffffffedffffefdfcdeddfccfddfddefffeefddfccffffffdfdfddefffefcd",
  "cfccfdcfcccdcfcfdddfddcdcfcccfcfcefffffffddfcccddfccfffffffddfddcdffccdfdfddffefeeffff",
  "ffcddfcfcfcfcdcdcffcddffccefefeefdcfccffffffdffdddffffffcdcdccfdcdcccdcdccdddfddcdcfcc",
  "cfcdcecdcdcccdddcfefffeefdcdccfdfdfdcdfdccfffffffdcdccffffffcdddcfefefefcdcfccddcdcfef",
  "efeeffcdccffffffdf9999ebfbaac98988fdcfccf98f88d99f99ffffffcbc98acdcdcccdddcccf9988f989",
  "88f9f99fc9ff88d99bfcf9898cffffffc999ffcf8989cf8b88d989c8efabaaf98988ffffffbf9999affbaa",
  "edcdccfd8988ad8988bdff99ed8f8cafc98aefefeeedddccad9988fd8ff8fd999faffbafbdfb8cff898cff",
  "ffffad998fffffffad8bf8bd89c8afabaafdcdccffffffbfbbbfeffffe8b8b88fb8b88ffffff9b9f99cb8f",
  "8ccfcfcfcfcfcccfdfcf8b9b8ffb8b88fb9b99fbfb889b9bfcffcfccffffff8bfb8f8f8b899f9f999bfbd9",
  "afabaafb8f88ffffff9ff999abfbaafbebaaf9e98889e98f9fff99d9ff9d8be9faefefeeddfddd89f988f9",
  "f98ff9f99989f98f99fb8cfbebaeffffff89f98f8fe9898deb88f9eff8afebaaf9e988g12/abffba898f9f",
  "ffffff898ff8999f99c98ffccfcfdeffffffcddfdcabbfbaf98f98f99f9f99ff9ff99f9cf99f9dffffffaf",
  "bfbf8f8f998d8f98998ff8afafbaf98f98ffffffff9999abfbaf999999f9ff88ffffffdddfddc98ffc8bc9",
  "8acdfdcccdfdcc899988f98988f999f989f9889f9f8cf9898cffffff89998f8f89898d8b889989c8ffffff",
  "f98988ffffffff99f9ebfbfaf999f9f989ffe9f9f8fbbffbf99ffdebf9faedcdfcedddfce999f8f989f8ff",
  "99f9e9f9fff99ffcf989fcffffffe999ffef89f9ed8bf8f989f8ffbbfbfdcdfcffffff9fd99ffffffff9c9",
  "8ff9c9ff89c98f99dffff9cf8f8bc98fcdcdcfcdddcf89d98ffff98ffddddf89f98ffffffffbebafffffff",
  "89d9ff8fc98f9ddb9ff9c9cfafebafffc98fffffffdffdddabfbaa898988f9898f898988999f99c98f8fcf",
  "cdceffffffcdddcc899988f98988f99f9989ff88999b8cf9f98fffffff89998f9f99998d8b889989c8ffab",
  "aaf98988g12/abfbbffffffff9899f898f9fdddfdfd99fff8bc99ffdcddfcddddfabbbbff9999ff999ffff",
  "ffff999b9ff9899fffffff89999f8f899f8d8b9g14/9899g13/ebffaac9f988f9f9f8c9f988ffffffcdfff",
  "cdbff9bcdfdcccdfdccc9f98ff9f988fff999c9f988d9fb9dg12/c9f98fcff989ffffffddfdcceffbaaf9f",
  "988g150/"]

/-- Packed bitset 69 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask69 : Nat := sunMask% [
  "bfbfffffffff8fcfefffafffefcfdfffdfdg15/eg19/efffdfffffffff9fffffffffefffffffdfdfffdfff",
  "cg15/afeg19/efffff8g10/8fffdfc9fffffcg10/bfffdg17/df9g30/dg11/9fffff9ffdf9g168/eg17/ef",
  "afbe9f9fb9ff8fffbffffaffeg20/dffffff9ffff8ffdfffffafafffffffdfdfefffdfffffafa9fffff8af",
  "ffbag17/bg15/ddfdfd9ffdfbfdfdf9fdffffffbg21/9fbffbbffdfffdg10/ddfffffffffbg15/dfd9ffff",
  "bbfbg12/bffbfbfffbfffffffdfff9d8fffbdefffffdcfffcfaffbebg27/dfdfffdccbffbfffffdccg12/c",
  "fffcdffffff9ffbf9bffbfbg12/bfbbg10/efffffedffcf8fffff9fffefeg35/9dff9ff9ffffbbffffabg1",
  "4/dfcfff8f8fffffffffaffbg17/bbbfffbfeafc9acffef9g13/efefffbfefffffddg17/dfeffffbffffbf",
  "fbfdbffffedccffffffbfdfffffffddaffffdffebfag24/efffffeffffcfffdfcg27/dg17/dg13/abfdfff",
  "fffdfdffffffffbg11/9ffdffddf8fffffbg23/ebffbbfffffffefafbebfffbfffffffbffbbbffeg19/eff",
  "fffffbffbeag10/ag11/efefefefffafabbfabffffebaag18/effffeg11/eg12/efffefefffeg36/eg11/e",
  "g10/efffffeg13/effffeg23/efffffefffffddf9dfdffffffefffffaffffag26/ddffdffdf8fffffffffd",
  "fcffffff9f9fffdfddff9f9ff9ffbffafffffeg17/beffffeefefeafffffbg45/beefffffffffbeafffbff",
  "fffbeeg12/efefefffffffffebfbefeffeg306/effffeg20/dfffefdfdffffffeffffdg18/effdfffffffd",
  "effdfffffffdg13/efffffefdfffffdg27/eg13/effedfefffffdffdefefefffffeeg35/edfdfffffefeeg",
  "12/efefefffcffddffffdefffeeg36/eg58/eg11/eg12/eg17/effffeg15/bfbfffbffdff99bffffdfffff",
  "bffffffbfffffffffbbbg21/9fbg12/dffbfffffbbfffffffdfffffdffddfffff9bdff9fbfffbbg24/eefe",
  "fcdfffff8ffffffbfff9def8f8g30/cffdg17/ef9cffffffffbfefffffffaf8ff9bf8ff8afafaeg18/efff",
  "feffebaag20/afafefefefffeg18/bafffbbbfffffffbfbbg14/bfffefffffffbfbfbbfffbfbbfbfbbg12/",
  "bffffbfffbfeffebfbfffffafff9ff9ffff9dg32/dfffff9fdfffdg10/ebffffffff9fffffffedfd9ffff9",
  "ffffffffeffeg18/effffe8fcfbfffffffdfdffdffdf9defbffffffffeg22/bcg16/bfffbf9fffffffbfbf",
  "ffcfefddffffffbf8ffdffafbeg15/bfbeffbfffffbfbg14/dffdcfcg32/bfffffffffbfafffffffffbg10",
  "/bfffcfdffdcfefff9fcbf8g24/effbfefff9fdffffffeffdfeffbfffffffffeffffaffeg18/df8fffffdg",
  "15/bfeffffffffbfffeffdfdef8ff9ff8ff8g18/bffbbfffffffffc9afffe9ffffebffbfdfffffefffaffb",
  "ffffcfdg21/ddffffffdg10/bafffffffbfdfffefcddfbfdf9fffc9ffbffbbg22/bffffe9f8ffbf9fffb9d",
  "cffbf99dfbfbfffeffeg21/9a8fffffdg15/98fffffffbfffffdffdddffefabffabfaffabbg163/effffef",
  "ffdfcfffffccff9fcffffffeg32/df8fff9ffdffdf9g39/dfcfffffag156/"]

/-- Packed bitset 70 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask70 : Nat := sunMask% [
  "g156/9g23/eg77/9fffffbg193/bffeffffffffdg39/dffff9ffdg23/dfffffbff9fffff8g23/bg16/dfff",
  "fbg10/dfdg30/bffbbffdfffdg37/dfdfffffbbfbg35/8g18/eg34/dffffddbfffffffffedg12/cfffcdff",
  "ffff9ffff9bffffbg12/bffbg22/8g47/9fffdfffffffbbg20/dfcfff8f8fffffffffbffbg17/bffffffff",
  "bffbffffffdg15/efffffefffffdg20/eg12/bffbffffefeeg16/ddaffffdffebfeg41/cg59/bffdffffff",
  "ffdg20/9ffdffdffcg33/bg10/affeg48/bg15/eg15/efffffafebbfabffffebeag54/eg69/eg67/efffff",
  "eg71/bfbffbffbffafffffeg17/bffffffffeg54/beeg11/bfffbffffffeeg12/efefefffffffffeffbffe",
  "g341/dfdg11/dg18/effdg11/dfffffffdg13/efffffffdg50/effeg13/eg43/dfdfffffefeeg12/efefff",
  "ffcffddffffdfffffeg161/bffffffdfffffffffdg46/bfbg12/dffbg20/dfffffffffdbdffbfbfffbg28/",
  "effffffff8g12/efdfcg30/effdg41/8ff9ff8ff8ffafeeg26/eg23/efefffefffffeg33/bg29/bfbffbff",
  "ffffbfbffbg26/ebfffffffag51/bfdg32/effd9ffff9g36/9fcg11/dg65/bfdg13/efefffffffffbf8fff",
  "ffbffeg48/efcg69/cfdffdcfefffdfcffdg33/bg13/eg20/eg44/eg17/def8ff9ff8ff8g18/bffbg10/cb",
  "fffffbffffebg22/cfdg29/dg29/dfbfdfdfffcbffbg334/cffffffeg34/effffffdg46/cg162/"]

/-- Packed bitset 71 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask71 : Nat := sunMask% [
  "g12/bg137/efffff9g17/9fffffeg77/9fffff9g173/eg19/bffe9fbg14/eg30/9ffff9g32/bffbfffff8g",
  "23/bg16/dffffbffdfbfdfffffdg30/bffbbffdfffdg11/dg25/dfdbffffbbfbg29/dffffd8fffffeg12/e",
  "g34/dffffffbg10/dg12/cfffdfffffff9ffff9g18/bfbbg10/eg11/8fffffbg41/bfff9g13/bg17/cfffa",
  "fafffffffffbg20/bfbfffbfebffbfdffffdg15/efffffefffffdg20/eg12/bfdbg24/ddafffffffebg37/",
  "cfffffcg59/bffdffffffffdg20/9ffdffdffcfffffbg162/eg35/eg69/eg42/efffffeg18/efffffeffff",
  "eg35/bg30/bfffffffbffag24/effffeffeffeg52/eeg50/efffffeg335/dfffeg10/effffdg18/eg10/df",
  "ffdfffffffdg13/efffffffdg33/eg16/effffffffdfffffffeffffffeg36/dfdg29/dffddffffdfffffeg",
  "159/bffffffffdfffffffffdg64/bg20/dfffffffffdfdffbfffffbg28/effdg16/dfefffcg30/eg44/8ff",
  "9ff8ff9ffafeeg18/effffeffeffag20/efefffeg39/bg29/bfbffbffffffbfbffbg17/bfffffeffebfbff",
  "fffaffffff9ffffbg39/bfdg36/9ffff9ffffffffeffeg18/effffe9fcg11/dfffffdfdfeg10/eg44/bfdg",
  "13/cfefdfffffffbf8fffffaffeg17/beffffffffbfbg14/dfffefeg32/bg11/bg24/cfdffdefefff9fcbf",
  "9g27/bfffffbg13/effbfffffffffeffffeg29/dg35/dff9ff9ff9ff9g18/bffbg10/cbg10/ebg10/eg13/",
  "dg29/dg25/efffdfbfdfdfffcbffbg311/effffefffffefffffffffbfdffffffeg34/affffffdffff9g41/",
  "cg162/"]

/-- Packed bitset 72 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask72 : Nat := sunMask% [
  "g12/afeg11/eg23/eg116/8fffffeg17/bfffdg19/bg53/bg192/dg11/bg35/9g47/bg22/bg15/ddffffff",
  "fdfbfdfffbg32/bffffffdfffdg21/bg15/dffbffffbbfbg29/dfffff8fffffefffffdffffffag34/dffff",
  "ffbg23/effffdffffffbffffbg21/bg17/dffffag11/eg35/bdff9ffbg10/bg17/efffafafffffffffbg20",
  "/bffffffffbffdfdffffdg15/efffbfeg26/efffffffffbffbffbg14/bfffffffffddffffffffebg136/bg",
  "194/eg18/eg40/eg22/efffffeg18/eg35/dffbg48/dfffffff8g18/9fbfffdffdg10/bffag30/efeffeg5",
  "2/eeg11/eg24/efefefffffffffefffffeffeg347/eg23/eg11/eg24/eg58/eg11/dffffeg42/edg27/eff",
  "ffffdg10/eeg95/eg216/eg17/bfffffffafeg30/eg32/bfeg13/bfafffbfaffeg26/effeg20/afefefefe",
  "fffeg18/bffffbbffffffffbffbg14/bg11/bfbffbffffffbffffbg26/effffffffeg51/dfdfffdg20/dff",
  "fffffedffdffffdffffffffeffeg24/8feg32/eg23/cg20/bfdfffffffbfbfffdfffddffffffffafffffaf",
  "feg17/bg29/dffeg42/bg22/bfffcffffdffffff9febfag33/dg13/effbfffffffffeffffag23/eg32/bff",
  "feffdffffbg27/bffbg10/edfffff9ffffebg14/bffbffffffdg29/dg19/bfffffffeddfbfffdfffefffbg",
  "320/dfcfffffcfffbfeg41/8fffffffffdg43/eg162/"]

/-- Packed bitset 73 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask73 : Nat := sunMask% [
  "g14/efffffffffefeg23/eg23/dg37/eg15/afeg36/8fffffcg41/bg53/bg188/eg11/dfffbfffffffeg27",
  "/dg13/eg17/dfffffefffffffffbg22/bg16/dffffbg10/dg32/bffbbffdfffdg40/bffffbbfbg12/bffbg",
  "17/bf8fffbfeg12/affbeg30/dffffffbfffffffffccg12/cfffcdffffffbffbf9g21/bg20/cfag47/bfff",
  "9fffffffbbffffag17/efffafafffffffffag20/bffffffffbg25/efffbfeg26/eg12/bfdbg24/ddeffffd",
  "ffebfeg41/cg59/affdffffffffdg20/9ffdffdff8g30/bg11/efaffeg12/bffbg24/efffffffbfffeeg10",
  "/eg15/efffffafebbfabffffebeag54/efffeg65/eg13/eg40/ddfdg68/cg12/dfdg11/bffafffffeg26/e",
  "g55/eeg11/eg10/eeg12/efefefffffffffefffefeffeg352/dg18/effdffffffffeffdfffffffdg13/eff",
  "fffffdfffffdg44/edg15/eg42/edfdfffffffeeg12/efffefffdffddffffdffffeeg36/eg101/eg20/bff",
  "ffffffdfffdfffffdg61/dg23/dfffdfffffdfdffbfffffbg30/dg54/cffdg41/9ff9ff8ff8ffaffeg26/e",
  "g23/efefefefefffeg23/bg11/bg29/bffbg11/bg26/effffffffeg86/efffdffffdffffffffeffeg24/9f",
  "eg14/dg41/dg20/bfdg13/cfefddffffffffaffdffaffeg17/bg32/cg69/cfdffdcfffff9fcbf9g42/efff",
  "feg12/eg28/eg23/eg17/def9ff9ff9ff8g18/bffbg10/cffffffbffffebg14/bffbffffffdg29/dg29/df",
  "bfdfdfffcfffbffbg36/dfffffdg40/bf9fffffdg16/dg13/dffffdfffffbffffffffbbg182/cffffcg41/",
  "cffffffdg46/cg162/"]

/-- Packed bitset 74 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask74 : Nat := sunMask% [
  "dfbffbffffff89aff8f9aff8f9effcd9bff9edfffdbffffbfffffeg14/effefdfffdg13/bbfffffffffcdf",
  "fffaffffbafaffbdfeffefffffffbfffag18/8g10/8fffdfc9ffffbcg10/bfffdfdg17/bg30/afffffcfff",
  "f9affffbdffdfffffffeg156/dfffdg14/9bb99fdbb9f9bbf99f9bffe9ffb9ag22/eefbbbbf99ffc8f9ff9",
  "ffbbfbffffffff9bbffffbbd9afbfabfffffebfbbbag15/bfbg13/db9daf9f9fed9bf9fcfbfcfcffdeefff",
  "ffecdfdcefffffffbbbbaffffffd9ff9bg10/dfffffffebbbeg13/dffdfeffbbfaf9fb8ag23/dfbfff8fbf",
  "ffefbfff9efffff9ffffbffffffdg16/bfffffdffffff9bfffffbfffdg12/cg11/dffffefffffffbfff9ff",
  "ffff9fb9fffffffffda9fbffefffffaffefdbff9edeg10/dfdfdcdfdg15/dbdfd9df9f9fffffffdbffdg12",
  "/afabf9efaffbffffffbffffafdfffdfffffffffbbbffffffa9e9fcf9ef9ff9f99dffffffe9effdafeffff",
  "dfdfffdfdddg11/efbfffff9f999b9g17/9f9cfafefcdffffffffedg12/ecg18/eg18/dffffedg17/dfdff",
  "fffffffbbfffffbdfffbffffbbfffffdg24/bffffffdffffbffff9g174/affaffafaeg12/afefbfffeffeg",
  "14/bfbbffbfbffffffeffffbfffbfbfffffffafbfefffffefbffffbffeffffffffeffffbaffffffdffddff",
  "ffffffdfdfefbfddfffbddfddffdfebbfeg13/cffddefffffffbbfeffdfddfdfffcafbbg15/99bdffcffdc",
  "fbfffeffffffeffbfeff9ffcag18/efeffffffffeg12/efefefefffeeffefffeg13/efeeg10/eeg38/efff",
  "ffeffeffffeg19/effffeffffffffefeefdffddedffecefffceffeffcg19/dffddfdfffcfdffdg25/effff",
  "fffeffeffefeeffffccffffffdffdffffffffcffdfcfffdfcfffffcffffffcffffcg12/cffdfcg11/effff",
  "ffdffdfcg24/efffffeg41/effffeg22/eeffffeefffffeeffffeg11/eg10/eeg18/efffffefffeg23/eef",
  "fffffdg11/effffefdfffcfdffefddfffdcdffedefffeefffffffdfffdg18/ddfffcdg17/ddffffffffedg",
  "16/eefdfffcffffffdffdffffffffcfeffefffffdffeffdfffffdcfeg12/dfdg14/effefffffffffdfeg11",
  "/dffffffdffdffefefffefffffdfedg13/dffffffdff9bfffffffddf9fffdffdff9fffff9ff9fffffffdff",
  "99ffdfddfdffddffffffffbffbffdffdfffffffd9fffffbg10/dffdffdff9ffffffbfdffdfffffffff9g10",
  "/bfbfffffffffefeffeffefbaffffffbfffbfefafaeafefaafffffeffffeeffffffffaffag20/bfbffffff",
  "fafbfeg15/efffbfbfaefffffeg19/bbffag12/dfbfdfefbfeeefffefffffdcefffeffffffffbbfeffbbfd",
  "ffbffc89bffffffffddffffff8bffcf8fffcfbfbffbffffffbfbfeafbffc8g11/bfffffffbebfafbf9f9ff",
  "ffff9ffff9dbfffdffffffffeffedffdg17/9fdfbf9ffdffffffbg10/8bfbfffff9fbbffffbffeffebfebf",
  "efffffdg18/9fag10/daffcffffffefbffeffefdfffffffcdffdcffffffffefbbfdffdfbbff9ff9ff9ff9b",
  "f9dffffffbfbfffcfafd9afbfbbdfeffeffafbaf9ff98ffffffffbbfbfffffffbf9f9g13/dfffdc9effcff",
  "fffffdfdfccdfdg10/bbfbfbbbffbbf9faffbffff9g10/c9b9ff8fb9f9ffffffdfedfefffffff9fbg10/b9",
  "fbfffffffdb9fff9bffff9fdfeffbffbfdbfffeff9fafdfdfcedfdfcfffffffbbffaffb9fdg13/bg12/bbf",
  "fefb9f9ffbg16/dfffcffffffbffd9ffffffff9e9fff9e9ffffebaffffffff9ef8fbff99ffdffdfedfdcg1",
  "1/affffffff9fb9g19/a9fbffefe9dfbfffbfffedffbfffbffffb8g176/bg10/d9ffffdffffffffdffcdfd",
  "fffffffffbfbfffdg10/b9fffff9g10/89fbffafffffag41/ebfbfef9f9fcf9f9fdffffffedfffcdfff9ff",
  "dfddccffdg12/aafffffff9fdf9g21/dg14/dffffeffffeef9fbc8g150/"]

/-- Packed bitset 75 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask75 : Nat := sunMask% [
  "dfbfffffffff9fffffffbfffffffffdg61/bg63/9g17/9g83/bfffffdg197/dffff9g11/bg25/bffff99ff",
  "f9fdg28/bffffbffffffbffffbg17/bg13/dfddff9f9ffd9bfdg10/dg21/bfffbffffffd9ffdbg44/bbfbg",
  "29/dfbfff9fffffffbfffdg11/bg29/dffffffbbfffffbfffdg48/9fbbg22/bfffffbg41/bdff9ff9g10/b",
  "g23/bfffffffffbg20/bfbffffffb9f9fdf9ffdffbfbg21/dfdg32/b9g26/ddg97/bg11/bffffbbfffffdg",
  "24/bffffffdffffbg322/bffffffbg56/bfbbg27/bg628/dfdfffffdfffdg43/dfffddg59/dffdg19/dfff",
  "ffdg21/dg43/dg24/dg169/bg44/bg20/bffbg20/bg35/bg28/bfffbg16/dg17/dg14/bbffffbbffffffff",
  "f9bg28/bfbffbffffffbfbffbg17/bfffffffbfbfbfbf9fbffffff9ffff9g39/9fdfbf9ffdffffffbg19/d",
  "ffbffffbg36/9g12/dg47/dffffbbfffff9fffffbbfdg13/dfffdfffbg11/bg20/bfffffffffbfbg13/dff",
  "fdg13/dfffdg14/bbfbg11/bfffffffdg16/dffffdffffffdg26/dfffffffffdfdfffdfffffdfdg49/dg33",
  "/dfdg30/bffddffffffff9f9fff9fffffffbg17/9dffdg29/9ffdg28/ddfbffffffffdffbg228/bg16/b9f",
  "ffff9g22/bg48/9f9fdf9f9fdg19/dfdddg17/bfffffff9fdf9g36/dg167/"]

/-- Packed bitset 76 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask76 : Nat := sunMask% [
  "dffffbffffffbffffdffbfffffffffdfbg14/bg29/dg14/bfffffffffdg11/bg22/bg114/dfffffbfffffd",
  "g214/bg25/bffbfddfffdfdffffffffbffffffff9fffffffffdbfffbfffffffbfffbg174/dfffffdffffff",
  "fbfff9g11/bg29/dffffffdbg61/9g22/bffffdbg21/ddfdg15/dbdff9dfbg10/bg33/bffffffdg209/dfd",
  "g16/bffffbffffbbfffffdg31/dffffbffffdg174/bffbg22/bg55/bfbfffffffffbg21/bbffffffdffdg1",
  "5/bffffffbg27/dffdg15/dfdffdffffbfbbg15/99bdfffffdg16/bffffdfffbg605/dfffffffdfffdg23/",
  "dg19/dfffddg17/dg10/dg19/dfffdffffffdffdg19/dg27/dg29/dg13/dffffffdffdg14/dg16/dffffff",
  "dff9bg29/bg10/bbffffdffdffdg44/dffdffdffdffffffbg27/bg31/bg11/bbg44/bfbfffffffffbg23/b",
  "fbg30/bg14/bg40/bbffffbfff99g10/dffffff9bg29/bfff9g11/bfffffffffbfbfbfff9g30/dffdg19/d",
  "fbf9fffffffffbg10/dbfbfffffdffbg11/bffbfffffffdg18/9g13/bg28/dg17/dffffbffffffdffffffb",
  "fffffffffbfbfffdg11/dfffffffbfbffdffbfffffffffbbfbfffffffffbf9g13/dfffdg13/dfffdddg18/",
  "bbffbffffbffbffffdg10/ddbbg27/dfbg11/dg11/dfffdg29/dfffffdfdg17/dg35/dg21/dg10/bfffbg1",
  "0/9g11/bg18/bg10/dg47/bffffffffbfffbffffdffbfffbfffffbg176/bg25/dfffdfdg26/bbg16/b9fbf",
  "fffffffbg48/9g31/dffdg50/dg14/dg12/9g154/"]

/-- Packed bitset 77 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask77 : Nat := sunMask% [
  "g12/9fffffffbg71/bfffffffffdg11/bfbfffdg458/bg26/dfbg24/dg46/bbg14/dffdffffbg32/dfffff",
  "9g11/9g41/dg59/9fffffffff9g22/bfffffbffbg21/dg16/bdff9ffffbffffffffbg15/bfbbfbffbg30/b",
  "ffffffffbffffdg33/dfffffdg23/9ffbg20/bffbffffdg87/dg58/bffffffdg184/bffbg78/bfbg32/bg3",
  "2/bfffdg26/dg17/dffdffffbffbg15/9fbfffffffffbg22/bg185/dg17/dg23/dfffffdg53/dfffffffff",
  "dffffffffdffdfdg39/dfdg375/dffffffffdg10/dg27/dg50/dffdg14/dg16/dg173/bg23/bg44/bg11/b",
  "g23/bg32/bg65/bbg17/bfffffbfffffffbg11/bffffffffbg11/bfffffffffbfbg39/dg23/9g20/dffbff",
  "fffdfbbg11/bg10/dg18/9g13/bg51/bg13/bfffffffffbfbfffdfbff9bfbfffdfffffffbffffffffbg152",
  "/b9fbfffffffff9ffffbg14/bfffffffffbfbfffffffffdg46/bbffffb9fbg30/bg14/9g11/bg53/bg23/b",
  "fffff9ffbffffffffdffbg212/dfffffdg26/bg17/bffbffffffffbg80/dfffffdg47/dg14/dg16/bg150/"]

/-- Packed bitset 78 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask78 : Nat := sunMask% [
  "ffbfffffffffafeg11/eg41/eg23/bfffffffffefffffbfffffefeg462/bfbg15/ddeffffffdfbfdfffbfc",
  "fffffeeg10/ceffffffffbbfbffffffdfffdg19/efbfeg13/dffdfeffbffag29/dfffff8fffffefffffdg4",
  "1/dffffffbg62/bg22/afffffbfffffeg15/effdg16/bdff9ffbg10/bg15/bfafffffafffffffffbg20/bf",
  "fffffffafedfcffffdg15/eg12/dffffffdg12/efffffffffbffbg21/efaffffdffffffffeg33/eg44/dg5",
  "8/bffffffdffffbg261/efffeg63/bfffdg23/effdg10/bffffffdffdffffaffbg15/9fbfffcffdg13/eff",
  "bg27/efeffffffffeg16/eg13/eg13/efeeg10/eeg44/effeg347/eg23/eg36/eg58/eg16/efffffeeg11/",
  "dg23/cdg45/eeg15/dg19/dg59/eg18/dg11/efffffdg167/bg11/eg17/bfffffffafefffffeag10/effff",
  "fffffaffag32/bfeg15/efffbfbg32/ag20/bg15/eg13/bg14/abg17/ag11/bfbg11/bffbg17/bg11/bfff",
  "9fbg33/dg23/9g20/9ffffffffdffbg41/9g13/effeg28/ddg18/bg13/bfdfffffffbfbfffdfbffdafbfff",
  "ffefffffaffeg14/bbfbg11/bg20/eg15/eg13/bbg11/bfag24/8fbbf9ffffffdfeffeg20/b9fbffffffff",
  "fdg13/effbffbg11/afffdffeffdfeffffffffbffag32/bfffefb9fbffbg27/bfffdfffffffffedfffff9f",
  "fffebg24/dfeffdcg23/dg19/afffffefe9ffbfffffffedffbg322/efff9fcfffbg23/dffeg16/ag48/dff",
  "ffeg162/"]

/-- Packed bitset 79 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask79 : Nat := sunMask% [
  "ffbg11/effcffaffcffefefffffddffbfecffefffffffeg11/efffeffefffffdg14/bg17/afffffefdfffe",
  "fceffffffffefccg150/bfb9ffffffffafefffffb9g10/bfffffffeg13/effdefffffefffbbffffffffaff",
  "dffdfbfefffbfffffffffafb9ff8fa9ffffffefffffffffebffffefeg154/bfbg14/eddeffffffdfbfdfff",
  "bfdfffefeeffffffeffdcffffdcfffbbffffffffeffbeaffbfcg13/efbbeg13/dfeddeffabeeffffcg12/d",
  "g11/dfff9f8fffffebffff9fffffffffbg11/dg17/dfdffffffbffffeg33/dfefffffffffbf8fffffffff9",
  "g22/affe9fbffbg18/effdg16/b9fb8ffbfaffffffffbg15/afa9fbffefffffffffbffffeg15/bffffffff",
  "afeffeffe9dfffffeefffffdfffffdg10/efeffddffffdcfffeffefffffbbff9dfbfffecg18/affffdffff",
  "ffffefefffffffffebeg45/bg12/dfffffdg10/bg54/dg72/efffffeeffffefffefefffffffefffeeg18/e",
  "fffffefefffefefefffeffeffefeeffffeg30/effffeeg16/eeg40/eg13/efffeg30/eg11/dg15/dfdffbf",
  "fedg10/dg12/effdg13/afffdffeffffabfbffeffbfffffffff9fbg20/efffffefffff8g18/efeg25/eg11",
  "/efefffffffffefffefeeffffffefffeeffffeeg18/efeg13/efffefeeffeffeg18/effffcffffffffefef",
  "ffffddffffcdffefeeffffeg23/ddeffffdg29/dffefcfffefcfffefeefffffdfffffffffddfffffffcffd",
  "fcfffffeffffeeffffddg18/effddcffffcffffffeg12/dg23/efffffefffeg17/ccg18/effffeg22/eeff",
  "ffeeffffeg11/effffffeg16/eg19/eg27/eg19/dffffeffffdcffffefdfffdfffffccffffeg11/ddg17/d",
  "dfffccdg29/efffffffffcfffffeeffffddfffffffffdfdfffffffffdfefffffdfffffeg11/eg12/effdg2",
  "0/effffeg18/cffdffffffffcfffffdg16/dg150/bg11/eg13/bfffbfffffffbfeeffefeaffffefffffeff",
  "fffefffaffag12/bfffeeffbg11/bfeg19/bfbg27/effffaffbbg16/bffeg12/eg13/bbg11/bfabffffeg1",
  "2/affbffafbbg22/bffafffffffffdf9g11/bfff9g19/dg15/dfdfffdg14/bff9ffbg17/9ffbffdffdfbdg",
  "22/dg18/9g13/affebfbg11/eg23/bffaffffffbfffffffbffcffbfffffffffbfbfffdfbff9cfffffffeff",
  "ebfaffeg14/bbfbffffff9ffff9fffff8g17/cg26/bbfffffbf9fffbfabffffeg18/9fbbf9ffffffdfeffe",
  "ffffffffabg10/b9fbfffffffffdfbffb9fffffffeffbffbffbffffffbfafffdffeffdfeffffffffbffaff",
  "bffbg26/bbffefb9fbfffffffffdfeg11/effffffbfffdfffffffffedffffe9ffffebeg16/bfffffdcg11/",
  "eg16/bcg19/dff9ffdfe9ffffffdfffeddfbffbffffeg309/effdfcfffbfeffffeeg11/cfffffffffdcg11",
  "/cfffffeag16/ddg18/dffff9g10/eeg10/d9g150/"]

/-- Packed bitset 80 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask80 : Nat := sunMask% [
  "ffbg11/eg11/efefffffdfffbfeg27/eg23/bg17/afffffefdg460/bfbg15/ddeffffffdfbfdfffbffffff",
  "feeg20/bg33/efbbeg13/dfffffffbbeeg29/dfffbf8fffffebffffdfffffffffbg31/dffffffbg62/bg22",
  "/affefffffbg18/effdg16/bdff9ffffaffffffffbg15/bfabfbffefffffffffbffffeg15/bffffffffbff",
  "fffffffdfffffeeg11/dg12/effddg12/efffffffffbffbg23/affffdffffffffeg78/dg10/bg242/eg78/",
  "eg64/dffbffeg24/effdg13/bfffdg10/bg15/bfbg20/efffffeg24/efeg39/eg13/efeeg10/eeg44/effe",
  "g173/efffffefffffefffffdg23/cg11/eg84/effffeg22/eefffffeg23/eg36/eg58/effffefdffffffff",
  "fedffffeg12/dg18/dfffecdg45/eeg35/dfffffeg53/eg30/cfffffdg179/eg17/bg15/eag10/eg12/ag2",
  "0/bg11/bfeg19/bfbg32/ag20/bffeg12/eg13/bbg11/bfabg17/affbffaffbg73/dg15/dg23/dg29/dffd",
  "g41/9g13/affebfbg11/eg26/effffffbfffffffbfffffbfffffffffbfbfffdffffdefffffffeffeffaffe",
  "g35/cg17/cg35/dg30/dffffdffffffdfeffeg20/b9fbfffffffffdg13/effbffbfffffffffbfafffdffef",
  "fdfeffffffffbffag32/bbffefb9fbg30/bfffdfffffffffedfffff9ffffebeg16/bffffffdg28/bdg22/b",
  "ffdfe9ffffffdfffefffbffbg317/dfcfffffefffffeg11/cfffffffffdg19/ag36/dg16/eg162/"]

/-- Packed bitset 81 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask81 : Nat := sunMask% [
  "g14/effcffbffdffefefffffdg33/effefffffdg14/bg17/ag11/effeffffffffefccg441/bg18/dffffff",
  "fdfffdfffffffffefefffffffefffeffffdcg13/effbefffbfdg13/efbbeg13/dffdffffafefffffcg24/d",
  "fffff9fffffefffff9fffffffffbg31/dg47/efffffffffbf8fffffffff9g25/effbffbg18/eg19/bdff9f",
  "fffbffffffffbg15/afbbfbg33/bffffffffafeg13/eeg24/efffffffffcffffffefffffffff9dfbg23/bf",
  "fffdffffffffeg12/beg323/eg73/efffeg60/dffbfffdg23/eg16/efffdffefffffffbg15/dfbg20/eg11",
  "/8g18/efeg39/eg13/efeeffffffefffeeg44/efffffeffeg18/effffeffffffffefefffffddg10/eeg70/",
  "efffffffffefeffffffdfffffffffdffffffffcffdfcg36/eg16/eg12/dg23/eg28/cg18/effffeg28/eg1",
  "7/effffffeg36/eg52/eg10/eg17/eg35/eeg30/eg15/eg16/dg11/dfefffffdg59/eg18/dffdffffffffe",
  "fffffdg16/dg150/bg11/eg17/bg13/efeag16/effffffeg20/bg11/bfeg19/bfbg27/effffaffbg33/eg2",
  "6/bfebg17/effbffaffbg22/bffag87/dg20/dffffffffdg25/dg18/9g13/affeffbg11/eg26/effffffbf",
  "ffffffbfffffbg15/dfbff9efffffffeffebfag161/b9fbfffffffffdfbffbffffffffeg15/bfaffffffeg",
  "16/eg32/bbffffb9fbg23/effffffbfffdfffffffffedg10/ebeg23/dg28/bcg19/dffbffdfe9g10/edffb",
  "fffffffeg314/eg10/eeg21/dg12/cfffffeeg16/dg24/bg11/eg10/d9g150/"]

/-- Packed bitset 82 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask82 : Nat := sunMask% [
  "g17/dfffffdffefeffffffdffbffcffefffffffeg24/dg14/bg17/ag23/efeg151/bffbg74/bg26/bffbff",
  "bg17/bg161/bg17/dg12/dfffffffffeg18/ddg13/effbefffbg41/afefffffcg12/dg11/dfffff9fffffe",
  "bffff9fffffffffbg31/dffffffbg40/efffffffffbg11/dg25/ebfbffbg18/eg19/b9fffffffbffffffff",
  "bg15/afb9fbg42/afeg13/eefffffdfffffdg10/efefffffffffdg13/bff9dfbffffdg18/bffffdfffffff",
  "feg12/beg45/bg157/eg25/efffeg27/efffffffefffefffffefefffffeg35/eg18/eg54/efffeg42/dg17",
  "/dffbg14/dg12/eg20/dffffffffbfbg17/bg20/eg30/efeg37/efeg23/efffeg25/efeg17/efeg25/efff",
  "feffffffffefefffffddfffffdfffffeffffeg25/eg34/dffefcfffeg25/dg59/dg43/efffffffffeg17/e",
  "g19/effffeg23/eg10/eg55/eg47/dg15/efdg46/ddfffcddg45/efffffdg12/dfffffffffdfefffffdg17",
  "/eg12/eg47/eg11/dfffffdg167/bg11/eg13/bfffbg16/affffeg39/bg11/bfeg19/bfbg36/bg16/bffeg",
  "12/eg26/bffbg20/bffafbbg22/bg12/dfdg15/dg59/dg26/dffdg44/9g13/affebfbg11/eg33/bfffffff",
  "bfffffbg15/dfbff9dfffffffeffeg164/bbfbg11/bfffbfffffffeg15/bfag56/bbffffbbfbg30/bg20/b",
  "ffffebeg23/eg28/beg22/bffdfebg10/efffbffbffffeg312/dfeg11/eg21/dg73/eg162/"]

/-- Packed bitset 83 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask83 : Nat := sunMask% [
  "ffbg11/efdfffffffffefefffffffffafcfffffffffeg17/efffffffdg33/afefffefcg334/bffffefffdg",
  "11/bfebffefeg27/8ffbg29/bffffeffffffbffbffbg16/bbfbg15/ddeffffffdfffdfffbfffefffeeg20/",
  "bfcaffffffcfffcg21/bfeg16/bfaefbbfeg12/bffbg13/dfff9f8affbeebffffdffffcfefffeg10/dcdg1",
  "0/ccfffdddffffffbfffffffffddg24/bffbdbg21/bg17/dffefag11/eg15/effdg16/b9ff8ffbffffbbff",
  "ffbg17/edffefefffffffffag20/bffffffffbffdf9fff9dg12/dffefffffffffefffefeffddg12/cfffff",
  "ffff9dfbffbeg19/bfffddffffffffebg41/dg29/dfffffdg44/bfbg51/bg11/afafeebg11/bffbfbefffe",
  "fffffeeffffffffabefffffffaffbeeffffeg13/efffefefefefefefefbfebfeffebeeg35/eg17/eeffffe",
  "eg29/effffeg18/eg23/effffeg35/defbffedg23/effdg10/bff9fffdg10/bfffffbffdffffffbfbfffcf",
  "fdf9g11/aafbffeg24/efeffffffffeg24/efffefeg13/efeeffffffefffeeffffeg19/efefefffffffffe",
  "fefefefeeg312/effffeg22/eefffffeffffeg18/eg10/eeffffeg19/efffeg54/effffefdfffffffffeeg",
  "16/ecg18/efffeedg23/efffefffffffdfffefffffeeg35/defffeeg16/eecfffeg18/dfffffdefffeeg10",
  "/ddg10/efffffffcfffffdfffdfefffeg16/bg64/bg23/bg11/bfffffbbg11/bfffffbg26/effffdffffff",
  "bfefffbg11/afffeaefffefffffedffffffffaff8ffffffafffffbg10/dffffffffbfeg19/afaffeg26/ef",
  "fafffbfbg14/afeeffffffefefefefffefffffffffbbefffbbfffffbebbfbbg14/afffffaffbebg12/bg31",
  "/effefffffeg33/dfdg15/dfdfffdg20/efffffffedffdg13/effeg24/8fefdfffffffafaffebg13/effeg",
  "10/ddffffffffeffcffffffbfffffffbfffffbfdfffffffafbfffdfffddffffffffeffeafaffeg14/bbfbg",
  "17/8g11/dffeffeaffbebcfffffefffecffffffffbg12/beg25/8fbbf9g45/dfffff9ffeffffefffffbfff",
  "fffeffbfaeffdffeffdfeffffffffbffag30/efbfffefb9fbg11/ag18/bffbg10/edfffff9ffbfebeg13/b",
  "ffbffffffcffffdcg22/bdg19/bfffffdfe9dfffffdfffefdfbffbg28/edf8ffffdfafbbfeffffdbffbg15",
  "/effffcffffffffabd8ffffddg24/efffef9ff9ddffefcfffffffffabfeg171/dfcfffffceffffeg11/eg2",
  "7/bf8fffffffffdg26/cffffdg11/eg162/"]

/-- Packed bitset 84 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask84 : Nat := sunMask% [
  "g40/dg71/eg361/bg35/9g47/bg22/bg15/ddeg14/bg31/eaffffffdfffcg21/bg18/bfaffbbg14/bffbg1",
  "7/9f8fffbfeg10/cfefffeg10/dcg16/dfdffffffbfffffffffddg24/bffbfbg39/dffefag11/eg15/effd",
  "g16/bdff9ffbfffffbffffbg17/efffefefffffffffag20/bffffffffbffdfffffdg16/eg15/efffdg12/c",
  "fffffffffbffbffbg24/ddffffffffebg41/dg29/dfffffdg46/bg51/bg11/efaffeg28/eefffffffffbef",
  "ffffffbffbeeg24/efefffffefefbfebffffebeeg35/eg18/eg40/eg42/eg43/bg27/effdg44/bfbfffdff",
  "dg44/efeg39/eg15/eeg11/eg24/efefefffffffffefffefeffeg340/eg30/eg11/eg24/efffeg54/eg16/",
  "eg17/edg23/edg23/efffefffffffdfffffffffeeg36/eg101/eg20/bg119/bfffffbg26/eg45/eg12/cg2",
  "3/dffffffffbg21/afaffeg26/eg23/afefffffffffefffefffeg10/bffffbbfffffbeffffbg20/efffeg4",
  "5/eg42/dg17/dfdfffdg28/edffdg13/effeg24/8fefdg41/ddg32/bfdfffffffbfbfffdfffddffffffffe",
  "fffffaffeg15/bfbg32/eg15/effffcg48/cffffdg45/dfffff9ffeffffeg12/eg11/effdfeg11/ag36/ef",
  "fdg13/ag18/bffbg10/edfffff9ffffebg14/bffbffffffdffffdcg23/dg19/bfffffffefdfffffdfffeff",
  "fbffbg28/edffffffdg15/bg15/effffdfffffffffbf9fffffdg30/dffdddffefefffffffffabg173/dfff",
  "fffffeffffeg41/cg53/eg162/"]

/-- Packed bitset 85 in the quad geo8r00neg y certificate. -/
noncomputable def certificateQuadGeo8R00NegYMask85 : Nat := sunMask% [
  "ffbg11/eg11/eg11/afcg35/dg35/efffefdg462/bg15/ddeg14/bg39/dfffcg21/bfeg16/bfaffbbfeg29",
  "/dfff9f8fffbfeg27/dg13/efffdfdffffffbg35/bffbfbg21/bg17/dffefag11/eg15/effdg16/bdff9ff",
  "bffffbfffffbg17/efffffefffffffffbg20/bffffffffbffdfdfff9dg15/eg15/effddg12/efffffffffb",
  "ffbg23/bfffddffffffffebg71/dfffffdg98/bg11/afaffeg15/bfbg10/eefffffffffbefffffffbffbee",
  "g18/efffefefefefefefefbfebffffebeeg35/eg78/eg64/defbffeg24/effdg17/dg10/bg15/bfbfffdff",
  "dg13/afffffeg24/efeg39/eg15/eeg10/eeg24/efefeg15/effeg340/effffffeg23/eg10/eeg24/efffe",
  "g54/eg35/dg23/edg23/eg22/eg35/deffffeg47/dfffffeg30/cfffffdg179/eg11/bg21/eag10/eg12/a",
  "g12/bg19/bfeg19/bfbffeg29/eg20/bg15/eg14/bffffbbfffffbg20/efffffeffbg89/dg17/dfdfffdg2",
  "9/dffdg41/9g11/bg19/effeg10/ddg11/effffffbg13/bfdfffffffbfbfffdfffddffffffffefffffaffe",
  "g14/bbfbg32/eg15/eg26/bg26/8fbbf9g45/dffffffffeffffeg17/effffffeffdfeg11/ag32/bfffefb9",
  "fbg11/ag18/bg13/edfffff9ffbfebg17/bffffffdffffdcg23/dg19/bfffffffe9dfffffdfffefffbffbg",
  "317/dfcfffffceffffeg41/ag53/eg162/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R00NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R00NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R00NegYMask2
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := (sunMask% ["g4320/"])
private noncomputable def m5 : Nat := certificateQuadGeo8R00NegYMask3
private noncomputable def m6 : Nat := certificateQuadGeo8R00NegYMask4
private noncomputable def m7 : Nat := certificateQuadGeo8R00NegYMask5
private noncomputable def m8 : Nat := (sunMask% ["g4320/"])
private noncomputable def m9 : Nat := certificateQuadGeo8R00NegYMask6
private noncomputable def m10 : Nat := certificateQuadGeo8R00NegYMask7
private noncomputable def m11 : Nat := certificateQuadGeo8R00NegYMask8
private noncomputable def m12 : Nat := certificateQuadGeo8R00NegYMask9
private noncomputable def m13 : Nat := certificateQuadGeo8R00NegYMask10
private noncomputable def m14 : Nat := certificateQuadGeo8R00NegYMask11
private noncomputable def m15 : Nat := certificateQuadGeo8R00NegYMask12
private noncomputable def m16 : Nat := certificateQuadGeo8R00NegYMask13
private noncomputable def m17 : Nat := certificateQuadGeo8R00NegYMask14
private noncomputable def m18 : Nat := certificateQuadGeo8R00NegYMask15
private noncomputable def m19 : Nat := certificateQuadGeo8R00NegYMask16
private noncomputable def m20 : Nat := certificateQuadGeo8R00NegYMask17
private noncomputable def m21 : Nat := certificateQuadGeo8R00NegYMask18
private noncomputable def m22 : Nat := certificateQuadGeo8R00NegYMask19
private noncomputable def m22c0 : Nat := certificateQuadGeo8R00NegYMask20
private noncomputable def m22c450 : Nat := certificateQuadGeo8R00NegYMask21
private noncomputable def m23 : Nat := certificateQuadGeo8R00NegYMask22
private noncomputable def m23c0 : Nat := certificateQuadGeo8R00NegYMask23
private noncomputable def m24 : Nat := certificateQuadGeo8R00NegYMask24
private noncomputable def m25 : Nat := certificateQuadGeo8R00NegYMask25
private noncomputable def m26 : Nat := certificateQuadGeo8R00NegYMask26
private noncomputable def m27 : Nat := certificateQuadGeo8R00NegYMask27
private noncomputable def m28 : Nat := certificateQuadGeo8R00NegYMask28
private noncomputable def m29 : Nat := certificateQuadGeo8R00NegYMask29
private noncomputable def m30 : Nat := certificateQuadGeo8R00NegYMask30
private noncomputable def m31 : Nat := certificateQuadGeo8R00NegYMask31
private noncomputable def m32 : Nat := certificateQuadGeo8R00NegYMask32
private noncomputable def m33 : Nat := certificateQuadGeo8R00NegYMask33
private noncomputable def m34 : Nat := certificateQuadGeo8R00NegYMask34
private noncomputable def m35 : Nat := certificateQuadGeo8R00NegYMask35
private noncomputable def m36 : Nat := certificateQuadGeo8R00NegYMask36
private noncomputable def m37 : Nat := certificateQuadGeo8R00NegYMask37
private noncomputable def m38 : Nat := certificateQuadGeo8R00NegYMask38
private noncomputable def m39 : Nat := certificateQuadGeo8R00NegYMask39
private noncomputable def m40 : Nat := certificateQuadGeo8R00NegYMask40
private noncomputable def m41 : Nat := certificateQuadGeo8R00NegYMask41
private noncomputable def m42 : Nat := certificateQuadGeo8R00NegYMask42
private noncomputable def m43 : Nat := certificateQuadGeo8R00NegYMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo8R00NegYMask44
private noncomputable def m43c450 : Nat := certificateQuadGeo8R00NegYMask45
private noncomputable def m44 : Nat := certificateQuadGeo8R00NegYMask46
private noncomputable def m45 : Nat := certificateQuadGeo8R00NegYMask47
private noncomputable def m46 : Nat := certificateQuadGeo8R00NegYMask48
private noncomputable def m47 : Nat := certificateQuadGeo8R00NegYMask49
private noncomputable def m48 : Nat := certificateQuadGeo8R00NegYMask50
private noncomputable def m49 : Nat := certificateQuadGeo8R00NegYMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R00NegYMask52
private noncomputable def m51 : Nat := certificateQuadGeo8R00NegYMask53
private noncomputable def m52 : Nat := certificateQuadGeo8R00NegYMask54
private noncomputable def m53 : Nat := certificateQuadGeo8R00NegYMask55
private noncomputable def m54 : Nat := certificateQuadGeo8R00NegYMask56
private noncomputable def m55 : Nat := certificateQuadGeo8R00NegYMask57
private noncomputable def m56 : Nat := certificateQuadGeo8R00NegYMask58
private noncomputable def m57 : Nat := certificateQuadGeo8R00NegYMask59
private noncomputable def m58 : Nat := certificateQuadGeo8R00NegYMask60
private noncomputable def m59 : Nat := certificateQuadGeo8R00NegYMask61
private noncomputable def m59c0 : Nat := certificateQuadGeo8R00NegYMask62
private noncomputable def m60 : Nat := certificateQuadGeo8R00NegYMask63
private noncomputable def m61 : Nat := certificateQuadGeo8R00NegYMask64
private noncomputable def m62 : Nat := certificateQuadGeo8R00NegYMask65
private noncomputable def m63 : Nat := certificateQuadGeo8R00NegYMask66
private noncomputable def m64 : Nat := certificateQuadGeo8R00NegYMask67
private noncomputable def m64c0 : Nat := certificateQuadGeo8R00NegYMask68
private noncomputable def m65 : Nat := certificateQuadGeo8R00NegYMask69
private noncomputable def m66 : Nat := certificateQuadGeo8R00NegYMask70
private noncomputable def m67 : Nat := certificateQuadGeo8R00NegYMask71
private noncomputable def m68 : Nat := certificateQuadGeo8R00NegYMask72
private noncomputable def m69 : Nat := certificateQuadGeo8R00NegYMask73
private noncomputable def m70 : Nat := certificateQuadGeo8R00NegYMask74
private noncomputable def m71 : Nat := certificateQuadGeo8R00NegYMask75
private noncomputable def m72 : Nat := certificateQuadGeo8R00NegYMask76
private noncomputable def m73 : Nat := certificateQuadGeo8R00NegYMask77
private noncomputable def m74 : Nat := certificateQuadGeo8R00NegYMask78
private noncomputable def m75 : Nat := certificateQuadGeo8R00NegYMask79
private noncomputable def m76 : Nat := certificateQuadGeo8R00NegYMask80
private noncomputable def m77 : Nat := certificateQuadGeo8R00NegYMask81
private noncomputable def m78 : Nat := certificateQuadGeo8R00NegYMask82
private noncomputable def m79 : Nat := (sunMask% ["g4320/"])
private noncomputable def m80 : Nat := certificateQuadGeo8R00NegYMask83
private noncomputable def m81 : Nat := certificateQuadGeo8R00NegYMask84
private noncomputable def m82 : Nat := certificateQuadGeo8R00NegYMask85
private noncomputable def m83 : Nat := (sunMask% ["g4320/"])
private noncomputable def m84 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49203, 53380, 100616, 9965, 52556, 26644, 69342, 34488, 34635, 43597, 10154, 112082, 69365,
    150242, 150259, 34717, 64502, 52575, 27011, 52609, 34428, 94049, 63590, 100729, 107178, 49257,
    150274, 10289, 27294, 34757, 27776, 10369, 94447, 34571, 42577, 524, 34558, 26966, 26804,
    27128, 150291, 48527, 107198, 45745, 64578, 52631, 150310, 79444, 752, 49247, 11221, 34833,
    136314, 150328, 52751, 150348, 150353, 104351, 39199, 150379, 150391, 35146, 150406, 150420,
    104168, 150446, 80128, 150459, 150469, 150487, 150500, 52654, 150517, 150533, 150549, 108301,
    43703, 45356, 95511, 53888, 53671, 150562, 150580, 150604, 39575, 150622, 150630, 11734,
    150647, 108797, 39331, 49146, 45401, 39624, 150664, 150682, 150694, 49880, 150712, 104156,
    52705, 12202, 150733, 150739, 150762, 54033, 1368, 70777, 150778, 37983, 112043, 150792,
    150809, 28662, 150820, 49717, 105254, 69444, 150840, 150859, 39394, 150868, 49646, 150893,
    150898, 150923, 150940, 49865, 11128, 150956, 1422, 150961, 49629, 28686, 46697, 11050,
    112294, 150985, 39140, 45387, 112306, 150997, 151009, 151027, 101627, 151051, 12279, 53830,
    151064, 28414, 115904, 2790, 13105, 28345, 95368, 49734, 71289, 54850, 36241, 151074, 151101,
    151106, 13876, 151135, 95775, 12968, 2096, 151149, 82144, 151164, 151183, 151199, 72967, 2926,
    151204, 151230, 151245, 151248, 151266, 28794, 42899, 14784, 151287, 82894, 55601, 39715,
    151296, 28892, 13895, 108915, 151316, 39999, 13972, 54415, 52839, 151334, 50517, 46189, 52996,
    151358, 151360, 12463, 39606, 72024, 54587, 151389, 52756, 79661, 151400, 151415, 151435,
    112982, 151441, 29617, 2864, 151467, 151475, 151503, 13217, 35660, 151515, 151520, 14213,
    142285, 12487, 151538, 151558, 49708, 151569, 151586, 36396, 151606, 17851, 151616, 151645,
    151659, 151676, 151693, 151699, 29985, 36482, 68714, 151726, 151739, 62306, 151757, 151761,
    31347, 130960, 151783, 4639, 151801, 17039, 41111, 151812, 151832, 151854, 67041, 151863,
    17072, 151873, 151900, 151904, 151922, 151944, 151953, 151971, 83796, 31570, 151995, 152014,
    30278, 152016, 115153, 152041, 152058, 152078, 152080, 152111, 152119, 152143, 35519, 14832,
    125263, 152146, 49780, 14954, 30988, 108961, 48977, 152173, 152185, 38381, 152193, 14267,
    101929, 152218, 152238, 40165, 40176, 152247, 152261, 14371, 152275, 96749, 15099, 152303,
    152310, 73352, 107413, 152326, 152348, 152364, 48552, 152372, 152384, 152410, 40854, 50778,
    152428, 40927, 83492, 152441, 109021, 152455, 152473, 73566, 152488, 152500, 15265, 53118,
    115095, 152514, 137379, 125928, 4502, 113285, 152542, 15529, 152545, 152569, 152590, 152595,
    152608, 152637, 152643, 152657, 152681, 152698, 36633, 44325, 152706, 152732, 152740, 152753,
    152775, 152797, 152810, 4889, 152825, 49010, 152838, 30302, 149302, 152858, 152864, 152886,
    36783, 14639, 83942, 152905, 152921, 56159, 152931, 117884, 30393, 17505, 36831, 152947,
    74009, 29205, 45591, 30482, 152975, 152988, 31875, 152997, 74568, 153008, 153032, 153040,
    153057, 30655, 30669, 16338, 5217, 31975, 74225, 97244, 153073, 13863, 153093, 101881, 46436,
    153105, 153125, 153138, 153164, 105415, 153178, 123726, 16530, 153193, 153204, 153218, 96788,
    115087, 40835, 116931, 55002, 153241, 153248, 102160, 112808, 48563, 153269, 153287, 153299,
    153321, 137406, 50990, 14521, 149238, 45548, 153331, 110252, 153353, 50235, 153374, 15749,
    55283, 153378, 153395, 153409, 153437, 40419, 97016, 153449, 153460, 153479]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [102302, 153500, 17441, 153516, 31775, 16027, 153533, 153545, 139551, 153556, 16255, 153577,
    63506, 153599, 153614, 153630, 102355, 153633, 153662, 153676, 74663, 153681, 153709, 153725,
    153734, 153754, 153767, 153785, 153798, 153813, 153824, 153846, 153871, 51308, 153880, 153890,
    75042, 153917, 153923, 153944, 153956, 153981, 153991, 154004, 154027, 154043, 154056, 154069,
    154091, 154099, 154117, 154137, 154147, 154172, 154189, 154202, 154214, 154227, 154245,
    154271, 154284, 154296, 154313, 58192, 37063, 154322, 154340, 21269, 154361, 32868, 154379,
    154397, 154407, 154424, 21506, 154438, 45679, 154458, 88777, 154465, 154494, 154508, 154518,
    154535, 154548, 154564, 21883, 154590, 154601, 154617, 154638, 154651, 154670, 154682, 154690,
    99109, 154708, 154729, 154750, 154767, 154782, 22156, 154790, 106382, 154807, 154816, 154835,
    154852, 154868, 154893, 126747, 154899, 154920, 154939, 154951, 51500, 154972, 51509, 22272,
    154980, 22303, 155002, 120051, 155008, 155028, 89485, 114437, 41842, 155045, 155056, 155077,
    155093, 22600, 155107, 155130, 155146, 155163, 155179, 155193, 155202, 155219, 155234, 155250,
    155266, 155293, 76248, 22831, 155296, 155312, 155329, 155355, 155371, 155390, 41889, 155403,
    155418, 155436, 155450, 155467, 47537, 22996, 155473, 155491, 107656, 155519, 51639, 90275,
    155524, 109137, 155543, 155567, 155582, 99587, 155584, 8785, 155608, 155630, 155647, 155657,
    155668, 155685, 33457, 155696, 155717, 155736, 155747, 51724, 155773, 155777, 155803, 155822,
    155828, 155848, 155857, 155887, 155890, 155913, 9038, 155935, 155942, 155967, 155982, 155995,
    156011, 156026, 156042, 156059, 37273, 90716, 156068, 156093, 156108, 156115, 156130, 23754,
    156149, 156171, 41987, 156190, 9473, 156205, 156210, 23848, 156236, 156252, 156263, 156281,
    102860, 156290, 156318, 156328, 156350, 156353, 156382, 156394, 156415, 156423, 156444,
    156452, 156469, 156485, 156501, 156522, 156530, 156555, 9682, 24343, 156565, 156587, 156602,
    24552, 156614, 156624, 156647, 156667, 91690, 60736, 156682, 53294, 156701, 156704, 24682,
    156735, 45063, 156747, 156760, 156780, 51884, 51900, 156785, 91950, 156814, 100169, 100182,
    156830, 156833, 156850, 156865, 156881, 156896, 24991, 156927, 156940, 52133, 156950, 156965,
    156977, 157004, 52155, 157019, 52190, 37337, 60923, 157032, 157040, 25544, 157064, 157076,
    157088, 157111, 157131, 157149, 25654, 52293, 157157, 157168, 25692, 92921, 157196, 157208,
    157224, 157243, 157250, 157269, 63581, 157290, 157298, 157327, 157335, 157354, 157364, 157388,
    157399, 157420, 157431, 157455, 157468, 157481, 157497, 142702, 157517, 37485, 157521, 157537,
    157560, 157578, 93841, 157597, 157612, 157628, 157643, 157662, 157665, 157681, 157711, 157726]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [45, 26669, 52532, 37529, 157736, 26679, 157758, 45166, 157775, 34507, 9988, 157, 44728, 10055,
    49510, 10079, 157777, 157806, 157820, 10040, 27251, 66920, 94194, 43618, 326, 42547, 157830,
    45783, 157844, 34437, 42637, 49219, 34610, 45193, 27148, 10387, 94833, 63142, 157857, 157878,
    27213, 42841, 157901, 10495, 157906, 157930, 53498, 45371, 10783, 28034, 157937, 27323,
    157958, 49345, 34804, 53546, 34866, 157974, 11761, 421, 157984, 158009, 158029, 28019, 27193,
    49368, 1566, 39354, 42801, 35198, 34892, 158036, 35237, 158058, 53734, 52720, 158067, 35915,
    158083, 158096, 1211, 1796, 11650, 54058, 68501, 1526, 158121, 11063, 158131, 11256, 49982,
    1712, 64958, 1224, 49999, 158159, 28443, 158167, 39458, 158176, 12118, 158203, 112507, 49582,
    158215, 1252, 11681, 45239, 45288, 53992, 158231, 158246, 108874, 27529, 158256, 158276,
    158294, 28573, 12043, 35270, 49652, 28140, 158315, 54245, 158328, 14147, 49821, 136596, 54600,
    158343, 54987, 46575, 158361, 5199, 64619, 28056, 12318, 11673, 49898, 158378, 158398, 28215,
    1406, 1113, 28229, 30729, 49601, 68537, 158406, 158418, 39870, 39873, 52903, 12077, 1232,
    158443, 36229, 50422, 158454, 54262, 158465, 158489, 158501, 3926, 13779, 49744, 158523,
    49767, 13915, 158542, 2858, 158554, 158568, 13153, 30961, 158582, 158604, 158616, 158630,
    158653, 158667, 158681, 158693, 158705, 158721, 53057, 16782, 36502, 158739, 158764, 16992,
    158783, 158785, 50201, 51053, 158808, 41168, 36654, 15633, 30248, 158831, 158842, 39823,
    158858, 117268, 30455, 30538, 85472, 158875, 158881, 74176, 30694, 35899, 140314, 1517,
    158907, 28358, 158919, 158928, 49952, 1748, 49591, 158951, 158969, 158978, 81837, 158999,
    13666, 159022, 112664, 159036, 159042, 159069, 159077, 12984, 159090, 13948, 13020, 29694,
    159117, 13079, 2899, 50073, 159126, 117451, 159139, 12523, 159160, 13395, 83069, 159176,
    159197, 159201, 95976, 159216, 36450, 14386, 159244, 17878, 17923, 159250, 112778, 159268,
    65446, 74450, 50797, 73518, 5422, 15241, 159284, 159311, 159319, 3176, 159330, 4338, 67200,
    30005, 159349, 15400, 159361, 50972, 159389, 31424, 159395, 143432, 159411, 41132, 41143,
    159425, 35730, 159449, 159466, 4820, 159482, 159496, 159504, 159525, 31630, 14612, 50284,
    16127, 51182, 96072, 109062, 16182, 159540, 51225, 159556, 124790, 30568, 159571, 159599,
    50400, 159614, 20635, 20679, 159620, 159632, 159652, 159672, 159688, 159697, 159716, 159742,
    159744, 159765, 159780, 159803, 159821, 159833, 159854, 67942, 58590, 58642, 159858, 159872,
    51455, 159902, 33243, 159907, 159926, 159944, 159957, 159982, 108130, 159990, 160000, 160024,
    160034, 23601, 160061, 160075, 160089, 160108, 160121, 44522, 24332, 24356, 160132, 160146,
    160167, 51907, 160177, 160193, 51933, 160208, 160227, 160254, 160268, 160282, 160296, 160318,
    160326, 47968, 160347, 160352, 160383, 160395, 160408, 160422, 160437, 160454, 146769, 160469,
    160489, 160500, 160520, 160529, 160550, 160567, 160589, 160602, 160615, 26239, 160630, 160654,
    160671]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -4, 3) (1, 0, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat := [9942]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, -8, 7) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9942]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, -8, 5) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [93927, 109, 100676, 160678, 52583, 43723, 10408, 190, 38894, 35000, 160690, 34375, 39077,
    27930, 160710, 94297, 27749, 160722, 160744, 10204, 46046, 160753, 160771, 44023, 104609,
    49500, 105354, 34680, 107024, 79491, 160786, 160810, 115825, 128736, 1339, 81844, 12897,
    160827, 160835, 160854, 96665, 105508, 108320, 3673, 1612, 35100, 28105, 38977, 28431, 160875,
    160886, 96319, 115035, 160904, 160923, 36354, 160930, 160955, 50636, 160973, 36477, 137143,
    50699, 160984, 123747, 50841, 15569, 160996, 4803, 3385, 161011, 36662, 98128, 30269, 85123,
    161035, 51191, 104734, 161052, 161068, 161072, 161097, 161109, 47673, 161127, 161138, 161157,
    52169, 161173, 161188, 26212, 161202, 52527]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, -8, 5) (1, 0, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [100778, 160678, 100676, 161216, 52583, 68238, 477, 160690, 161237, 161255, 27930, 161272,
    94297, 161285, 160771, 161302, 161315, 160722, 45761, 34680, 94347, 161336, 128736, 161359,
    38894, 27888, 44023, 104609, 161365, 160744, 105354, 161385, 128495, 100746, 160752, 161401,
    161410, 1835, 115825, 1339, 70643, 161435, 81850, 161454, 160835, 29806, 161458, 104734,
    161486, 161492, 161514, 1604, 35100, 1303, 161532, 160810, 160875, 96319, 161545, 160827,
    160904, 160928, 161560, 17911, 160984, 123747, 161575, 147496, 161584, 161612, 5498, 31496,
    160996, 3385, 36663, 50243, 40489, 161621, 105838, 161641, 3673, 161068, 161072, 161109,
    161653, 89339, 161669, 161694, 114532, 161698, 161727, 161732, 161127, 52169, 122430, 161173,
    161755, 161773, 161202, 161785]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, -8, 7) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [45, 26669, 52532, 93927, 34375, 109, 45166, 34507, 9988, 94246, 157791, 157, 160, 49510, 44728,
    10408, 190, 10204, 27251, 39077, 49219, 45174, 43618, 10178, 34665, 66920, 26943, 42547,
    42633, 38894, 161805, 34439, 34536, 160753, 43723, 157844, 45193, 52583, 27213, 107024, 10065,
    34610, 10387, 10477, 10608, 35000, 10783, 45371, 39222, 689, 94987, 11347, 161813, 27749,
    53498, 158058, 49674, 27323, 42841, 157878, 34804, 157906, 27169, 49345, 34866, 1612, 53734,
    46046, 35420, 35230, 42596, 49500, 52720, 42801, 12118, 11063, 39354, 54058, 38080, 29255,
    35926, 45288, 39458, 28056, 35198, 1489, 35237, 101060, 11033, 11256, 28573, 49982, 39870,
    160786, 112507, 49582, 35915, 1252, 45239, 158907, 29286, 95647, 12167, 158418, 12077, 158159,
    28019, 2585, 54837, 50422, 12897, 49744, 13948, 14014, 14887, 112454, 14060, 29002, 13269,
    49821, 160854, 161831, 55248, 158361, 606, 11673, 11681, 158398, 35100, 28229, 63288, 30729,
    44088, 68537, 80605, 49942, 12043, 39873, 35270, 11085, 64958, 49999, 112374, 28443, 11650,
    161853, 36229, 81844, 3926, 13789, 36257, 161857, 49767, 13915, 4008, 2840, 52985, 115018,
    161875, 161888, 13075, 50504, 30909, 161912, 161928, 2965, 13148, 30926, 14097, 30961, 50097,
    158604, 158630, 40681, 43079, 40688, 36354, 158681, 161949, 160955, 161967, 158725, 53057,
    65057, 50841, 31295, 16914, 16936, 161969, 50201, 161991, 41168, 144169, 162001, 108320,
    36654, 36662, 15633, 30248, 162018, 50243, 15728, 50284, 16127, 158842, 161035, 30536, 31953,
    30694, 35899, 35941, 28215, 10938, 28105, 43929, 162032, 38977, 28594, 49587, 28430, 50010,
    29549, 14781, 13641, 67130, 159036, 159042, 28899, 159077, 12984, 158554, 115035, 2899, 50073,
    162061, 36313, 50552, 160923, 162068, 158176, 36320, 158667, 160930, 13403, 162082, 83069,
    162097, 50636, 40799, 162117, 162134, 162146, 159201, 50685, 137143, 17878, 50699, 162172,
    104992, 159268, 16705, 162190, 40254, 50797, 15220, 111924, 162199, 162218, 50852, 17955,
    15241, 3176, 40985, 162228, 162241, 162258, 41026, 84776, 30005, 162284, 30049, 30093, 15400,
    50972, 64222, 158783, 35730, 18025, 36602, 15569, 162296, 51053, 4803, 4828, 142424, 162314,
    136869, 159482, 159496, 161011, 31565, 15630, 30269, 162333, 51074, 162350, 17234, 56065,
    31630, 4926, 144253, 14608, 162354, 53180, 162368, 96072, 30455, 51191, 17582, 17626, 140569,
    30568, 138870, 50402, 20635, 162394, 162412, 162417, 162444, 161052, 162452, 159652, 159692,
    114278, 162471, 162483, 162499, 162524, 161097, 162538, 162557, 159780, 159833, 162560, 58590,
    162584, 58642, 162607, 51455, 124212, 162622, 162634, 51560, 162654, 8442, 162663, 160000,
    23174, 76590, 162675, 162701, 162707, 162735, 23601, 162748, 162757, 162771, 162787, 160121,
    24194, 44522, 51796, 24356, 160167, 162800, 162831, 51933, 161157, 160296, 160326, 60877,
    162834, 162857, 162866, 162891, 162907, 162917, 141739, 161188, 162928, 25743, 160454, 160489,
    162949, 25806, 160500, 162968, 52376, 52395, 26212, 162983, 162998, 160589, 63054, 163014,
    26354, 163033, 52527, 61524]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -4, 1) (1, 0, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [9942]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, -8, 3) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [34331, 10010, 10259, 27084, 160722, 10081, 34680, 49265, 10523, 326, 52680, 10635, 10040,
    10540, 10224, 52691, 157857, 163047, 10573, 48952, 11877, 49566, 34691, 27516, 28074, 11753,
    12106, 509, 49295, 94931, 49368, 614, 48207, 1274, 10948, 11096, 27728, 49523, 17641, 158215,
    12293, 101556, 158096, 39567, 36042, 11530, 1712, 163070, 163082, 53823, 12576, 94452, 101542,
    12255, 97319, 95220, 35127, 28734, 825, 11796, 29511, 163096, 96319, 13807, 13809, 163108,
    112079, 163120, 2232, 44195, 163151, 163162, 14147, 163178, 14167, 39780, 31072, 15009,
    163195, 31226, 17923, 159250, 50757, 50167, 5407, 163206, 16782, 159319, 163222, 16795, 15341,
    163236, 158785, 17178, 36608, 47038, 159525, 163253, 18071, 53157, 15806, 17554, 40449,
    163278, 39831, 5066, 74032, 159571, 5214, 163294, 159821, 41764, 8630, 163303, 23579, 51728,
    160073, 163316, 42132, 53310, 25565, 33957, 34094, 163340]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, -8, 1) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26681, 10010, 108719, 93976, 27084, 94305, 160722, 37658, 10081, 34680, 326, 107846, 27930,
    107806, 52680, 69665, 79398, 34691, 163354, 94194, 49368, 27516, 49523, 52926, 48207, 80084,
    101542, 101556, 11530, 40566, 163070, 117424, 163370, 17178, 74176, 45220, 2286, 1575, 12255,
    95220, 108874, 43753, 39567, 36042, 29511, 163096, 96319, 163108, 163382, 2232, 82212, 44195,
    163404, 13182, 14147, 163178, 14167, 39780, 50156, 163418, 161560, 35684, 158705, 163427,
    163452, 163195, 31226, 163469, 50757, 50167, 74450, 5407, 15341, 36608, 163253, 43289, 15806,
    40449, 39823, 40471, 68792, 74032, 159571, 84259, 159716, 163478, 161072, 163498, 41764,
    159926, 159944, 99470, 163509, 8630, 163533, 163543, 163316, 42132, 160193, 52167, 52223,
    34094, 160550]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [157736, 26681, 157775, 93976, 94393, 37529, 160722, 157830, 326, 34680, 27148, 27930, 10040,
    365, 107846, 53546, 160690, 11761, 157857, 163354, 158096, 94194, 94452, 421, 49368, 1712,
    163070, 158067, 136596, 80084, 1526, 108874, 158294, 1211, 158167, 158454, 160835, 163554,
    163452, 105508, 163577, 17178, 74176, 101542, 158215, 95220, 158256, 115825, 49660, 28140,
    1232, 825, 158978, 96319, 163592, 29694, 2232, 163613, 163404, 163619, 14167, 158616, 158705,
    15048, 102058, 17923, 163632, 159250, 50167, 74450, 5422, 56359, 163206, 16782, 159311,
    159319, 158785, 159466, 158808, 159525, 85123, 39823, 109062, 104734, 159571, 159599, 163653,
    159697, 159716, 161072, 159821, 159858, 159872, 159926, 159944, 108642, 99562, 163543, 161127,
    163668, 160075, 160193, 52167, 160347, 160469, 163683, 160550, 160602]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26669, 37529, 93927, 93976, 26681, 45166, 191, 160, 69665, 49510, 66920, 161805, 10204, 49219,
    157802, 34536, 107024, 45193, 157874, 43723, 94194, 160753, 111566, 52583, 34680, 27213,
    38894, 114832, 112104, 107846, 27197, 10387, 414, 34998, 160690, 79780, 69906, 45371, 34732,
    94151, 34806, 39222, 163354, 11761, 100746, 49368, 27930, 163705, 163715, 163733, 42843,
    42596, 160722, 157906, 44023, 27467, 107904, 37786, 27990, 48858, 100809, 163744, 163768,
    128736, 49999, 49500, 80051, 42801, 104279, 163791, 160875, 52720, 158067, 27349, 163801,
    1526, 115825, 45220, 35863, 112507, 45288, 163818, 163833, 158907, 30729, 104609, 39458,
    163849, 163871, 46046, 29255, 160786, 49582, 45239, 28229, 35237, 163875, 71022, 40551, 11084,
    81179, 50422, 38080, 80084, 35926, 1517, 101060, 108874, 95647, 163901, 39873, 158951, 160886,
    46308, 36229, 28814, 158999, 13649, 163916, 3926, 163927, 49767, 82945, 52985, 101358, 161888,
    50506, 117424, 163943, 16421, 158560, 163619, 81611, 67251, 50201, 132116, 62500, 163960,
    101542, 11685, 80614, 35100, 95220, 43929, 162032, 68529, 38977, 12043, 12268, 50010, 14752,
    163975, 163996, 112664, 13789, 159036, 164000, 164025, 164036, 12984, 164060, 29694, 101363,
    115035, 164075, 82212, 112454, 164083, 164097, 109721, 112710, 164126, 164142, 164150, 164170,
    158582, 158604, 158630, 163554, 164181, 164197, 36354, 164222, 164233, 160955, 164246, 81578,
    13403, 35684, 73181, 96665, 158725, 95996, 105508, 163577, 164260, 41026, 56397, 159349,
    164275, 164294, 17050, 15569, 164308, 164324, 161991, 164344, 164356, 108320, 36662, 15630,
    30252, 43268, 50262, 85123, 164379, 36748, 144306, 164386, 164405, 143644, 39823, 162368,
    164424, 85472, 163653, 74176, 49898, 10938, 80605, 45458, 35490, 114966, 96319, 43051, 109685,
    2160, 164442, 2232, 50073, 164462, 44195, 83009, 160923, 162068, 163370, 12543, 164466,
    161560, 158705, 164488, 163427, 95587, 164510, 164513, 160973, 117539, 159201, 36450, 137143,
    112743, 164529, 164552, 163469, 83352, 164560, 102131, 96821, 44268, 74450, 73518, 56359,
    164591, 164599, 3176, 164615, 164633, 84762, 15314, 3210, 125908, 161612, 117055, 164645,
    41141, 17108, 30177, 51053, 4828, 109873, 55922, 159496, 164666, 162333, 51074, 164676,
    164695, 4926, 144257, 14612, 162354, 164716, 53180, 132355, 29170, 164732, 62417, 164749,
    164752, 164768, 18120, 109062, 55519, 117294, 104734, 164785, 30538, 5089, 128953, 159599,
    164814, 112889, 161052, 164829, 159652, 159697, 164840, 159716, 164861, 41654, 164873, 163478,
    164882, 161072, 164902, 164913, 161097, 164930, 164946, 159780, 164971, 164983, 164999,
    165015, 165026, 165054, 114385, 165060, 159833, 165081, 165094, 162607, 22078, 165117, 165120,
    165143, 165161, 22244, 165168, 165190, 165211, 165223, 108123, 165241, 159926, 159944, 51560,
    120209, 8279, 165257, 99470, 108642, 159990, 165274, 165289, 99605, 165309, 165319, 162701,
    165337, 51728, 23601, 161127, 165357, 165369, 165387, 165398, 165411, 165431, 121423, 165449,
    165470, 165472, 33734, 165501, 160121, 24216, 24332, 165510, 165522, 43464, 165543, 165552,
    114777, 165572, 165599, 160167, 161138, 91876, 160193, 160268, 165614, 52167, 165617, 160347,
    165637, 162866, 165657, 52223, 126862, 162917, 165668, 165687, 165709, 149764, 165719, 165738,
    160468, 165752, 165768, 163683, 165788, 165799, 141916, 26212, 160550, 165822, 52527, 165838]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [45, 109, 157736, 52532, 34507, 157775, 157758, 34375, 43618, 157830, 10408, 34437, 9988, 42633,
    27251, 94833, 157844, 10495, 94297, 44728, 27148, 39077, 34665, 10783, 53498, 27749, 10065,
    27323, 158058, 49345, 689, 39870, 158167, 11809, 39354, 52926, 157857, 160771, 54058, 1612,
    1211, 35270, 53734, 70444, 160835, 42547, 129525, 35198, 53992, 1113, 11256, 160810, 158294,
    12167, 28573, 49982, 158159, 165847, 30849, 161853, 49744, 2840, 30961, 29002, 158653, 49821,
    65057, 158842, 606, 64619, 30694, 28056, 11673, 158211, 1252, 28215, 28103, 158121, 27529,
    1796, 158418, 52903, 12077, 28443, 54837, 158454, 158489, 28899, 159077, 13915, 4008, 159117,
    158554, 115018, 13079, 158616, 158176, 13269, 160854, 162082, 50636, 15048, 14386, 165867,
    50685, 17878, 50699, 17923, 16610, 159250, 160984, 104992, 50757, 16705, 123747, 50797,
    165878, 50841, 159319, 55086, 15400, 41168, 159482, 161011, 36654, 15633, 56065, 31626, 50284,
    161035, 17582, 158361, 131491, 159571, 165889, 162452, 159672, 161068, 163498, 58590, 58642,
    159872, 162634, 159957, 160000, 165909, 114532, 114574, 99562, 163668, 160061, 160075, 165928,
    44522, 165945, 162831, 51933, 92131, 161173, 160454, 160489, 160500, 160589, 160602, 165962]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -8, 3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [2, 45, 43544, 52532, 10010, 109, 34507, 34375, 108719, 94305, 157830, 37658, 44728, 10408,
    10783, 27251, 49674, 107806, 42547, 34691, 49345, 689, 53734, 79398, 39870, 45260, 12106,
    10065, 34866, 35230, 12167, 165974, 35420, 1612, 2840, 65057, 50167, 165985, 41168, 50243,
    35198, 108758, 35899, 40535, 12331, 28103, 29286, 11033, 49982, 158418, 52901, 40566, 166009,
    166020, 29549, 2585, 54837, 49744, 28899, 4008, 158554, 14887, 115018, 13075, 14060, 40799,
    15048, 162134, 50685, 17878, 16571, 104992, 140712, 50757, 16705, 40254, 50841, 166037, 55252,
    161011, 166057, 15633, 50284, 17582, 138870, 166071, 37010, 166093, 166104, 162499, 166125,
    163498, 58642, 166136, 124212, 166151, 166166, 166180, 162634, 162663, 166198, 163509, 23174,
    114574, 114619, 166222, 44522]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -8, 1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [2, 43544, 37545, 43576, 108719, 94305, 100778, 78957, 44728, 78907, 26832, 94833, 10408, 10308,
    157775, 94348, 79013, 42547, 158056, 161315, 79056, 101637, 27402, 1612, 103390, 166228,
    37716, 53734, 49345, 107806, 39870, 165974, 103211, 45260, 114895, 103141, 10065, 37822,
    43663, 39528, 12106, 45317, 71201, 38911, 78992, 79398, 12331, 38113, 29296, 158167, 166009,
    84372, 108836, 166243, 166264, 166287, 16719, 166289, 43289, 138870, 43642, 129525, 35190,
    158211, 39540, 158406, 1695, 39655, 52901, 28598, 49587, 40566, 14781, 71617, 104839, 82913,
    166312, 115018, 107202, 166324, 104706, 16571, 104992, 96800, 40254, 123747, 50841, 166037,
    166337, 166357, 84830, 166379, 140870, 161011, 166396, 166057, 166412, 166419, 166435, 166460,
    117870, 97112, 46682, 97179, 166468, 165889, 37010, 166480, 166093, 166507, 166523, 163498,
    166530, 166552, 166567, 166588, 166594, 166136, 124212, 166613, 166166, 109101, 89353, 160000,
    163509, 165909, 166636, 166653, 166664, 166680, 166691, 121445, 166711, 44522, 165945, 166721,
    166736, 166758]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -8, 1) (1, 0, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [2, 166777, 157736, 52532, 63080, 108719, 34375, 100778, 26916, 78957, 157775, 10408, 157758,
    94833, 157830, 157844, 79056, 166794, 94348, 70871, 10448, 161315, 37716, 158056, 103141,
    49345, 128724, 103390, 166228, 112465, 78992, 158167, 45260, 114895, 49744, 160904, 79074,
    129525, 161410, 112287, 53992, 1113, 115881, 2303, 161853, 50023, 166288, 40939, 64619,
    158211, 104435, 68501, 158121, 161336, 158406, 1211, 104096, 52903, 28598, 112202, 81850,
    71617, 46344, 166813, 28899, 13915, 166830, 4008, 159117, 158554, 13075, 166324, 71917,
    166841, 165867, 116882, 65057, 123747, 166848, 55086, 15400, 4495, 118118, 166396, 166412,
    96051, 166419, 97112, 55463, 84090, 4968, 158361, 166468, 165889, 161068, 166507, 166876,
    166890, 159872, 89616, 166910, 166912, 99562, 90662, 166936, 163668, 160061, 166691, 47787,
    165928, 44522, 165945]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -8, 3) (1, 0, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [45, 37529, 157736, 26681, 63080, 157758, 157775, 9988, 10055, 100778, 10079, 157777, 161237,
    157806, 27251, 100676, 104065, 157874, 157844, 49219, 160753, 94194, 157857, 157830, 94833,
    42637, 10495, 52583, 34437, 94297, 34680, 100746, 161272, 26909, 42841, 160690, 37739, 34732,
    38894, 10699, 34804, 161285, 100853, 70444, 161315, 49368, 674, 104388, 27323, 49345, 104281,
    112153, 160771, 166794, 166948, 100809, 27930, 157906, 158203, 11713, 11761, 43827, 39354,
    42801, 27888, 161401, 161410, 1796, 158159, 1081, 166971, 158058, 160722, 161365, 64619,
    161336, 158294, 115825, 103390, 163791, 163768, 128736, 104566, 158211, 34892, 163833, 158083,
    64958, 104402, 160875, 29254, 44023, 158378, 53992, 140314, 128724, 68501, 27529, 158256,
    158406, 107890, 158167, 11618, 166813, 158176, 28056, 129525, 1113, 163818, 1526, 115881,
    158121, 68537, 158276, 104609, 158919, 12043, 49652, 158951, 1236, 166986, 36229, 81850,
    158465, 67146, 49744, 13915, 68659, 4008, 160835, 167005, 96480, 14147, 158630, 158681,
    105354, 158693, 17911, 95996, 159395, 5545, 50201, 98128, 158858, 117268, 5199, 28229, 163801,
    95220, 1517, 94616, 95647, 1677, 160810, 1211, 49952, 167015, 28598, 28431, 161853, 12820,
    158999, 158454, 163996, 71611, 71617, 163916, 81893, 3926, 13779, 159036, 28899, 167036,
    167043, 167071, 112439, 166830, 29694, 2858, 161888, 167087, 160904, 50073, 167100, 164128,
    163619, 54479, 14127, 167104, 110036, 12523, 161560, 96665, 31112, 159197, 167135, 15048,
    160973, 167146, 117539, 159216, 167165, 17923, 163632, 128907, 65057, 166288, 16782, 159311,
    105508, 163577, 144046, 29032, 167179, 41141, 167198, 167209, 166377, 167231, 160996, 159496,
    30252, 167246, 167262, 161621, 117294, 104734, 30497, 158361, 161641, 3673, 158881, 74176,
    163962, 49904, 35100, 158244, 42867, 49591, 167278, 96319, 161545, 68593, 50023, 163927,
    159042, 159077, 159117, 13079, 159126, 16403, 167292, 167296, 40092, 158582, 167317, 167334,
    158616, 167346, 158667, 160928, 167368, 167385, 167393, 162082, 167411, 159201, 167434,
    116882, 137143, 167449, 160984, 167462, 123747, 74450, 97952, 56359, 15241, 164599, 159284,
    159319, 164615, 167474, 55086, 167497, 46209, 125908, 161612, 125947, 5475, 143432, 167508,
    159425, 167522, 105076, 98089, 67058, 41168, 167550, 159482, 167561, 167572, 158831, 167594,
    167612, 159525, 85123, 16127, 158842, 39823, 167625, 63652, 109062, 55519, 69424, 16182,
    63478, 159540, 30538, 85472, 158875, 16312, 159571, 159599, 163653, 84259, 165889, 164814,
    166071, 167647, 167658, 167676, 167690, 167705, 167717, 20679, 159620, 159658, 159672, 164840,
    161068, 167738, 167749, 161072, 167765, 167786, 161097, 167800, 159744, 161109, 159780,
    167823, 167835, 167846, 164999, 167865, 167875, 21529, 159858, 162607, 167903, 159872, 159902,
    165223, 89320, 89339, 166613, 167911, 161669, 159926, 109118, 167927, 167938, 167966, 167983,
    167985, 168001, 168031, 168034, 168061, 159990, 102760, 168067, 161698, 168082, 161727,
    168111, 90662, 168115, 168132, 90890, 160061, 160075, 165369, 165928, 160132, 114757, 168150,
    160167, 168168, 168183, 168207, 92131, 168220, 160268, 52169, 165617, 160347, 168233, 168240,
    122430, 146703, 161173, 37351, 165689, 168266, 160489, 160500, 168287, 165768, 165799, 161202,
    160602, 165962, 168294, 161785, 168314, 100593, 168324, 168339, 168357, 168369]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [114807, 52532, 160678, 45166, 166777, 161216, 43618, 68238, 45783, 115360, 326, 66920, 53498,
    27148, 26704, 10387, 42672, 168385, 28034, 11673, 161385, 168406, 30729, 52720, 163745, 27193,
    125610, 158036, 35237, 1712, 11582, 52924, 158009, 158398, 28573, 158029, 160744, 168426,
    39458, 161435, 128495, 63142, 1303, 158907, 71052, 49999, 27735, 28023, 161454, 158542, 95842,
    28970, 168443, 36450, 83705, 161458, 49898, 168453, 158231, 1406, 161514, 28374, 168472,
    70613, 35270, 81837, 54262, 168493, 68624, 12984, 159090, 38026, 2899, 67421, 168496, 168524,
    13180, 62297, 158604, 168528, 168549, 17817, 136596, 168570, 54987, 168579, 168598, 168622,
    164528, 159268, 65446, 73518, 5422, 159340, 161575, 147496, 161584, 125968, 15400, 5498,
    159411, 31496, 168638, 158785, 168651, 168656, 46575, 159504, 108860, 163278, 30455, 159556,
    168676, 20635, 168698, 166890, 168709, 67942, 58590, 58642, 168725, 168751, 159957, 168754,
    168781, 23601, 168785, 168806, 160121, 44522, 168827, 168836, 51907, 51933, 160208, 160254,
    47968, 168854, 165718, 160615, 160654]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -8, 7) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [26669, 93927, 52532, 93976, 45166, 34375, 49510, 44728, 43618, 45783, 326, 27213, 10204,
    112104, 66920, 26704, 43723, 10387, 157901, 45371, 34998, 27148, 107024, 34536, 111566, 53498,
    53546, 11673, 158029, 53734, 45193, 101542, 49999, 11809, 52720, 80051, 112507, 49582, 136596,
    63142, 79491, 49898, 1252, 158398, 45239, 45288, 35237, 101060, 30729, 163901, 70613, 28573,
    39870, 39458, 28019, 50422, 158568, 30961, 54987, 83069, 30177, 51053, 46575, 158808, 96072,
    160786, 1406, 158907, 11256, 12167, 36020, 38977, 49982, 39873, 12077, 35270, 11084, 81837,
    168493, 159069, 49767, 159088, 115035, 2899, 2232, 158604, 36450, 17878, 102058, 159268, 5422,
    4338, 147496, 15400, 5498, 158785, 17108, 164324, 4828, 161011, 50284, 62500, 162368, 18120,
    30455, 51191, 5066, 159556, 20635, 161052, 163478, 166890, 58364, 58590, 58642, 159957,
    168876, 160000, 23601, 168785, 47787, 160121, 44522, 24332, 51933, 47968, 52223, 160589]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -8, 5) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [114807, 93925, 52534, 93976, 166777, 49510, 78854, 26916, 69697, 161255, 34536, 66920, 79056,
    107024, 112104, 112128, 34998, 168406, 10387, 111566, 27193, 107772, 191, 163744, 103178,
    70147, 52720, 39310, 163052, 45260, 80051, 27148, 125610, 80080, 79721, 71052, 114895, 39458,
    52924, 166412, 1252, 35237, 101060, 158907, 30729, 163901, 112325, 39873, 11084, 163975,
    159088, 35677, 136596, 168570, 168443, 36450, 51053, 161458, 63142, 112521, 45288, 70520,
    70613, 40551, 39432, 168493, 168881, 168911, 12984, 117424, 95842, 168496, 163149, 13180,
    62297, 158604, 97600, 50114, 168917, 164233, 13403, 164488, 168937, 168598, 164529, 73518,
    74472, 83528, 40939, 125968, 5498, 36577, 164308, 164324, 4828, 83705, 68754, 43268, 162368,
    96070, 18120, 97179, 159556, 168944, 168961, 161052, 168698, 163478, 164882, 166876, 166890,
    165081, 168986, 169000, 169010, 51560, 108172, 168754, 90114, 165319, 169025, 23601, 169052,
    169064, 160121, 169083, 165599, 169091, 169107, 92566, 169133, 168854, 107733, 165719, 169143,
    169164]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -8, 5) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [114807, 93925, 52534, 160678, 45166, 166777, 78854, 161216, 69697, 26916, 34536, 161255, 94386,
    79056, 107024, 34998, 168406, 10387, 68238, 112104, 111566, 107772, 191, 161385, 163745,
    70147, 80051, 27148, 125610, 163052, 94474, 79721, 71052, 45260, 114895, 63142, 158907,
    163901, 11084, 161435, 28019, 169183, 169196, 17766, 169207, 168570, 168443, 83705, 161458,
    128495, 112521, 1406, 158036, 28374, 101594, 70520, 169228, 70613, 80458, 40551, 12067, 35270,
    169233, 108888, 81222, 104668, 168493, 68624, 38026, 169255, 95842, 168496, 13180, 62297,
    168549, 82437, 168917, 136596, 72178, 168937, 168622, 164528, 109568, 96009, 169272, 83528,
    161575, 161584, 125968, 5498, 159411, 168651, 168656, 169295, 46575, 163278, 38528, 96070,
    159556, 168961, 161052, 168698, 163478, 166876, 168986, 168709, 169000, 67942, 58642, 76020,
    168754, 165319, 169301, 169025, 169315, 51907, 160208, 169091, 169330, 169107, 92566, 168854,
    107733, 169355, 165719, 169368, 169378, 169143, 169164]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -8, 7) (1, 0, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [45166, 26597, 34313, 93927, 34507, 160, 94305, 44728, 160722, 10081, 52575, 10204, 45193,
    52691, 10154, 39077, 45729, 43604, 42622, 169407, 69989, 45215, 42547, 169418, 94049, 52585,
    34536, 46046, 27197, 34691, 27213, 34665, 38911, 34558, 43778, 107088, 45352, 34757, 38816,
    42841, 410, 42633, 38894, 43723, 49257, 10308, 49325, 169432, 34784, 34680, 34940, 49299,
    49295, 27516, 169455, 49345, 10553, 101523, 10665, 79270, 39092, 136314, 142097, 169465,
    49368, 27794, 39296, 11221, 27719, 39222, 169481, 169492, 52796, 52631, 52680, 49391, 45371,
    163354, 43753, 49717, 49587, 27887, 49904, 39035, 45304, 39043, 169510, 150459, 169520, 49674,
    39415, 42596, 53830, 40535, 112290, 95418, 49999, 169541, 11173, 42749, 11308, 169560, 52654,
    43819, 165974, 169573, 158056, 12255, 1637, 53671, 54009, 49500, 39458, 52705, 79869, 42801,
    63720, 52926, 112507, 97319, 10938, 39540, 44088, 52667, 46070, 49865, 12016, 39140, 150682,
    45260, 52821, 49523, 80490, 35420, 71022, 52901, 150580, 40566, 30702, 80084, 35941, 28103,
    46697, 12277, 35198, 1368, 101556, 36020, 49942, 39567, 12043, 39870, 1354, 49898, 101542,
    63288, 35989, 112529, 95511, 42867, 112374, 35846, 35926, 101060, 38977, 36042, 49982, 45220,
    35863, 28516, 162032, 35100, 169588, 104110, 169604, 50047, 161857, 49688, 169624, 169637,
    164075, 61933, 169660, 54587, 40559, 50422, 52974, 71201, 14784, 13789, 164025, 13893, 49767,
    169670, 169687, 169707, 169727, 40036, 52985, 35356, 2926, 35589, 112454, 169735, 44195,
    35623, 163178, 169754, 137000, 40714, 147625, 169765, 40736, 169791, 50568, 39780, 169796,
    49708, 50612, 35684, 35467, 169821, 101651, 112627, 169836, 169844, 169858, 169879, 42880,
    39919, 50010, 52938, 169897, 104839, 96319, 169911, 12871, 13863, 36257, 109685, 12968, 12984,
    39999, 45488, 166304, 115018, 112071, 50519, 164462, 169921, 104913, 65033, 39606, 167106,
    13269, 163370, 50124, 169949, 50156, 160854, 82449, 169960, 161560, 161831, 13395, 105382,
    15009, 164510, 164513, 169968, 105415, 163195, 169997, 170007, 170025, 97830, 170045, 170050,
    170079, 44268, 170091, 166057, 56029, 105179, 18120, 40494, 161621, 17582, 105811, 109979,
    31873, 17701, 153022, 153061, 170107, 149113, 36065, 40583, 104628, 54104, 170127, 170139,
    29466, 45450, 170153, 12763, 110012, 12402, 36204, 14752, 45458, 14781, 167274, 50443, 12897,
    170163, 151101, 108836, 163382, 166243, 40025, 2232, 96497, 170186, 170202, 36322, 140620,
    36415, 170208, 43126, 15001, 104975, 40207, 109817, 170227, 170246, 40808, 113134, 162146,
    29940, 170269, 170280, 170297, 151663, 170307, 164552, 53057, 50757, 15208, 96851, 170330,
    40927, 5399, 170336, 50873, 166037, 152473, 170366, 162241, 167472, 113186, 170383, 137281,
    170389, 36482, 170414, 40321, 36541, 170418, 3210, 15429, 170436, 67055, 170453, 62341, 15569,
    161999, 55252, 162312, 170467, 170483, 166396, 170509, 108320, 36654, 44325, 162333, 170513,
    162018, 85082, 50262, 53157, 162354, 53180, 105763, 170540, 109909, 29180, 170544, 56159,
    51143, 125425, 16091, 51174, 40449, 39823, 170560, 163278, 45591, 51191, 170579, 131403,
    30538, 170597, 153040, 112851, 166071, 112889, 170614, 170631, 105273, 2311, 170648, 112925,
    170670, 170683, 81049, 170696, 140095, 170709, 35490, 164442, 54924, 164181, 170728, 170745,
    170762, 130599, 50636, 170783, 40799, 162117, 159215, 50699, 53040, 151683, 170792, 170806,
    113139, 97795]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [170826, 140712, 16719, 96880, 73518, 170835, 170863, 166289, 16795, 40985, 41026, 56397,
    170869, 113259, 30093, 170895, 50986, 170903, 161973, 158783, 4639, 105665, 170913, 170933,
    31447, 41111, 170955, 64237, 151863, 151873, 170975, 31505, 170990, 45554, 36608, 152659,
    162350, 31626, 43289, 113455, 30315, 56104, 109901, 171004, 171018, 152886, 171030, 45573,
    171054, 171060, 30340, 171079, 164732, 41238, 62447, 171101, 51162, 64414, 62500, 143644,
    36831, 171105, 171122, 152058, 164424, 5089, 153032, 16348, 5217, 152109, 50402, 62087, 40619,
    46740, 36120, 97384, 13182, 171137, 112743, 127884, 139105, 171166, 164260, 84776, 43200,
    113235, 171176, 171198, 45538, 164356, 171215, 132355, 171227, 51118, 62417, 47086, 85296,
    171236, 84159, 171263, 51225, 97177, 171278, 171282, 171304, 41334, 98452, 171315, 171342,
    171356, 45628, 171366, 41401, 171388, 171407, 171414, 113666, 171430, 171445, 44381, 171470,
    47210, 124828, 171486, 171490, 171509, 171520, 171550, 171556, 171582, 139637, 171595, 171604,
    171623, 171636, 171648, 171669, 171691, 171702, 41466, 171716, 114021, 67653, 171730, 171753,
    171761, 32207, 171778, 171794, 171809, 171837, 19500, 171855, 171866, 171881, 171892, 171912,
    171932, 171948, 171953, 171969, 44400, 171999, 32481, 172015, 32501, 102525, 172017, 172044,
    172051, 172079, 172084, 41583, 172097, 20432, 172123, 172137, 172159, 172170, 47371, 172188,
    53213, 172206, 37010, 74724, 172210, 172237, 153746, 159652, 172252, 172260, 172274, 153813,
    172294, 172305, 172332, 164873, 153880, 111987, 172348, 172356, 172377, 172393, 172414,
    172417, 172439, 164946, 172461, 172469, 159780, 166117, 172480, 163498, 172496, 41667, 37028,
    172513, 67796, 32765, 32777, 165015, 154322, 7388, 172543, 172547, 172563, 21188, 75479,
    172581, 32812, 172605, 172621, 172635, 172642, 172671, 41750, 172675, 172703, 7600, 172709,
    172732, 51398, 172749, 32961, 172764, 172780, 21820, 172788, 21883, 166567, 172814, 172825,
    172835, 172855, 172872, 172880, 172899, 172915, 41805, 172936, 172955, 172961, 172989, 172992,
    173009, 173037, 58848, 173054, 173071, 58897, 173079, 173103, 154835, 173104, 173134, 173136,
    173153, 89216, 173180, 173196, 53217, 173207, 166166, 108123, 22314, 173225, 173242, 173262,
    173274, 162622, 33353, 51569, 155056, 173295, 173304, 173323, 173334, 173355, 106434, 173369,
    173391, 162654, 173392, 109118, 173411, 173427, 173446, 173470, 173481, 173499, 41858, 173508,
    173532, 89776, 173550, 173555, 173569, 22831, 173584, 155296, 173606, 173625, 41884, 120577,
    173633, 168034, 173654, 173673, 173687, 8392, 90172, 99470, 173702, 173722, 173737, 173751,
    173766, 173783, 173803, 99496, 163509, 8630, 173815, 173826, 173854, 173859, 173880, 173899,
    173911, 173932, 173941, 173960, 173972, 173986, 174007, 174022, 37218, 174042, 165337, 41929,
    174049, 155898, 155905, 161727, 59889, 51728, 174076, 162735, 174082, 156026, 174105, 111001,
    174118, 174131, 114601, 174155, 23660, 174173, 23679, 174180, 51751, 174203, 166222, 168140,
    174211, 174230, 174246, 174261, 23763, 174281, 68055, 174295, 174308, 60213, 53253, 174329,
    174344, 174365, 165421, 24025, 174380, 174393, 174407, 174426, 174445, 24183, 156382, 174450,
    174474, 174482, 174499, 174512, 62776, 108216, 9580, 45708, 156522, 174539, 44522, 114676,
    62805, 174550, 174567, 174581, 174601, 24341, 174620, 174631, 174646, 174671, 174685, 174698,
    174708, 43464, 91690, 165552, 114784, 174720, 100070, 174739, 100088, 161138, 42132, 174754,
    174776, 174796, 174808, 174819, 162831, 174834]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -2, -1) (1, 0,
  1) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [174859, 174865, 174887, 174897, 53310, 24991, 42184, 174922, 42231, 174931, 174946, 174967,
    174978, 52003, 175004, 52040, 175016, 175036, 52054, 92380, 52088, 175043, 175070, 25371,
    52167, 175082, 42372, 33864, 175103, 168233, 175106, 60954, 175132, 42401, 175147, 52215,
    175156, 175182, 25654, 175189, 175212, 175227, 175239, 175255, 169355, 175271, 175290, 175302,
    160489, 162949, 93035, 160520, 61153, 165760, 175327, 163681, 175333, 93144, 175347, 175367,
    175386, 175399, 175414, 175428, 26041, 175445, 135716, 175463, 175476, 175503, 34231, 26212,
    175507, 61403, 165822, 175530, 63054, 175545, 26310, 175559, 175568, 53371, 26354, 93758,
    175584, 175604, 175629, 175647, 147085, 175648, 52513, 175673, 175688, 165838, 175708]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -2, -1) (1,
  0, 1) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -2, -1) (1, 0, 1)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23c0 : List Nat :=
  [49203, 26669, 43576, 10010, 26644, 34331, 9965, 34375, 34357, 109, 27066, 10065, 49510, 27084,
    10182, 66920, 157, 69342, 10224, 34488, 175727, 34635, 26832, 37658, 26804, 10488, 26966,
    27169, 49219, 94447, 34428, 43618, 34918, 107024, 10408, 10477, 45174, 34571, 27294, 69906,
    49247, 34610, 34595, 10449, 10339, 10799, 42716, 107198, 34804, 39197, 175740, 35000, 175746,
    10635, 10831, 10573, 39354, 49265, 175760, 689, 48207, 175784, 11347, 12106, 52592, 27776,
    52775, 49446, 11009, 35968, 104156, 52720, 10387, 104337, 1098, 10948, 34908, 39317, 11753,
    27749, 34866, 606, 39106, 28662, 11926, 175799, 10923, 38080, 45239, 11702, 28414, 105254,
    151051, 11530, 28594, 12264, 28430, 52751, 11675, 136943, 49629, 39624, 49952, 39873, 39476,
    151266, 151296, 40688, 29255, 11128, 49880, 1252, 1489, 28536, 39840, 45288, 1612, 28686,
    35110, 11033, 35156, 49112, 2585, 13641, 13807, 43079, 108361, 160786, 12202, 35899, 35915,
    12156, 150840, 35237, 28176, 35127, 79640, 45387, 150622, 12077, 150664, 27990, 36229, 151248,
    151415, 49744, 39715, 36292, 159117, 14006, 72967, 40048, 175814, 14060, 158560, 12487,
    160955, 52756, 65377, 102190, 15241, 30049, 53126, 175830, 175850, 164386, 15948, 152041,
    39394, 150961, 101627, 45401, 29511, 28794, 112980, 42899, 175861, 28882, 50470, 151316,
    13948, 2840, 14887, 52839, 115035, 50504, 175879, 50073, 151230, 30926, 14926, 164126, 152146,
    158630, 40681, 14954, 175900, 175910, 49821, 12562, 50685, 16530, 83352, 53078, 175925, 50167,
    125272, 15220, 50807, 17955, 40283, 40938, 175950, 15292, 15341, 36545, 50957, 49825, 15400,
    15469, 175964, 55901, 40383, 152637, 131182, 50243, 55281, 50284, 175968, 29122, 36783, 35764,
    175999, 16127, 30602, 5214, 45606, 11681, 29286, 176015, 13591, 163975, 13649, 35511, 176025,
    50023, 163108, 14848, 43051, 176040, 12447, 13972, 30961, 13217, 158604, 14167, 29002, 176050,
    36354, 54966, 53024, 15046, 176068, 176080, 176102, 50659, 45511, 73352, 16571, 17923, 72413,
    35714, 153218, 5361, 176114, 176129, 115087, 40835, 105469, 16697, 40254, 176144, 50841,
    40292, 176172, 4338, 53118, 31271, 15373, 15378, 50972, 4502, 17039, 41141, 163236, 151854,
    4714, 152608, 176182, 151922, 17178, 151948, 47038, 30278, 17262, 15806, 17267, 15842, 15885,
    152858, 51097, 55366, 153500, 51130, 31758, 17493, 16044, 31836, 17549, 17554, 39831, 161035,
    29205, 18149, 152988, 41311, 17626, 50354, 51242, 153630, 20667, 20702, 162414, 176199, 20717,
    176220, 176230, 114278, 164861, 176246, 163294, 176262, 162499, 153917, 163478, 153944,
    176277, 154189, 176302, 176319, 58081, 21069, 41696, 21103, 176322, 37061, 21269, 176348,
    51367, 165054, 21437, 51384, 176352, 176380, 176397, 176405, 21576, 41764, 21641, 51435,
    21892, 33114, 89082, 22078, 22092, 37135, 51485, 176416, 166151, 155028, 51560, 176444, 8281,
    22945, 176462, 176471, 90275, 23102, 23174, 76590, 8655, 176481, 162675, 23462, 163533, 23579,
    176503, 23601, 176516, 176533, 41987, 176549, 165398, 91143, 51773, 176566, 24034, 33698,
    176588, 156485, 24503, 42092, 156647, 53294, 176600, 45063, 51933, 51952, 51993, 25025,
    176623, 25086, 42300, 25138, 42334, 176626, 176647, 176664, 52133, 52155, 52190, 37337, 25526,
    42389, 33919, 52206, 25570, 52235, 52242, 176675, 52293, 176701, 33957, 25706, 52311, 25750,
    176708, 176724, 52327, 25916]
private theorem eq23c0 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -4, -1) (1, 0, 1)
  c23c0 = m23c0 := by decide +kernel
private noncomputable def c23c450 : List Nat :=
  [176745, 52414, 176754, 176783, 176793, 52446, 93354, 26466, 176808]
private theorem eq23c450 : m23c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -4, -1) (1, 0,
  1) c23c450 = m23 := by decide +kernel
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -4, -1) (1, 0, 1)
  (c23c0 ++ c23c450) = m23 := (fastChain eq23c0 eq23c450)
private noncomputable def c24 : List Nat :=
  [45, 53380, 52532, 43544, 52556, 64502, 108719, 10259, 52609, 10105, 112082, 69365, 26943,
    42577, 27019, 509, 100729, 9988, 27323, 176830, 150259, 34439, 10523, 27251, 48527, 163047,
    53498, 79398, 10869, 148656, 10040, 107178, 11877, 1274, 28215, 35230, 11256, 11891, 83796,
    31953, 12293, 12228, 151009, 28573, 176838, 176857, 2692, 158554, 31570, 53191, 17641, 152078,
    16366, 28056, 28074, 150712, 28374, 49601, 43929, 11832, 158418, 28734, 150694, 825, 28019,
    29549, 163096, 2653, 176877, 30868, 28899, 28956, 162068, 13185, 50140, 31072, 12576, 163427,
    152247, 162134, 152310, 107413, 45532, 40880, 16723, 50852, 31295, 30038, 55219, 162296,
    151904, 50239, 15728, 15749, 30455, 16257, 30568, 20635, 43392, 176883, 51509, 176901, 53245,
    156068, 156602, 156735, 25565, 52376, 176921]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [2, 9977, 43544, 34398, 93976, 26695, 69665, 10259, 27251, 104063, 52609, 9988, 509, 38917,
    43663, 34946, 43642, 10040, 42577, 26943, 79013, 10869, 27853, 11877, 1588, 27947, 49423, 825,
    10429, 39528, 11163, 35230, 12320, 11832, 28555, 11085, 28734, 10980, 35302, 45265, 45317,
    39941, 49158, 52955, 44150, 43974, 107846, 12185, 52805, 1575, 12228, 28215, 1420, 49601,
    11499, 39643, 12051, 11096, 11891, 176937, 11796, 39920, 176857, 151135, 13105, 176945, 14336,
    45341, 17916, 40880, 41042, 43191, 31310, 16952, 15515, 55219, 5585, 15728, 15749, 69075,
    176961, 50310, 31953, 44417, 20993, 45646, 45648, 7470, 37087, 21558, 22526, 53245, 176985,
    33610, 33638, 177004]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [2, 9977, 43544, 108719, 69365, 93976, 37537, 106982, 69665, 150259, 100729, 163705, 103080,
    38917, 107178, 107904, 111566, 150379, 26681, 79013, 10900, 39528, 27853, 10429, 43642, 43663,
    107806, 27947, 68529, 49541, 177022, 151287, 177037, 107846, 52805, 11163, 38963, 43691,
    11832, 150762, 28555, 44797, 39920, 39941, 49158, 44150, 82913, 177045, 38281, 41266, 1420,
    151009, 39643, 28734, 35302, 166009, 45317, 43974, 108915, 112699, 50489, 151183, 129175,
    151358, 152238, 177068, 177074, 129186, 3076, 40880, 41042, 31310, 55219, 83688, 83796, 43268,
    69075, 15900, 176961, 16366, 44417, 177097, 45648, 177118, 37087, 177134, 37110, 177140,
    99127, 22526, 177162, 177175, 177195, 177209, 23894, 177221, 33638, 177241, 60506]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [2, 45, 43544, 108719, 52556, 69365, 112082, 26681, 93976, 42577, 52609, 150291, 104087, 150517,
    9988, 27251, 69665, 100729, 48527, 176830, 163705, 107178, 111566, 11877, 27019, 26943, 79398,
    150259, 43703, 157874, 150379, 43642, 43663, 107806, 68529, 163070, 151287, 163744, 107846,
    35230, 151009, 11256, 28573, 81179, 117424, 151900, 83796, 17641, 152078, 31953, 52805, 1575,
    49601, 150985, 37983, 158418, 28734, 150694, 45317, 29549, 67374, 176877, 159036, 177254,
    177271, 28899, 108915, 176945, 82212, 152238, 152247, 162134, 107413, 152384, 40880, 16723,
    117055, 177280, 151904, 152732, 15728, 15749, 85123, 53191, 74032, 84269, 153798, 161072,
    45648, 154590, 154972, 51509, 165241, 177162, 114574, 156068, 156108, 177241]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [2, 26669, 9977, 43544, 38783, 34357, 43558, 10010, 26644, 109, 26639, 93976, 43576, 37537,
    26695, 34331, 38762, 26681, 9965, 106982, 34375, 10224, 34651, 37658, 27084, 43618, 34488,
    34610, 43840, 27294, 34926, 34946, 42939, 69906, 48527, 103080, 10429, 10488, 26832, 26804,
    38917, 27342, 38850, 35810, 34804, 39197, 43773, 1171, 11279, 11844, 107846, 34595, 42863,
    27402, 43884, 27853, 12106, 79244, 43663, 10869, 44102, 177311, 43793, 34738, 34428, 43703,
    39287, 27417, 104337, 175746, 38963, 39840, 1098, 35302, 11926, 38932, 94354, 10603, 44011,
    108361, 27947, 35968, 27548, 10387, 43869, 29255, 12292, 11832, 11499, 44797, 11530, 28598,
    11347, 43642, 52805, 39528, 11163, 12156, 1420, 28176, 79640, 11710, 28414, 28553, 10948, 812,
    11313, 151287, 11009, 11675, 28536, 1612, 43691, 105262, 12077, 29480, 62197, 46309, 45317,
    13641, 39941, 177315, 177342, 43974, 177045, 177356, 39738, 13997, 38281, 40048, 65302, 41266,
    18149, 39200, 150840, 45387, 44072, 136397, 13436, 13512, 13524, 36098, 1919, 46758, 81088,
    177022, 44150, 39715, 13948, 177364, 36292, 159117, 30926, 39749, 73352, 65377, 115087, 3082,
    40880, 55901, 55219, 4803, 96961, 131182, 50243, 40388, 31862, 39831, 55518, 152978, 153630,
    160786, 35899, 39127, 35915, 1489, 39394, 11063, 29286, 39624, 12051, 27990, 39667, 177383,
    45408, 40666, 39920, 116198, 49158, 12447, 2840, 14006, 115035, 50504, 177392, 14926, 44222,
    40092, 40146, 16473, 15046, 176080, 129186, 16528, 16569, 16579, 17923, 175925, 104992, 45532,
    15220, 102190, 15241, 177420, 4338, 15322, 31310, 15341, 166357, 30049, 126004, 84874, 36573,
    55874, 4828, 83688, 40383, 47024, 177437, 29122, 40419, 51097, 41218, 177441, 177457, 36783,
    31744, 176961, 177483, 17549, 123454, 41290, 41311, 30602, 43336, 177501, 177509, 18305,
    177528, 86093, 18490, 177538, 144836, 177561, 177569, 142454, 5722, 56797, 6309, 86831,
    177598, 67666, 177615, 6493, 177628, 177647, 19616, 19706, 20193, 43379, 44417, 176230, 32697,
    177652, 21069, 177097, 37061, 21335, 177134, 41725, 37110, 176405, 21576, 21745, 51435,
    177672, 177687, 177700, 154685, 33114, 37135, 41810, 22188, 22195, 176416, 166151, 177723,
    43445, 41831, 177728, 51560, 22526, 8281, 59361, 177753, 177768, 176462, 48728, 23102, 176503,
    177195, 176516, 176533, 111018, 177787, 41987, 177806, 177812, 9473, 47701, 23949, 53269,
    165398, 33638, 60506, 177833, 24304, 33795, 177847, 24503, 42092]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [34398, 9988, 27025, 34635, 45174, 10259, 26766, 157, 10040, 26943, 27251, 26720, 26784, 69665,
    509, 27776, 39453, 35156, 10858, 12202, 12320, 27365, 11128, 45239, 45288, 28215, 101627,
    11085, 35289, 11796, 36229, 175814, 40956, 164386, 28491, 12185, 1252, 35237, 177856, 11328,
    2324, 2376, 80989, 163975, 112980, 42899, 151296, 13105, 158560, 45511, 40292, 41042, 40343,
    15469, 53126, 163236, 4714, 28626, 4795, 152608, 36672, 31613, 15842, 35764, 43348, 177874,
    44384, 177898, 177907, 36973, 162414, 176220, 20993, 7470, 22078, 22092, 8655, 91143, 177004]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [34398, 34405, 27025, 34635, 10259, 27242, 26882, 10366, 43937, 26720, 64463, 34465, 111566,
    34771, 509, 26784, 94936, 43897, 42798, 42679, 39453, 43679, 37966, 635, 12185, 43908, 12320,
    43959, 177924, 35316, 43737, 27365, 12202, 11128, 43929, 11796, 43013, 2621, 127745, 43987,
    40956, 177936, 39374, 10858, 28491, 35061, 11137, 1252, 44045, 35962, 44061, 35237, 44802,
    177856, 42660, 44116, 2324, 44231, 44241, 40218, 40292, 44307, 41052, 43216, 43239, 28626,
    36672, 15842, 35764, 16127, 16131, 44384, 36973, 43433, 22078, 44489, 44532]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [49203, 78795, 34398, 34405, 34578, 26720, 175727, 34771, 111566, 26784, 109192, 104095, 94936,
    43937, 109992, 107904, 43679, 635, 43897, 43959, 107806, 112128, 35829, 43908, 43013, 127745,
    177965, 112699, 27365, 12185, 11137, 44744, 44061, 150664, 151248, 175814, 110129, 44307,
    41052, 140806, 43216, 43239, 163236, 177936, 177976, 43268, 36672, 177995, 176220, 43433,
    177140, 99127, 44532]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [49203, 78957, 34635, 689, 69665, 175727, 109992, 26784, 111566, 64477, 35156, 109192, 94936,
    163705, 49112, 107904, 107806, 112128, 68529, 11128, 150664, 127745, 112699, 164386, 104095,
    94774, 12202, 45239, 45288, 44061, 35237, 166009, 163975, 151248, 112980, 151296, 108915,
    52839, 151230, 175814, 14060, 164126, 178009, 152238, 40218, 41042, 140806, 163236, 177936,
    35764, 152041, 162414, 178030, 177140, 99127, 168061, 23601, 177209, 44532]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [2, 49203, 9977, 43544, 43558, 34357, 78795, 43576, 26644, 10010, 93976, 37545, 38762, 34375,
    34331, 109182, 27084, 108345, 69665, 37658, 103099, 26681, 451, 175727, 94348, 45785, 34926,
    26800, 109192, 27171, 178033, 103080, 125500, 107176, 111566, 107822, 38850, 53522, 43959,
    107846, 34595, 27402, 39197, 107806, 43884, 107904, 42939, 34428, 80475, 12106, 106994, 10449,
    104351, 70103, 43793, 115896, 10488, 38917, 11009, 107890, 108797, 38932, 150379, 79600,
    94851, 150664, 49112, 64477, 39266, 48527, 94774, 10429, 43663, 112128, 39528, 27947, 109992,
    161532, 28553, 28430, 104095, 43703, 39840, 44061, 44102, 11926, 49541, 107024, 94354, 107834,
    44023, 12292, 11163, 95126, 95011, 104767, 44797, 28598, 46308, 81195, 151248, 151287, 177045,
    112699, 55636, 178052, 104900, 12318, 35829, 35876, 52805, 28536, 46127, 11063, 80369, 79640,
    101627, 1695, 12264, 178070, 178084, 151415, 39941, 127745, 177342, 44150, 39715, 177037,
    178102, 178118, 177356, 177364, 50504, 177392, 44222, 178009, 40092, 178137, 129186, 17923,
    55901, 177936, 83688, 43268, 178154, 123784, 178162, 178188, 178199, 175830, 178221, 164386,
    166419, 85824, 18145, 85508, 178230, 84269, 53949, 11685, 44045, 80639, 29286, 11048, 11710,
    44072, 12167, 105262, 39655, 178253, 81792, 29511, 113001, 49158, 52955, 104875, 55601,
    108915, 13020, 46817, 2840, 82212, 14097, 14127, 97680, 177068, 178268, 107400, 178275, 16569,
    110129, 152348, 163469, 147711, 138789, 65377, 164560, 178288, 40880, 102190, 177420, 41042,
    105012, 126004, 36575, 163236, 111602, 17066, 178314, 178335, 178337, 177976, 96961, 47024,
    159522, 163253, 55268, 69075, 85121, 178352, 178378, 29122, 40419, 175850, 51097, 41226,
    177441, 143628, 178384, 31744, 176961, 31836, 17549, 38529, 41290, 109062, 55518, 104734,
    17654, 178413, 43336, 74176, 178423, 178445, 44417, 176220, 87874, 32697, 166104, 51308,
    128051, 58119, 178454, 178470, 37063, 178482, 177134, 7785, 178506, 166552, 68934, 177140,
    154685, 99127, 41810, 22188, 166151, 109101, 178518, 51552, 89630, 178534, 178558, 89994,
    178566, 178585, 178601, 178623, 102725, 59361, 178631, 168061, 176462, 102742, 60000, 176533,
    178655, 177787, 90917, 41987, 178661, 178681, 91141, 178703, 177221, 33638, 178707, 178721,
    24157, 178736, 177847, 42092]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [26669, 108719, 78957, 9965, 10065, 26639, 34488, 106982, 34610, 53734, 26832, 100729, 34804,
    178761, 34946, 112104, 39200, 175746, 28176, 11347, 166009, 178774, 29255, 12156, 38963, 1420,
    28414, 101637, 13641, 178796, 17480, 178815, 152988, 55561, 108361, 160786, 45239, 80612,
    35968, 39394, 81179, 163975, 178823, 3937, 101363, 178840, 72976, 151230, 175814, 40254,
    15220, 53140, 4803, 50243, 50284, 36783, 31862, 152957, 153630, 177995, 37087, 37110, 176397,
    21745, 51435, 177687, 178856, 178875, 22195, 76590, 177195, 178895, 177806, 165398, 178897,
    166766]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [38783, 26639, 34405, 9965, 26695, 43618, 100755, 34578, 100644, 34488, 26784, 34610, 27103,
    26832, 10869, 69906, 34946, 34804, 43897, 28176, 27548, 175746, 67374, 178796, 178926, 39200,
    108361, 29255, 43908, 12156, 38963, 1420, 11347, 13641, 65302, 16473, 36783, 17480, 178815,
    55561, 79177, 160786, 11137, 44664, 28092, 115871, 39394, 28700, 12051, 163975, 178933,
    178951, 115035, 30924, 175816, 151467, 178970, 178991, 15220, 140806, 43239, 56014, 50243,
    152957, 30602, 177995, 47407, 119520, 43433, 37110, 177687, 178999, 37135, 22195, 179013,
    179033, 76590, 177195, 47680, 177806, 47701, 165398, 179044, 24503, 44532]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [108719, 94253, 26695, 100755, 100644, 68281, 34578, 34488, 100669, 26784, 66351, 179063,
    104323, 34946, 112153, 178761, 11809, 11347, 79842, 128536, 112104, 68466, 53982, 43897,
    28700, 104470, 178796, 72976, 37625, 178926, 39200, 115555, 95465, 43908, 1420, 80208, 178840,
    117500, 55561, 79177, 79116, 64766, 95002, 11137, 44664, 80612, 28092, 38963, 115871, 95560,
    101637, 27954, 38213, 81177, 163975, 97549, 3937, 178951, 96420, 101363, 30924, 175816,
    179072, 116869, 16528, 97755, 179096, 125863, 15220, 43239, 131027, 56014, 97018, 175992,
    179113, 102334, 179126, 150131, 177995, 119025, 179143, 119524, 179167, 37110, 176397, 179181,
    89244, 179196, 179202, 179046, 114769]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [26669, 108719, 78957, 10065, 94253, 66906, 66920, 100644, 78907, 34578, 79136, 179230, 53734,
    100729, 100755, 104323, 100792, 26832, 178761, 179238, 150487, 108750, 79780, 37625, 112104,
    104279, 45239, 101637, 166009, 178774, 3937, 178796, 102334, 152988, 79177, 178926, 29255,
    160786, 80612, 150739, 28092, 38963, 115871, 12331, 107964, 38213, 81177, 163975, 101363,
    115035, 178840, 101808, 72976, 175814, 116869, 161011, 97018, 152957, 29227, 179255, 119520,
    179272, 177687, 178856, 179181, 89244, 120209, 76590, 179290, 165398, 178897, 166766]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [2, 49203, 26669, 43544, 108719, 43576, 10010, 26644, 93976, 37545, 9965, 78957, 191, 66920,
    10065, 69342, 26681, 69665, 37658, 42577, 175727, 79013, 100729, 26800, 48527, 26832, 104087,
    45785, 112104, 49247, 27402, 94332, 37854, 163705, 107806, 175784, 107904, 94348, 111566,
    11009, 43793, 12106, 150487, 69906, 107846, 100809, 150379, 104337, 115896, 49112, 108797,
    43663, 151009, 43703, 158907, 109992, 68529, 27990, 107024, 79398, 35968, 163801, 11033,
    150985, 150762, 150664, 112057, 49543, 43642, 45239, 150859, 12331, 150840, 163818, 39394,
    28414, 39624, 151051, 39873, 101637, 28598, 151287, 151296, 150739, 95220, 11048, 1695, 28430,
    166009, 46308, 45317, 151248, 151415, 179308, 179315, 179333, 82913, 177045, 29255, 160786,
    52805, 11685, 80614, 45288, 28229, 28678, 44072, 105262, 101627, 12268, 150940, 178084, 81179,
    179346, 179363, 179388, 158999, 112980, 44150, 177254, 151135, 108915, 151316, 112699, 177356,
    36292, 161888, 2160, 82212, 117424, 151230, 175814, 65377, 96821, 50167, 177936, 83688,
    151904, 83796, 178378, 179399, 175830, 179411, 178221, 164386, 166419, 166435, 176961, 152988,
    152041, 53191, 178230, 84269, 12292, 35237, 150961, 49629, 43929, 80605, 39655, 163975, 42899,
    179429, 55601, 28892, 179452, 67406, 52839, 101363, 115035, 50506, 151467, 152238, 179469,
    179475, 127568, 16571, 107413, 83352, 176129, 164560, 104992, 102131, 147740, 3102, 179492,
    179511, 50807, 41042, 179526, 179547, 166357, 84830, 163236, 178335, 179565, 55922, 161011,
    179570, 151953, 152732, 179593, 179604, 43268, 69075, 40419, 144306, 51097, 17364, 177441,
    36783, 166460, 110307, 178384, 179625, 117884, 152957, 109062, 104734, 74032, 128953, 178413,
    138870, 164812, 162412, 176199, 161052, 179641, 32681, 153798, 166480, 179661, 163478, 161072,
    179675, 88293, 177652, 32719, 45648, 37061, 165026, 119605, 179685, 21641, 179708, 154564,
    166552, 154590, 179723, 154638, 179743, 177687, 166588, 89082, 166594, 99127, 41810, 22211,
    33158, 154972, 179754, 165241, 155028, 177728, 51560, 120209, 177162, 179765, 155491, 102740,
    176471, 90275, 76590, 156138, 179788, 165398, 91143, 179806, 33638, 106643, 33678, 179822,
    178897, 179837, 177241, 179853, 179865, 179887, 179900, 179912]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [34357, 52548, 34375, 109, 27084, 69365, 34488, 34635, 34571, 45174, 163744, 150291, 34610,
    94447, 150259, 34918, 34804, 34428, 10449, 175760, 53734, 150549, 49219, 27011, 52609, 94151,
    27294, 157874, 79780, 689, 158418, 11347, 35156, 10387, 10408, 34866, 11128, 163871, 175746,
    108361, 12202, 1098, 1612, 37983, 150562, 29511, 29549, 13641, 175861, 39715, 151183, 13105,
    50243, 152078, 152080, 150792, 1422, 150778, 150868, 151245, 35519, 176025, 151074, 177271,
    55636, 2840, 50073, 151204, 164083, 158560, 152247, 16530, 73352, 152384, 115087, 40254,
    15220, 50841, 40283, 73566, 152637, 151900, 17178, 131182, 85123, 175850, 153500, 31758,
    98301, 30393, 39831, 18149, 153630, 20717, 178030, 164840, 164861, 162499, 153944, 154313,
    21269, 41764, 51435, 22078, 166151, 51509, 155093, 155436, 162663, 23174, 114574, 23601,
    156108, 41987, 24034, 165449, 165501]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [9977, 34357, 109182, 34375, 27084, 69365, 38762, 34635, 34488, 34571, 38917, 178033, 34610,
    34804, 10488, 103080, 27169, 94936, 27853, 34428, 52775, 53734, 34926, 10449, 689, 158160,
    10408, 39266, 112128, 175746, 10948, 49219, 109192, 39840, 1098, 35156, 35302, 160875, 177037,
    107834, 94774, 12202, 39528, 27947, 44061, 177022, 13641, 39941, 175861, 39715, 40048, 50243,
    17480, 41266, 108361, 12318, 35876, 80639, 11163, 28536, 1420, 79640, 11710, 44797, 11926,
    29511, 43974, 55636, 2840, 115087, 40880, 40254, 15220, 55901, 55219, 152637, 17178, 151944,
    96961, 131182, 178154, 29122, 175850, 31744, 17549, 85824, 41290, 18149, 178815, 85508, 55561,
    153630, 176230, 43399, 178030, 164861, 176397, 41764, 51435, 154685, 33114, 22188, 22195,
    154921, 166151, 109101, 59222, 8281, 59361, 177195, 23601, 176516, 176533, 41987, 176566,
    177221, 178736, 177847]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [9977, 78795, 34357, 27084, 109182, 38762, 103099, 178926, 108345, 34806, 103080, 79780, 10488,
    100792, 104323, 27171, 179238, 125670, 38932, 70103, 94573, 114895, 53734, 38917, 34595,
    10449, 179932, 158160, 160875, 78907, 39266, 34918, 64477, 109192, 104279, 112128, 94774,
    108758, 150778, 104767, 64711, 94354, 107834, 12318, 44023, 39528, 39840, 44061, 80369,
    112574, 163901, 127745, 178102, 102334, 150792, 35876, 44045, 80639, 95126, 79640, 11710,
    11926, 39941, 151082, 177271, 55636, 177364, 2840, 104900, 178268, 177976, 47024, 178154,
    175850, 97016, 179948, 31744, 98301, 16126, 85824, 41290, 18145, 85508, 179967, 179972,
    178454, 179255, 45679, 21617, 154685, 51509, 109101, 59361, 178631, 179989, 176533, 41987,
    166766]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [9977, 52548, 45727, 100713, 69365, 150242, 34635, 34488, 108345, 34571, 150259, 94447, 78907,
    114832, 79780, 53734, 150549, 34806, 27011, 94151, 163744, 107834, 114895, 163715, 52609,
    157874, 150778, 179238, 163733, 160875, 150291, 104279, 129525, 108758, 1612, 163871, 27294,
    109192, 112128, 12202, 108874, 150562, 164060, 151183, 180011, 159599, 44023, 150792, 35876,
    96102, 150868, 163901, 37983, 151245, 114966, 35519, 151082, 2840, 101358, 82144, 107202,
    180016, 50073, 166287, 97589, 44705, 115087, 50841, 164591, 166379, 151900, 151944, 131182,
    85123, 179948, 153500, 180032, 98301, 30393, 153533, 16126, 179967, 152078, 153599, 178030,
    164861, 179255, 180055, 21269, 45679, 166530, 180079, 180093, 51509, 109101, 8279, 155438,
    156108, 180107, 161127, 166664, 180118, 180139, 180150, 166766]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [108719, 53380, 100616, 26646, 34506, 180163, 42622, 43840, 108345, 69665, 27152, 78957, 66920,
    10178, 78907, 104180, 34784, 38837, 52575, 106994, 108750, 178926, 532, 175723, 26800, 63592,
    100729, 38911, 94332, 94348, 44578, 100792, 46046, 49247, 107875, 42753, 42633, 100836,
    104065, 69947, 104095, 45352, 112104, 107834, 107176, 34940, 79013, 180185, 45729, 100809,
    49325, 38946, 38878, 179230, 94573, 79256, 35810, 112128, 136267, 79336, 45749, 10583, 104337,
    112153, 94851, 150328, 148656, 43737, 114854, 180197, 114957, 10846, 104279, 180216, 79780,
    94774, 27402, 150379, 11048, 112290, 112372, 94958, 112529, 180225, 43819, 52821, 104470,
    180247, 166794, 104146, 104170, 108825, 44023, 35846, 112574, 49587, 28443, 163705, 180260,
    180279, 114895, 49674, 107084, 79869, 180297, 180308, 79764, 35198, 39540, 124937, 11279,
    11283, 112189, 114912, 107120, 11308, 115896, 115638, 30694, 49898, 12331, 107977, 1637,
    109447, 114874, 39528, 80369, 52901, 112242, 108797, 160875, 42596, 44045, 12155, 39140, 1695,
    163733, 49543, 45220, 11685, 97327, 95126, 109992, 70777, 12255, 80612, 35989, 104767, 80458,
    49982, 39655, 101637, 35863, 112507, 70795, 49904, 101556, 124601, 28598, 49719, 49954, 39127,
    40535, 35237, 101627, 39567, 104096, 53957, 101542, 35941, 150961, 1517, 180325, 38991,
    123292, 180349, 116154, 151252, 180362, 180373, 151360, 112361, 161913, 12462, 105262, 136632,
    105281, 180388, 170107, 149113, 35467, 180411, 112921, 170670, 180421, 104645, 101269, 112965,
    112349, 180438, 180458, 180478, 180487, 101165, 104837, 115000, 71663, 101316, 44150, 28882,
    178102, 49767, 82945, 65007, 2160, 17767, 178840, 82212, 112454, 82284, 180499, 104583, 68568,
    81012, 180523, 180535, 112605, 112637, 169836, 81074, 180553, 180566, 180585, 13568, 108897,
    104830, 46308, 81177, 81193, 112982, 169889, 49158, 52955, 180592, 39952, 151135, 112699,
    40038, 29694, 166312, 115035, 180614, 48294, 101808, 82230, 158604, 40714, 50114, 169949,
    164197, 36354, 67470, 54945, 180630, 180643, 117596, 153178, 170280, 180668, 31271, 180684,
    179526, 180696, 180707, 180734, 30093, 180737, 177936, 178335, 83664, 41159, 41190, 178154,
    41266, 85407, 46682, 98336, 40506, 85865, 105199, 153556, 85508, 179967, 180756, 180779,
    29344, 180795, 140605, 101667, 101710, 104808, 180802, 45317, 163975, 71289, 108915, 82908,
    82913, 101805, 113066, 167083, 167292, 180818, 81424, 105334, 101840, 169754, 137000, 116009,
    39765, 170730, 164222, 46861, 80883, 96635, 167368, 108987, 81578, 180834, 152238, 170745,
    116805, 83072, 123700, 180852, 180866, 178268, 44705, 35700, 14447, 180893, 115053, 115060,
    180899, 112743, 16555, 170307, 180912, 152348, 180931, 102076, 180959, 104992, 180964, 102131,
    72443, 180981, 83492, 127486, 113204, 115104, 30098, 83593, 180993, 181019, 50990, 74550,
    149248, 181038, 51011, 170927, 159409, 181040, 181064, 163236, 113368, 178306, 46504, 40366,
    105118, 181073, 107527, 83688, 51071, 152643, 152679, 105753, 166057, 3429, 181100, 179593,
    162018, 181118, 181128, 46580, 181149, 41218, 96061, 41238, 117870, 181153, 84026, 64400,
    113510, 109062, 105216, 104734, 152975, 181169, 113527, 143674, 97179, 181186, 181204, 181223,
    50392, 178230, 50402, 168961, 116621, 181236, 170137, 151435, 177364, 101363, 181254, 72054,
    40760, 181273, 169791, 50572, 181289, 181306, 13336, 130222, 108995, 97680, 181326, 181343,
    181346, 101953, 97755, 107400, 181375, 153204, 105443, 118044, 50778, 44268, 181390]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [181406, 179492, 40923, 181414, 166848, 181430, 39804, 181450, 40960, 73566, 97990, 162228,
    170352, 105526, 147769, 179547, 30033, 84830, 4495, 181458, 181486, 105656, 84922, 159424,
    181502, 105710, 46541, 140870, 168667, 162312, 152622, 167572, 51074, 181511, 31570, 166402,
    152793, 115153, 113418, 181531, 46636, 181549, 51097, 97018, 51118, 152886, 181557, 181583,
    35765, 153479, 109044, 171079, 166460, 51143, 123854, 181597, 125439, 113483, 181603, 181616,
    102334, 131373, 31893, 152041, 74032, 158875, 181641, 56246, 112851, 84269, 164812, 74176,
    80991, 110053, 31002, 101881, 31017, 181653, 181678, 65377, 50722, 16697, 109011, 164591,
    164633, 67501, 130944, 181695, 164645, 151904, 50262, 113455, 181706, 144306, 181717, 17441,
    123824, 110335, 16126, 181742, 30536, 113544, 181754, 181773, 181782, 181796, 85943, 181813,
    181839, 181846, 181862, 181882, 181895, 181912, 181924, 181947, 171428, 181952, 118224,
    181969, 171470, 181993, 18490, 86266, 113766, 182015, 182018, 182040, 182059, 98665, 105845,
    182078, 118475, 182093, 182099, 113846, 182122, 105888, 182134, 182155, 182162, 105974,
    182179, 106009, 113906, 182195, 113943, 182221, 182233, 182253, 113961, 113993, 19197, 106117,
    182259, 32153, 182274, 32183, 182289, 182313, 182323, 182338, 182366, 182377, 171837, 182384,
    87086, 115247, 182406, 182426, 182432, 182451, 182470, 182485, 182503, 182518, 182539, 182546,
    19865, 145877, 182564, 87256, 182581, 182598, 182622, 87463, 182632, 124127, 182651, 182671,
    87525, 98870, 32458, 182674, 182689, 87539, 115258, 182710, 182725, 182748, 20367, 182753,
    182777, 172061, 182799, 182808, 114256, 134060, 182830, 172145, 87773, 172188, 182837, 87790,
    162394, 182850, 51288, 182872, 47384, 176199, 153725, 182895, 153730, 182906, 114278, 182916,
    87858, 162471, 182935, 128022, 182950, 182968, 182981, 164873, 153956, 183005, 183015, 102611,
    164902, 172419, 179675, 183027, 183051, 183069, 114305, 183086, 119376, 183099, 183104,
    106280, 183120, 183150, 163496, 179255, 183158, 32719, 183175, 183195, 183208, 183222, 21101,
    75433, 32777, 183238, 183258, 172543, 172547, 75479, 183270, 183284, 183306, 183318, 172617,
    183330, 106323, 183354, 154424, 183367, 183391, 183394, 183410, 45679, 154465, 21617, 183429,
    172749, 180079, 88862, 183440, 183458, 183473, 183489, 183512, 154535, 183523, 58672, 183536,
    106365, 183560, 183575, 179272, 115300, 119732, 183589, 89080, 183613, 183628, 166604, 154729,
    183638, 165128, 183651, 183675, 183683, 89158, 183711, 183723, 183740, 183751, 183766, 124212,
    51509, 75741, 44489, 109101, 177723, 108123, 179754, 124249, 183778, 183793, 89524, 183812,
    183832, 183847, 178518, 183869, 183873, 51569, 183893, 107641, 22507, 183916, 183931, 183950,
    183965, 114455, 76129, 183972, 106471, 178558, 183986, 184013, 155229, 99312, 173532, 178566,
    178585, 184018, 184047, 184056, 90026, 184070, 90077, 184085, 102725, 106562, 184097, 184118,
    184131, 99484, 99496, 184144, 128277, 184164, 99533, 184178, 8630, 90373, 76605, 173826,
    173854, 184206, 184211, 184234, 173884, 184252, 184269, 49026, 173960, 155657, 173984, 184287,
    184296, 155717, 184312, 184326, 165339, 155857, 184341, 184356, 184372, 184387, 184412,
    115340, 174173, 111018, 184429, 184437, 184451, 184469, 9221, 184492, 184499, 178655, 102835,
    184516, 184531, 184557, 184560, 184583, 184602, 184617, 184626, 106636, 184642, 184657,
    184684, 184689, 184704, 184720, 184748, 121296, 184758, 156318, 121345, 184783, 184798,
    184813, 179837, 184831, 156336, 178721, 24113, 184833, 184850, 91403, 166711, 44522, 115344]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -2, -1) (1, 0,
  1) c43c450 = m43c450 := by decide +kernel
private noncomputable def c43c900 : List Nat :=
  [179046, 184875, 184895, 179887, 184907, 184920, 99976, 42067, 156602, 179912, 184942, 184959,
    184970, 184985, 184999, 166766, 114784, 185009, 185032, 160163, 51844, 128372, 185045, 185059,
    185072, 100126, 174796, 185091, 185104, 185125, 185147, 185160, 185182, 92141, 185199, 156965,
    185201, 185231, 185236, 185258, 139748, 185269, 185285, 185302, 185319, 106747, 185338,
    185348, 185361, 33957, 185378, 106775, 185401, 185423, 185427, 165687, 109165, 185453, 185471,
    185486, 160455, 185501, 106840, 185507, 63581, 185535, 111195, 157364, 108252, 175327, 52371,
    175335, 185545, 185565, 37452, 185568, 185598, 108257, 100532, 185614, 100544, 185629, 185632,
    185648, 175662, 185675, 157560, 185690, 185701, 93841, 185712, 106958, 160669, 175698, 157726]
private theorem eq43c900 : m43c450 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -2, -1) (1,
  0, 1) c43c900 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -2, -1) (1, 0, 1)
  ((c43c0 ++ c43c450) ++ c43c900) = m43 := (fastChain (fastChain eq43c0 eq43c450) eq43c900)
private noncomputable def c44 : List Nat :=
  [49203, 2, 93948, 9977, 45166, 37545, 78795, 93925, 26681, 43576, 52556, 10204, 69342, 45193,
    78832, 191, 93976, 160, 103099, 107024, 169422, 10308, 34536, 94049, 111566, 94065, 109192,
    38886, 49257, 34558, 45371, 27197, 103279, 158056, 43663, 43793, 185737, 48527, 27213, 79600,
    80475, 179238, 107904, 43703, 435, 34680, 39296, 163354, 45260, 54009, 112057, 107806, 185744,
    107846, 150778, 46697, 128736, 95063, 42577, 10727, 150840, 101569, 79624, 151051, 163768,
    49112, 40566, 166009, 10683, 108758, 10938, 163818, 104435, 163801, 150859, 150762, 11424,
    95511, 36020, 104617, 95439, 164097, 164150, 160786, 28229, 43753, 95407, 71022, 150664,
    178084, 14752, 185773, 185778, 169633, 178118, 109685, 108836, 151204, 12279, 80084, 35876,
    150739, 96102, 95220, 108809, 43929, 95639, 80605, 163901, 40559, 36042, 178253, 50010,
    185797, 45458, 185809, 71201, 49173, 177271, 55601, 163871, 13893, 185826, 185853, 185859,
    12970, 177045, 151334, 50517, 164462, 163943, 35623, 15001, 164513, 171137, 15141, 43200,
    112822, 30116, 178162, 179399, 180011, 175830, 185874, 164386, 166419, 179948, 180032, 152957,
    115174, 164424, 16348, 166071, 35829, 101060, 44072, 162032, 112316, 49942, 12268, 185901,
    35490, 114966, 113003, 52938, 127759, 151082, 163382, 107202, 117424, 44205, 185908, 185932,
    164510, 185938, 117539, 179475, 153136, 129186, 107413, 164552, 163469, 185957, 170007,
    170826, 105459, 16719, 185972, 166037, 140813, 36482, 185985, 186000, 40321, 15305, 164294,
    4502, 161973, 72623, 186028, 161999, 179570, 67297, 43268, 85098, 85141, 178352, 132355,
    56104, 105138, 102302, 186033, 47106, 171101, 56189, 186056, 39823, 45591, 152988, 68792,
    5089, 152109, 186076, 150135, 162491, 179661, 186084, 21106, 186102, 37061, 165026, 7455,
    186127, 21974, 177687, 99127, 99151, 186143, 41810, 186144, 173196, 166136, 154972, 186168,
    173262, 186189, 173369, 186196, 89816, 155293, 186222, 167983, 186234, 168031, 186245, 178601,
    99470, 186261, 22996, 155491, 102740, 109137, 59540, 165319, 169025, 174042, 174118, 186285,
    156093, 176984, 161127, 99720, 179788, 186289, 166653, 165398, 33638, 165411, 24027, 106643,
    91298, 99831, 174539, 179853, 186312, 186325, 166721, 186347, 114777, 60736]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -4, -1) (1, 0, 1)
  c44 = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [43544, 9957, 109182, 34488, 26916, 150259, 100778, 100713, 44728, 100746, 150242, 27294, 10154,
    52609, 11221, 115703, 166228, 100855, 94194, 26966, 160753, 43723, 52654, 150562, 114832,
    150291, 158907, 150580, 150682, 150487, 157874, 39222, 69444, 45239, 70973, 151230, 94447,
    45785, 49345, 80555, 45387, 163715, 151245, 186366, 178378, 153614, 29255, 150809, 52805,
    53830, 150997, 103390, 150940, 42899, 13649, 71641, 35519, 186369, 112664, 30868, 186398,
    164060, 101358, 52839, 151467, 160973, 186409, 16530, 143279, 186426, 53118, 171198, 113352,
    108320, 178221, 176961, 164749, 186444, 97112, 31836, 84159, 153022, 152078, 153599, 186458,
    164829, 153798, 186479, 186489, 165223, 186506, 173295, 186519, 155107, 109118, 173550,
    186540, 173766, 186550, 90356, 166636, 186575, 45708, 114676, 77350]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -8, -1) (1, 0, 1)
  c45 = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [43544, 10010, 100644, 94253, 45727, 34331, 37658, 169407, 44728, 100855, 37625, 11221, 34665,
    79177, 94354, 39266, 64711, 150487, 38917, 27516, 694, 115703, 52654, 38932, 34946, 79136,
    186589, 150682, 150401, 10154, 104323, 66343, 125500, 45785, 49345, 27719, 39222, 45239,
    158907, 39870, 125670, 27171, 43723, 104737, 49865, 53830, 80639, 107964, 12016, 49999,
    150940, 67392, 169735, 36831, 12318, 35420, 150809, 52805, 28103, 11065, 35135, 43959, 170709,
    38213, 39941, 71641, 104900, 175814, 151467, 178137, 163195, 110129, 170509, 30313, 186603,
    178221, 98273, 31836, 85824, 29227, 18145, 84159, 17701, 153022, 186612, 179972, 106242,
    178454, 119520, 173295, 109118, 89776, 178631, 173766, 179989, 186636, 45708, 114676]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -8, -3) (1, 0, 1)
  c46 = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [43544, 100644, 45727, 43558, 94253, 26916, 34331, 100778, 100713, 100746, 38932, 186640, 34611,
    100853, 79177, 37625, 94352, 27913, 94876, 100669, 49446, 115703, 66351, 79136, 70096, 150401,
    79097, 104323, 49345, 186659, 79541, 112082, 45785, 104737, 70507, 150682, 101029, 101111,
    178796, 43723, 27719, 95002, 49865, 80555, 107964, 104849, 82008, 186687, 186692, 104900,
    104706, 112754, 85385, 105811, 79690, 95465, 12318, 52805, 44744, 80639, 70845, 11065, 35135,
    28700, 43959, 38213, 71641, 96422, 107943, 116834, 117500, 84507, 186716, 186409, 29920,
    163195, 143279, 53118, 105617, 105055, 83605, 186603, 31667, 98273, 85828, 186734, 29227,
    18145, 85436, 17701, 186751, 117352, 186757, 186612, 87824, 186778, 106242, 119520, 186791,
    186804, 186817, 186838, 179196, 106517, 114490, 162743, 107702, 166636, 186575, 186636, 99771,
    186856, 91341, 91362, 45708, 186870, 121639, 77352]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -8, -3) (1, 0, 1)
  c47 = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [100644, 9957, 43558, 69660, 94253, 26916, 100713, 100778, 100746, 108727, 160753, 157874,
    34611, 27294, 150242, 66343, 100853, 100669, 79136, 186881, 115703, 166228, 112082, 94194,
    114832, 26966, 150291, 94447, 11221, 70096, 158131, 79842, 101029, 79074, 79097, 100915,
    79721, 151230, 186659, 80555, 44744, 70973, 70507, 103390, 163715, 81264, 186366, 96396,
    82008, 96422, 186692, 104706, 112754, 153599, 165889, 150809, 158907, 70847, 150997, 38213,
    71641, 179333, 112664, 186897, 151106, 164060, 101358, 186920, 175814, 151459, 160973, 84507,
    186716, 16530, 143279, 166337, 53118, 105055, 83605, 4639, 51034, 113352, 186934, 4889, 85123,
    186603, 98287, 164749, 97112, 31836, 85828, 30454, 186751, 87824, 164829, 106242, 186477,
    178470, 88519, 51391, 89139, 186952, 186972, 106517, 114490, 186984, 90356, 187001, 187010,
    90812, 166636, 165369, 186575, 91199, 186870, 114676, 187028]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -8, -1) (1, 0, 1)
  c48 = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [49203, 2, 43544, 9977, 34375, 100644, 10010, 37545, 93925, 78795, 26681, 43576, 34331, 43558,
    38762, 45727, 94253, 44728, 160, 103099, 37658, 93976, 38850, 169422, 27213, 109192, 66351,
    94049, 45785, 94354, 186640, 64477, 37625, 42841, 48527, 43679, 451, 115555, 11926, 43703,
    34946, 27421, 43663, 104252, 45371, 43793, 45770, 100669, 80475, 12106, 42547, 79136, 39310,
    694, 54009, 107904, 79177, 38932, 79600, 45260, 43827, 38917, 27794, 163354, 11009, 166009,
    112057, 125500, 104323, 111566, 27719, 79116, 49345, 107806, 95002, 49865, 46697, 95407,
    95560, 187053, 107846, 38894, 104737, 107964, 12167, 43959, 40564, 42577, 27171, 43723, 79690,
    35829, 53830, 28103, 28700, 95511, 39870, 27954, 50010, 38213, 178084, 39941, 187061, 169633,
    109685, 12986, 164150, 95465, 64766, 35876, 52805, 12292, 80639, 11065, 79638, 12016, 80601,
    71022, 36042, 178253, 170709, 151415, 113001, 107999, 187080, 44141, 187089, 178118, 177045,
    178951, 67392, 104900, 178796, 169735, 104706, 35623, 187119, 15001, 164513, 117500, 163195,
    107413, 177976, 68754, 69075, 179399, 187133, 187142, 62409, 179411, 164386, 166419, 179948,
    85824, 18145, 17701, 16348, 166071, 12318, 35420, 80084, 28092, 43929, 35135, 96135, 43753,
    49942, 40559, 44102, 54816, 81149, 45458, 71641, 81952, 54142, 13893, 96422, 177356, 13953,
    115018, 112071, 50504, 117424, 40074, 164510, 179072, 170235, 178137, 29920, 116869, 129186,
    16528, 187156, 178275, 110129, 105459, 40229, 65141, 84731, 102190, 166037, 48563, 187169,
    185985, 43200, 137342, 149956, 105617, 187197, 36575, 187213, 31505, 170509, 162333, 152732,
    47024, 85096, 159522, 43289, 178352, 105771, 56104, 186603, 105138, 31667, 180011, 177441,
    131261, 186033, 98273, 180032, 98301, 39823, 45591, 29227, 117295, 30496, 85436, 85479,
    179126, 5217, 107577, 186076, 186612, 119025, 172206, 187226, 106242, 20948, 178454, 187244,
    119520, 37028, 179167, 37063, 172703, 187262, 166552, 21947, 172855, 172872, 21972, 154670,
    187272, 177700, 187282, 186804, 99127, 173136, 89244, 186817, 106429, 186838, 187311, 76248,
    129063, 178601, 155403, 162663, 178631, 41910, 102742, 187315, 108192, 187340, 187357, 23779,
    114637, 68034, 187369, 99752, 187381, 33638, 186636, 106643, 91341, 45708, 186870, 174631,
    187399, 24495, 114769]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -4, -3) (1, 0, 1)
  c49 = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [93948, 45166, 10204, 78832, 27084, 127371, 45193, 34357, 10154, 100755, 10449, 169455, 115703,
    34536, 39266, 34578, 34665, 94065, 187416, 179238, 150487, 45215, 11221, 103080, 49257, 39222,
    108758, 36020, 150664, 177037, 187431, 72976, 36831, 152957, 169407, 10488, 53949, 68466,
    53982, 12277, 160786, 150739, 96102, 10938, 44061, 35490, 52938, 177271, 3937, 164025, 36257,
    12968, 163382, 55636, 185938, 55268, 30315, 41290, 152988, 7455, 177687, 187451, 186144,
    173295, 59361, 173766, 187468, 187481, 165398, 174329, 24157, 60736]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -8, -5) (1, 0, 1)
  c50 = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [45166, 27084, 93958, 34578, 34357, 100755, 128536, 100713, 34428, 64033, 34926, 187494, 39266,
    34595, 49368, 187416, 80208, 11347, 79842, 49257, 68281, 44664, 38963, 115871, 44797, 39415,
    3937, 177037, 169407, 103080, 53522, 104289, 35061, 28536, 70845, 11809, 164025, 55901,
    117352, 10488, 10429, 53949, 68466, 53982, 12277, 43897, 79696, 46127, 27947, 95011, 28553,
    36020, 178070, 29509, 35490, 97549, 177273, 12968, 163382, 55636, 72976, 30924, 143170,
    117583, 107446, 65222, 83605, 178337, 31626, 187513, 55268, 85121, 30315, 187529, 187544,
    36831, 138866, 178423, 187555, 176397, 173207, 51552, 179196, 102711, 59365, 176462, 60000,
    187578, 187590, 187468, 24157]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -8, -7) (1, 0, 1)
  c51 = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [34398, 94, 48212, 52556, 93958, 107779, 100755, 34578, 34357, 100713, 64033, 34611, 286, 94065,
    79508, 435, 34595, 100853, 44664, 95185, 94685, 186659, 177037, 127807, 169407, 104289, 80493,
    68466, 35061, 44744, 96102, 70845, 79842, 126055, 82008, 84984, 102302, 85385, 186734, 117352,
    10488, 53949, 53982, 43897, 79696, 150739, 104435, 80434, 44797, 178070, 52938, 151082, 97549,
    177273, 163382, 187604, 117583, 112754, 107446, 147735, 83605, 187627, 153374, 152988, 97275,
    110609, 186778, 187647, 7455, 154548, 187656, 177687, 110772, 173205, 22582, 108133, 102711,
    59361, 107672, 187578, 111038, 187670, 165398, 102862, 91362]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -8, -7) (1, 0, 1)
  c52 = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [93948, 45166, 10204, 52556, 78832, 94, 100713, 42535, 34611, 115703, 94065, 34536, 187416,
    100853, 34595, 49257, 186659, 104289, 95185, 150664, 79842, 187431, 80493, 68466, 96102,
    70845, 36020, 95439, 177037, 82008, 85385, 152957, 186734, 117352, 12277, 108758, 44744,
    150739, 104435, 101569, 35490, 177271, 3937, 163871, 164025, 12970, 163382, 187686, 72976,
    73186, 17885, 112754, 50853, 105055, 83605, 102302, 152988, 98375, 186751, 187710, 186778,
    187647, 7455, 177687, 186144, 173295, 179196, 102711, 89872, 114490, 102782, 187578, 187722,
    187481, 165398, 91362]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -8, -5) (1, 0, 1)
  c53 = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [49203, 93948, 43544, 9977, 34398, 100644, 34375, 78795, 93925, 69660, 94, 26681, 37545, 43568,
    93958, 38762, 34331, 93976, 52556, 42535, 43558, 78929, 37642, 103099, 94253, 107779, 100713,
    34611, 10081, 94447, 66351, 34595, 45770, 435, 111566, 37625, 79116, 79177, 94065, 94053,
    38932, 94527, 451, 104252, 100853, 101523, 107868, 70578, 80293, 52926, 43703, 34946, 27421,
    45371, 107198, 80475, 94876, 79508, 107806, 10573, 12167, 107904, 187742, 38803, 100669,
    107846, 186659, 39296, 43880, 104358, 68466, 104737, 70507, 43959, 101111, 38917, 27171,
    11242, 37690, 95002, 44744, 101569, 94685, 79074, 34732, 35829, 96102, 80233, 79946, 79963,
    28700, 95511, 79842, 10683, 79690, 80493, 49865, 35876, 95185, 70845, 11065, 35135, 95560,
    79541, 95439, 79872, 70253, 164150, 79600, 95465, 80106, 70973, 46250, 80428, 40559, 178253,
    178084, 81868, 103608, 104667, 104849, 126055, 82008, 109684, 108836, 187746, 104900, 107943,
    187119, 123652, 96649, 85828, 105811, 104289, 163801, 43929, 108874, 148972, 170709, 81821,
    163996, 49173, 97551, 104676, 186687, 104706, 35623, 82345, 82429, 48979, 82437, 13361, 54967,
    71502, 73186, 116834, 117500, 29920, 112754, 104981, 143279, 53118, 43200, 72555, 105617,
    4889, 152947, 30454, 117295, 98375, 186751, 28480, 35898, 35914, 35926, 150739, 104435, 79638,
    96135, 104617, 80434, 95063, 80814, 113001, 52938, 81879, 71641, 107999, 44141, 82879, 187089,
    54359, 104881, 112071, 40098, 108961, 187766, 105355, 104958, 15001, 73181, 187788, 110129,
    83323, 83340, 97855, 73443, 185972, 96896, 65141, 117683, 102188, 16827, 40321, 187796, 46493,
    83605, 187197, 36575, 83640, 84984, 105123, 162001, 83703, 68754, 85096, 85106, 69075, 85121,
    178352, 105763, 187808, 56104, 105138, 31667, 102302, 98273, 180032, 187834, 29227, 85436,
    62015, 105838, 107577, 97275, 186757, 47371, 186612, 187846, 186778, 187226, 74848, 187861,
    106242, 187647, 187881, 187896, 119520, 88431, 179167, 111769, 177687, 115316, 110772, 88988,
    99127, 89297, 187912, 120123, 99266, 22582, 106429, 186838, 89673, 187924, 106508, 187311,
    102711, 89872, 187945, 114490, 187960, 90188, 186261, 102740, 90598, 108192, 107682, 162743,
    99752, 178661, 165398, 102862, 186636, 99771, 106643, 187969, 91341, 91362, 107716, 156522,
    186870, 106662, 166721, 77352, 91663, 114777, 165599, 24670, 77604, 187998, 128403, 188013,
    77740, 91979, 92033, 188030, 134805, 188040, 188048, 188067, 134951, 78427, 122396, 162908,
    188084, 92992, 93035, 25916, 188105, 93712]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -4, -3) (1, 0, 1)
  c54 = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [2, 10204, 100778, 70096, 160, 169422, 46697, 64033, 48527, 125500, 101029, 45785, 27913, 43793,
    158056, 112057, 49345, 43663, 128736, 79721, 166009, 50010, 67392, 166419, 38894, 27719,
    108758, 80555, 101060, 108809, 107964, 150664, 45458, 114966, 168911, 187080, 81997, 177271,
    163871, 169633, 163382, 50517, 164097, 164513, 147735, 105459, 166037, 105035, 161999, 30341,
    164424, 188120, 87824, 187244, 108133, 186287, 186575, 187381, 33638]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, -8, -5) (1, 0, 1)
  c55 = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [2, 10010, 38783, 48212, 100755, 93985, 169422, 66322, 48527, 64033, 45785, 38894, 27913, 64880,
    46697, 43793, 107822, 70122, 44664, 11926, 49345, 43663, 35061, 12292, 50010, 40004, 67392,
    188140, 94500, 108361, 79696, 80584, 107964, 166009, 177271, 169633, 164513, 178137, 107413,
    102049, 107425, 107446, 147735, 105469, 166037, 108050, 47024, 108133, 107672, 187578, 187357,
    187381, 33638]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, -8, -7) (1, 0, 1)
  c56 = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [38783, 48212, 94208, 100778, 78962, 94411, 64643, 79055, 64880, 93985, 125486, 10240, 48527,
    66322, 69980, 64033, 27913, 44664, 107151, 64678, 104508, 107822, 70122, 103375, 35061, 80584,
    10929, 188149, 11926, 101189, 94500, 52680, 80555, 79721, 44072, 80197, 40004, 71836, 67392,
    107922, 164513, 105693, 79531, 52751, 70677, 35420, 43908, 79696, 1498, 101060, 101595,
    107964, 48947, 107045, 188161, 108021, 72037, 95587, 102049, 107425, 107446, 105469, 105035,
    108050, 105061, 108070, 108080, 83907, 30341, 84158, 67602, 108133, 107672, 102828, 91199,
    108216, 108225]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, -8, -7) (1, 0, 1)
  c57 = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [38783, 78773, 100778, 94208, 108727, 78962, 94031, 78825, 69692, 94126, 94386, 93985, 64033,
    160, 69980, 94833, 101029, 104508, 79531, 80555, 10929, 94500, 108758, 79721, 108809, 95238,
    79660, 36042, 80197, 53816, 177271, 101764, 105693, 166419, 70677, 1498, 80584, 101060,
    188161, 11633, 81264, 186897, 163382, 50517, 107202, 164097, 13180, 72025, 72037, 95587,
    73226, 159201, 97772, 102049, 65398, 105459, 83468, 55831, 73547, 166037, 105061, 109030,
    83907, 30341, 75502, 21974, 188189, 59440, 76543, 186287, 102828, 187357, 91165, 91199,
    188203, 176691, 107733, 108225, 157602]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, -8, -5) (1, 0, 1)
  c58 = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c59c0 : List Nat :=
  [2, 93948, 37545, 78795, 93925, 38762, 52556, 43558, 100644, 69660, 94235, 78832, 112231, 94253,
    52695, 45193, 69692, 191, 78929, 100713, 169422, 100778, 94065, 103099, 94053, 79177, 94151,
    94352, 112082, 27294, 100669, 107779, 66343, 42577, 79097, 79164, 108727, 100746, 94447, 435,
    34558, 34611, 34946, 79136, 44626, 79358, 42863, 669, 100969, 104252, 100853, 188221, 79290,
    79374, 79244, 186659, 104379, 112112, 111310, 70096, 186881, 114817, 80475, 79842, 185737,
    94833, 79600, 52775, 49446, 101569, 114897, 39053, 79074, 39296, 70507, 79541, 94788, 80120,
    104388, 100941, 104195, 70031, 100915, 95623, 188230, 43959, 79482, 108758, 103505, 35127,
    95407, 80601, 150762, 79963, 95507, 40551, 95439, 39374, 136334, 80106, 112316, 11424, 104617,
    42865, 104485, 30737, 167043, 164097, 95465, 104737, 28480, 70677, 112521, 79721, 96102,
    70973, 108809, 79624, 101015, 95647, 101029, 112057, 107302, 71800, 82008, 82318, 80493,
    35898, 35914, 80555, 44744, 150739, 95185, 163801, 101060, 11065, 108874, 11702, 80428,
    163791, 95063, 166009, 80710, 114933, 188250, 163996, 81879, 49173, 104849, 3926, 186897,
    81997, 177271, 169633, 178118, 101764, 104706, 112465, 96896, 55831, 43200, 36575, 83640,
    186603, 179399, 83949, 166419, 164424, 104435, 162032, 36042, 108888, 105320, 82811, 188263,
    188275, 188295, 188317, 112428, 80739, 81821, 185797, 114966, 113001, 52938, 2630, 71641,
    188326, 112664, 168911, 82879, 97551, 163871, 95755, 96422, 186692, 50517, 107202, 113079,
    44195, 104958, 117500, 186716, 116880, 17885, 112754, 143279, 113164, 83340, 102080, 83373,
    188351, 83433, 112480, 188365, 83468, 115095, 187796, 15305, 112822, 83605, 4502, 64217,
    17051, 51034, 85730, 113436, 85123, 31667, 188369, 187534, 30341, 102302, 84158, 31975, 74207,
    97275, 80080, 96135, 188398, 188403, 95691, 36086, 80928, 169821, 97344, 101651, 46759,
    188425, 80814, 81893, 163382, 82054, 101350, 82144, 186920, 82977, 107354, 188437, 112710,
    152275, 84507, 159201, 188455, 186413, 83151, 84530, 84559, 17911, 110143, 97830, 115087,
    73443, 83395, 83452, 50807, 113181, 188479, 73547, 166037, 105508, 84750, 41052, 105554,
    84776, 186000, 53118, 74528, 188483, 188499, 151761, 105055, 188525, 105061, 113352, 115137,
    188535, 188549, 162001, 83703, 113394, 109030, 3468, 101475, 68754, 85098, 4889, 117111,
    164379, 56104, 83868, 83907, 98287, 164749, 113467, 98301, 85364, 84077, 85828, 152957, 63652,
    30454, 188570, 85436, 85443, 105838, 47163, 186751, 112899, 113563, 85883, 177884, 113588,
    98452, 188578, 113635, 113654, 188597, 86055, 86093, 113734, 188613, 102424, 113759, 113786,
    113812, 105860, 86439, 113834, 98686, 86483, 113871, 113889, 86528, 188638, 113928, 188643,
    86611, 106061, 106079, 86687, 188662, 188681, 108518, 115231, 188697, 114124, 188707, 188728,
    114159, 114175, 188744, 188766, 19979, 188777, 57811, 186757, 186612, 87824, 187846, 106242,
    188786, 88167, 188812, 88266, 88352, 21106, 186102, 88431, 179167, 7455, 75502, 88519, 188816,
    186791, 21974, 177687, 114428, 188836, 99171, 89139, 188852, 188877, 188886, 22582, 106429,
    89673, 187924, 179196, 188909, 188913, 106517, 89816, 90037, 114490, 90174, 106545, 90188,
    102740, 188931, 90356, 114569, 90476, 188959, 165309, 114582, 187001, 165319, 188972, 187010,
    188980, 189006, 121072, 189023, 189036, 174118, 90623, 186287, 90682, 51751, 187357, 162743,
    90812, 189047, 189071, 189079, 166636, 102862, 91165, 24027]
private theorem eq59c0 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -4, -1) (1, 0, 1)
  c59c0 = m59c0 := by decide +kernel
private noncomputable def c59c450 : List Nat :=
  [99771, 91199, 114668, 187969, 186870, 186325, 77352, 114777, 189101]
private theorem eq59c450 : m59c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -4, -1) (1, 0,
  1) c59c450 = m59 := by decide +kernel
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -4, -1) (1, 0, 1)
  (c59c0 ++ c59c450) = m59 := (fastChain eq59c0 eq59c450)
private noncomputable def c60 : List Nat :=
  [49203, 44, 9977, 45166, 9965, 26916, 49219, 93976, 26681, 107024, 114832, 157874, 38886,
    166948, 78773, 94386, 160, 34536, 111566, 189119, 158056, 42843, 48527, 80244, 94126, 94202,
    10727, 150242, 150291, 107846, 43663, 107806, 10683, 163354, 128736, 189135, 164150, 43703,
    160753, 1439, 95548, 79801, 185744, 55601, 12970, 160973, 15141, 85496, 153599, 98384, 35876,
    70918, 1824, 95663, 158131, 103390, 163768, 150647, 45458, 189136, 13893, 96396, 108836,
    127807, 189164, 95842, 175814, 163943, 163149, 171137, 16530, 83185, 83204, 163469, 165985,
    55086, 166337, 84834, 105617, 186934, 161999, 167559, 43268, 115174, 5089, 16348, 164829,
    189173, 51391, 186168, 168031, 109137, 169025, 161127, 114676, 179853, 186312, 186347]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, -8, -1) (1, 0, 1)
  c60 = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [49203, 43544, 9977, 45166, 26916, 26681, 43568, 42535, 160, 150242, 34536, 158056, 37625,
    38932, 42843, 43793, 48527, 163354, 93976, 10308, 79461, 49865, 94876, 79116, 43663, 107806,
    10683, 95002, 128736, 40564, 186687, 178796, 164150, 43703, 79690, 68466, 35876, 46250, 80233,
    28700, 95562, 151051, 178084, 14752, 103608, 104881, 112071, 104900, 35623, 105811, 70845,
    95663, 104602, 185744, 150664, 101111, 50010, 45458, 113016, 189199, 69030, 186366, 108836,
    107943, 15001, 116834, 129186, 107413, 15141, 97855, 105459, 72549, 105617, 187213, 161999,
    152595, 69075, 83837, 180032, 84287, 188120, 186778, 189206, 89015, 186804, 99127, 120123,
    186168, 187311, 102711, 187960, 155519, 109137, 102782, 108192, 187381, 33638, 186347, 91663]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, -8, -3) (1, 0, 1)
  c61 = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [49203, 43544, 9977, 38783, 26681, 93958, 160, 78962, 94386, 38798, 114832, 78773, 69980, 38932,
    107806, 34595, 10683, 78825, 94126, 107024, 10308, 79508, 80244, 94876, 70885, 95002, 49416,
    830, 79116, 79690, 49865, 10929, 1439, 80233, 95663, 79660, 95562, 108768, 79573, 101111,
    108836, 115018, 112071, 104900, 107943, 35623, 43703, 80533, 35876, 70918, 80584, 95238,
    70845, 79946, 1824, 1785, 104602, 80434, 80258, 189224, 80197, 81264, 189136, 104881, 189240,
    164462, 74336, 116834, 129186, 83185, 83204, 97855, 107462, 105459, 84633, 16762, 105617,
    82673, 30285, 108860, 180032, 112839, 98384, 179640, 115292, 99067, 99127, 188189, 89687,
    59440, 109135, 109137, 76543, 102782, 108192, 91663]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, -8, -3) (1, 0, 1)
  c62 = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [44, 26597, 114805, 9977, 9965, 63975, 45166, 78962, 114832, 78808, 49219, 26916, 94126, 107024,
    69980, 94202, 34536, 78773, 94474, 189119, 150242, 100678, 79210, 94386, 111566, 189254,
    142097, 79508, 10727, 115483, 78825, 42843, 80244, 70699, 1439, 95238, 79801, 80258, 15141,
    98384, 35828, 80533, 95548, 185744, 189271, 189291, 189240, 71925, 97795, 115174, 85496,
    153599, 84287, 189305, 44681, 95115, 95351, 80233, 44072, 1824, 95663, 158131, 95042, 49416,
    150647, 80960, 189317, 112621, 97409, 80753, 95725, 96396, 189337, 71852, 189164, 95842,
    97589, 189353, 116834, 171137, 83185, 83204, 112782, 97822, 96887, 84834, 105617, 46493,
    53141, 186934, 189362, 167559, 43268, 164695, 39830, 84224, 97193, 113673, 86428, 189390,
    189400, 189173, 115292, 173355, 189410, 90634, 107697, 114676, 189428]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, -8, -1) (1, 0, 1)
  c63 = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [2, 26597, 34313, 9965, 52556, 93925, 100778, 107772, 100713, 191, 150242, 150259, 26916, 49219,
    78907, 100828, 42622, 63975, 114832, 94194, 100669, 26800, 52583, 34536, 42843, 161315,
    112104, 78992, 27294, 100746, 94447, 100836, 94833, 79056, 26909, 107024, 49247, 94151, 94053,
    94297, 157874, 111566, 42863, 39088, 125555, 114854, 70177, 150391, 10693, 34558, 136267,
    169465, 189453, 39374, 79780, 100880, 39310, 189456, 104254, 150310, 163354, 189477, 39033,
    158167, 11915, 179238, 150533, 11761, 189503, 166794, 189508, 44652, 166228, 166948, 114895,
    150500, 42637, 107846, 115825, 28598, 189533, 104566, 115638, 163715, 163733, 158919, 163791,
    80151, 45260, 150694, 104402, 108888, 112043, 104617, 166009, 150647, 160875, 112521, 189305,
    114912, 39053, 160786, 80555, 150956, 115904, 151051, 1368, 70777, 158907, 103390, 49146,
    150792, 150809, 95623, 189541, 40551, 112372, 129525, 104435, 163818, 163801, 163875, 2303,
    150997, 169228, 163901, 160810, 150733, 79721, 39528, 70847, 109992, 43755, 162032, 112316,
    95647, 52901, 49591, 163768, 150868, 49619, 108874, 150762, 36042, 189554, 185744, 44023,
    80614, 163833, 54033, 95439, 71559, 81264, 28345, 95368, 71153, 81177, 28814, 13649, 163916,
    71663, 179333, 186366, 168493, 3926, 159022, 163871, 112439, 2232, 82197, 164462, 164083,
    167292, 151459, 101824, 116723, 104583, 2377, 114933, 189580, 116154, 104830, 185797, 45458,
    158999, 114966, 112980, 109516, 114981, 116222, 81893, 189199, 50046, 161857, 167043, 169633,
    95755, 164060, 82945, 107202, 82214, 117424, 44205, 164097, 104706, 14943, 164150, 11084,
    189594, 189601, 101261, 80928, 189618, 189646, 81684, 189655, 148748, 189667, 80710, 101693,
    189687, 189699, 112349, 189712, 71617, 151082, 178118, 189737, 164442, 50519, 96480, 168496,
    152275, 171137, 160973, 189746, 186409, 153136, 53040, 189775, 17911, 164529, 15141, 97795,
    189786, 189807, 128907, 102131, 96800, 97858, 189820, 123747, 176144, 189834, 143377, 189846,
    84705, 166848, 188479, 127472, 181430, 189861, 163577, 73566, 152488, 84750, 105526, 85754,
    189873, 189900, 166412, 189906, 181114, 189933, 164424, 158875, 189942, 153599, 165889,
    164814, 82811, 112389, 188275, 189964, 189976, 97373, 36096, 45408, 81706, 189984, 103564,
    190011, 36168, 166830, 101358, 64190, 83009, 153119, 170248, 190027, 181344, 162146, 186716,
    159201, 177074, 190035, 101976, 35700, 137143, 111907, 190055, 96783, 190072, 73352, 190091,
    170796, 152326, 190101, 163632, 163469, 53078, 115087, 83376, 65097, 190115, 149202, 50807,
    153248, 190136, 83528, 159311, 50932, 190155, 166337, 159349, 111593, 113259, 190173, 105591,
    15429, 50990, 190181, 4639, 151801, 190198, 181064, 45548, 159464, 186934, 105076, 105089,
    161999, 151922, 190212, 82690, 190238, 83722, 30252, 162333, 190253, 43268, 152775, 4889,
    164695, 164379, 190257, 15943, 190280, 171079, 102302, 40446, 190290, 190312, 117870, 85344,
    97112, 56189, 97139, 98338, 152957, 163278, 63652, 4968, 109062, 102334, 152978, 159540,
    181641, 179953, 5625, 5152, 168944, 30669, 45606, 84259, 74176, 97244, 97262, 168961, 180752,
    190324, 36120, 82230, 46909, 167426, 190344, 116882, 190355, 83204, 178991, 112778, 160984,
    190374, 190386, 140751, 40927, 109021, 82664, 137271, 105554, 53118, 188483, 30005, 170869,
    190408, 117003, 55122, 167508, 111602, 152545, 36577, 50201, 152576, 109877, 190420, 170091,
    151955, 41190, 190445, 190456, 62383, 85123, 30313, 190472, 105138, 190480, 190508, 190514,
    36783, 164405]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [171030, 98270, 190541, 164749, 85296, 136894, 190552, 186444, 84090, 161621, 84206, 159599,
    152078, 36850, 186751, 190560, 124803, 163960, 190589, 190593, 85933, 18216, 113588, 85943,
    190620, 190628, 190650, 190665, 190681, 190691, 190708, 190730, 190749, 190758, 190781,
    190790, 171445, 190811, 190822, 190846, 124828, 190851, 190875, 190890, 102424, 113759,
    190909, 113786, 190912, 190935, 171556, 190958, 190973, 113812, 190985, 190993, 118442,
    191017, 86409, 191029, 191046, 191057, 191073, 191100, 86843, 108518, 189390, 115231, 191115,
    191129, 191146, 191152, 19423, 191181, 114093, 114109, 191185, 87086, 191200, 191216, 191232,
    191251, 191279, 32232, 32247, 191295, 191304, 191325, 191342, 191352, 191360, 102508, 191376,
    148863, 191404, 191418, 191424, 191455, 191456, 191486, 172079, 20432, 191501, 177917, 191516,
    172137, 191531, 191547, 167690, 102584, 20621, 191554, 161052, 164829, 189173, 87915, 162483,
    191580, 74848, 191587, 191613, 87945, 191631, 106242, 191642, 191652, 153880, 191678, 191695,
    172356, 164913, 191700, 99024, 191717, 191733, 191753, 191775, 191786, 191792, 161097, 114301,
    154162, 166876, 166890, 183051, 191815, 191838, 154202, 191855, 191870, 183091, 183128, 75263,
    172480, 191886, 88293, 191888, 191914, 110720, 164971, 191931, 186477, 191941, 167846, 45648,
    21106, 165026, 177118, 43417, 114342, 191953, 191977, 75552, 32850, 191999, 192014, 192019,
    168986, 169000, 154458, 166530, 192043, 192059, 192067, 192083, 172770, 192097, 192115, 88862,
    7785, 179708, 183473, 178506, 106336, 192138, 162607, 192144, 192170, 192184, 192205, 192214,
    192227, 37133, 173103, 192245, 192260, 192285, 192294, 192304, 192331, 183711, 192350, 192361,
    173167, 177723, 188852, 192372, 192394, 192403, 75827, 192426, 192436, 89526, 120209, 192458,
    22507, 192471, 188886, 192481, 89609, 173355, 192511, 173392, 192525, 155163, 109118, 192535,
    22664, 89747, 173481, 167927, 167983, 168762, 192552, 90026, 168031, 192568, 186245, 179013,
    173654, 192585, 192605, 166910, 102742, 184131, 186984, 120769, 165909, 90356, 192614, 192636,
    99605, 192650, 192664, 187001, 192674, 173941, 192700, 188972, 8851, 192707, 155657, 192728,
    192740, 192756, 192770, 192794, 192810, 192825, 192842, 192854, 169301, 192866, 155757,
    192887, 192900, 192914, 155995, 189036, 192928, 169052, 9110, 192957, 192975, 184459, 192982,
    168140, 174215, 193000, 184516, 161127, 193009, 193031, 193054, 114637, 178703, 193061,
    174344, 186635, 33652, 166691, 193086, 193103, 91213, 193119, 193130, 186857, 193148, 66074,
    193154, 193173, 193189, 184850, 193201, 193223, 193238, 42015, 169083, 60514, 193249, 114676,
    179853, 114701, 193269, 91425, 91454, 193286, 51796, 186325, 24412, 106675, 91641, 187028,
    193300, 165572, 185009]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [44, 63080, 166777, 93976, 37529, 157775, 157758, 78773, 78854, 34635, 78846, 193312, 157844,
    193343, 94386, 34437, 38816, 150291, 112082, 161237, 163744, 27011, 161255, 193344, 27776,
    45356, 79182, 63590, 100676, 27128, 100809, 34571, 193369, 524, 107176, 193379, 43869, 103178,
    104095, 34804, 100853, 79450, 193396, 989, 150274, 112153, 70147, 39317, 94474, 193410, 49368,
    39224, 112128, 150517, 150459, 34680, 94923, 193427, 158378, 104379, 107120, 107890, 80128,
    80160, 94961, 193448, 158211, 193470, 71077, 163707, 193482, 70488, 180163, 158276, 125610,
    158121, 68529, 150985, 150622, 53888, 37983, 167015, 39575, 161410, 193490, 53885, 151064,
    125791, 150682, 39331, 158203, 53830, 96103, 128724, 68501, 115881, 142187, 94616, 169233,
    158951, 80003, 150406, 43827, 193505, 167100, 69444, 44681, 53992, 70871, 150859, 70520,
    161336, 158406, 70613, 112325, 80458, 39616, 150630, 161365, 128744, 188263, 81650, 193524,
    40667, 193544, 128754, 72841, 81850, 193554, 29617, 193580, 101764, 13915, 193595, 193600,
    127547, 112465, 31185, 74472, 112808, 193618, 29101, 30278, 193643, 55525, 74158, 150840,
    35100, 28229, 95220, 28686, 27529, 95406, 158294, 95511, 42865, 70634, 150923, 71052, 180497,
    46709, 80698, 180553, 49734, 152143, 193661, 193678, 151266, 185809, 167278, 71611, 96319,
    161545, 112664, 168881, 116254, 193682, 54142, 166813, 169196, 13972, 151149, 159117, 2858,
    2864, 169255, 14901, 151334, 72967, 95842, 163149, 82274, 162101, 193710, 168937, 96749,
    193727, 193743, 96009, 131871, 169272, 186424, 193759, 105508, 193770, 68714, 125968, 84911,
    41141, 152542, 151832, 159425, 193788, 98089, 30200, 55922, 193793, 151900, 193819, 83705,
    167550, 68754, 152753, 167612, 39823, 38528, 55519, 153556, 193832, 153579, 193840, 5217,
    193864, 72760, 1517, 112529, 193877, 112294, 49954, 193897, 193911, 193924, 193943, 193962,
    193971, 193992, 194000, 170153, 194017, 81222, 163996, 194039, 194049, 44141, 151101, 84354,
    29694, 167087, 160904, 194068, 194083, 112710, 194102, 128848, 31112, 40165, 167411, 194123,
    167135, 162117, 162136, 105393, 127443, 194142, 16530, 167165, 178276, 194155, 109568, 194168,
    194189, 65109, 65130, 74450, 166288, 153269, 130825, 194199, 153321, 62306, 31377, 5475,
    117055, 159411, 194213, 194230, 194246, 83640, 194262, 118118, 167522, 194275, 152608, 153339,
    194296, 55283, 149302, 124775, 129505, 84119, 29205, 45591, 117294, 104734, 194312, 84158,
    194331, 152058, 17649, 97179, 152997, 194350, 16338, 152080, 152111, 178230, 194354, 166468,
    153614, 84297, 102374, 194372, 194395, 171368, 181912, 194406, 181977, 194430, 194437, 113768,
    194448, 194477, 194493, 182040, 194497, 194522, 133214, 56783, 194537, 171734, 194550, 19490,
    194574, 194584, 194599, 194611, 194635, 194651, 194658, 194676, 194688, 194709, 32528, 194731,
    194738, 20679, 153717, 20763, 164840, 161068, 168698, 194755, 194782, 194787, 183150, 187244,
    37049, 164999, 194802, 45679, 154518, 194819, 183523, 154590, 154638, 167903, 169008, 159872,
    194841, 161669, 51588, 194855, 89704, 194866, 167966, 194895, 167985, 194899, 155390, 159990,
    155543, 194920, 194939, 194948, 169025, 155736, 194961, 194985, 195002, 195022, 184341,
    195028, 195045, 90662, 195060, 156059, 169064, 195083, 195101, 195113, 184475, 195124, 160061,
    195147, 165369, 195158, 180118, 24266, 24281, 195172, 160132, 195191]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [52534, 26644, 114807, 195207, 108719, 157736, 10055, 157937, 112, 69365, 100729, 157830, 27251,
    10369, 42577, 100967, 195223, 128495, 79074, 48527, 49257, 69342, 43597, 195240, 160752, 674,
    11554, 94285, 189261, 64619, 27323, 11128, 1677, 52654, 108797, 124455, 150778, 79661, 150940,
    195258, 95042, 195270, 195291, 161853, 50423, 195310, 15048, 195315, 195338, 68238, 49880,
    95351, 35963, 1113, 195349, 70831, 150893, 158256, 11415, 80418, 105254, 12043, 1236, 45401,
    80989, 123544, 195364, 13524, 195380, 2483, 148773, 103435, 158454, 151441, 28899, 39741,
    13079, 151164, 128833, 195402, 170753, 109838, 168622, 195414, 65057, 195425, 74443, 167474,
    46209, 29032, 15529, 167209, 169295, 159496, 152017, 29191, 152975, 30497, 195445, 153040,
    43348, 195463, 181882, 195478, 195497, 18535, 195506, 195522, 114066, 195538, 195555, 195569,
    195587, 195606, 195629, 163478, 161072, 154004, 154643, 155179, 155193, 195636, 128183,
    120659, 165319, 155773, 156093, 160075, 9877]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [52534, 26644, 114807, 26681, 157736, 112231, 10055, 69365, 112, 157830, 100729, 45193, 10369,
    42577, 49257, 100967, 195223, 49345, 79074, 94328, 48527, 69342, 43597, 160753, 37739, 674,
    114897, 189261, 104351, 11554, 108797, 94285, 64619, 11128, 11681, 1677, 11277, 11283, 52654,
    151693, 70677, 97336, 35237, 150778, 101060, 79661, 11424, 49652, 150940, 195291, 148773,
    101292, 195649, 163382, 113116, 195315, 195338, 102227, 124455, 49880, 1113, 108809, 105254,
    1236, 104457, 30753, 169821, 80989, 123544, 195380, 112627, 81082, 195672, 81193, 159036,
    151441, 55601, 28899, 151164, 164126, 164128, 73181, 195685, 158725, 15048, 107413, 17923,
    65057, 74443, 102160, 4495, 17050, 15529, 5545, 195705, 195719, 159496, 152016, 85865, 29191,
    164785, 30538, 195445, 153040, 153073, 43348, 195463, 195740, 195478, 18535, 195506, 177598,
    195538, 195606, 195629, 167705, 153709, 87824, 163478, 161072, 44461, 21859, 154643, 155002,
    195752, 155179, 155193, 195768, 168003, 165319, 195779, 155773, 156011, 156093, 160075,
    114777]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [93948, 26646, 114805, 26681, 108719, 43558, 112231, 108345, 107779, 109190, 10215, 94348,
    78957, 49257, 45193, 26705, 107834, 79074, 100967, 27402, 195804, 42577, 94285, 100729, 48527,
    115547, 115483, 80104, 115703, 195820, 66920, 35863, 112574, 114897, 11554, 80208, 49898,
    112287, 148773, 124455, 10882, 70677, 195839, 108758, 112507, 97336, 35237, 101060, 108809,
    104767, 95548, 150940, 1236, 11283, 95042, 97344, 116682, 186905, 17767, 96672, 113116,
    109838, 195849, 15596, 29193, 150739, 150778, 70831, 11415, 80428, 79661, 11424, 39567,
    104096, 79801, 101637, 44102, 169821, 195649, 52938, 71289, 71682, 13932, 151164, 112454,
    195868, 73181, 195685, 84437, 185938, 17885, 73443, 83433, 140393, 74443, 195872, 195893,
    55151, 102227, 36683, 50279, 39830, 113510, 85865, 164785, 31893, 195445, 74075, 110401,
    113854, 114124, 195916, 87824, 195920, 195949, 195953, 108123, 195752, 110858, 89517, 120365,
    120495, 120659, 165319, 156011, 90634, 156093, 195972]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [52534, 114805, 195207, 108719, 157736, 157937, 107779, 128495, 109190, 53393, 10215, 45193,
    115483, 94285, 26705, 79074, 64673, 95091, 195984, 80104, 195240, 195223, 97336, 114897,
    94328, 160752, 64619, 195349, 101060, 70977, 11277, 34991, 195839, 196008, 95548, 195258,
    11283, 196027, 195820, 196041, 68238, 124455, 150778, 70710, 112574, 1677, 95046, 94822,
    196063, 95739, 28899, 196079, 15048, 195315, 195338, 102227, 112507, 95351, 70831, 196086,
    196100, 196123, 196137, 11415, 1236, 196145, 169821, 80989, 123544, 195364, 85608, 116682,
    195291, 148773, 103435, 195651, 81193, 67100, 71682, 151441, 196173, 13932, 116327, 151164,
    128833, 195402, 170753, 109838, 45341, 196177, 195414, 65057, 83433, 195425, 140393, 74443,
    196207, 195872, 98041, 167474, 195893, 126247, 4495, 55151, 196221, 196226, 169295, 195719,
    152017, 39830, 152975, 195445, 196245, 195463, 195479, 110401, 196261, 114066, 196287, 114124,
    195569, 196294, 196319, 87824, 195920, 196327, 196348, 154643, 108123, 195752, 196362, 195636,
    128183, 120495, 120659, 156011, 90634, 160075, 196372, 196398, 195972]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [93948, 63080, 26646, 26681, 93976, 108719, 69342, 69665, 160, 112231, 196412, 45193, 78957,
    112082, 193339, 100729, 42577, 66920, 150291, 107834, 27011, 163744, 48527, 63590, 100809,
    94348, 104095, 52609, 43703, 49257, 94332, 79074, 69951, 100967, 193379, 11221, 435, 43869,
    27402, 26966, 104279, 100855, 150379, 80128, 34571, 94923, 112153, 150562, 150580, 158056,
    107178, 52821, 180163, 193427, 53830, 43793, 103211, 95063, 27467, 48858, 34680, 160753,
    68529, 150985, 112574, 112189, 107120, 11554, 39222, 150622, 114897, 196418, 150682, 94484,
    150840, 70871, 53888, 49898, 101542, 35941, 97336, 150778, 150859, 151064, 108809, 39616,
    11283, 151230, 196440, 38911, 108758, 112287, 150739, 96102, 95220, 101060, 150898, 79661,
    105254, 1695, 12970, 17767, 39127, 11685, 103505, 35100, 35237, 28686, 45387, 158406, 11424,
    150940, 12714, 113003, 185809, 115000, 14784, 35519, 193682, 186897, 177254, 84372, 55601,
    95775, 109685, 101764, 196455, 151149, 82144, 151334, 72967, 112454, 194102, 143765, 127634,
    112808, 31893, 153577, 12279, 80084, 35863, 28229, 1517, 150961, 44072, 80605, 80458, 104096,
    128736, 188263, 193911, 169821, 196475, 196483, 101651, 170127, 181236, 169844, 81082, 101269,
    195672, 188250, 12763, 196503, 151245, 81193, 196517, 35490, 52938, 96319, 180362, 151287,
    168895, 168911, 50023, 46344, 151106, 151296, 13893, 49767, 82913, 163382, 112699, 159117,
    50073, 178840, 196529, 163149, 82284, 152230, 195685, 83072, 158725, 96749, 181653, 44705,
    83135, 101991, 166841, 16530, 112743, 107413, 196546, 152372, 105443, 118044, 179511, 40939,
    164645, 41141, 151832, 164308, 4828, 30200, 29101, 132355, 102269, 152858, 153460, 166419,
    104734, 164785, 131373, 152041, 17649, 5217, 166468, 112507, 12331, 12268, 196570, 189317,
    180523, 80686, 180553, 196579, 46308, 151435, 71201, 71289, 112664, 14832, 28882, 151135,
    108915, 29694, 52839, 101363, 107354, 46432, 73181, 96672, 113116, 84437, 168937, 117539,
    165867, 196605, 115053, 131744, 73343, 180899, 82517, 152310, 196613, 113139, 152348, 83315,
    16683, 194189, 65109, 72443, 105508, 55086, 164260, 36482, 185985, 15305, 30093, 30116, 4495,
    5475, 171176, 72649, 194246, 171198, 194262, 118118, 177936, 178335, 28626, 189362, 195705,
    196624, 152608, 55922, 151900, 102227, 152732, 179593, 152016, 50262, 149302, 144306, 96051,
    153500, 196641, 123824, 181597, 196657, 39823, 162368, 55519, 85865, 45591, 117294, 68792,
    74032, 97179, 50392, 152111, 153614, 196676, 196693, 171366, 196715, 195478, 196725, 196748,
    137797, 194406, 181954, 196765, 181977, 196777, 113766, 194448, 196799, 194477, 194522,
    196803, 196824, 196836, 113854, 65823, 182259, 171734, 177598, 196848, 19477, 182671, 133917,
    87525, 196871, 182799, 114270, 87824, 153798, 196890, 164840, 196908, 196924, 163478, 114305,
    163496, 44963, 32719, 164999, 176348, 32868, 196939, 196952, 177687, 166594, 196966, 99191,
    196977, 197007, 186952, 59022, 89353, 195752, 186972, 89517, 197015, 51560, 183873, 155045,
    197030, 107641, 197043, 195768, 197061, 197080, 197095, 155390, 155418, 155491, 184118,
    159990, 197110, 51696, 188959, 165319, 195779, 173960, 155696, 174007, 169025, 155736, 197123,
    184341, 184387, 156093, 156108, 184469, 197136, 106615, 197157, 166636, 165369, 91199, 174385,
    197180, 197191, 197210, 197217, 91285, 197240, 197254, 44522, 180118, 165945, 186312, 195191,
    77350, 166744, 114777, 60736]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [49203, 157736, 166777, 114805, 37529, 45166, 43558, 34635, 69365, 10204, 157758, 79097, 157775,
    27776, 161255, 161237, 10369, 150459, 27213, 1526, 79137, 150274, 163705, 37716, 103141,
    112128, 68501, 37983, 150549, 49744, 10289, 52654, 150406, 108797, 161545, 112465, 10387,
    49582, 158211, 69444, 53992, 115881, 70520, 49646, 169196, 112710, 17050, 159425, 125610,
    161410, 128724, 39394, 158121, 161336, 39142, 95511, 38977, 70634, 158951, 49467, 72841,
    81850, 152143, 81218, 163996, 189291, 2684, 197269, 13915, 2864, 167100, 95842, 109721,
    180893, 151693, 83433, 73518, 56359, 62306, 125968, 117055, 151873, 164666, 164344, 55283,
    164386, 29170, 16027, 117206, 30393, 74009, 193832, 163653, 152080, 20679, 197289, 161068,
    197301, 154271, 197313, 32923, 154690, 194841, 108123, 110858, 159944, 167985, 197338, 155773,
    156011, 160061, 24481]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [49203, 9977, 37545, 43576, 45166, 27152, 34635, 10204, 108345, 10154, 94065, 27776, 79097,
    79013, 157758, 27213, 10308, 106994, 163705, 10369, 150274, 36020, 45371, 70973, 37983,
    115703, 150549, 103141, 43663, 112128, 104767, 52654, 37716, 180279, 37786, 108797, 78832,
    103231, 107806, 49865, 80475, 108836, 2160, 46046, 10289, 10727, 10938, 38113, 29296, 150664,
    150406, 180802, 45317, 158489, 186398, 16421, 107400, 84830, 159424, 150135, 10683, 161410,
    69444, 12247, 1637, 112290, 39140, 95511, 71022, 49942, 158951, 49543, 14752, 42899, 169897,
    52955, 39715, 197269, 82908, 40038, 2864, 130599, 185938, 180893, 170280, 151693, 152384,
    16719, 185972, 186426, 29985, 40321, 62306, 105055, 163236, 113352, 85098, 185874, 164386,
    56159, 171101, 30393, 109979, 30538, 163653, 152080, 164861, 195953, 154340, 183284, 166588,
    197353, 154690, 186489, 58980, 166166, 108123, 159944, 177728, 173287, 165249, 155107, 184070,
    178601, 197338, 165339, 197370, 102835, 186289, 197388, 166653, 165411, 45708, 166711, 24216,
    62805, 179865, 195172]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [49203, 44, 9977, 114805, 78795, 69660, 34506, 43558, 45166, 27152, 161255, 103099, 108345,
    79097, 27438, 94386, 43819, 43663, 106994, 44578, 70096, 112128, 115703, 10727, 104767, 80475,
    108797, 78832, 100915, 1439, 44102, 180279, 44045, 70973, 71641, 105393, 112754, 112822,
    125968, 177280, 35846, 35914, 12255, 45239, 95126, 10938, 79624, 96135, 158131, 39140, 39567,
    150664, 49543, 72841, 52955, 81218, 189291, 2630, 81997, 96396, 71800, 197397, 116708, 95842,
    112465, 116805, 185938, 83104, 170280, 17885, 147769, 113204, 40321, 84816, 105055, 163236,
    113352, 105710, 83705, 167559, 85098, 113436, 50279, 85407, 178230, 150135, 51274, 182895,
    178470, 197415, 183284, 88519, 51391, 108123, 120659, 187010, 165339, 184380, 102835, 187369,
    197388, 166711, 197429, 186870, 62805, 179865, 197451]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [44, 69660, 166777, 114805, 34506, 157758, 157775, 43558, 107779, 161255, 79097, 100676, 78773,
    45352, 94386, 27776, 161237, 27128, 79182, 108345, 94285, 104180, 100792, 27438, 115483,
    94788, 78832, 94474, 163707, 70096, 112128, 104767, 11279, 104379, 80208, 150406, 193344,
    193410, 115931, 70973, 11415, 70634, 989, 115703, 193554, 106994, 69444, 12255, 115881, 70520,
    193470, 39567, 95548, 167015, 150923, 79801, 44102, 95691, 97344, 197468, 112428, 71641,
    169196, 97552, 197478, 112465, 125968, 194331, 70031, 125610, 70677, 161410, 80104, 44681,
    97319, 95126, 95238, 94616, 161336, 95418, 80428, 158131, 39142, 71077, 193505, 193897, 81012,
    180535, 72841, 81850, 52955, 81222, 163996, 189291, 169255, 116708, 166264, 194068, 95842,
    194123, 185938, 105393, 14447, 83104, 17885, 117632, 97755, 83433, 113204, 40321, 153321,
    62306, 84816, 197495, 113276, 117055, 194230, 113352, 46541, 194275, 83705, 164666, 82739,
    197507, 68754, 85043, 113418, 113436, 50279, 85407, 188570, 193832, 131522, 152080, 194354,
    194372, 181912, 171415, 194437, 182366, 19490, 114124, 195916, 194635, 194651, 161068, 168698,
    197301, 195953, 154340, 51349, 51391, 32923, 194841, 108123, 159944, 120495, 167985, 120659,
    165339, 195113, 197525, 160061, 197451, 195972]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [44, 93948, 114805, 26646, 43558, 69660, 108719, 34506, 78773, 27079, 193326, 69692, 112231,
    69665, 108345, 79097, 69343, 104180, 94386, 78957, 112082, 108727, 107779, 52691, 100792,
    45193, 94126, 106994, 45352, 104095, 196412, 100678, 100729, 163744, 107834, 66920, 161237,
    63590, 94348, 42577, 78832, 34611, 79074, 79164, 79313, 100969, 27438, 27402, 27866, 104279,
    70096, 94788, 197540, 79842, 115483, 43819, 163707, 150295, 107176, 94474, 193427, 100853,
    94352, 100915, 112128, 70973, 115703, 38911, 44045, 1439, 112189, 114897, 107120, 52821,
    80519, 79638, 104379, 39127, 115931, 103505, 96102, 108809, 11283, 28480, 12255, 44681, 35237,
    101060, 79624, 104767, 39567, 95548, 79801, 70677, 108758, 35898, 49898, 112287, 150739,
    150778, 28686, 96135, 193470, 80428, 158131, 44102, 95042, 95691, 81012, 180535, 112428,
    180566, 81821, 81887, 2630, 81997, 49767, 71800, 116708, 17767, 112465, 81424, 116801, 193832,
    70031, 80080, 195839, 80104, 97336, 124601, 95220, 1517, 107977, 112574, 95418, 49719, 11415,
    79660, 125791, 11424, 80458, 39655, 128744, 12268, 80019, 105320, 107302, 30737, 188263,
    169821, 97344, 112576, 101651, 197566, 188250, 197580, 193544, 72841, 81850, 113001, 197586,
    52955, 185809, 81218, 115000, 71641, 97500, 81952, 97551, 81309, 71732, 169625, 197609,
    101764, 169196, 13909, 72967, 151360, 101808, 112454, 82284, 152230, 176080, 131688, 105393,
    96745, 44705, 14447, 83104, 101991, 17885, 83185, 112754, 170307, 97822, 40265, 84643, 179488,
    112808, 115104, 125968, 113352, 164308, 188570, 84158, 194331, 97177, 98384, 45220, 35914,
    97319, 95128, 95238, 12331, 150961, 44072, 112290, 95407, 95507, 104096, 193505, 196570,
    189317, 193962, 101665, 81082, 194019, 81193, 52938, 189291, 197628, 101752, 71682, 112664,
    113033, 96396, 82908, 82008, 112699, 2219, 194068, 95842, 194083, 163149, 140633, 170747,
    73181, 73186, 189353, 113116, 83072, 168937, 194123, 185938, 136788, 96764, 83135, 97724,
    115053, 131772, 73343, 180899, 82513, 117632, 97759, 181375, 84563, 113139, 152348, 197645,
    96788, 105443, 16697, 83433, 44268, 96896, 125279, 181406, 113181, 102155, 85672, 101459,
    195893, 40321, 84816, 105055, 197663, 83605, 197675, 197686, 48997, 113276, 105656, 170933,
    197699, 181040, 72649, 83640, 53141, 85730, 105710, 46541, 15596, 160992, 194275, 152608,
    152643, 167559, 167572, 197725, 113418, 113436, 50279, 149302, 85407, 39830, 113510, 29193,
    164785, 147576, 47163, 97193, 112851, 150135, 196676, 177498, 147898, 86014, 197729, 197749,
    181912, 86047, 181924, 171415, 113673, 113690, 197769, 194437, 118284, 197785, 197799, 197812,
    197827, 197848, 196803, 197866, 197873, 171734, 182366, 114124, 124127, 197895, 197910,
    197927, 195916, 87525, 87539, 197944, 114270, 118917, 87824, 176237, 197954, 197972, 188786,
    196924, 183086, 197986, 75403, 178470, 195953, 7455, 88519, 108123, 89395, 195752, 198002,
    89429, 114437, 197080, 198017, 120495, 198041, 114478, 155390, 120659, 198061, 187010, 155736,
    198075, 184341, 198092, 186285, 198096, 90634, 174155, 198125, 51751, 197525, 156093, 184469,
    198141, 174246, 156130, 62805, 197451, 184895, 184959, 114777]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [166777, 93976, 157758, 26681, 27256, 63080, 180163, 161255, 10215, 100809, 94285, 94923, 78825,
    69868, 43703, 193379, 115547, 80128, 193344, 150379, 198145, 27011, 69956, 27301, 112153,
    70977, 196418, 189135, 148773, 11685, 70871, 45387, 70634, 167015, 150406, 196483, 193554,
    169255, 84507, 41141, 151832, 198173, 5217, 35863, 161414, 28229, 70609, 1661, 112333, 53888,
    169233, 49416, 193897, 36086, 198185, 96319, 71289, 193682, 198205, 198220, 198227, 29694,
    195849, 16530, 178276, 152443, 195872, 112822, 55151, 5475, 84911, 152542, 194230, 118118,
    198247, 196624, 83705, 197507, 68754, 152753, 36683, 39823, 45591, 104734, 194354, 166468,
    153614, 196724, 181954, 113766, 194522, 196848, 194635, 196871, 198262, 153798, 168698,
    197301, 44963, 32923, 198284, 167985, 194899, 169025, 197136, 197157, 165945, 195191]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [93976, 78795, 45166, 26681, 94253, 180163, 27152, 103099, 43840, 100809, 10215, 43703, 94923,
    43737, 43663, 160, 10727, 44578, 150379, 27011, 112153, 94573, 11279, 112242, 111310, 35863,
    11685, 35989, 79963, 189135, 49543, 180523, 55601, 84507, 5217, 35198, 71519, 70918, 35941,
    28229, 11048, 45387, 101627, 49982, 36086, 180411, 80991, 81650, 112605, 198299, 104645,
    101269, 180553, 163975, 71289, 198205, 28882, 13893, 96422, 29694, 189337, 188437, 101953,
    83151, 107400, 187156, 83340, 113204, 112822, 74558, 5475, 189362, 196624, 198173, 152732,
    98187, 178154, 105206, 105216, 104734, 5089, 128953, 16338, 194354, 98543, 113766, 113854,
    106117, 196848, 196871, 198262, 198309, 188812, 32719, 75479, 183284, 106517, 165319, 169025,
    165339, 197157, 165945, 195191]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [38762, 78795, 78962, 94253, 180163, 43840, 100809, 112112, 79210, 10215, 43737, 79290, 78825,
    79229, 78929, 10178, 193344, 189254, 79244, 44809, 112271, 80244, 44578, 94573, 95115, 80475,
    80120, 69980, 38878, 111310, 70039, 112153, 27906, 70699, 1785, 79541, 112242, 94817, 85496,
    35828, 161414, 35989, 198145, 70977, 79963, 101627, 49982, 35294, 189135, 198331, 80753,
    27301, 30694, 35198, 35863, 28229, 11702, 95663, 80197, 49416, 36086, 180411, 81650, 198347,
    104645, 97409, 49166, 198353, 71289, 159038, 28882, 96422, 29694, 189337, 188437, 82288,
    82318, 101953, 84507, 83151, 85622, 115060, 187156, 178276, 110143, 83340, 195872, 166037,
    113204, 112822, 74558, 84911, 194230, 84922, 198375, 198247, 83664, 197507, 68754, 98187,
    178154, 30454, 105216, 152975, 85443, 5089, 74075, 194354, 74207, 98452, 198397, 98543, 86428,
    106117, 115247, 198309, 168696, 198406, 114305, 88266, 75479, 198284, 106517, 189071]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [9943]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [44, 93948, 114805, 63080, 166777, 93974, 157775, 108719, 157758, 34506, 78773, 108345, 69692,
    112231, 78854, 78846, 193312, 193343, 198429, 78825, 94386, 45193, 27011, 107779, 10215,
    106994, 161255, 109190, 161237, 100676, 45356, 112082, 34611, 66920, 79074, 94285, 27776,
    124455, 94348, 193344, 150295, 107176, 195804, 79182, 193427, 198443, 95091, 27402, 27438,
    115483, 161216, 94474, 115547, 100853, 198455, 112128, 100915, 198471, 80128, 69956, 198481,
    196008, 95042, 195820, 94328, 112153, 70911, 104379, 107120, 12255, 53885, 195349, 101060,
    114897, 196418, 115703, 163707, 35898, 193490, 198145, 71077, 70634, 80019, 115931, 128724,
    70871, 79638, 161336, 70601, 193470, 112574, 95418, 70977, 125791, 39567, 158418, 79801,
    11283, 150406, 193505, 70677, 80080, 108758, 161414, 49898, 158378, 112287, 80519, 108809,
    196086, 115881, 94616, 45387, 193879, 11415, 1661, 112325, 80458, 95548, 167015, 161365,
    169233, 81650, 112428, 198502, 116137, 116682, 148773, 116292, 198522, 198537, 109838, 193832,
    74158, 125610, 195839, 158203, 112507, 80104, 44681, 80639, 97336, 95220, 70831, 95238, 70520,
    1824, 70609, 80428, 11424, 104767, 158131, 39142, 128744, 158951, 188263, 193897, 193911,
    169821, 97344, 80992, 193962, 197468, 193524, 193544, 196063, 81850, 189291, 71611, 186905,
    101764, 198554, 116327, 193600, 169255, 17767, 72967, 198564, 166264, 112454, 198586, 112465,
    82274, 113116, 195849, 105393, 96745, 194142, 14447, 83104, 198594, 102119, 84657, 181406,
    198621, 112808, 195872, 115104, 84911, 164304, 196624, 39830, 193643, 55525, 104734, 194331,
    152058, 17649, 97179, 193840, 5217, 35914, 97319, 95335, 35100, 150778, 142187, 112294,
    158406, 70997, 198625, 42865, 150630, 198642, 80698, 81074, 198665, 81821, 81149, 195651,
    81193, 81222, 163996, 96319, 194039, 71682, 112664, 55626, 13932, 198227, 198680, 82067,
    151334, 151199, 50073, 194068, 195868, 194083, 163149, 73173, 168937, 194123, 17885, 82517,
    97759, 178276, 196177, 152372, 96788, 127617, 73443, 83433, 198700, 97905, 198704, 113181,
    152443, 198728, 101459, 166288, 105501, 105510, 167474, 193618, 130825, 195893, 126247, 4495,
    55151, 5475, 113276, 196211, 194213, 152542, 72649, 194230, 83640, 198745, 193788, 15596,
    152608, 29081, 193793, 102227, 82739, 50235, 197507, 68754, 198765, 50279, 84119, 29193,
    45591, 84158, 113535, 195445, 152997, 113544, 97193, 63495, 112849, 194354, 153614, 198775,
    198788, 181912, 196724, 171415, 132896, 198800, 194437, 181993, 110401, 197785, 198831,
    197799, 194477, 198843, 198849, 198878, 194522, 198889, 198906, 171734, 198912, 196848,
    114066, 196287, 198930, 114124, 195569, 196294, 87518, 195916, 194635, 196871, 198950, 172046,
    198967, 196319, 87824, 198984, 199005, 161068, 168698, 199011, 195953, 164999, 199033, 108123,
    195752, 89429, 161669, 199043, 89517, 199071, 198284, 199082, 197080, 128183, 120495, 194895,
    114478, 167985, 194899, 120659, 199103, 194961, 199108, 184341, 90634, 195045, 90662, 199135,
    198121, 195113, 184469, 199137, 197136, 197157, 199154, 99946, 165945, 195191, 199183, 44531,
    195972]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [34635, 195207, 34437, 157937, 63590, 128495, 44620, 193379, 157844, 157830, 94923, 193369,
    27128, 193410, 193396, 199191, 150274, 180163, 100809, 42928, 27210, 158121, 68529, 199214,
    104095, 94961, 53830, 158276, 39616, 196041, 40667, 195240, 68238, 163745, 34571, 193448,
    158211, 49610, 1186, 70730, 53888, 195258, 96159, 193554, 13915, 196079, 195315, 39823,
    199231, 199237, 70965, 70710, 1517, 196123, 150923, 187053, 150682, 180553, 194017, 161545,
    29694, 160904, 199258, 162101, 72296, 101990, 112754, 195414, 194189, 195425, 140393, 74443,
    98041, 153321, 62306, 30278, 105192, 153556, 41311, 193864, 72760, 199274, 194372, 199292,
    113768, 56783, 194584, 194611, 153798, 199301, 194755, 183150, 199327, 51349, 169025, 199332,
    195028, 160061, 24266, 160132]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [26646, 69660, 34437, 195207, 63590, 107834, 79097, 69343, 104095, 100969, 193379, 43558,
    104180, 94923, 199351, 27128, 94788, 180163, 196041, 78957, 38911, 163744, 193410, 53830,
    39616, 112189, 40667, 100809, 42577, 10882, 150739, 68529, 70730, 53888, 150923, 180535,
    193554, 13909, 199258, 81424, 44705, 41141, 30200, 72760, 95128, 70973, 1517, 95406, 104096,
    150682, 196570, 101651, 188250, 194019, 52938, 161545, 196455, 29694, 73186, 162101, 83072,
    185938, 72296, 31185, 96764, 101991, 16530, 153321, 62306, 113352, 46541, 151900, 69068,
    113418, 149302, 39823, 113510, 188570, 194372, 197749, 113768, 197812, 182259, 194611, 87525,
    114270, 110632, 153798, 169025, 155736, 195028, 156093, 160061]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [9943]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [9943]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R00.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,-8,7) (1,0,1) R00.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,-8,5) (1,0,1) R00.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,-8,5) (1,0,1) R00.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,-8,7) (1,0,1) R00.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-4,3) (1,0,1) R00.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,-8,3) (1,0,1) R00.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,-8,1) (1,0,1) R00.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,-8,1) (1,0,1) R00.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,-8,3) (1,0,1) R00.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-4,1) (1,0,1) R00.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-8,3) (1,0,1) R00.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-8,1) (1,0,1) R00.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-8,1) (1,0,1) R00.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-8,3) (1,0,1) R00.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-4,1) (1,0,1) R00.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-8,7) (1,0,1) R00.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-8,5) (1,0,1) R00.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-8,5) (1,0,1) R00.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-8,7) (1,0,1) R00.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-4,3) (1,0,1) R00.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-2,1) (1,0,1) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,-8,-1) (1,0,1) R00.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,-8,-3) (1,0,1) R00.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,-8,-3) (1,0,1) R00.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,-8,-1) (1,0,1) R00.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-4,-1) (1,0,1) R00.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,-8,-5) (1,0,1) R00.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (0,1,3) (7,-8,-7) (1,0,1) R00.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,-8,-7) (1,0,1) R00.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (0,1,3) (5,-8,-5) (1,0,1) R00.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-4,-3) (1,0,1) R00.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-8,-5) (1,0,1) R00.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-8,-7) (1,0,1) R00.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-8,-7) (1,0,1) R00.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-8,-5) (1,0,1) R00.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-4,-3) (1,0,1) R00.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-8,-1) (1,0,1) R00.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-8,-3) (1,0,1) R00.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-8,-3) (1,0,1) R00.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-8,-1) (1,0,1) R00.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-4,-1) (1,0,1) R00.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-8,-1) (1,0,1) R00.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-8,-3) (1,0,1) R00.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-8,-3) (1,0,1) R00.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-8,-1) (1,0,1) R00.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-4,-1) (1,0,1) R00.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-8,-5) (1,0,1) R00.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-8,-7) (1,0,1) R00.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-8,-7) (1,0,1) R00.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-8,-5) (1,0,1) R00.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-4,-3) (1,0,1) R00.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,-8,-5) (1,0,1) R00.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,-8,-7) (1,0,1) R00.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,-8,-7) (1,0,1) R00.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,-8,-5) (1,0,1) R00.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-4,-3) (1,0,1) R00.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,-8,-1) (1,0,1) R00.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,-8,-3) (1,0,1) R00.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,-8,-3) (1,0,1) R00.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,-8,-1) (1,0,1) R00.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-4,-1) (1,0,1) R00.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-8,7) (1,0,1) R00.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-8,5) (1,0,1) R00.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-8,5) (1,0,1) R00.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-8,7) (1,0,1) R00.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-4,3) (1,0,1) R00.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-8,3) (1,0,1) R00.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-8,1) (1,0,1) R00.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-8,1) (1,0,1) R00.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-8,3) (1,0,1) R00.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-4,1) (1,0,1) R00.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,-8,3) (1,0,1) R00.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,-8,1) (1,0,1) R00.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,-8,1) (1,0,1) R00.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,-8,3) (1,0,1) R00.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-4,1) (1,0,1) R00.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,-8,7) (1,0,1) R00.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (0,1,3) (-5,-8,5) (1,0,1) R00.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,-8,5) (1,0,1) R00.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (0,1,3) (-7,-8,7) (1,0,1) R00.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-4,3) (1,0,1) R00.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-2,1) (1,0,1) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (0,1,3) (0,-1,0) (1,0,1) R00.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (0,1,3) (0,-1,0) (1,0,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo8.R00.NegY
