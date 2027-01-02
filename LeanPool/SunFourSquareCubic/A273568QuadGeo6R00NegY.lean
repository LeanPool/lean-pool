/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R00Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R00.NegY
/-- Packed bitset 0 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask0 : Nat := sunMask% [
  "39fff5d99bf919f9ff7b33ffffffff193ff99f99fd9bf9f919f3f1df9bf91bf1f13f11f13911f5fbfff33d",
  "5ff77f7ff799ddfb1bf1f19d99ff1d11ff395fbfd9bfff19ffbf7b3fbfffffff999fbfb99fbf5f5fff1fff",
  "bf591fff1bffff191fbf591fff7f7fffbd9fbf5d5fff991fff1b1fbf191fbf3d5fbf195f915917f91919bf",
  "193f93ffffff191fb93f33b31b11b1f9f1f1d999b91bfff1191f911f1ff17f7ff7ff1f935d5ff519f5f99b",
  "11931f1d915d55d55bffb1f91ff1f91fff591fb5ffffff5f1fb1fb5fb15b1fbfd9ffb1591fb15bffffd99f",
  "f9791ff37b3ff37d1fb35d5ff55d5ffd5b1fb1591fb1591ff35d5f97ffffff59599f59319fffffff795fb3",
  "591193ffffff59f193d911b3dbf9ff5911b3d999db7b3ff37f1f935ddff75b15fb7b33b37f19bb5d55d71b",
  "5f915b9ff11f1f9f1b1fbfffffff9b9fbf1f3f911b1f911fff915b1ff11bfff11b1f9f5f1fd13b3ff33f1f",
  "935f5ff51b3ffb9b9f99fb1f911b1fd119ff9fffffff19199f1f119fffffff1b1fbf1d319ffb11df19f1ff",
  "5b11bf1bf3ff191f9f9999dfbb3fffbd1f9f5d5fff99bdff1b319ff9199f1911ff395f91ffffff39fd9f39",
  "7f9fffffff395fb1b951913b51917df5d5fb73bb7bf9f139f1f13951d13b7ff33f5f93fddffd3955f93f5f",
  "9139599139519119ffd15d13f1fd5ddg13/395ff13f37f33b33f319f1d15911f11bf1f19999f919f1d53b3",
  "fff3f1fd3ffffff1f95f91b11d19999f919f1d119df915997f11999bf999999ffffff3fbff31f9591fff7f",
  "7g12/5ff5f51999911999d13bfff33fffb3fddff5ffffff1b91915999911991917ffff77b33f3fb3bbf3b3",
  "7b3ffffff3b3fb33b33b33b33b3bbfbbbfbbbbb3ff3f37ff7f7ffffff7ffff73f3fbf7f7ff73b37ff3b73b",
  "33b3bb7fff7f73b7ff37b33f3ffffffbbbbfbffffff3b3ff3bbbbfb3b33f3fffffffbbbfffbf3f33b73f33",
  "b33f37b3ff33fbff37f7ff73b37fb3fb3f33bbff33b33f37b7ffbffffff7b3bff7bf3fbffffff7b3ffbfb3",
  "3ff7f77ff7bf3fb7b33fb7bf3fbfffffffb33fbffffff7fbffb7f7fff7bb7fb7bf3fb7b3bfb7b33ff195ff",
  "ffb33ff19199f19199g13/1b119f1bf19f19f19f591fff1bf1ff1991ff19f1df3bffff7d9f9f5d7fff5f15",
  "ff1b119f99999f1d119f7b7ff37fb3ff3bfbff3b33f3ffffff7f3ff37b33f33b3ff33bf3f3fb33f33ff3f3",
  "ffffff7ffff73b7ff37f3ff37f7ff7bbb7ff3b3bf33b3bf33b33f33bffbbffffff595fff195191ffffff39",
  "5fb11b51911b559199f99d5951f11bf1f5f95f911951d13b7ff3bd7f935d5ff59955f99bd99919d9911951",
  "91195fb97913f9fddbbf1913b9ffffff9f1fb9f913b91f17b919f3bf5937f91bf3f9g12/3b3ffb3f1fbbff",
  "ffff1b17f91b13bb199bf91933b95ffff57f57f5df5dff7f7fffffffff5ffff55f55f55f55f55ff5f55f55",
  "f55ff5f5ffffffffd5f57f7ff7ffdfff5f5ff5df55fd5f55f55f5df55ffdf5ddffdf59f3f3ffffff19f193",
  "ffffff19ffb739f193fbf3b3ffffff59f5f31bf1f719f1933bf3f37ffff7bdff9fffffff19f7fb1ff1975d",
  "ffd71ff79f795f917b3ff3791f9f791ff9ffffff791ff1791ff17b1f9ff9ff91791fb17bfff1799fb179ff",
  "d1ff3ff37d1f937ddff57d1ff97bfff3ffffff793fb1195f915913f1f9199f191f91ffffff1f1fb19b9999",
  "1b11b15df5d75911b11ff1f1fd55d51911d13f3fffbf1f93ffffff1d55f91b1199g12/19fff1591bf91f19",
  "ff3919f1g12/1bfbf11b19f9f9f9f1d919f11bf9f1191bf1ffffffbb3ff33f1ff35d5ff5191ff91b19f119",
  "f9f91919f139ff975953f7191b9f191597ffffff5f5ff71f19973b3fbf19f1f75915b7fbf1f7f911bf1953",
  "d73b3ff77d5fd75d5ff71917ff1f11b7191ff71911971f5fd15d13f31d3fdf1d11d1ffffff9d9ff93f33f3",
  "1f11d11ff1f1ffffff1ff1f11d11d1ffffffff7ff73d1fdfdddffd1f15f9ff31d51d39d51d91d15b5fb1fb",
  "13f15b19bfdb9f99g12/5b11995b19915fff91ffffff5bf9f15b1191fbfbfbfb7ff37f1fd3ffffff5b15f9",
  "5b11915b5991db1591ffffffff9bf939f99f3f33bfffffff391fb13f51913b119139f1917bf3b33bf3f3ff",
  "ffff3913d13b3ff3bd9f9f7ddff53915f93b1195393f917d9191g120/7d5ffff917ff39199f39919ffffff",
  "f7f5fff7dd5df3b139fffffff7d55ffbbf9ffffffff7d5ddf3b3fff3d5f9f7d5fff7d55ff3b119f39399f3",
  "f119f19ff955bfbf119ff9f59f991ffffff19ffb139f9931bf9f51ffb9159f9b15ffff519f9d1b9f9df3bf",
  "fffbdff93ffffff99fff91bf99f19f99139f99399df997b73ff19199fbbbfbbffffffdf9fb91f11915b11f",
  "11df19fd911b11ff1f11911917911d1ffffff3f1f9f5dffff1f35f91b31d93b3bb7ffffff"]

/-- Packed bitset 1 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask1 : Nat := sunMask% [
  "19fff1d99bf919f9ff3b33ffffffff191ff19f99f99bf9f919f1f1df99f91bf1f11f11f11911f1fbfff33d",
  "1ff37f7ff7999dfb1bf1f19999ff1911ff195fbfd99fff19ffbf3b3fbfffffff999fbf999fbf5f5fff1fff",
  "bf591fbf1bffff191fbf191fff7f7fffbd9fbf5d5fff191fff1b1fbf191fbf191fbf195f915913f119199f",
  "191f93ffffff191fb13f33b31b11b1f9f1f1d999b91bfff1191f911f1ff17f7ff7ff1f935d5ff519f5f91b",
  "11931f19915d55d559ffb1f91ff1f91fbf591fb1ffffff5f1fb1f91fb15b1fbf59ffb1591fb15bffffd99f",
  "b9591ff37b3ff37d1fb35d5ff55d5ffd5b1fb1591fb1591ff3595f93ffffff59199f59119fffffff591fb3",
  "591193ffffff59f1935911b3dbf9ff5911b3d999db7b3ff37f1f935d5ff75915fb7b33b35f19b35d55d71b",
  "5f915b1ff11b1f9f1b1fbfffffff9b9fbf1b1f911b1f911bff915b1fb11bfff11b1f9f1f1fd13b3ff33f1f",
  "935f5ff51b1ffb9b9f99fb1f911b1f9119ff9fffffff19199f1f119fffffff191fbf19119ffb119f19f1ff",
  "5911bf1bf1ff191f9f9999df3b3fff3d1f9f5d5fff999dff1b119ff9199f1911ff395f91ffffff39f99f39",
  "5f9fffffff395fb13951913b51917df5d57b73b33bf1f139f1f13951d13b7ff33f5f93fddffd3955f93f5f",
  "9139599139519119ffd15913f1fd5ddg13/191ff13f33f33b33f319f1d15911f11bf1f19999f919f1d13b3",
  "fff3d1fd3ffffff1f15f91b11d19999f919f1d119df915993f119999f999999ffffff3fbfb31f91917ff7f",
  "7g12/5ff5f51991911991d13bbff33fbfb3fddff5ffffff1b91911999911991917ffff77b33f3fb3bbf3b3",
  "3b3ffffff3b3fb33b33b33b33b3bbfbbbfbbbbb3bf3f37ff7f7ffffff7ffff73f3fbf7f7ff73b37fb3b33b",
  "33b3bb3fff7f73b7ff37b33f3ffffffbbbbfbffffff3b3ff3bbbbfb3b33f3fffffffbbbfffbf3f33b33f33",
  "b33f33b3ff33f3ff37f7ff73b37fb3f33f33b3ff33b33f37b7ffbffffff7b3bff7bf3fbffffff7b3ffb7b3",
  "3fb7f77ff7bf3fb7b33fb7bf3fbfffffffb33fbffffff7f3ffb7f7fff7b37fb7bf3fb7b3bfb7b33ff195ff",
  "ffb33ff19199f19119g13/19119f1bf19f19f19f591fbf1bf1ff1911ff19f1df3bffff3d1f9f5d5fff1f15",
  "ff1b119f19199f19119f3b7ff37f33ff3bfbff3b33f3ffffff3b3ff33b33f33b3ff33bf3f37b33f33ff3f3",
  "ffffff7ffff73b3ff33f3ff37f7ff73b37fb3b33f33b3bf33b33f33bffb3ffffff195fff195191ffffff19",
  "5fb11951911b519199f9995951f11bf1f1f95f911951d13b7ff33d5f935d5ff51955f99bd9991959911951",
  "91195fb95913f9f99bbf1913b9ffffff1f1fb9f913b91f13b919f3bf5913b91bf3f9g12/3b3ffb3f1fbbff",
  "ffff1917f91b13bb191bb91913b95ffff55f57f55f5dff7f7ff7ffffff5ffff55f55f55f55f55ff5f55f55",
  "f55ff5f5ffffffff55f57f7ff7ffdfff5f5ff55f55fd5f55f55f5df55ff5f5ddffdf59f3f3ffffff19f193",
  "ffffff19ffb319f193fbf3b3ffffff59f1b31bf1f319f1933bf3f37ffff7bdff9bffffff19f5fb1bf1935d",
  "ffd71ff19f795f917b3ff3791f9f791ff1ffffff791fb1791ff17b1f9ff9ff91791fb17bfff1791fb179ff",
  "d1ff3ff37d1f937d5ff5791ff97bfff3ffffff791fb1195f915913f1f9199f191f91ffffff1f1fb1999999",
  "1b11b15df5d75911b11bf1f1fd55d51911d13f3fff3f1f93ffffff1915f91b1191g12/19fff1591bf11f19",
  "ff1919f1g12/19f9f11b19f1f9f9f15919f11bf9f11919f1ffffff3b3ff33f1ff35d5ff5191df91b19f119",
  "f9f11919f119ff975913f719199f191197ffffff5d5ff71f11973b3fbf19f1f75911b7fbf1f7f911b71911",
  "d73b3ff77d5fd75d5ff71915ff1f11b7191ff71911971f5fd15d13f31d1fdf1d11d1ffffff9d9ff93f33f3",
  "1f11d11ff1f1ffffff1ff1f11d11d1ffffff7f7ff73d1fdfdddffd1f15f9ff11d11d19d11d11d15b5f91fb",
  "13f15b19bfdb9f99g12/5b11915b11915bff91ffffff5bf1f15b1191fbfbfbfb3ff37f1f93ffffff5b15f9",
  "5b11915b19915b1191ffffffff9bf939f99f3b33bfffffff391fb13f11913b119139f1917bf3b33bf3f3ff",
  "ffff3911d13b3ff3bd9f9b7d5ff53915f93b1191391f91391191g120/7d5ffff913ff39199f39119ffffff",
  "f7f5fff7d55df3b119fffffff7d55ffbbf9ffffffff7d55df3b3fff3d1f9f7d5fff7d55ff3b119f39199f3",
  "f119f19ff9159fbf119ff9f19f991ffffff19ffb119f9931bf9f11ff99159f9b15ffdf519f99199f9df3bf",
  "fff3dff93ffffff99fff91bf99f19f99119f99399df997b33ff19199fbbbfbbffffff9f9fb91f11911b11f",
  "119f19f5911b11bf1f11911911911d1ffffff3d1f9f5dffff1f15f91b11913b3bb3ffffff"]

/-- Packed bitset 2 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask2 : Nat := sunMask% [
  "g15/bfffff7g13/dfffffdfffbfdfffffffffbfffff3fffffff7g33/7f5g144/dfffff5f7ff7g14/77f75f",
  "d7f5ffffffffdffd7g11/5f5g15/dg13/77f7g30/dg27/bg77/bg10/bff5f77g10/5fff5f57ffffffff5ff",
  "fd7ff1bb7ffffffffbg19/df7fdfffff97g20/bfffbf7ffff79fffff7g11/dfffffdffffdffffffbffffdf",
  "ffffdffffffbfffbf7g11/bfffdg17/ddg24/9fbfffdg11/5f1fffff77ffff13dfffffffff1bbfffffffbf",
  "ffbf9fbfdfffffffbg13/bfffff77dg13/bfffbg33/dfdf7f539dffffffff7bff7ffbfdg18/bfffdfffdff",
  "fff7g27/7g23/7fffff7ffff7fffff73fffd7fffff77fffffbg17/7fffdg13/7g152/bff7f7fffffffff7f",
  "3fff7f77ff7f33bfbfffffffffbffff3g20/bg65/7g11/7f37g10/bfffffffffbfffffff3fffffffff3g13",
  "/37ff7ff7g32/7ff7g16/77g16/7g27/7fffff7f7fffffffff7ff7g284/7f7ff7g24/7ff7fffffff77ff7g",
  "16/7g27/bfffbf7g11/5g11/dffffdff7fff5f1ffd1fffffff7ffdg38/1fff7g35/7f7g15/7f7fff7g13/7",
  "fff7g29/7f7fffff7fff7f7g26/7g18/dg10/7fff3f7g11/7fff7ffbfffb7g12/bg41/7g23/7fffffff5ff",
  "dffff9fffffffff5fbdg12/7fffdg11/df7fdfffffdffd7g17/bfffff7ffff7ffbg15/7f3ff7dfdffd5f37",
  "f57ffff7ff1ff5fffffdfffff73f37ffffffffbg13/57ff7ff7ddg12/bfffff7g11/7f7ff7g12/5ffff57f",
  "3bg10/bbff7ffffdbffff7g12/3fffffff7fffffbffd7f7ffdg16/bg13/7f7ff7ffffff7f7ff7ffffff7ff",
  "fbfffffffff3ff7g12/3f7g15/7f7fffffbfff7f7ff7g18/7ffff7ffffff5f57f7ffffffdfdffd7f7ff77f",
  "5ff5fffff5g36/dfdfffffdffdff7ff5g23/7dfbfffffdg21/5f9ff5g20/bff7g12/7g13/97ffffdffdg88",
  "/dg11/dg12/dffffdg147/bfff7g13/7fff7fdfdfff1f9g27/dfdg11/df7fffffff5fff7fffdg133/bfffb",
  "fffffffbfbbg14/df9ffddfdffd5f57f5ffffffff5ff5g12/7f77dfffffff3fffdf5g14/7g14/"]

/-- Packed bitset 3 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask3 : Nat := sunMask% [
  "g15/bg19/dfffffdfffbfdfffffffffbfffffbg41/7f5g144/dg25/77f75fd7f5g24/5f7g29/77f7g58/bg",
  "105/5fff5f57ffffffff5fffdfff1bb7g30/7fffffff9g27/7ffff79g17/dfffffdffffdffffffbg10/dff",
  "ffffbfffbg13/bfffdg18/dg24/9fbg15/5f1g23/5fffffffffbfffbg13/bg13/bg59/dfdf7ff39g16/bfd",
  "g18/bfffdfffdfffff7g291/7f3g25/bg25/bg65/7g11/7f3g11/bfffffffffbfffffff3fffffffff3g13/",
  "7g59/77g16/7g27/7fffff7f7g12/7g284/7f7ff7g24/7ff7g62/7g35/5f1fff1fffffff7ffdg38/1g57/7",
  "f7g17/7fff7g29/7g40/7g18/dg10/7fff3f7g11/7fff7g86/7fffffff5ffdffff9fffffffff5ffdg12/7f",
  "ffdg11/df7g35/7ffff7ffbg15/7f3ff7dfdffd5f3ff57ffff7ff1ff5fffffdffffff3f3g23/5ffffffffd",
  "g18/7g37/3bg10/bbff7ffffdbg17/3fffffff7fffffbffdff7g61/bfffffffffbg15/bg25/bg53/dffd7f",
  "7fff7f5ffdg44/dfffffdffdff7ffdg23/7dg29/5ffff5g36/7g13/dfffffdg269/bg17/7fff7fdfdfff1f",
  "9g29/dg11/df7g269/"]

/-- Packed bitset 4 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask4 : Nat := sunMask% [
  "g45/bg17/3g41/7g146/dg25/77f75fd7f5g24/5f5g15/dg13/77f7g58/bg105/5fff5f57ffffffff5fffd",
  "fff1fb7g30/7fdg38/7dg17/dfffffdffffdg17/dffffffbfffbf7g11/bg21/ddg24/dg17/5f1g23/5fbff",
  "fffffbfffbg13/bg13/bffffff7dg51/dfdf7ff39g13/7ffffdg18/bg13/7g51/7fffff7g23/7g23/7g185",
  "/7g131/7f77g20/bfffffffbfffffffff3g13/7fff7ff7g52/77g16/7g27/7fffff7f7fffffffff7ff7g28",
  "4/7f7ff7g24/7ff7ffffffff7ff7g86/5fffff5g10/dg42/7g53/7f7g17/7fff7g41/7g47/dg14/3f7g11/",
  "7fff7ffffffbg79/7fffffff7ffdffffdfffffffff5fbdg12/7fffdg13/7g11/7g28/7g18/7f3ff7dfdffd",
  "5ffff57ffff7ff1ff5fffffdffffff3f3fffffffffbg13/5fff7fffddg54/7f7g11/bfff7ffffdbg17/3ff",
  "fffff7fffffbffd7f7ffdg44/7g13/bfffffffff3ff7g12/bf7g17/7fffffbfffff7ff7g23/7g20/dffd7f",
  "7ff77f5ffdfffff5g38/dfffffdffdff7ff5g23/7dg29/7fdff5g20/bg15/7g13/9fffffdg91/dg29/dg16",
  "5/7fff7fffffff7fbg43/7fffffff7fff7g173/dfdfff5fdff5g24/7ff7dfffffff3fffff5g29/"]

/-- Packed bitset 5 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask5 : Nat := sunMask% [
  "fffffdg39/bfdffffffffbbfffffbffff3ff5ff33g16/7g12/7f5g140/7g33/7ff7f7g12/7fffff7ffff77",
  "f7fff7f7g23/77f7g12/dffffdg28/bg11/bfdfffbffffffdffffffdffffdg29/dg18/dfdfbfffffffdffb",
  "g16/7g15/5fff97ff13bffffbff5fffb7dfbbdfff3fff7fffdf7fdfff7f17g20/9fdf9d7ffff79g17/bfff",
  "bg13/bfff9fff7ffdffffff1fff9fff7fffbf7fffbfffdf5f5ffd3f7fffffdffdg12/9fffdfffffff9fbg1",
  "5/3f3g11/1fdfffffffff5fffffffff1f5f9f9fffdfff3fffbfffffffdfffbfbg21/bfffbdffffffbg29/7",
  "f5395ffffffff73fffffbfdg18/bfffdfffdffd3f77g140/dfffdd7ffff7g18/3ffff7g24/7ff7fd5fffd5",
  "ffffff3fffff7g20/7f7g26/bg15/3g11/7f3fbfbfffbfffffff7fffff7g11/7fffff3g11/7f7fffff7g21",
  "/7f7g21/3f3fffffffff7f73g10/bbffffffff3f7fff3f3fffff3fff3fffff7f7fff7f77fffff7g70/77g2",
  "6/7fffff7ffffffff7fffff7g14/bfffffff7g33/7ff3ffbfffbg13/7fbfffffffff3g11/7f7fff7ff7fff",
  "f77g44/7f3fffffffff7fbg11/33g20/7f7fffffffff7f7fffffb7ffff7ff7g42/7f7ff7ffffff7f77f7ff",
  "fffffff7ff7ff7ffff7ff7g48/bfffbf7f7g21/bf3fbfffffff5f1ffd3fffffff3ffdbg17/3fbfff7g11/b",
  "f1g66/7g10/7fff7g14/7g14/7ffffffff7ffff77g14/dfffdffffff7g18/bfffbg10/3b7g12/bff3ffdff",
  "fd7fff7g20/bffffffff7f7g14/df9dg24/7g15/9fffff9fff5fbd7ffffd7fdfbd7fffdfff7fffffffdf7f",
  "dffdffdffdg18/bfffff7f7ff7ffbg15/3f3ff7ffffff5f5ff57ffff7ff1ff5bffffdff5fd51f3fdf3f3ff",
  "fffffdfffffff3f5ffdg18/9fffff7f7fff9fbg41/9fff7ffffd3f7ff7g12/3fffffffdffd3f3fffff5g15",
  "/bfff9fffffffdg31/bfbf9fffffff9g15/bg15/dfdfdfffbf9fffffdg15/dfdfddg36/5f5ffd7g17/df7f",
  "ddffffffff7fff7fffffdfdffd7f5fffff7ffdg12/dfdfffffffffdg29/5ffff5dg17/5f7ff5g12/7g13/d",
  "fffffdffdg254/dfffffffffbfbbg14/7f7g11/139fffffffff57ffbffbg12/df3f3fffffffdf7fffff7ff",
  "7fffff7g254/"]

/-- Packed bitset 6 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask6 : Nat := sunMask% [
  "fffffdg41/dg20/bff5ff3g17/7g155/7g33/7ff7f7g12/7g10/77f7g45/dffffdg40/bfdfffbg18/dg29/",
  "dg20/dfffffffffdg35/5fff97g17/7ffbfdg11/df7fdfff7f17g20/9fdffd7fffff9g17/bfffbg13/bfff",
  "dg13/bfff9fff7fffffffffbfffdfffffff7f7g21/dg11/9fbg15/bg13/5fdg19/bfdg15/bfffffffdffff",
  "fbg26/dg36/7ff395g15/bfdg22/dfffffff7g143/dg69/dg63/bg15/bg11/7f3fbfbfffbfffffff7g23/b",
  "g41/7f7g21/bg11/7ff7g26/bfbfffffffffbfffff7f7fff7f7g105/7fffff7ffffffff7g28/7g33/7ff3g",
  "22/bg21/7f7g59/bfffffffff7g47/7f7fffffbg56/7ffffff7f77f7g12/7ff7fffffff7g52/bf7g25/bfb",
  "fffffff5f1ffd7g35/7g13/1g81/7g14/7g23/7g31/7g33/7f7g12/bff7fffffff7fff7g46/dffdg40/dff",
  "fffdg12/dg26/dffdffdffdg138/9fffff7f7fffdg47/7ffffdbffff7g12/3fffffffdfff7f3g21/bfffbg",
  "39/bfbg25/bg47/dfdffdg36/7f7fff7g21/ddg12/7fffffdfdffd7f5g21/dfdfffffffffdg29/7ffff5g2",
  "3/5g12/7g277/dg41/5fdg13/bg29/7fffff7g263/"]

/-- Packed bitset 7 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask7 : Nat := sunMask% [
  "fffffdg39/bfdffffffffbbfffffbffffbffdff33g16/7g267/dffffdg40/bfdfffbg18/dg29/dg66/5fff",
  "9g17/bfffbbdfffffff7fffdf7fffff7f17g20/9fdfdd7fffff9g17/bg17/bg10/dffffffbfff9fff7ffff",
  "fffffbfffdf5f5ffd7f7g21/bfffdg25/3g13/5fdfffffffffdfffffffffbfdfffbfffdfffbg11/dfffffb",
  "g21/bffffdffffffbg29/7ff3b5fffffffffbfffffbfdg22/dffffffd7ff7g274/bg15/3g11/7f3fbfbfff",
  "bg31/3g11/7f7g27/7f7g21/7g11/7ff7g38/7g11/7f7g105/7fffff7ffffffff7g20/bfffffff7g33/7ff",
  "fffbfffbg15/bfffffffffbg11/7f7g57/7fbfffffffff7fbg12/bg32/7f7fffffb7g50/7ffff7ffffff7f",
  "77f7g12/7ff7g56/bfffbfff7g21/bfbfffffffff5f1ffd3fffffffbffdbg17/bfffff7g13/1g81/7g14/7",
  "g44/dfffdffffff7g33/3b7g12/bff3ffffffdffff7g46/df9dg24/7g15/9fffff9fffffbfffffffffdffd",
  "7fffdg11/df7fdffdffdffdg138/9fffff7f7fff9fbg41/9fff7ffffdbg17/3fffffffdffd7f3g25/bg39/",
  "bfbfffffffffbg15/bg47/dffffdg36/7f7fff7g21/ddg12/7fffffdfdffdg24/dfdfffffffffdg29/5fff",
  "f5dg22/dg26/dg263/dfffffffffbfbg15/7g13/13bg13/bffbg14/bfbfffffffff7fffff7ff7g260/"]

/-- Packed bitset 8 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask8 : Nat := sunMask% [
  "g45/bfdfffffffffbfffffbfffffff7g334/bfdg103/7g15/5fffdfff1bbg25/7fffff7fffffff17g26/7f",
  "fff79g17/bg17/bfffffff7ffdffffffbfffbfff7fffffffffbfffdg43/9fbg15/3f3g11/5fdfffffffff5",
  "fffffffffbfffff9fffdfffffffbg13/bg33/bg29/7f53bdffffffff7bfffffbfdg22/dfffdfffff7g275/",
  "bg15/3g11/7f3fbfbg35/bg65/3g11/7f77g10/bfffffffffbfffffff3fffffffff3g13/7g77/7g27/7fff",
  "ff7g97/bg23/7g177/7f7ff7g24/7ff7fffffff7g54/7g25/7fffffffff5f1ffd7fffffff7ffdg24/7g13/",
  "1g77/7fff7g29/7g40/7g18/bg14/3b7g15/3fffffff7fff7g74/7g15/9fffffdfff7g15/7fffdg11/df7f",
  "dfffffdffdg24/7ffff7ffbg15/3f3ff7ffffff7f7ff77ffff7ff3ff7g11/7bfbg23/7g27/7g49/bfff7ff",
  "ffdbffff7g12/3g13/bg65/bfbfffffffffbg15/bg25/bg63/5f5ffdg36/7fffffdfdfffffdg33/dg29/5f",
  "fff5g23/7g12/7g13/dg273/bfbg17/7g11/1f9g13/bg15/dg11/df7g269/"]

/-- Packed bitset 9 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask9 : Nat := sunMask% [
  "g12/1g17/3b3fffdfdffdffffff5ffff7df9fffbffffdbf9ffd3bfffffffff73f5ff7ff7ff7b9dffffffff",
  "fdd9fff1f1g15/1g17/bfbfffffdfffffffff1fffbf5f3fff3fffffbf9fbf5f1fffffffffbf9fbf7ffffff",
  "f1fffffffff5f1fffbfdfbg128/bg22/7g10/dffffffd9ffbfffffff7bfffff9fffd7fffff7ffffffdffbf",
  "ffffff7dfffdg12/5g36/b7ff77f77f7ffffff59f19ff99bbffffffffdffbfdb99df7f3ff77f1ff77dffff",
  "7b15g10/99ff5f5fd7ffffff7bfff71f9fdg13/bbbfff5f7fd5ffffff1ffff75b1ff5fbffffbbff9f7f7ff",
  "7ff3ff7bfff9f5f5ff53b3g10/b1ff51f9fd5g12/1d1g15/3f3g16/dffffdf5fffbfffffbf9fff9fdfffff",
  "3fffbd1fff5d5fffbdbg11/3fff1f1g15/3fffdg20/dd7dg14/b73bf7ff9fdbffbfdffffff7f7fffffdfdf",
  "fddffd3b77ffffffff7d5dfd3f5f9dfffffffff7fffddddg15/7fff7f77ffffffff99f9df5953fdffffffb",
  "99bff1bf5ddffffff3f3g11/95fdffffffd999fd1fffdg135/3g15/3f3ff7g20/bfbfbg17/7ffff73f3fbf",
  "7f7ff73f3fffffffff7f7ff7fffff7g30/3f3g22/bbffffbf7ffbbffff3b3fffff3fff3fbfffffffff7f77",
  "ffffffff7bg22/7g17/7f7fffff77g11/7ff7f7g27/7fffff7f7fff7ff7g10/7fff7f7g15/3fbg21/7f7g1",
  "5/7f7fff3fffffffbfffffffff3fffffffbfff7f7fff7f3g11/bfffffbg12/bff7g17/7f3g15/7bfff7fbf",
  "3f77ff3ffffffff7ffff77f7ff7ff3fff7f7ff7fbb7ffffffff7b3bf7ffbg33/7f7ff77f7ff7g12/7f77f7",
  "7ff7ffffffff7f77f77f7ff7ff7fffff7ff7g12/7fffffff7ff7fffffffbf3fffddg15/bf7fffff5ffffff",
  "fff19f3fffb77fd3bf7g14/3fffff3f5fbfffffff3f5fffffffff59dbfd1f7fbdg14/5g21/7f77ffffffff",
  "5fffff5f57f57ff5fdfffffffff7f7ff7fffffdfff5ffff5ff5ffdffffff5f7ff5g12/7bf3f7g18/7fffff",
  "7df7f7g13/df7ff7ff5fff9fb9f7bf3f77ffff7g12/7df7g34/7g15/7b3fffff5ffdfffffff9ff9f7d1fbd",
  "ffffffff9ffd7bffdfff3ffffdff9f7dfffd7d1ffdg12/7f7fffffffff7bfff7fd1g15/3f3ff7dfdfddfff",
  "fff7dffd75b1fb5ffffffffdfdf9b9fdd3f3fffff1f97ffffff3d5ffdg24/7bfbff1f19g20/5ffff5fffff",
  "ff9fdf7f99bff7ffffdb99ffdffffffff3ff73f1ff75d5ffd3bbfffffffff59f9fd1f1ff5ffffff7fffff1",
  "d1fdg13/7f7fffdfdfdfffffff1dfff77f3fb7fffffffd9fbf1f5ff73f3ff77d5fd75d5ff73d1fffffffff",
  "5d1ff7g19/d3g15/bfbfff7f7g12/3ffffffffbffbfdbd9bfdg12/3f1fffdfdffdg12/5f3bfd1f9ffdg11/",
  "75f5dg20/5f5ffdffffff5g11/7ffdfdfffffdg14/dg11/5ffdffffffff5df5dg17/bdf9dg14/bg16/b9f9",
  "9ffbfbbffbfbffffffffbbfbffffffffbdff9fffffffb9fdfffffffffbg137/bf7ff3f3bg14/7f7fff7dd7",
  "dg13/7ff7ffbbf9ffffffff7fdfdf3f3fffbd7f9f7d5g15/79f9ff7f9fbfffffff7ffffffdg16/3bffff7g",
  "11/1fff9fddffbf7fffffb9ffdfbbffdf3fffffbg11/b9g10/5fffff3g125/"]

/-- Packed bitset 10 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask10 : Nat := sunMask% [
  "g12/5g17/7fffffdffffdffffff5g341/7g10/dffffffdg11/7g11/7fffff7g73/7fff7f77ffffffff5fff",
  "dfff9fbg21/bfff7fffff7fffffff17g14/df5fd7ffffff7ffff71g17/bfffffdfffddffffffdg10/dffff",
  "ffbfffbg13/bfffdf5g23/9fffd5g12/1f3g15/3f3g23/5fffbfffffbfbfff9fffffffbfffbfffffffdfff",
  "ffbg15/bf1g15/7g25/d7g20/7ffbfdg12/7fffffffffdfffdfffff7g17/5f9dg254/3g15/3f3g25/bg19/",
  "7fffff3g65/3f3g33/bfffff3f3fffffbfff3g13/7g53/7fffff7g17/7g27/7fffff7g299/7f7ff77ffff7",
  "g18/7ff7g10/7g17/7g23/7ff7g48/5fffffff7ffdbg17/7fffff3g13/5g15/9fffbdg36/7ff7g20/7ff7g",
  "11/7g14/7g35/7ffff7g29/7g18/7ff7ffffffff7ff3g58/7g15/7fffffff5ffdg10/dfff7fbg13/7fffdg",
  "11/df7g35/7ffff7ff3g15/3f3ff7dfdffdffffff7ffff7ff1ff5g12/bfbfff3fbfffffffdfffffffff5g2",
  "7/7g29/7ffff7g14/bfff7ffffdbg17/3g13/bg17/7ff5g12/dg23/dfdfdfffffffdfffffffbg13/bfbfff",
  "ffbfbfffffffdfdfdfffff9g57/7f7g45/7fffffdfdg38/75f7g83/5g273/bfbg17/7fff7fffdg19/bg15/",
  "df3fbfffffffdf7g25/9fbg241/"]

/-- Packed bitset 11 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask11 : Nat := sunMask% [
  "g12/9g23/dffffdffffffdg11/bfffffbffffdg24/bg17/bg286/dffffffdfffbg18/dg96/dfff9g17/bff",
  "fbg23/bg33/9fdg15/bfffffdffffdg17/dffffffbfff9g19/dfdffdbg17/bg19/dg15/bfbg23/dfffbfff",
  "ffbfdg11/bg11/dfffbfbg15/bg17/bg45/bffffffdg29/dbg17/bfffbg255/bg15/bg341/bfbg63/bg37/",
  "bg35/bg65/bg171/bg17/dg10/dbg17/bg17/bg37/dg33/dfffffffdffffffffdg24/dffffdg94/dg87/df",
  "fdg10/9fffffbfffffffffdffdg23/dg156/9f9g21/dffffdg14/9ffffffffdbg25/dffdbfbg33/9f9g23/",
  "dfdg15/bg11/dfbfbg17/dfdfffbfbg92/dg18/dfdffdg62/dffdg29/dg300/bg47/bg17/bg13/dg25/bg4",
  "9/dfff9fffffbg11/dg169/"]

/-- Packed bitset 12 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask12 : Nat := sunMask% [
  "g12/bg17/bfbfffdfdffdffffffdfffffdfffffbfffffbfdffdbg35/dfdfffff9g15/bg41/dfffffbg11/d",
  "g41/bg173/d9ffbffffffffbfffff9fffdg42/dg137/bfffdg13/bbffffdffffdffffffdfffffdg11/bbff",
  "9g19/dffffdbbg16/bfffddg14/dg15/bfbg16/dffffffdfffbfffffbfdfffffdfffffbg10/ddfffbfbg11",
  "/bfffbfdg137/dg34/9ffffddg10/b9dfff9g25/bfffffffffdb9fff9g139/bg15/bfbg27/bg35/bfbg51/",
  "bg35/bbg12/bg28/bg528/dfffffffffd9g10/bbg34/bg12/9dfff9fffbdg14/dg33/dfffffdfdffffffff",
  "dg24/dffffdg12/dg81/dg98/bffbfffffbg75/9g15/bfbfffdfdffdg12/df9g11/dfff9f9ffdbfbg15/bg",
  "35/bg36/bg15/dbffffdg18/dffffdbbg11/bffffbg17/bf9fdg21/dfffffffffddffffffbfbffffffffdd",
  "fbf9fdg15/dddfffbfbg11/9g23/bg15/bfbg27/bffffdg24/dfdg15/dfffff9f9ffdg38/dffdg21/dfdg4",
  "4/dg25/dg35/9fffffbg193/bg24/ddg22/bfdg14/bg12/ddg16/dffffffffbg32/bg23/dffbg38/bg10/d",
  "g131/"]

/-- Packed bitset 13 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask13 : Nat := sunMask% [
  "g12/bg17/bfffffdffffdffffffdfffffdfffffbfffffbg17/bg47/bg35/dfffffdfffffbfffffbfffffdg",
  "11/bg29/bg173/ddg11/bfffffbg17/dg65/bg16/dfffdfff9fbg21/bfffff9ffffdfffffbbg15/dfdfdg1",
  "3/bfffdg13/bfffffdffffdffffffdfffffdg11/bfffbg13/bfffdfdfffffbg17/9fffddg12/bd9g15/bfb",
  "g16/dffffdfdfffbfffffbfffff9fdfffffbfffbddfffdddfffbfbg15/bf9g40/ddg26/dbffbg16/dfdffd",
  "ffffbbg35/ddg34/dffffddg10/bbffffdg11/bg13/bg15/dg139/bg15/bfbg23/bfbg25/bfbfffffffffb",
  "fbg82/bffffbbffffbfbfffffbfffbg528/ddg23/dfffffffffddg36/dg27/dffffdg157/dg17/dg11/bfb",
  "bffffbg100/bfbg21/bg53/dg15/bfbfffdfdffdg10/dfdf9g21/bfbfffffbfdfffffffbg72/dg15/dbg17",
  "/bfffffddffffbbg16/dg17/bd9fdg31/ddffffffbfbg11/bf9fdfffbfbfffffdfdfdddfffbfbg34/dbg15",
  "/bfbg27/bffffdfffbg14/bfbfffdfdg113/dg285/bfbg22/ddg21/bbg12/dfffbfbffffdffdffddg25/bg",
  "14/dg17/bg22/ddffbg38/bg142/"]

/-- Packed bitset 14 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask14 : Nat := sunMask% [
  "g12/1ffbg14/1ffff99ffffdffffff5fffffdffffd3ff3ffbff3fffffff5fffffb3ffff7fffff7ffffff1f",
  "f3f1g24/9g17/9f9fffbf9fbfffffff5fffff5f1fff7fffffbfbfff5f1fffffffffbf9fffffdfffff5fff5",
  "f5fbfffffffbfdfbg10/7ffdffdg14/7f5ffd7f77f7g30/5f5ff57g11/dfdffffffffddfdddg43/5f3ff9f",
  "fdff9g12/7f7fbb7fffffffbfff7f9ffb7fbffb7f1ffbdfdfffffffff5f5fbfffffffffbg35/5ffb5f15b7",
  "ffffff5fffdfdf1fb3g18/7fbffb7f1ff75ffff7ff1dff7f73b3ffffffdfdfdg12/71fffdg13/9fffff1ff",
  "f91ffffffdfffffdffff5bffff3bfffbf5fffd33ffffbbfffd35ffff7fffffb9fff99ffffff9fffd9g12/1",
  "f3g15/1f1fff9fff9g13/5f5fbfbffbffbfbfbf9f9fdfffbfffbf5g11/bfff1f739fffffffbf9bg37/9ffd",
  "f9bg10/dg10/bf9bffbffffffffbfffffbfdfdbffdfffffdffdbfff99g21/7f7ff7dg14/3f5ff13f37f7ff",
  "fffffffdf75f7ff17ff5f7g18/3ffff3ffffffff9df91fddf9ffffff9ffff9g134/7g15/7f7g45/7fffff7",
  "f7g15/7f7g24/7g20/3f3ff3g27/7f7bfffff3f3ff37fbfff3ffff3ffffffff7fff3ff7f3g24/7ffbg16/7",
  "ffbff7g15/7f7ffb7ffbfbg11/bffffff7ffffb7f7ffffffffb7ffbg11/bg272/7f7ff77f57d7g10/df7f5",
  "ff77ff7f7ffffff7fd7d77fffffff7fdfffdg11/dg11/dg41/3fbfffffff5fffffdf7ffd3g23/3f1ffbfff",
  "fffff1fff1f5fbfffffff9fbfb9g14/7g21/7f77g16/7fff7ff7g11/7g14/7fffffff7fff7ff7g44/5ffff",
  "7fffff3g17/77ff5ffffffbf7ff7f37fffffffffdg12/bg12/dfff9g12/7ff3fdg13/7ffff7ff1ff1g10/d",
  "77f1fb1ffffffffbfff7fffd9ffbffb7f7fd37ffff7ffffff7ffff3g23/7ffbg15/3f3ff39f9ff9ffffff7",
  "fffd75f1ff1g18/3fbfffff1fd3ffffffff5fff5fffddg63/dffffbff33ffff1bfbbg14/3f3ff3ff7ff7ff",
  "bff91f79f9ffffff9fbbf9g12/dfffdg13/df5fff9f9f9fffffffdffff7df1fb7g10/bf9f5fd7bfffffff5",
  "fd7df5ff7ff9fffdf5ff7ffffff9f9f9g10/7f75f7fdg13/dfdffd7f77f7g11/7fffffffff5f5fff7g14/7",
  "f7fdfdfdfffffdffdff7dd5g21/7f75f7dg20/7f77g13/7ffffff7ff9f3ffb3g14/7f9g11/1fffdfd9fbff",
  "ffffff9ff9g12/bfffdg19/bffdbg10/dffffffbffffbffffffffbfdfffbfffffffffdfffdfffffffffbff",
  "99g145/bfbfdg15/5fff7fdfdg13/7fffffbg13/dfdf3fbfff3f5fdf7g11/7fff9fffffffff9fbg130/7ff",
  "3fbbg14/dfdffd1f9d9dg14/7fffffffffbff3bf7f15dfffffffff5fdf5g11/1f71ddg12/"]

/-- Packed bitset 15 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask15 : Nat := sunMask% [
  "g36/9ffffdg18/7ff7fffff7g14/bffff7fffff7ffffff7ff7f7g44/9fffff9g17/3g11/bfffff1g17/dff",
  "fff5fffff5g11/dg12/7g28/77f7g30/5f5g29/dfdg43/df3g23/7fff7fffffffbfffff9fffffffff7ffff",
  "bg12/7f5g47/5ffb5f17ffffffff5fffdfff1ff3g24/7g13/dfff7f77ffffffffdfdfdg12/7g18/dfffff9",
  "fffddffffffdg10/dffffffbfffff5fffdfffffffbffff7g16/ddffffff9fffddg30/5f1g23/5ffffffbff",
  "bfffff9f9fdfffffffbg19/77dfffffffbf9bg40/dfdbg23/9g18/bffffbffffffffdg51/7ffff73ffff7g",
  "11/7fffff37g23/7ffffbg11/bg12/dffffbg150/7g121/3g30/7ffbfffffffbfffffffff3ffffbfffffff",
  "f7fff7ff7g52/7g20/bfffbfbg18/7ffffbff7ffffffffb7g14/bg272/7f7ff7g24/7ff7ffffffff7ff7g8",
  "2/bfffffffff5fffffff7ffdg24/3ffffbffffffff5fff7g11/9fbff9g36/7ff7g20/7ff7g11/7g26/7ff7",
  "g44/dffff7fffffbg17/7fff7g37/bg48/7fffffff1ff9g14/1ff9ffffffffbfff7fffdg25/7g28/7g18/7",
  "f3ff39f9ffdffffff7fffd7ff1ff1g29/7ffffffff5fff7fffddg72/7ffffdbffbg14/3fffffff7ff7ffff",
  "fd7f7ffdg11/dg38/bg17/3ff7g12/bf7g17/7ff7g11/7ffffffffbg35/dffd7f7ff7g11/7fffffffff7ff",
  "fff7g28/dffdff7ff5g23/7g51/bfbffb3g28/5fffffdg51/bg26/bffffffffbg33/dg165/7fff7g65/7g1",
  "3/bg159/9f9fdg33/dfdg43/"]

/-- Packed bitset 16 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask16 : Nat := sunMask% [
  "g12/dg17/7fffffdffffdg18/7g28/7fffff7ffffff7ffff7g44/bfffffdg17/3g11/bfffff1g17/dfffff",
  "5fffff5g13/bg162/dg18/7g11/7g29/7g49/7fff5f57ffffffff5fffdfff1fb7g24/7ffff77fffffff9ff",
  "f7f77f7ffffffdfdfdg12/79g17/bfffffdfffddffffffdg10/dffffffbfffbg13/bfffd7g17/dffffff9f",
  "ffddg12/9fbg15/3f3g23/5fffbfffffbfffff9f9fffffffffbg13/bg15/bf9g41/dfdg22/bfdbg21/dfff",
  "dg57/3fffff7g47/7g17/7g11/9g155/7f7g69/7f7g45/3f3g33/bfffffff3fffffffff3g13/7fff7ff7g5",
  "2/7g17/7g27/7fffff7f7fffffffff7g287/7f7ff77ffff7g18/7ff7ffffffff7g85/7fffffffff5ffffff",
  "f7ffdbg23/3g13/1fff7f5fffffffff9fbfbdg36/7f77g16/7fff7ff7g11/7g14/7fffffff7fff7ff7g49/",
  "7fffff7g17/7fff7ffffffbg79/7fffffff5ffdg14/5fbdg12/7fffdg11/df7g11/7g28/7ffbg15/3f3ff7",
  "dfdffdffffff7fffd7ff1ff5g29/7ffffffff5fff7ffffdg68/bfff7ffffdbg17/3fffffff7ff7ffbffd7f",
  "7g14/dg32/7g23/3fb7g10/bfbf7g14/7ff7ff7ffbfffff7ff7g48/7f7ff7g11/7g30/7fffdfdfdg11/7ff",
  "5g23/7dg85/5fffffdg14/dg252/bfbg17/7fff7fdfdg19/bg13/dfdg11/df7g11/7g13/9fbg241/"]

/-- Packed bitset 17 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask17 : Nat := sunMask% [
  "g30/3fffffdg11/5fffffdfffff3fffffbg17/3g17/5g47/bg17/5fffff5fffff7fffffbfffffdg11/bg17",
  "/5g11/bg155/7f7ffffffffdg12/7f7fff7g13/9fffffffff7f1ffbffdfffffffff5f5g11/bg35/7ffbff5",
  "7f7ffffff5fffdfff9g27/7f1g15/7f77ffffffffdfdfdg12/73g17/bfffff5fffd5ffffffdfffffdg10/b",
  "bfffffdfffdbffffffbfffd7fffff7ffffffdffffdffffff9fffd9g12/3f3g15/3f3g21/5f5fffbfffffbf",
  "ffff9f9fffffffffbfdg15/5f7fffffffffbf9bg40/dfdg24/9bffbg16/dfdg45/7g17/7ffb7f7g15/5g29",
  "/3ffffbg11/9dfdffdffffffdffff9g134/7g15/7f7g51/7f7g15/7f7g24/7g22/3ffbg27/7ffbfffffbf3",
  "fffffffff3ffffbffffffff7fff7ff7g46/7ffbff7g15/7f7fff7ffffbg11/bffffff7ffffbff7ffffffff",
  "bg15/bg272/7f7ff7ff7ff7g14/7fff7ff7g11/7g10/7g71/7fffffffff5fffffff7fff7g23/7f5g11/5ff",
  "f5f5fffffffffdffffdg36/7ff7g20/7ff7g11/7g26/7ff7g44/7ffff7fffff7g18/7ff7g11/7fbg56/3g1",
  "5/7fffffff5ffdg10/df7f1g31/dbg12/7g28/7g18/3f3ff3dfdffdffffff7fffd75f1g29/1fd7ffffffff",
  "5fff5ffffdg72/7ffffdbg17/bf7ff3ff7ffffffff97f7fffffffffdffffdg32/7g15/dffff7df1g15/9f5",
  "g11/5fd7ff5ff7ffdfffdfdff7g24/7f7g21/7f7ff7g21/7fdfff7g14/7f7g17/7ff5g23/77f7g23/77g13",
  "/7ffffff7ffffbfff3g16/dg11/5fffffdg27/bg59/bg15/dg163/bfbg17/7fff7fdfdg13/7fffffbg23/3",
  "f7fdg13/7g13/9g243/"]

/-- Packed bitset 18 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask18 : Nat := sunMask% [
  "g30/dfffff9g11/dfffffdfffff3g23/3g17/1g47/dfffffbg17/5fffff7fffffbfffffdg11/bg17/5g11/",
  "bg14/7g62/df5g17/dffffffffddfdg45/dffffdffdff9g12/7f7fff7fffffffbfffff9fffffffff7f1ffb",
  "ffdfffffffff5f5g47/dffbff1ff7ffffff5fffdfdf1g27/7f1ffffffff7ffffff7f77fbffffffdfdg14/7",
  "7g17/dfffff1fffd1ffffffdfffffdfffffbffff3bfffffdfffdfffffffbfffd7g12/9ffff9ffffff9ffff",
  "9g12/7f7g15/df9fff9g17/5f5fffbffbffbfffff9f9fffffffffbfdg15/1f77ffffffffbf9bg37/9ffdfd",
  "bg23/9bg19/dfdfffffffffdffdbffff9g26/7g17/dffb3f3g15/7g29/3ffffbg11/9g17/9g204/7g17/7g",
  "26/7g22/bffbg27/7f7bfffffffbfffffffff3ffff3ffffffff7fff3ff7f3g50/7g21/7ffffbg18/7ffffb",
  "ff7ffffffffbg15/bg298/dfff7ff7f7fffffffff7dfffffffff7fdfffdg23/dg51/5fffffff7fff7g23/7",
  "f5g11/5fff5f5g14/dg36/7g23/7ff7g38/7ff7g44/dg32/7g24/dg12/bg29/7ff7g23/1ff1g12/7f1g11/",
  "bg19/d3fffff7ffffff7ffff3g23/7g20/bffbbfbffbffffff7ffff77f3g29/3ff7ffffffff7fff7g77/3f",
  "fff1bg17/bf7ffbff7ff7fffff97f7fffffffffdffffdg48/dfffffdf1g15/9f5fdg15/5ff7ffdfffdfdff",
  "7ffffff9f9g15/7f7g15/dfdffd7f7ff7g21/7f5fff7g34/7ff5g23/7g26/7g14/7fffffffffbf3ffb3g16",
  "/dg11/5fffffdffbffffffff9g39/bg26/bffffffffbfdg17/dfffffffffbg173/7g17/7fffffbg23/7g17",
  "/7g13/bg243/"]

/-- Packed bitset 19 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask19 : Nat := sunMask% [
  "af99f8ffffff8f9988677f6645554423b322439f60815101017f170591f189f98f8d99f801110f015182ff",
  "ffff677766011500ffffff0111102f3f22g120/899bc8455fc48f9b884d57c601139f23b3fa4117c401138",
  "1017f9395938023f7a2999bf909138c011388ffffff4d77ccf5f7d4ffffff851f902f3fafb9fdbd51ff39d",
  "ffdfd55f57d11f53d33f33b19fff919f33911ff3bffffff11f1b999f9f91ff13d15f139ffffff55f5fd55f",
  "57dffffff1ffd3b3fffbbddddfdd99f999f9999555d5511f11137b33333377f11f11f117f13151191fffff",
  "ffdf9f9111115g12/7555f51b1515ffffff9f9999ffbf738bcfc8434f188fdf88474fcc175f1923ff2a175",
  "f59037f0b236f1f0f5f88f7ff2a8bcff9a37f2ef34f08ffffff575f5d1f7f19ffffff034f18bfff7ba9ffa",
  "a654f46efdfce654f46210f4f23af22210f42f11f03657ff7a57f92a9ff02a98ffa21ff862f0f02ffffff6",
  "54f46a98f8ag12/2f2f2289f9d8f1ff8f8ff98945f5c409f98067f7e601f7f011f191f5fff78dfb8849f19",
  "099f9fa01f18441f18fffffff45fdc401f580ffffff01f1902fffb3fffffffdcfcdff9999cdcdcd898f89f",
  "bffabcdffed89f9ad89ff9b8d99fdffffff89f9f989998dcffdddffffffedddcff98fc9ffffffababbbafa",
  "fabcfcfcecfcfccefffeecfcfcc4f4f5c6fef6e4f4f4ccf5f4dffffdfcf5fcf5fff5dcfcffcefff6e4f6fc",
  "cg12/cf4f4cg12/6f7f6e898ff8c98f888f9f89454fc4232f2223aff2010ff0011f0101ef1f475fc401ff0",
  "0cdfffc09ff04018f00ffffff554f4c012f00ffffff050f142fff22abbbfa633ffffffdfc4f55f41111f02",
  "3b3f2819ff00391f9817fff0511f101fff48999f88999fcf111f1ffffff4555f4131df0ffffff2333f22f3",
  "ff2cfdddccdcfcccfddccffffffcdcdcd67e76e67676e45f54ff56f5f6777eec5f54cffffff55dd5d55555",
  "dffffff57f54cf5c54cg18/a9c9bff16f2fafd9af67677f23412fffffff2147ff39f12f317f3f2551efb9f",
  "9afa9c9ffffffff21f12fffffff75557fa9ffafffffff21413fffefafefeffeebaffaefbbba6767f663633",
  "363af3a63ff7263b333ebefbb6ff3b363f332ebabfa63733f636332ffffff6f6776632732ffffff632732f",
  "fffffabbbeaf9fff8cf9fd8cdcddc01014137a36201ff40051541016fdb8511c045f544ababfa431144g12",
  "/676767050540ffffff11f1502f2f628f8f8c410f00cfffcc454f4405ff0023af23810f40811f01117f1f0",
  "71f9409ff00c98ff8011f0f010f00ffffff454f4601ff00fffffff10f10g13/18f00ff998845cf4c41850f",
  "ffffff63af62c999cb45ef174f918f45f100c9f9f8419124f3a322fffffff5f554418500ffffff5191916f",
  "af228d898841cf01ffffff4fc54411910027a32f2197c805910101efff27bfaa3bf322cdcdfc239104f181",
  "40ffffff55d5ff55df55ffffff45c554ffffff898d88g12/45454c0f011823af2aff07c8095109c9ef9b27",
  "3faa11f1198f89f81f110f01012cffffff45c5fc010f08ffffff1111192f2f2a8989d8f16f408f99f8ffff",
  "ff8989c823ab6b898fc8ffffff23eff31511d1ffffff898df88999cd050140ffffff454f44010540ffffff",
  "0521502f2f628f89894f2f118f9f996f454f8f99f9ffffff0fa749cfddcd0f6ff30f1b814ff5458f89f9ff",
  "ffffff0121ffffffffcdcd2f2733ffffff1ff1192f2f2faf899acf8f9a8f9b9aefeffe8f899aeffffeafaf",
  "da8f999bffffff8f999b8ff99a8f89fa8f999ecfcddeffffffcfcdde8f8ddaffffff8f8b9affffffcdcdcc",
  "c10f48ffb98f65454f05f10823a32a410f48ffffff276f3b171ff989f988898ff8ffffffc5454cffffff45",
  "4d4d010508ffffff09011c2f2f2befcdfcefcfffffddfc6f4ff4f745f4ffffffefcffc67f5f5676fff6755",
  "f4f7f5f4effdfce755fcf745f4ffffff7755f76745f4ffffff6745f46f7fffbff999ffff1fbff99f7ff555",
  "3ff5137fffb33ff751bff99f3fff933ff1b13ff111fffffd3ff115fffdddffffff7ff5553ff513ffffff3f",
  "f311ffff3389a9ff492ff08f99f84d45f42111f43fb3f31117f38111f5016ff3273bf201f9f0b989f88999",
  "fc8989faffffff65c5f4010df0ffffff450ff82f2ff2899df8f5df64afbbaa47556401312063b322011760",
  "011339017f330531a011f1209f9dfb0311a4111135ffffff4555f411f520ffffff3111712fff228d8f8847",
  "4f448f9f8945cf44014f0123ef2223ff62455f45416f9f051f8001ff0489fffe019f0f0b0f00fffffff54f",
  "44030f81fffffff10f18afafag121/"]

/-- Packed bitset 20 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask20 : Nat := sunMask% [
  "8f99f8ffffff8f9988677f6645554423b322011740011101017f130511f089f98f8999f801110f011100ff",
  "ffff677766011500ffffff0111102f3f22g120/899b88455fc48f9b884557c401138f23b3f20117c001138",
  "1017f9305138023f3a2999bf9011384011380ffffff4557c4f5f7c4ffffff011f902f3faf99f9b951ff39d",
  "ffdfd55f57d11f13933f33b11ff7911f13911ff3bffffff11f13999f9f91ff13d11f139ffffff55f5fd55f",
  "57dffffff1ff1393fff3bddddddd99f999f999955555511f11133b33333377f11f11f117f13151191fffff",
  "ff9f9f9111115g12/5555f5111511ffffff9f99993f3f338bcf88434f088fdf88474f4c135f1923ef2a135",
  "f59035f09036f1b075f88f3ff2a8bcff9237f2ef34f08ffffff575f5d1f5f19ffffff034f183f7f3ba9ff8",
  "a654f46efdfce654f46210f0f23af22210f42f11f03656ff7251f8221ff02a98ffa21ff062f0f02ffffff6",
  "54f46a98f8ag12/2f2f2289f988f1ff8f8ff98845f5c401f18067f7e601f7f011f191f5fff78df98801f18",
  "089f9f801f18401f18fffffff45f5c401f580ffffff01f1902fffa3fffffffdcfcdff9989cdcdcd898f89f",
  "bafabcdcfcd89f98989ef9b8d99f9ffffff89f9f989998dcffdcdffffffcdcdcdf98d89ffffffababbbafa",
  "fabcfcfcccfcfccefffeecfcfcc4f4f4c6fef6e4f4f4c4f5f4dffffdf4f5fcf5fff5dcfcffc6fff6e4f4f4",
  "cg12/4f4f4cg12/6f6f6e898ff8c98f888f9f88454f44232f2223aff2010ff0011f01016f1f455fc401ff0",
  "0cdfffc01ff04010f00ffffff454f44010f00ffffff010f102fff22abbbfa633ffffffdfc4f55f40111f02",
  "3b3f2011ff00111f1017fff0511f001fff08999f88999fcf111f1ffffff4555f40115f0ffffff2333f22f3",
  "ff2cdcdcccdcfcccfddccffffffcdcdcc67e76e67676e45f54ff56f5f6777ee45f54cffffff55555d55555",
  "dffffff45f54cf5454cg18/a9c9aff14f2fafd9af67676f21412fffffff2147ff21f12f317f3f2551afa9f",
  "9afa9c9ffffffff21f12fffffff75557fa9fdafffffff21413fffefafefeffeebafbaefbbba67677663233",
  "263af3263ff72633333ebefbb67f3b263f332ebabfa63333f632332ffffff6f6776632732ffffff632332f",
  "fffffababeaf9fff88f9fc8cdcdcc01014023a36201ff40011141016f530511c045f544ababfa011144g12",
  "/676767010540ffffff01f1502f2f628f8f88410f00cfffcc454f4401ff0023af22010f40011f01117f1f0",
  "51f8001ff00898ff8011f0f010f00ffffff454f4401ff00fffffff10f10g13/18f00ff998845cf4441810f",
  "ffffff63af62c9998941ef134f918f41f100c9f9f8419104f3a322fffffff5f544418500ffffff5191116f",
  "af22898988418f00ffffff4fc54401810023a32f01874001910101efff27bfa223f322cdcdfc019104f181",
  "00ffffff55d5ff55df55ffffff45c554ffffff898988g12/45454c0f010823af2aff074801110989ef9b27",
  "3faa11f1198f89f80f110f010108ffffff4545fc010f08ffffff1111192f2f2a8989c8f10f408f99c8ffff",
  "ff8989c823a362898fc8ffffff236ff31511d1ffffff8989f88999cd010140ffffff454f44010540ffffff",
  "0101502f2f628f89894f0f018f9f894f454f8f89f9ffffff0f0741cfddcd0f6ff30f11814ff5458f89f9ff",
  "ffffff0101ffffffffcdcd2f2723ffffff0ff1112f2f2f8f899acf8f9a8f999aefeffe8f899aefeffe8f8f",
  "da8f999bffffff8f999b8ff99a8f89fa8f999ecfcddeffffffcfcdde8f8d9affffff8f899affffffcdcdcc",
  "410f08ff998f45454f01f10823a32a010f48ffffff236f3b151ff989f988898ff8ffffff45454cffffff45",
  "454d010508ffffff0101182f2f2befcdfcefcfffefddfc674ff4f745f4ffffffefcffc67f5f5676fff6755",
  "f4f7f5f4efcdfc6755f4f745f4ffffff7755f56745f4ffffff6745f46f6fffbff9997fff1fbff99f7ff555",
  "3ff1113fff333ff751bff99f3fff133ff1913ff111fffffd3ff115fffdddffffff7ff5553ff511ffffff3f",
  "f111ffff338989ff410ff08f99f84545f40101f03fb3f31117f10111f1016ff32733f201f1f08989f88999",
  "fc8989f8ffffff4545f40105f0ffffff010ff02f2ff28999f8f55f64afbbaa45556401112023b322011760",
  "011121017f330511a001f1209f99f9011124111131ffffff4555f401f520ffffff1111312fff22898f8845",
  "4f448f9f88454f44010f0023af2223ff62455f45016f1f051f8001ff0089fff8011f0f010f00fffffff54f",
  "44010f01fffffff10f10afafag121/"]

/-- Packed bitset 21 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask21 : Nat := sunMask% [
  "fffffdfffffffffddfffffffff7ff7f3bg10/9fbddff7f5ffff3fffbf9ffffbffdf7315ff9fbfffffffff7",
  "7f7ff9bddfffffffff3b5g134/77g21/bbbfffffffff33b3b7fffffffffbbf3bf7f7bfffffbfbbbfbbbbg2",
  "6/bf3fb7g11/df3g26/3fffffffd9f33fd9ff3g10/7fdf9fffddff13ffdfbg14/d5f57dffffffdffd3g127",
  "/9fdfdd7fffff9fdf9fffffffffdfffbfff3fffffff1f7f1f3f7f5ffffffdffffffbffffdbf7f3fffdffdf",
  "fffff5f5f5d1f7fdg11/3fffffffbfffbfffffffffdfdfffffffff5fffb3g11/11f1fff7fffffffffbffff",
  "fbf9fff3bff9fff9fffffffff755f5fb9bg25/ddfffffffffd9g26/9f395fffffffffbbffbf9fdfffffffb",
  "f1g15/dffddfbf7fffffffffbf99g127/dfffdg47/dfffffff7g17/dg41/dffffdfbbfffdf9g15/b3fff7f",
  "fffff3b1f759bfffffffff57g10/dffffffdffffdffffffdfdffd577f7dffffff7f5f77g12/7f7g33/5ff5",
  "g11/dg14/dffdffffdffdffffff5f5ffd7f7g23/dfdfffffffffdddfffffffffdfffffff7fffffff7ff7ff",
  "fd7f7ffff7fffffdfdffffff7fffdg13/7fff7dfdd55dg18/bfdffff77fffbfddbfffffffff7g15/7df13f",
  "bdffbffff5ffbff9ffbddfffffffffbffbffffffff775f7g13/3fdf3g15/bg17/7fffffbf3fffffff7bbf7",
  "7fbffbffff3ff7ff3f7fbg22/7f7fff73b7ffffffff73bf37g37/7ff77ffffff777f77g12/7ff7f7ffffff",
  "f77g16/7ff7g14/7ff7fffffffbfffbf733fffdfffdg13/bfbf3fffffff911f3d39ff1ffffffdbbffffff9",
  "ffdffffff999ffdg12/93ff5dfffffffb9f1g14/bbfffff9f9fffffffff9g15/dffbdf5fffffffffbf7fff",
  "fdfffffdf3b1g15/5ff7d51f57dffffff5b999g13/73fff7g17/7f7ffbffffffff7f535g12/3bf7f7fffff",
  "dfff51ffbg16/57ff5dg18/dfdfddg25/7ff7fffffffddf75ffdffdg10/5fdffdffd7f777fdfdfffffffff",
  "55dffdd5df7dg138/9fffff7f3fff9f9f9g27/dfddff7ff7ffffbf7ffff5bg13/bg11/dfdd3f3f7fffffff",
  "3fff1fffffffbfff9fffffff9f9f9fffffffff9g17/bfbg21/9fffbffbg14/dfdfdg13/9f9f9fffffffdfd",
  "fddf33g39/3fff3g13/bfbffdffffffdddffdffffff55df5d111d7fffffff1b191fffffffffdg11/dg11/5",
  "ff7g12/77fff57f7g12/dfdfffffffffdg14/7f5ffffffdfdffffff777ff7g248/dg31/7fffffff3f537fb",
  "fffbfffffff3ff1ffbfdfff3ff3bfbfdbffffffff7fdfff3ff57fffffff3f597fffffffbfffbf77ffff9ff",
  "f9g13/b3ff3fffffff77ffff79ff9fffffbf7ffffff9fffffbffff9bg11/5ffdff3ffdffffffff3ffbg127",
  "/"]

/-- Packed bitset 22 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask22 : Nat := sunMask% [
  "fffffdg41/dff7g17/bffdff37g16/7g17/bg137/7g33/7ffff7g12/3fffffbfffffbfbg33/bf3fbg12/dg",
  "36/dfffbfdfffbg10/7fffffffdg40/bg127/9fdfdd7fffff9g17/bg11/5fff9fbfffdg13/bfffffbf7fff",
  "fffffdg12/3f7fdg11/bg37/bg13/1f9fff7g15/bf9fff3fffffff9fffffffff7f5fffbfbg26/dg40/b5g1",
  "7/dg174/dfffdg55/7g17/dg41/dg13/bg15/bg11/7f1fff9g11/7g17/dg11/dfdfff7f7fffffffff7f7g1",
  "5/7f7g33/7g47/7fffff7f7g111/7g31/dfffff7g33/7fffbfffffbg37/7f7g15/7fffbg39/bfffffffff7",
  "fbg45/7f7g17/bff7g41/7ffffff7f7ff7g12/7ff7g60/bf7f7g23/bfffffffffdf1ffd7g29/df9ffdg26/",
  "bg51/dfffdf5g11/7ffffdfffffdfff7g19/dg12/7g22/7g35/7g12/bff7fffffffdfff7g24/dg21/dfddg",
  "40/dfffffdg12/dffffff7fffffffdfffffffff7fdffdffdg141/9fffff7f7fffbfbg29/dfddff7ff7ffff",
  "ff7ffffdbg25/dfff3f3fffffffff3g11/bfff9fffffffdg31/bfbg25/bg35/bfbfbfffffffdfdfddg42/7",
  "g22/dffffffdfdffdffffffdfdffd7f5g23/dg44/d7f7g39/7f5g15/7ffff7g248/dg41/dg15/bff7g14/b",
  "fdfffffffff7fffff7g11/3f7g249/"]

/-- Packed bitset 23 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask23 : Nat := sunMask% [
  "g15/dg31/dg13/bfdffffbffdffbg292/bg26/bfffffffdbffffdg22/dffffbg309/dg16/b9g23/9ffffbf",
  "fbfffdg11/dg395/bfffdf9g15/bbg10/bb9ffddg22/dffffffdg11/dfdg107/dffdffffffffdffdg39/dg",
  "47/dfdg106/bg75/bg23/bg11/bg227/bfbfffffffff9ffdg20/9ffdffffffff9ffdg43/bbfffff9g11/dg",
  "15/dfffffdg16/dfffffffbg17/dfffdg71/dg12/bg10/dg113/dg14/dfffffffffdddffdg158/9g29/dff",
  "dg17/dg26/dg39/9f9g11/dg17/bg27/bg118/dg18/dfdffdg71/dg15/dg28/dg309/bfdg15/bffdffbfdf",
  "ffbfffbfbg13/dg267/"]

/-- Packed bitset 24 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask24 : Nat := sunMask% [
  "fffffdg37/dfffdg13/bffffffbffdg38/bg254/dfbg34/d9ffffdg16/dfdfffdg168/dffffdg10/bg54/d",
  "ffffffffdffdffffffdfdffdg16/bg33/dg16/99g15/bfffffff9g11/9g11/dg387/dffffdfbbfffff9g15",
  "/bbg11/b9ffddg22/dffffffdffffdffffffdfdg17/dg131/dg12/dg49/dg54/bg42/dffffffffbfffffff",
  "bfffffbg11/bg33/bg15/bg23/bg19/bg56/bbfbg127/bg29/bg12/9fffdffffbfffffffbbffffffdffdff",
  "ffffb9dffdg25/bdg23/dg11/dg15/dfffffdg16/dg25/dfffdg12/dfddg68/bg10/dg91/dg27/dffffffd",
  "fdfffffffffdddffdg144/bfffffffbfffffbfbg41/bg21/bg39/bg11/9f9fbfffffffff9g17/bg23/9g21",
  "/dfdg15/df9fffffffffdfdffdfbbg43/bg13/bfbffdffffffdfdffdffffffdfdffdg12/dbbfbg54/dg15/",
  "dfdg26/dg269/dg41/dfffffffbg10/dffbfdfffffffffbfdg11/dg17/ddg24/bg14/bg20/bfffffbfffff",
  "fff9g10/dbg11/dg17/bffbg127/"]

/-- Packed bitset 25 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask25 : Nat := sunMask% [
  "fffffdg41/dg20/bffdffbg290/dg36/dfffbfdfffbg18/dfffdg20/dffdfdg138/9fdfddffffff9fdg15/",
  "bg15/bfffffdg13/bffffdffffffffdffdffffffdfdffd9fffdg33/dg15/bg13/dfdg21/9fffffffdfff9g",
  "11/dfffbfbg26/dfffffffffdg30/bdg10/bffffdfdg294/dffffdffbfffff9g15/bg13/9ffddg22/dffff",
  "ffdg11/dfdffddffffdg258/bfdg11/dg31/bfffffbg13/bfdfffffffffbg13/dg35/bg23/bg11/bg53/bg",
  "141/bfffbfffbg21/bfbfffffffffdf9ffdg11/dbg17/9ffffdg12/9ffffdg32/dg33/dg16/dfffffffffd",
  "g19/ddffffdg78/bg35/dfffdg21/dfddg40/dfffffdg15/dffdffffffffdg11/dffdfffffdg138/9fffff",
  "ffbfff9f9g32/dg17/dbg13/bg11/dfffbfbg21/bfff9fffffff9f9g29/bfbg25/bg17/dfdg27/dfdffdg6",
  "5/dffffffdfdffdffffffdfdffdg26/dg11/dg32/dg15/dg28/dffffffdfdg260/dg41/dg18/dg14/bfdg1",
  "1/dffffffdg260/"]

/-- Packed bitset 26 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask26 : Nat := sunMask% [
  "g14/bdg27/dfffdg13/9ffffffbffdg294/dfffbdg18/bbffbfffffff99ffffdg12/dffffddfffdg18/dff",
  "dg278/efffeeffffffffefffefeffefffffff99g15/affffffd8g11/8g11/dg393/cf9ffddf9ffdfffffff",
  "fefffabefffffffff999ffddg11/cfffffddfffdffffffb98ffdffffffdddg15/efcg15/eg22/eeffffeff",
  "fffffffdffdg31/dfffffffffdfddg34/efecdffdedffffffffefffffefeeg24/dffffdg70/ag25/bdffff",
  "ffffbfffffffbdffffadg10/bg29/eg19/affeefbffeffffffffefffebaffeg30/ebag39/efeffeg134/df",
  "bfefffecg11/dbfafafffffffbf9ffdffffbfffffffafffffef8ffdffffffbf8ffdg26/cg17/8facffdfae",
  "ffffffffeg15/dfffffdg11/ddfffdg25/dfffdg12/dfddg171/dfffddg11/ddfffdg13/dddffffffffddd",
  "dfdg150/efafbfffbfbg49/efeg11/eg47/dfff9f9g15/eg11/df9dg22/9g21/dfddg14/cfdg15/cf8g43/",
  "bg13/8b8ffdg18/dfddfdg12/dg17/efcg36/dfdg18/eg13/eg11/ddg276/efeg17/efffafffffff9fdfff",
  "dfffbg13/9fdfffffffffbfddffffffffdfddg16/ddg14/dfcfefffbfag13/bbefag17/bfffffff9dffff9",
  "g11/bb8g10/dg148/"]

/-- Packed bitset 27 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask27 : Nat := sunMask% [
  "g15/dg27/dfffdg13/bffffffbffdg298/bg19/bbffbfffffff99ffffdg22/dg320/eg10/99g15/bffffff",
  "f8g11/cg11/dg393/efbfffdf9g15/bbg10/9b9ffddg11/cg10/dffffffffcfffffffffdfdg15/efcg44/e",
  "g12/dg31/dfffffffffdfddg41/dfdg16/eeg29/dg97/dffffffffbg13/eg41/eg19/affeeffffeg14/aff",
  "eg30/ebg40/efeffeg136/bfeffffcg11/dbfafafffffffbf9ffdffffbfffffffafffffef8g11/8ffdg26/",
  "dg17/afaeffdfbeg24/dg17/dffffdg25/dfffdg12/dfddg171/dffffdg11/dffffdg13/ddfffffffffddd",
  "dfdg150/efefbfffbfbg51/eg11/eg51/9g29/dffdg62/cg79/dffdg18/dfddfdg32/eg71/eg11/ddg278/",
  "eg21/efffffffffdfffdfffbg13/bfdfffffffffbffdffffffffdfddg266/"]

/-- Packed bitset 28 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask28 : Nat := sunMask% [
  "g43/dg24/bffdg298/bg19/bfffbfffffff9fffffdg17/dg336/ddg15/bfffffffdg11/dg407/bfffdfbg1",
  "1/efffbbg10/9dbffddg11/cfffffdffffdfffffffdfffdffffffddg16/efeg38/eg18/dg31/dfffffffff",
  "dfddg36/eefffdedg17/eg29/dg70/eg26/dffffffffbffffffffdg46/eg22/eefbffeffffffffefffebaf",
  "feg30/ebg40/efeg141/efffeg13/bfafafffffffbfbfffffffbfffffffafffffef8g11/8g47/afeeffdfe",
  "g25/dg17/ddfffdg25/dfffdg187/dfffddg11/dffffdg13/ddfffffffffddddfdg276/9g29/dffdg62/eg",
  "19/bg43/bg13/cf8ffdg18/dfddfdg32/eg71/eg11/ddg296/efffafffffffffdfffdfffbg13/9fdffffff",
  "fffbffdffffffffdfddg78/bfffffff9dg16/bg161/"]

/-- Packed bitset 29 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask29 : Nat := sunMask% [
  "g68/bffdg298/bg19/bg17/dg371/bffffffddg11/dg11/dg399/dffffdg12/bbg16/dg11/dg17/b9fffdf",
  "fffffddg76/dg31/dfffffffffdfdg42/dfdg47/dg106/bfffffffbdffffbg11/bg55/bg16/bbg34/bbg18",
  "8/dg12/bfffbg17/bfffffffbg19/dffdg26/dg17/bfffffdg45/ddfffdg25/dfffdg12/dfdg177/dg11/d",
  "ffffdg13/ddfffffffffdddffdg276/9g77/dg241/dg301/bg17/bg13/bg11/bffdg10/dg79/bfffffff9d",
  "ffffbg12/b9g10/dg148/"]

/-- Packed bitset 30 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask30 : Nat := sunMask% [
  "g43/dfffdg13/bffffffbffdg298/bg19/bbffbfffffff99ffffdg18/dg25/dg309/99g15/bfffffff9g11",
  "/9g11/dg395/bfffdf9ffdg12/bbg10/9b9ffddg11/dg22/dffffffdg19/dg54/dffdg31/dfffffffffdfd",
  "dg41/dfdg47/dg70/bg26/dffffffffbfffffffbfffffbg11/bg49/bfffffbg16/bbg34/bg182/bffffffd",
  "g11/dbfffbfffffffbffffdffffbfffffffbfffffffdffdffffffbfdffdg26/dg17/bfffffdg27/dfffffd",
  "g11/dffffdg25/dfffdg12/dfddg382/bfbg115/9f9g27/df9dg22/9g21/dfddg14/dfdg17/bg43/bg13/b",
  "f9ffdg18/dfdffdg12/dg56/dfdg44/ddg308/bfdfffffffbg13/bfdfffffffffbfddg10/ddg16/ddg39/b",
  "ffbg17/bfffffffdg18/bg11/dg148/"]

/-- Packed bitset 31 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask31 : Nat := sunMask% [
  "ff9ff9g19/dg12/bfffffffffd9ffffdffffbbfffffbfbffdg288/bbffffdfffbffffdffddg10/bbffffbg",
  "11/dbg10/bfffbffdfdg23/dg146/dffff9fffffbfffffbdfdffffffffdfffffbg18/dffffbffffffffdff",
  "dffffffffdff9ffffffdfdffdg12/dfdffbffffffbbfffbffdfffffdfffffdffffdg23/dffffbfffbfbfff",
  "bbff9fffffffffbf9ffbffffffffdg162/dffddg16/dg11/ddffbfbg11/b9fdg39/bg130/9f9ff9df9ff9d",
  "f9ff9dddffdfffffffbbffbbfbg15/dfffff9g17/b9fff9ffffffdddg17/dg27/dg19/dfffffffffdfffff",
  "dffdffdfffffffddg10/dfffffffffdfddg28/dffdffdffdffdffdg31/dg15/dg54/bbg34/bg12/9ffbfbf",
  "ffffbbffbfb9g10/b9g32/bg15/bfffffbg16/bbffbg13/bfffbfffffbfffffbfbbg40/bbffbg17/bff9ff",
  "bfddg11/bffbg13/bfffbfffdfffffffffbg52/bg29/bbffffbg12/bffbfbfffffbbffbbfbg10/bbfffbg2",
  "5/bfffbg14/9ff9ffdffffddffdg14/bfffffffffdfffffdfffffdffff9g25/dfffdg12/db9g129/dbbg15",
  "/dddffdffffffffbffbg12/ddfffffffffbdbfff9fffffdfffffff99fffffffffdddffdg14/dg129/dffff",
  "ddffff9fffff9g11/dffffffbg11/dffffbbfffbbfffffdfffffdg11/9g11/dg24/bfffffff9fff9f9g21/",
  "bg17/bfffffdfffffbf9dg10/ddffffffffdffdg14/df9g149/dffdg14/dg18/dfffffffdg26/ddg268/df",
  "f9ffdffdbffffbffdffdfffffdffffffffdg13/bfbffdbbffffb9bffdffffffffbfddg10/ddg16/ddfbfff",
  "fffbfbffbdfdfffffbffbfddfffffffffbbfffbbg15/bfffffbb9fffbfb9g11/b9ffbfffffffddg16/bffb",
  "bg126/"]

/-- Packed bitset 32 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask32 : Nat := sunMask% [
  "g68/bffdg298/bg19/bbg16/dg18/dg25/dg175/dg24/dg16/dffffffffdffdffffffdfdffdg84/bffffff",
  "f9g11/9g11/dg195/dfffbfbg11/b9g180/bfffff9ffdg13/bbg21/dfffffdg17/b9fffdffffffddg18/dg",
  "57/dfffffdffdffdfffffffdg11/dfffffffffdfddg40/dg50/dg106/bfbfffffbfffffbdg10/bg49/bfff",
  "ffbg16/bbg34/bbg201/bg21/bfbfffffbg17/bg49/bfffffdg33/dfffffdfffffdffffdg25/dfffdg12/d",
  "fdg190/bg17/bg214/bfffbg73/9f9g39/bg13/9g21/dffdg14/dfdg186/dfffffffdg26/ddg318/bfbfff",
  "bffffffdbg11/bfddg10/ddg16/ddg22/bg16/bg20/bfffffbfdg18/b9g10/dg148/"]

/-- Packed bitset 33 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask33 : Nat := sunMask% [
  "g68/bffdg294/dg23/bg17/dg18/dfdg298/dg51/bffffbffdg11/9g177/ddg28/dfffbg13/bdfdg176/df",
  "fff9dffff9dffffdg36/dg17/b9fff9g54/dg29/dg11/dfffffffddg10/dg50/dfffffdg47/dg106/bffff",
  "fffbfffffbdg10/bdg54/bg38/bg11/bfbbg223/bfffffffbffffbg62/9fffffdffffddg27/dg11/dg47/d",
  "fdg177/dg11/dffff9g13/99g29/dg257/9fff9f9g45/dfffffbf9dg10/dg29/dg149/dffdg41/dg305/db",
  "ffffbffdg31/bg12/9bffdffffffffbfddg28/dg15/dfdg10/ddfffffffffbg21/bfffffff9fffffbg12/b",
  "9g159/"]

/-- Packed bitset 34 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask34 : Nat := sunMask% [
  "fffffdg32/bg32/dg288/bbg28/bfffffbg11/dg20/dg290/bbffffffdg11/dg39/bg17/bfdg177/ddg16/",
  "dg15/bfbg11/bg173/bffffdfffffbfffff9fffffdg36/bg17/bdfff9g54/dg35/dffdffdffffffffdg58/",
  "dfffffdg105/bbg50/bfbfffffbfffbfbg11/bdg32/bg15/bfffffbg94/bg27/bg39/dg62/bg35/bg15/bf",
  "bfffffbfffbg63/9fffffdfffffdg17/bfffffffffdfffffdfffffdg47/db9g130/bbg15/ddfffdg24/dg1",
  "1/dg18/dbg165/dffff9fffff9g18/bg11/dffffbbg28/9g44/9fffbf9g21/bg23/dfffffbfddg40/9g149",
  "/dffdg341/dfffffdbffffbffdffdg28/bfbffdffffffbfbffdg40/dffbffffffbfffffdfdfffffbffbffd",
  "fffffffffbfffffbg15/bfffffff9fffbfbg13/9ffbg156/"]

/-- Packed bitset 35 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask35 : Nat := sunMask% [
  "fffffdg32/bfffffffffdfffffdfffffbfffffbffffdg288/bfffffffffbfffffffdg11/bg17/dbg10/bff",
  "fbffdfdg170/dffffdg12/dfdg33/dg55/dfffffffffbg13/dfffffdg39/bg17/bfdg177/dg17/dg15/bfb",
  "g11/bdg172/dffffdg11/ddffffdg30/dfffff9g17/bdfffdg54/dg35/dffdffdffffffffdg10/dg53/dg3",
  "4/dg119/dg17/dg11/dg48/bfffffbg34/bg17/bg41/bg77/bg52/bg35/bg12/bffbfbfffffbfffbg44/bg",
  "18/bfffffdg23/bfffffffffdfffffdfffffdg47/db9g369/dffffdg11/dg18/bg17/bg28/dg48/bf9g45/",
  "dfffffffddg38/df9g149/dffdg14/dg326/dffffffbfffffffdffdg14/dg13/bfbffdffffffbfbffdg10/",
  "ddg28/dg11/bg11/bfffffdg31/bfffffffdfffbff9g12/9g28/bffbg127/"]

/-- Packed bitset 36 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask36 : Nat := sunMask% [
  "ff9ffdffffff9ffffdfffffffddfffffffffdfdffdf9fffddfffffddfffdbbffffbf9ffdbbg22/bbg10/9d",
  "dfffbfbg243/bg29/bg10/dd9ffffd9ffbfffffffbfffbdb9fdfd9ffdff9dffbdfffffffffdg20/bfffbg1",
  "21/dfdffdg10/bfffffffffdf9ffbffffdfdfddfbffffffff9fdfff9fffffbffbdffdfbffffffdf9dfffff",
  "fdfdfddffffbffffffffbdf9fffffffbg13/dg10/ddfffbbbg10/99ffffdg10/bbffffff9g11/9g10/ddff",
  "fbbbg15/bg140/d9fffffffbfff9fffffffdffffffbffffd9ff9fddfdffffffffb9fdff9bfdg21/bg10/bb",
  "ffffbfffbg121/df9ffdffbfffff9fbdg12/bbbfffffffffd99ffdffffffdfdffdbfffbffdfffd9bfffd99",
  "ffbdffffffdddfffbfbfbfffffffffdfbfbfffbg16/dfffffffffddfffffffffdddfffdfddffffffffdddd",
  "fffffffffdddffdffdfffddfffffffffdfddg28/dfddffffffffdfdfffffffffdg22/dffdg11/ddg11/dg4",
  "2/bfdfffffffffbfdfbfffffffbfffbffffffffddffffdfffffdffbffddfffbfffbfbddfffffffffbfffbf",
  "fffffffddg15/bfdfbfffffbfffffffffbfffffbg10/bfffffbbg10/bbffffbg11/bfffffbbffffbfffffb",
  "g17/bbg10/bbg34/bg23/bg17/bg41/bg10/9fdfddffffffdfffddffffffbdff9fbbffffdfdfdfd9ffddd9",
  "ff9ffffffdbbff9dfffffd9bffff99dffdg12/bfffbffffffff9dfdg15/bfffff9ffdfffffff99g21/dfff",
  "ffdf9dfffffdfdfffffffbbdfdg13/dfdfdfbg10/d99dffffbfffdfdfdg19/bfbfbfbfbfffffdfffdf9dg1",
  "0/bfbg10/dffffbfffffdddfffffffdfddg28/bg23/bfbfffbg10/bfffffbffbfffbfbffbffbfffbg11/bf",
  "bg14/bffbg139/9fdfffffbfff9f9f9dffffffbg11/dfffdddffdddffffffdf9f9ffffdfdg14/9dbdfffff",
  "fffddfdbfbfbfffffffbfffbfbfbfbfbfffdfffffff9f9f9fffffffbf9f9g15/bg11/bg11/9dff9ffdffdf",
  "dddfffffffdfddg14/9f9f9fffffffdfdfddffbfffffbf9fffffffbg27/bfdfbfffbbff9db9dffdffffffd",
  "ddfddffffffdfdfddbbbfbfffffff99bf9fbfbfbfffdffdg20/dg11/dffdfffdfdg15/dfdfffdg22/ddg16",
  "/ddffffffffbffffdffffffbffd9fffffffbfffbg11/ddfffddfffff9fffffbfbffd9dfffffdbffffdg18/",
  "bfffbfffffffbfffbg127/bfdffdffffffbfffbg20/ddffff9dffff9ffbfffffbffbfdbdbfddffbbfdfdb9",
  "ddbdfffffffdddfffbffbfffffffbdddffffffbfdf9fdfffffffffbfbffffffff9ffdffbg16/dfffbffdff",
  "9ffffffff9fffffbbfffdb9f9ffffffffdffdffbbg10/99f9fffffbg121/"]

/-- Packed bitset 37 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask37 : Nat := sunMask% [
  "fffffdg37/bfffdg13/bfffffffffdg25/bg18/bg285/dbffffd9ffbg14/9fffdfffdg164/dfdffdg10/bg",
  "35/9g18/dffffffffdffdffffffdfdfddffffbg19/bg13/dg15/bbbg11/dg15/bfffffffdg11/9g10/ddff",
  "fbbbg15/bg365/dffffdffbfffff9fbg13/bbg11/b9ffdg23/dffffffdffffdffffffdfdg17/dfffbfffbg",
  "123/dg11/dfdg32/dffdg12/dg54/bfdfffffffffbfdfbg32/dffbfffffffbfffffbddfffffffffbg13/dg",
  "15/bfdg41/bg10/bbffffbg47/bbg10/bbg129/9fdfddg10/dg13/bg11/dbfffdf9fffffffffdbbfffdg12",
  "/9ffffdg12/bfffbffffffffbdg23/dg33/dg16/dfffffffffdg19/dg12/dg11/dfffdg25/bg132/bfffff",
  "bffbfffffbg38/bffbg139/9fffffffbfff9f9g30/dfdg15/dfdg14/bg11/dffdbfbfffffffffbg11/bfff",
  "dfffffff9f9f9g27/bg23/dfff9fffffdfdfffffffffdfdg15/9f9fffffffffdffffdffbfffffbg52/dfff",
  "dffffffdfdffdffffffdfdffdg12/9fbfffbfbfffffdg42/dfdg15/dfdg26/dg17/ddg250/dfffffffffbg",
  "31/dg18/dg11/dffbfdg11/dg15/bfddffffffbg17/bg14/bg20/bfffffbffffffff9g10/dg18/bg11/bg1",
  "30/"]

/-- Packed bitset 38 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask38 : Nat := sunMask% [
  "ff9ffdg11/dg25/9fffdg13/bffffff9ffdg288/bg29/bg11/d9ffffdbg17/dg25/dg146/dffffdg74/dff",
  "dffffffdfdffdg38/dg28/99g15/bfffffff9g11/9g11/dg162/dg27/bffffddffbg13/b9g40/bbg130/df",
  "fffdffbfffff9ffdg12/bbg11/bfffdg11/dg18/9bfffdffffffdfdg17/dg131/dg11/dg34/dg15/dg54/b",
  "g15/bg26/dfffffdffbfffffffbfffffbdg10/bg29/bfffbg15/bfffffbg16/bbg16/bg59/bbg129/bffff",
  "dg11/dg12/bg12/9fffdf9ffbffffffdbbfffdfffffdffffffb9dffdg25/bdg17/bfffff9ffdffffffffbg",
  "21/dg16/dg25/dfffdg12/db9dffffffffdg41/dg15/bg104/bg17/bg178/9fffffffbfffffbfbdg29/dg1",
  "0/bffffffdg14/bffdg11/dg24/bg11/9f9fbfffffffffbg17/bg23/9g21/dfddg14/9f9g17/bfffffbfbg",
  "35/bg13/bffffdffffffdfdffdffffffdfdffdg12/9bbfbg52/dfdg15/dfdg26/ddg16/ddg250/dffdg38/",
  "dfffffffbg10/dfdbfdfffffffffbfdg11/ddg14/bfddg22/bfbg14/bg20/bfffffbffffffff9g10/dbg11",
  "/dg17/b9fbg127/"]

/-- Packed bitset 39 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask39 : Nat := sunMask% [
  "fffffdg19/dg22/dfffffdfffffbbffffbffffdg288/bg29/bg17/dbg10/bfffbfb9fdg23/dg146/dffffd",
  "g48/dg35/dfdffdg14/dfffffffffbg13/dg10/dg23/dg10/bg19/9g11/dfffbfbg157/bg19/dg11/d9ffb",
  "g13/b9fdg27/bg10/bbg130/df9ffdffbfffff9ffdg36/dfffffbg17/99fffdffffffdddfffffbg11/dg47",
  "/dg15/dffdg11/dg10/dfffffffffdfddg28/dg11/dg34/dg72/dg35/dg10/dg17/ddg23/dg17/dg23/bg1",
  "0/bg23/bg17/bg29/bbg10/bbg34/bg41/bg52/bg29/bg18/bffbfffffffbbffbg13/bbg16/bfffbffffff",
  "ffbg18/bfffff9ffdfffffff9bg21/dfffffdffffffffdfdg25/dfdfdfbg10/db9fffffffffdfdg35/dg41",
  "/dfffffffffdfdg88/bg35/bg142/dg15/bdg40/bffffffdg17/dg12/bfffbg19/bg11/bf9g11/bg41/ddf",
  "fffffffdfdfffffffffdffdg16/9g167/dg26/dg26/dg27/bffffdffffffbg50/dfdg30/bg11/bg133/dff",
  "dffffffbfffbg21/dg13/bfffffbffffdbdbffdffffffffbfdfbfffffffffdfffffffbfffffffbfddg10/b",
  "g11/bfbffffffff9g26/bfffffbffffffff9g10/db9g10/dg17/bbfbg127/"]

/-- Packed bitset 40 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask40 : Nat := sunMask% [
  "g12/bg35/dfffffddffffbbffffbffffdbg41/bg275/bg17/d9ffbfffffffbfffffb9ffff9ffdffddg34/b",
  "g156/bffffdffffdg12/dg12/bg12/dffdffffffdfdffdg14/dg23/dg15/bfbg16/dg10/bfffffffdg11/9",
  "g11/dfffbfbg189/d9ffbfddg10/b9ffff9ffdg21/bg10/bbffffbfffbg129/bfffffbfbg15/bg27/bg17/",
  "bg17/bfbg155/dg34/dg84/dg22/ddg16/ddg10/ddg22/ddg17/dg40/bbg16/bg47/bbg10/bbg76/bg82/b",
  "fffffdfdfffffffffd9ffbfffffffbbfffdg12/d9g16/bg12/9dg23/dg33/dfffffdfdffffffffdg29/dg1",
  "2/dg180/bffbfffffbg38/bg154/bfdg39/dfdffffffdfdg14/dffdffffffffdffdbg11/bfffffbg17/bf9",
  "fbg39/bg11/dfff9fffffdfdfffffffffdfdg17/9g17/bfffffbg45/bffffdfddffdg18/dfdg15/9fffffb",
  "fbg41/dffdg21/dfdg26/dg17/ddg20/bfffbg24/dg10/bg43/bg11/bg143/bfffbg20/ddg10/9ffbfffff",
  "fffbfdffbfdfffffffffb9dg10/ddg15/bdfdffffffbg17/bg14/bg16/dfffbffdffbffffffff9g10/dbg1",
  "7/bg11/9g130/"]

/-- Packed bitset 41 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask41 : Nat := sunMask% [
  "6e66fe1f1199ffffff5f1f9918808a2c06f94c44cd2a22aa1b1f9919f19f0a8f8908e8fe4f44fc080888ff",
  "ffff0800a86e66eeffffff08418a08f088g120/3f33f37f77ff3f33f33f73f33fb2fa2f32f26f76f72f3af",
  "23f3ff3afbaff3ff3fafffbff6f76feg12/3f32f2g12/2f33f67f76ff3bb3b3ff9999fbb3f3ffffff19b59",
  "f3bb7fffdd5ff1991f1199f9fffffff1bbf9919d9ff5fd5f55dddd5fffffff993f17bf3bbffffff3fbbbf1",
  "9b1992a23af1f919ff8f1ff191b9f88898f080fef6e67ef09019f995f9f29098f1b11dffaefff4fcdff080",
  "98fffffff0801af2a23bfffffff28f18f08218f6a62f27f73fb6a62f25955fff8c0f84842f04c44f548f2f",
  "0595ff15940ff5a49fe6aeffe4f44f4g12/5951f16a62f2ffffff4f40f04861ff2e33f21f11fb2c18f21d1",
  "3f30cd0fe8e9afa4c54ff8e98fa1d9ff3fe54ff0f11fa4cf8f6dfdeff0c18f2ffffff8f98feaebafafffff",
  "ffc10f25c74feaaaaba9f9999b999f9bbbfbb88f88fccfeeccecccd88888ffb9f9fffffff8a898888c8fef",
  "fcefd9f9999ffffff8da8a8eaafaag12/88a888aabeafbfbfbfa89cffd9bdbf899ccf899fffccdccf88bca",
  "f999f9f889d8fffffff88dcffcfddff8fdcbfffffffaabeafaabfafffffff8a9c8f8fbc8f2b63ea1f11d92",
  "a23fa1913d90881c82823e84c5fcd08f9c8999fd94c45ef9a01c908c9fe4ff5fc1a09f8fffffffa2bef2b3",
  "3eeffffff0811c80931c82a32f3ff1199f800f1ffffff39d3996c46f5ffffff28f0a1391f9f2a008f2ff18",
  "92ae8f76f44f5a88989ffffff2800a1fa2aaffffffffc44c52824892a22f23f33ff2800f01f31f11880f81",
  "802f04cc4f50a00ff391ff10900ff0e29f888f8fefffffff808f0ffffff0800ff2a62f2ffffff0800f008f",
  "0f83b3bb33f1bf9f91fff5d57dd0a82a80802ffce46c50882805d5fd52a22af1a038808dbf64f46f4880a8",
  "fffffff0a02a06ee6e6g12/2c22886e6fe67f5ddd7d5ff57f7ff76ccccd6c4eff6c5cf56cccc67d5fd56c4",
  "ccf6fcdcf7dddf7ffffff6c4ce4ffffff6c4ce46f6ee6ffffff6c4cc66cfcce6efee65ff59bf8f4f659fd9",
  "3c9f48f48ffe2ffffff4cf48259ff93d9f59f4af78ac8fcfefff5f748fc82ffffff59f5ffeafeaaffffff4",
  "8f48g13/3f33bb3b33f33f3bbb2af2af6e76e66e76e73bb3b3ffffff3a32af6e77eefafaf6g19/a32a3ae3",
  "2afffffffaabaaaaababb2f2faaff3fbf6cfffc5d5fdd0c9f89180ff94c4fcd880f88191f99082fff0a8f8",
  "818fffe4f4ffc4c4fccffffff8c0fb82a2faafffffff88f88193f992a23f21f91f93911f1191ff10880f80",
  "80ff04c4ff54c44f43b3fff0800ff2e23fa08f8f74f44ff0a28f0ffffff0800f4aa32f2ffffff0800f1092",
  "0ffefaaafdff99ffff8ffdf999fdff99fcf8aefefcdffcfc8afffbfffcf888fcf8d8fcfc9ffffccffcf88c",
  "fffffffcfc8afefaaafffffffffbbbfcfa88f6f2ff2ff3fbb7ffff37f3fb36eafaf7f3ff3fffffffe2fa27",
  "f3fbffe2faf6e2faa6efff66ffffe6e2fa2ffffff6e2fa2eeefaafffffffe2fa27e3faa6af2a2fff19d381",
  "2f03b33b3ffffff2812f04c54c50a108f191ff119119f8e9ff84edcf64fd4f4093880ffffff0810a02ab2b",
  "2ffffff3a32a2ffffff7f7ff71f59d93f59f15f59911fd9995f5bf57f7fff1f59911f5f911f599f1fd999g",
  "12/1f59d1ffffff1f5bb13f7bb3ffffff3f7bb31f79996ff2a21f99f92f88f41f91913fb3bb0f92e5fffff",
  "f1f9f991f9f912fa2af0f81d80fcff64ff4f48f988fffffff4fcce4ffb3b3ffffffff8480g12/1f1f99f80",
  "2f6191b91ffffff1913f14cd6d5191391191fb1ffffff8a8b884ccff74f46f40a0a84ffffff0802a02a22f",
  "2ffffff0a028019b3992a32a2g12/1911b109908aff13e04c54f50f18801f1f9188988f4e55fc39d9f74f5",
  "4f4889888ffffff0810f02a3fa3ffffff0834808ff0882f22a3ffffff2880f31b11910a80894813e94ef4c",
  "58800893b3fb3cd44cf4e55fd08fff7ffffff2a2aa3ffffffaaaafbaaffabfffffff802814c2089g120/2a",
  "22f31f91f92e22f21b11f12aa2fa4c46ff4c44f70880f2197fff0820ff0a01f828f9f65ff5f5f818f0ffff",
  "ff0c81f0fa22f2ffffff0d00f008f0f92e26aa5f55ddfa26fb191fb9089cc80806e86c44cd08048c9fdfb9",
  "88048f0a058c08ccfe4f44ffc88e88ffffff8804af2a2faaffffff88ac880c25882b2fa21f1f99290ff419",
  "ff9518af8888cfe8cfcfcd482f88d91f91080f9f4e4fdc08cff64f4ff42a1ff0ffffff080fb06a2fa3ffff",
  "ff195f91193f99"]

/-- Packed bitset 42 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask42 : Nat := sunMask% [
  "6e66fe1f1199ffffff1f1f990880880802e84c44cd2a22aa191f9919f19f0a0f8808c8fe4f44fc080888ff",
  "ffff0800a86e66eeffffff08008808f088g120/3f33f37f77ff3f33f33f33f32fb2fa2f32f26f76f72f32f",
  "23f3ff3afbaff2ff3fafffbff6f76f6g12/2f32f2g12/2f32f26f76ff3bb3b3ff9199fbb3f3ffffff19919",
  "f3bb3f3fdd5f51991f1199f9fffffff1b9f9919d9f75fd5f55dddd5fffffff991b13bb3b3ffffff3fb3bf1",
  "9b1992a23af1f119ff8f1ff19119f88898f080fef6e67ef08018f191f9f08018f1b119ffaefff4f45ff080",
  "98fffffff0801af2a23afffffff08f18f08218f6a62f27f73fb6a62f25951fff8c0f84842f04c44f548f0f",
  "0595ff14840ff4a41f86aeff64f44f4g12/5951f16a62f2ffffff4f40f04860ff2e32f21f11fb2c10f21d1",
  "1f30c90fa8c9afa4c54f78c98fa1d1ff3fc54ff0e11fa0cd8f6cfdcff0c18f2ffffff8f98faaebafafffff",
  "ffc10f24c74feaaaaaa9f9999b999f9bbbbbb88f88fccfeeccccccd88888ff99f9fffffff8a898888c8fec",
  "fccfd9f9999ffffff8888a8aaafaag12/88a888aabeafbfbfbfa89cff999d9f889c8f889effccdccf889c8",
  "f999f9f889c8fffffff88dcffcfdcff8f9c8fffffffaabeafaabfafffffff889c8f8fbc8f2a23ea1f11d92",
  "a23fa1911d90881c80803e84c4fcd08f1c8999fd94c45cf0a01c808c9fe4ff5fc0809f8fffffffa23ef2a2",
  "3eaffffff0801c80821c82a22f3ff1199f800f1ffffff3991996c46f5ffffff28f081391f9f28008f2ff18",
  "928c8f76f44f5a88889ffffff2800a1fa22affffffffc44c52820892a22f23f33ff2800f01f11f10880f80",
  "802f04c44f50800ff191ff10800ff0a01f888f8fefffffff808f0ffffff0800ff2a22f2ffffff0800f008f",
  "0f83b33b31f13f9f91fff5d57d50882880802ff4c46c50802805d5fd52a22af0a038808caf64f46f4080a8",
  "fffffff0802a06e66e6g12/0822886e6ee67f5ddd7d5df57f7ff76ccccc6c4eff6c4cf56c4cc47d5fd56c4",
  "ccf6e4dcf7dddf7ffffff6c4cc4ffffff6c4ce46f6ee6ffffff6c4cc46cfccc6ef6e65ff59bf8f4f259f59",
  "348f48f48ffe2ffffff48f48259ff9359f59f4af58ac8fcfefff5f748fc82ffffff59f5bfeafeaaffffff4",
  "8f48g13/3f33bb3b33f33b33b32af2af6e76e66e76e73b33b3ffffff2a32af6e77eefafaf6g19/a32a32a3",
  "2afffffffaabaaaaabaab2f2faaff3fbf6cfffc5d5fdd088f88080ff84c4fcd080f88191f99080fff0a0f8",
  "808fffe4f4ffc4c4fccffffff080fa82a2faafffffff80f88193f992a22f21f11f93911f1191ff10880f80",
  "80ff04c4ff54c44f43b3fff0800ff2a23fa08f8f64f44ff0808f0ffffff0800f02a22f2ffffff0800f1082",
  "0ffefaaafdff99feff8ffdf999fdff99fcf8aefcfccffcf888fffbfffcf888fcf898fcfc8ffffccffcf888",
  "fffffffcf88afefaaafffffffffbbbfcfa88f6e2ff27f3fbb7ffff37f3fb36eafaf7f3ff3fffffffe2fa27",
  "f3fb3fe2faf6e2faa6efff66ffff66e2fa2ffffff6e2fa2eeafaafffffffe2fa26e2faa2af2a2fff199281",
  "0f03b33b3ffffff0812f04c54c508108f191ff119119f8a9ff84cdcf64f54f4081880ffffff0810a02a32a",
  "2ffffff2a32a2ffffff7f7ff71f59993f59f11f59911fd9991f5bf17f7ff71f59911f5f911f599f1f5999g",
  "12/1f5991ffffff1f59b13f7bb3ffffff3f7bb31f79992ff2a21f91f92f80f01f91913fb3bb0f82e0fffff",
  "f1f9f911f9f912fa2af0f81880fcff64ff4f40f888fffffff4fc4e4ffb3b3ffffffff8080g12/1f1399f80",
  "2f0191391ffffff1913f14c46c5191391191f91ffffff8a8b884ccff74f46f4080a80ffffff0802a02a22f",
  "2ffffff0802801933992a32a2g12/191191089088ff12e04c54f50f10801f1f9188988f4e55fc19d9f74f5",
  "4f4889888ffffff0810f02a3fa3ffffff0810800ff0882f22a3ffffff2800f11911910880890802e14cf4c",
  "50800813b3fb34c44cf4e45fd08fff7ffffff2a2aa3ffffffaaaafbaaffabfffffff80081082089g120/2a",
  "22f21f11f92a22f21911f12aa2fa4c46ff4c44f50800f0191fff0800ff0a01f808f8f65ff5f5f808f0ffff",
  "ff0800f0fa22f2ffffff0800f008f0f92a26aa5f55ddfa26fa191f990884880806e84c44cd0804889f9f99",
  "08048f0a058808ccfe4f44ff888c88ffffff0804af2a2faaffffff888c880824882a2fa21f1f99280ff019",
  "ff91088f88888fe8cfcfcd080f80191f91080f8f4e4fcc08cff64f4ff4080ff0ffffff080fa02a2fa3ffff",
  "ff191f91193f99"]

/-- Packed bitset 43 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask43 : Nat := sunMask% [
  "ffffff9fbg11/bff9f9bfffbfbffbfffffffbfffbdfbff9ddffffbbbfffbfffffdffffd9bfffbffffffddg",
  "22/ddg253/9bg14/dffffbg11/dff9ffd9ffbfffffffbbffbfb9f9ffdffdffddg11/dg22/9dffbg132/bff",
  "ffffdffffff9fff9ffffffddfffdfbfffbfffff9ddg11/bffffdg17/ddfffdfbfffbg11/9g15/dffffffff",
  "bfbffbfdffffbfbbfbfdfffffff9fbfdbffbfffdffbff9fffff9fffffffffdf9fbfffffffffdffbfbbfbff",
  "ffffffb9fbfdg142/dfffffb9ffffffbfffdg11/d9bfbfdfbdffffffffb9fdffdffdg24/bfffffff9bbdff",
  "9fffbg129/bff9fffffdg25/9fff9ffffffffbfbfbfffb9bg10/db9ffb9fffffffdfffffbbfbg14/dbfbdf",
  "fffffbfbbffffffff9fbbfbb9bbffbffbfbddffffdbf9ffffbfffddb9ffffbfffb9f9fffffffff9fbfbfff",
  "fffdffdg14/99bffb9dg47/dfffffdg17/dg11/dg51/dfffffdfffffffdfffdfffffffdfffdfdfffffdfff",
  "dfdg11/dg11/dfffdfffffffdfffdg13/dfffffdg10/dffdfbffffffdffffbfbfffffbfffbffffffdffdff",
  "dbfffbdffdfffbfffbfbfdfffffdffdffdfbg13/bfffbffffffdffdg17/bfbffffffffbbfbg23/bfffffff",
  "fbbfffffffffbfbg46/bg13/bg13/bfffbbbbfffbfffffffbfffbfbffbbffffffbbffbbg30/bfffbbfffff",
  "ffbfffbbfffbfffffffffbdf9fffffdbfbff9b9bff9ffffffddfffdfffffffbbfffdffdffbfbffbffffffd",
  "ffdfffffdfbffffffdffdfdbbfffbffffff99bdff9dbfffffffffdff9bfffffffdfbffffffbbfffbbfffff",
  "fffdffdffffbfffdfb9bffffdfffff9ffffffffdffdffffffffdffdg20/dfbg23/bffbffbfbfffbffbg11/",
  "bffffbfffbfbg23/bbg16/bbg27/9fdfffffdbfbbfbg18/dfffffd9bffbddb9ffbffffdfffdffdffdfd99f",
  "9fdffffffddfdfdbfbbfbffffffbbbbfbg12/9ff9f9ffffffdffbfffffffdg12/dff9f9ffffb9g11/dg12/",
  "9ff9f9g12/bfffbbffffffbffbbb9fffbfffffff9fb9f9fffffd9ffffbbfbbbfbfbbffffffffdg13/bfbfb",
  "ff9f9ffffffdffdfddffdffffffffdffdfdffbfbbffffffffbdb9g149/dfdg15/dfffdfdfffffdfdfdffff",
  "fdfdfdfdg21/dfdg17/dfdg24/bffbfbbfffb9fffffbdffffddffdfdffffbg10/dfdg30/bfffbbffffffff",
  "fbbbfffffdg129/dfdffffffbffbf9g13/dfffff9fbfff9g11/bf9ffbffdfffffdfff9f9f9fffffffdfffd",
  "fbfbffffffffbdf9f9fdfffdffffffdffdffffffffdfbffbf9fffbfbfffbg12/dfffbbfdbdbffffdfff9fd",
  "fffffdffdbffbbfffffffdfdfffbffbbffffffd9bdbbddbfbg121/"]

/-- Packed bitset 44 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask44 : Nat := sunMask% [
  "ffffffdg41/dfbfffddffffbbffffbfffffdg41/dg293/d9g10/bbffffb9fdffdffdffddg11/dg22/9fffb",
  "g132/bg24/dffffdg11/bdg12/bg22/dffffdfffffbg11/9g36/bfbffffdg11/dg10/bg22/bg12/bfbffbf",
  "fffffffbffbg162/dg11/d9ffffdg11/b9fdffdg35/bbffff9fffbg132/bg44/bfffbffffbbg11/bg19/bg",
  "51/bffffbdg17/ddbfffffffffb9fdfffffffff9fffbffffffdg17/b9g59/dg107/dfffdg25/dg11/dfffd",
  "fffffffdfffdg35/bg19/bfffbg13/bfffbfffffffbfffbg17/bg13/bfffbg29/bg55/bg181/dfdfffffdg",
  "23/dg12/dg35/dffffdg12/dg17/dffdg22/bg36/dffffffffdg11/dg61/bffbg20/bfbg23/bbg17/bg29/",
  "dfffffdg31/bbffbdfbg15/dffffd9g17/bffffbg24/dffdf9g41/bg11/dg17/9g12/bffffbffffffbffff",
  "b9g11/dffffbg44/bfbfbffffbffffffdfffffdg11/dfffffffbffbffffffffbffbg189/dfffdfdg21/dg2",
  "77/dg27/dg11/9g11/bfdffbffdfffffffff9g11/dg16/bdg16/dffdg21/bfffbg12/dffffbfdffbffffff",
  "ff9fdfffffdffdbffbg14/bfffbffffffd9fffbg126/"]

/-- Packed bitset 45 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask45 : Nat := sunMask% [
  "g20/bg22/bffffdfbfffddffffbfffffbg302/dg20/bg17/d9ffbg13/b9fdffffffffddg11/dg159/bffff",
  "ffdg24/bg10/dg12/bg22/dffffdfffffbg11/9g24/bfbg39/bg22/bg12/bfbffbg156/dg17/dg11/d9ffb",
  "fdffdffffffffbdg32/bg147/bff9fffffdg25/9fffdffffffffbfbfbfffffbg11/bdfff9fffffffdfffff",
  "bbfbg37/dg17/dg17/ddfdfffffffffdfdfffffffffdg10/dffdg14/ddg53/dfffffdg81/dg31/dfffffdg",
  "17/dg11/dfffdfffffffdfffdg47/bg11/bg13/bfffbg13/bg15/bg17/bg29/bg11/bg43/bg87/bg16/bff",
  "fffffbfffbg31/bfffbbg11/bg14/bff9fffffdbfbff9g30/dfffffbg22/bg11/dbbfffbffffff99bg15/d",
  "g11/dfbg35/bfbg19/dg11/dg64/bg20/bg44/bg144/dffff9ffffffdg28/dffffbbg29/9g12/bfffbffff",
  "fffbffffbg14/bdffffffffbg37/bffffffdg26/dffdg16/bg184/dg35/dg46/bffffbg11/bg60/bffffbg",
  "11/bg135/dfdg11/dg19/9fffff9g13/dfffffdfffffffffdfdfdg13/bg10/bdfff9g12/dffdg10/bffbg1",
  "1/bg12/dfffbfffbdbffffdfffffdffffffffdfffbbfffffffffdfffffffbffffffdffdfbg126/"]

/-- Packed bitset 46 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask46 : Nat := sunMask% [
  "ffffffffbg11/bff9f9bg23/bff9fdg314/bg14/dg22/d9g16/bbfdffffffffddg171/bg13/9fff9g23/9d",
  "g46/bg11/9g24/bfbg75/bfbffbffffffffbffbg144/dfffffb9g10/dg12/bg16/bdg32/bg147/bff9ffff",
  "fdg29/dffffffffbfffffffffbg11/bdffb9g13/bbg29/bfffffffffdfbffff9bfffffffffdg13/bfffddb",
  "fffffbffff9fdfffffffffdfffbg24/d9bffbg137/dfffffdg19/dfffdg25/dg11/dfffdg45/dffffffffd",
  "ffffffbg22/dbffffdg12/bfdffffffffdffdg26/dg22/bg11/bg32/bg10/bg180/bff9fffffdbfbffffdb",
  "fffffffffddg24/bg20/bg12/bffffbffffff9dbg155/bfbg27/bfbg23/bbg16/bbg27/dfdfffffdg30/df",
  "bg18/dffffffff9dfdfdg12/bfbffbffffffbfbffbg12/9ffdf9ffffffdg10/dg17/dfffff9g24/9ffff9g",
  "12/bfffbbg26/bdfdfffffd9fffffffbg29/bffffffdg34/bg11/bffdg151/dg29/dg82/bfffffbg38/dg1",
  "85/dfdg25/dg11/9g13/dfffffdfffffffffdfdf9g13/bg10/bdg30/bffbfffffbg18/dffffbffbfbg10/d",
  "ffffffffdfffbbg16/bbffffffdffffbg126/"]

/-- Packed bitset 47 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask47 : Nat := sunMask% [
  "g20/bffffdbg23/bffffdg21/dg13/dg519/bffffffdg10/bffffffddfffdg11/bdg17/dg17/ddfffdfbff",
  "fbg11/9g15/dffffffffbfbffbg26/bg18/9g23/dffbfbbfbffffffffbffbg150/bdg23/9bg15/b9fdg48/",
  "bg132/bg44/bfffffffffbg11/bg19/bg19/bg10/bffffffff9fbbfbbdbfffffffffdg17/ddbfffffbffff",
  "9g11/dfffbffffffdffdg14/9fbg154/dfffdg11/dg25/dg11/dfffdfffffffdfffdg30/dffdfbffffffdf",
  "fffbg24/dbfffbdg12/bfdffffffffdffffbg17/bffffffdg20/bfbg11/bg32/bg10/bfbg179/df9fffffd",
  "bfbffffdbff9ffffffddg12/bg21/dffdfffffffbg12/bffffbffffffbfbg152/bffbfbg27/bfbg23/bbg1",
  "7/bg29/dfffffdbfbg28/bbg21/dffffd9ffffdg12/bfbffbffffffbfbffbg12/9ff9f9ffffffdffbfffff",
  "ffdg23/bg24/9ffff9g12/bffffbffffffbffffb9g11/9ffff9fffffd9fffffffbfbg27/bfbg19/dg11/df",
  "fffdffbffbg11/dg151/dg37/dfffdfdg21/dfdg44/bffbg14/dg212/dg27/dg11/9g13/dfffffdfffffff",
  "ffdg11/dg16/bg17/dg16/bfffffbg28/bg16/dffdfffbbg17/bffffffdffffbffffbg121/"]

/-- Packed bitset 48 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask48 : Nat := sunMask% [
  "g20/9ff9g11/dfffffffbffffdfbffddfffffbfdfffb9g292/bbffffffffbg19/bg17/d9ffbfffffffdfff",
  "ffbbfdfffffffffdg165/bfffffbfffffbdddg22/bfffffffff9dfddffdffdfffbg33/bffffffdfdff9fff",
  "fffbffffbffdfffffdfffbf9g17/dfffffbfffffbffbffffffbfdg15/bfdffbg12/bfbffbffffffff9ffbg",
  "126/bbffffffffbfbffdffddg10/dfffffddg11/bffbfdffdffffffffbdg32/bg140/bbffbfffffbff9ff9",
  "g17/dg18/bf9fffbfffffbg11/bdfff9g13/bbg39/dg11/dfffffddg11/dffffddddffdffffffdfdffffff",
  "fffddg27/dddg10/bfffbffdff9ffdg23/dffdfffffffdg14/bffddg62/dfffffdg19/ddffdfffffffdfff",
  "dffdfffffdffffddg10/ddffdg54/ddg10/dg17/d9ffffddfdffdffffff9fdg11/dg26/d9g18/bffbffbff",
  "bffbffbg32/bg10/bg52/bg34/bg16/bbbfffffbfffbfbg29/bfffbbg11/bffffffbbbffbbf9ff9bf9ff99",
  "f9ff9ffffffdffffdfddffdg12/9fffffbg22/bg12/bbfffbffffffd99g131/bffbg29/bg20/bfffffffbg",
  "35/bbg144/9ffff9fffff9dg11/dg17/dfffb9bfffffdg17/bffff9g12/bfffbg11/bbg14/9fffbf9fffbf",
  "bfffffffffdg13/bfffffbfffffbfffdfddffbfdg29/bg11/9g129/bbbffbg12/bdfffdg14/dffdfffffff",
  "fbfffbd9fffffdfffbbg15/bg12/bbbffbfffffff9fff9g247/bfffbffdffdbffffbdfdffdffffffdfffff",
  "dddfffffffffd9ffff9ffdffffddfffffdfffffffffdddg15/bfffbfffffffddff9ffffffffbffbdfdffff",
  "fbffbff9ffbg11/bffffffffbfffdfffbfff9dffdfddbffffdg10/dfbbg16/bbffffffdfffbbg126/"]

/-- Packed bitset 49 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask49 : Nat := sunMask% [
  "g20/bg14/dg12/dfbfffdfffffbfffffbg293/bg29/bg17/dbg10/dffffffffdg175/bfffffbffffffdg35",
  "/dg53/dffffbffffffbffffbg12/bfbg39/bg22/bg156/bg14/dffdg17/dg12/bffbfdffdffffffffbdg18",
  "3/bfffffdg17/dg18/bfffffbfffffbg11/bdfff9g54/dg11/dg23/dffdffdffffffdfdfffffffffdg89/d",
  "g81/dfffffdg31/dg17/dg11/dg89/bg17/bg41/bg21/bg55/bg52/bg51/bfbfffffbfffbg48/bffffffbf",
  "bfffffbfffffffffbfbg33/9fffffbg47/dbbg131/bffbg29/bg210/dffff9g40/bbbg23/bffff9g44/bff",
  "fffffffbfbfffffffffdg29/dg49/bg494/bfffffdg11/dg25/9ffffbffdg11/dfffffffffdfdg31/9ffff",
  "ffffbffbdg13/bg14/bg12/dfffbffffdffdfffbffffdg13/bg28/bbg126/"]

/-- Packed bitset 50 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask50 : Nat := sunMask% [
  "g20/bg14/dg14/bg309/bbg28/bg17/dg11/dffffffffdg175/bg11/bddg34/dg53/dffffbg264/ddg10/d",
  "fffffdg15/bg13/bg178/bfffffbfffff9g17/dg18/bfffffbfffffbg11/bdfff9g54/dg11/dg23/dffdff",
  "dffffffffdg58/dg55/bg66/dfffffdg61/dg58/ddg28/dfffffdffdffdffffffffdg11/dg26/dbg21/bff",
  "fffbg102/bg51/bfbfffffbfffbg57/bfffff9fffffdfffdfbg33/dg53/db9g131/bffbg240/dffff9ffff",
  "f9g12/dg17/dfffbbbg28/9g44/9fffbf9g15/dg29/dfffffbfdg41/9g129/bbbg16/dfffdg30/bg11/bg4",
  "2/bfffdg251/bffdffdbffffbdg11/dfffffdg11/dfffff9ffdg11/dg40/dff9ffffffffbffbdfdfffffbf",
  "ffffbg27/dfffbffffdffdfffbffffdg10/dffbg156/"]

/-- Packed bitset 51 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask51 : Nat := sunMask% [
  "g50/bffdg306/bbg46/dbffbg13/bffdg187/bg35/bdfdg56/9g258/bg23/dg12/bffbg13/bg174/bfffbf",
  "ffffbfffff9g36/bg11/bg11/bffffbg90/dfdg12/dg181/dg37/dfffdffdg11/dg99/dbffffdg14/dg38/",
  "dbg18/bfffffbg41/bg63/bg51/bbbg11/bg46/bffffffbfbfffbf9fffbf9g39/bg53/d99g131/bffbg50/",
  "bg189/9ffff9fffff9g30/dfffb9bg28/bg29/bg300/bf9fffffffffbg16/bg25/9fff9g247/bfffbfffff",
  "fbffffbg18/dg11/dfffff9g14/dg39/dfff9g11/bdfdfffffbg33/dfffbfff9g12/dg13/bg24/dfffbbg1",
  "26/"]

/-- Packed bitset 52 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask52 : Nat := sunMask% [
  "g50/bffdg354/d9g10/dfffffbffdg223/9dg46/bg11/9g50/bfffffbfffffffffbg35/bfbffbffffffffb",
  "ffbg141/dg20/ddg11/bg16/bg33/bg150/bfffffdg36/bfbfffbfffffbg11/bffffbg13/bbg57/dg17/df",
  "ffffdffffffffdg38/dg142/dfffffdg19/dfffdfffffffdfffdg114/dbffffdfffffdffffffffdg38/dg2",
  "2/bg44/bg116/bbfffffbfffbfbg29/bfffbbg11/bg14/bff9fffffdg19/dfffdg12/bfffffbg22/bg12/b",
  "bg10/d9bg185/bfffffffbg35/bbg144/9ffff9g41/9ffffffdg17/bffffbg12/bfffbg79/dffdg231/dg5",
  "3/dg261/dg25/dg16/bffffffffdfffffdg27/bg11/dfff9g54/dfffffffbfffdffdfffffdg12/bbg16/bb",
  "ffffffdfffbbg126/"]

/-- Packed bitset 53 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask53 : Nat := sunMask% [
  "g10/bdg13/bbg23/bffdf9g550/7f77g15/9fff9ffffff7f7ff7fffff7fbfff15g46/bg11/1g258/bfbdff",
  "ffffff99g10/ddfdffffffffbbbffffbg10/bg29/bfffbg147/75fbff35f1ffffffbg22/7ffffffbbbffff",
  "fffffbg11/bfffbbg13/bbg27/7f37fffffdfbffffffdfbff9ffffffdff5f5ffbfff7fbff15g14/dg13/3g",
  "24/dfbff1g132/7f7ffdff7ff5g18/7d7ff5fffff77dfff5g24/7f7ff7g45/5g14/dbg22/5bffffdbg13/d",
  "ffffffff7g29/dg17/bfb7bfff37f7g20/77f7fffff7ffffffbfbg75/7g15/bfffffff7f7fffff7g21/bg2",
  "9/bfffbbg11/bg12/bfbff93fbff9ffffff99bff9ffffff5dfff7fffff7bbbfff3g11/bg11/7ffff3g12/b",
  "bfffbffffffd9bff1g138/7ffff3ffffffffbfbg19/7g51/bbg11/7g18/3ffff1g30/1dbff1g15/dffffff",
  "ffbg17/bfbfbbg24/9ffff9fffffbffffffbfffb9ffffff7g16/9g24/3ffffbg12/bfffbbg27/dfd7ffdf5",
  "g30/7ffff7g59/7g151/bbg27/bbbfffffffffbg29/bbbfbbfffffffbffbbg255/5fdbff7f3g18/ddf5f7f",
  "fffff9fffff9bg13/dg27/bg10/ddfff1g12/7ffffffff7ffffffff9ffffbffffff7ff5ffffffff9ffffbg",
  "12/bffdg12/bbg12/bfffbbffffffdfffbbg126/"]

/-- Packed bitset 54 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask54 : Nat := sunMask% [
  "g25/bbg23/bffdfdg569/9fff9g23/9dg46/bg11/9g261/dffffffff99g10/ddfdfffffffffbg16/bg33/b",
  "g150/bfffffdffffffbg29/bfbfffffffffbg11/bfffbbg13/bbg29/bffffffdffffffffdfbfffffffffdf",
  "fdffffbfffffbffbdg14/dg13/bg24/dfbffbg137/dfffffdg19/dfffdfffffffdg79/dg15/bg22/dfffff",
  "dg14/dg38/dg19/bfbg45/bg91/bg37/bg29/bfffbbg11/bg12/bfbff9fffffdffffff9dbff9ffffffddg1",
  "6/bg11/bg16/bg12/bg13/bg155/bfbg71/bbg35/dg30/dfbff9g15/dffffffffbg17/bfbffbg24/9ffff9",
  "g12/bfffb9g23/9g24/bffffbg12/bfffbbg27/dfdg625/dfdg14/bg14/dg27/bg11/dg34/dffffbg18/df",
  "fffbg15/dg12/bbg16/bbffffffdfffbbg126/"]

/-- Packed bitset 55 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask55 : Nat := sunMask% [
  "g50/bffdg595/bfffbdg46/bg11/bg261/dg20/dg29/bg184/bfffffdg36/bbbg21/bffffbg13/bbg29/bg",
  "27/dffdg14/dg14/dg13/bg26/bffbg137/dg25/dfffdfffffffdfffdg114/dfffffdbg13/dg38/dg19/bf",
  "bg45/bg129/bg29/bffffbg11/bg12/bfbg27/ddg16/bg11/bg29/bbg10/d9bg230/bg144/9g89/bg317/b",
  "fbfffffffffbg29/bbbffbfffffffbfffbg294/dfffff9bg13/dg27/bg11/dfff9g45/dffffffffdg20/dg",
  "31/bffffffdfffbg127/"]

/-- Packed bitset 56 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask56 : Nat := sunMask% [
  "g25/bg24/bffdg571/bfffbg23/bdg58/bg261/dffffffff9g11/dffdffffffffbg17/bg182/7fbff77f5f",
  "fffffbg29/bbbg40/bbg27/7ff7g14/dffffdffffffdff5f5ffffff7ffff15g14/dg43/1g132/7f7ffdff7",
  "g21/7d7ff5fffff77dg28/7ffff7g45/7g15/bg29/bg13/dffffffff7g49/b7bfff77g22/7g17/bg107/7g",
  "21/bg29/bfffbbg11/bg12/bffffdfffffdffffff9bbffdffffffddfffffffff7bfbfff3g11/bg11/7ffff",
  "7g12/bbg11/bbg146/7g82/bbg11/7g23/dg30/3fbff1g15/dg26/bfbfbbg24/9g17/bfffbg49/7g306/bb",
  "g27/bfbfffffffffbg29/bbbfbbfffffffbfffbg300/9bg13/dg38/dg40/bffffff7ff5ffffffff9ffffbg",
  "12/bffdg26/bfffbbffffffdfffbg127/"]

/-- Packed bitset 57 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask57 : Nat := sunMask% [
  "g10/bg14/bbg23/bffdfdg569/9fff9g11/7g11/1dg46/bg11/3g261/dffffffff99g10/ddfdg10/bg15/b",
  "g181/7dfbff75f5ffffffbg29/bfbg21/bfffbbg13/bbg27/7f3ffffffdffffffffdfbff9ffffffdff5f5f",
  "fbfff7ffff15g14/dg13/bg26/bff1g132/7f7fffff7ff5g20/7ff5ffffff7dg28/7f7ff7g61/bg22/7g20",
  "/dffffffff7g49/bfbg27/77g16/bg101/7g27/bg29/bfffbbg11/bg12/bffff97ffffdffffff9dbff9fff",
  "fffddg12/bfff3g11/bg11/7ffff3g12/bffffbg11/3g143/7g82/bbg11/7g56/bffbg42/bfbfbbg24/9g1",
  "7/bfffbg49/3g50/dfd7ffdf7g35/7g59/7g151/bg28/bfbfffffffffbg29/bbbfbbfffffffbfffbg372/7",
  "g22/bfffffffff7ffffffffdffffbg12/bffdg26/bfffbbffffffdfffbg127/"]

/-- Packed bitset 58 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask58 : Nat := sunMask% [
  "fffffffffbbfffffffffbffff9bbdffffffffcfffdffeffeffbffdfdff9fffffcffffafefffffffffadcff",
  "fffff9fbbdfefefefffffff9ffdffefa8cg138/bffbg32/eg14/bg38/bg140/9bfffffffffbbfff9a9cg26",
  "/dbf9ffffddg14/df99ffffffffdffeffbbbg15/dff8g10/bfbffffffdffdfff8f8f8ffffffdcfffffffff",
  "adffff9dg16/eg18/d9fffdeafafag11/9cdf9ffffffff9ff9fbefffff9fbbfb8ff8feffffffdffcffffff",
  "fbdfbg11/bfffcffafefffffffffcffffffff8ffbfeafbafaffffffffbffbdffcfeg133/cffffffbfffb9f",
  "ccg10/cfffffffff9bfffffbfefffffffb9fcffffffffbffcbfffffffbabeag14/bffdfbffc8g14/efffef",
  "fffffccedcdffffffddfffdffffffdfffffcdefeffffddg13/dfedfcg24/ddffdddffdddfffffffff9f9fd",
  "fffdffffffbffbdg18/9ffbfffefbffffffdffag11/adf999ffffffa8beaffabeg15/cff8dffffffbffbff",
  "ecfffcdffdff98bcf8ffffffdffcfdffffffffbff9ddffffffbfffc9f8fffffffffdf8f9ffffff9cbag14/",
  "99bff9g30/eeeefefffffffeeeg14/efefeg20/efeg15/efeg15/efffeg17/dffffffedeefdfffffffffcf",
  "dfffffefdffffefefcfffffcffdfdffffffffececfdffffffecffedeffffeg24/dffdbbfefffedffffbebf",
  "c8g18/edbfffbdfff9fffffafdbfdffffffffcffcfbg12/eefefaffffffdfffdg16/bbbfffffffffbfbeff",
  "feg10/efffffffbffffffffbfbfffffeffbfefeg19/bbaabefbeg14/effbg14/effffeffffffafffag35/b",
  "g25/effffeafbffaffffffffbffbbfffbfffffffbffff9fdfffdbfbfffcdaef8ffffffdceg11/bfffeffff",
  "fffafff9dg10/efeefaffffffaebefebfbffbffffffbfbg140/bg11/beeag17/effaffffffffbfbfffffff",
  "effffeffffffeeeffeffffffffbfbfeffffag16/bg14/cfffcbfbbfbg24/dfbffdg12/cffcffffffff8df8",
  "98ffffff88feb8aabafbffffffbbbffbg12/9ff9f9ffffffdff9fffffdfdg17/9fffff9g24/9ff9f9g12/b",
  "ffbfbg12/dfffdfffffff9ff9f9effffc9fffffffbbfbg18/dfffffefaffffffdffffeffeffffffcff8fff",
  "fffffcffefcffbbfbg11/dg144/bfbbfbbbfaeffffffffefeg10/bffbffbfaffffffffbfbg20/babefbaab",
  "ffbffffffbffffbeffeeeg12/eceg10/eacaffffffffefdffffefffffbfffcdefeg31/aebag15/dfffffff",
  "8ag127/9ff9ffeeffffdffdffeeg10/dcfcfffffffff9ffffeffffffffdffe9f9fffffffffcfdfffffffff",
  "cfbfffafbffffffff9dfffffdg27/bcffecafffffffffeffffffffdffffbcfff8fffffffdffdffffffffcf",
  "fe9affffffcffeafeffffbffffffdfffdbcffdcg121/"]

/-- Packed bitset 59 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask59 : Nat := sunMask% [
  "g20/bfffffbg23/bffdg65/dg370/bfffffffffbfffffbdg28/bfbffffdg67/bg15/bfbffffffdg16/9g36",
  "/dffffdfffffbg11/9fffbffffffff9ffffbffffff9fbbfbfffdffffffffdg11/dfbg18/bg20/9ffbffbfb",
  "ffbffffffffbffbg146/bfffbffdg22/bg15/bffdg20/bfbfbg23/bg132/bg44/bfffffffffbg23/bfbfff",
  "ffbg19/bg18/ddffdffbfbff9ffffffdffffdg12/dfffffffbg27/9fbg15/9fbg146/dg11/dg11/dg53/dg",
  "35/bffffffdffffbfffdg20/dffffbg15/dg31/bffffffdg262/9fffffdbfbfffffbff9ffffffdg13/bg15",
  "/bg23/bfbfffbfbffbffffffbg142/bg11/bffbg31/bg33/bfbffffffbg36/bfbffbg26/bg45/bfbffbfff",
  "fffbfbffbg12/9ffff9ffffffdff9fffffdfdg66/bffffbg12/dg11/9ffff9fffffd9fffffffbg21/dffff",
  "fffbg33/dffffdfffffbg11/dg146/bbfbfffbg22/bffbg15/bg22/bfffffbffbg11/bg60/dg35/bffbg28",
  "9/bfffffbg28/bg35/bffffffbffffffdffffbg126/"]

/-- Packed bitset 60 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask60 : Nat := sunMask% [
  "g20/bffffbbg23/bffdfdg27/dg541/9fff9g17/bfffff9dg46/bg11/9g15/dffffffffbfbg29/bg30/dg1",
  "4/bfbffbffffffffbffbg139/dffffffbfffb9g23/bbfffffbfffffffffbg184/bg12/bg22/bffffffffbf",
  "ffffffffbg11/bfffbbg13/bbg39/dffffff9bfffffffffdg13/bffbddg13/dfffffffffdfffbg24/d9bff",
  "bg143/dg23/dg27/dfffffffffdfdfdg54/dffffffbg22/dfffffdg14/dg11/dg26/dg21/bg12/bg32/bg1",
  "94/9fdfffdbfbffffdbff9ffffffddg12/bg15/bg16/bg12/bffffbffffffbfbg155/bg29/bfbg42/bg31/",
  "dfffdbfbffbg24/dfbffdg15/dffffffffbdfdfdg12/bfbffbffffffbfbffbg12/9ffdf9ffffffdg10/dg1",
  "7/9fffff9g24/bffff9g12/bffffbg27/dfdfffffddg44/dg49/dg151/bg24/bg45/bbbffbffffffbffffb",
  "g56/bfffdg194/dg27/dg11/9g13/dfffffdfffffffffdfdg15/bg10/bdg33/bfffffbg18/dffffbffffbg",
  "10/dg12/bbg17/bffffffdffffbg126/"]

/-- Packed bitset 61 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask61 : Nat := sunMask% [
  "g10/bg15/bg23/bffdfdffbg60/dg505/dfff9g17/bfffff9g47/bg11/bfdfdg255/dg10/bdg13/dg10/bg",
  "15/bg50/dg133/9fdfffdffffffbg22/bffffffffbfffffffffbg30/bbg16/dg30/bff9fffffffffdfdfff",
  "fffffbff9g56/bff9g143/dg11/dg11/dg147/dg60/bg45/bfbg159/bffbffffffffbffbg12/bffff9ffff",
  "fdffffffddbff9ffffffddg12/bg15/bg29/bffffbffffffbg157/bg31/bg42/bg68/bg45/bfbffbg24/9f",
  "fff9g17/dg17/bg66/dg16/9g14/bffbg26/bg44/bg194/bg39/bbbffbg11/bg32/bg23/bfffdg329/dfff",
  "fbg18/dffffbdfffbg42/bffffffdfffffdffdg122/"]

/-- Packed bitset 62 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask62 : Nat := sunMask% [
  "g20/bfffffbg23/bffdg17/eg11/dg17/eg16/ecg138/bffbg32/eg53/bg151/bfffffadg28/bg90/9f8ff",
  "ffffdg11/dffff9g17/eg18/dffffdeffffag11/9cg11/9fffffefffff9fbbfbaff9ffffffffdg11/dg17/",
  "dffbg11/dffffffffcffbfeg14/bfffdffffeg140/bfffbffdg22/bfffffffefffffffbffdg11/dg55/eff",
  "ffffefeg21/dfffffcg23/dffdfcg30/dffffdg24/bffbg22/bfffefbfffffffffag11/eg19/bg19/eg13/",
  "effffefffdffbfbff8g11/dg24/eg16/dg24/bfbff9g30/efeffeffffffffeg15/efffeg85/effffdg11/d",
  "g38/effdg12/effffeg35/efffffbeffdg41/dffffffffeffdg14/effffeg114/eg35/effffeffffffeg65",
  "/effffeeg34/dffffffbfffffeffff8ffffffdg17/eg11/9g11/effffeffffffeffffebffffbffffffbg15",
  "4/bffbg39/effffeffffffefeg15/effffag36/bfbbfbg26/bg15/eg23/effffabfbffbffffffbfbffbg12",
  "/bg11/dff9fffffdfdg48/dffdfdg30/dg11/dffffdeffffe9fffffffbbfbg18/dfffffefbg11/effeffff",
  "ffcg11/cffffcfffffbg158/bbfbfffbg28/bg12/bg25/befbffbg11/beg19/eg11/eg23/bfffdfffeg34/",
  "bg24/eg264/bfffffbg24/dfffeg19/cffffeffffffefffffeg11/dffffbg126/"]

/-- Packed bitset 63 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask63 : Nat := sunMask% [
  "edffcc89ff9fb99fd9c9afff9d9f9f9fbf99899ffcffffffcf8f888d8f8fbf9fd9898fcf8bff889bff998d",
  "8f8f99dfbbefeffecbeffafdcfffc9af88edfdfc89fdffb9fffdc9fdfaaffffad9fdf999fdf9ffffff89fd",
  "f88dffffa9fff88ffdffcbfdfa89fdf88dfdf899fff8abfffadbfdf9effffea9fff899999989fd99a98fe9",
  "8989fbffefef8f89a9cfcffdffffff898999afafag13/898989a989998d8989fffffffbaffbcfcdffcdcff",
  "f898b99fffffffbfbbaab8fc8898bffcdcfcccfcfecc98ffaffffff999f998d8f8fa98f88898b8f898b8f9",
  "99f998d8b888f9fa9ffffffcfcbf8cdfffc89ab8fc9f9fec9f9bfffffffc989facd898ad9898ac98dfafff",
  "fffc98f8fed8f9ffdddceebabafc9898ac9899acf89fac99faafbbffbcfc9facdcffec98b8a8ff98889f99",
  "8ffffff89f9fffdfb888bf98c8dfdf8ffffff89f9f88dffcfadfd8889ff8f89ff88f9f9988df98c99ffbda",
  "bfffadbf9f8ddfffc99fb998dfdf88ff9f8ad8ff98d89fa8d89f88f89fc9dfdf9ffffff8df9f88d8fffad8",
  "ff88f89ff8d8bf8fd89f89d99f98ddffcafaffacfc9f8cdcffcaf8bf8a9f98ca9f99affffffabe9fafffff",
  "fa9c988e9cdfaffffffa9cd88bdff9fb9cd88a9c98fabebaaefdd98edcdccaddfa8abeffbefc9f8edcffcb",
  "9db99a9adf8f9fff8f98ff8ad8dffadfdf8fd8dfaaf8df8ffffffb99ff9adffffa98df8b98dffa9cff8a98",
  "df8ad8df8abbffaabaffaebcdf8edcffce9cff889c9fc89fd98a99fe88989fa8d8d88cfcdcc899df8fffff",
  "f8989f88d8fffb99d99f98f8fababaa8f89b89dc988899fafabaffaffc9f8efeffe8f8ff8effffebfffbae",
  "fafeaafafffafafaaafafaaafag15/afafafafafaaafafafafafbfafafbaafafaabfbfaaafaffafffffbef",
  "effeffafab899dc8fbfddbe99fc8899dfa8f9de8f99dc89f9df8g12/8d9fcfa99fec89fdcf899dcc899fd9",
  "8dddc88d9fe8ffffffcfddf8cddffcffffff89898aa9fffaffffffcdddff8d89aa8d898ac98dfafffffff9",
  "89fa8daf8fa98f8a99b99f89898a89899b9d999b999faaabaffadbc9fecdcffe898b8acdcfcccdffdfefff",
  "cdedcffecdcffcedcfccefcffcg12/cfcfcffdcfcccdcfcfcdcfcccdcfdccdcfdcddffedefeffeefcffccd",
  "cffeefefff89f99889f998fdffcc89fffa8df98f8df988g12/89ff898dff8fa9fff889f98f8bf98899f999",
  "8df988afffa8abfffeebf9f9cdffff89fb8feddfcfedffdcffffffeddffeefffeefdffcceddffcg12/eddf",
  "cfeddfcceddfcfedffcceddfdceddfcfeddfedeffffeefdffdfffffffddfccdddfddffffffedcfcccdcffe",
  "cdcfccdddfddcdcffcffffffcdcfcefdcfcffdffddffffffcdcfcccdcffdcfcfcdcddfecefeffecfcffded",
  "cffccdcfcccdcdecfdfddcedcfccefefffcdcdcccdcdcccdcdfcffffffefefefcfcfcffddddddddddfffef",
  "efcdeddccdcdcecdffecefeffecffdfcefefffffffffcffdccc9f99fff9fd9ffffffcd8988cf898ac98df8",
  "g12/cdcfcfedcdcfc9898feb8989c989fccda988c99fa8ebaffbdbf9f9cdcffcc98bc8bd99f9adfd98fd8f",
  "c8ad8dfaad8998ad9988g12/ad8988ad8f9fffffffaf89ffbd89a8ad899aad8988ad9fa8ffffffefcbf8fd",
  "cffefddfdf8b8b888bfbfcabcfc88f8bfa8f8b88cfcfcc9b9ff9ffffff8b8b888f8f8fffffff8f8f8f8b8b",
  "898bab9cffab8c8f9fa8bbbffbcbfbf8ffeffeffffff89e9a889f9d8a9efcac9e9ffcdfdfc8fe998afeffa",
  "fffffff9fd88fdef8fa9eda889ef8f89e98889eff88fed8889ffe8abeffaebebfacdeffc89ebcac98f988f",
  "ff98a99fd8898fff8d9f988d8fdg13/898fd88d8f9fb98f98f98f9f898f98899f9f8d8f98899ff8abaffac",
  "fcff8ddcffcffffff8989f8f9f998a98fc88989fa8d8d889d99998f8df8fffffffbabaa8f8f8fa98d88abe",
  "bag13/8d99888b9faaffffffdfc9f8cffffc898b88e99ff8e9f9f8edcffce989faedf9f8e98ff8e98ff8ff",
  "ffffe98df9ed8fffe98df8f989ffe98dfcffffffedcfffeb9ff8ebaffbebc9f8ffcffce98bff89c98fffff",
  "ffa9cfcfbbfbfffdcdcfc9c98f89edffffffff89c98f8def8fa9cfafffffff8ff9efabebff8fe98f89dfef",
  "ffffffdbf9ffefefffcdcfcfddddfd89f998edffce9999fbad8f888f8988bf9df9ffffff8989888f8f8fb9",
  "8d888bf98fffffffcdeddc8d9b8c8f9facabffffcff9f8ffffffe98b88a9899f89f9ffad8fdf89a9ff8daf",
  "9fc9c99f898dffffffff898b9fafafffa98d9f8f89dfc9c99f89899f8df99f999fffffffffdbc9ffcdffff",
  "d9fb9fc9f989c9f998f9ffe8ebfffacdf9c8ebfbabeffffag12/ddff9febffaaffffffcff988c9f99ccdf9",
  "88ebffaaebfffacbf9facdfffcebfbbag120/"]

/-- Packed bitset 64 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask64 : Nat := sunMask% [
  "cdffcc89ff9fb99fd9898fff9d9f9f9f9f99898ff8ffffff8f8f888d8f8fbf9f99898f8f89ff8899ff998d",
  "8f8f999fb9efeffecbcff8fdcfff898f88cdfdfc89fdffb9fff989fdfaaffffa99fdf999fdf9ffffff89fd",
  "f88dffffa9fdf88ffdff89fdf889fdf88dfdf889fff8abfffadbfdf9effffe89fff899999989f999a98fc9",
  "8989fbefefef8f8989cfcdfdffffff898989afafag13/8989898989998d8989fffffffbaffbcfcdfdcdcff",
  "d898b89fffffffbfbbaa98fc8898bffcdcfcccfcfcc898ff8ffffff999b998d8f8fa98f88898b8f898b8f9",
  "99f998d8b888f9fa9ffffffcbcbf8cdfffc898b8fc9f9fac9f99fffffffc989facd898ac9898ac98dfafff",
  "fffc98f8fcd8f8fedcdceebabafc9898ac9899acf89fac99faafbbffbcfc9facdcffec98b8a8ff98889f99",
  "8ffffff89f9fffdf98889f98889fdf8ffffff89f9f88dff8fa9fd8889ff8f89ff88f9f9988df98899ffb9a",
  "bfffacbf9f8cdfffc99fb998df9f88df9f8ad8ff98d89fa8d89f88d89f89dfdf9ffffff8df9f88d8fffad8",
  "df88d89ff8d89f8fd89f89d99f98d9ff8afaffacfc9f8cdcffc8f8bf8a9f988a9f998ffffffa9c9fafffff",
  "fa9c988a9cdf8ffffffa9c988bdff9fa9cd88a9c98fabebaaafc998edcdcca9dfa8abeffbefc9f8edcffcb",
  "9db99a98df8f9fdf8f98ff8a98dffadfdf8f98df8af8df8ffffffb99df9adffffa98df8a98dffa98ff8a98",
  "df8ad8df8abbffaabaffaebcdf8edcffca98ff88989f889f998a98fc88989fa8d8988cfcdcc898df8fffff",
  "f8989f88d8fffb99d99f98f8fababaa8f89988d8988899fafabaffaffc9f8efeffe8f8bf8efeffeafffbaa",
  "fafeaafafffafafaaafafaaafag15/afafafafafaaafafafafafafafafbaafafaaafbfaaafaffafffffbef",
  "effeffafab899dc8f9fdd9a99fc8899dfa8f9dc8f99dc88f9df8g12/8d9fcfa99dc889fdcf899dc8899dd9",
  "8d9dc8899fe8ffffffcfddf8cddffcffffff89898a89fffaffffffcdcdff8d898a89898a898dfafffffff9",
  "89fa8d8f8fa98f8a99999f89898a89899b9d999b899faaabaffacbc9facdcffe898b8acdcfcccdffdfefff",
  "cdcdcffecdcffccdcfcccdcffcg12/cfcfcfedcfcccdcfcfcdcfcccdcfdccdcfcccddfedefeffecfcffccd",
  "cffcefefff89f98889f998fdffcc89fffa8df98f89f988g12/89ff898dff8fa9fdf889f98f89f98889f999",
  "8df9888fffa8abfffacbf9f9cdffff89fb8feddfcfedffdcffffffeddffeefffeeeddfcceddffcg12/eddf",
  "cfeddfcceddfcfedffcceddfdceddfcfeddfedeffffeefdffdfffffffddfccdddfddffffffedcfcccdcffe",
  "cdcfccdddfddcdcffcffffffcdcfccfdcfcffdffddffffffcdcfcccdcffdcfcfcdcddfecefeffecfcffdcd",
  "cffccdcfcccdcdccfdfddcedcfccefefffcdcdcccdcdcccdcdfcffffffefefefcdcfcffddddddddddfffef",
  "efcdcddccdcdcccddfecefeffecffdfcefefffffffffcdfdccc9f99fff9fd9ffffffcd8988cf8988c98df8",
  "g12/cdcfcfedcdcfc9898fc98989c989f8cd8988c99fa8ebaffbdbd9f9cdcffcc98b88bd99f9adf998fd8f",
  "c8ad89faad8988ad8988g12/ad8988ad8f8fffffffad89ffad8988ad8998ad8988ad9fa8ffffffefc9f8fd",
  "cffcfddfdf8b8b888bfbf8ab8fc88f8bfa8f8b88cfcfcc9b9ff9ffffff8b8b888f8f8fffffff8f8b8f8b8b",
  "898b8b98ff8b888f9fa8bbbffbcbfbf8efeffeffffff89e98889f998a9efc889e9ffcdfdfc8fe988abeffa",
  "fffffff9e988fdef8fa9ed8889ef8f89e98889eff88fe98889ffa8abeffaebebfacdeffc89eb88898f988f",
  "ff98a98fd8898fff8d8f98898f9g13/898f988d8f9fa98f98f98f9f898f98898f9f8d8f98899fb8abaffac",
  "fcff8cdcffcffffff8989f8f9f998a98fc88989fa8d89889999998f8df8fffffffbabaa8d8f8fa98d88aba",
  "bag13/8d8988899fa8ffffffcfc9f8cffffc898b88e98ff8e9f9f8edcffce989faedf9f8e98ff8e98df8ff",
  "ffffe989f9ed8fffe98df8f989ffe989f8ffffffedcfffe99ff8ebaffbebc9f8ffcffce98bff89c98fffff",
  "ffa9cfcfbbfbfffdcdcf89c98f89cdffffffff89c98f8dcf8fa9cd8fffffff8ff98fabebff8dc98f89dfaf",
  "ffffffdbd9ffefefffcdcfcfddddfd89f998edffcc9999fb8d8f888f89889f9df9ffffff8989888d8f8fa9",
  "8d8889f98fffffffcdcddc8d89888f9fa8abffffcbf9f8ffffff898b8889899f89f9ffa98fdf8989ff8d8f",
  "9f89899f898dffffffff89899fafafbfa98d9f8f899f89899f89899f8df99f999fffffffffcbc9ffcdffff",
  "99fb9fc9f989c9f998f9ffc8ebfffacdf988ebfbabeffffag12/ddff9febffaaffffffcff988c9f998cdf9",
  "88ebffaaebfffacbf9f8cdfffcebfbbag120/"]

/-- Packed bitset 65 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask65 : Nat := sunMask% [
  "ffffff8fffdg19/9fbfff8f9fffffffffdfffcfcfffcfbfbfffag17/8f8fcfffffffffefffcfefffffdfff",
  "ffafffffffff9g23/dffdf99ffff9ffffffdffffdefffffaffff8afffffdffdfbffffffaffdfafffffafff",
  "ffbdffff9ffffffaffff8g130/beffefeg13/cfefeccf8ffag12/efefafaf8ffeffefbf9f9fffffffff8f9",
  "fbbff9fb9ffffffcfcg47/d9fbff9fffffffffdfffdfff9fdg10/bg14/df99ffffbffbfffffbdfdbfbdg17",
  "/8ffffcg18/9ff9ff8ffff8ffffffdffdfddfffdfaffdfaffffffdfffd9ffffff8ff9cefffffdffffffdff",
  "ffafffffd9ffbf9ffffff8ffbffffeg15/8f89ff9g11/dffdffdfcfffbfafffbfffff9f9bffffffff9f99f",
  "fffdfffafefffdfcbffcfdfffafcbg32/afeda8ffdffag18/bfcdf8affbffbffbfbffffffefcdceffffb8a",
  "fefffefeff8efdffdg38/9ffbaf9ffcg11/defffffefddfeg11/dffffffaffdfaffffffbffffbefdff8efd",
  "ffdefdff9ffffffbfffbfffffeg13/efefeeefbffag42/bffbbbffbfffbffffbffffffefffffafaffag11/",
  "eg18/efffeeg18/efffeffffffeg18/efffeffffffeeg21/eg34/dfcg18/cfffffbfbffeafffff9f9dfdff",
  "ffff8ffdfafffff8ffffffcfdff8g42/efebeaefeffeg12/efefefefeffafffbfffffffbg11/bg11/bfffb",
  "feefffffefebebg246/efffdg24/effdffeg12/efdfdfefdffeg10/dfffffffefffdfffdfffeffffeefdg1",
  "1/dg19/eg19/cfcffcffffffdfffffffefeg25/cfcfeffffffeffffffcfcfffeffffdcfcffcg11/eg24/ef",
  "fffeg42/effffeg12/effffeeg17/dffbg20/dffdbg23/dffffdffffffbg13/dff99g12/bfffbffdfffffd",
  "ffffbffffffafffbeffefeg13/efffeeg16/cdefcf9fffffffffefffff9ff9ffffffbfdf9bfffff8ffffff",
  "effff9g18/affbfeffefeg13/efefeebfbffbg10/efffafafffffffffeg17/abbeffbffbbffffbeffbfeg1",
  "8/bffbg20/9ff9f9bffffafffffffffdffffffffbfedf8bfefff9ff9f9ffffffbfeffafffff9bfeffaffeb",
  "fadfffff9febfag48/dfffddcf8fffffcffdffffbf9f9fddffffff8f9f9eff9ffdffeffecfcffcg23/dffe",
  "g15/9f9ff9cfcffcg18/af8ff8efebg14/afbbfffffffaffffffffcbf8cffffdg15/bfcffeg17/8ff8efeg",
  "14/dffffffef8df8ffebg14/efcfffffffffefefffefcbfeffdffdef9bg34/cfffafeg12/dffefffafffef",
  "ffffffffbff9g16/dg12/bffefffffefcfefffffffcfffddffffeg13/8fb9b9bfbffbffffffdffdcg12/eg",
  "18/8fbb8effffffaffffffffbfaffffffeffba8g126/dffbfdg18/effbfbfffffag12/dfffffeg14/df9ff",
  "ffffeff9ffffffffefffffcffbfacffffdfffbfbg120/"]

/-- Packed bitset 66 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask66 : Nat := sunMask% [
  "g30/9fffffbg17/cfffffbfffffbg17/8g17/cg47/dfffffbg11/dfffffefffffag11/dg11/ag17/dg11/b",
  "g136/eg18/cffffcffdffbg18/eg13/9g17/9fffffffffcfdg47/dbfbff9fffffffffdfffffff9g27/df9f",
  "ffffbffbfffffffffbfbg18/effffeg18/9fffffbffff9ffffffdfffffdfffdfaffffaffffffdfffd9ffff",
  "ff8fffeeg12/dffffbffffff9ffff9ffffffefffffffeg15/8f8bffbg11/dfffffdfcfffbfffffbfffff9f",
  "9fffffffff9f9g15/dfebffffffffbffbg34/eff8ffdffbg18/bffff8affbffbffffbffffffefdfeefffff",
  "fffefffeffff8g44/9ffbbfbg14/defffffeffffeg18/affffag11/befdff8g11/9g16/eg67/bffffbffbf",
  "fffffffbg12/bffffag30/eg23/efffeg25/efffeg85/eg10/eafffffffbfffffffffaffffafffffafffff",
  "feffffag66/efefeffffffbg11/bg23/bfffbfefffffffffbeg276/eg18/efdg19/dg15/dffffffffeefdg",
  "31/eg21/dffdffffffdfffffffefeg25/cfcfeffffffeffffffcfcg14/dg84/eg17/eg47/dg27/dg25/dg1",
  "6/bg12/dffffbg14/eg20/eg16/cdffcfdfffffffffeffffffff9ffffffffdffbfffffag11/bg18/effffe",
  "g18/efeffebfbffbg10/efffafeg27/affeg90/bffff8bfffff9ffff9ffffffbfeffbfffffbffeffag12/9",
  "ffbfag48/dfffffcf8g15/bfbfffffffffeffffeff9fffffeffedfdffeg26/eg15/dfdffdffdffdg18/eff",
  "ffcefeg15/eg10/effffffffeffcg23/effeg17/8ff8g17/dffffffeffff8g18/efcg11/efffffcbg50/bg",
  "21/eg33/dg12/bg284/eg23/dfffffeg16/dffffffeg17/eg137/"]

/-- Packed bitset 67 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask67 : Nat := sunMask% [
  "g30/bfffffcg11/dfffffcfffffbfffffag17/ag17/cg53/dg11/dfffffefffffafffffafffffdg11/ag17",
  "/dg11/bg136/eg18/effffeffdffeg18/ag11/bf9fffffffffbfbffbff9fffffffffcfdg48/bfbg12/dfff",
  "dfff9g48/bfbg18/cffffcg24/cffffcffffffdfffffdfffffaffffaffffffdfffd9ffffffaffffeg12/df",
  "fffbffffff9ffff9ffffffcfffffffeg15/afabffdg11/dfffffffdfffbfffffbfffff9f9bffffffffbfbg",
  "11/efffdfebffffffffbfdbg34/efeaffdffeg23/9affbffbffbfbffffffefffeeg12/effff8g44/bfffef",
  "fffeg12/efffffeffffeg11/dffffffaffffag11/befdff8g11/9g150/efffeg19/efffeg25/efffeg29/e",
  "g36/eg18/eg10/eafffffbfbfffffffffaffffafffffaffffffeffffag44/effeefeffeg12/efffeffffff",
  "eg41/eg10/eg276/effdffeg12/efdfffeffffeg10/dg15/dffffffffeefdg11/dg19/eg21/dffcffffffd",
  "fffffffffeg25/efffeffffffeffffffcfdfffffffffdffffcg11/eg24/effffeg42/effffeg12/effffeg",
  "18/dg98/bffffffffdg11/effffeffeg19/eeg16/cfefdg11/eg20/bfffffag11/bg18/effffeg18/efeff",
  "eg16/efffbfeg27/affeg12/effffeg53/eg18/bffff8bfeg15/bfeffbfffffbffeffaffebfaffffff9fff",
  "fag48/dfffffefbg15/bfbfffffffffeffffeff9ffffffffedfcffeg26/eg15/bfbffbcfcffcg18/affff8",
  "efebg14/afbffffffffaffffffffebf8g23/cg20/bffaeg23/effff8fffbg14/eg19/dbg46/efffefeg15/",
  "efffeg57/dfeg247/dffffdg18/effbfbfffffeg12/dfffffeg16/9ffffffeg17/cffbfeg132/"]

/-- Packed bitset 68 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask68 : Nat := sunMask% [
  "ffffffbg23/bfbfffeg17/eg29/efeg11/efffffeg50/bfffffdg11/dg11/cfffffffffdg13/afffffafff",
  "ffbg17/8g150/efffffcg35/9g11/eg17/eg50/bfbg12/dfffffffbfdg42/bfffbg20/9ffffdg24/cffffc",
  "ffffffdfffffdg10/affffffdffff9g17/dffffffdg11/9ffff9ffffff9fffffffeg15/bfbbffdg11/dffd",
  "g10/bfffbfffff9fbbg10/bg15/dfebg44/afffeafffffeg20/edf8affbffbffbfbffffffefefeefffff9e",
  "fffffefeg47/bg21/eg29/eg29/eg155/efffeeg18/efffeffffffeg18/efffeffffffeeg21/eg36/eg18/",
  "dfffffffbffeafffff9fbdfdffffffeffffafffff8ffffffcg47/efefffefeffeg12/efffeg55/eg280/eg",
  "29/eg18/eg11/effffeeg53/cffffcffffffdg35/efffeffffffeffffffcg16/cg36/effffeg42/effffeg",
  "156/bfffffffeg59/bg14/bfffffag54/efeffeg32/eg17/affeffffffbffffbeffbg55/efffffffffdg10",
  "/edfcg20/effefffffdffeffeffefffffffffdffffeg48/dfffffefbffffffffdffffffffbfffffffffeff",
  "ffeffbffdffeffecg28/dffeg15/bfbffbcfeffcg20/aff8efebg14/efbffffffffaffffffffeg47/bffae",
  "g25/bdfag18/eg11/effffffffbffffffffeffbg34/efffffeg12/dffffffefffeg303/dffffdg18/effbf",
  "bfffffeg12/dg20/df9ffffffeg11/effffffffbg11/bfbg120/"]

/-- Packed bitset 69 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask69 : Nat := sunMask% [
  "g30/9fbg19/efefffeg25/efefefffffffffefffdfeg50/9fffff9g11/dg11/cg11/bg11/afffffafffffb",
  "g17/8g150/cfefffefeg15/efffffffcfffffefffbfdg17/dfffffffffefdg47/dbfbg20/9g38/bffffffd",
  "fdg51/affff8ffffffdfffffffffdffffffaffffffdfffd9fffffffffbeeg12/dg11/9ffbf9g14/eg15/9f",
  "bbffbg11/dg13/bfffbfffff9fbbg10/bbg14/dfefffffffffaffbg32/afffe8ffdffag20/cff8affbffbf",
  "fbfbffffffefffeefffffbffffffeg53/bffffcg11/deg10/eg18/effffag12/efdg14/9g16/eg15/efeeg",
  "51/bfbg24/affffag30/efffeg19/efffeg25/efffeg29/eg36/dg26/bffeafffff9f9ffdffffffeg10/af",
  "fffffcfdg51/efeffeg12/efffeg55/efffeg276/eg20/dfdfffdg13/dfffffffefffffffdffffffffeefd",
  "g56/cffffffdfffffffffeg25/efffeffffffeffffffcfdg14/dg36/eg113/dg27/dg28/bg26/dg19/eg37",
  "/cdffdfdg30/bfffffag54/efeffeffbffbg10/efffffefffffffffeg17/affeffbffbg59/dg26/effcg11",
  "/dffffffffeg11/effeg12/dffffeg48/dfffdfefbg17/bfffffffffefbffeffbfffffeffecg31/eg15/9f",
  "bff9efcffcg20/8ff8efebg14/efbbfffffffaffffffffeg47/9ff8eg16/dffffffff9ff8g18/eg29/effb",
  "g34/dfffbfeg19/efffeg29/dg57/9ffbf9g81/bfbg150/eg10/eg35/dffffffeg155/"]

/-- Packed bitset 70 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask70 : Nat := sunMask% [
  "ffffff8g23/bfbffbcdfffcffffffdfbff9dfbfffbffff9afefff8ffff8bbfff9ffffffd9fffbffeffecfe",
  "ffaffefffcdg10/8g28/bdffffdffffffdffdf9cfffffaffffc8ffdffdffdfbaffff8g11/8efffffdffdf9",
  "ffffffaffff8g127/bfbbbffffeg13/efffeefffffeffffffd9ffd9ffffffa9bfca99fb9f8ffbffb9bf99f",
  "fffffffbfa9ffffffcffffcffffff8dbbafffffffcffbg21/bfbebg12/dfbfdfefbf9ffdfdceffffffcfb9",
  "faebbfbaffffffcdffeefbbffbfffbfbeffffeg12/8bfff8g24/cffffcffffffdffff9dfffffbffffafbff",
  "ff8ffff8fffffcffffffdbfffdabfffadbfff8fffffc9ffffbffffff8ffbf9edeg15/afabfeddfffdfffff",
  "fddf9fffdffffadaff88fefff8fabf9fdaff8ffffffcdfffcafaffadff9ffffeffcefeffeg30/efefeefde",
  "ffefffffffbfdfffffffff9fdd9a9f98fafebfaffff99ffffffedffa8ebffffefeff8efeffcbdfb99g13/d",
  "g18/bfffeg12/9bfffedg10/b9fdffag17/ebbg10/bfdffefffffeg136/ag18/efffeeg18/efbfafafafea",
  "ag11/afaffeffffffffbffaafaffffffffbfffffeffefeffffffffbfffbfdffcg18/adffffeg12/cdffeff",
  "dbfee89ffcf8fbdfea9bfdbffffffcffffaffffffcffdfacg41/efeffeefeffeg12/efffefefefeeffffff",
  "ffeffeeg19/effefffffeefeffeefefeeffffffefffffffffdg19/effffcg12/efffcffdefcfedefffffff",
  "fdedefdcfffffffdffedefeffefffffcefeffeefefffffffffcffffdg18/effffeg17/dcfffffeffffeg11",
  "/dfffffdffffffeffffceffffefffffdcg17/eg27/eeeffffeg18/effffeffffefeffffefffffeffffffef",
  "ffefeffffeeg53/cffffcffffffddfffffdffeffdfffdg12/edg10/efffeeffffffcffffdfffffccdfffcg",
  "11/cg24/cfeffcg12/dffffffffdfdffffffffefffefeffeffffffcffffcefeffecffdfcefeg15/dbfb9g2",
  "6/dg17/dffdffdfddfd9f99ffffffffdg10/d9ffbfffffffdbf9ffffffffddffdfffffffafffbaffeg15/a",
  "fbffag14/bfffefbfbfffffffafffffbfffffffafbaffffffffbffag11/bg19/bfffcg18/effffedffffdf",
  "fffffdbbfd9dfbfdg11/cf8fbff9afbfdcg12/bfbffbcffff8g18/8bfbf8eg17/bffbfbeffffefffffffbf",
  "df9ffffffefedfc8befffffffffabeff8ffffffcbfff8abeffaebebfacfeffc8feffaffffff8fff98edffd",
  "g13/afag15/d9bff9efbffff9ffd9f9efbf8faff8a9bf9fffffffcdfffdabbffacfeff8ffeffcg13/bfff8",
  "edeg15/bfbbfbcfeffcfffffffffbfbffffffadadf8ebebg20/cbbffaffffffffe9f8cffffc9dbbf9g11/e",
  "g20/bffaedfffcffffffffbff9ffffffebbdf8f9f9ffeffffeg12/ebbff8ebbffffbf9fffffffcedfbg14/",
  "edefcg13/ebefefeg12/9f9dfefffaffbffeg25/ebffeg13/efefffedefcg128/bffffeg17/efffffcdg10",
  "/d9fbffefffffbbfdff8ff9ffcfffffag11/d9g10/dfffffcfffffddfbffffffffcfffdcfdffeg13/ebfbe",
  "beffffeg12/ddff9fefffefffffffeffdf9e9ff9g13/ebfffadbf9fecffffceffbfbg120/"]

/-- Packed bitset 71 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask71 : Nat := sunMask% [
  "ffffffdg23/bfbfffdg11/dfffffdfffffbfffffbg35/dg23/dg41/dfffffdfffffbfffffbfffffdg29/dg",
  "11/bg132/bfffbg36/ddg10/bbfffffbffffbg22/dffffffdg11/bg36/bfffbg12/dfffdfffbg33/ddffff",
  "fbfffffffbfbg18/dbfff9g24/dffffdffffffdfffffdfffffbffffbfbffffdffff9g12/dffffdbbfffbdb",
  "fffbfffffd9ffffbffffffdffbg20/bfbfffdg11/dffdffffffffbfffffbfffff9fbbg14/dfffffbfffffd",
  "ffbg51/dg25/df9bffbffbffbfbg13/dfffdfbfffffffff9fffffdg55/dfffffdg10/bbg35/bg263/bfffb",
  "g23/bg30/bbffffbfbg32/bg540/ddfffffdg46/dg10/ddffffdg11/dg24/dffffdg21/dfdg24/dffffdff",
  "ffffdffffdg239/bg19/bfffdg24/dffffdg10/dfdfbg39/bffffbdffffdg18/dbfbf9g39/dg11/dfdbbg2",
  "2/dffffdbbfffbfffbfbdffffd9ffffbg48/dfffffffbg10/bffffbg17/ddffffbbffffdg28/bg18/bfbff",
  "bdffffdg18/bffff9fffbg20/dg14/bfddffffdg69/dfdg47/dg37/bg17/dfddffffffffbg56/dg128/bg2",
  "9/dg22/bbfdg27/dg34/dffffdg19/bfffbg18/ddg19/dg21/bfffbfbfbffdffffdfffffbg120/"]

/-- Packed bitset 72 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask72 : Nat := sunMask% [
  "ffffffdg23/bfbffbdffffdffffffdfbffbdfffffbfffffbg10/9bffffbg30/dg11/dg47/dfffffbg11/dg",
  "41/bg136/bg36/d9fffbffffffbbfffff9ffff9fffffbdfff9g11/dg18/9g136/bg24/dffffdffffffdfff",
  "fbdg10/bfbffffdffffbfffffdffffffdffffdfbfffbg11/dfffffbffffffdffbg20/bfbfffddg10/ddf9f",
  "fffffffbfffffbfffffdfbbg14/ddffffbfbg190/9bffffdg10/b9fdffbg178/bg44/bfffbffffbbg11/bg",
  "17/bfbg56/bg18/ddg10/b9ffff9fbdfff9fffbffffffdg545/dg11/ddg29/dg33/dg17/dg24/dffffdg12",
  "/dg35/dffffdg33/bg53/dfffff9g82/bffbg20/bfbg24/bg47/dg24/dffffdg12/dfbg15/9fbff9bg17/b",
  "ffffbg24/dffbf9g23/bg13/bfdfbfffffffffdfdbbg15/9ffffffdffffdbbfffbg12/9ffffbffffffdg41",
  "/dfbfffffbg10/dffffdffffffdg10/ddffffbfbg32/9g18/bfbffbdffffdg11/bffffffbffff9g24/dg17",
  "/dffffd9fbff9g63/dfffdfdg101/bg225/dg23/bfdg14/bg12/dg34/dg24/bfffbg19/dffbg16/dfffbg1",
  "7/bfffbffffffdg131/"]

/-- Packed bitset 73 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask73 : Nat := sunMask% [
  "ffffff9g23/bfbg15/dfbfffdg11/bfffffdg17/dg395/dg49/bffffffdffffffffdffdg14/dfffffffbg3",
  "2/bg24/dffffdffffffdffffbdg10/bffffffdg17/dffffdfffffbg11/dg12/9ffffbg18/bfbfffdg11/df",
  "f9g10/bfffffffffdg17/dfffffbfbffbg69/dg14/bff9g25/dg23/dg32/bg17/bg15/bffdg181/bg44/bf",
  "fffffffbbg29/bfbg57/dg17/dfffffffbfffbg23/dg17/dg172/dg53/dg30/dffffdg65/dg30/dg262/dg",
  "24/dg235/bffbg14/bg119/bg45/bfbffbg24/9ffff9g21/bfbg15/dfbg11/dg24/dffffdbffffbg12/dg1",
  "1/9ffff9g18/bfbg15/dfffffffbffffffff9g24/dffffdffbffbg170/bffbg14/bffbfffffffffdfffff9",
  "g28/bg72/bg239/bg11/dffbff9g56/dg47/dg20/dg25/bffffffdg131/"]

/-- Packed bitset 74 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask74 : Nat := sunMask% [
  "ffffffag23/bfbfffeg29/ag419/eg27/ebg18/efbfdg15/b9fag17/efffffbfffbffeg17/8ffffcg24/cf",
  "fffcffffffdffffddg10/affffffdffff8g17/dfffffbdg10/d9g11/8fffffefeg15/bfbbffdg11/dffdg1",
  "0/bfffbfffff9fabg20/afffffdffbg44/efffeefffffeg21/df9affbffbfebfag16/e8efffffeg10/dg38",
  "/bfffeg17/eg11/bg41/efffffeg155/efffeg19/efffeg37/eg21/eg55/dfffffffbffeafffff9fbdg19/",
  "affffffcfffffeg41/efefffefeffeg12/efffeg15/effeg23/eg17/eg275/efffffeg23/eg30/efffffeg",
  "53/cffffcffffffdg46/effffffcg10/dcffffcg11/cg24/cffffcg21/dg38/cfffffeg137/affffeffeg8",
  "0/ag54/effffeg60/bffffbeg23/bg23/bffbfbg15/dg13/dbg28/9bffffbfffbffdffffddg17/eg17/efe",
  "g15/dfffffefbffffffffdffffffffaffeg17/dffffffcg28/cefeg15/bfbffbcfeffcg20/aff8efeg26/a",
  "fffffffffbffcffffddffffdg11/eg20/bffaeg26/dfefffbg26/effffffffbffffffffeffbg14/efeg17/",
  "eg21/efffeg55/efffcg247/dffffdg18/effbfffffffeg12/dg20/df9g18/effffffffbffcffffdfffbg1",
  "22/"]

/-- Packed bitset 75 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask75 : Nat := sunMask% [
  "g20/bfffffbfdg21/affcffffdfffffddg20/afeg12/eg16/ccg132/efefffbfbbg14/cfefffffffffafab",
  "ffefbfeg27/efeg13/efffffcg137/dg11/dfbdffefa9cag26/bfdfffffceg24/cfffeeffbffbdffbg20/9",
  "ffffdffffff9ffbfffffbf8ffffffcffffcffffff8ff9fag11/ag24/dffffdfffffbdg10/c9ffbffffffff",
  "9fffffefefff9fb9fbg12/dffdffffffff8ff9g10/bffedff9g16/bffbcffffeafbffadffbffdffffeffff",
  "feffffffbfffdfffffffbffdfbg17/effffffafedffffffdffffdc8afe9g20/efffe8effffbeffbfffffff",
  "cbffbddg18/bfbffffffdg11/dffffffffbfbg11/bfffbffdg22/bg44/effffffefefeg19/efefffeg31/e",
  "feeg18/effffeeffffeg28/eg25/eg10/eg22/eeffffefeg21/eg13/effffedffdffafbff8ffffffdffdfc",
  "g12/dfffffffbffccg23/dffff8ffffffefffffcffffdg30/efefeeffffffefeffeffffffffeffeefffeff",
  "fffeg79/effffdffffffeffffcg22/ccg20/effeffffedeffffeffffffeffffeg23/edfffffefffcg19/ef",
  "fffdg12/dffdg18/eeefffefeffffeffffffcg75/eeg22/efffffefefffffeg29/effffeffffffefffceff",
  "ffffcffffcffffffcffffeg10/ddg22/efefffeeeffffecg10/ccffffcg11/dg12/effdfcffffffcg11/ef",
  "ffffeg11/dffdg19/eeffffeffffffcfffffeg137/bg11/bffffbafag21/afaffeg12/bg19/bffbfffffbf",
  "fffffeg35/bfbbfbafbffag18/bfbbfeg12/eg19/bffeeffffabfbffbeg10/eg12/bg11/dff9fffffdfdg3",
  "5/99g22/bdffff9bffffbfffbffffffffdg11/9ffffdeffffe9g29/cfeffeefbffffffff9g23/acffffcff",
  "bffbcg28/defeffedfffffafaffaffffffcfeffcffffffffabfadfbfffffaff8efeg21/cfbffafffffffff",
  "bffcffffc8ffbfcg20/b9fbfff9ffffffffeg11/efbdfbefbfffffbdfafff9g22/bffbefbffbfffbffffff",
  "feeffbg16/efffbffbffffedcfffffffdffdffffffffbfebffdfffcg27/efefdg27/eg247/dfffddg11/bf",
  "ff9c8ffffffeffffeg12/dfffdfffffeag22/efefffefeffffffffbffcffffcfffbg122/"]

/-- Packed bitset 76 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask76 : Nat := sunMask% [
  "g26/bfdg21/efffffffdfffffdg421/dg17/efbdcag26/bfdfffffdeg29/efffffbfffbg20/9ffffdg15/b",
  "faffffffcffffcffffffdg16/ag29/dffffffdg11/9ffbffffffff9fffffefeg21/dg11/dffdg10/bffedg",
  "35/dffbg13/eg41/eg21/dd8affbg24/e8efffffeg44/dg38/bg227/eg10/eg30/eg35/eg11/afbff8g11/",
  "eg20/bffeeg28/8ffffffeg53/efeffeffffffffefffefffeg234/dg47/eg83/eg30/efffffeg41/efffee",
  "ffffffcg11/dg16/dg29/effffffcg16/cg11/dg12/effdfcffffffcg29/dg35/dg143/bg17/afag23/eg4",
  "4/bffffffeg41/afbffag65/bbffffbeg44/dfdg35/dg29/dg18/dg17/eg35/dfefffefbffffffffdg29/d",
  "ffffffcg28/defefffffffffefeffeffffffcfeffcffffffffeg11/effcefeg26/eg18/dffffdg27/9ffff",
  "ffffeg28/efffbg22/bffbeffffbfffbffffffffeffbg16/eg11/edcfffffffdg13/efffffffcg59/eg247",
  "/dffffdg15/9f8g11/eg12/dg41/effffffffbg11/bg122/"]

/-- Packed bitset 77 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask77 : Nat := sunMask% [
  "g20/bfffffbfdg21/bffdffffdfffffddg35/eg16/ccg366/dg11/dfbfffefadcg27/bfdfffffdg25/efff",
  "efffbffffffbg32/dffbfffffbfaffffffcg11/dffffbg11/bg29/dfffffbg11/ddffbffffffff9fffffef",
  "ffff9fbbfbg12/dg11/dff9g10/bfffdg23/effffeafbffadffbg13/eg51/dg14/aff9g20/efffe8efffff",
  "effbg11/bddg18/bfbffffffdg22/bg15/bffdg22/bg201/eg63/eg18/edffdffafbff8ffffffdffffdg12",
  "/dfffffffbffdcg28/8ffffffefffffdg35/efefeeffffffefeg15/efffeg85/effffdffffffeffffdg22/",
  "dg29/edeffffeg35/edfffffeg28/dg12/dffdg26/effffeffffffdg105/efefffffeg29/effffeffffffe",
  "fffefffffffeg53/effffeffffffeg28/dg12/effdfcffffffcg29/dffdg20/effffeffffffcg143/bg11/",
  "bffffbafag23/bg15/bg28/bg42/bfbfffeffffeg20/bbg14/eg29/bfbffbeg38/dfffffdfdg35/dg48/dg",
  "11/9ffffdeffffe9g29/dfffffefbffffffff9g24/effffcffbffbcg157/b9fbfff9ffffffffeg13/bffbf",
  "ffffffffdfffff9g22/bffbefbffbfffbffffffffeffbg16/efffbffbffffedcg22/bffdfffcg59/eg247/",
  "dffffdg11/bfffdc8ffffffeg17/dfffdg31/efffefeg11/dffffdg126/"]

/-- Packed bitset 78 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask78 : Nat := sunMask% [
  "g20/bfffffbg23/affdg47/eg17/cg138/bg32/bg208/bfffefa9cg27/bfdg31/eg14/bg20/9ffffdfffff",
  "fbffffffffbfaffffffdg11/dffffbg41/dfffffbdg23/9fffffefffff9fbffbg12/dffdffffffffdff9g1",
  "4/dffbg20/effffeffffffdffbg13/effffffbg16/bg26/eg15/afe9g20/efffe8effffbfffbg11/bfdg18",
  "/bfbffffffdg22/bg15/bffdg22/bg44/effffffefefeg21/efffeg59/effffeg54/eg39/eg23/eg13/eff",
  "ffffffdffafbff8fffffffffdfdg24/eg28/8ffffffeg41/efefeeffffffffeg11/efffefffeg85/eg16/d",
  "g53/deffffeg35/effffffefffcg24/dg42/effffeg112/efefffffeg29/effffeffffffefffefffffffdg",
  "53/effffeeffffedg11/dffffdg11/dg12/effdfcffffffdg17/eg11/dffdg32/dg143/bg11/bffffbefag",
  "23/ag51/eg35/bfbffbeffffeg20/bbg14/eg23/effffabfbffbeg35/dffdfffffdfdg84/dg11/bfffffef",
  "fffe9g29/dfefffefbg33/effffcfffffbcg157/bffbfffbg28/bg12/bg22/bffbffbffbg32/eg11/efeg2",
  "1/efffdfffeg59/eg264/bfffbfag24/dg35/efffffeg143/"]

/-- Packed bitset 79 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask79 : Nat := sunMask% [
  "ffffefffffdg15/bfdfffbfffffbg11/efffffffcfffffdg21/afeg283/eg13/efffefefffeg11/dfffffe",
  "fffffffefffcfebg14/eg17/effbg32/dffdffefb9cafffbfbg18/efbfdfffffdeg29/efffffbdffbg14/b",
  "fffff9ffffdg15/bc8ffffeeaffff8ffffffdffdg11/dd8g21/beefffffdffffffdg11/9ffbfdefffff9ff",
  "fffefefffdffdffffffffbfbfffbg11/dffdg10/bfffdfbg17/bbg14/dffbffffffffefffffafffeeffffd",
  "g10/dffffffffafffeafffffag11/dffffffffedd8afebg24/e9effffbfffbg14/bg26/dg92/afeffebg17",
  "/afafebffefeeg18/efffffffbffbg20/efeeffffffbg17/affffaeffffeg18/efffffeffffeg18/eg10/e",
  "g18/effffefffffeeffffeg18/ag11/efffffdffdffafbff8fffffebfbg23/bffe8g17/eg10/8g60/efeff",
  "effffffffefffefffeg42/eg12/efffeg241/efffeg29/eeg29/eg18/efffefffffffeffffeeg41/efffec",
  "ffffffeg11/dg16/dg18/efffefffffecffffffcg16/ceffffeffffdg13/effdccefffeeeffffcg16/cfff",
  "fdffdg35/dg104/bffffbg12/bg11/bfffffffbbffffdffefffffffffafaff9g20/effdg32/bffbffffe9f",
  "fffffeg17/afefeaffffffefefffffffffefaffaefeffebfbffbg26/ag17/affeffbffbbffffbg18/efeff",
  "eg15/dffeffdffffffffefeffeg20/effcg18/efeffefffffdeffffeg12/cffffeefeffeffffffefffffdf",
  "ffffefffdcafag15/dfefffefbfffffffddg18/efbffeffbffdfffffecg28/defefffdfffffafafecbfbff",
  "befeffcffffffffefffffbfffffaff8efeg15/efbbefffffeaffffffdg11/cfffecg12/eg14/9ffffbffae",
  "g25/bdfag18/efffffffbffbeffffbfffbffffffffeffbg16/eg11/efcfffefffbg11/dfedffffffefffeg",
  "39/dg23/dfffddffffffdffdffafafeabfbffbbfbff9g20/affag22/efffffffafffffcffbffffffffeffb",
  "eeg120/eg10/dg15/9f8effbfbfffffeg42/effbfffffffaeffffffffbg11/bfbg120/"]

/-- Packed bitset 80 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask80 : Nat := sunMask% [
  "g28/dg29/cg29/eg301/efffffeg17/eg47/eg41/eff9cffffbfbg18/efbg38/effffffdg23/bg29/affff",
  "8ffffffdffdg11/dfag21/beffffffdffffffdg23/bfffffffeg15/bfbfffbg11/dffdg10/bg23/bbg14/d",
  "g11/eg35/afffeafffffag20/edf8affbg26/effffbg45/dg98/bg17/afafebffefeeg50/efeeffffffbg1",
  "7/affffag30/effffeg18/eg10/eg18/eg59/ag37/bfffag17/eg71/efeffeg12/efffeg55/efffeg275/e",
  "eg29/eg18/efffefffffffeffffeeg41/efffeeg18/dg35/efffeffffffeffffffcg16/dg36/eg170/bg29",
  "/bffffffffbfffffffefffffffffefaffbg23/dg35/bfffff9ffffffeg31/efffffffffefbffaefeffeffb",
  "ffbg26/ag17/affeffbffbfffffbg45/dg13/eg20/effcg20/effefffffdfffffeg12/dffffeg24/effffe",
  "g18/dfffffefbffffffffdg18/efbffeffbffdfffffecg31/efffffffffafafffbfbffbefeffcg14/bffff",
  "faff8efeg15/efbbfffffffaffffffdg11/cffffcg27/bffffbffeeg25/bdfag18/eg11/eg17/effbg28/e",
  "fcfffffffbg14/dffffffefffeg81/afaffbbffffbg60/afffffcg11/effbeg148/dfeeg10/eg42/eg10/e",
  "eg143/"]

/-- Packed bitset 81 in the quad geo6r00neg y certificate. -/
noncomputable def certificateQuadGeo6R00NegYMask81 : Nat := sunMask% [
  "g10/dg15/bfdfffbfffffbg19/dfffffdg21/afeg415/eff9cffffbfbg20/bfdg36/efffffbdffbg20/9ff",
  "ffdg24/affff8ffffffdffdg13/ag29/dffffffdg23/9fffffefeg15/bfbfffbg11/dffdg10/bfffdg19/b",
  "g15/dffbg44/afffeafffffag20/edd8affbg25/9eg50/dg98/bg17/afafebffefeeg50/efeeg24/affffe",
  "g30/effffeg18/eg10/eg30/eg35/eg11/affff8g32/bffe8g28/8g60/efeffeg12/efffeg335/eeg29/eg",
  "22/efffffffeffffeeg41/effffcffffffeg11/dg16/dg29/effffffcg16/cg36/effffcg21/dg38/dg143",
  "/bfffffffefffffffffafag62/bfffffbffffffeg41/efbffaeffffeffbffbg44/bffeffbffbfffffbg45/",
  "dg37/dg29/dg18/dg17/eg15/dcg18/dfffffefbfffffffddg23/effbffdfffffecg28/defefffffffffaf",
  "affcbfbffbefeffcg14/bfffffaff8efeg17/bffffffffag18/cffffcg27/9ffffbffaeg25/bffag30/eff",
  "ffffffbffffffffeffbg16/eg11/efcfffefffbg21/efffeg308/dg15/9f8effbfbfffffeg54/effffffff",
  "bg11/bg122/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R00NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R00NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R00NegYMask2
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := (sunMask% ["g3600/"])
private noncomputable def m5 : Nat := certificateQuadGeo6R00NegYMask3
private noncomputable def m6 : Nat := certificateQuadGeo6R00NegYMask4
private noncomputable def m7 : Nat := certificateQuadGeo6R00NegYMask5
private noncomputable def m8 : Nat := (sunMask% ["g3600/"])
private noncomputable def m9 : Nat := certificateQuadGeo6R00NegYMask6
private noncomputable def m10 : Nat := certificateQuadGeo6R00NegYMask7
private noncomputable def m11 : Nat := certificateQuadGeo6R00NegYMask8
private noncomputable def m12 : Nat := certificateQuadGeo6R00NegYMask9
private noncomputable def m13 : Nat := certificateQuadGeo6R00NegYMask10
private noncomputable def m14 : Nat := certificateQuadGeo6R00NegYMask11
private noncomputable def m15 : Nat := certificateQuadGeo6R00NegYMask12
private noncomputable def m16 : Nat := certificateQuadGeo6R00NegYMask13
private noncomputable def m17 : Nat := certificateQuadGeo6R00NegYMask14
private noncomputable def m18 : Nat := certificateQuadGeo6R00NegYMask15
private noncomputable def m19 : Nat := certificateQuadGeo6R00NegYMask16
private noncomputable def m20 : Nat := certificateQuadGeo6R00NegYMask17
private noncomputable def m21 : Nat := certificateQuadGeo6R00NegYMask18
private noncomputable def m22 : Nat := certificateQuadGeo6R00NegYMask19
private noncomputable def m22c0 : Nat := certificateQuadGeo6R00NegYMask20
private noncomputable def m23 : Nat := certificateQuadGeo6R00NegYMask21
private noncomputable def m24 : Nat := certificateQuadGeo6R00NegYMask22
private noncomputable def m25 : Nat := certificateQuadGeo6R00NegYMask23
private noncomputable def m26 : Nat := certificateQuadGeo6R00NegYMask24
private noncomputable def m27 : Nat := certificateQuadGeo6R00NegYMask25
private noncomputable def m28 : Nat := certificateQuadGeo6R00NegYMask26
private noncomputable def m29 : Nat := certificateQuadGeo6R00NegYMask27
private noncomputable def m30 : Nat := certificateQuadGeo6R00NegYMask28
private noncomputable def m31 : Nat := certificateQuadGeo6R00NegYMask29
private noncomputable def m32 : Nat := certificateQuadGeo6R00NegYMask30
private noncomputable def m33 : Nat := certificateQuadGeo6R00NegYMask31
private noncomputable def m34 : Nat := certificateQuadGeo6R00NegYMask32
private noncomputable def m35 : Nat := certificateQuadGeo6R00NegYMask33
private noncomputable def m36 : Nat := certificateQuadGeo6R00NegYMask34
private noncomputable def m37 : Nat := certificateQuadGeo6R00NegYMask35
private noncomputable def m38 : Nat := certificateQuadGeo6R00NegYMask36
private noncomputable def m39 : Nat := certificateQuadGeo6R00NegYMask37
private noncomputable def m40 : Nat := certificateQuadGeo6R00NegYMask38
private noncomputable def m41 : Nat := certificateQuadGeo6R00NegYMask39
private noncomputable def m42 : Nat := certificateQuadGeo6R00NegYMask40
private noncomputable def m43 : Nat := certificateQuadGeo6R00NegYMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo6R00NegYMask42
private noncomputable def m44 : Nat := certificateQuadGeo6R00NegYMask43
private noncomputable def m45 : Nat := certificateQuadGeo6R00NegYMask44
private noncomputable def m46 : Nat := certificateQuadGeo6R00NegYMask45
private noncomputable def m47 : Nat := certificateQuadGeo6R00NegYMask46
private noncomputable def m48 : Nat := certificateQuadGeo6R00NegYMask47
private noncomputable def m49 : Nat := certificateQuadGeo6R00NegYMask48
private noncomputable def m50 : Nat := certificateQuadGeo6R00NegYMask49
private noncomputable def m51 : Nat := certificateQuadGeo6R00NegYMask50
private noncomputable def m52 : Nat := certificateQuadGeo6R00NegYMask51
private noncomputable def m53 : Nat := certificateQuadGeo6R00NegYMask52
private noncomputable def m54 : Nat := certificateQuadGeo6R00NegYMask53
private noncomputable def m55 : Nat := certificateQuadGeo6R00NegYMask54
private noncomputable def m56 : Nat := certificateQuadGeo6R00NegYMask55
private noncomputable def m57 : Nat := certificateQuadGeo6R00NegYMask56
private noncomputable def m58 : Nat := certificateQuadGeo6R00NegYMask57
private noncomputable def m59 : Nat := certificateQuadGeo6R00NegYMask58
private noncomputable def m60 : Nat := certificateQuadGeo6R00NegYMask59
private noncomputable def m61 : Nat := certificateQuadGeo6R00NegYMask60
private noncomputable def m62 : Nat := certificateQuadGeo6R00NegYMask61
private noncomputable def m63 : Nat := certificateQuadGeo6R00NegYMask62
private noncomputable def m64 : Nat := certificateQuadGeo6R00NegYMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo6R00NegYMask64
private noncomputable def m65 : Nat := certificateQuadGeo6R00NegYMask65
private noncomputable def m66 : Nat := certificateQuadGeo6R00NegYMask66
private noncomputable def m67 : Nat := certificateQuadGeo6R00NegYMask67
private noncomputable def m68 : Nat := certificateQuadGeo6R00NegYMask68
private noncomputable def m69 : Nat := certificateQuadGeo6R00NegYMask69
private noncomputable def m70 : Nat := certificateQuadGeo6R00NegYMask70
private noncomputable def m71 : Nat := certificateQuadGeo6R00NegYMask71
private noncomputable def m72 : Nat := certificateQuadGeo6R00NegYMask72
private noncomputable def m73 : Nat := certificateQuadGeo6R00NegYMask73
private noncomputable def m74 : Nat := certificateQuadGeo6R00NegYMask74
private noncomputable def m75 : Nat := certificateQuadGeo6R00NegYMask75
private noncomputable def m76 : Nat := certificateQuadGeo6R00NegYMask76
private noncomputable def m77 : Nat := certificateQuadGeo6R00NegYMask77
private noncomputable def m78 : Nat := certificateQuadGeo6R00NegYMask78
private noncomputable def m79 : Nat := (sunMask% ["g3600/"])
private noncomputable def m80 : Nat := certificateQuadGeo6R00NegYMask79
private noncomputable def m81 : Nat := certificateQuadGeo6R00NegYMask80
private noncomputable def m82 : Nat := certificateQuadGeo6R00NegYMask81
private noncomputable def m83 : Nat := (sunMask% ["g3600/"])
private noncomputable def m84 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [38259, 40772, 80216, 22274, 22340, 75504, 40294, 9354, 89202, 54565, 119810, 119827, 119854,
    119862, 9201, 119879, 31000, 119889, 119916, 119931, 119946, 30985, 33563, 23102, 27749,
    22992, 9409, 76095, 27611, 85530, 38297, 119954, 9457, 119971, 37663, 38384, 90949, 31257,
    119984, 120007, 120024, 33649, 120037, 120052, 9891, 120070, 22864, 9594, 120083, 120098,
    120119, 120128, 120149, 86013, 120168, 120186, 120198, 89099, 120214, 120229, 83756, 40465,
    86365, 120240, 55584, 63812, 120270, 120277, 120293, 120311, 86717, 31491, 38154, 35337,
    80548, 10270, 120334, 41351, 120338, 120356, 120375, 120388, 1025, 24302, 23818, 34279, 35356,
    100947, 51062, 120414, 120416, 10862, 31367, 120435, 64031, 120462, 120475, 120485, 120508,
    10950, 120516, 38560, 120542, 38761, 10061, 120549, 23399, 27994, 83608, 32179, 23276, 64320,
    120575, 120577, 38508, 31339, 31597, 23288, 27876, 41106, 120601, 98523, 23670, 120615, 89410,
    120637, 28432, 12099, 120651, 77321, 120663, 38170, 120680, 120692, 85950, 3479, 120718,
    120732, 27853, 120746, 120757, 120779, 120785, 36176, 120806, 120820, 120847, 11701, 120862,
    83695, 120868, 10547, 56719, 12148, 34382, 120895, 120896, 120920, 120928, 120952, 65360,
    1937, 23787, 120975, 120976, 121006, 39266, 121012, 121037, 13057, 40441, 121041, 121063,
    121072, 11777, 121096, 11869, 31760, 121116, 121124, 121141, 121165, 121177, 38868, 121187,
    121214, 121229, 12478, 12493, 121247, 121251, 35807, 24352, 121278, 121293, 121299, 121321,
    121329, 25240, 121349, 121364, 121383, 121398, 121419, 24028, 121425, 121441, 38978, 121463,
    121476, 38647, 121492, 121511, 38661, 121535, 11897, 121539, 11926, 29086, 38695, 121555,
    104719, 121570, 121596, 121604, 98853, 121628, 39363, 13219, 118191, 25588, 13262, 121647,
    121656, 13483, 32444, 67911, 121671, 24611, 121685, 121702, 58931, 121725, 3917, 24638,
    121739, 39542, 42676, 121747, 121767, 121785, 121796, 121816, 66225, 121825, 121843, 121862,
    13956, 14992, 32569, 89878, 84400, 121887, 39111, 121895, 14121, 43778, 121917, 24227, 121923,
    121942, 78212, 121959, 121979, 121987, 122012, 87456, 56658, 122029, 39349, 15169, 122037,
    58739, 122054, 122078, 122081, 122108, 122116, 14346, 122131, 25627, 122144, 122173, 122185,
    122193, 115166, 122212, 122233, 14517, 32010, 122245, 40540, 122265, 122281, 122299, 122315,
    122335, 2879, 122342, 58988, 39527, 122358, 42622, 122370, 122398, 122413, 78412, 39561,
    122416, 122432, 29220, 122460, 122465, 3044, 105608, 122486, 35420, 122507, 4738, 122527,
    42822, 122537, 122553, 122566, 122577, 122607, 122623, 68241, 39067, 122633, 80981, 68265,
    30525, 13880, 85969, 122650, 122665, 122680, 122688, 122719, 106627, 122733, 32550, 122741,
    25858, 122756, 106701, 122779, 122787, 122807, 122820, 25950, 40548, 53006, 122835, 14100,
    105846, 84045, 77907, 14147, 24252, 25058, 122859, 122876, 35994, 102694, 122891, 122901,
    122913, 105308, 122943, 103592, 122945, 122960, 54671, 122988, 83897, 122997, 37731, 25708,
    2989, 123015, 123034, 123053, 23794, 67179, 24129, 123063, 123083, 13799, 123088, 123110,
    84313, 123130, 123138, 67250, 30509, 123158, 123183, 123196, 32535, 123206, 94039, 123221,
    123243, 25853, 123258, 123273, 123288, 91141, 81611, 29390, 103002, 123306, 123325, 14175,
    123342, 123354, 123363, 123388, 70899, 70912, 123393, 123423, 123438, 123453, 29503, 6046,
    123456, 123483, 123488, 123504, 123521, 123541, 123567, 123573, 123587, 123615, 123629,
    123637]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [123649, 123667, 123695, 71497, 123700, 123724, 123739, 6652, 123746, 17569, 123770, 123787,
    6825, 123802, 17637, 17672, 123812, 17731, 123836, 123849, 123856, 123880, 123897, 123915,
    123925, 123936, 123960, 123972, 86548, 123994, 124010, 71809, 124023, 124034, 124050, 124071,
    124091, 124100, 124114, 124132, 26499, 124150, 124168, 124185, 124200, 124223, 124231, 124245,
    124256, 95683, 124284, 124293, 124319, 72377, 124331, 124344, 45993, 124353, 124373, 124396,
    124400, 26641, 84930, 79433, 124430, 124441, 124461, 124464, 124493, 79503, 124505, 124514,
    124536, 124556, 124568, 124583, 124603, 124619, 124632, 124652, 124667, 124678, 124694,
    124709, 124722, 124741, 124763, 124782, 18622, 124791, 124814, 124826, 124835, 124852, 124867,
    124886, 124902, 18787, 124921, 124937, 124953, 124971, 124985, 125004, 125009, 125033, 125041,
    125066, 125081, 125097, 125110, 125125, 18971, 125143, 125165, 8201, 125183, 125188, 125212,
    33075, 125216, 125242, 125250, 8409, 19338, 125268, 125289, 125296, 125316, 125328, 73070,
    26748, 125353, 125365, 125389, 125405, 8515, 125412, 125425, 8532, 125445, 125460, 125485,
    125495, 125508, 125520, 19645, 19664, 33120, 125545, 125560, 125575, 125595, 125606, 125625,
    125636, 125650, 125665, 125690, 125711, 125722, 125734, 125758, 125773, 125784, 125796,
    125809, 125838, 125853, 125869, 20050, 125885, 125901, 125910, 97200, 125930, 125947, 125966,
    34726, 125969, 125985, 126005, 27007, 126026, 27030, 29637, 126036, 126057, 126077, 53825,
    126092, 126097, 126119, 20295, 126138, 126154, 126170, 126189, 74031, 20391, 126192, 126208,
    126231, 39996, 126252, 108087, 126265, 126287, 126303, 126311, 126328, 126343, 126363, 126378,
    126393, 21280, 126412, 126419, 126441, 126455, 126468, 126482, 126511, 126514, 40143, 126528,
    126549, 21435, 126567, 85192, 126587, 126592, 126608, 126632, 126653, 126671, 126678, 21707,
    126693, 126713, 27354, 33462, 21957, 126725, 126748, 126753, 126783, 126786, 126802, 40221,
    126816, 126832, 37149, 126860, 126878, 85260, 126886, 126899, 88326, 126916, 126934, 126954,
    40244, 126963]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [45, 22317, 9079, 90907, 40276, 126990, 22391, 9124, 40266, 134, 80235, 126995, 27595, 127023,
    27520, 127028, 127042, 63167, 127070, 127087, 52936, 127102, 27781, 127108, 196, 27618, 33577,
    27571, 127120, 22733, 22859, 75985, 176, 214, 127137, 127164, 33522, 38405, 38275, 22643,
    35511, 127169, 127190, 40308, 127215, 127226, 38367, 22950, 9610, 9860, 37859, 127241, 33833,
    127257, 23228, 63650, 49590, 577, 127270, 35305, 127281, 33597, 127301, 10402, 23211, 127318,
    22665, 127337, 76012, 31650, 31674, 33873, 23571, 421, 127345, 23833, 109643, 41313, 127373,
    127383, 41302, 1277, 23475, 41206, 118000, 1661, 103450, 127395, 127422, 127429, 23246, 10024,
    1227, 38720, 127455, 91934, 127464, 127482, 127495, 127507, 127528, 127549, 1396, 127556,
    1054, 23862, 10460, 11112, 76382, 127578, 127590, 10593, 127603, 127629, 127639, 2668, 65583,
    127648, 127665, 24180, 38704, 38581, 38493, 127682, 10168, 51138, 1167, 23251, 1057, 23461,
    1100, 23694, 127705, 53290, 127723, 2344, 127739, 25164, 100601, 24385, 127750, 127771, 54091,
    40352, 3543, 25310, 127786, 11846, 24036, 24514, 33930, 127805, 114246, 127817, 127826,
    112172, 127842, 32299, 127864, 39383, 127878, 4682, 13604, 24654, 127896, 14832, 14854,
    127916, 39653, 15094, 24918, 127935, 127941, 102567, 127965, 127980, 24284, 28062, 23344,
    28403, 23042, 10197, 127996, 1612, 10282, 23121, 54576, 10085, 128007, 128024, 128047, 98572,
    128052, 128069, 24411, 78127, 1897, 2522, 128084, 128097, 128122, 2098, 2115, 128137, 11241,
    128155, 38837, 128161, 29119, 13144, 105965, 128191, 128192, 128222, 128235, 13244, 67692,
    128244, 112600, 128265, 128274, 66745, 128299, 39437, 39440, 128310, 128326, 52597, 3670,
    93754, 128349, 128365, 105390, 128383, 128389, 128413, 91094, 128427, 128436, 128458, 28315,
    128471, 48773, 128481, 13588, 128500, 29208, 53190, 128515, 128538, 128555, 128574, 128589,
    15016, 15536, 128597, 24958, 113006, 128616, 128627, 24996, 128654, 24202, 15583, 128659,
    128685, 77122, 40587, 128689, 128719, 128721, 128744, 128757, 128783, 128798, 128800, 128822,
    128845, 128863, 128876, 128893, 128900, 26606, 128924, 39886, 128932, 7926, 128953, 19470,
    128962, 20255, 128988, 73781, 128997, 129014, 129035, 62176, 129049, 129070, 33317, 129083,
    129102, 47527, 129114, 129128, 129151, 21412, 129159, 129176, 129184, 47689, 129215, 129216,
    27247, 129233, 129253, 129277, 129292, 129300, 22051, 129313, 129343, 129357, 129367, 22208]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [9062]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9062]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [27449, 75447, 93, 31573, 27432, 27655, 129376, 31118, 1074, 129399, 38620, 9260, 129409, 54038,
    52990, 56677, 27495, 34235, 129437, 9975, 40969, 129452, 63956, 129471, 129480, 129499,
    129510, 90019, 2086, 66020, 129532, 129549, 129567, 76259, 31452, 54403, 65861, 39238, 129577,
    129596, 129604, 39316, 129618, 129644, 66858, 3847, 129655, 29191, 38882, 129678, 129687,
    39615, 106448, 84392, 41995, 39751, 129701, 129724, 129738, 129747, 129764, 129787, 129804,
    129811, 129829, 129847]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [27449, 27432, 85299, 129865, 129877, 333, 161, 129895, 83072, 129914, 83112, 129927, 1074,
    10386, 75739, 129408, 54038, 56677, 30183, 129951, 31118, 129437, 129967, 129979, 129452,
    129471, 129480, 129499, 100383, 90019, 129995, 130007, 129549, 80250, 130019, 1369, 36116,
    23660, 55758, 89536, 129567, 63956, 52990, 65861, 129604, 130032, 66020, 130048, 130070,
    93025, 12592, 130089, 49643, 59000, 129655, 38882, 129678, 130106, 130112, 68155, 130138,
    129701, 129738, 86120, 129772, 129787, 130155, 130172, 7969, 130176, 129815, 130201, 62710,
    130212, 130231, 130240]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [45, 22317, 54, 9079, 27449, 90907, 40276, 75447, 93, 27495, 134, 9124, 27595, 63167, 27528,
    31573, 9378, 52936, 27781, 27655, 27546, 33522, 22451, 196, 33577, 127120, 22733, 127108,
    127151, 27618, 176, 130269, 22859, 38275, 9620, 22643, 38405, 27556, 27571, 38367, 9610, 9260,
    129409, 127257, 9881, 40308, 63650, 129399, 35305, 34235, 9517, 109643, 31118, 9975, 40969,
    10402, 33593, 41302, 38442, 23571, 23833, 31650, 31674, 23211, 1277, 33700, 38620, 118000,
    33873, 33833, 22913, 127345, 31297, 28403, 40458, 127578, 23445, 100307, 127318, 130277,
    39144, 10168, 1206, 38720, 10462, 38943, 10915, 3372, 127750, 2546, 3564, 127495, 38800,
    39287, 129687, 39715, 24180, 38704, 38581, 24284, 130289, 1054, 23042, 38744, 23463, 23475,
    31452, 23121, 130316, 39178, 2344, 93613, 127739, 100601, 65861, 11660, 11196, 12359, 39238,
    2086, 3539, 130323, 11241, 11836, 11846, 130341, 24036, 130362, 114325, 24514, 33930, 127817,
    11939, 127826, 25351, 25392, 29119, 128427, 127878, 13604, 129532, 130383, 24654, 14810,
    39615, 14832, 25762, 41918, 15094, 128627, 38916, 127996, 23251, 1612, 10282, 10041, 1290,
    130389, 130403, 130417, 128007, 56327, 128052, 34399, 4372, 130434, 130462, 2098, 130476,
    2115, 130491, 38837, 39303, 11325, 11910, 127801, 39316, 129618, 128161, 38994, 105965,
    128222, 13244, 130497, 32299, 39383, 14308, 128264, 130515, 39437, 39440, 130533, 81425,
    39027, 52597, 93754, 15386, 32363, 32377, 128413, 3847, 29154, 101792, 14717, 4682, 29191,
    38882, 28594, 13644, 130559, 53190, 13706, 78602, 15517, 39653, 84392, 128597, 39677, 84009,
    130565, 41995, 113006, 24996, 54200, 24202, 129747, 130588, 130597, 40587, 128719, 59456,
    130621, 130631, 130655, 30631, 130657, 7485, 26606, 7658, 39886, 130673, 128953, 130698,
    130705, 19355, 130722, 130744, 34681, 130759, 130769, 130793, 130801, 130831, 61766, 130833,
    33208, 34095, 128997, 130854, 129049, 129070, 130873, 130882, 33308, 33317, 47527, 47542,
    40150, 130900, 130927, 47689, 130937, 21604, 27233, 130945, 21683, 130967, 129253, 130988,
    130996, 129847, 131010, 22051, 40757, 131039, 129313, 22094, 29797, 22208]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat := [9062]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [9146, 9103, 35267, 40266, 127226, 85846, 31174, 214, 131051, 37859, 9656, 38321, 131068,
    127281, 38493, 9280, 27667, 777, 54038, 23520, 131082, 41151, 38430, 131097, 127556, 23344,
    10933, 10361, 10490, 10500, 131118, 25319, 11329, 40323, 75780, 38383, 22950, 23108, 23661,
    1409, 10193, 23862, 131133, 1100, 131150, 38467, 12996, 131161, 1985, 38958, 41690, 33716,
    24448, 131170, 131194, 11275, 15198, 14484, 128310, 128436, 14799, 131203, 14854, 131228,
    15062, 15118, 127941, 12937, 14180, 131239, 6269, 131260, 131278, 130172, 39892, 131283,
    18998, 8698, 19575, 20255, 20284, 131298, 131326, 129277]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [9146, 35267, 83083, 22393, 131332, 22414, 29962, 214, 75480, 85846, 131051, 9656, 27667,
    131358, 1436, 85878, 91651, 131366, 31462, 131097, 23108, 51138, 131388, 31555, 127786, 11329,
    128326, 27859, 10193, 51320, 86875, 23862, 131133, 76269, 131150, 38467, 38958, 2590, 11677,
    33716, 131170, 25319, 77413, 131407, 4474, 131420, 131435, 131444, 131471, 131203, 15062,
    67445, 128616, 12937, 67582, 14176, 131260, 71400, 129804, 26473, 131473, 131278, 131502,
    18998, 19575, 128988, 131298]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [27432, 40266, 35267, 127070, 127028, 127023, 22393, 75673, 127226, 75480, 37859, 214, 127281,
    76012, 127087, 127190, 127301, 127241, 127215, 38493, 127429, 127455, 421, 85878, 365, 127464,
    777, 51138, 76269, 127383, 10593, 131384, 127786, 131517, 128436, 14854, 127935, 127556,
    127980, 127395, 100919, 10197, 86875, 23862, 131150, 127603, 128047, 2590, 129577, 128122,
    33716, 131520, 131407, 66858, 4474, 128310, 128326, 131544, 128616, 127941, 102567, 128654,
    77122, 71400, 129804, 131567, 62176, 129102, 131298, 131326, 21412, 129159, 129184, 129277]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [35267, 22317, 27449, 75395, 27432, 75480, 75447, 22393, 80235, 52936, 83083, 48161, 27546,
    33522, 130269, 127098, 22733, 38275, 127087, 48180, 9260, 35305, 131581, 129409, 88734,
    127314, 34235, 38405, 100689, 9880, 40308, 80368, 82121, 54978, 34444, 85878, 22669, 131598,
    131358, 414, 9975, 85846, 23833, 33873, 31118, 31650, 77167, 89224, 91651, 76269, 23419,
    131610, 131621, 37978, 118000, 64595, 131647, 35610, 86016, 23062, 129499, 127603, 80250,
    23039, 131655, 131677, 86875, 131683, 33700, 38620, 33835, 88874, 38720, 10593, 131696, 54624,
    131726, 76763, 40409, 24284, 37899, 83338, 1277, 2344, 127739, 131740, 131755, 130289, 100919,
    51138, 10197, 131760, 56173, 131785, 39178, 131801, 131811, 131834, 131845, 65861, 130434,
    77413, 39303, 131517, 77435, 65575, 57168, 53463, 131861, 102567, 24180, 131884, 53533, 38704,
    89393, 80421, 1612, 38593, 31452, 131893, 128047, 91032, 131917, 131931, 131941, 2590, 128097,
    85611, 131959, 11805, 127786, 38837, 105049, 33930, 131982, 127817, 129644, 28584, 29119,
    131990, 103572, 132013, 132019, 66858, 128326, 132042, 131435, 132054, 132069, 25712, 43858,
    132095, 28594, 132105, 132115, 14810, 129687, 131471, 132131, 132146, 67307, 81567, 14026,
    67445, 132165, 128627, 132190, 132194, 114983, 91016, 28149, 23904, 132215, 90000, 128007,
    56327, 132238, 39201, 132242, 130462, 2086, 132264, 132276, 38822, 114246, 129618, 84152,
    132298, 132315, 132326, 78255, 128222, 90136, 132340, 132355, 94147, 132376, 99744, 32299,
    131407, 12592, 128264, 132386, 132404, 51928, 14477, 4466, 39027, 128365, 132428, 128427,
    67892, 132443, 128458, 132462, 132469, 3938, 14717, 132482, 87300, 106344, 129678, 131444,
    132503, 132525, 39080, 24831, 34400, 132532, 93339, 132545, 42954, 77767, 12869, 24902, 53515,
    132564, 132583, 132605, 84392, 128597, 39677, 39694, 84009, 68449, 132623, 113006, 78788,
    24202, 24217, 129724, 67582, 77122, 67590, 132635, 132651, 128719, 132661, 128735, 132678,
    132697, 132716, 132733, 132744, 132757, 95468, 29532, 132777, 129804, 132790, 132809, 130655,
    7145, 132817, 132847, 132861, 132879, 132888, 132903, 132925, 26606, 132930, 132947, 132964,
    132982, 133004, 96631, 133021, 133025, 133042, 130722, 8573, 133067, 79703, 79790, 133076,
    133095, 133107, 133120, 133147, 133163, 47074, 133174, 133187, 97256, 61766, 79904, 27048,
    133202, 133229, 130856, 133243, 74034, 33308, 133257, 133277, 133291, 133300, 85110, 133327,
    21306, 133333, 133358, 133360, 133391, 129159, 133396, 129184, 133414, 133429, 133447, 133457,
    109313, 129253, 133474, 133502, 133504, 133520, 133543, 133564, 133582, 133590, 133614]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [45, 90907, 93, 27595, 27520, 127028, 127023, 31573, 9124, 27495, 126990, 127070, 75985, 127120,
    22643, 40987, 40276, 127190, 133626, 83112, 127108, 129951, 38367, 9620, 127464, 10785, 27571,
    22859, 127301, 40969, 127257, 9610, 41302, 27556, 196, 127429, 40430, 33577, 127281, 41095,
    129452, 127383, 133640, 176, 23211, 127556, 63956, 129471, 55532, 127625, 131388, 133648,
    43159, 3543, 11836, 130341, 127826, 133673, 127842, 133694, 24654, 106448, 127941, 33593,
    64008, 127980, 130277, 28403, 1054, 23042, 10282, 63852, 127578, 31674, 133701, 93613, 100601,
    39238, 133718, 133739, 114325, 24514, 11910, 128161, 128191, 128192, 13244, 127864, 39383,
    128244, 128310, 133746, 128413, 91094, 3847, 128481, 13644, 133769, 133788, 128574, 133799,
    133816, 39653, 15094, 39698, 130565, 41995, 133833, 128616, 59116, 128654, 133841, 40587,
    133858, 133886, 133902, 45928, 133904, 7485, 7926, 130744, 130759, 20169, 129049, 129070,
    33317, 131298, 47614, 133921, 133941, 47689, 53897, 21970, 129847, 22051, 133966]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [2, 45, 30930, 90907, 34152, 54376, 9146, 93, 27595, 40276, 90935, 27495, 22643, 29962, 127190,
    133977, 38442, 127120, 63734, 98384, 40969, 41302, 33577, 34247, 1436, 35388, 31462, 10490,
    27667, 48440, 28403, 3372, 131388, 43159, 11660, 11196, 133997, 31555, 83296, 130277, 27859,
    1054, 40458, 23862, 131366, 93613, 31718, 39238, 13244, 134001, 130533, 133746, 105390,
    130383, 106448, 25762, 32051, 39653, 4802, 40587, 30631, 130657, 133886, 131278, 39886,
    134031, 134034, 33171, 61726, 33208]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [2, 30930, 34152, 34184, 90935, 29849, 63229, 75985, 63296, 9476, 127023, 63259, 48213, 9241,
    34216, 134049, 83256, 63734, 34247, 134068, 133977, 83129, 127383, 134091, 134111, 98384,
    134113, 52730, 63349, 134143, 31462, 41302, 196, 130019, 63328, 89341, 134146, 35388, 10490,
    134175, 82181, 133648, 11196, 134182, 133997, 31555, 67027, 133816, 75740, 103985, 23887,
    129471, 35580, 23613, 134196, 29972, 127576, 64927, 134218, 31866, 39238, 134237, 133718,
    12368, 13234, 134250, 134261, 114589, 29154, 134285, 134288, 134310, 67010, 32051, 68224,
    35055, 32080, 49957, 34429, 85996, 130138, 134323, 134340, 134360, 134370, 134389, 134412,
    134416, 45928, 84834, 134034, 134442, 134452, 134470, 134484, 134505, 134525, 134535, 134552,
    20169, 33171, 134567]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [2, 90907, 27495, 127070, 90935, 129951, 40276, 63229, 22500, 75985, 63296, 127023, 127108,
    126990, 22451, 48213, 127190, 83256, 38367, 134068, 134111, 133977, 91670, 134143, 63734,
    41095, 134580, 127429, 127383, 83129, 83112, 130019, 9520, 127301, 134598, 35388, 98384,
    52730, 63328, 134146, 89560, 134620, 134196, 82181, 133640, 133648, 134633, 134285, 133816,
    75740, 129452, 89341, 63956, 23613, 127464, 127576, 134650, 133701, 43159, 85935, 134660,
    133718, 13244, 128310, 24673, 111308, 67010, 134675, 15092, 133833, 128616, 130138, 94131,
    134340, 40587, 134389, 134696, 7040, 134713, 134723, 72139, 134737, 133904, 134757, 134452,
    81966, 134484, 134781, 134567, 134799]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [45, 75395, 27449, 90907, 27432, 22393, 126990, 9124, 134809, 127023, 127070, 127028, 129951,
    127087, 83112, 127108, 127137, 127102, 83137, 38275, 22643, 129877, 75985, 129376, 22451,
    33522, 127314, 129409, 127190, 133626, 80250, 40308, 127281, 9626, 127257, 134820, 127226,
    129895, 38367, 34444, 129437, 134833, 37859, 127241, 9975, 134854, 22950, 134876, 91670,
    10386, 33833, 127549, 85906, 31674, 33873, 33597, 127422, 10024, 83458, 34307, 127301, 134580,
    129471, 127464, 129499, 23211, 23833, 127429, 56677, 76269, 83398, 134891, 83348, 127383,
    10321, 134900, 130019, 31118, 129452, 100919, 681, 41095, 76763, 134920, 103450, 127395,
    28062, 81031, 51138, 1227, 134650, 55532, 133640, 127495, 127980, 130277, 37899, 129567,
    134942, 127578, 10593, 100383, 98572, 90019, 127639, 1897, 131931, 134946, 129604, 127784,
    24036, 129644, 13244, 111308, 128574, 131677, 64274, 55758, 10197, 63956, 23251, 134620,
    133701, 132238, 25225, 134962, 65861, 48429, 2668, 128122, 103562, 134984, 3543, 112149,
    134993, 24514, 114246, 127826, 65583, 66020, 133694, 111601, 130048, 105965, 128191, 128192,
    128222, 25517, 135011, 135035, 67692, 128365, 135044, 132443, 128458, 128481, 68637, 127878,
    4682, 12698, 24654, 13759, 133816, 39653, 15076, 133833, 132176, 127941, 102575, 130138,
    24180, 127556, 89393, 135057, 127996, 1167, 1612, 127705, 23121, 128047, 24411, 54091, 135076,
    85935, 128097, 132242, 133718, 134633, 135088, 128137, 130362, 105049, 33930, 128161, 132315,
    135109, 77472, 135134, 90136, 135136, 15257, 135158, 135168, 130070, 127864, 131405, 12592,
    32313, 135196, 39440, 66858, 4474, 128310, 135205, 135221, 128326, 128349, 135239, 132036,
    128389, 135252, 128427, 135272, 13588, 135289, 129655, 135302, 129678, 24673, 78508, 133769,
    129687, 68155, 135324, 135338, 84392, 132609, 128616, 135355, 78788, 59116, 77099, 128654,
    133841, 135369, 24202, 77117, 135388, 129738, 135396, 40587, 135410, 128689, 128719, 128721,
    132678, 135433, 135440, 132716, 132733, 135463, 132757, 135485, 135497, 135508, 129804,
    135533, 7040, 17817, 135536, 135557, 128876, 135576, 135592, 133902, 133904, 132930, 132947,
    132982, 135605, 135627, 135645, 135661, 18624, 135676, 135683, 135705, 135721, 61178, 135739,
    135749, 135771, 134757, 135786, 133067, 130176, 135795, 35444, 133172, 135814, 135825, 130830,
    8904, 27048, 128997, 129014, 135852, 74001, 135857, 33317, 129083, 135878, 135902, 135907,
    135929, 135938, 129159, 129829, 133941, 135962, 135972, 135991, 129184, 136014, 136021,
    136033, 21676, 136049, 74747, 133447, 53897, 133474, 129292, 136076, 136081, 136109, 136115,
    136139]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [134, 27520, 40266, 90919, 40276, 214, 127120, 22859, 85299, 27781, 22544, 136149, 75522, 9860,
    161, 91488, 52936, 35511, 31650, 129865, 38405, 136164, 23228, 577, 127373, 136186, 10302,
    23475, 10212, 127528, 49590, 33840, 30183, 118000, 40428, 23575, 43159, 22665, 54624, 127345,
    23246, 28403, 23461, 1277, 23527, 129979, 53290, 133673, 127842, 102663, 131990, 112600,
    110026, 43858, 13604, 15094, 127935, 127965, 131697, 136207, 36116, 38581, 23660, 38493,
    24284, 136212, 127686, 38721, 2148, 129480, 24385, 2098, 136230, 128155, 127817, 92247, 57155,
    130032, 136246, 136263, 13196, 99744, 32299, 93025, 128244, 130089, 54161, 136273, 29208,
    128515, 128538, 136295, 136308, 136328, 15016, 128597, 30550, 113006, 59127, 59234, 128800,
    7145, 45928, 7696, 136340, 136354, 136373, 136397, 136404, 19470, 134781, 136422, 136441,
    136459, 133229, 136466, 136482, 129049, 129070, 136497, 136527, 129114, 133333, 136529,
    129176, 130231, 47689, 136545, 129277, 21970, 136563, 22049, 130240, 136590]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [22317, 75447, 27520, 75480, 134, 80235, 40266, 214, 40276, 27546, 127120, 27781, 22544, 22733,
    52936, 27495, 9860, 22859, 31650, 176, 38405, 129399, 35511, 64595, 10785, 33577, 27571, 9260,
    89224, 88734, 127373, 35305, 34235, 77167, 54624, 38493, 41302, 118000, 23571, 43159, 133673,
    49590, 91651, 1054, 2344, 127739, 127842, 15094, 127935, 127345, 24284, 130289, 127682, 23042,
    38720, 23461, 1100, 10282, 24385, 128084, 2590, 130434, 2098, 77413, 11360, 127817, 136604,
    57155, 102663, 99744, 32299, 128244, 3847, 132469, 43858, 42645, 29191, 128538, 133788, 15016,
    128597, 24958, 113006, 128627, 127965, 129747, 59234, 128757, 7145, 45928, 26606, 7696,
    130744, 133229, 136470, 129049, 129070, 133326, 129176, 47689, 129277, 133504, 21970, 129847,
    22051]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [75445, 134, 80235, 40266, 75480, 83129, 27546, 40278, 63296, 90919, 75522, 136149, 52936,
    22500, 129927, 129399, 38405, 136608, 31650, 88734, 136164, 134598, 63734, 136629, 77167,
    64595, 40428, 43159, 49590, 89560, 118000, 89224, 22665, 54624, 91651, 76605, 55730, 63852,
    81060, 134111, 136645, 2344, 2590, 130434, 24440, 102663, 131990, 94147, 43858, 136664, 94131,
    114983, 131696, 127345, 136674, 23660, 130289, 1277, 35388, 31688, 39201, 77361, 54110,
    136697, 77413, 11360, 77435, 136706, 136263, 136730, 14477, 136746, 67892, 132469, 68761,
    136273, 53463, 67010, 136308, 136764, 128597, 128627, 132194, 136773, 136784, 127965, 136806,
    132790, 132964, 136340, 136817, 136840, 81966, 134781, 136459, 133202, 133229, 133327, 21306,
    136529, 136860, 85227, 136876]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [75445, 90919, 91406, 40266, 83129, 40278, 63296, 22859, 75522, 85299, 136149, 75666, 22500,
    129865, 129927, 136608, 136888, 23340, 577, 129399, 136164, 36116, 88734, 89560, 76420, 64595,
    76202, 75927, 136212, 134111, 136896, 129979, 43159, 89224, 49590, 91651, 76605, 23886,
    136918, 2148, 86680, 136645, 42099, 65850, 2590, 24440, 128155, 136930, 92247, 136954, 102663,
    131990, 136664, 131697, 136207, 1549, 136674, 23660, 38493, 136972, 127682, 76615, 38721,
    23461, 63852, 81060, 35388, 23571, 24385, 136976, 77361, 77413, 136996, 11360, 136706, 57155,
    136263, 67892, 132448, 130089, 54161, 68761, 136273, 53190, 128538, 67010, 137022, 136764,
    128597, 127935, 30550, 132194, 136773, 137030, 136806, 137040, 136340, 136817, 137059, 134781,
    136459, 136466, 136497, 137087, 136529, 137091, 137104, 136860, 130231, 136545, 85227, 137128]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [35267, 30930, 22325, 27513, 75447, 27595, 54376, 27546, 40294, 126995, 83083, 27781, 63167,
    31000, 9354, 9260, 35305, 40323, 31573, 35489, 31029, 196, 27571, 137144, 31056, 27696, 27749,
    85424, 35352, 27667, 9241, 48161, 48180, 33833, 22669, 22733, 9476, 38317, 410, 33593, 31118,
    34235, 38297, 31420, 38339, 38383, 9975, 31255, 28341, 137163, 9698, 89268, 137180, 83232,
    35286, 137188, 137201, 137219, 9656, 31197, 137232, 27976, 134068, 83734, 131647, 120083,
    134833, 1025, 10435, 100970, 28362, 27859, 100919, 31452, 28757, 24294, 31297, 41206, 30050,
    10068, 88673, 120186, 35388, 31799, 10193, 1612, 137253, 11093, 31627, 35368, 120270, 131366,
    120475, 41351, 120356, 40341, 31462, 33700, 64461, 38467, 33873, 34331, 137270, 38442, 31650,
    137291, 35590, 10867, 31599, 33869, 31811, 10700, 137301, 41225, 137312, 31479, 38620, 40465,
    49912, 40430, 48440, 35610, 38761, 137336, 127576, 54624, 38916, 86875, 31339, 83296, 11051,
    23670, 77167, 64008, 23862, 32179, 81158, 38788, 34382, 89516, 131388, 137345, 137365, 36176,
    120806, 120847, 121383, 50356, 137383, 11775, 131170, 11805, 131517, 121187, 104731, 137404,
    137413, 39178, 12256, 31866, 137425, 91032, 131834, 137451, 131740, 137471, 137481, 39201,
    137494, 11196, 39238, 137508, 137526, 121041, 137549, 54447, 25319, 121461, 11836, 41734,
    100016, 11329, 129618, 11949, 25351, 25368, 133673, 137552, 11397, 137575, 28584, 29119,
    32264, 137598, 137615, 137626, 65081, 137638, 137650, 137668, 77274, 130417, 127739, 128028,
    25185, 131755, 83806, 137683, 121349, 48531, 3479, 130444, 137700, 133997, 83695, 54611,
    137716, 137730, 137759, 31555, 137770, 132264, 137777, 132276, 137800, 31919, 99739, 48557,
    131982, 33946, 137808, 38852, 137829, 25406, 104011, 15250, 134001, 12608, 137850, 137859,
    39542, 78391, 78429, 133788, 137876, 137895, 137910, 32080, 39694, 39698, 84009, 67445,
    128627, 78788, 137923, 11415, 64857, 137941, 34543, 35739, 11493, 137964, 137980, 137999,
    89494, 138002, 34399, 100601, 103838, 138017, 85611, 39343, 121580, 14222, 138032, 121628,
    138060, 103572, 13234, 138077, 128264, 58121, 138089, 138109, 32306, 58158, 138123, 138133,
    138152, 39494, 138169, 138190, 32363, 4557, 78371, 138205, 138220, 138233, 138252, 2989,
    129532, 13644, 122432, 32455, 28612, 138266, 38903, 83960, 138276, 138297, 138304, 12750,
    53230, 122555, 32476, 14929, 29293, 32078, 132532, 42963, 15517, 14026, 138326, 67386, 15062,
    32593, 57591, 14121, 53525, 77907, 123325, 103020, 32140, 138337, 11131, 34355, 89966, 28469,
    138357, 138375, 56327, 138391, 131990, 138405, 138421, 94147, 138436, 138461, 138473, 40504,
    122116, 138484, 89686, 25573, 128244, 13286, 58771, 14357, 29125, 31960, 138501, 40519,
    138512, 32010, 138541, 133746, 138549, 138572, 122960, 42515, 138584, 128413, 138604, 138612,
    51524, 52033, 138636, 138646, 138668, 138687, 122358, 25708, 138691, 122398, 134285, 130383,
    121747, 28594, 66196, 23798, 129687, 131471, 39615, 121816, 138707, 138731, 68241, 85501,
    138747, 32519, 81529, 138761, 138777, 138788, 138805, 138816, 85504, 132583, 39653, 81605,
    36492, 3142, 24950, 39135, 114983, 138833, 24221, 14143, 78802, 14161, 67590, 32299, 138858,
    31982, 134261, 136746, 138872, 132469, 84266, 86107, 93225, 138890, 138908, 138918, 138940,
    138945, 138970, 32051, 13731, 28628, 36477, 138982, 138999, 88603, 139023, 90478, 139032,
    139042, 139071, 139075]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [139100, 139114, 81644, 139124, 139145, 139166, 139175, 139198, 90509, 139214, 139230, 81654,
    32653, 87703, 139244, 139248, 139275, 139282, 15820, 139299, 139323, 139335, 139355, 139370,
    139385, 139400, 139412, 139435, 139441, 139464, 139482, 139497, 139515, 139523, 139549,
    139554, 82774, 139581, 139591, 139606, 139630, 139639, 139654, 139678, 139687, 139711, 139721,
    139743, 70211, 139750, 139766, 16589, 139790, 139806, 139816, 139826, 139855, 139866, 70548,
    139880, 139895, 84621, 139915, 32797, 32813, 139930, 139941, 139959, 100190, 139977, 70749,
    139990, 17215, 29469, 140014, 140030, 140041, 140059, 140071, 59307, 140084, 29478, 140100,
    86725, 140112, 123445, 140141, 140146, 140174, 140180, 140200, 140212, 140239, 140243, 132757,
    140256, 130629, 140280, 140290, 140304, 140323, 140350, 95515, 17672, 34628, 17731, 140361,
    39802, 86548, 140373, 140399, 130655, 140414, 140430, 140435, 140462, 140479, 140490, 140507,
    124114, 140512, 26457, 140541, 140556, 54718, 140568, 140576, 124150, 140601, 140615, 140633,
    140649, 140659, 140686, 132903, 86136, 140703, 140708, 45916, 140731, 124319, 140741, 18193,
    140764, 140770, 26606, 140796, 140809, 39886, 134031, 79435, 79454, 140829, 124493, 124514,
    140840, 124556, 124583, 124603, 140857, 140877, 140882, 140899, 140927, 18624, 140935, 140949,
    90803, 72697, 140971, 140989, 141004, 141009, 141025, 18712, 141045, 141069, 124921, 46311,
    141079, 141093, 141105, 141129, 125041, 141139, 141166, 141181, 81890, 131502, 18998, 141194,
    39931, 39938, 141208, 141220, 33064, 125216, 141246, 19264, 141253, 141265, 141290, 141309,
    125425, 141319, 141334, 130176, 141350, 141361, 141380, 125508, 141404, 141420, 141433,
    141453, 73370, 141461, 88064, 141476, 141496, 141513, 141521, 133117, 141541, 34699, 134505,
    141564, 141581, 141588, 19925, 125796, 40621, 141612, 141618, 141643, 141662, 141672, 141690,
    141698, 141723, 141729, 97256, 141758, 33199, 126005, 141765, 141779, 141792, 141818, 141834,
    33267, 27048, 53825, 141848, 141860, 126097, 141885, 141902, 141915, 141927, 141940, 130856,
    141964, 141980, 141997, 142012, 142019, 142044, 33308, 20399, 126231, 142053, 40642, 142065,
    20686, 142084, 33359, 33360, 142097, 142116, 142132, 142144, 142162, 142190, 142201, 20789,
    142212, 142230, 142255, 142259, 21118, 131298, 21124, 142279, 33419, 142297, 142315, 142323,
    142343, 142365, 142382, 30823, 133377, 142399, 40143, 49336, 21433, 142401, 142422, 142432,
    142453, 142467, 47697, 27217, 21604, 142486, 142510, 142520, 142533, 142559, 142575, 142586,
    142600, 113559, 142613, 142638, 142648, 142658, 142674, 142703, 142716, 142723, 142736, 29686,
    29704, 33432, 142754, 142773, 142791, 142800, 142822, 142846, 142848, 109311, 27371, 142876,
    126816, 47970, 142895, 129847, 142898, 40757, 136877, 82003, 133564, 142914, 142934, 75284,
    142952, 126916, 142967, 142987, 85268, 143001, 29797]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [38259, 22317, 54, 27449, 9146, 34184, 22340, 27495, 22414, 9079, 93, 33522, 50778, 9382,
    127120, 30985, 50858, 143012, 50765, 9280, 52936, 29962, 143028, 27942, 38275, 119984, 119931,
    27618, 9427, 76095, 33563, 176, 40877, 23102, 119879, 54978, 9521, 9201, 143052, 31174, 40887,
    27611, 22859, 85846, 27763, 143067, 63567, 40308, 9730, 22864, 120037, 120070, 23818, 119854,
    134049, 120119, 10132, 27825, 23108, 9610, 10915, 10490, 35337, 22913, 9517, 38560, 28378,
    120575, 23062, 10402, 40969, 40409, 120168, 83756, 143079, 22992, 131598, 120024, 23251,
    28750, 143096, 30332, 28164, 38184, 31349, 38321, 38704, 1054, 118000, 31396, 11325, 38868,
    51320, 100947, 64031, 10282, 10758, 10361, 31674, 40480, 39167, 39190, 2344, 120928, 2546,
    39287, 121476, 11846, 10547, 27736, 27853, 39144, 23852, 143116, 23923, 23288, 64941, 12175,
    93613, 131161, 143129, 143142, 1985, 11660, 23791, 11701, 122876, 11869, 28268, 143158, 38994,
    14533, 29154, 101792, 105808, 39111, 14100, 28710, 120542, 38581, 32170, 1409, 28403, 23042,
    120615, 38720, 38744, 89577, 23904, 12125, 11592, 143171, 3372, 143198, 38637, 38958, 121006,
    25271, 121072, 24036, 11910, 39316, 136931, 121165, 11926, 29086, 11382, 13205, 99744, 143209,
    2769, 143220, 32377, 143246, 67811, 3898, 39527, 38882, 14832, 13706, 143248, 12724, 29248,
    13864, 39100, 143272, 24831, 67307, 28681, 25858, 122756, 14992, 99026, 33809, 40548, 1277,
    28432, 23266, 23445, 12212, 28193, 131821, 120920, 1873, 143293, 130462, 2086, 40441, 24028,
    130491, 29042, 127817, 121124, 143308, 111170, 11974, 57168, 39349, 14259, 135035, 130497,
    122901, 39383, 25588, 143313, 13262, 143341, 130515, 15348, 14477, 130533, 43404, 143352,
    143372, 122265, 143384, 3702, 3725, 122335, 122342, 3847, 14674, 14799, 123015, 24090, 14810,
    14816, 131203, 25762, 42788, 35420, 121862, 4746, 24129, 38111, 48881, 39067, 80981, 78626,
    14899, 123183, 30525, 13880, 32535, 29320, 28661, 143397, 143416, 123273, 39646, 25922, 41995,
    143433, 89878, 123306, 24180, 39751, 12935, 130597, 70899, 70912, 143450, 17279, 143464,
    143475, 128719, 59456, 17493, 6089, 143493, 6194, 143506, 6209, 143523, 143547, 143560,
    143583, 143596, 143608, 45364, 45395, 143622, 6825, 6842, 17685, 143645, 6855, 143648, 29532,
    123972, 143667, 30631, 18005, 26499, 18056, 143685, 143698, 7618, 7658, 143724, 125066, 39892,
    131283, 143735, 125183, 143759, 125445, 130744, 19575, 143765, 125545, 143780, 29615, 26892,
    125809, 97200, 130831, 33208, 29619, 143793, 20255, 27066, 143810, 73799, 143829, 126192,
    39996, 126252, 74148, 143840, 40011, 143856, 143887, 143888, 20811, 143904, 47527, 126441,
    21354, 126468, 40116, 143935, 126514, 37540, 143940, 40150, 133396, 21537, 40657, 27233,
    21657, 126693, 40672, 143959, 143979, 40696, 40711, 40735, 29730, 143999, 130967, 129253,
    33482, 22051, 129313, 22222]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [45, 40772, 40276, 34152, 9124, 22478, 22274, 33577, 9103, 22643, 89202, 23211, 9574, 127257,
    9881, 54565, 777, 10500, 22815, 22534, 120096, 120007, 22451, 131358, 38405, 38495, 9190,
    119827, 63650, 120198, 37663, 120334, 23571, 85530, 10010, 10431, 3230, 120435, 10168, 1206,
    38508, 23475, 10723, 120975, 3539, 24514, 127826, 12408, 28574, 39027, 80402, 10177, 23661,
    130277, 10248, 23833, 127996, 120416, 10460, 144006, 10933, 23970, 13020, 121293, 25240,
    120976, 121441, 38647, 33930, 15198, 15291, 39367, 13219, 14308, 15341, 93754, 144022, 121685,
    24654, 39581, 121767, 4143, 41918, 24235, 84045, 40587, 71400, 130621, 144033, 144056, 124937,
    130705, 144078, 34095, 20284, 144090, 21185, 27175, 21447, 21683, 144102, 21957, 144116]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [2, 27458, 9113, 22438, 27439, 34152, 22375, 9124, 75480, 22478, 9190, 9223, 9103, 83103, 9744,
    22643, 28018, 33577, 120052, 777, 10500, 28146, 85878, 9453, 63349, 28086, 144137, 40835,
    34247, 3230, 34265, 10168, 10473, 10212, 11028, 10933, 10723, 35313, 12252, 28541, 40562,
    27876, 38508, 10979, 23181, 38783, 31540, 144155, 13020, 144162, 31718, 25202, 11213, 144190,
    31890, 29026, 15198, 13219, 39027, 32018, 105476, 29177, 13656, 12759, 33804, 29390, 24175,
    17242, 32873, 40581, 18341, 144199, 19474, 144215, 19691, 35478, 33171, 34095]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [2, 27458, 9113, 50678, 34152, 75480, 29841, 9223, 119827, 85350, 54565, 9744, 131358, 34247,
    86016, 9453, 82114, 38453, 144236, 63629, 133977, 85878, 63349, 63650, 88874, 28086, 144253,
    22393, 88734, 34265, 34303, 23181, 144257, 121293, 144281, 28541, 144294, 3564, 30137, 27876,
    120577, 10979, 55667, 131785, 31540, 13020, 144309, 144162, 144320, 31718, 25202, 144338,
    65399, 144190, 31890, 29026, 32018, 132462, 12759, 33804, 24175, 34429, 40562, 84045, 17242,
    123896, 144033, 144352, 72004, 18341, 144380, 124937, 20039, 20284]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [2, 45, 90907, 34152, 33577, 9124, 75480, 89202, 54565, 22274, 22643, 120096, 120007, 131358,
    34247, 120198, 22393, 119827, 37663, 85878, 88734, 63650, 91651, 120334, 120277, 119971,
    120435, 10168, 131133, 131150, 120895, 144257, 144309, 39027, 131444, 131696, 34279, 144389,
    23661, 23833, 27876, 40458, 38508, 10933, 120746, 121293, 25240, 120976, 33716, 144294, 3564,
    15198, 13219, 15341, 93754, 131435, 144407, 24175, 34429, 24235, 84045, 32873, 40587, 144431,
    59380, 71400, 130621, 124396, 125365, 33171, 125969, 34095, 20284]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [2, 27458, 27439, 50678, 9095, 54, 22317, 27449, 9113, 34152, 9079, 22340, 75480, 34166, 9146,
    29841, 22375, 22367, 93, 34184, 22438, 40835, 22393, 104, 85350, 30985, 50778, 9160, 9223,
    30954, 27495, 27618, 34218, 9280, 29962, 54978, 27691, 23102, 28018, 143028, 31426, 50858,
    27950, 9793, 9816, 31144, 144444, 176, 9781, 75857, 29923, 9744, 143012, 9453, 31236, 28750,
    134049, 10132, 34247, 34481, 28086, 27922, 1054, 31122, 85878, 28117, 28146, 27876, 23288,
    144463, 109757, 10915, 10490, 27763, 27853, 30137, 10282, 11071, 10561, 23062, 3334, 28541,
    34279, 37663, 38560, 27736, 34265, 1409, 23852, 10460, 10979, 23904, 10758, 144464, 31540,
    12201, 12252, 143129, 31718, 89878, 75906, 28710, 88874, 32170, 23042, 34303, 10212, 51179,
    28432, 23308, 23181, 2305, 11592, 144320, 144190, 31890, 25271, 3702, 34588, 68090, 13706,
    42907, 29320, 28661, 28681, 24175, 34429, 40562, 28701, 91155, 28378, 34477, 10884, 748,
    28855, 12212, 28193, 144162, 144492, 81219, 25202, 11724, 29026, 144510, 15222, 144519,
    135035, 13205, 13219, 13262, 90174, 31946, 66722, 32018, 32377, 2836, 144542, 14832, 131203,
    144547, 144566, 33804, 14899, 13880, 32535, 24967, 14081, 131884, 32156, 144583, 144593,
    15681, 16558, 26212, 32821, 17242, 40581, 32917, 29503, 143608, 29506, 144616, 6842, 17685,
    6855, 29532, 123896, 144625, 18056, 144653, 143698, 26668, 7618, 18341, 46205, 32960, 144199,
    19556, 144667, 125545, 19691, 33139, 144675, 130831, 33208, 29619, 20255, 27066]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [9124, 33522, 22592, 125, 597, 22643, 522, 120037, 22638, 10109, 85846, 10500, 28164, 33916,
    23791, 22992, 24261, 3230, 28457, 10576, 12175, 12273, 24090, 24996, 10010, 10473, 10041,
    32205, 144688, 11213, 40441, 3564, 144704, 25588, 29146, 13656, 25762, 35420, 121862, 113006,
    32123, 25986, 16264, 26183, 32873, 17455, 144215, 125809, 20162]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [33522, 22478, 22778, 27477, 22592, 50751, 9406, 27955, 88848, 33684, 10500, 10109, 34439,
    111132, 32205, 23787, 34783, 3216, 12175, 12273, 33727, 144729, 24090, 33783, 34411, 143433,
    24996, 88734, 33847, 120732, 10473, 2147, 10041, 80801, 144688, 34510, 144740, 65116, 31847,
    11213, 51811, 115105, 24566, 34570, 29146, 13656, 123015, 25770, 13864, 24840, 32123, 34602,
    16264, 44337, 26225, 113318, 34609, 17455, 34644, 144352, 34674, 35465, 46982, 34719, 20162,
    134572]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38259, 75393, 63131, 33522, 27634, 22592, 63539, 27477, 85846, 27955, 34439, 111132, 86016,
    34783, 24261, 120168, 65341, 34411, 22272, 86776, 83167, 88734, 80801, 34519, 13020, 11213,
    51811, 144704, 110125, 29146, 13656, 144760, 121862, 33783, 24840, 35055, 67403, 32123,
    144768, 34674, 73568, 20162]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [38259, 33522, 63229, 120037, 85846, 28164, 86016, 133977, 120168, 23787, 83167, 38184, 51811,
    144729, 86776, 88734, 131785, 13020, 65341, 40441, 144791, 123015, 24090, 121862, 13864,
    24831, 67403, 144813, 144352, 144215, 143793]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [2, 38259, 9113, 75393, 27458, 50678, 34152, 40835, 75480, 22340, 63131, 9146, 29849, 34184,
    34166, 9079, 82155, 27495, 29962, 144816, 50765, 22393, 40924, 34218, 86776, 86286, 27950,
    144444, 31426, 143028, 50778, 75740, 307, 85846, 31144, 120037, 86647, 34439, 134049, 131358,
    82114, 119879, 86827, 29923, 34247, 63629, 85864, 64251, 40877, 9852, 81060, 34481, 120168,
    10490, 86016, 31122, 85878, 9453, 35513, 9521, 10132, 144836, 34265, 86717, 38453, 83167,
    85834, 27763, 85906, 34519, 38184, 75906, 31314, 34279, 22915, 85528, 27853, 80421, 28541,
    144294, 80396, 88874, 27736, 30137, 27876, 144857, 23613, 82227, 10758, 12201, 144281, 83490,
    65800, 37663, 88734, 32170, 84066, 80801, 91752, 144868, 28193, 65341, 131821, 144891, 80908,
    144903, 144162, 144320, 143198, 144338, 65399, 31890, 80672, 78192, 13205, 24566, 144920,
    68090, 123015, 84298, 4738, 24831, 122650, 85996, 40562, 37899, 64205, 28432, 64514, 64927,
    31540, 144929, 133648, 86399, 38637, 144190, 144944, 120876, 40441, 144966, 144989, 14251,
    144519, 58065, 144999, 67697, 90174, 121658, 122943, 143352, 32018, 144791, 34588, 145023,
    145030, 144760, 13673, 78546, 145046, 38111, 33804, 13880, 32535, 29320, 28661, 34411, 143397,
    105707, 29332, 87677, 67403, 24175, 34429, 24967, 52628, 131884, 28701, 14151, 91155, 48977,
    49020, 17242, 145056, 144616, 45416, 145083, 145098, 145108, 145125, 18056, 145141, 145162,
    145170, 86158, 145190, 36771, 26668, 145211, 46173, 7618, 46208, 145220, 145235, 145263,
    72648, 145265, 145293, 35159, 124937, 144667, 144675, 19917, 145298, 134525, 47074, 145327,
    73568, 145338, 145345, 27066]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22317, 27439, 27449, 33522, 54, 9223, 63229, 22438, 85350, 145366, 22367, 176, 28018, 27618,
    23062, 133977, 143012, 41302, 64941, 11592, 2086, 42907, 23852, 23904, 12212, 145381, 41662,
    25202, 25271, 102751, 89878, 84045, 6712, 144625, 144813, 71792, 125545, 130831, 33208, 20255]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [27439, 9095, 80195, 22438, 54, 22375, 27477, 9223, 22367, 27634, 145366, 91485, 80259, 34807,
    11112, 22272, 28018, 27618, 23062, 145393, 54978, 81031, 37584, 23308, 42907, 23904, 12252,
    41648, 25202, 25271, 51811, 92225, 36247, 67843, 144566, 33783, 35055, 145408, 128900, 145437,
    145454, 34674, 145459, 145483, 130831, 33208, 97345]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [80195, 22375, 100668, 9223, 63190, 27634, 83129, 83478, 91485, 34807, 145492, 63893, 22272,
    53977, 50825, 63734, 91436, 80259, 103432, 86294, 54362, 51659, 101434, 145511, 145393, 63324,
    81031, 37584, 145532, 64416, 10785, 11590, 89224, 83315, 52559, 28018, 83254, 82312, 51127,
    76615, 56173, 10061, 41283, 12242, 83779, 41648, 25202, 145541, 144253, 92198, 92225, 87425,
    83923, 145553, 145573, 128539, 144566, 87622, 35055, 77814, 145586, 25058, 145605, 145626,
    145408, 145637, 145662, 145437, 84926, 145668, 145454, 96441, 145683, 97308, 97345]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [22317, 80195, 33522, 63259, 63229, 27634, 91446, 22272, 100668, 91485, 133977, 50825, 63734,
    63893, 145393, 40887, 52936, 54362, 91436, 83254, 80779, 145702, 41302, 11590, 103970, 83779,
    67305, 80259, 89224, 83315, 63392, 82312, 81031, 51127, 76615, 56173, 38593, 23904, 41648,
    2086, 87425, 83923, 145553, 145573, 145718, 143272, 145735, 77814, 105846, 145408, 17880,
    145750, 145775, 145777, 84926, 145683, 125545, 145459, 145792, 136433, 97345, 128988, 143810]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [2, 38259, 22317, 34152, 75480, 90935, 27449, 9146, 29849, 22340, 34184, 33522, 63229, 52936,
    80235, 29962, 22393, 98384, 83159, 40887, 89224, 37663, 90949, 63349, 85846, 9907, 143028,
    143067, 34247, 63650, 35513, 134049, 120037, 40308, 9744, 119879, 131358, 40969, 10490,
    120375, 133977, 86717, 33563, 34216, 131598, 63629, 34481, 86016, 38455, 34279, 85878, 88734,
    143096, 120168, 23062, 54978, 75740, 89145, 75708, 27853, 131133, 34265, 51127, 131785, 91752,
    38184, 120651, 40409, 88874, 27876, 23852, 80421, 143116, 12156, 131821, 143129, 120928,
    144891, 144281, 38560, 91016, 37899, 100947, 28750, 23613, 23904, 64927, 90000, 144868, 12201,
    128047, 120779, 144320, 144294, 145816, 145828, 145854, 144857, 31540, 120746, 120896, 145856,
    144309, 131931, 38958, 145876, 121006, 128097, 121072, 145901, 143352, 14593, 123015, 67027,
    143248, 121862, 4738, 143272, 24831, 122650, 67307, 105707, 87677, 84045, 64031, 132215,
    12212, 120895, 145381, 1870, 143293, 145919, 132238, 121398, 40441, 15222, 136730, 145926,
    13262, 102749, 122943, 145942, 130533, 143384, 145964, 128365, 145980, 143246, 67779, 145998,
    146004, 38882, 121767, 146021, 144407, 3044, 144547, 38111, 48881, 123183, 87656, 146042,
    24786, 13882, 29320, 143397, 77726, 146056, 93339, 123221, 122756, 68319, 14992, 14011, 67403,
    68449, 33809, 40548, 89878, 24175, 34429, 85996, 132194, 105846, 146065, 17242, 134370,
    146095, 143475, 128719, 59380, 146103, 132661, 59456, 146113, 146131, 146158, 146169, 143583,
    71409, 146177, 144616, 6652, 29532, 123896, 144625, 30654, 146193, 146223, 71809, 130657,
    144352, 146232, 132817, 26543, 145141, 124200, 95683, 146250, 72260, 124375, 124400, 145777,
    146268, 124937, 146275, 96355, 72939, 146291, 134034, 133042, 134442, 81932, 125365, 125445,
    8579, 146318, 146334, 125545, 73329, 134470, 125625, 79790, 146339, 19917, 134525, 47074,
    133174, 97200, 33171, 143810, 146366]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [22274, 54, 93, 27495, 54565, 119984, 131581, 30985, 27942, 27618, 50765, 76095, 100689, 119827,
    119931, 131696, 119971, 27611, 35337, 120052, 146374, 119854, 176, 127120, 10132, 63734,
    22859, 119916, 9521, 120229, 40877, 38275, 23102, 120024, 10915, 11660, 120119, 91651, 120732,
    30137, 23818, 120575, 120435, 1054, 28164, 41302, 143171, 121293, 143198, 43159, 33716, 39027,
    127314, 131677, 10547, 120334, 120577, 51138, 51320, 38508, 120338, 64941, 23787, 120976,
    50671, 24028, 13219, 99744, 130515, 132013, 132404, 105308, 43404, 3702, 93179, 29154, 101792,
    131444, 14810, 25762, 35420, 122527, 24129, 32535, 28661, 143416, 39751, 24227, 144431, 17493,
    143596, 95468, 132777, 30631, 26473, 18056, 124396, 7618, 7658, 143724, 125066, 54499, 146397,
    125809, 33208]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [9113, 50678, 27458, 54, 9079, 54565, 27495, 50765, 143012, 27950, 119984, 30985, 27618, 50858,
    50778, 27611, 144444, 176, 570, 9453, 10132, 28086, 41302, 40877, 85834, 22913, 9521, 30137,
    127376, 28164, 38275, 63567, 1054, 91735, 28541, 86776, 31314, 10547, 120577, 34303, 23181,
    10758, 11592, 103970, 143198, 144338, 65399, 31890, 144729, 66209, 24129, 40562, 85864, 32170,
    51320, 129499, 64941, 65341, 25271, 80672, 121063, 24028, 14251, 99744, 32018, 3702, 29154,
    101792, 25762, 87622, 145046, 33804, 13864, 32535, 28661, 143416, 39751, 28701, 17493, 29506,
    45416, 146406, 30631, 146421, 18056, 145170, 7618, 143724, 144380, 145298, 146397, 33208,
    20255, 20284]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [9113, 75393, 63131, 50678, 82155, 9079, 63259, 50765, 27942, 85834, 144444, 51047, 144816,
    91485, 50778, 31314, 145393, 40877, 63734, 30137, 10758, 119916, 83315, 27763, 146437, 85864,
    127376, 134111, 52730, 83254, 41302, 83129, 86776, 75906, 22915, 9521, 10132, 80779, 81060,
    145702, 100902, 131621, 65341, 103970, 80908, 144903, 143198, 144338, 65399, 146461, 85935,
    122591, 35055, 40924, 80396, 32170, 10270, 76615, 129499, 89775, 144929, 133648, 146464,
    132242, 80672, 28541, 78192, 14251, 32018, 144760, 145573, 78580, 145046, 33804, 32535, 68407,
    40562, 48977, 95468, 146482, 146503, 45416, 146524, 146531, 145083, 17880, 145098, 86582,
    18056, 145170, 46173, 7618, 46208, 146545, 146563, 54499, 145359]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [9113, 75395, 27432, 22274, 54565, 119810, 63259, 48213, 119946, 30985, 119827, 131581, 119984,
    119931, 76095, 27611, 23039, 134111, 63734, 119854, 119916, 86776, 83254, 85864, 120229,
    146579, 23102, 131696, 119971, 85834, 41302, 131621, 144903, 83129, 52730, 91651, 103985,
    23818, 51062, 145702, 120338, 131683, 131801, 103970, 121923, 133648, 120680, 85935, 35055,
    127314, 80388, 131677, 120732, 120575, 10270, 120334, 120577, 51138, 76615, 131760, 129499,
    77321, 146602, 28999, 120976, 146464, 83819, 132242, 121063, 115049, 132013, 105308, 132428,
    29154, 101792, 54181, 132095, 134288, 131444, 35420, 132503, 68224, 33804, 89054, 32535,
    134360, 95468, 45416, 132777, 145098, 124034, 146614, 146635, 54499, 146397, 20169, 134567,
    145359]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [35267, 30930, 40772, 80216, 22342, 27594, 30954, 9182, 80340, 90935, 127042, 103801, 80235,
    83129, 63229, 52936, 9378, 63259, 83524, 27696, 196, 31029, 33570, 146649, 35489, 83137,
    80324, 33729, 33593, 34834, 34216, 98384, 48213, 85528, 75708, 75740, 31420, 63349, 55067,
    83167, 35352, 89224, 85834, 38317, 31090, 31086, 63734, 83254, 146661, 86647, 63571, 38405,
    146685, 31217, 37860, 146698, 63481, 146706, 146720, 80457, 120037, 83212, 146737, 31799,
    131358, 120098, 120128, 55584, 51179, 64162, 80402, 80779, 51062, 23613, 81060, 77159, 83296,
    63797, 37584, 91735, 82227, 86717, 129499, 83734, 63952, 56173, 85536, 89298, 10700, 40341,
    146759, 134650, 134111, 91878, 131621, 33700, 38455, 83610, 86697, 146772, 64724, 86855,
    146794, 10675, 34331, 146807, 38442, 83550, 64514, 99961, 11071, 89437, 91072, 146817, 91752,
    83478, 146836, 85564, 83746, 64461, 98585, 86875, 89560, 131785, 146857, 38581, 103985, 35610,
    83338, 64698, 31297, 76615, 24302, 10249, 51127, 84066, 146876, 65100, 104826, 146882, 146909,
    146918, 100293, 146942, 146950, 65358, 146963, 38637, 11637, 85935, 28999, 146464, 146989,
    137700, 146999, 87425, 49969, 64768, 92023, 65053, 77958, 137636, 65116, 147011, 147025,
    64884, 147048, 77990, 51753, 81150, 80857, 147062, 84105, 64925, 90000, 147079, 25159, 133648,
    131740, 145381, 147095, 103838, 90059, 147108, 147120, 83819, 11729, 147150, 40441, 147162,
    147179, 137549, 147192, 98636, 49674, 89637, 147201, 137999, 85595, 147220, 78015, 54650,
    98658, 144868, 103970, 31710, 147244, 131821, 137365, 57718, 147253, 144320, 131753, 83806,
    144281, 145541, 147278, 137683, 147291, 83490, 146602, 120688, 147309, 137730, 132266, 31919,
    78192, 147315, 11816, 121463, 147342, 130347, 121535, 24539, 147349, 25468, 90151, 25526,
    147365, 143318, 147389, 68707, 147392, 66209, 147419, 147426, 90355, 35055, 32088, 13956,
    145735, 84001, 145586, 25957, 33898, 89966, 67615, 147453, 147456, 50664, 85950, 54447, 87066,
    86094, 11240, 131188, 147474, 65510, 131982, 127805, 65556, 121165, 127507, 38695, 84166,
    80949, 147489, 66621, 147517, 57212, 147531, 89686, 31929, 66095, 147544, 147553, 147573,
    121658, 102751, 147597, 147613, 143352, 132042, 138872, 90263, 146004, 147625, 58988, 84266,
    147647, 25698, 138940, 134285, 147661, 54181, 138945, 67027, 4136, 147673, 147692, 4191,
    147708, 32051, 147720, 81500, 83983, 68224, 36477, 93314, 147733, 14011, 68407, 68892, 122807,
    67403, 84400, 3142, 67528, 131884, 53533, 84045, 147744, 103012, 25058, 2086, 65002, 147764,
    80932, 85954, 39343, 147782, 12565, 80963, 147806, 147810, 121628, 147838, 76743, 147846,
    90174, 147858, 143337, 147882, 147901, 147916, 147929, 93074, 101728, 101269, 134261, 147950,
    147959, 128365, 138541, 147970, 147999, 148007, 78381, 83897, 148020, 91094, 83947, 148033,
    148052, 138668, 148067, 148081, 148109, 43858, 148117, 148132, 134310, 148148, 121767, 144760,
    91129, 38903, 146021, 145573, 148172, 148181, 78580, 81460, 68196, 4738, 67159, 33804, 14912,
    29320, 122650, 84358, 122680, 138788, 148193, 148216, 138805, 29332, 87677, 90388, 33809,
    148230, 89902, 77831, 57591, 148240, 105846, 67552, 25987, 14151, 67582, 77148, 138032,
    128235, 66722, 32306, 138169, 135239, 148260, 148283, 42504, 34570, 32363, 148301, 138205,
    83919, 138612, 132443, 84298, 148315, 32476, 80981, 148327, 148337, 148352, 99113, 68952,
    90478, 148382, 148384, 94320]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [78864, 148404, 148418, 148447, 139145, 148452, 144583, 69237, 139214, 148478, 84426, 69381,
    148486, 69407, 148499, 139282, 148522, 148530, 148552, 148575, 148588, 148598, 82774, 84446,
    84449, 69647, 148613, 148624, 16099, 148644, 148661, 148677, 148689, 148704, 69876, 148735,
    148739, 148760, 148775, 148789, 148814, 148822, 139589, 148842, 148860, 148879, 148885,
    148905, 148912, 148941, 148953, 148973, 84541, 70206, 148978, 139709, 149005, 149020, 149030,
    149055, 149065, 149076, 118614, 149097, 149115, 149122, 149137, 149155, 149171, 149197,
    149214, 149220, 149235, 81703, 81721, 84569, 149263, 149270, 149281, 149303, 94739, 149318,
    149342, 149345, 149373, 79114, 116942, 149377, 149399, 149420, 149427, 149453, 29442, 149459,
    91284, 32821, 149482, 17093, 139977, 149493, 149510, 81780, 149528, 149543, 149552, 149574,
    128689, 149597, 149613, 146101, 134389, 149623, 145056, 149644, 149656, 90762, 90771, 84713,
    146169, 123573, 143583, 71377, 140212, 146177, 149664, 149691, 149708, 140280, 149716, 149728,
    149750, 95494, 149768, 149776, 149807, 149810, 149835, 71671, 149855, 149868, 29539, 146524,
    146531, 134696, 149878, 149898, 39810, 17880, 145098, 149910, 149924, 140414, 71809, 149938,
    149952, 71913, 149968, 149996, 150013, 145108, 150028, 150040, 134416, 140601, 18091, 150052,
    36737, 150069, 132861, 150092, 86138, 124200, 150108, 150116, 150138, 140703, 150153, 91308,
    150173, 150179, 124293, 150197, 72260, 140731, 150211, 150239, 45993, 150240, 150266, 150276,
    150290, 132964, 84926, 84930, 79433, 150305, 150331, 150347, 32960, 150366, 150372, 35115,
    35125, 150392, 140927, 145263, 150414, 124810, 150430, 150447, 150459, 150466, 104079, 150481,
    150508, 79560, 145293, 150515, 150529, 150546, 146563, 141129, 150575, 46362, 72937, 86213,
    73026, 150581, 150607, 150611, 150633, 150654, 150658, 141253, 150676, 150689, 150708, 150728,
    134442, 81932, 150751, 150767, 73134, 150775, 8666, 150790, 150805, 150817, 35444, 81943,
    143765, 150844, 150852, 150872, 125560, 150882, 134470, 141496, 150905, 150913, 150935,
    125711, 34697, 150950, 97053, 150965, 141662, 150980, 151006, 141690, 125901, 151021, 79871,
    151027, 73568, 90895, 151048, 27007, 27050, 151070, 151075, 151097, 126077, 128988, 151116,
    151127, 135852, 141942, 151143, 151158, 137087, 20354, 151175, 151191, 142014, 151214, 151224,
    151247, 151254, 151279, 74076, 142259, 151290, 151309, 151313, 37094, 151330, 151354, 74541,
    126378, 151368, 151387, 151398, 151410, 151427, 151452, 30823, 151464, 151482, 151488, 151514,
    151529, 151547, 151557, 151577, 126419, 126441, 151598, 40143, 37546, 151607, 151622, 151634,
    151659, 151677, 29661, 151694, 151711, 40172, 151727, 151734, 151749, 142520, 85212, 142575,
    151775, 29671, 126713, 21957, 126731, 151779, 151806, 151823, 151833, 151851, 151866, 85244,
    85260, 151878, 33516, 50191, 142952, 126934, 151892, 22188]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [38259, 2, 75436, 9113, 22393, 40294, 27432, 63131, 34184, 75445, 29849, 85299, 9260, 35305,
    27546, 82155, 75480, 48161, 31110, 91446, 38297, 88734, 40308, 9476, 34247, 63650, 151909,
    85846, 9907, 129914, 86776, 9825, 151920, 134068, 90949, 127270, 131647, 91544, 64251, 145702,
    120168, 35388, 52730, 9241, 9852, 151951, 34481, 31462, 86016, 34279, 37663, 85878, 76071,
    151961, 133977, 291, 22733, 38184, 22669, 80396, 143116, 85864, 23862, 127576, 41225, 89145,
    151978, 91016, 37899, 27876, 76813, 80421, 131133, 65869, 130444, 151994, 145816, 152001,
    137800, 40409, 88874, 89393, 51138, 81055, 31452, 76833, 143129, 120783, 144309, 144903,
    65800, 39201, 121349, 11198, 121006, 145850, 137777, 152024, 152037, 89775, 120746, 128047,
    120896, 120785, 131931, 83509, 152049, 128097, 145828, 144966, 13234, 122913, 58771, 152071,
    122988, 138233, 67984, 138747, 13882, 152089, 77726, 114858, 36492, 32140, 10270, 132215,
    120895, 91032, 132238, 65813, 121398, 137508, 56415, 152108, 152126, 131990, 89667, 138484,
    145922, 152134, 57285, 122943, 138133, 152151, 145998, 128452, 138636, 152173, 152185, 152207,
    152221, 14690, 121739, 68759, 144551, 67103, 53228, 152235, 77651, 152254, 36441, 98992,
    89054, 152260, 24831, 81529, 67307, 14990, 123221, 42954, 122756, 152281, 85504, 91141, 14992,
    14026, 67386, 68449, 34429, 122835, 85996, 39111, 77086, 114983, 134340, 59186, 29469, 152292,
    152307, 140059, 152322, 135395, 152351, 123423, 17408, 152360, 146482, 45266, 144616, 17674,
    152370, 26543, 140615, 152392, 72156, 152412, 95683, 84834, 46001, 124375, 145235, 152431,
    152432, 152457, 152464, 152494, 18624, 152496, 82975, 152521, 152529, 60605, 124937, 81917,
    152544, 141208, 152562, 125183, 19232, 125216, 141246, 152576, 73099, 152606, 152610, 8629,
    152638, 152643, 141382, 134452, 8705, 125648, 79790, 152660, 134505, 152683, 19925, 47074,
    133174, 152689, 145792, 152717]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [34152, 22274, 27449, 75395, 22500, 119827, 9354, 48180, 119931, 83112, 119810, 119946, 134113,
    119916, 23102, 80250, 76014, 120270, 9975, 131581, 127087, 35513, 31255, 34265, 134196,
    152722, 127314, 129409, 34235, 76095, 91799, 120356, 144294, 33563, 31000, 54624, 76763,
    41106, 100919, 120338, 120375, 131683, 34382, 131801, 120680, 132242, 54611, 121041, 39694,
    119971, 131726, 131677, 120732, 27845, 120577, 23670, 100947, 64031, 131760, 120623, 120186,
    152737, 81158, 127739, 121923, 31866, 137345, 152758, 24440, 152773, 122078, 122081, 103572,
    24589, 132013, 51953, 81427, 132428, 114589, 106344, 38111, 85501, 123158, 14929, 84342,
    39762, 123770, 152796, 72424, 132982, 152814, 152824, 140971, 152835, 46349, 96441, 125353,
    134535]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [34152, 22272, 9146, 9079, 29962, 50678, 9354, 100668, 52551, 34235, 152861, 100902, 145393,
    40924, 100683, 83315, 144816, 91436, 9975, 82312, 34519, 131581, 31314, 28018, 152868, 34265,
    120270, 120209, 33563, 31255, 91799, 31000, 75906, 22915, 35513, 63392, 63893, 28362, 28757,
    120356, 51047, 120375, 152892, 34382, 11590, 11724, 54611, 28541, 144294, 152911, 152915,
    122158, 39694, 91485, 84059, 27853, 23670, 64031, 120186, 28193, 121923, 137345, 80908, 25185,
    38958, 144944, 121041, 138473, 122116, 25573, 152935, 83923, 68090, 85501, 84342, 15062,
    52624, 91155, 39762, 145408, 140290, 152814, 152954, 140877, 140882, 72697, 140971, 35159,
    146275, 46349, 152966, 96441, 73385, 145459, 61731, 97308, 97345]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [34152, 9079, 80195, 54791, 50678, 22500, 34166, 100668, 152981, 52559, 134113, 83112, 27619,
    100731, 100683, 80250, 152861, 54881, 23227, 63324, 63893, 91799, 80503, 91436, 75904, 34235,
    63392, 82312, 120209, 80581, 89202, 9726, 55647, 41206, 80908, 83315, 35513, 64274, 131760,
    85902, 34519, 76188, 11590, 83779, 65401, 54611, 152911, 152915, 153000, 12608, 77024, 91155,
    84059, 34265, 101113, 120186, 28193, 78086, 76925, 152758, 11212, 11724, 78275, 36247, 152935,
    51953, 81427, 83923, 58535, 68090, 49729, 85501, 153017, 84342, 80996, 67289, 90438, 32156,
    153037, 153043, 152796, 84905, 72509, 72526, 82982, 153060, 81875, 96441, 153079, 73268,
    73385, 145459, 61731, 153101]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [75395, 54791, 54812, 34166, 22500, 134113, 119916, 83112, 52551, 27619, 100668, 23102, 50784,
    119810, 119946, 80250, 127314, 129409, 86680, 153111, 153125, 54881, 127087, 153137, 9975,
    63893, 131581, 75850, 63392, 134196, 91436, 89202, 76095, 127337, 64578, 65325, 134598,
    131726, 76763, 82312, 131677, 41106, 55647, 134146, 91799, 80581, 93606, 85413, 153154,
    153180, 152911, 89794, 119971, 64274, 120732, 89341, 101113, 100947, 131760, 120623, 131683,
    152737, 76698, 100606, 76925, 11212, 152773, 67675, 78275, 153198, 77024, 24589, 51953, 81427,
    132428, 122997, 114589, 93901, 42602, 58535, 49729, 67010, 153202, 153017, 84342, 80996,
    90438, 77122, 39762, 123787, 124256, 152796, 84905, 152824, 82982, 79544, 46349, 153229,
    153246, 73268, 73385, 134781, 61731, 61787, 153101]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [38259, 2, 34152, 22272, 80195, 9079, 9113, 91346, 22393, 75445, 9146, 63131, 29849, 34184,
    27495, 50678, 29962, 34166, 82155, 145393, 100668, 75480, 91485, 9243, 35513, 34783, 52559,
    152861, 83411, 151909, 100683, 31122, 22733, 34247, 86006, 35286, 50825, 134068, 131647,
    29923, 151920, 127270, 85846, 35562, 82114, 9852, 34265, 10490, 91436, 63629, 28757, 64251,
    34481, 86016, 133977, 63324, 86776, 34279, 307, 63392, 63893, 153253, 85864, 35388, 31460,
    31118, 34235, 28018, 10758, 34307, 89145, 33833, 75906, 83315, 22915, 85878, 80396, 27876,
    80908, 144903, 80313, 82312, 27853, 37899, 80421, 152024, 30050, 31452, 34519, 12201, 65800,
    31555, 137800, 37663, 88734, 84059, 32179, 28432, 41225, 11590, 28193, 83779, 25185, 121349,
    130444, 80672, 11724, 153267, 151994, 28541, 144294, 152911, 152915, 137777, 144966, 14251,
    32299, 58771, 66996, 153289, 77607, 138747, 77726, 34429, 91155, 88874, 10460, 10867, 80801,
    89516, 144929, 153311, 91032, 153325, 83509, 11198, 144944, 34974, 121041, 144519, 138473,
    66680, 25603, 152935, 153342, 145998, 83923, 138233, 153350, 14717, 68090, 145030, 153372,
    123015, 4080, 39615, 14832, 145718, 122555, 85501, 89054, 152260, 81529, 84342, 80996, 85978,
    67305, 114858, 14026, 81605, 36492, 85996, 77814, 77086, 52624, 4317, 40562, 123325, 32156,
    67590, 48981, 145626, 144616, 153376, 17897, 140430, 86582, 140556, 153043, 153394, 72156,
    152412, 95683, 145662, 18193, 145211, 152800, 79499, 152954, 140971, 153412, 141045, 124937,
    96441, 73099, 141361, 73385, 152660, 153435, 145459, 34719, 153447, 88098, 61731, 97308,
    79885, 145338, 97345, 153461, 143810]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [75436, 27458, 85299, 9354, 9260, 80259, 40887, 75393, 50765, 40924, 120168, 9975, 31144, 10132,
    144816, 91446, 35305, 103787, 40877, 31255, 28362, 91799, 120375, 65399, 31890, 54611, 13880,
    31314, 38297, 27634, 9521, 28710, 30137, 23670, 23862, 1612, 89408, 76833, 56327, 36176,
    92225, 153472, 122116, 144999, 32018, 152089, 137910, 24967, 114983, 153490, 152360, 145170,
    145777, 46208, 153504, 124493, 145235, 72697, 153527, 146545, 130830, 145792, 33199]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [27458, 75462, 50765, 63190, 9223, 80259, 31000, 31479, 40924, 86294, 153541, 10132, 75393,
    103432, 9975, 31144, 40877, 53977, 27634, 34807, 103787, 51659, 101434, 153558, 144816, 9453,
    28710, 153581, 88673, 64416, 10785, 65399, 31314, 38297, 27950, 27763, 31255, 30137, 23670,
    23862, 1612, 63852, 91810, 41623, 36176, 41648, 31890, 65923, 153596, 132276, 78179, 92225,
    153472, 122116, 153610, 36247, 153623, 32018, 39694, 24967, 128627, 153636, 77907, 153490,
    45416, 153663, 145637, 46173, 46208, 145668, 146545, 144667, 153676, 145327, 33199]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [27454, 63094, 27458, 75511, 54791, 75462, 37268, 63190, 78, 80259, 131655, 40924, 27634, 86294,
    64745, 75393, 27763, 27619, 76071, 144816, 291, 28710, 88673, 76301, 93306, 76833, 78086,
    41648, 101554, 65933, 78179, 92225, 153623, 85462, 14370, 87622, 39694, 86115, 153663, 153690,
    145170, 145774, 84905, 46208, 153701, 146545, 153676]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [75436, 27454, 27432, 85299, 54791, 63190, 9260, 75511, 33623, 131655, 78, 54881, 27763, 27619,
    76071, 120168, 152981, 91799, 56327, 65401, 11212, 93306, 76813, 76833, 78086, 65813, 137508,
    78179, 92239, 53230, 39111, 32140, 152360, 145774, 84905, 72526, 152432, 153724, 18673, 60841]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [38259, 80195, 27454, 9079, 63094, 54791, 75436, 27432, 34152, 9113, 50678, 75445, 22393, 27495,
    63131, 34176, 75462, 78, 54812, 29849, 75511, 91346, 75480, 54857, 33623, 83112, 100683,
    63145, 63190, 83083, 34166, 27619, 9243, 63201, 82155, 291, 30010, 76095, 27763, 151909,
    83411, 100731, 52559, 152861, 50825, 63705, 63712, 54881, 9825, 82114, 22864, 63668, 152981,
    63324, 83269, 81055, 85846, 151920, 63893, 86016, 80503, 31011, 55647, 34279, 307, 80547,
    51108, 80421, 76249, 64251, 64578, 153742, 119068, 28018, 80396, 82312, 64043, 76071, 40430,
    64336, 80908, 57927, 85878, 88734, 80313, 85864, 89393, 76813, 55984, 64626, 64205, 76833,
    34519, 65800, 83509, 65933, 145816, 83703, 153745, 39111, 22915, 84059, 81031, 37899, 76035,
    100970, 63989, 85902, 80801, 76301, 76188, 78086, 153311, 83779, 65401, 137777, 57168, 14251,
    66699, 14717, 58535, 81529, 80996, 93306, 81016, 85996, 77086, 40562, 91155, 32156, 80763,
    64613, 86060, 55389, 65341, 81219, 65813, 80672, 153267, 153773, 29026, 78179, 81350, 145922,
    67697, 153778, 153623, 153807, 83923, 84280, 57509, 145030, 68759, 153823, 66996, 130106,
    67010, 39615, 67103, 13731, 36427, 68258, 85501, 84342, 67305, 77814, 67472, 28701, 123325,
    153830, 70997, 152360, 71114, 145626, 153394, 84818, 145774, 84905, 81858, 72526, 79499,
    152432, 152457, 124937, 81875, 153849, 61035, 72980, 61046, 81917, 73099, 91316, 81966, 85028,
    73385, 153868, 153875, 61731, 79885, 73700, 97404, 53825, 74111, 142486, 74736, 153888, 80133,
    85268]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [2, 85299, 9260, 134068, 34247, 34481, 120168, 80581, 133977, 76698, 31118, 89145, 101554,
    153000, 37663, 35513, 127576, 91032, 11724, 66589, 144966, 77019, 152071, 153350, 67289,
    77726, 14026, 153910, 153920, 153724, 152529]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [2, 22272, 9146, 85299, 80259, 75633, 9730, 37268, 34247, 52530, 86006, 119741, 34481, 86286,
    77188, 133977, 11724, 85978, 75393, 37663, 31118, 35513, 28432, 10758, 64940, 101554, 66589,
    66601, 138473, 85462, 152071, 81419, 106300, 153937, 77673, 14026, 39694, 84026, 86115, 18193,
    72419, 153953]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [85299, 75551, 75771, 37268, 75633, 100654, 63295, 52530, 37873, 64261, 85381, 86006, 63868,
    119741, 84092, 76698, 86286, 57633, 85422, 65886, 65968, 153000, 77019, 85462, 85978, 153976,
    77861, 37663, 51078, 131677, 56674, 64184, 63832, 28432, 153989, 86047, 154001, 64940, 101554,
    11949, 83846, 66601, 144966, 78283, 81419, 86107, 106448, 77607, 77673, 67289, 84026, 86115,
    17480, 95623, 86158, 72419, 132989, 86181, 152529, 86224, 73310, 73881, 97552, 86251, 80160,
    118871]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [63109, 85299, 75633, 54876, 55236, 75666, 134068, 55195, 75695, 63868, 34247, 64261, 80581,
    76702, 85629, 75985, 57647, 77188, 41144, 10305, 65886, 65968, 77019, 77861, 63771, 64184,
    63832, 84092, 154001, 64940, 91032, 57773, 66601, 78275, 24589, 152071, 81419, 153937, 78565,
    84026, 118447, 78803, 153910, 124256, 72419, 84952, 73310, 73881, 80118]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [2, 75436, 54791, 27432, 63131, 29849, 75445, 34166, 75503, 50678, 54812, 85299, 100683, 40327,
    153137, 83112, 100731, 152981, 100668, 63201, 35305, 82155, 151909, 52551, 89202, 119946,
    134113, 27619, 34786, 23102, 54881, 52730, 91436, 76095, 127270, 291, 63392, 63168, 154029,
    83191, 91446, 80250, 75850, 34247, 28018, 75857, 63539, 9726, 129914, 90949, 154039, 134068,
    76763, 127087, 151920, 80352, 134598, 63893, 63515, 76101, 64251, 86680, 64578, 63388, 75904,
    131726, 80763, 89393, 64067, 76071, 91544, 91016, 31821, 154054, 133977, 75985, 127337,
    151951, 76210, 81055, 83348, 151961, 82509, 80581, 89145, 89232, 89521, 55647, 112305, 83381,
    64796, 89653, 10270, 101113, 51138, 64043, 91057, 83579, 64088, 34519, 65063, 89942, 154069,
    90078, 90087, 28953, 152001, 56931, 80396, 80313, 89913, 64274, 76813, 131133, 76249, 76818,
    154093, 65020, 80621, 154103, 89731, 65268, 76702, 65325, 154120, 43164, 65886, 11212, 145816,
    154135, 56416, 51953, 81427, 67940, 114945, 89878, 67509, 84059, 38916, 154159, 81031, 120326,
    89537, 76035, 55984, 80786, 38744, 89577, 76833, 76869, 81119, 65127, 154162, 137964, 65143,
    89973, 64903, 89775, 89516, 128047, 78086, 120785, 153154, 65401, 65916, 57821, 152911, 89667,
    122913, 66069, 67697, 66699, 14450, 58315, 90182, 154184, 57408, 154197, 84280, 152207, 49729,
    66996, 81505, 13882, 67289, 152089, 89869, 77726, 78675, 123221, 81016, 48915, 85504, 91141,
    68449, 55836, 76259, 80801, 76404, 81091, 154216, 154229, 119747, 65191, 154253, 2305, 154271,
    56327, 91032, 76925, 154282, 65813, 130444, 154297, 80672, 56384, 152108, 144966, 67646,
    77019, 67649, 67675, 92997, 78275, 153778, 58779, 77024, 24589, 152071, 58182, 154311, 67715,
    67804, 68565, 93901, 128452, 154333, 138233, 154344, 152185, 154366, 58535, 3964, 68098,
    29220, 4070, 154372, 154384, 130106, 121820, 78565, 137888, 67103, 153202, 82668, 152254,
    25795, 68258, 28628, 98992, 89054, 89850, 152260, 153017, 81529, 84342, 80996, 67305, 154408,
    92490, 78739, 90415, 154427, 77061, 153976, 39111, 66438, 90438, 154437, 88597, 154453, 90455,
    154478, 154483, 154501, 69019, 139032, 90485, 69072, 91168, 69224, 78880, 154516, 94502,
    154529, 154558, 154561, 154577, 90586, 16069, 69866, 154593, 154612, 154625, 90653, 154653,
    154666, 91209, 154678, 91217, 81667, 91246, 91254, 154692, 154718, 154726, 84651, 70610,
    154736, 70783, 134340, 154761, 140100, 71046, 152360, 146158, 154782, 17605, 123787, 154786,
    154806, 154821, 81838, 79341, 124256, 145774, 46001, 84905, 81858, 153920, 145235, 18390,
    72526, 79499, 154834, 154853, 82982, 72756, 96229, 96242, 153849, 60936, 154871, 61035, 72980,
    154892, 61046, 154897, 81917, 154922, 154930, 61203, 154948, 154963, 61216, 61272, 154985,
    141246, 153229, 155001, 73070, 155019, 155028, 19378, 19393, 152606, 152610, 8705, 73268,
    73385, 79794, 155044, 153875, 61731, 61787, 153101]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [38259, 44, 40266, 9113, 27576, 63109, 22393, 38275, 22500, 75395, 75666, 120081, 134854,
    131647, 85846, 120311, 75480, 119810, 34279, 37663, 88734, 9907, 41106, 120623, 134900,
    127314, 134146, 63929, 143116, 155071, 132238, 155072, 145828, 152773, 89794, 129409, 85878,
    155092, 76776, 76604, 89341, 91051, 80421, 64532, 152737, 78057, 144903, 85413, 57773, 131931,
    153180, 152134, 155114, 68588, 43563, 68751, 67010, 85996, 77086, 32140, 77130, 152292,
    133904, 84834, 85790, 72509, 19321, 155132, 84952, 153246, 8629, 91322, 134781]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [38259, 80195, 34152, 9079, 9113, 22393, 34176, 63190, 119810, 33623, 22500, 9825, 131647,
    85846, 34481, 63324, 29923, 31460, 155149, 9852, 120168, 34279, 9476, 9907, 37899, 80503,
    153596, 75480, 37663, 85864, 85902, 76188, 80908, 144903, 57773, 155072, 153180, 137800,
    82312, 131760, 80421, 64626, 1074, 127576, 11590, 153311, 83779, 81219, 83509, 66589, 153267,
    145828, 152915, 137777, 83703, 78179, 66102, 122959, 83923, 85501, 85996, 77086, 91155, 32140,
    153037, 144616, 72326, 72509, 152457, 155152, 152529, 18725, 73099, 73700]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [38259, 80195, 34152, 75511, 27454, 9113, 75462, 63109, 22393, 75551, 50727, 63190, 63102,
    30974, 9825, 75666, 27763, 27576, 153125, 64261, 38776, 80547, 63324, 34279, 9476, 155176,
    80503, 91346, 85846, 85864, 57647, 63929, 63989, 64184, 64532, 64386, 86656, 64661, 80908,
    65933, 91155, 89341, 80421, 64626, 76188, 782, 64940, 153311, 83779, 81219, 155194, 83509,
    66589, 153267, 83703, 78179, 66601, 66102, 114533, 81448, 89794, 83923, 68751, 67010, 85501,
    81567, 77086, 70835, 153830, 153910, 71114, 86743, 84834, 85790, 84952, 73099, 91316, 73700]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [44, 22325, 90917, 9113, 63109, 75551, 75395, 27576, 63102, 75666, 38275, 76202, 63447, 155208,
    9928, 22500, 64261, 38776, 75591, 75806, 134854, 120081, 75522, 89268, 131647, 89326, 50727,
    119810, 9907, 120311, 88734, 120623, 76466, 33835, 57647, 64158, 63771, 89341, 55799, 134146,
    63929, 76434, 64386, 77203, 155219, 65689, 80847, 155246, 57746, 89794, 64009, 76776, 155252,
    76604, 63936, 27859, 155277, 155281, 64205, 64532, 155303, 85579, 89462, 155312, 152737,
    78057, 76947, 66589, 153180, 131990, 90124, 77503, 92319, 58126, 155332, 68588, 43563, 155351,
    68751, 67010, 68794, 90294, 68165, 32140, 77130, 68966, 78838, 69266, 69328, 155371, 70548,
    155383, 155397, 155423, 144616, 155424, 85790, 72509, 155152, 19321, 155132, 91322, 155449]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [2, 22325, 27513, 75395, 75445, 90935, 22433, 119810, 119827, 22500, 38275, 63259, 129376,
    83129, 129399, 63168, 127270, 127087, 131581, 119946, 119931, 83112, 52730, 76095, 80324,
    75985, 63296, 23102, 80250, 33835, 130019, 89224, 63328, 127314, 88734, 33649, 40308, 83256,
    134113, 127337, 134854, 75857, 63467, 154039, 38384, 134068, 153125, 63634, 120098, 120083,
    134598, 134833, 34444, 134820, 34908, 91072, 31821, 127383, 134196, 133977, 120311, 129499,
    38154, 155457, 1025, 10085, 35388, 120198, 83458, 86680, 89099, 134900, 134111, 120388, 28149,
    64031, 120623, 145702, 120293, 91878, 131683, 131621, 77167, 55584, 76763, 33597, 85878,
    155281, 100919, 51138, 129567, 64511, 83398, 10270, 134146, 155477, 155501, 64551, 155519,
    134650, 155524, 154159, 89393, 89560, 76374, 63852, 134612, 31625, 10747, 84066, 76269, 10593,
    131726, 89341, 131760, 83338, 76249, 83548, 80421, 48362, 91651, 127976, 120326, 76615, 38595,
    129452, 80801, 131801, 130421, 34399, 57718, 155551, 2594, 151978, 155558, 24440, 89115,
    80396, 131677, 65268, 146942, 155573, 134175, 31710, 153317, 131931, 145850, 155588, 146999,
    121072, 87425, 64274, 65020, 83633, 155609, 155620, 154229, 137964, 155640, 155661, 146882,
    155679, 155692, 89653, 155698, 87006, 65727, 65740, 155726, 152737, 76698, 155246, 155733,
    128047, 90019, 91032, 133648, 155756, 66544, 120785, 65360, 152758, 132238, 65861, 85935,
    2590, 128097, 154297, 155769, 152001, 56448, 11777, 137598, 155782, 89444, 89462, 155797,
    137638, 154069, 89715, 155808, 155312, 81119, 65127, 155826, 65160, 89494, 155842, 109918,
    155869, 147443, 132215, 146918, 134218, 136645, 78057, 144868, 76925, 155887, 77361, 153180,
    134984, 155888, 155906, 131990, 132328, 135109, 147810, 92917, 90151, 136730, 12592, 143337,
    155920, 155938, 152071, 84189, 66858, 4466, 155959, 155332, 14566, 77570, 128326, 131420,
    77599, 58396, 134285, 48820, 131861, 112878, 67010, 90290, 78565, 67103, 122553, 155982,
    84392, 68449, 67445, 89878, 155990, 156014, 39111, 32593, 94131, 67528, 129724, 77122, 25093,
    156022, 156039, 156058, 156077, 156082, 1779, 36145, 132242, 147489, 39349, 156097, 25517,
    90136, 156124, 135168, 131405, 114473, 57285, 153198, 58771, 93063, 156135, 121656, 156152,
    122144, 24589, 156170, 156183, 154311, 57342, 4557, 90182, 93167, 156195, 147999, 148007,
    106239, 156208, 67892, 156228, 83947, 132069, 135272, 156248, 154344, 91117, 154366, 156266,
    156282, 132095, 134288, 156301, 156308, 4674, 129655, 68720, 29220, 156332, 145573, 68155,
    156348, 156360, 156370, 78602, 122577, 82668, 156392, 28628, 14904, 89850, 14912, 156414,
    156430, 138747, 156440, 34400, 67305, 84375, 156452, 78675, 123221, 138761, 156478, 132545,
    110290, 156492, 156498, 156522, 115532, 91141, 78767, 156533, 138326, 132194, 102575, 114983,
    67509, 77117, 77907, 32140, 67586, 25058, 154093, 156554, 87163, 132315, 156572, 144966,
    57212, 76739, 77024, 13306, 132404, 31960, 104030, 145901, 2850, 78381, 54153, 145998, 114589,
    132448, 148081, 53191, 154372, 156586, 143248, 156605, 152254, 132503, 32488, 123063, 123083,
    82684, 13795, 156611, 156625, 123110, 123130, 67254, 156647, 84342, 78668, 123243, 123258,
    122756, 43686, 156665, 154408, 53515, 81567, 29338, 40548, 154427, 131884, 67566, 156673,
    156689, 156714, 32633, 68954, 156724, 156742, 90478, 154483, 156753, 156782, 156787, 154501,
    156806, 139032, 139042, 156829, 156841, 156860, 156878, 69290, 154516, 156887, 156910]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [156918, 156942, 156952, 156966, 156986, 157001, 157016, 139355, 69553, 70134, 157035, 148912,
    157046, 157067, 157083, 70198, 154625, 16478, 157100, 116598, 90653, 154653, 157105, 149030,
    157121, 149345, 87916, 157150, 157155, 157171, 90716, 157197, 139860, 70548, 157200, 84599,
    79099, 139880, 36679, 157229, 157247, 32813, 157250, 157271, 90725, 139959, 157291, 149493,
    157298, 134340, 157317, 149552, 59205, 157340, 123388, 59234, 134360, 152292, 79229, 17279,
    157345, 157365, 128721, 134389, 157388, 137030, 84673, 152360, 17468, 71137, 59576, 132716,
    136806, 157397, 146158, 157421, 157427, 157451, 146177, 84722, 132744, 123653, 123665, 157461,
    59752, 71483, 157482, 157496, 144616, 149768, 157504, 149776, 157528, 123787, 157544, 157560,
    157581, 157591, 157604, 157624, 71690, 157636, 157658, 135508, 157671, 157683, 157703, 123994,
    135533, 134713, 157722, 157737, 149878, 149898, 157750, 157775, 71839, 135557, 157787, 124050,
    140511, 157799, 124071, 71938, 157810, 157824, 132819, 157845, 152392, 140649, 157862, 157882,
    157895, 157911, 132879, 157932, 157947, 140686, 157963, 124256, 124293, 157977, 157996, 72339,
    158012, 158028, 158047, 86167, 133904, 124336, 158063, 158074, 158091, 46001, 158103, 140796,
    132964, 79415, 81844, 158123, 79454, 158141, 32960, 158149, 124536, 124556, 135627, 124667,
    158169, 35125, 154853, 158186, 136340, 136817, 158193, 152456, 158217, 158237, 136840, 18624,
    124835, 152835, 158246, 158261, 150515, 158277, 158298, 124902, 158307, 60605, 158330, 158349,
    158357, 18872, 158379, 72868, 60936, 146635, 125066, 72896, 158389, 72937, 73026, 158401,
    158426, 158433, 61359, 141220, 158448, 133025, 158478, 158484, 158498, 158526, 158542, 158548,
    125298, 125312, 158572, 158576, 19378, 19393, 158594, 125405, 158623, 158635, 146318, 158655,
    81966, 150860, 158665, 158680, 79794, 150935, 134505, 158701, 125796, 158710, 158734, 125809,
    158740, 47074, 20008, 151006, 133172, 158752, 134781, 152689, 97256, 158778, 125993, 79904,
    158792, 158801, 158828, 33267, 27048, 134799, 151075, 126057, 126077, 158840, 27070, 128988]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [44, 22274, 27432, 40266, 27449, 75480, 127023, 63109, 158856, 126990, 129951, 136149, 127070,
    119854, 30985, 129877, 158864, 158895, 31056, 89202, 75666, 127108, 22992, 119889, 75522,
    85299, 131696, 119971, 129927, 158907, 27611, 90949, 158912, 63499, 158939, 158950, 120149,
    155208, 158972, 89262, 86013, 28338, 120128, 136888, 75927, 120007, 63734, 158989, 41095,
    64051, 85528, 136972, 83579, 85536, 34307, 35356, 136207, 63785, 85906, 31491, 136164, 127429,
    134942, 127705, 120186, 76202, 134580, 76776, 2148, 23276, 120277, 64112, 120214, 31367,
    159002, 31349, 83167, 119954, 120637, 51062, 55320, 28710, 80495, 136674, 53995, 91670, 23818,
    159017, 55786, 100947, 845, 120475, 159030, 134633, 155252, 88874, 120605, 120414, 129471,
    64320, 131787, 159049, 159061, 76869, 159075, 159101, 120746, 50462, 39266, 48429, 159110,
    56488, 105965, 159135, 67037, 120732, 10547, 76210, 10197, 63956, 1167, 120557, 77203, 117892,
    159136, 155219, 104599, 11534, 12069, 159153, 159183, 118032, 12148, 159187, 78072, 120895,
    56749, 159211, 98572, 54091, 57750, 121321, 134660, 77503, 34987, 159223, 58747, 66750,
    130539, 135221, 136746, 159232, 15436, 138636, 159250, 78412, 136273, 129678, 159279, 111308,
    130106, 14861, 133816, 68341, 90388, 133833, 53006, 159284, 77061, 159307, 132609, 159312,
    38560, 159333, 155277, 55758, 56173, 127464, 76128, 85579, 159355, 109896, 159368, 159377,
    159392, 34382, 121923, 128007, 120896, 133640, 121006, 103562, 77402, 159413, 25421, 77472,
    128191, 122054, 136263, 159432, 127864, 147846, 14346, 159453, 159466, 159476, 138117, 159493,
    122233, 66885, 13483, 90225, 159517, 135044, 121671, 58939, 159527, 159540, 159564, 138918,
    159569, 68712, 39561, 159599, 24673, 123034, 121796, 133769, 122460, 159607, 122465, 136295,
    66225, 32056, 32569, 159627, 128618, 132176, 135353, 159647, 136784, 77099, 136664, 4781,
    25957, 24202, 24252, 159661, 159669, 159686, 159707, 159716, 159732, 159750, 159763, 159777,
    159807, 159812, 159824, 69309, 15690, 159840, 159862, 159887, 159898, 159911, 159922, 159944,
    139581, 159956, 159975, 16368, 84548, 159984, 160013, 103080, 160019, 160044, 160050, 160077,
    160080, 160106, 160116, 129738, 160132, 160154, 135410, 128689, 160170, 160187, 86725, 6283,
    160204, 129804, 124010, 160221, 160226, 71809, 135576, 135592, 145775, 160247, 160256, 124373,
    60153, 79433, 72584, 60337, 124652, 135645, 124709, 160273, 135705, 135721, 124852, 136397,
    160296, 125165, 160305, 160327, 160344, 160364, 160374, 150708, 160396, 134037, 135771,
    152606, 91322, 130176, 135795, 125520, 133187, 160415, 125969, 134567, 160418, 160436]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [22340, 40278, 40799, 90907, 31000, 90919, 9409, 75850, 22451, 33522, 127028, 22643, 54565,
    160456, 127190, 160465, 127241, 76317, 55200, 119862, 127301, 87365, 37663, 38761, 23461,
    10898, 23211, 22950, 160485, 120270, 160497, 160522, 93606, 99639, 38297, 41106, 23660, 76799,
    56677, 160535, 35337, 160554, 41494, 154163, 53078, 160571, 56719, 12187, 77321, 121364,
    92786, 121767, 135369, 129408, 160579, 127549, 89324, 76605, 127395, 56156, 127422, 23670,
    89536, 76420, 10061, 28757, 76466, 86717, 160597, 24308, 160611, 2242, 41505, 160625, 24352,
    77376, 102695, 128192, 15224, 13219, 153611, 122945, 160648, 14517, 103616, 135302, 137022,
    160660, 160685, 127935, 122835, 82711, 160692, 160710, 160722, 160737, 160765, 160768, 160784,
    160803, 160826, 139630, 160832, 32778, 160857, 160866, 123925, 123936, 124396, 125143, 125495,
    160881]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [22340, 54839, 27546, 90907, 22393, 31000, 80235, 90919, 9409, 40278, 22451, 127028, 35305,
    54565, 127190, 119862, 89268, 160465, 10675, 37663, 127301, 160900, 9975, 120119, 24302,
    10898, 11069, 93606, 99639, 38761, 112305, 75704, 38297, 1107, 41106, 23660, 103985, 10061,
    28757, 120270, 53078, 56719, 131811, 77321, 28953, 121364, 94147, 43858, 121767, 43778,
    105846, 135369, 129409, 160912, 76605, 127395, 160928, 55836, 83561, 86717, 24308, 160952,
    160611, 24330, 41505, 24352, 90000, 103535, 102950, 128192, 15224, 13219, 128277, 14517,
    148260, 67804, 132443, 121739, 135302, 160660, 160685, 122835, 145586, 160692, 133841, 160972,
    160765, 160768, 160990, 69531, 160995, 161020, 160826, 32778, 149421, 29503, 123849, 123925,
    123936, 124396, 161031, 125143, 126005]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [75436, 22342, 34193, 22393, 54839, 27546, 90907, 9271, 90917, 80235, 153137, 80340, 22545,
    75740, 35305, 34166, 9941, 75850, 10675, 54881, 89268, 119862, 86774, 10898, 64416, 33570,
    27576, 63229, 37663, 38297, 161052, 52936, 85834, 89324, 103985, 24302, 112305, 76466, 91799,
    147048, 93606, 99639, 41106, 55647, 161059, 146602, 28953, 137022, 68327, 160579, 160912,
    77181, 160928, 89537, 76035, 76420, 55693, 64043, 24308, 161085, 2242, 154216, 41505, 53078,
    56719, 161093, 56307, 131811, 77376, 81382, 94147, 92932, 153611, 147389, 58182, 148260,
    84298, 49729, 148181, 160660, 68441, 77839, 118447, 145586, 160972, 161113, 94344, 160991,
    160807, 161020, 161128, 161151, 149318, 161164, 161169, 70531, 70610, 154761, 60456, 161188,
    161202, 8515, 79871, 97273, 61793]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [54839, 34193, 90907, 40278, 90917, 9271, 153137, 75850, 33522, 80340, 22545, 127028, 22451,
    9941, 54896, 40929, 35305, 86774, 10675, 160456, 89268, 127301, 573, 55200, 161227, 28783,
    161052, 76434, 63989, 161241, 99639, 51073, 82342, 11069, 112305, 76470, 93606, 75704, 160928,
    103985, 76239, 80786, 76420, 55836, 160522, 76486, 147048, 161059, 53078, 3435, 66645, 94147,
    121767, 106475, 106537, 137022, 68327, 160972, 129408, 160583, 160485, 77181, 89324, 76605,
    38916, 87365, 127422, 89536, 56677, 161257, 160554, 161271, 2242, 154216, 41494, 161281,
    56307, 77376, 128192, 81369, 135158, 161298, 153611, 128277, 160648, 103616, 135302, 161319,
    84298, 49729, 66989, 42768, 148181, 160660, 68441, 161337, 118447, 82711, 4790, 160710,
    161113, 160768, 94344, 160784, 161355, 161364, 160803, 161379, 161020, 160826, 160832, 161128,
    161151, 161406, 161410, 161164, 70531, 70608, 161425, 161455, 70831, 161459, 123925, 128876,
    161477, 161492, 161511, 124396, 153512, 60456, 161521, 8515, 97273, 61793]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [30930, 75436, 27432, 22274, 27449, 22393, 22342, 75480, 27546, 35305, 30954, 98384, 80235,
    85299, 161548, 158891, 75740, 89202, 119854, 48213, 63229, 52936, 119916, 131696, 37663,
    119971, 85834, 89268, 50784, 9929, 27809, 29928, 90949, 291, 86013, 75708, 34279, 151951,
    131647, 55071, 63734, 34247, 76776, 85536, 83167, 10675, 24302, 38297, 41106, 23276, 112305,
    10898, 134091, 120356, 23419, 37978, 131358, 86875, 161554, 34481, 76071, 120186, 27611,
    145366, 76014, 120732, 35610, 89437, 120338, 40341, 85530, 37899, 89537, 64320, 129409, 88874,
    77181, 91016, 103985, 23818, 120575, 55836, 31339, 146602, 28953, 137549, 132266, 160912,
    120577, 100947, 51062, 63956, 1612, 127576, 146876, 24308, 89926, 24330, 11526, 2305, 12148,
    131811, 120680, 90059, 130434, 147179, 161572, 121604, 102950, 52998, 77061, 123325, 103020,
    38560, 89521, 27876, 56173, 23613, 89408, 85579, 109896, 89604, 159051, 65100, 33898, 161590,
    154216, 137999, 159101, 81150, 80857, 56719, 161604, 120746, 120896, 161620, 121006, 40441,
    161644, 161650, 80963, 161672, 122078, 94147, 147838, 147846, 67675, 138123, 155114, 122212,
    161687, 78353, 161698, 13483, 132428, 121671, 54181, 121767, 161714, 13882, 134675, 132564,
    13956, 67403, 29390, 132623, 122835, 145586, 105846, 80548, 40409, 76833, 89591, 32217,
    104599, 147011, 161739, 90000, 120895, 121923, 154271, 56327, 131753, 145541, 39201, 121398,
    133718, 2086, 152773, 128191, 115049, 132013, 159466, 130539, 122959, 14517, 136746, 148260,
    36037, 34588, 58371, 161747, 67804, 101769, 122997, 89794, 58931, 138636, 43858, 161762,
    161781, 39561, 159279, 25758, 123034, 121783, 84298, 122462, 49729, 161801, 147673, 66225,
    161811, 161836, 89833, 123158, 85969, 77726, 122688, 93339, 147733, 42954, 66372, 77767,
    24902, 35055, 32088, 14992, 160660, 32569, 90380, 161852, 148230, 132165, 103002, 132190,
    118447, 77099, 25957, 121917, 24227, 14143, 14151, 77144, 154437, 159750, 161871, 161873,
    148398, 159777, 161895, 159862, 161908, 161920, 161944, 161962, 161980, 161989, 160990, 32679,
    69531, 161364, 160995, 161020, 162010, 148953, 84541, 16483, 162017, 162047, 161169, 154692,
    160019, 116880, 162063, 162071, 149453, 162086, 162111, 59180, 162115, 152307, 160170, 26294,
    44822, 123504, 162140, 162157, 162165, 26543, 162186, 162202, 134737, 162214, 150098, 95683,
    45993, 132930, 124375, 26641, 7671, 79433, 161031, 162232, 135645, 152824, 60456, 150414,
    46349, 81917, 125165, 160327, 162248, 160364, 125289, 150708, 162266, 152606, 162282, 134452,
    125534, 162302, 125648, 162313, 150950, 125758, 141564, 162332, 79871, 133187, 134567, 160418,
    126005]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [38259, 40266, 34166, 129951, 40294, 127070, 90917, 54565, 9260, 22992, 9409, 126990, 129877,
    127023, 75522, 48180, 129927, 89262, 120037, 31257, 120270, 120168, 41095, 9975, 162350,
    134580, 91670, 127429, 120214, 30985, 31000, 119954, 63393, 136164, 120119, 86717, 33563,
    48161, 9457, 120435, 38761, 120557, 29972, 120229, 133640, 121041, 134633, 121628, 133833,
    22733, 120637, 10197, 38508, 127705, 31452, 120475, 131785, 133701, 34382, 93606, 128007,
    134660, 77472, 105965, 13219, 159527, 67037, 132146, 133816, 68325, 159307, 135353, 43778,
    160132, 132661, 29503, 162357, 124396, 132982, 124430, 124632, 60337, 140857, 125445, 91322,
    125508, 162370, 19882, 133120, 125969]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [38259, 35267, 9113, 29849, 40294, 34184, 9260, 22992, 9409, 63349, 126990, 9354, 48180, 9241,
    34216, 9975, 85846, 151920, 31257, 120037, 120168, 31000, 120270, 120214, 131610, 119984,
    33563, 48161, 9476, 162350, 91799, 38455, 31029, 119954, 9457, 120435, 38508, 64251, 86717,
    120862, 29972, 162391, 64925, 147244, 83490, 121041, 13234, 133833, 22733, 54624, 76798,
    134942, 86845, 31452, 131785, 120229, 82181, 128007, 162412, 25159, 65777, 11198, 121419,
    83819, 138391, 122081, 121628, 13219, 32306, 105308, 81427, 138612, 162427, 67027, 14929,
    39694, 84001, 159307, 34429, 85996, 100004, 162434, 140059, 135395, 132661, 140615, 124200,
    162357, 152412, 84834, 72424, 146614, 162457, 132982, 125353, 125445, 152643, 125508, 162477,
    141521, 97273, 33171]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [38259, 44, 35267, 40266, 9113, 103801, 63131, 54812, 27594, 90917, 40294, 34166, 75666, 82155,
    129927, 120168, 34331, 153137, 9975, 48161, 91544, 91799, 27576, 85846, 28429, 64251, 86717,
    38455, 34834, 98585, 80786, 64925, 65325, 93606, 147244, 83490, 146989, 57821, 155252, 80402,
    31297, 51127, 55647, 91051, 146759, 25159, 43164, 83703, 147806, 78275, 115105, 32306, 128452,
    114639, 148067, 147392, 67037, 90388, 59139, 135395, 84834, 7343, 84905, 152496, 82982,
    162495, 91322, 162511, 90895, 151070]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [44, 40266, 54812, 27594, 34193, 136149, 126990, 83524, 63109, 34166, 127023, 129951, 22992,
    153137, 75666, 91530, 90917, 129927, 158907, 30985, 129877, 127070, 63493, 89262, 127705,
    64416, 33570, 75850, 63515, 91544, 155208, 136164, 91799, 31029, 31045, 134580, 11071, 27576,
    158912, 120637, 91670, 120214, 134633, 54881, 76202, 159333, 10197, 134942, 845, 65053,
    137620, 155219, 147048, 161059, 159183, 93606, 57750, 162520, 146989, 121041, 77503, 115105,
    159284, 35352, 155252, 120605, 10249, 55647, 76035, 80786, 64043, 10061, 83579, 131787, 77203,
    104788, 159392, 65143, 128007, 25159, 162538, 43164, 134660, 50664, 66621, 127864, 159135,
    147389, 58182, 147916, 40519, 159232, 159527, 148067, 136273, 129678, 133769, 4070, 67037,
    148181, 92490, 133816, 90355, 162548, 68327, 90388, 162566, 133833, 135353, 159647, 136784,
    4781, 159716, 94319, 162576, 94344, 148499, 161128, 161151, 84548, 149318, 70531, 103080,
    70610, 162607, 162614, 154761, 59863, 72424, 162495, 162627, 91322, 61628, 97273, 160415,
    125969]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [44, 75436, 54791, 50678, 27432, 40266, 90917, 22342, 54812, 34166, 54839, 63109, 27594, 9182,
    34201, 83524, 40323, 35305, 80340, 80278, 80235, 85299, 75522, 31029, 27576, 153137, 75740,
    158878, 129877, 27619, 54881, 161548, 75850, 89202, 63493, 75666, 89268, 31045, 33570, 63515,
    89262, 63229, 131696, 9907, 155208, 9928, 90949, 119862, 52936, 63388, 85834, 104554, 83167,
    91544, 63734, 64067, 35352, 76466, 91799, 34331, 76776, 10675, 83579, 76202, 55836, 89437,
    112305, 85536, 40341, 75904, 85528, 83296, 160928, 91051, 80786, 76404, 131787, 50370, 119975,
    155252, 89913, 89537, 55799, 63929, 64207, 89710, 64578, 89942, 159030, 89617, 57773, 57821,
    162647, 56931, 147846, 90338, 77061, 160912, 77181, 89521, 38916, 55647, 76035, 76422, 76434,
    89577, 23613, 76128, 77203, 85579, 104788, 159355, 65053, 65063, 76869, 137620, 64856, 65106,
    155219, 154216, 77990, 78001, 81150, 65750, 64925, 65325, 12148, 56327, 25159, 162658, 57746,
    43164, 146602, 90059, 28953, 162685, 50664, 77503, 147517, 147806, 159223, 66645, 67675,
    78275, 92319, 67697, 90174, 159466, 68327, 145586, 38581, 155277, 76210, 56173, 63832, 55899,
    64043, 162692, 64796, 89926, 89604, 89731, 159392, 137976, 65143, 89973, 147011, 28869,
    154271, 56307, 131811, 162717, 56338, 154282, 120688, 162722, 85950, 162741, 133718, 2086,
    102695, 162766, 66621, 80963, 89667, 58747, 81382, 66699, 25627, 58182, 147916, 51953, 81427,
    34588, 90220, 90225, 89794, 128452, 29152, 84266, 84280, 102260, 68619, 43563, 159279, 111308,
    84298, 4070, 154384, 67037, 147673, 68165, 153202, 92490, 32088, 162548, 160660, 32569, 90380,
    90388, 68892, 118447, 77099, 77861, 103641, 162773, 90455, 162792, 94344, 162814, 162816,
    69237, 78880, 69266, 5015, 94502, 159956, 162835, 148951, 161128, 162856, 161151, 84541,
    84548, 149318, 162869, 162893, 154692, 154726, 162910, 70610, 91284, 162915, 154736, 70719,
    81780, 70769, 162115, 162614, 154761, 86120, 162928, 162952, 71466, 162968, 162976, 163003,
    155424, 145774, 163008, 84905, 85790, 7671, 163024, 152496, 82982, 150414, 150678, 155132,
    155028, 163053, 161202, 152606, 91322, 8705, 79871, 61628, 61787, 90895]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [27449, 90907, 30930, 129951, 136149, 126990, 75480, 22648, 158939, 22393, 28338, 9271, 158912,
    23037, 119854, 129927, 136164, 136888, 163070, 134580, 89324, 163086, 34279, 55076, 55020,
    127705, 38776, 100947, 23276, 64320, 120214, 146876, 159051, 146985, 67687, 163093, 137022,
    136674, 159333, 120605, 51127, 35610, 51062, 63956, 161554, 155071, 56719, 163112, 159211,
    163121, 85413, 121006, 163145, 13483, 121671, 58939, 159527, 122462, 52998, 159284, 135353,
    159647, 24227, 159750, 68981, 159777, 148499, 163167, 163183, 5537, 161164, 163198, 135645,
    19321]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [63131, 30930, 30954, 75480, 163205, 75503, 82155, 9271, 22393, 63481, 163226, 34247, 34834,
    131647, 28429, 34279, 41106, 146759, 38455, 163240, 76101, 100947, 64768, 159051, 83490,
    146989, 121671, 80402, 51127, 101113, 35610, 63952, 143116, 23276, 89298, 155071, 24308,
    77958, 65308, 56719, 89775, 85413, 146963, 152773, 147838, 153778, 155114, 58939, 121725,
    122462, 13956, 68407, 135353, 66440, 67537, 14143, 148499, 71046, 71671, 149855, 124493,
    135645, 79544, 163248, 163277, 19321, 162511]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [63131, 63102, 30930, 90907, 158939, 83191, 34247, 9271, 28338, 63481, 163226, 89232, 163293,
    158912, 89324, 63201, 34834, 38776, 103495, 28462, 89295, 76481, 163307, 163240, 159333,
    76337, 64251, 64088, 64532, 64261, 64768, 77958, 163327, 9378, 31086, 22789, 75927, 76101,
    76604, 51127, 63952, 55984, 55693, 143116, 89298, 155071, 64842, 137947, 89775, 92123, 85413,
    146963, 77329, 154120, 42165, 56416, 67646, 67687, 153778, 163341, 163093, 67957, 159527,
    68751, 68367, 68407, 159284, 66440, 67541, 148499, 163183, 161164, 71046, 59403, 17605,
    154786, 71671, 72509, 72526, 61164, 163350, 163277, 162511, 163373]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [9063]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [44, 75436, 50678, 40266, 90917, 127023, 75478, 63109, 90907, 54839, 27546, 127042, 27594,
    126990, 34193, 136149, 126995, 9182, 129951, 119854, 35305, 158895, 80340, 129877, 31029,
    27619, 33570, 27576, 153137, 75740, 75850, 22992, 54881, 158864, 9271, 163389, 85299, 89268,
    89202, 75666, 86774, 163392, 129927, 163070, 158939, 90949, 63515, 75927, 89262, 28338, 9941,
    136888, 85528, 573, 9907, 155208, 99639, 55200, 119879, 52936, 158912, 35356, 136164, 64067,
    75704, 119975, 76202, 23037, 120024, 10675, 83579, 85536, 76466, 55076, 76776, 160928, 91840,
    104554, 91799, 120214, 161052, 76434, 55836, 91735, 112305, 134580, 136207, 136674, 53995,
    56236, 55786, 89537, 63785, 76239, 163086, 127705, 41407, 163419, 159030, 138002, 161241,
    159333, 136972, 55941, 51127, 55647, 64205, 23407, 64745, 161554, 163431, 64320, 131787,
    11534, 163441, 56749, 162524, 159110, 163456, 77061, 160579, 89324, 89521, 38916, 76210,
    55758, 100947, 63929, 76420, 55693, 55648, 127464, 76655, 77203, 85579, 65063, 159051, 76869,
    155219, 154216, 137980, 104599, 161059, 117933, 90977, 78127, 57750, 146602, 28953, 3435,
    163482, 77376, 50664, 39245, 103562, 163498, 162647, 77503, 159223, 58747, 66645, 67687,
    67697, 163513, 163533, 133769, 84298, 4070, 137022, 68327, 77783, 90388, 52998, 159284,
    160972, 80495, 77181, 120605, 155277, 76035, 63956, 76337, 80786, 56173, 103937, 63812, 76128,
    64043, 160554, 89604, 64856, 159368, 159392, 81150, 161093, 159211, 56307, 120896, 56338,
    121006, 48429, 162741, 133718, 147305, 77402, 163540, 56488, 56987, 25310, 102695, 81369,
    163557, 163578, 161298, 153611, 159135, 163596, 159466, 163093, 147916, 159476, 40519, 163606,
    130539, 80730, 159232, 98948, 66885, 90220, 90225, 163626, 121671, 159527, 138636, 159564,
    163646, 114639, 58519, 102260, 43563, 136273, 129678, 159279, 30489, 111308, 67037, 138970,
    147672, 136307, 14861, 106537, 148181, 13752, 160660, 68849, 68441, 77839, 135353, 118447,
    145586, 159647, 77099, 77861, 163660, 24227, 163666, 68910, 159750, 68981, 163694, 161113,
    159777, 94344, 163710, 163713, 78894, 163167, 159898, 94502, 161355, 163737, 159956, 159975,
    161128, 161151, 163754, 5537, 84548, 161164, 163765, 160013, 154692, 163776, 70610, 163804,
    163814, 154736, 163838, 70769, 70831, 163843, 59863, 162968, 124493, 18404, 72526, 163863,
    163884, 163900, 136397, 163918, 153701, 163934, 161188, 163945, 163967, 161521, 152606, 91322,
    130176, 125520, 79871, 90895, 163981, 163989]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [27432, 27449, 33522, 160456, 127108, 34892, 54896, 158950, 30945, 143067, 30985, 127190, 55667,
    64051, 131697, 22730, 103495, 82342, 2148, 127070, 83167, 158972, 164014, 160522, 120637,
    134942, 120186, 161257, 164026, 50462, 39266, 164038, 164060, 119954, 27611, 76605, 55912,
    87365, 10197, 120414, 38721, 1167, 102543, 159061, 161281, 12069, 159153, 12148, 128191,
    89667, 122054, 135035, 14346, 164065, 160648, 99690, 4537, 159607, 66225, 42768, 159307,
    164084, 160710, 164101, 5095, 164118, 164136, 161425, 128689, 59920, 164154, 135771, 34681,
    164173, 164186, 163373]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [27432, 22342, 54812, 83524, 27449, 80278, 119889, 83167, 55667, 119862, 89437, 63229, 131696,
    103495, 2148, 102543, 34166, 85834, 158972, 91544, 63734, 120637, 10197, 134942, 164199,
    120186, 161257, 12069, 56327, 39266, 147517, 164060, 120414, 23613, 23266, 159061, 89973,
    147011, 159101, 12148, 164221, 163112, 25159, 103842, 128191, 89667, 122054, 81382, 147846,
    115105, 90174, 58182, 13483, 92490, 32569, 90438, 164084, 121917, 159732, 164114, 149318,
    135645, 161202, 135771, 164165, 164186]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [9063]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [9063]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R00.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,-8,7) (1,0,1) R00.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,-8,5) (1,0,1) R00.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,-8,5) (1,0,1) R00.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,-8,7) (1,0,1) R00.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-4,3) (1,0,1) R00.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,-8,3) (1,0,1) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,-8,1) (1,0,1) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,-8,1) (1,0,1) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,-8,3) (1,0,1) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-4,1) (1,0,1) R00.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-8,3) (1,0,1) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-8,1) (1,0,1) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-8,1) (1,0,1) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-8,3) (1,0,1) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-4,1) (1,0,1) R00.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-8,7) (1,0,1) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-8,5) (1,0,1) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-8,5) (1,0,1) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-8,7) (1,0,1) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-4,3) (1,0,1) R00.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-2,1) (1,0,1) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,-8,-1) (1,0,1) R00.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,-8,-3) (1,0,1) R00.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,-8,-3) (1,0,1) R00.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,-8,-1) (1,0,1) R00.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-4,-1) (1,0,1) R00.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,-8,-5) (1,0,1) R00.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (0,1,3) (7,-8,-7) (1,0,1) R00.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,-8,-7) (1,0,1) R00.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (0,1,3) (5,-8,-5) (1,0,1) R00.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-4,-3) (1,0,1) R00.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-8,-5) (1,0,1) R00.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-8,-7) (1,0,1) R00.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-8,-7) (1,0,1) R00.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-8,-5) (1,0,1) R00.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-4,-3) (1,0,1) R00.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-8,-1) (1,0,1) R00.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,-8,-3) (1,0,1) R00.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-8,-3) (1,0,1) R00.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-8,-1) (1,0,1) R00.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-4,-1) (1,0,1) R00.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,-2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-8,-1) (1,0,1) R00.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-8,-3) (1,0,1) R00.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-8,-3) (1,0,1) R00.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-8,-1) (1,0,1) R00.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-4,-1) (1,0,1) R00.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-8,-5) (1,0,1) R00.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-8,-7) (1,0,1) R00.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-8,-7) (1,0,1) R00.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-8,-5) (1,0,1) R00.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-4,-3) (1,0,1) R00.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,-8,-5) (1,0,1) R00.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,-8,-7) (1,0,1) R00.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,-8,-7) (1,0,1) R00.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,-8,-5) (1,0,1) R00.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-4,-3) (1,0,1) R00.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,-8,-1) (1,0,1) R00.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,-8,-3) (1,0,1) R00.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,-8,-3) (1,0,1) R00.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,-8,-1) (1,0,1) R00.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-4,-1) (1,0,1) R00.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-8,7) (1,0,1) R00.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-8,5) (1,0,1) R00.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-8,5) (1,0,1) R00.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-8,7) (1,0,1) R00.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-4,3) (1,0,1) R00.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-8,3) (1,0,1) R00.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-8,1) (1,0,1) R00.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-8,1) (1,0,1) R00.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-8,3) (1,0,1) R00.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-4,1) (1,0,1) R00.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,-8,3) (1,0,1) R00.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,-8,1) (1,0,1) R00.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,-8,1) (1,0,1) R00.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,-8,3) (1,0,1) R00.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-4,1) (1,0,1) R00.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,-8,7) (1,0,1) R00.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (0,1,3) (-5,-8,5) (1,0,1) R00.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,-8,5) (1,0,1) R00.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (0,1,3) (-7,-8,7) (1,0,1) R00.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,-4,3) (1,0,1) R00.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,-2,1) (1,0,1) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (0,1,3) (0,-1,0) (1,0,1) R00.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (0,1,3) (0,-1,0) (1,0,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo6.R00.NegY
