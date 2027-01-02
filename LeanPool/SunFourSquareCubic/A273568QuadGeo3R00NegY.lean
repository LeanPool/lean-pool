/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R00Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R00.NegY
/-- Packed bitset 0 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask0 : Nat := sunMask% [
  "999df91911f13911f1bb33ff9b51f11f13f13bf1f93b33f3393ff1fffffffb11f1ffffff3f33ff5931ff19",
  "19f11f11f11911f15f55f5fddfff99bfff191fbfff7fffb9bfbf1b1fff99ffbf7f7fff193g10/91fffffff",
  "ffbf9fbf593fbf191fbf1f1fff1d1fbf5d5g10/b37b3191191bb33bfb911911b11f1ffffff3b33fb197191",
  "fffffff91199ffffff1f11bf5931d319f1911ff1f1ffffff5d75ddfbbfbb5f5ff5d91fb1fb3fbfdd1fb57f",
  "3ff35fffff7b3fb3593fb3fffffff93fbfffffffdfbfbf7f3ff3591fb15f1ff1591fb15d7ff5f9fd9f5911",
  "f37911f3fbbbbff911b35bf1f3ffffff7bb7b3597193fffffff9f5d3ffffffdf99bf7b33b3591d9fff11f3",
  "591193ffffff9b9f991b1f913b3fb3ffffff9b1f911f9ff11fff993b3fb31b3f91fffffffb9f99ffffff9f",
  "3fbf5b3f931b1f9f1f1ff19b9f995f7fd5999d9f19319f19f19ffb33bfffffff9f99ff5ff5df3b37bg15/1",
  "19fffffff1f11fff9ff9f9999bf1f11ffffffff7f77ffffffff3951913951d3bb73bff951913b51ff3ff19",
  "b7bf3b3397191fffffff9519fffffff7f51fff9f19g13/39d1917d75d5g12/99f9d9ff77ff9999d93f3ff3",
  "1ff1dd3b33f31f3fd1fffffff91fd1ffffff1f91ffffffff1915d11f11f31911d15f55d599fd991d919119",
  "fb99bbb3bf9991911b93f119f199fbb7f3f9b191fffffff9f191ffffff1f91bf5fb193199191ff91f51999",
  "91fdd5d5fffffffbffbbbbbbbfbb37bfbb33bb3f33f33bf3bb3b33b33b33f3fffffffbf7b3ffffff3f73bf",
  "fb33b73bf3b33f33fb3b33bfffffffbbbffbfbf3f73bf3ffbbf3ffbb33ff3f3bf37bf3fb3f33f3g13/b3bf",
  "3ffffff3f3fffffffff3b33f3bfb3f33b33f3fffffffbbffb7b33ff7b33fffb73fffb3bfb7b33fb7bf3fb7",
  "f33fffb33fbffffffff33g10/bbff7f77ff7b33fb7f33fb7fb7fb7f77ff999d9fffffff19f59fbb33ff991",
  "f9f1b11ff19f19f3b33bf19319ffffffffb319fffffff5f5fff7ff7ff59939fbfbbff999d9f5d55dg13/3b",
  "33f3bbbbffbfb3fb3b33f33bf3fbfb33f33b33f3fffffffb33f3g13/bbbffffffff3f33f73b33f37f77fff",
  "fffff1d5199195191bb73bf9f51951b51f11df199bbf3b33b73f3fffffffb73b7ffffff9fdfbf5b7f93995",
  "f911ff3f7195191ffffff999ff9ffffff3b33bbbb33bf9b13bd1bf3ff39f3f93b37bb1933bffffffff913b",
  "bffffffff13bf5f33bf1993ff5f57ff1f1bbbfdf7fdfffdfd5f55f5df55f5g12/5f55f55ffffdff77f75f7",
  "7f5g18/dfddff5f75ffffffffdf55f57f77f75f55f599ff9b19f1d319f193bbf3bf99f1bfffffff19f1df3",
  "bf3b319f1fbfffffff9f193ffffff3ff3fff9f1d319f1931ff5f319f1b3fdffd7f99f9b791f91791f99fff",
  "ffff91f917ffff179ff997b3fb3793f91fffffff91f91ffffff7f1fbf793fb37f1f917f1ff1791f997d5fd",
  "5ffffff3915951f1191ff33bf9911917b91fb5df7df3b73b75f3191fffffff91191ffffff1f15bf59b1931",
  "913951f11f11911935d55d5ddddff1b19f11d19f1ffffff9919ff3f99f119f9fd3b3bf319b9f1fffffff91",
  "9f1ffffff9f99ff5df9ff1919f91f1ff11919f95d5fff999d9f19b19f1991dfbf33ffd913971b13f77df5d",
  "f3b33b7g24/1f15bg13/1f15f73b33f75d55d7g12/1d11d1ff33ff9d11df3f91f35ff9d93f73f3g13/d99d",
  "fffffff1f11ff5f31ff1d11d13f33ff1d11d1ffffffdbfd99fb11915b1191fb3fbfdb51915b91f15bf19f7",
  "b33b35bf199g24/7b33b35f11937f33ff5b1191df5fd5f99d99399fb1b91191bb3fbfb915997b11f13ff39",
  "9bb33f33931b1fffffff91191ffffff3f11bf793ff3391191bf11f13911f17d57d5g114/3b139f39f39ffb",
  "33bfb9119f7b15ff39f19f3b33bfff31g10/33bfffffff3ff1bff9399fffffff3f11ff7d75ff7f75dfffff",
  "ff19f99119fdd3ffffffddfdd53bfbf319f9993bfbb319ff91fffffffbfbb3ffffff1ff9bf59f99319f991",
  "1ff9f3bbfbff7ffff7999df95d75d5191191bb33bff911913b11f119f1993b33b31931b1fffffff911d1ff",
  "ffff1f11bf5d75d71911919f15f1991191ffffff"]

/-- Packed bitset 1 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask1 : Nat := sunMask% [
  "999df91911f13911f1bb33ff9b11f11f13f13bf1f93b33f3393ff1fffffffb11f1ffffff3f33ff5931ff19",
  "11f11f11f11911f15f55f5fddfff99bfbf191fbfff7fffb9bfbf1b1fff99ffbf7f7fff193fbffffffff91f",
  "ffffffffbf9fbf593fbf191fbf1f1fff191fbf5d5g10/b33b3191191bb33bfb911911b11f1ffffff3b33b3",
  "193191fffffff91191ffffff1f11bf59319319f1911ff1f1ffffff5d75d5fbbfbb5f5ff5591fb1fb3fbfd9",
  "1fb17f3ff35fffff7b3fb3593fb3fffffff93fbfffffffdfbfbf7b3ff3591fb15f1ff1591fb15d7ff5f9fd",
  "9f5911f37911f3fbbbbff911b35bf1f3ffffff7b33b3593193fffffff9f193ffffffdf99bf7b33b359119f",
  "ff11f3591193ffffff9b9f991b1f913b3fb3ffffff9b1f911f1ff11fff993b3fb31b3f91fffffffb9f99ff",
  "ffff1f3fbf5b3f931b1f9f1f1ff19b9f995f7fd5999d9f19319f19f19ffb33bfffffff9f99ff5ff5df3b33",
  "bg14/b119fffffff1f11fff9ff9f9999bf1f11ffffffff7f77ffffffff395191395193bb73bff951913b51",
  "ff3ff19b3b73b3397191fffffff9519fffffff3f51bff9719g13/3951917d75d5g12/99f9d9ff77ff9999d",
  "93b3ff31ff1d93b33f31f3fd1fffffff91fd1ffffff1f11ffffffff1911d11f11f31911d15f55d599fd991",
  "9919119f391bbb3bf9991911b93f119f199fbb3f3f9b191fffffff9f191ffffff1f91bf5fb193199191ff9",
  "1f5199191fdd5d5fffffffbffbbbbbbbbbb33bfbb33b33f33f33bf3bb3b33b33b33f3fffffffbf3b3fffff",
  "f3f33bffb33b33bf3b33f33f33b33bfffffffbbbffbfbf3f33bf3ffbbf3ffbb33ff3f33f33bf3fb3b33f3g",
  "13/b33f3ffffff3f3fffffffff3b33f33f33f33b33f3fffffffbbffb7b33ff7b33fffb33fffb33fb7b33fb",
  "7bf3fb7f33fbfb33fbfffffffb33g10/bbff7f77ff7b33fb7f33fb7f33fb7f77ff999d9fffffff19f19fbb",
  "33ff991f9f1b11ff19f19f3b33bf19319ffffffffb319fffffff5f57ff7ff7ff19139fbfbbff99999f5d55",
  "dg13/3b33f3bbbbffbb33f33b33f33bf3fbfb33f33b33f3fffffffb33f3g13/bbbfbffffff3f33f73b33f3",
  "7f77ffffffff195191195191bb73bf9f51911b51f119f1993bf3b33b73b3fffffffb73b3ffffff9fdfbf5b",
  "7f93195f911ff3f7195191ffffff999fb9ffffff3b33bbbb33bf9b13b91bf3ff39f3f93b33bb1933bfffff",
  "fff913bbffffffff13bf5f33bf1913ff5f57ff1f13bbfdf7fdfffdfd5f55f55f55f5g12/5f55f55ffffdff",
  "77f75f77f5g18/dfddff5f75ffffffff5f55f57f77f75f55f599ff9b19f19319f193bbf3bf99f1bfffffff",
  "19f19f3bf3b319f1f3fffffff9f193ffffff3ff3bff9f19319f1931ff1f319f1b3fdffd7f99f9b791f9179",
  "1f91fffffff91f917bfff179ff997b3fb3793f91fffffff91f91ffffff7f1fbf793fb37f1f917f1ff1791f",
  "917d5fd5ffffff3911911b1191ff33bf9911913b11f35df7df3b33b31f3191fffffff91191ffffff1f11bf",
  "5931931913911f11f11911935d55d5ddddff1b19f11919f1ffffff9919ff3f19f119f9f93b3bf31939f1ff",
  "fffff919f1ffffff9f99ff59f9ff1919f11f1ff11919f15d5fff999d9f19319f19119fbf33bf9913971b13",
  "f77df5df3b33b7g24/1f11bg13/1f11f73b33f75d55d7g12/1d11d1bf33ff9d11df3f11f31ff1d93f33f3g",
  "13/d99dfffffff1f11ff5f31ff1d11d13f33ff1d11d1ffffffdbfd99fb11915b1191fb3fbfdb11915b11f1",
  "5bf19f7b33b35bf191g24/7b33b35f11937f33ff5b11915f5fd5b99d99391fb1391191bb3fbfb911913b11",
  "f13ff3993b33f33931b1fffffff91191ffffff3f11bf793ff33911913f11f13911b17d57d5g114/3b139f3",
  "9f39ffb33bfb9119f3b11ff39f19f3b33bfff31g10/33bfffffff3ff1bf79319fffffff3f11ff7d75ff7f7",
  "5dfffffff19f99119f993ffffffddfdd53bfbf319f9993bfbb319ff91fffffffbfbb3ffffff1ff9bf59f99",
  "319f9911ff9f3bbfbbf7ffff7999df95d75d5191191bb33bff911913b11f119f1993b33b31931b1fffffff",
  "91191ffffff1f11bf5d75d71911911f11f1191191ffffff"]

/-- Packed bitset 2 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask2 : Nat := sunMask% [
  "g27/3f7fff7g53/bf7fffffffffbfffff7g118/7ff7g15/7dg33/dffdffffffdfdfffffffff5ff7d5g15/7",
  "g26/dg23/dg15/bfffffffdg15/bdffffffdg17/dfdbg17/bb7dg13/bfff5f77f7g18/dfffffff3bb7g15/",
  "397g12/9ffff5g12/9fffbf7ffff5g10/bf3fff97g10/bg19/5g21/d79fbg27/dfdg29/9bffffffff7f13f",
  "fffffffdf9bbg27/579dg15/3ffff5g15/bf73fdfffffffffbffffffff7f57fffff3g14/3fff9g31/dfffd",
  "f7ffff7g12/5fffd7g30/5fffd7g10/d7fffff7g132/bff3ff7ff7g10/bbbf3f33g12/bfffffff7f77ffff",
  "ffff7ff3bg10/7ffffffffbfbffffff7ffffffffbffffffff7ffff7g11/bg27/7g13/bg41/7g11/77g47/7",
  "ff7f77ffffffff7ff7ff7f77g224/7f77g17/7f7g18/7f77f7g26/7g45/bf3fbfffffbf7g17/9fbfbfffff",
  "ffff9fbg15/3fbg55/7f7g69/7f7fffffffffdff7dfffffffbfffbfbff3bg16/bbfbff3g12/bg16/3ffdff",
  "3f7ffffffbff3ffffffd7ffffff7f5f9g17/bf7g15/bf7fff9dg26/7fbf7f5f9dffffff7fffff7f7ffffff",
  "fff3f5fdfffffffff3fffffffff7fdg15/5ff7d5g20/17fffffff75f9fdfffffff1ff7d7ff57f7ffffff1f",
  "7bf5g12/bffbff7ffff7g14/bff7g18/dfbbg20/1ffbfdffffffbfffff3g13/3fffffffb77f7ff7g10/bg2",
  "5/7g23/3ffff77f7ff7g24/dff7df7fd7f7g36/df77ffffffff5ffff5ffffff7ff7f7g14/57f5ffffffff3",
  "fffdff7f7dfdffdffffffffbfff5ffffdg30/df17g14/df5ff7g11/dg16/dffffffdg17/dg11/dg22/ddg1",
  "6/dg133/bfffdf7f5g29/bg17/3g15/7fffffff7g131/bfbfffffff7f77f7fffffffffbff7f3fbg21/37ff",
  "ff77f7g12/dffff5ffffff"]

/-- Packed bitset 3 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask3 : Nat := sunMask% [
  "g27/bf7g57/bf7g15/7g138/dg55/5ff7d5g15/7g90/bfffffffdg17/dfdg18/bb7g14/bfff5ff7f7g26/3",
  "fb7g15/3d7g30/9g23/7fffd7g52/d7ffbg59/dg23/9fbg27/dfdg16/3g20/bff3fdg27/bg14/7fff9g247",
  "/bg23/3g39/bg21/bg15/bg25/bg83/7g60/7ffff77ffffffff7ff7ff7ff7g245/7f7g18/7ff7f7g26/7g5",
  "5/bg19/9fffbfffffffffdg17/3fbg127/7g11/dfffdg11/bffff3bg22/3g29/3ffdffff7fffffffff7fff",
  "fffd7ffffffffdfdg17/bg17/bf7fff9dg26/7fbfff5f9dffffff7fffff7g13/dfdg37/5fffd5g29/75fdf",
  "dfffffffdfffffffdff7ffffffdg17/bffbg25/7g42/5ffbfdg26/bfffffffbg163/7ffffdffffff7g19/d",
  "g11/7fffdff7f7g18/5ffffdg30/df57g14/dfdg243/bfffdg51/3g243/"]

/-- Packed bitset 4 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask4 : Nat := sunMask% [
  "g27/7g59/bg11/bg144/dg55/7ff7g17/7g26/dg63/bdffffffdg17/dfdg20/7g14/bfff5f77f7g26/3fb7",
  "g15/3bg18/dg12/dg27/97g52/d7ffbg59/dg23/dbbg27/dffdg15/7g20/bf73fdg27/bg14/3fff9g31/dg",
  "23/7g215/7g35/7g25/bg15/bffffffff7g16/bg144/7ffff77ffffffff7ff7ff7ff7g266/7f77g28/7g79",
  "/bg157/7f7fffffffffdg15/bg22/bbffff3g29/3ffdg14/7ffffffd7ffffffffdg39/7fff9dg26/7fffff",
  "5f9dg12/7f7g11/dg11/3g27/5fffd5g30/5fdfdfffffff9fffdfff5ff7ffffffdffffdg38/bff7g42/1ff",
  "bfdg26/bffffffff7g16/bg49/bffff7ff7ff7g27/7dg55/7ffff5ffffff7ff7f7g14/dffdffffffff3fff",
  "dff7f7g18/5ffffdg30/df57g14/df5ff7g28/dg59/dg17/dg205/7g139/bfbg22/bff7fbfbg28/7f7g24/"]

/-- Packed bitset 5 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask5 : Nat := sunMask% [
  "ffbffdg14/37fffffbf7ff37g10/b3fffffff5ffffffffb3f5g14/77ffffbbf5fffffffff3f7fffffdg128",
  "/77fffff7g14/7ff7g41/7f7g22/bg79/dfffbg25/dfdg18/bb7dg13/b7ff7ff3d7fffffffff7dg15/33f7",
  "g15/3d7g10/9d9g17/9fdf9f3fdfffffffff3fffbf5fffd7g26/7fb75f5fdg11/9fffffddffbg27/9fdfff",
  "ffffff7g19/1fbg19/df9fbg25/bfdb9g15/d3f73f53ffffffff7ff7ffbff7fdfffffffff3bg16/3bg17/9",
  "5ffffdg109/9fffffffff9fffffffbff7ffdff7d75ff7g17/7bg10/7f5g15/7ff5ff7d5g10/95ffffddg10",
  "/bfffffffbfbfbfbfbfbf3g11/3fbfbf3g15/bg15/7fbfffffbg19/bfbg15/bff3ffffb3ffffbbg10/bbg1",
  "6/bg23/77g40/77g10/77g11/7g34/77ff7f77g11/7ffffffffbfbfbg15/bfffbfbfbg15/b3bg15/37g17/",
  "7fffff3g12/bg27/bbffffb3ff7f77g10/b3ff7ff3f7ffffffff33f7g14/bg18/7f7g27/7fffff7f77f77g",
  "11/7g16/77f7g14/7ff7g24/bg19/3fbfff9fbf5g11/7fffff9fffbfffffffff7g19/bfdg53/7f77g47/7g",
  "32/dfffdfffffffbfffbfbff3bg19/9ff3g11/bf7g15/3f7dffff7fffffffff3ffffffdfffff9fffdf9g17",
  "/bf7g11/7fffbf7fff9dffffffffdf9dg14/7fbf7f5f9dg10/bdg14/dfdg15/dfff7g17/5fffd5g29/75f5",
  "fd5g14/dfdddfffff9fdg15/9f9fff7f9fffffffff7g10/7g47/dffffffdfbfff9fff9fffffffbfbfffdf9",
  "f9f9fdfffffffffbfffbg55/dfdg33/7fdg47/7fff5ffffdg10/ddg14/dg11/7fffdfd7f7dfdg12/7ff5ff",
  "ffdg26/77ff5f57g11/7ffdfdg228/bbfffffffff33bfbff3df7f57g17/bg11/7g16/3bg17/7ffffffdg21",
  "7/"]

/-- Packed bitset 6 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask6 : Nat := sunMask% [
  "ffbffdg15/7fffffff7g23/5ffffffffb7g22/bffdg147/7g20/7g149/dg51/b7g21/bg12/dg15/33f7g15",
  "/3f7g10/dfbg19/dg15/3fffbfffffdg27/7fff5fffdg11/9fffffffffbg39/7g19/9g21/dfbg30/bg19/7",
  "g12/7ff7fffff7fdfffffffff3bg16/3g18/95ffffdg109/dfffffffffdg17/dg71/dfffffdg27/bg15/3f",
  "ffbg17/bg15/7g27/bfbg41/bbg16/bg66/7g23/7g38/7f7g23/bg23/bg17/b3g16/37g17/7fffffbg64/b",
  "3fffff3f7ffffffff33g16/bg18/7f7g35/7g15/7g16/77g16/7g49/bfff9fbg13/7fffffffffbg136/7g3",
  "2/dfffdfffffffbg32/7g29/7g17/7ffffffdfffffdg47/ddffffffffdfddg14/7fffff7fddg132/9fdg17",
  "/dg15/7g75/bfffffffbfffffffbfbg13/bfffbg141/7ffffffffdg10/ddg14/dg17/dff7g15/7fffffffd",
  "g26/77ff5ff7g11/7ffdfdg229/bg69/7g25/dg217/"]

/-- Packed bitset 7 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask7 : Nat := sunMask% [
  "ffbffdg14/b7fffffbf7ff37g28/b3g16/77ffffbbg11/7f7fffffdg300/dg50/bb7g22/dg10/7dg15/3ff",
  "7g15/3d7g12/bg17/9fff9f3g11/bfffbf7fffdg27/7fff5fdg13/9fffffddffbg29/dfffffffff7g19/dg",
  "23/9g27/bg20/3f73ff3ffffffff7ff7ffbff7fdfffffffffbg17/3g18/97ffffdg227/bfffffffbfbfffb",
  "fbfff3g11/bfffbf7g15/bg15/7fffffffbg40/7fffff7g101/7g10/7g12/7g38/7f7g21/bfbg17/bfffbf",
  "bfbg15/bfbg15/3g37/bg33/bbg16/b3ff7ff7f7ffffffff33f7g14/bg18/7f7g33/7f7g15/7g16/77f7g1",
  "4/7ff7g44/bfbfffbfbf5g11/7fffffdfffbg31/dg53/7ff7g47/7g32/dfffdfffffffbfffbg25/9ff3g11",
  "/bf7g15/3f7dffff7fffffffff7ffffffdfffffffffdf9g17/bf7g11/7fffbfffff9dffffffffdf9dg14/7",
  "fff7f5f9dg10/bg121/9g23/7g11/7g58/dg16/bfffffffbfbfffffbfffbg15/bg91/7g49/7ffffffffdg1",
  "0/ddg14/dg15/dff7ffdfdg12/7ff5ffffdg26/77ff5fd7g11/7ffdfdg228/bbfffffffffb3bffff3ff7f5",
  "7g17/bg28/7g18/7g224/"]

/-- Packed bitset 8 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask8 : Nat := sunMask% [
  "fffffdg21/bf7fff7g29/3fdg21/bf7g322/bg25/dfdg18/bb7dg13/b7ff7ff7d7fffffffff7g16/3ff7g1",
  "5/3d7g12/9g17/9fffff7fdg15/7fffd7g30/5fdg19/dfffbg27/dfdfffffffff7g19/9g21/df9g29/df9g",
  "16/3ff7f5g15/bff7fdfffffffffbg17/3bg17/9fffffdg235/bfbfffbfffff7g13/bfbf3g15/bg23/bg19",
  "/bfbg15/bffffffff7g16/bg83/7g11/77g11/7g35/7ffff77g11/7g28/bg23/bg17/3g180/7f7g15/7g16",
  "/77g16/7ff7g44/7fffffffbf7g11/7fffffdfffbfffffffff7g19/bg55/7f7g81/dfffdfffffffbfffbg2",
  "5/9ff3g29/3ffdffff7fffffffff7ffffffdfffffffffdf9g17/bf7g11/7fffbfffff9dffffffffdfbdg14",
  "/7fbf7f5f9dg66/7ffff7g29/77ffff7g18/dfffff9g17/bfffff7g11/7g10/7g47/dg12/bg13/bfffffff",
  "bg109/7fdg51/5ffffdg10/ddg14/dg11/7fffdff7f7dfdg12/7ff5ffffdg26/77ff5f57g14/dfdg229/bg",
  "13/bfffdf7f5g47/7g243/"]

/-- Packed bitset 9 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask9 : Nat := sunMask% [
  "999ffdg13/b3fff9bfff7g12/3bbfff7d7ff5g11/5g12/5d7fff191ff79f9ffddb1ff5dfdffdffffff9g13",
  "/7fffbfffbg13/7fffff5f7g11/5g15/5fffbf1f9fbf1f9fff5f1fbfdfdg135/ddffbg13/7bffbf7g29/7f",
  "ffff59fffdg17/dffffffd9d9fffffffffbbbbffff3b7g12/7bb7bf5d75d7fffffffdf5d7g12/7b3ff77f9",
  "d9fffb1f7g13/b9ffd9fdfbg13/9bffb7g18/7fffd5g10/dg13/5f3f97g12/db9fdddfffdd9f9fff9g35/3",
  "fbg17/5g16/dffff9d9fff1f9g21/b9df9g14/9f1g14/7ff7fffd75ddfffffffd79g15/bf9bg13/7bd19df",
  "ffdddg20/77ff99f9dg13/3bbbff7f7fddfffffffd5fddg18/1b15dd1f95fffb91ddffddfdg118/bffffff",
  "fbfbfffbfffbg35/b7g14/3fb73fffb77fffffff3fffffffffbbbg15/bbf7fffbf7g16/b7g44/bff7ff7f3",
  "7g28/77g20/7ff7g40/77ffffffff7ff7ffffffffbfbg17/bfffbfffbg13/3fbfbg15/7fbg13/7fffff7ff",
  "fbfbfbg42/bg16/b3ff7f77f7ffffffff73f7g13/bbfffffffff7fb3f77f7ff7g27/7fffff7f7g15/7ff7f",
  "7ff7ffffffff77f7g23/77ff7f77f77ffffffffd9dg18/7ffdbf3bg13/3bf7bfddg28/5ffbbfffffff5fd7",
  "ffdfdbbg12/dffddg38/5f7ff5g24/5f77g10/d5f5ffffffffddffd9ffffddfddffffffffbffbg20/bf3ff",
  "5df5fffffffffdf3d7g13/9f1d75ffff7dff5f75ff5bfffffdff99ffff9df9g14/9ff9g13/7bbfbffd7fdd",
  "fffffffd5f9dg12/7b3fbf7f1ffdffffff7f5fdfffdfddg25/9ff97g12/7fffff5f7fd5g24/59ffd7991f9",
  "51f9ff5dfdfffffdfddfddfff9bf9g14/b9f9g14/7fffff5ffff5fffffffffbg14/5df9ff1f19fd1f9ff55",
  "b19fdffdfff9ddfff9dff9fffffffbfbfffddff97g12/7fffbg43/1f9fff7f3ff7dfdfdg21/33fffff3g14",
  "/7ff3g39/d13fd3ff3ff5f13fdg14/ddg10/7fffdff5f7g15/7ff5ff5fdg24/7f77f75f55f7g12/dfdffdf",
  "9ffffb9g10/bbffbff9fd9g20/dfdfffffffffdf99g14/9ffffb9f99fbff9fffbg127/b9ffffffffb33bfb",
  "bf19g21/75g11/3bg14/d7dg11/7ffff77fffffddfffffff99ff9g13/ddffdg13/bfffff5dffdg25/5dffd",
  "f1fffbf7ffffffbg118/"]

/-- Packed bitset 10 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask10 : Nat := sunMask% [
  "dffffdg18/dffff7g35/5g18/dffff7fffffdfffff7dg269/7g35/7ffffdg24/dfdbg17/bb7g14/b7ff5ff",
  "7d7fffffffff7dg15/3ff7fffffffff3g20/9g17/dfffbg19/7fffd5g52/df9fbg39/7g19/5g21/9f9g29/",
  "df9g16/3g23/7fdfffffffffbg17/bbg13/7ff79g241/bfbfffffffbg35/bg19/bfffbg19/bfbg15/bff7f",
  "ffff7g16/bg83/7g65/7fffffffff7g248/7fffff7f7g15/7g16/77f7g27/7f7g12/dg27/bg13/7fffffdg",
  "33/bg106/7g11/7g20/dfffdg11/bg25/5ff7g13/7g15/3ff5ffff7fff7ff7ff7ffffffdfffffffffdf9g1",
  "7/bg13/7fffbfffffddffffffffdfddg16/bf7f5ffdffffff7g59/5fffd5g29/79f9fdffffff5dfffffffd",
  "fdfffffff9g20/bg14/7g10/7g41/55ffbfdffffffdfffff9g11/bfbfffffffbg17/bg45/bfffffffffdfd",
  "g89/dffdffffff7g19/dg11/7fffdff7f7g15/7ff5ffffdg26/77ff5f57g14/dfdg229/9g17/dg51/7g243",
  "/"]

/-- Packed bitset 11 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask11 : Nat := sunMask% [
  "9ffffdg18/9g17/bg52/dffffffdffffdg300/dg29/dfdg19/bg15/bfffffffdg11/dg15/bg11/bg17/dff",
  "dbg17/9fffbg23/dg43/dfffdfffffddffbg59/dg23/9g27/bg46/dg46/9fffffdg227/bg53/bg15/bffff",
  "fffbg235/bfbg21/bfffbg15/bfbg45/bg59/bg35/bg11/bg151/bg19/dg64/dffdg44/dg38/dffdffffff",
  "ffdfffdfffffdfffdg37/dg35/dg21/dfffdfffffdf9g17/bg17/bfffffddffffffffdf9dg20/dffdg10/d",
  "fffdfddg110/dfff9g79/9ffdff9ffdfffffdffdfffffdfff9fff9g35/bg45/9fffffffffdfdg92/dfffff",
  "fdffffdg14/dg44/dg32/dg17/dg229/bg103/dfffbg13/dfffdg19/dfffdg31/dfffbg127/"]

/-- Packed bitset 12 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask12 : Nat := sunMask% [
  "9f9ffdg18/dg17/bfbg33/dfffffbf9ffffffffdff9fffdfdffdffffff9g17/bg53/dfffffbg17/dg137/d",
  "dg195/dbfffbg13/9fffbg49/dfff9g14/bffddffffddffbg59/dg21/bf9g153/99fdg14/bbbg16/ddg29/",
  "bffffbdg127/bg53/bg15/bfbfffffbfffffffffbfffffffffbbg23/bg18/bg495/dddg22/bffbg14/bffb",
  "g31/dg13/dfffffdfbg15/ddg68/dg16/dffffffffddffdfffffdffddg70/ddg10/dffffffbfffffdfffff",
  "fffbffbg14/bffbg14/bffbg32/bffbg50/bffdg49/dfffdfffffffff9ffdffffffffdfddffffff9bg16/b",
  "bfdg56/bffdfdfffffdfbfffdg12/9dg20/bg17/bg45/9fffffbfffdfdfdg86/d9ffdffffffff9ffdg14/d",
  "dg17/dg58/ddg16/dffdffffffbg21/9g34/d9g22/ddffffdg132/bg14/bffbg35/bg40/dffffffffdfffd",
  "g13/ddffdg49/dfffdfffffbffffffffbg118/"]

/-- Packed bitset 13 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask13 : Nat := sunMask% [
  "9ffffdg18/dg17/bg22/dg18/bg17/dffffdffffff9g83/bfffffdfffffdg137/ddg81/dffffffd9dbg10/",
  "bbbffffbbg14/bffbfddffdffffffffdffdg14/bbfffffffbffffbg24/bg13/dfffbg23/ddg28/bg23/dd9",
  "fbg39/bg19/dg23/bg28/9df9g14/9fbg21/dfffdfffffffdg17/bfbbg14/bff9g31/d9g16/bbg17/dg24/",
  "bfffbfbg11/dg129/bfbfffffffbg55/bfffbfffffffffbfffffffffbfbg15/bffffffbg514/ddg46/ddg1",
  "72/ddffdg11/bg20/bfbffddg29/bfbg24/dfffbffffbffbg14/bffbg14/bffbg32/bbfbfffbg46/bffdg1",
  "9/dfffddg41/ddfffffffdfddfdffff9bg17/9fbg56/bffbfffffffddbfffdffffffbfffff9dg10/bfbfff",
  "ffffbg17/bg45/bfffffbfffdfdfdg21/bbfffffbg17/bg40/bbffbfffffffbg17/dg95/dffdg225/b9fff",
  "ffffffbbfffffbdg34/bbg49/dbg16/ddg23/dg38/bffffffffbg118/"]

/-- Packed bitset 14 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask14 : Nat := sunMask% [
  "9ffffdg15/bffdff3f3g54/3ffbf3dfffffbff7f75ff7ffffffff9g21/bg19/7g13/5g19/bf3fffbffffff",
  "f1fffbf5fdg23/77fffff5dg51/77ff7ff7fffff5f7ffffffdf77g22/3fffdfffbg19/7g31/3fff7f3fbbd",
  "fbff95fffbfff7fffffffffdfd9fbffffffffbbbffff3b3g14/bfbb5f75f7fffffffff5dg15/3fb37f3fbf",
  "fff1fffff9bfffffff9fffffffff9bg12/dfffbbg22/d5g10/dg17/b3g22/d79fbffffffbg11/3bg19/bg1",
  "9/57g22/bbbfbg25/df9bg15/bbbg23/dg27/bbg13/bfff9g27/77ffdffdfbg12/bfbffb5f7ff5g11/5g20",
  "/37f79fb5f31ff5f5ff55g130/7g63/7g23/bfbg15/bff7fffff7g16/bffbg17/7g20/bg41/7ffffffbg17",
  "/bg16/7g23/7ffffffbfb7fffff7f7g239/77fffff7d7g18/7f77f7ffffffff77f7g14/7ff7ffffff7ff7f",
  "7g12/dffffdg22/bg13/bfffbb5f7g11/5g17/3fbfffffff7g65/7f77g28/77g11/7ff7ff7ff7f7fffffff",
  "ffdffddbg10/bfdfffbg16/bbb5ff5g13/7g15/3fb7ffff35ff5f77ff5ffffffd7ffffffffdf9bg16/bbg1",
  "4/bfbb7f7fd5ffffffff5fd5g14/3fbf7f3ff3ffffff7fffff7f7ff7g20/3fffffffdbg12/bfffff5f7fd5",
  "g36/5ffff75fffd75f5ff7ffffff9g20/9g25/7ffffffff7df5g24/5ffff51ff9fdffffff9fffff9g13/bf",
  "ffffffb7g16/bg45/bff7bffff7df5fd7g20/77ffdff5dg55/7f7ff77ff7ff7ff7f7ffffffdfffffffd9fb",
  "ffffffff3fffdff5f7g54/7f33f3fffbffffffffdf5ff7ffffffbfdfffffffffbfffbffffd9g13/bffffff",
  "ffdg12/dg19/bffbbfbfffffbffbffffdg119/dfdfffffffffbfbfffffdg21/7g11/7g17/3fffffffff7ff",
  "fff7fffffff7g113/bffffffdg35/bff7f77f7ffffffff55d5g14/77f77f77f7ffb5f5g12/"]

/-- Packed bitset 15 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask15 : Nat := sunMask% [
  "9g88/3dfffffbff7ff5g67/5g41/dg30/7dg51/77ff7ff7fffff7f7ffffffdff7g22/7fffdg23/7g31/3ff",
  "f7f7fffdfffff5fffffff7fffffffffdfdg18/3f3g14/bfff5f77f7fffffffff7g16/3ff37ffffffff3fff",
  "ffbg60/d5g52/d79g61/5g24/bg28/dg18/bfbg23/dg27/bg14/bfffdg31/dffffbg17/b5ffff7g36/9fff",
  "f3fffff7g198/7g23/bfbg15/bffffffff7g16/bg90/bg17/bg16/7g30/bfb7g247/7g27/7f77g10/77f7g",
  "14/7ff7ffffff7ff7f7g12/dg47/dg13/5g17/7fffffffff7g110/7ff7fffff7g11/dg38/bfbfff7g13/7g",
  "15/3fffffff3dff7f7fff7ffffffd7ffffffffdg20/bg14/bffb7ffffdg26/3fffff7ffbg12/7f7g23/3ff",
  "ffffffbg18/5fffd5g36/5ffff75fffd75f5ff7ffffffdg46/7g36/5ffff51ffbfdffffffbg19/bfffffff",
  "f7g62/bff7bffff7g26/7ffffff7g56/7fffff7ff7ff7ff7f7g14/dg11/3ffffff7f7g56/73g16/5ff7g18",
  "/bfffffffffdg58/bffffffffbg181/7g33/7g121/bg42/bg19/dg26/bffdg12/"]

/-- Packed bitset 16 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask16 : Nat := sunMask% [
  "dg23/dffff7g59/7dg10/7dg33/bg33/5g19/bfffffbg11/bfffdg135/dg23/7g35/7fffbfffffff5g17/d",
  "fdbg17/3b7g14/bfff5f77f7fffffffff7g16/3fb7fffffffff3fffffbg32/dfffbg23/d5g52/d79fbg59/",
  "5g23/bfffbg25/df9g16/bg25/dg27/bbg13/bfff9g31/dg17/bfffff7g41/9g209/7g23/bfbg15/bfffff",
  "fff7g16/bg83/7g41/7g23/7fffffffff7g254/7f7g18/7f77f7ffffffff77f7g17/7ffffff7ff7f7g12/d",
  "g27/bg19/dg13/5g19/bfffffff7g98/7g11/7ffffffff7g11/dfffdg11/bg22/bbffff7g13/7g15/3ffff",
  "fff7dff7f7fff7ffffffd7ffffffffdf9g17/bg17/bf7fffddg26/7fbf7f7fffffffff7fffff7g53/5f7fd",
  "5g36/5ffff7dfffdfffdff7ffffff9g20/bg25/7g36/5ffff51ffbfdffffffbfffffbg13/bfffffffb7g16",
  "/bg45/bff7bffff7fffff7g20/7ffffff7g56/7ffff77ff7ff7ff7f7g14/dg11/7fffdff7f7g54/7f77g14",
  "/dfdff7g224/dfdg17/dg21/7g29/7g243/"]

/-- Packed bitset 17 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask17 : Nat := sunMask% [
  "9g83/3fffffdfffffbfffffdg11/9g41/7g47/1fffff5g137/dg23/7g31/3fff7f7ffbffbfff5g19/dbfbf",
  "fffffffbbfffff3f3g18/7f77f7fffffffff7dg15/3ff3fffffffff3g38/dffffbg22/d5g29/3g22/d79g2",
  "0/bg20/bg19/5g24/bg28/dfdbg15/bfbg23/dg27/bg18/dg27/7fffdffffbg12/bfffff5f7ffdg11/dg20",
  "/7fff9fbffbfffffdffdg195/7g23/bfbg15/bff7fffff7g100/7ffffffbg17/bg16/7g30/bfb7g254/7g2",
  "0/7ffff7ffffffff77f7g17/7ffffff7ff7f7g12/dffffdg42/5f7g39/7g65/7g32/7g11/7ffffffff7g11",
  "/dfffdg34/bff5ff7g13/7g15/3fffffff3dff7f7g10/d7ffffffffdfdg18/bg20/7ffdg26/bfff7ffffbf",
  "fffff7fffff7g33/dbg18/5f7fd5g36/5ffff75fffd75fdff7ffffff9g46/7g36/5ffff59ffffdffffffbf",
  "ffff9g22/7g62/bff7bffff7dfdfd7g20/77fffff7g56/7f7fff7ff7fffffff7g14/dbfbffffffff3fffff",
  "f7f7g54/7f73f3g14/dff7ffffffbg11/bfffffffffdg35/dg19/bffbffffffffbg127/dfdfffffffffbff",
  "fffffdg33/7g17/7g243/"]

/-- Packed bitset 18 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask18 : Nat := sunMask% [
  "9g83/3fffffdfffffbfffff5g53/7g35/3g11/1fffffdg25/77fffff7dg51/77ff7ff7fffff7f7ffffffdf",
  "77g22/3fffdg23/7g31/3fff7fffffdfffff5fffffff7g23/bbg22/bfff7f77f7fffffffff7g16/3ff3fff",
  "ffffff3g14/9g28/bg22/d5g29/bg22/d79g20/3g40/dg24/bg47/bfbg23/dg27/bg18/dg27/7g21/bfbff",
  "f7f7ffdg11/dg20/7fffbffffb3ffffdff5g195/7g23/bfbg15/bff7fffff7g16/bg20/7g69/bg17/bg47/",
  "bfb7g247/77ffffffdg19/7f77g11/7f7g17/7ffffff7ff7f7g12/dffffdg42/df7g150/7ffffffff7g29/",
  "dg20/bfffff7g13/7g15/3fffffffbdff7f7g10/d7g29/bg50/3fff7ffffbffffff7fffff7f7ff7g29/bg1",
  "2/bfffff7ffff7g36/7ffff77ffff77f7ff7g53/7g36/5ffff51ffffdg26/bffffffff7g62/bff7bffff7g",
  "26/77ffdff7g56/7f7fff7ff7fffffff7g26/3ffffff7f7g56/73fbg14/5ff7g18/bfffffffffdg13/bg41",
  "/bffbffffffffbfffffffdg191/7fffffffff7fffff7g227/"]

/-- Packed bitset 19 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask19 : Nat := sunMask% [
  "899f8c61130101110023bf22c75d440f1500abbbafffffff27f362ffffff23b32f0fff00ffffff4755542f",
  "1110f1f540831103f37fa3g114/01fb9001938423bba2a193a045f7e4efffefffffffbbfbeeffffff01138",
  "00ff382ffffff0317c0f51390f1f3c0031381517f8099fff911f3f911f13fffffffddf57d11f1b9fbfbbff",
  "fffff3ff37bg12/1ff139ffffff33f37bddf9bff1f17957f57df1ffb9ffffff999b991111f1f3bbfbb3333",
  "3115113g12/33f373ffffff55f7553ff333ffffff3333f3fffffff13153131155513d91f34f8c236f2a034",
  "f48ffffff8f4f0903ff08g12/23ff6affffff8bcffc8fff8cffffff836f4a07cf5ff3ff488bcf895f7f99f",
  "10f12676f66339f1363af22f10ff2210f02efefefffffff2fff66fffffff34f023fff77ffffffa38f422f8",
  "f12g13/9ffaa11ff9f01fbf081f982ffffff81f1800ff18faffbbaffffffb3f7f7ffffff01f3a00ff180ff",
  "ffff03f1cf8dfb98f3f7e20ff18151fd819fff99898b8999a989fbafab8b8989ad8f89afababg18/898b89",
  "8ff989ffffffaf89c9ffffffffabeb8b8989ffffffff5f4c4f4f5f6f4f5c6fff7ecf4f4c4f4f4defefefff",
  "ffff6fff6effffff4f4ffc4fffccffffffef6f6e6f6f7eff5f5d4f4f4fdf6fcc474f44a99f88010f0423af",
  "a2810ff0032f10afafaaffffff63fff2ffffff190f820fff10ffffff030f44850f18f11fd9038f21510ff0",
  "23bff245d7f40119f023bff2c111f02fb3f2abbbfaffffffb3f3f2ffffff899bff4ffdffffffff4755f5ff",
  "fffff1f1f00319f1511fffffffffc5476fddcdcfffffffc54f4c454f4cg12/efffeeg12/4ff74dffffff47",
  "454c6545dcfdcdfc47455d574fec214f2f2553ffa343ff23eb2fa9692f2fff2fabebg21/b77fffff12ffff",
  "fff23416f6f437ff1617f63412f7ffdaf632f3f6323b2632332g12/ebafbaebabbaffffff63f373fffffff",
  "b23326ff333fffffff323f2fffffff32372e767777f2fb3ff8fcf05074f010140ffffff810140010141abe",
  "beag18/1523401ff151ffffff131151150150ff0144070141510dc8010f0ff3af2f6b2f22f3af22f10f100",
  "1ff00afafaaffffffaffffaffffff010f008fff00ffffff13ff51fffffff15f40830f0173ffe2458f00418",
  "300c98d88g12/498104ebabaaffffff63ff62ffffff418302fff100ffffff43c14045ff10f18140cf81017",
  "19d9f898f2047d744f1818023bf228181f2018100ababaaffffff23f3f2ffffff0183c00fff00ffffff13b",
  "1d52fa332f1814f0f8101718f88830f0a010308f1111923bb2a81010801f108afaffaffffffa3f76bfffff",
  "f01030f0ff108ffffff2b236a25019cf1115923010f510d88f10ff0ffffff010140fffffff15151232362e",
  "bebeag18/1103400ff3c4ffffff038540058150f181418b8bf9f10dc04f0f850f03810f81016fef67ffc54",
  "54f03f1afababffffff2ff3f3ffffffafabab0fff81ffffff0f01410f0111ff0141ff9989df0d89ff9f9b8",
  "f8b9faf899affabbaaf899a8f89faafebbfffffffaffbfaffffff9f8b9abffbbaffffff9f99dbbfabfaff8",
  "9da8f899bdf8ffag12/8999a8ffffff81018833333bababfaffffff2ff36affffff090308fff108ffffff0",
  "3014cf5f118f30348038109510d89674ff4674ff46745f477eff6e745f46745f4efefffffffff67f7f6fff",
  "fffeffffdfffdfcffffff6765f66fc5f4ff45f467f5ff774ff43ffff13fff11fff1113ffb3ffff111bff99",
  "bbffbbbffffffbff3f3ffffff3ff311fff155ffffff3ff3737ff555fff1513ff1117ffdd5030ff2111bf12",
  "329f0ababf2ff21f01111f1ababfaffffff23f3f2ffffff810bff0ff1f0ffffff0301f01501f0f111f1030",
  "fff510df0999fb963f32211112033bb22f311310115a0afbbaag18/011320cff56fffffff833160051130f",
  "11171233723511df0010f0f030f00810f2023afaa874f00232f23abafaaffffff27ff62ffffff454f441ff",
  "f00ffffffa30fc0050f10f10f46032f03510fa8g108/"]

/-- Packed bitset 20 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask20 : Nat := sunMask% [
  "899f8801130101110023bb22c555440f1100abbbafffffff23f362ffffff23332f0fff00ffffff4755540f",
  "1110f1f140031101733fa3g114/01f39001138023bba281138045f7c4efffefffffffbbfbeaffffff01138",
  "00ff380ffffff0313c0f51390f1f3c0031381511f8099fff911f3f911f13fffffffd5f57d11f139bbfbbff",
  "fffff3ff37bg12/1ff139ffffff33f37b9df9bff1f17957f57df1fdb9ffffff999b991111f1f3bbf3b3333",
  "3111111g12/33f373ffffff55f7553ff333ffffff3333f3fffffff11151131111511d91f34f08236f2a034",
  "f08ffffff8f4f0903ff08g12/23ff6affffff8bcff88fff88ffffff034f48074f1ff3ff488bcf895f5f99f",
  "10f12654f46311f1323af22f10ff2210f02efefefffffff2fff62fffffff10f023fff13ffffff230f422f0",
  "f12g13/9ff8a11ff9f01f3f001f180ffffff81f1800ff18faffbbaffffff33f3f3ffffff01f3800ff180ff",
  "ffff03f1cf8df998f3f3e20ff18151fd818fff99898b89898989fbabab898989898f89afababg18/898b89",
  "8ff989ffffff8b89c9ffffffffabeb8b8989ffffffff5f4c4f4f5f4f4f5c6fff7ecf4f4c4f4f4defefefff",
  "ffff6fff6effffff4f4ffc4fff4cffffff6f6f6e6f6f7eff5f5d4f4f4f5f4fcc454f44899f88010f0023af",
  "22810ff0010f10afafaaffffff23fff2ffffff110f000fff10ffffff030f40050f10f11f51030f01510ff0",
  "233ff24557f40111f023bff28111f02f33f2abbbfaffffff33f3f2ffffff899bff4ff5ffffffff4755f5ff",
  "fffff1f1f00311f1511fffffffff45474fcdcdcfffffffc54f4c454f4cg12/efffeeg12/4ff54dffffff47",
  "454c45455cfdcddc47455d554dcc214f2f2153ff2141ff23eb2fa1412f2fff2fabebg21/153fffff12ffff",
  "fff23416f2f413ff1417f23412f7ffdaf632f3f632332632332g12/ebafbaebabbaffffff63f373fffffff",
  "323326ff333ffffff732372fffffff323726767777f2fb3ff8fcf01034f010140ffffff810140010141aba",
  "beag18/1103401ff151ffffff131151150150ff0140030141510dc0010f0ff32f2f232f22f3af22f10f100",
  "1ff00afafaaffffffabfffaffffff010f000fff00ffffff13ff51fffffff11f40030f0173ffa2418f00418",
  "300c98988g12/418100ebabaaffffff63ff62ffffff418300fff100ffffff43814045ff10f181404f81015",
  "19d9f018f0045d744f1810023bf228181f0018100ababaaffffff23f3f2ffffff0183000fff00ffffff139",
  "15127a332f1814f0f8101518f80010f08010308f1111923bb2a81010801f108afabfaffffff23f36bfffff",
  "f01030f0ff108ffffff23236a050118f1115903010f510d88f10ff0ffffff010140fffffff11151232362a",
  "babeag18/1103400ff140ffffff030140050150f101418b89f9f10dc00f0f010f03010f01016fef67ff454",
  "50f01f1afababffffff2ff3f3ffffffafabab0fff01ffffff0f01410f0111ff0141ff99895f0d81ff9f9b8",
  "f8b9f8f899affabba8f899a8f89faafabbfffffffaffbfaffffff9f8b9abffbbaffffff9f99dbbfabbaff8",
  "9da8f899bdf8dfag12/899988ffffff81010833333bababfaffffff2ff36affffff010308fff108ffffff0",
  "30148f5f118f10148030109510d89674ff46747f46745f467eff6e745f46745f4efefffffffff67f7f6fff",
  "fffeffffdfffdfcffffff6745f46f45f4ff45f467f5ff774ff43ffff13fff113ff1113ffb3ffff111bff99",
  "9bffbbbffffff3ff3f3ffffff3ff311fff111ffffff3ff3737ff555fff1513ff1117ffdd5010ff01113f10",
  "101f023abf2ff01f01111f1ababfaffffff23f3f2ffffff0103ff0ff1f0ffffff0301f01501f0f111f1030",
  "fff510df0999fb923f32201112023bb22f11131011120abbbaag18/0113204ff56fffffff031160051130f",
  "11171233323511df0010f0f010f00010f0023af22810f00232f23abafaaffffff23ff62ffffff454f441ff",
  "f00ffffff030f40050f10f10f40030f01510f80g108/"]

/-- Packed bitset 21 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask21 : Nat := sunMask% [
  "ffbfddg13/7ff7fff7d5fff75g15/7ff77ffffffffb37g14/777f7ffb9fdfffffffbf157ff7ff7g115/bfb",
  "bfbfb3bf77ffffbfb3bf77f7g14/bbg10/bfbbbg13/7777fffffbbffffffffbf3b777ffffdffffddffbg17",
  "/57ffff7g17/bg29/bffddf9g132/9dbfffbf7f5f5fffffff9f5f1f3g17/7fff7fffffffbg19/7f7f5fdf5",
  "g11/9d7f7fddffbfbfffffff339f1fffffffff3fffb99g29/5f3g13/bfffff7f9f1g23/dffbfbfffdf9d7f",
  "ffffffff9fffff1g15/bf7f7fffffffff3b7g13/bf3ffffffddg10/95fffdd5g114/dfffdf7fffdf7fffff",
  "dfffdf5g29/5g23/7g15/dfdfffdfdfff75fb9fffbb9ffd77ffffbf1fff133g15/7ffff7ffffff7f3ff7g1",
  "2/333f77d7fffdfffffffbg16/dg17/df55ff7ff7g26/dfdg15/7ff7g19/d7fdg11/dffffddddfffffffff",
  "5f5f7d5g51/7f5dddfffffffff75dff7g15/b773ff7fffffbfffbg33/77g20/7ff37g10/9bf7fffffffff7",
  "ffbbbff7f333g31/73f377ffffffff3337g13/bbg18/7777f7g16/77777ffffffff777f7777g26/7f7777g",
  "12/777f77f7ff7g10/777g10/7ffbbfff7b3f3ff7ff7fff1f1f51g16/bg29/3fff7g17/3ff7ffffdfff9df",
  "99b9ff99d9dg12/5f91g14/73ff7g25/77f77g16/bbf77ffff9fffffdfffdff3f5f577g10/33g16/3bf7f7",
  "ffffff1ff7f5g12/33f7f77ff737fffffffff51ff7ffddffffdfdddffffdddddffffffff555f75f5g18/7f",
  "ffffffffd75g13/7f777f7555ddfffffffff55fdfddddg108/dfffff9f9f9fffff15ffffffffdfdf7f1g15",
  "/bg29/3fff7fff9f9dg10/9dff5fffffbf9fdffb9fbfbbbfffffffff99ff9fdbg17/bg26/bfbbg17/bffdf",
  "dg15/bd9dbdg12/3b3bg44/3f3b7ff5f93dfffffffff99d577dddfffff7ffdfffffddff77ffffff55ffffd",
  "dg14/77f7f7g24/7777ff7ff5f7fffffffff7ffff5g228/bbf7ff3ffffff7fff737f7f55g44/bf73g17/73",
  "fff5dff9fff5f9bffbfb1ffbfffffffdfff5f33g16/b7ff7fffffff7fff7g13/bfffff5fff1ffffffffbff",
  "bf77g112/"]

/-- Packed bitset 22 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask22 : Nat := sunMask% [
  "ffbffdg20/7g26/7ffffffffbg23/bffdg14/7ff7g118/bfbfb7bfffffffffbg35/bfbg23/bg10/7b77g89",
  "/dg135/ddbfffbf7f5fdfffffffff5f9g19/7g35/5fffdg11/9ffffffdffbg11/9f9g45/dfbg19/7fbfbg3",
  "5/d7g33/7g12/bg23/ddg10/95ffffdg119/df7g15/dg55/7g15/dfffffdfffffffffdfffbf9g11/1g21/7",
  "g13/3g21/dg49/7g107/7g57/7f7g36/7g12/bg33/7g37/bf7g17/7f37g32/7ffff7ffffffff3g17/bg18/",
  "7f77g19/77f7g44/7g36/7f7g18/7f3fbfffffffff9f9g79/dfffddffdfdfffdfddg84/7g15/dffff7g32/",
  "bff7f7g11/dg23/7fffffffff7ffffffddffffdfffffffffdfddffffffff7g35/dg21/7f7fddg10/dg115/",
  "dfffff9fdfdfffffd5ffffffffdfdg85/dfff9fbfbfbfffffffff9g75/dfdg17/dffdg71/dg10/ddg14/df",
  "ffffdg11/5g21/7ffff7g30/7g14/7ffff5g229/bf7ff7g83/7bfff7g219/"]

/-- Packed bitset 23 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask23 : Nat := sunMask% [
  "ffbffdg21/dg34/bg23/bffdfffffffbfdg224/dffffdg21/dg56/dg241/bfffffffffbbffbg45/dg23/bg",
  "85/bg175/dg35/dg52/dfb9g53/bg34/bg72/dg38/dffdg11/dffffdfdg73/dg11/dg34/bg87/bfffffbg4",
  "7/bg161/bfffffbfbg11/bg79/dfffbdf9bfbff99dbdg90/9g14/dg32/bg11/dffffdg33/dfffffffdg13/",
  "dddfdg44/dg26/dg12/dfddfdg108/dfffffffbfbfffffbdg30/bg69/bfbfbg12/dg74/dfdg17/ddfdg71/",
  "dg11/ddffdfdffffffffdfffffddg11/dg306/bg313/"]

/-- Packed bitset 24 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask24 : Nat := sunMask% [
  "ffbffdg56/bg23/bffdfffffffbg253/dg56/ddg154/dfffbg55/dg22/dffbg28/9bg29/dg23/bg345/dff",
  "ffffb9g21/9bbg29/bg21/dffffdg134/dg22/dg57/dg11/dg30/bfffbg86/bbg40/bg12/bg181/bff9g16",
  "/bg59/dffffdfdg22/dffdg74/9g29/bg17/bg11/dffffdg41/dg62/dg22/dfffdg12/dfdffdg118/bg21/",
  "bg15/bg37/bg23/bfffffffbg16/dffdg71/dfdg92/dg11/ddffffdffffffffdg18/dfffffdg70/dg229/b",
  "g22/dg70/dfffdfffffffffbg20/bg52/dg12/bg118/"]

/-- Packed bitset 25 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask25 : Nat := sunMask% [
  "ffbffdg56/bg23/bffdg261/dg56/dffdg133/dbfffbg13/9fff9fbg53/dfdfdg11/9fffffddffbg59/dg2",
  "3/9g48/dg60/ddg10/9dfffdddg216/dfffffffdg21/9g31/bg21/dffffdg258/bfffbg71/bg69/bg17/bg",
  "163/9fdg82/dffdg21/dffdg74/9fffffdfffdg37/bg50/dffffffdfffffffffdg53/dfdg21/dfddg10/df",
  "ffdfddg108/dfffff9g25/bg15/bg52/dg12/dfff9g19/9g71/dfdg92/dg11/dg14/dg18/dfffffdg53/dg",
  "16/dg229/bg22/dg71/dg218/"]

/-- Packed bitset 26 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask26 : Nat := sunMask% [
  "fffffdg27/dfdg26/bg23/bdfdfffffffbg226/9ffffdfdfffdg18/bg35/dffdbdg12/ddfdg240/bg13/ef",
  "ffeefffffffdbfbg13/affffeffffffffcffeg20/bg19/eeg324/cfffedf99g21/9fbg29/ag21/ddbffdff",
  "fffffbfffddfcffdeffffeg12/effffeg36/cfdfffcffdg34/dg10/dfffffdedg14/ddg55/dfdg11/dffff",
  "eeffffefffffffag57/bg37/effffffbbfffefag33/ebg12/bfffeg37/eg111/afffafffbfffefafbfffff",
  "efffffffbfffbdg12/bffffeffffffbf9ffdeffffcg29/dffffeedfffacf9ffbdg18/ddbdbdg17/eg15/da",
  "cg29/dg127/dddfdg17/dg26/dfffdffdg15/dfffdg12/dfddfdg108/efffag11/bg15/bg15/ag11/afaff",
  "fffffag15/bg29/dfffafbg15/dg55/bg15/dfdg15/af9dbdg35/eg16/beg15/dfdg11/ddfedfdeffffdff",
  "dffdefeg18/dfdg12/eg11/effffdfffffdg15/dfdg14/eg219/dfffffffffbg11/efffffffdffdg32/cff",
  "deg33/dfff9fffefff9fbfb99fffffffefffffffbfbfbg13/bg11/dg23/ddbg10/bffffdfffeg109/"]

/-- Packed bitset 27 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask27 : Nat := sunMask% [
  "fffffdg56/bg23/bffdfffffffbg226/dffffdg60/dffdg14/dg243/bg43/bg13/cg23/bg19/eg325/efff",
  "edffdg53/ag23/bg10/bg15/eg54/dfdffffffdg45/dfffffdfdg73/dg11/dffffeeffffefffffffeg95/e",
  "ffffffbbfffefeg34/bg12/bfffeg37/eg111/efffefffbfffefefbfffffeg25/bffffeg12/effffcg34/e",
  "edfffacf9ffbg60/cg157/dddfdg44/dg26/dg12/dfddfdg108/efffag11/bg31/bg71/ag89/dg19/ddfdg",
  "71/dg11/ddffdfdffffffffdfffffeg56/dg32/eg229/bg11/eg43/cffdg34/dg219/"]

/-- Packed bitset 28 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask28 : Nat := sunMask% [
  "fffffdg56/bg23/bffdfffffffbg292/dffdg14/dg243/bg43/bg13/dg23/bg345/efffedfdg94/dfeffdf",
  "ffffeg17/eg36/dfdffffffdg45/dfffffdg75/dg11/dffffeeffffefffffffeg95/effffffbbfffefeg33",
  "/ebg12/bfffeg37/eg111/efffafffffffefefbfffffeg43/eg39/efffffecf9g63/dg29/dg127/dddfdg4",
  "4/dg26/dg12/dfddfdg228/ag89/dg17/afddbdg71/dg11/ddfedfdffffffffdfffffeg56/dg17/dg14/eg",
  "229/bg11/eg43/cffdeg33/dfffbfffffffbfbfb9dg33/bg37/bg15/dg113/"]

/-- Packed bitset 29 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask29 : Nat := sunMask% [
  "fffffdg56/bg23/bffdfffffffbg226/bg65/dffdbg13/dffdg322/bg350/dfdg93/ddffffdg66/dffdg34",
  "/dg10/dfffffdg75/dg11/dg121/bbg40/bg12/bg169/bg54/dg29/dg11/df9g63/dg29/dg127/dddfdg48",
  "/dffdg19/dg12/dfdffdg228/bg89/dg118/dffdg62/dg17/dg244/bg58/dg34/dfffbfffffff9fbfb9dg6",
  "9/dfbg15/dg113/"]

/-- Packed bitset 30 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask30 : Nat := sunMask% [
  "fffffdg56/bg23/bffdfffffffbg226/dffffffdg22/bg35/dffdg14/dg270/dbg15/bg13/dg23/bg345/d",
  "ffffdfb9g21/9fbg29/bg21/dffffdg78/dfdffffffdg34/dg10/dg23/dg57/dg11/dg121/bbg40/bg12/b",
  "g201/bg22/dg29/dffffffdffffdf9g22/dfbdg37/dg29/dg362/bg15/bg11/bfbg23/bg29/dg21/dg71/d",
  "fdg92/dg11/ddffffdffffffffdg24/dg37/dg17/dg244/bg58/dg34/dfffdfffffff9fbg21/bg27/dg23/",
  "dfbg10/bffffdg113/"]

/-- Packed bitset 31 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask31 : Nat := sunMask% [
  "b9fffdf9dg21/9ffffdbfbg21/bfbfffdffffdg14/dffffdfffdfb9ffbfffffbg216/bg29/9dfdbffbg28/",
  "9ffdbg13/ddfdg158/dffffdg26/dffddffffdg12/dfdffffffffdffdff9dffff9g31/dbfbg27/dg21/bf9",
  "g19/bbg108/bfffff9bffbg20/dffbfbfffbg23/bfffffbg26/bg123/db99g21/9fbfffbfbg21/9fbffbdf",
  "fffdg12/ddfffdffdfffff9ff9db9g63/dfdfffdffdg45/ddg22/dg39/dg14/dffdg11/dffdffdfbffffbd",
  "g26/bfbbg59/bg17/bbffbg50/bffbg41/bfffffffdg29/bg24/bffbfffffbg13/d9dfbffdfffffdffffb9",
  "ffbg34/bg31/bffffbg29/bg11/bd9fffbg18/dfbffdfbg22/dfdffffffff9g12/ddg12/9ff9fbbg112/bf",
  "ffbdb9g21/dffffdffbg23/9fffdffff9g13/d9ffdffdffffbffffdf9ff9g113/dffffbbg18/dfffffbfff",
  "bg19/bfffbb9fffbbg12/bffff9fffffdfffff9dffffdffffffffdg21/dffdffbg25/bfffbg17/bfbfffff",
  "dfffffbfffdf9g116/dffdg24/dfdg29/dfffffdg14/ddfdffdg231/bffff9ffffbbg24/bfffbg28/dg14/",
  "bfdff9ffdffdfffffbffdff9b9ffffdfdg21/bfbfbg25/dfffffffffbbg12/9d9ffbfddffffbbffbdfdg11",
  "1/"]

/-- Packed bitset 32 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask32 : Nat := sunMask% [
  "fdfffdg56/bg34/bg226/bg29/bg53/ddfdg193/dg18/dfdg14/ddffffdg31/dbg29/dg23/9g226/bg125/",
  "99g21/9fbg27/9fbg21/ddfffdg12/db9g63/dfdg52/ddg22/dg54/dffdg11/dg121/bbg53/bg268/9g22/",
  "dfbg68/dfbbg118/bg89/bg128/bg49/bg55/dg21/dg71/df9g119/dg24/dg55/dg244/bg93/dffdfdffff",
  "ffdg23/bg27/dg23/dd9g10/bffffdfdg111/"]

/-- Packed bitset 33 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask33 : Nat := sunMask% [
  "fdfffdg29/dg26/bffffffffdg25/bfffbfffffbg246/9dg34/9ffdbg13/ddfdg267/dbg53/bg19/bbg115",
  "/bffbg20/dg189/df9g22/9g53/ddfffdg11/9dbg70/dffdg45/dg23/dg57/dg11/dg121/bbg53/bffbg21",
  "6/bffffbg29/bg13/9g22/dfbg51/ddg17/bbg116/bg29/dg26/bfffdg30/bffffdf9ff9g224/dg21/dg31",
  "/bfffbg19/bg15/df9g119/dg26/dg35/dg17/dg244/bg58/dg19/9g11/bffdff9fdffffffdg61/bg13/dd",
  "bg10/bffffdfdg111/"]

/-- Packed bitset 34 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask34 : Nat := sunMask% [
  "f9fffdf9g27/dffbg32/dg19/dfffdfbbg255/ddfffffbg28/bfffbg337/bf9g20/bg139/dffffbfffbg29",
  "/bg150/db9g28/bg34/dg13/dfffdg11/dfbg119/ddg22/dg54/dg17/dffffbffffbg29/bbg59/bg17/bbg",
  "136/bg33/bg15/dg19/bg66/bg47/d9g22/dffffffbg47/dg17/bbg112/bfffbdbbg62/9g13/dfffdfffff",
  "ffbffffdfbff9g113/dg24/dfffffbfffbg29/bbg12/bffff9fffffdfffff9dffffdffffffffdg21/dg35/",
  "bg17/bfbfffffdfffffbfffdf9g119/dg26/dg35/dg17/dg244/bg75/dff9ffdffdfffffbffdff9ffffffd",
  "fdg61/bbg12/bf9ffbffdfffffbffbdfdg111/"]

/-- Packed bitset 35 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask35 : Nat := sunMask% [
  "f9fffdf9g22/dg29/bg25/dffffdfffdfbdg506/dg20/dg11/dffddffffdg62/dg23/9g160/dg32/bg157/",
  "b9g22/dg29/9g24/dfffdg12/dbg64/dfdg76/dg54/dg17/dg10/dg107/bg203/bg119/9g22/dg29/dg24/",
  "dg17/bbg112/bfffffbg89/bg123/dffffbg49/bfffbg24/dfffffdfffffdg14/dg21/dffdg58/dfffffff",
  "ffdf9g119/dg56/dg20/dffdg239/dffffbg75/dffdffdffdffffffffdffdf9ffffdfdg77/9g10/bffffdf",
  "dg111/"]

/-- Packed bitset 36 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask36 : Nat := sunMask% [
  "999ffdg18/dffffd9g29/bg17/dfffffff9ffffffffdfb9g249/ddfdfdbbg46/bbffffddfdfffffffdffff",
  "fdg116/dffdffffbg13/dfff9dfbg46/dbffdfdfdfffffffddfbdfdddfff9dfb9g22/9ffffb9bg29/dg15/",
  "bbbfffff9g16/bg136/9bfd9fbg29/9dff9g32/bff9g115/dffffff9dfbg13/ddfffd9bbg27/bfffbg14/b",
  "bfffddfffdff9ffdff9fffdfdg27/ddg34/dddg30/dffffdg17/dg16/dffdffdg50/dffddffdffdffdffff",
  "ddffdffdfddffffddg15/bdffbfbg47/bg19/dfbfffffbffbfffffbg23/bbg46/bbg11/bg40/bg53/bg28/",
  "dddg22/9ff9dd9g46/9bffdfffffffffdfdfffdf9ffffffffddffdf9dg21/dfbdg44/dffdg10/9ffdff9ff",
  "dfb9dff9f9fffdfffdg19/9fbg27/dfdfdg13/9fbddfffffffffdddfff9f9fff9f9ffbfffffbffbg14/bff",
  "bffbg32/bg14/bbfffffbg10/bbfbffbffbg111/9fff9fff9g16/ddg31/bfffbg13/9ffddfff9dfdff9ddd",
  "ff9f9ddfdd9fff9fff9fdf9g16/dff9fbdg58/9ddfff9fbfdf9g27/bbffbfbbg46/9bbffffdfffdffffdff",
  "b9f9ddb9f9dfffffdffdg18/dfdfffdg31/dg15/dffffddg16/dffdbffffdbfffbg17/9dfffdg26/bfff9d",
  "g12/bffffffffdfdfffdfdg130/bg14/bfdbdg48/bbg12/dffdfbffbffffdfdd99fffdfdfdg13/dfffdffb",
  "bg46/bbfdfdf9fffffbffffbbfdfdb9fbg109/"]

/-- Packed bitset 37 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask37 : Nat := sunMask% [
  "ffbffdg80/bg10/bg251/dfdg56/ddg135/dffffbg13/dfff9g71/dfffffddffbg29/bg29/dg23/9g345/d",
  "ffffffbffbg19/9fbg31/bg14/bbfffdffffdg151/dffdg56/ddffdg10/ddffdffdffdg21/bdffbg71/bg1",
  "4/bg71/bbg160/9ff9fdbg68/bg12/dffdg21/dffdg74/dfffffdfffdg19/bg69/bfffffdffffffffbffbg",
  "14/bffbg35/bg32/bffbg117/dfff9g20/dg58/9dfdg11/dffdfffff9fffdfff9g19/9fbg69/dfdg33/bg4",
  "9/bffffdfffdg11/dg14/dg18/dfffffdg52/ddg16/dg229/bg94/dffffffffdg17/dfffdffbg47/bffffd",
  "g12/bg118/"]

/-- Packed bitset 38 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask38 : Nat := sunMask% [
  "f9bffdg80/dg10/bg256/bbg53/dfdg214/dg14/dfffffdg31/9bg29/dg23/9g193/bg32/bg118/dffffff",
  "bdg21/9bbg27/bg28/dg134/dg22/dg54/dffdg11/dffdffdg115/bg239/9g83/9g22/dfbdg67/dffffffd",
  "fffffdg53/dg48/bfffffbg89/bg128/bg49/bfffbg21/bffdg11/dffffffffbfffdfdfbg19/dg71/dfdg9",
  "2/dfffffffbfffddfdffdffffffffdg24/dg53/dg246/bg96/dd9bfffdfdg22/bbg53/9g10/bg118/"]

/-- Packed bitset 39 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask39 : Nat := sunMask% [
  "999ffdg24/9g29/bg25/dffffffffdfbdg255/bbg270/dffffffffdffdffddffffdg31/dbg29/dg23/9g15",
  "9/bg33/bg32/bg118/dffffff9dg21/9bbg27/bg24/dfffdffdffdffdg69/dfdg30/dg45/dg53/ddfffffd",
  "g11/dg10/ddg89/dg16/bg239/bg83/9g22/dfbdg58/dffdffdffdfbbfffdf9fffdg23/dg29/dg31/dffff",
  "fdfffffbfbffbfffffbg23/bg194/bg49/bfffbg24/dfffffdfffffdffffffffbfffffdg21/dffdg58/ddf",
  "fffffffdf9g119/dg77/dg26/dbg26/dg26/bffffdg21/dfdfffdfdg130/bg81/dffdg11/dd99fffdg24/b",
  "bg53/9g10/bffffdb9g111/"]

/-- Packed bitset 40 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask40 : Nat := sunMask% [
  "999ffdg54/bg17/dfffffffdffffffffdfb9g443/dffdg91/bdffddffffdg62/dg23/9g190/dg35/bffbg1",
  "25/bg49/bfffbg15/bg17/bg221/dffffdfffffdg101/bfffffbg72/bg11/bg123/dddg75/dg13/dfffffd",
  "fbg15/dg69/dffdg10/dffdffffffffdfffdfffffdg53/dg20/dg18/bg14/bffbg53/bg14/bg138/dfff9g",
  "71/dffdffffddfdffdffdffdffdg12/9fffbg81/9fffffbfffdfdg81/dfbffffdfffdffffffff9ffddfdff",
  "dffffffffdg77/ddg19/dbffffdbfffbg53/bdg21/dfdfffdfdg130/bg81/dg21/dg90/bg118/"]

/-- Packed bitset 41 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask41 : Nat := sunMask% [
  "1931f96880c8ffffff4e46cfffffff5df5dd0f00a83e22ba4c44fd0800882e2aaaffffff0f00ff4cf4cdfc",
  "c5fe1cc088f802af4f0888g110/32fa2ffaf2ffffff6f76ffffffff7ff7f72fb2f23f32f26f7eff6f3af27",
  "f76f6ffffff2f33ff2f3ff2bf33f62ff2f2ffbafa6f7ef69f99ff1991d1g18/5fd5d55b91f11d9191fdd5f",
  "59991955f9391ffffff1f919f1991d1ffffff1d9191ffd7d5ffffff88f9ff080fdfffffffdcefefffffff5",
  "f5ddf0ff18f18018fffffff18419f0cf38fffffff0f018f0805cfa881bf0f818ffc47ef1b19dff848f06e6",
  "6f6ffffff4f66ffffffff7ff7f74840f0f84ff06c44f5ccc8f95c42f1ffffffcfeefffc40f2f955g14/4f4",
  "8f1fc31f24c54f6ffffff4c56g14/0c10ff1f90f2ffffff0c12f21c52f6ffffff1f31ff1d3ff3af99fe1d9",
  "1f3fc12ff0efaf3ffffff9999d9ffffffcccecg13/88c88adcccccfcdfdd888f88cccfccffffffcfcccfaa",
  "aaefa889bc8caa88f8ca8cffffff999fff889fcfffffffcfdecffffffffdfddf889d8fbbbeafffffff88fc",
  "8fccdecfffffff8f9c8ffffffff89dffaebeaff89e8fbbfd9fffffff0809dfffffffdd77dfffffff7ff7ff",
  "2a27ef5805c94c45dd0821c90c03e8ffffff0f41cf0801c8a801fe0c81c8f803cffa09c82a00f12800c1ff",
  "ffff6c46ffffffff7d55d5292081g12/3911b12c0283ffffffff008f2840c1e8f9b93f8081f802812a08ff",
  "08f0f0fcf4f5ffffff5f5fffffffff5f55f50800fff808f0fc44f56d44f48c8affffffff1f00ff0800f0ec",
  "47ff1c80f0f802fafffffffff3f10af2e0g18/5d57d7088280180280ffffff0802808c8a88ffffff8f8a8f",
  "8a02c4a813b00e8280ff22808a0a806cfcf46c4dc4ffffff6ccecfffffff7d5dd57d5df5g12/6c4cc4fc4f",
  "c4ffffff6fcccffd4cc4efcdf47eeee6fc4ec4ffffff48f4f24affcag18/5dffd74ff4ff59f4964cf4d75c",
  "ffc24cf682fffffffff48ffdffeeeff5bf6cf482f8fe866ffec2ffffff3af6e2ffffff7f77g14/2a32f23a",
  "32f2ffffffbbf3b32e32a2ffffff2fb2efffffffae37f22ebaa2fb3fb36a3ba24c4ffd2a2febffffffdc4f",
  "cfffffff5d5fdd4f4fcd380f884c4ffd080f982eafaaffffff2fffbf19ffd9a8fff80c8f98f80f8fffffff",
  "2e22f25911f9ffffff6c4fffffffff5f55f50c08f4180ff04c45f50820f00c22f0ffffff0f08ff8941f0a8",
  "0ff00c84f1f89bf81a18f0cf8fffcf88ffffffffdfcfcfffffffdfdddfdfd99fff888fcffcdfff888fcfce",
  "cfffffffffaa8fcf88cfefabbfcf888fff8a8fefaaaf6e2ff26e2ff2ffffff6e6fefffffff7ffff76e2fa2",
  "7e2fa2ee6ff76e2fa26e6fa6ffffffff3fbf7fbfffee2ff26effafff2fa26f2fa3g18/4f56cfffffff5d5f",
  "d5ccdccc181180ffffff1915990c3280ffffffff108f0910c0a891b00c9081fc12c0fa188fffd9f91ff9d1",
  "ffffff5f5fdfffffff5ffdd71f5f915f5991ff5dd55f59919fdb99ffffffdf5ddf9f59d1bf5ff11fd991ff",
  "5b91df5fd52fa1f00f81c0ffffff4fcfcfffffff5fd5d52f8fc0ffa2a36fe6f70f80810f8280ffffff0f81",
  "ff5fd5d5bf91b0ff9199ff82800f8880f80ff0g24/7d57d74c46c4f88a8affffff0802800c02a1ffffff0f",
  "23cf8802c0f803b01d9fd1f882810a0a811c50f00810c0ffffff5cd6efffffff5f5ff508108f1810804c54",
  "ddf898884d56c4ffffff0f108f08f0c0a811b04cf080f89a884a39801904f12e22ebffffff4c4fcfffffff",
  "5d55d5080081184f814c44fdf801818cab8dffffff0f00ff0803c1e811f10f8081f8f2814f4cc5g108/08f",
  "0f00c00f0ffffff4e46ffffffff5d55f54cc4f41e00f24c55f51804f05c03f0ffffff8f00ff2a22f2a815f",
  "00cc0f4f862f00a08f0999df96c44cg19/5f55dd0805a8fc8c88cc44dd8804881c068cffffff3ff6af0804",
  "c8a80fb84cc4ecf88e880a0c880c4ff0888fd8ffffff4c4fcfffffff5d5fd5888f88ff0f845d4fd54c0f94",
  "0c0f80ffffff0f0f8f18ffd0a80fb00cfff0f88f888a0f80"]

/-- Packed bitset 42 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask42 : Nat := sunMask% [
  "1911f90800c8ffffff4c46cfffffff5df5dd0f00883a22ba4c44dd0800882e22aaffffff0f00ff4cf4cdec",
  "45fc0c8088f8028f0f0888g110/32f22ff2f2ffffff6f76ffffffff7ff7f72f32f23f32f26f76ff2f32f26",
  "f76f6ffffff2f33ff2f3ff2af33f22ff2f2ffbafa6f7ef61f91ff1991d1g18/5fd5d51991f1199191fdd5d",
  "51991911d9391ffffff1f919f1991d1ffffff1d9191ffd7d5ffffff88f9ff080fdfffffffcccfcfffffff5",
  "f55df0ff18f18018fffffff08019f0cf38fffffff0f018f0801cfa801bf0f818ffc47cf1b199ff840f06a6",
  "2f2ffffff4f46ffffffff7ff7f74840f0f84ff04c44f5c8c8f94c42f1ffffffcfc8fff840f0f951g14/4f4",
  "8f1fc10f24c54f6ffffff4c56g14/0c10ff1f10f2ffffff0c10f20c12f2ffffff1f11ff1d1ff3af99fa1d9",
  "1f3fc12ff0ef8f3ffffff9999d9ffffffcccecg13/888888dcccccfccfdd888f88cccfccffffffcfcccfaa",
  "aaefa889b88c8888f88a88ffffff999fff889fcfffffffcfdecfffffffddfddf889d8fbabeafffffff88fc",
  "8fccdecfffffff8f9c8ffffffff89dbfaebeaff89e8f9bfd9fffffff0801dfffffff5d57dfffffff7ff7ff",
  "2a23ef1801c94c45dd0801c90c03c8ffffff0f01cf0801c8a801f80c81c8f803cffa09c82800f12800c1ff",
  "ffff6c46ffffffff7d55d5280081g12/3911912c0281ffffffff008f2800c1a8f9b92f8081f802812a08ff",
  "08f0f0fcf4f5ffffff5d5fffffffff5f55f50800fff800f0fc44f54c44f48c8affffffff0f00ff0800f0ec",
  "45ff0c80f0f802f0fffffffff3f108f2c0g18/5d57d5080280180280ffffff0802808c8a88ffffff8f8a8f",
  "0802c0a803b00c8280ff02800a0a806cfcf46c4dc4ffffff6c4ecfffffff7d5dd57d5df5g12/6c4cc46c4f",
  "c4ffffff6f4ccffc4cc4ef4df46eeee6fc4ec4ffffff48f4f248ffc2g18/5dffd74ff4ff58f4924cf4d748",
  "ff824cf682fffffffff48ff8ffcaeff5bf4cf482f8f6824ffc82ffffff2af2e2ffffff7f77g14/2a32f23a",
  "32f2ffffff3bf3b32e32a2ffffff2f32afffffffaa33b22eb2a2fb33b32a3ba24c4ffd2a2febffffff4c4f",
  "cfffffff5d5fdd4f4fcd180f884c4ffd080f982e2faaffffff2fffbf19ffd9a8fff80c8f98f80f8fffffff",
  "2a22f21911f1ffffff4c4fffffffff5f55f50800f0180ff04c45f50800f00c02f0ffffff0f00ff0801f0a8",
  "0ff00c80f1f88bf80a08f0cf8fffcf88ffffffffcfcfcfffffffdfdddfdf999fff888fcffcdfcf888fcfce",
  "cfffffffff888fcf88cfefabbfcf888fff8a8fefaaaf6e2ff26e2ff2ffffff6e6fefffffff7ffff76e2fa2",
  "7e2fa26e6ff76e2fa26e2fa2ffffffff3fbf7f3fffee2ff26effafff2fa26f2fa3g18/4f56cfffffff5d5f",
  "d5ccdccc181180ffffff1911910c1280ffffffff108f0810c0a811b00c9081f81280fa188fffd9f91ff9d1",
  "ffffff5f5fdfffffff5ffdd51f5f911f5991ff5dd51f59919fdb99ffffff5f5ddf1f59d1bf5fb11fd991ff",
  "5b915f5dd50f81f00f81c0ffffff4fcfcfffffff5fd5d50f8f80ffa2a36fe6f70f80810f8280ffffff0f81",
  "ff5fd5d5af81b0ff9191ff82800f8880f80ff0g24/5d57d54c46c4f88a88ffffff0802800c0281ffffff0f",
  "038f0802c0f803b01d9f91f802810a0a810810f00810c0ffffff4c56cfffffff5f5fd508108f1810804c54",
  "d5f898884c56c4ffffff0f108f08f0c0a811b00cf080f89a880a19800800f12a22e3ffffff4c4fcfffffff",
  "5d55d5080081180f814c44f5f801818c8b89ffffff0f00ff0801c1a801f10f8081f8f2814e4cc5g108/08f",
  "0f00800f0ffffff4c46ffffffff5d55f54c44f41800f04c45f50800f00c03f0ffffff0f00ff2a22f2a801f",
  "00c80f0f802f00a08f0999df94c44cg19/5d55dd080588f88c884c44dd0804880c0688ffffff2ff6af0804",
  "c8a80fb84cc4ccf88e880a0c88080ff0888fd8ffffff4c4fcfffffff5d5fd5888f88ff0f804c4fd5080f90",
  "0c0f80ffffff0f0f8f08ffd0a80fb00cfff0f88f880a0f80"]

/-- Packed bitset 43 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask43 : Nat := sunMask% [
  "99bff9g30/9fffffbfbg15/bg17/dg12/dfff9ffbffffffff9g252/dfffff9df9bg31/9bf9fffffffffdf9",
  "g123/dfff9g30/d9fffdf9g16/ddfffdg17/bfdg21/9ffbffbfffdg27/dffffbfb9g14/bdfbg20/bfb9fff",
  "dbbfbffbbffbffffbg144/ddffffbbbfbg13/ddg30/bfffffbfffbbffbg110/bbffbf9fffbg24/bfffbdg1",
  "8/bfffbg20/dffb9ffbff9ffbff9ffffffbbfffbg30/b9fffff9b9g14/9dfbg29/9fbfffbfbg49/dg17/dg",
  "47/dfffffdg29/dfffdg19/dfffdg35/dfffffffbfffbfbfffbg24/dfffffdbfdg14/dg26/dfffffdfbg23",
  "/bg25/bfffffbfbg17/bg22/bffbffbbffffbffbfbbffbg42/bbg34/bbfffbg11/bffffbfffffffbffffff",
  "9fdfbg24/9dfffdbbbg16/dfffdg12/dffdffbffffbfffff9ffbff9bbbfffdfbfffdffdg30/bfffb9g14/d",
  "g17/dfb9g16/bfbfffbfbfffbffffffffbg28/bfffbfbg17/bg15/bfffffbffbg16/bbg36/ddffffddfdg1",
  "4/9dfffdg18/bdb9f9fdb9f9fffbfffbbffffffff99ff9fbg24/9fffbdffffbg37/bffff9fffdf9fffbb9g",
  "11/99ff9g35/bbg13/9ffbbg13/dffdffbff9bbffb9f9ffbbb9ffbfb9g109/dfffffdfdg27/dfffffdfdg1",
  "5/dfffdg15/dfffdfdfffdfdfdg11/d9ffff9bffbg26/9ffffdg18/9ffbbdg12/bffbfbfff9f9fff9f9fff",
  "bbbg114/b9fff9bffbfbg25/dfffdbffbg15/dfbfdg18/bdfdf9fdfbfdfffffdbffff9fffffffffdg33/db",
  "dbg13/ddg24/bfbffdfdffffbffbg114/"]

/-- Packed bitset 44 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask44 : Nat := sunMask% [
  "99bff9g54/bg17/dg12/dfff9ffbffffffffbg295/bg11/dfdg205/bg23/9ffbffbg78/bfbffffdbffbg34",
  "7/bg48/bfffbg24/bffffffffbffbffffffbbfffbg54/bg32/dfbfffffbg115/dfffffdg57/dg35/dfffff",
  "ffbfffffbg189/bg135/dg55/dg12/dffdg13/dg12/dfbfffdffdg70/bdg16/bfbfffbfbg12/bg74/bg19/",
  "bbg60/bffffdg18/bfbffbffbff9fffffffbbfffffffff9ffdg74/bffffbfffffdfffff9g11/b9g53/bfff",
  "bg27/bffbffbffbffbfbbg115/dfdg51/dg19/dg26/bfffffbg57/bg13/bg14/dg128/bg84/dg25/dg91/b",
  "g114/"]

/-- Packed bitset 45 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask45 : Nat := sunMask% [
  "99bff9g30/9g41/dg12/dfffbffbffffffffbg252/dg44/dfffffffffdg161/bfffdg41/bg23/9g84/bfbf",
  "ffffbffbffbffffffffbg144/ddg185/9g28/bfffbdg43/dfffdffbffbffbffbg43/dg185/dg107/bfffbg",
  "83/bg49/bg51/bg11/bfbfffbg78/bffffbg16/bfffffffbffffff9fffbg24/9dfffdg36/dg16/bffbffbf",
  "bbfffffbfffdg33/bg37/dfbg17/bfbfffbfbg12/bg95/bg113/dfffffbg24/bfffbg43/bffff9g10/bbg1",
  "5/dg68/dffdg10/bfffffbfffffbg112/dfffffdg29/dg70/bffff9bg29/bg41/bffffffffdfdfffffbfff",
  "ffbg114/b9fff9bg30/dfffdg42/bdfff9fdg15/9fffffffffdg76/bg11/bffbg114/"]

/-- Packed bitset 46 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask46 : Nat := sunMask% [
  "f9bffdg85/dg15/bg297/dfffffffffdg161/9fffdg41/bg23/9g86/bfffffbg14/bg144/ddg65/bffbg11",
  "6/9g28/bfffbdg50/bg52/9g185/dg219/bg25/bg48/bffbffbg11/bffbg108/bffffffdfffbg24/9dfffd",
  "g36/dg25/bg122/bg28/bg65/bg85/bfbffbfdbg11/bffffffffdbffdfbg24/bg47/bffffbg27/dg68/dff",
  "dg10/bg11/bffdg109/dfffffdg83/dg16/bfffffbg71/bg137/b9fffdbffffbg25/dfffdg49/dg15/9fff",
  "ffffffdg76/bg129/"]

/-- Packed bitset 47 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask47 : Nat := sunMask% [
  "ffbffdg85/dg15/dg437/dg35/dg41/bg23/9ffbffffffdg32/bff9g40/bbfffffbg165/bffbg55/bbg114",
  "/bffffffffbg24/bfffbg103/bdfffff9f9g47/dg129/dg53/dfffdg47/bg36/dbfdg47/dg57/bfbg40/bf",
  "fbffbbfffffffffbbffbg108/bffffffdfdg26/9ffffdg19/dfffdg15/dg20/bfbg122/bg28/bfffffbg42",
  "/bg16/bbg36/dg28/dg26/bg10/bbffffffff9bff9g26/9ffffdg42/bffffbg23/b9g39/bg42/bffbg11/b",
  "fb9g115/dfdg33/dfdg35/dfffffffffdfdg14/bfffffbffbg26/dg50/bfffffdg128/bg30/dffffbffbg1",
  "5/dg29/dg10/bg14/dg78/bg127/"]

/-- Packed bitset 48 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask48 : Nat := sunMask% [
  "d9bffff9fffbg18/dffffd9fbg33/bfbfffdffffdffdffffddff9fbbffffffffbg216/dfffff9dfdg20/df",
  "fdfffbfdg35/dfffffdfffffffffdg161/bfdfdg41/bffddg14/dffff9g36/bfbg33/bfbfffffbffbbf9ff",
  "fff9ffbffbfffbffffbg108/dg30/dffff9bfdbg31/9ffdbg25/bbffbg111/dfffb9dg22/dffffbfbffdg3",
  "2/9fffbffffbfdfffdff9ff9ffffffbbg43/dg32/dfdg17/dg22/bg23/dg42/dfffffdffdfddff9fffffbf",
  "ffffbfbdfb9fffffffddffdg68/dffdffdg22/dffffdbg22/ddfffffffdg51/dg23/bfffbg25/bg36/bg11",
  "/bffbffbg11/bffbg72/bfffbfbffffbg26/bfffd9fff9g18/dffffd9ffffdg30/bfbfff9fdffdbdfff9ff",
  "9ff9fffffbbbbg113/bffffffffbg26/bfbg33/bfffffbg20/bffbfbbg119/bg18/dfffffbfffbg31/dg10",
  "/dbffff9fffffdfffffbdffffdffbfffffddg20/dffdffbg35/9fddffdfddffbfbfffff9fffffbfffdf9g1",
  "12/ddfffbdfff9g23/dbfbg33/bf9ffffffff9bf9ff9fdfffffffffbfbbff9g216/d9ffffbffffbg24/dff",
  "dfdg32/ddffbfffffbffffbfddffdfbfffb9bdff9df9fffffddg20/dffdg42/bfffffffff9ffbffdfffffb",
  "ffbdf9ffbg108/"]

/-- Packed bitset 49 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask49 : Nat := sunMask% [
  "f9bffff9g28/bg41/dg12/dfffbfbbffffffffbg253/bg43/dg217/bg23/9g80/bfffbfbfffffbffbg11/b",
  "g331/9g28/bg41/bffffffdfffdg13/bg197/dg29/dg107/bg137/bg51/bg17/bg78/bffffbg30/d9g28/b",
  "g41/9fffffbdg17/bbg122/bg68/bg23/bffbg119/bg24/bfffbg43/bffff9g11/bffffffffbffffffdg68",
  "/dffdg10/bfffffbfffffbg112/dfffffdg83/dg233/9ffffbffffbg72/bffffbfdg15/9ffbffffffdg76/",
  "bffbffffffffbffbffbffbg108/"]

/-- Packed bitset 50 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask50 : Nat := sunMask% [
  "f9bffff9g27/dffbg35/bg16/dfffdfbbg255/dffdfffbg37/dg226/dg15/dffff9g247/dffffbbg34/dff",
  "dg146/b9g23/dffffbg48/dfffdg13/bg76/dg66/dg42/dg11/dg19/bffffffffdfffdg97/dffffdg23/dd",
  "g59/dg23/bfffbg25/bg51/bg17/bg110/bfffd9g22/dg43/bg10/dffffffbg10/bbg122/bg26/bg35/bg2",
  "9/bg122/bg24/bg35/dg11/bffff9fffffdfffffbdffffdffbg27/dffdffbg37/ddffffffffbfbfffff9ff",
  "fffbfffdf9g112/ddfffbdfffdg62/9fffffffffbf9ffdfdg11/bbg225/bffffbg62/ddffffffffbffffbf",
  "fdffdfffffbdfdff9fffffffffdg76/9ffbffdfffffbffbff9ffbg108/"]

/-- Packed bitset 51 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask51 : Nat := sunMask% [
  "fbbg35/bg35/bffffffffdffdffffddg238/dfdg27/bg215/bfffdg44/ddg19/dg252/9bg34/9ffdbg25/b",
  "bffbg116/9g28/bffffdg43/dfffdg12/bbg76/dfdg17/dg130/dfffdg68/dffdg139/bg29/bg54/bg11/b",
  "g75/bfffbg33/bffff9g28/9g47/bdffffff9fffffffffbbbg122/bg26/bg35/bg29/bg122/bg24/bg35/d",
  "g10/dbffff9g17/dg218/dg35/bg33/bg10/dbf9ff9fdg233/bfffffffffbg63/dffffffffbffffbfdg10/",
  "bbfffdfffffffffdg66/bfffffffff9ffbffdg11/9g111/"]

/-- Packed bitset 52 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask52 : Nat := sunMask% [
  "fbbg80/dfffffffdg323/dg161/bfffdg41/bg23/9g80/bfffbfbfffffbfffffffffbffffbg108/dg35/dg",
  "65/bbffbg116/9g28/bffffdg43/dfffdffbg238/dfffdg71/dg139/bfffbg25/bg54/bg11/bffbg78/bff",
  "ffbg31/9fff9g24/9ffffdg36/9ffffdbdfff9g12/bbbg122/bg28/bg63/bg122/bg24/bg47/bffff9g27/",
  "dg68/dg144/dg83/dg233/bfffffffffbg29/dg36/bfffffbffffbfdg10/bbfff9fffffffffdg76/bffbg1",
  "26/"]

/-- Packed bitset 53 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask53 : Nat := sunMask% [
  "ffbg35/bfbg42/dfffffffdg12/bfbdg435/dg14/5f7g16/bfdfdffffff7f77g28/7ff3ff77g19/dg216/9",
  "fbffffbbg27/dg35/bfbdbg25/bbffbg109/bf35fff9bdg10/7g15/bbbdbdg32/35bg15/bg15/5ff5fffff",
  "ffdffffffdf7g15/dfbdg11/7ff7ffdf5g12/7f3fffdfbff9ff77ffffbg123/7ffffffdfffdffffff7dg34",
  "/7ffff5g12/7g10/dfffff7g21/7g50/5g20/dg39/bg28/bbg17/bffb7g26/77ffffbg11/bfbf7f7g45/7f",
  "7g21/3fffbf3ffffbfffffbg18/3fb7fff9fff9g24/9ffffdg41/5bfbff3fdbfffffffffbbbffdg108/7fb",
  "fffffbffbffffff7g19/bfbg13/7ffff7g14/bfff7fbffffffff7g14/bfbg21/7g33/5fbdb9g14/7dfffff",
  "fffbfbfb7ffbg11/bfbg12/bg24/bg17/5ffffdg24/bffffbg17/d7ff5g14/5g22/dg15/dg17/5ff5ffff5",
  "g23/dg146/bg16/bbfbbg12/bfffbffffffbbfbfbbg13/bbg219/9ff7fffffdf9ffffffdg17/dffdfdffff",
  "fffff7ffd9fff9g18/bfffffbff7fffdg10/bbfffdbffffffffdg26/bfffbg10/7g20/3ff7bg12/bg126/"]

/-- Packed bitset 54 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask54 : Nat := sunMask% [
  "ffbg80/dfffffffdg12/bffdg450/dg18/bfffdg41/bg23/dg216/bffffffbg28/dg35/bfffbg25/bg113/",
  "bfbffff9g28/bfffbdg32/bg17/bg33/dg55/bg17/bg130/dfffdfffffffdg63/dg139/bg29/bg54/bg11/",
  "bg79/bfbffffbfffffbg18/bfbffffdfff9g24/9ffffdg41/dg18/bfbg122/bg28/bg33/bg29/bg87/bfbf",
  "ffffbg11/bg14/bg24/bg47/bffffbg36/dg22/dg36/dffffdg23/dg432/bffffffffdf9g29/dg36/bffff",
  "fbffffffdg10/bffffdfffffffffdg66/bg12/bg126/"]

/-- Packed bitset 55 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask55 : Nat := sunMask% [
  "ffbg80/dfffffffdg12/bffdg539/dg216/dg71/bffdbg25/bfffbg111/bffff9g66/bg17/bg72/dg16/bg",
  "17/bg130/dfffdfffffffdg63/dg139/bg47/bg36/bg11/bg75/bfffbg12/bg20/bffffbg76/bfbfffffbg",
  "125/bffffffffbg62/bg29/bg165/dg29/bg294/bbfbbg12/bfffbfffffffbfbffbg14/bg219/dffffffff",
  "df9g42/d9fffbg24/bg17/bffffdfffffffffdg66/bg12/bg126/"]

/-- Packed bitset 56 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask56 : Nat := sunMask% [
  "ffbg80/dfffffffdg12/bffdg435/dg14/dg64/bg23/dg288/bfffbg25/bg115/37fff9g66/bg17/bg15/7",
  "ff5g47/7ff7ffdf7g12/7g14/7g128/7ffffffdfffdffffff7dg34/7ffff7g12/7g10/dfffff7g21/7g50/",
  "7g60/bg47/bg30/77ffffbg11/bfffff7g47/7g25/bfbffffbg24/7fb7fffbg76/bfbff7g137/bg47/7g14",
  "/bg14/7g14/bg57/5fbdbbg24/bfbfb7ffbg11/bg57/5g29/bg294/bbfbbg23/bbfbfbbg14/bg219/dffff",
  "ffffdfdffffffdg35/d9fffbg24/bg22/dfffffffffdg41/7g20/3ff7bg12/bg126/"]

/-- Packed bitset 57 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask57 : Nat := sunMask% [
  "ffbg80/dfffffffdg12/bffdg435/dg14/dg64/3fff7g19/dg216/bfbg69/bfffbg25/bg113/bf35fff9fd",
  "g64/3g33/7ff7fffffffdffffffdf7g30/7ff7ffdf7g12/7f3g11/77g128/7ffffffdfffdfffffffdg34/7",
  "ffff7g12/7g10/dfffff7g21/7g50/7g60/bg47/bffbg27/77ffffbg11/bfffff7g73/bfbffffbg24/7fb7",
  "fffffffbg71/5fffffffdg15/dg119/bg47/7g14/bg14/7g74/bfbbg24/bfbfbfffbg11/bg57/5g29/bg23",
  "/7ff5g14/dg38/dg213/bbfbbg23/bbfbfbbg14/bg336/dg41/7g20/3fffbg12/bg126/"]

/-- Packed bitset 58 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask58 : Nat := sunMask% [
  "ffbbfdg13/eeeg18/aefffabefefefffffffffeefeeg15/ecdffeffefdea8fffffffffbf9dg114/bffbg26",
  "/afffffbffbffefffffeffbg20/afffffbffbfffffbffffffffeg116/bfffdffdffffffffdefeg17/8ffff",
  "f9ffffffffbeb9ffdffcg15/edcfffabbfffa9g10/bbfffffdfdg30/d9fff9fffffcffffffccf8f9dg20/c",
  "fag18/eff8f9ffb9ffdffdffffffffeffeg14/cfffff9ff8faffffffeffafafffefeg12/dfffffefbbfeff",
  "b9ffffffffaffafbg108/bfbfffbfffdg11/dg17/effffeag17/dg37/bbff9ffffffffdfddfffffffddg16",
  "/eeffefdffdcdeeffffdffdcdeeffeeg12/dffdddeefffffdedcg10/ddfbfb9fff9f9d9ffffffecfeg14/a",
  "fff89g13/9b9b9eefeeg19/eefffffffddg16/efffdfffdffffffdg17/a8fffffff8f8fefeffedfcfccffe",
  "g21/efffffffcg50/eeffeefffeeefffffffeeeeeeeeefeg12/efeeeeffffffffeeeffffffffefefffffef",
  "ffdffddffffffeceecg31/effcccfdfffdg14/eccceffffeffeeeg55/dffdffefffffdeffceg22/eeeffff",
  "ffffd9fffffffeffecg12/bg24/ebfffafffafafffffffbfbbbg29/effbaefffffffefbbbaffffffbg29/e",
  "fffefbfffaag12/efffeg13/bffffbeffffbffbg15/bfaefffdfff9ffffffefeg15/8cfffcdffff8eeffff",
  "ddbff9cceefcg12/efeffcfffffffdg10/bebg113/effffffffbffffffeeefeg17/bbffffaaeeffffffffb",
  "beeffeeg23/affffefffffffefefag37/cdffdcg12/dbbdb9cffedcg18/aebbbeffb99ffffffffabc9ffff",
  "9fdbff9dg11/dg13/9fffdbffff99ffffffdffddddfffddg18/bffffbffffdg13/bfffff9ff9f9ffffffdg",
  "17/effff8fffbfbffffffffa8ffcffeg25/affb9g10/b9f9g111/bffbbfffbfffffffffeg14/eaffaffffa",
  "aafffffffbbbbbeffeeeg15/aebbfbbbbfffaafffffffeabbaa9fffffbffbffffffffcdefeg13/ccg10/ee",
  "fffffcafafccefeg13/8fafeffebbfffff8afffffffefeceg109/9ffaff9dfdffffffffdefeg14/ccffffb",
  "ffaffffffffd8fdffdg17/effeffeefffffdfdffffffffaff8g11/ddg25/efffaafffecefffeffefffcfdf",
  "ffceg22/bafffceg121/"]

/-- Packed bitset 59 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask59 : Nat := sunMask% [
  "ffbffdg77/dg20/bffdg370/bg39/bbbfffb9g10/bbfffffffdg77/bg23/9ffbfffdffdg26/dfffff9ff9g",
  "40/bbfffff9ffffffffbffbfbg154/bg55/bfffbg111/bffffffffbg24/bfffbg103/bffffffff9g235/dg",
  "17/dg66/dffdg47/dg230/bg10/bg24/9g46/dg18/bfbg122/bg28/bfffffbg42/bg16/bg93/bg11/bffff",
  "fffffbff9g26/9g47/bffffbg18/bfffff9g11/dg22/dg50/bg134/bg69/bfbffbbfbfffbg10/bbfb9ffff",
  "fbffbffffffffdg68/bffffffbg238/dg30/bg47/bg127/"]

/-- Packed bitset 60 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask60 : Nat := sunMask% [
  "ffbffdg77/dfffffffdg12/bffdg437/dg31/9fffdg41/bg23/dg42/bffdg40/bg15/bg159/bg55/bbg112",
  "/bfbffffbg28/bfffbg85/dg18/9fffffffdg177/dfffdfffffffdg63/dg66/dffdg73/bg25/bg54/bg11/",
  "bg111/bffffffdfff9g24/9dfffdg41/dg18/bfbg122/bg28/bfffffbg42/bg102/bfbfffffbg11/bfffff",
  "fffdfffdg26/bfffffffffbg37/bffffbg27/dffffffffdg22/dg65/dg191/bbfbffbg13/bbfff9g17/dg1",
  "7/dg41/bfbfffffbg129/bffffffffdg27/dg53/dg10/bg14/dg30/bg48/bg126/"]

/-- Packed bitset 61 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask61 : Nat := sunMask% [
  "ffbffdg40/bg36/dfffffffdffbfffffffffbffdg150/bg35/bg218/dg31/dg48/ddfdg25/bg23/dg216/b",
  "fbg43/bg55/bg113/bfbdfff9fdfdg43/9bdb9g59/dg33/dg11/dfdg167/dg47/dg23/dg69/dg73/bg43/b",
  "ffbg33/bg11/bg86/bfffffbffbg17/bffffdfff9g71/dfffffffdg135/bg34/bg11/bbg104/bfbbg24/bf",
  "bfbfffbg11/bg12/dg36/bfffffffdffffdg24/bffffbg18/bffffffffdfdffffffdg37/bdg213/bbfbbg2",
  "3/bbfbfbbg14/bfff9g17/dg39/bg19/bfbfffffbfffffffbg238/dg206/"]

/-- Packed bitset 62 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask62 : Nat := sunMask% [
  "ffbffdg14/eg26/eg35/dffeffeg14/bffdg117/bg35/bffffffffeg32/bfffffbffffffffeg135/eg33/e",
  "bg23/dfffffbffffa9g10/bbfffffffdg51/9f9g21/dfbg18/effdfdffbbffdffdffffffffeg26/9faffff",
  "ffeffbfag26/bffffff9ffffffffaffbg212/bg14/dg37/dffffffdffdedg21/dfdefffffffedeg10/dffb",
  "fbbfffffbfbg44/bbfbg24/eg68/9f9ffffffeffdfcg104/efeeg23/effffffffefeg31/efeg33/efffecf",
  "ffffdg17/cefffffffefeg58/dg12/eg24/eeffffffffdg61/eg54/effffeg47/eg71/bffffffeg28/8fff",
  "fffdffff9g23/cg18/bg124/bffffffefeg26/ag11/bg29/affffefffffffeg61/bffbg32/bbg10/bfffff",
  "ffffbff9g37/9ffffffdffdfdg24/bffffbg18/bfffff9ffbfbg33/bfbffffffffabg161/bg43/efffffff",
  "fbbfbg23/bfffffffffbffffffffefbbfefffffffffbffffffffdfefeg35/eg21/bfffffbbffffffefffff",
  "ffffeg228/dg44/efffeg30/efffdeg121/"]

/-- Packed bitset 63 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask63 : Nat := sunMask% [
  "999fb9898f88ffffffc98ffccdcfcccd9f8f8f8fc89d8f8addffccc98f88a9ff8ccfffccfffffffd8f88af",
  "afaa898f888f8f88898f98fbfffb99fffdffffff89fffceffffe99fdff8dfff8d9fdfdfffffe89fdf8a9fd",
  "fcdffdf9fffffff9fff8abfffa8bfdf88ffff889fdf89999bf8b8989fffffff9898dfdcfed89998f8d8fc9",
  "998989ddfdcd8999dfafc98d8ffd89fffffff9898ffbabab898999ffaf89898989g18/8f8bfccdcfcc8fbb",
  "8fcfcffc999b99ffffee999b9fffffff8fff89fffffff98bf8afabaa898b888fcf88898ba8ffffffc9898a",
  "ffffffc9898eedcdcfcfd98fcdff8af9898addfdcec9cb8af9f98fefff8afffffff9f98aebabaec9898bg1",
  "2/99f9b989f98cg12/cdfdecaffbaf9fff99fffffffdfdcc89f98ff9f9ff8fff88fffffffff988efffeeff",
  "ffff8fff8899fd999d99f98d89f8ffffff8d89fccdcdfc8f99ff8f8ff99d89f8ffffffcdcdfcadc9fc9ffd",
  "fcfffffffd99f9afabfe9d99f98f8ff88df9f8f9f9bfa9cf88ffffffa9c98eedcdedffffffadcf8ff9cd88",
  "fdfddde9cf88edcdccbffd99fffffff9cbafffffffa9c988ffcf88a9f9b8fdddfdafaffaffffffa9cdfced",
  "cdfcafffffefcffcbbadf8fdfdfcb98df8efcffcbffdfdfffffff9fdfcabaffea98df8af8ff8a98df8ffff",
  "fffdcdecffffff89898ecddfccffffff8d8f88d98988ddfdcc898988a9cb8c8ffd88fffffff99988abbbae",
  "ffffff8f8f8f89898fffbfbfafafaaffffffafafeeffefeeafbfffafafaag12/bfafaaafffaebfffbbg12/",
  "afafaaefefeebfafaaffffff999ff9g12/89fdcccdddecc99fcf8dffcf9dbdc8ddfdcccdddccaffdccfffd",
  "c8fffffff9ddc8fbbfef8fddd8afffea89ffc9ffffff8b998affffffcdcfceddcdcf8b998f8d8f8a9fa98a",
  "ddfdce89898aadc9fe9ffdfbfffffffdedceffffff89898a8fefcf9989fag18/cdcfccfdcfcccddfcfcdcf",
  "ccdfdfcdddffddcdcfccfdffddg13/dcfccefffeecdcfcccfefccffffff99f9b9g12/89f98ccdfdcc89f98",
  "f8dff8899f9f8ddffcc89f9afefffefaffffafffffffdf98cabfbaa99f9b9dfffdda9f9c9fddffdedffccf",
  "ffffffddfccefffcceddfcfeddfccfddfdcfdffceedffccefffeeffffddg10/ccefffeeefdfedefdfccedd",
  "fccdddffdfdefcg13/cfcfcceddfcfcfcfdcddffccddffcfcdffcfffffffcffffcfffffffdcfdcffffffcd",
  "cfccdfcfcdcdcfccfffffffdddffffffffcdcfcccdcdcccdddcfcfcfccddddccddfdecddfdddfdedcccffd",
  "cefffffffdcdefffffffcdfdcccfdfcccdcdcff999b9c98df9ffffffc98d8cddcfcccf99cfed8f88d999a8",
  "ddfdfcd98988e9cffccffd88fffffff98988ebabeac98f88df8f88c98988bd99bffd8988ffffffad998fed",
  "cdccadf98fad8f89bd898afdfdfcad8988edcdccg18/bfabfaad8988efffccafc988g24/cfcfceaf9b9fcf",
  "cf899bfb88ffffcc8b8b88afff8c8fff88fffffffbfb99ffffff8b8b88cfffcc8b8b8899f9b989f98dg12/",
  "cdedccebfbaf8defc8b9e9c8dfffcc89fb89ffffff8ffda8g12/abebaacdefcc8fefa8ffffffbbffbb8d8f",
  "98ffffff898f9dcdcfdc89bf9fcf8f9999ff98ffffff8b8f98abff9f9fff99fffffff98f98abfffa899f98",
  "8f8ff8899f98ffffffc9a9a8ffffffaf898ccdedceabfbefeddf89998988fffdcc8f8988a9c98d8ffda8ff",
  "fffff98988ababaa89c9888f8f8889a9c8f9d9f9e989f8ffffffe989fcedcdfce999ffef8ffff989f8ffff",
  "ffe999f8e9cdfceffdf8fffffff989f8ebabfae999f8ef8ff8ef89f899d9ff89cb8fffffff89df8fcdcdcf",
  "89fb8fffffff99fd8fddfdcf89c98ff9cb8fcfffcffffffff9c98ffbebff89cd8f8fcfaf89c98f999fb9ab",
  "abaeffffff898d8ccdcdcc89998fcd8f88f98988ddfdcc898988abebae8ffd88fffffff98b88ffffff9989",
  "889f8fa8898988ffffff89899fffffff8989ffcdcddf89999fcdcfdfbbabbfffffff89cbbfa9c99f8ffd9f",
  "fffffffdcddfefefffddffdf8fcf9f89899fffffffcdf9c8g10/8ccdfdccc9f98fedffa8d9f988fdfdccc9",
  "f9cff9f99ccffd8g10/dcceffbaeebffaecfff88g114/"]

/-- Packed bitset 64 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask64 : Nat := sunMask% [
  "999fb9898f88ffffff898ffccdcfcc899f8f8f8f88998f8addffcc898f88a9ff8ccfffccfffffff98f88af",
  "afaa898f888f8f88898f98bbfffb99fdf9ffffff89fdfceffffe99fdff8dfff899fdf9fffffe89fdf8a9fd",
  "fc9ffdf9fffffff9fff8abfffa89fdf88ffff889fdf89999bf898989fffffff9898dfdcfed89998f8d8f89",
  "998989ddfdcd89999fafc98d8ffd89fffffff9898ffbabab898999ff8f89898989g18/8f8bfccdcfcc8f9b",
  "8fcdcffc999b99ffffee999b9fffffff8fff89fffffff98bf8afabaa898b888f8f88898ba8ffffffc9898a",
  "ffffffc9898ecdcdcfcf998fcdff8af9898addfdcec9898af9f98fcffd8afffffff9f98aebabaac9898bg1",
  "2/99f9b989f988g12/cdfdecaffbaf9fff99fffffffdfdcc89f98fb9f9ff8fff88fffffff9f988efffeeff",
  "ffff8fff8899f9999d99f98d89f8ffffff8d89fccdcdfc8f99ff8f8ff99d89f8ffffffcdcdfcadc9fc9ffd",
  "f8fffffffd99f9afabfa9d99f98f8ff88df9f8f9f9bfa9cf88ffffffa9c98eedcdedffffffadcf8fb9c988",
  "fdfddda9cf88edcdccbffd99fffffff9c9afffffffa9c988ffcf88a9f9b8fdddfdafaffaffffffa98dfced",
  "cdfcafffffefcffcb98df8fdfdfcb98df8edcffcbffdf9fffffff9fdf8abaffaa98df8af8ff8a98df8ffff",
  "fffdcdccffffff89898ecdddccffffff8d8f88998988ddfdcc898988a9c98c8ffd88fffffff99988abbbaa",
  "ffffff8f8f8f89898fbfbfbbafafaaffffffafafaeffefeeafbfffafafaag12/bfafaaafffaebfffbbg12/",
  "afafaaefefeebfafaaffffff999df9g12/89fdcccdddec899fcf8dffcf999dc8ddfdcccdddccaffdccfffd",
  "c8fffffff99dc8fbbfef8f9dd8afbfea89ffc9ffffff89998affffffcdcdceddcdcf89998f8d8f8a9f898a",
  "ddfdce89898aa9c9fe9ffdfbfffffffdcdceffffff89898a8f8f8f9989fag18/cdcfccfdcfcccddfcfcdcf",
  "ccdddfcdddffddcdcfccfddfddg13/dcfccefffeecdcfcccfcfccffffff99f9b9g12/89f98ccdfdcc89f98",
  "f8dff8899f9f8ddffcc89f9afefffefafffbafffffff9f988abfbaa99f9b9dfffdd89f989fddffdedffccf",
  "ffffffddfccefdfcceddfcfeddfccfddfdcfdffceedffccefffeeffffddfffffffdffccefffeeefdfedefd",
  "fcceddfccdddffdfdcfcg13/cdcfcccddfcfcfcfdcddffccddffcfcdffcfffffffcffffcfffffffdcfdcff",
  "ffffcdcfccdfcfcdcdcfccfffffffdddffffffffcdcfcccdcdcccdddcfcfcfccddddccddfdecddddddfdcd",
  "cccffdcefffffffdcdefffffffcdfdcccfdfcccdcdcfd999b9c989f9ffffffc9898cddcfcccf998fcd8f88",
  "d999a8ddfdfcd98988e9cffccffd88fffffff98988ebabaac98988df8f88c98988bd99bffd8988ffffffad",
  "998fedcdccadf98fad8f89bd898afdfdfcad8988edcdccg18/bfabfaad8988efffccaf8988g24/cfcfce8f",
  "9b9f8f8f899bfb88dfffcc8b8b88affb8c8fff88fffffffbfb99ffffff8b8b88cfffcc8b8b8899f9b989f9",
  "89g12/cdedccabfbaf8def8899e988dffdcc89f989ffffff8ffda8g12/abebaacdefcc8fefa8ffffffbbbf",
  "bb898f98ffffff898f9dcdcfdc899f9f8f8f9999ff98ffffff898f98a9ff9f9fff99fffffff98f98abfffa",
  "899f988f8ff8899f98ffffff898988ffffff8f898ccdcdceabfbaf8d9f89998988fffdcc898988a9c98d8f",
  "fda8fffffff98988ababaa8989888f8f88898988f999f9e989f8ffffffe989fcedcdfce999ffed8ffff989",
  "f8ffffffe999f8e9c9fceffdf8fffffff989f8ebabfae999f8ef8ff8ef89f899d9ff89c98fffffff89df8f",
  "cdcdcf89f98fffffff99f98fddfdcf89c98ff9c98fcffdcffffffff9c98ffbebff89c98f8fcfaf89c98f99",
  "9fb9ababaaffffff89898ccdcdcc89998f8d8f88f98988ddfdcc898988abebae8ffd88fffffff98988ffff",
  "ff9989889f8fa8898988ffffff89899fffffff8989ffcdcddf89999fcdcfdfbbabbfffffff8989bfa9c99f",
  "8ffd9ffffffffdcddfefefffddfddf8f8f9f89899fffffffc9f988g10/8ccdfdccc9f98fcdffa8d9f988fd",
  "fdccc9f98ff9f99ccffd8g10/dcceffbaaebfbaacfff88g114/"]

/-- Packed bitset 65 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask65 : Nat := sunMask% [
  "9fbg39/bfcfcfffffdg31/afffefdfefefbfffffcfcfdfffffff9g11/eg26/dg17/dg19/aaffffb8ffdfff",
  "fffffcffdg128/afaffedfdffdg12/bfdfbfffffeeg26/afffffffaa8fafaf9fcfadffefecffffffffd9fb",
  "ffffffffbg23/dddg16/ddg25/dff9g14/9ffffdffffdg13/dg26/dcg29/eag12/dffffffffddd9fffffff",
  "d9g10/abg20/bfddg16/cdg17/bffffebg26/bfdf9bffffffafefaeffddfdg14/cdcffffdddffffffffcdf",
  "cg15/bag10/d9fffff8feffdfcg18/eg23/bffdfffffffcg11/cg23/eaffdffbf9ffdefddfcg45/bafffff",
  "eeg10/eeg18/bfffeeffffffffefafefffeg19/efffeeg40/eeg18/effffeefffefffffefffffffbfbg15/",
  "affffedfddg17/dg17/dfcg17/ag12/eg29/efefeeg20/ebefffffeeffffffffeffeg14/efeeg12/efefeg",
  "251/dg17/dffffffeg29/eeffffeefffffffdfdffffffedffffdg20/dffdg16/efdfffeg27/eg26/dg53/e",
  "g48/eg11/dffffbg10/bfdg20/9bfdffdg29/bfffffffbdfffdfdfffffdffddfbfffffffdf9bg30/bfefaf",
  "fffffcg30/bfeffag10/dfefcfccg42/bffbafffffeeg36/efefefefffefefeffe9fffff9g20/dg16/edff",
  "fffffdg30/bfebfadfefffffeffdg12/9g13/eg25/9g33/afbeffffff8fbf9fafag27/afabfedg19/dbfff",
  "ffffcg30/afeffaafebffafeg17/d9fbffffffefabfeffddfdg14/ddg17/dfcg14/abfaefeffeeg11/efcf",
  "fcffffffbfdbbfffffffafffafffdddg13/bffdfffffdg10/dfcg15/efffffebffefffafafefafefcfffff",
  "fffdffffbfffffffefefeeffffdg33/efeeg14/abaag14/afadefefeeg117/bfbg11/eg21/bfffffdfdg11",
  "/cg17/efffffeefffffeg119/"]

/-- Packed bitset 66 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask66 : Nat := sunMask% [
  "9g83/afffffdfffffbfffffcg23/eg65/bfffff8g11/cg131/efbffedffffdg23/eg26/bffffffffacfbff",
  "fdfdffffffffeg20/bg23/dfdg17/dg28/bg14/9g51/cg30/bg22/df9g19/abg22/dg17/dg23/ebg38/efe",
  "feefffffdg22/ddffffffffcffcg16/eg17/cg25/eg23/bg10/cg11/cg23/eafffffbfffffeg50/befffff",
  "eeg10/eeg18/bfffeeffffffffefefefffeg85/eg15/efffffffbfbg15/bffffeg102/efffeeg21/bfffff",
  "feeffffffffeg17/efeg13/efefeg251/dg17/dg43/efffffffdfdfffffffdffffdg23/dg16/efdfffeg27",
  "/eg129/eg29/dg20/bffdg40/bdg11/dfffdg45/efeffffffcg32/effag14/dfceg42/bfffefffffeeg38/",
  "efffefffefeffffeg44/effffffffdg36/dfefffffeffdg26/eg69/8fbfffafag27/efefffdg19/dg39/ef",
  "effeefefffefeg53/dg20/cg18/efeffeeg11/efdg25/efffffdg13/bg21/cg15/efffffebffffffffbfef",
  "efffdg284/eg24/efffffeg119/"]

/-- Packed bitset 67 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask67 : Nat := sunMask% [
  "9g83/bfffffdfffffbfffffcg11/9g11/eg65/afffff8g143/afbffedg17/bfdffffffffeg26/bffffffff",
  "bffbfff9fdffdfffffeffffffffdbfbffffffffbg23/dfdg17/dg28/bg14/9g23/dg27/dg30/ag22/dg21/",
  "abg20/bfdg17/cg23/ebg28/dfdbffffffefefeeg20/cfcfffffddffffffffcffcg15/beg17/cg25/eg23/",
  "bg22/cg24/ag10/defdffeg126/eg45/eg19/eg15/efffffffbfbg15/affffeg72/eg29/efeg25/eg15/eg",
  "17/efeeg12/efefeg251/dg17/dffffffeg29/effffffefffffffdfdfffffffdffffdg40/efdfffeg157/e",
  "g11/dg38/bffdg32/bffffffffdg11/dfffdfffffffffdfdbg32/efeffffffcg32/effbg12/efcfceg46/e",
  "fffffeeg38/efffefffefeffffedfffff9g37/eg39/bfebfbdfefffffeffdg12/9g13/eg69/9fbfffafag2",
  "7/afabfeg20/dbg38/afeffbafebffafeg18/bfbffffffffbffeg20/dg20/dg18/efffffeg11/efdffffff",
  "fffbffbffffffffafffefffffdg35/cg15/efffffebffffffffbfefefffcg228/bfbg33/bfffffffdg11/e",
  "g17/eg132/"]

/-- Packed bitset 68 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask68 : Nat := sunMask% [
  "bg41/bfeg39/bfffffffefffbfffffffeg48/dg17/dg19/afffffbfffdg11/dg128/efffffdg17/bg53/9g",
  "20/9fbffffffffbg25/dg16/ddg25/dff9g14/9ffffdg77/ag12/dg10/dg20/abg20/bffdg40/ebg26/bff",
  "fdbffffffafefeefffffdg14/edcg15/edfcg16/eg11/dfffffcg25/eg23/bg47/ag11/effdg174/eg19/e",
  "g15/efffffffbg17/bg26/dg17/dg19/ag12/eg29/efefeeg20/efeg15/eg17/efeeg12/efefeg276/eg29",
  "/effffffeg16/edffffdg23/dg16/efdg161/eg124/bg30/bfefeffffffeg30/bfeffbg12/efffeeg46/ef",
  "fffffeg36/efefefefffefefefffdfffffdg20/dg16/edfffffffdg32/efffdfefffffeffdg12/9g13/eg2",
  "5/dg43/8fbfdfafag27/afabfeg62/effbbffbffafeg18/9fbffffffefbbfffffdg17/dg17/dfeg18/efff",
  "ffeg11/effffeffffffbffbg12/effffddg22/dg12/cg15/efffffebffffffefbfefefffeg228/bfbg11/e",
  "g21/bg19/eg150/"]

/-- Packed bitset 69 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask69 : Nat := sunMask% [
  "9g83/afffffdfffefbfffffffcg86/afffffbg144/afefffffdg15/bfdg47/efff9fcg20/bffffffffbg23",
  "/dfdg17/dg25/dffbg14/9g82/ag22/dg21/abg64/ebg26/bffffbffffffafefeefffffdg14/cfcg15/cff",
  "cg16/eg11/dfffffcfeg23/eg23/bg10/eg11/cg23/eafffffbfffffeffffeg45/beg17/eeg18/bfffefff",
  "ffffffefefefffeg85/efffffefffffffffefffffffbg17/bg46/eg17/ag12/eg29/efffeeg29/efffffff",
  "feffeg14/efeeg12/efefeg251/dg17/dg36/effffffefffffffdfdfffffffdffffdg23/dg16/efdg161/e",
  "g50/bffdg41/dg15/dg12/bg32/efeffffffcg32/effag16/ceg46/effffffeg36/efefefefffefefffffd",
  "g43/effffffffdg36/dfefffffeffdg12/bg13/eg69/8fbfdfafag27/afabg22/dffffffffcg30/afeffaa",
  "febffafeg20/bffffffefbfffffdffdg14/dg20/cg18/effffeg14/dffeffffffbg15/efffdfdg35/cg15/",
  "efffffebffffffefbfefefffcffffffffdg22/dg51/bg17/bffdg197/effffffeg125/"]

/-- Packed bitset 70 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask70 : Nat := sunMask% [
  "99bff9g12/ebaffecdfffdg12/9deffffdfffcffffffabfffeg14/afffbfbffbbdaff89fbff989eff8ffff",
  "ff9g11/affffeeg17/dffdfffffffeffffffaffdg19/abffffbaffdf88ffff98ffdf9g126/efbbfecdffdd",
  "g12/99fb9fffffeeg25/bbbfaffbfbbfdbb898fffa98dbba8ffffffd9f9fbfffffffbbbaeefffeg14/9ff8",
  "g14/dfd9g14/bff9effbbbfedb98bg12/9ffff99g17/cffffdg31/bg21/ag12/8ffff99bfff9fdbff99ffd",
  "fbffffffefabg20/9dedg14/afe9fcg15/bffbfbbffbdbbf9g18/b9ff9bffffffabebaeedfdedg14/edcff",
  "dfdddffffffedeffcg13/bebag15/ef8deff9b9g18/efffffedfdg14/bbfdg14/eg25/bg15/a9bg113/bff",
  "fffffbbffffffafaffeg36/afffeeg22/bbffffffffafabffffffb9fffbg12/bbffffcdfdeg13/bdfdcfff",
  "ffefffffffaffddg25/bffddbafffebg24/efeffeffffeg15/efefffffeg27/efeeffffffefffeeefefeff",
  "feg21/efefeeffffcdg16/dg14/dfffdg14/efceffffffefeffeefefcdffffffdffffdg18/cffdfdg12/df",
  "fdfffffffdffffffeg20/dfeg12/dffffdeffdg26/efffeg23/eeg36/efffeg11/eeddfffdg22/edg13/df",
  "fefddffeg37/efffecdfffeg16/dg32/dffdffdffffdffffffffedfcg14/edg13/cefffffcfedfff9ffffd",
  "9g11/bffbg20/9f9bfddfdfffffffff9g17/bf99ffffffffdffffdfff9fd9f99g11/bbffffffafbfafffff",
  "eg13/bfefaffffffeffffffefefeeg18/bfbffbg12/afefaag24/efffcg17/cfffffccg36/afbfc8cfffcf",
  "fbbfc89bfffb9bf9g14/effdg14/bbe9ffdffffdg30/bffbfbefeffc8ffff9fffffffbfffb9dff9fffffff",
  "afafffeg17/d9ff9g13/abff9g17/dffffffbadbf988faff98fbf98g18/afabfeeg18/9e9g14/a9ebg22/b",
  "bfbbffffb8faff999a9f8f9fff9f9f9fbfffffffbbbfeedfdfdg13/9f9g14/edfdfcg13/bb9faffbbfbeff",
  "bfaffffffefbff8b9ffffbbfbbfffffffabffaffdffcg20/dfdfffffffff9eb8g14/bebcffffbffaffdafb",
  "fefafafeg117/99f9ffffffffabfbffdg17/bbfbg14/abfbg27/dffffefffff8ffdg11/9dg11/aeg18/ddf",
  "98ffdfdccfffffffbffbeg15/dcffffbbfffffeeffffeg115/"]

/-- Packed bitset 71 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask71 : Nat := sunMask% [
  "9fbg21/dg17/bg37/bfffbfbg15/dg11/9g77/bfffffbfffffdg143/ddg16/b9g35/bfffffffffbffffffd",
  "ffffdfffffdfffffff9f9fbfffffffbbg22/9ffdg14/dfddg14/bg11/df9g14/9ffffdg18/dg58/bg23/df",
  "ffffffffdg10/bbg20/bffdg17/dg22/bbg26/b9ffdbffffffbbfbfffdfdg17/ddffffdddfffffffdfffdg",
  "13/bfbg18/dffffdg44/bbg42/bg237/bbg16/bbg520/dffffdg37/dffffdg104/dffdffffdg41/dffffff",
  "dffdg121/bg74/bffbg46/dg17/dfffffddg41/ddfffffffffdddfffff9bg19/dg17/dffdffffdg30/bffb",
  "fbfffffdfffffdfffffffbffff9dg35/9ffdg43/bdbfffffbfffdfffdg19/bfbbg21/dfbg40/bbfbbfffff",
  "ffbg14/dfdfdg15/dfdg15/dfdg15/dfdfdg41/dffffffbbfbffffffffbbfffffdffdg22/dfffffffffdff",
  "dg22/bg134/bdg11/bg22/bbg47/dg13/dg11/9dg34/bdfffffddg27/ddg133/"]

/-- Packed bitset 72 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask72 : Nat := sunMask% [
  "9fbff9g18/dffffdg12/bg17/bg23/bfbffbfffff9ffbfffdffff9ffffff9g35/dg17/bg23/bg17/dg137/",
  "ddfffdg12/99ffbg32/bfffbfffffffdfffbfffffdg119/dg77/bg18/dffff9ffbfffdffdg32/9ffdg14/b",
  "ff9g22/bbfffdbbg164/bbg182/bbg48/bg27/bbffffffffbfffffffffbbfffbg19/dfdg15/dfdg14/bg32",
  "/dfbfffffbg438/ddg27/dg13/dg73/dg53/dfdg15/dg13/dfffffffffdffffffffdg38/9g35/9bg17/bff",
  "ffbbg11/bbg34/bg39/bffbg16/bbg92/bff9fffffffbbff9ffffff9bg19/dg17/dg38/bffbfbfffffdfff",
  "ff9g12/9dg34/ddffbg44/dbfffffbfffdfbfbg44/dfbg14/bffbg22/bbfbffffffffbff9g13/dfdg15/df",
  "dg15/dfdg15/dfdg44/bfffffbffbbg52/bbg22/bfffffdffffffbg121/bffbg32/bbfbg14/bffbg27/dg1",
  "3/dg11/dg33/dfdg35/dffffffbg127/"]

/-- Packed bitset 73 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask73 : Nat := sunMask% [
  "9fbg21/dg17/9g41/bfbg11/bg339/dg13/bg66/bfffff9g19/dg77/bg23/9ffbffbdg14/bg20/9ffdg40/",
  "bbffbffbg20/bffffbfffffffffbfffffffdg15/dg19/dg15/bg19/dg108/bg115/bffffffffbffffffffb",
  "g68/bffffffffbffbg24/bg26/dg199/dg35/dg35/dffffffdffffdg21/dfdg12/dffdg55/dg231/dg55/d",
  "g15/dg23/dg121/bffffffffbg68/bg17/bg90/bfbg11/bffffffffb9ff9g17/dg56/bffffbg11/9g11/b9",
  "g82/bffbfffffbff9ffbff9g113/bfff9fbffffffffbbfffffdg17/dg34/b9fbffbbfbfffbg10/bffbbfff",
  "ffbffbffffffffbg68/bg14/bg119/bffdffffffffbffbg20/bffbg56/bffdg11/dg206/"]

/-- Packed bitset 74 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask74 : Nat := sunMask% [
  "bfbg39/bfeg35/afffbfffffffefffffbfffbfeg336/9fbffffffffbfeg23/cg16/ddg17/dfffffffeff9e",
  "g13/9ffffdg18/eg58/ag18/9ffff9ffffff9g11/efabg20/bffdg41/bg26/bfffdbffffffafebefffffed",
  "g14/eddg15/effcg15/beg17/cg25/eg83/efbg175/eg35/efffffffbg17/bfffffeg20/dg17/dg72/eg15",
  "/efefffffeg27/efeeg14/efeg276/eg36/eg16/edffffdg23/dg16/efdfffeg100/dffdffffdg27/dg20/",
  "dffdg121/bffffffafbfffffffeg13/bfefeffffffeg10/eeg18/bffffbg12/afffeag90/eg13/bffbbfff",
  "ff9g20/dg17/dffdffffdg30/bffffbg11/dg12/9g13/efffeg21/dg43/afbfdfffag27/afabg40/eg24/b",
  "fbbfffffffafff9ffbf9fffffffff9fbffffffffbbffeffdg17/dg17/dg16/bbfbffffffeg11/efbffafff",
  "fffbffbffffffffafffeg28/dg12/cg15/effffffbffefffefffffefafeg228/9g35/bg19/eg150/"]

/-- Packed bitset 75 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask75 : Nat := sunMask% [
  "ffbffdg14/afffffffcdg10/ecffefdfffffecg10/eeg14/afcdffbfffffefcfffffffffafddg108/9ffff",
  "ffff9g11/deg13/afffefbfebefdfffeg11/eg15/afefffbbffffa9ffffffffafabeg115/dff9dbffffffd",
  "fbfefefffefffffffcfffcaffefcbg15/dcg16/dcffffbffffa9g19/dg18/eg11/9ffffbg39/df8g18/bff",
  "df9ffb9ff9g11/afebffcffdffffffffcffffb9ff9fbg14/edfeg20/bbfffff9ffffffffaffbfaffffffbf",
  "fffbffffffefebcfffffedffffffbfffffffeddg15/efccg15/befffffffffebcg16/dg98/bffdg26/efff",
  "eg17/efffffeeg50/efeg37/efffeeg22/eg43/dg17/9ffdffeg11/affffffffdf9fffdfcfffffffffdg19",
  "/eg18/bg33/efffffffefffeeffefefffffefffffffffeffeg14/efeeg42/efefcfffffcdffffffefffeef",
  "fffcdffffddg11/dg14/efccffffffffefeg13/dffdfdg21/dcdg12/dffdfdfffffdg10/eg17/ecfffffff",
  "ffdg12/cg29/eg11/eeg10/eeg10/eeg28/efffffffefffeedffffdg22/ddg10/ddffffcddfffcg30/dg22",
  "/eefffffffffdffffffffcfffffcffdfdffffffcfffffdffdfddffdfdfffffffffdfeg15/dg23/dg121/bf",
  "fffffafbfffffffefffffffbffffbbfefebfffffeg10/eeg18/bffffbffffefffffffafffeag36/effffbg",
  "23/eg26/bbffffffffafbfffbffffd9ff9g14/dffdffffffff9ffffbbff9f9dffffdg30/bffffbg18/bfff",
  "ff9ffffbffffffffefffeg11/effff99ffff9g44/bg24/bfbffffffafabg14/eg10/bg14/eg23/bbfbg12/",
  "afabfafff9fffff9fbffffffefb9ffeffdffffffffeffffffffdg17/dfeg14/b9fbffffffffbdffffffffe",
  "fb9faffffffbffbffffffff9fffcg19/dffdcfdffdg10/efcg15/efdffffbffffffcfffffffbfeg228/ddg",
  "11/dg13/efffeadffbcffffdccg10/dcg16/effffbffffffeg121/"]

/-- Packed bitset 76 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask76 : Nat := sunMask% [
  "ffbg37/efffefdg33/bfcg21/efdg334/9fbffffffdfbfeg13/effffaffffcg16/dcg17/dffffbfffff9g1",
  "9/dg18/eg11/bffffbg41/9g18/bffff9ffffff9g11/efebg14/effffb9g44/bg14/affffbffffffbffffb",
  "ffffffefebefffffedffffffbfffffffeddg15/effcg16/efffffffffebcg118/dg146/effffeg84/bffdf",
  "feg11/effffffffdfffffffefffffffffdg19/eg52/eg15/efeg15/effeg16/eeg161/dg23/dg29/cg52/e",
  "g11/eeg11/eg10/eg29/eg11/eedffffdg23/dg16/efdg77/cffffffffdfdffffffefffffdfffffdffffdg",
  "27/dg23/dg121/bffffffafbfffffffefffffffbffffbbfefeffffffeg10/eeg18/bffffbg12/afffeag36",
  "/effffbg50/bbffffffffafbfffffffffdg38/dfffffffdg54/bfffff9g13/efffeg11/efffffdg49/bg33",
  "/efeg41/eg39/efeg12/9fbffffffffb9ffeffdffffffffeffffffffdg17/dfeg14/bdfbg18/efb9faffff",
  "ffbffbffffffff9fffcg25/dffdg12/cg22/bffffffefffffffbfeg228/dg26/effffadffbg19/eg150/"]

/-- Packed bitset 77 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask77 : Nat := sunMask% [
  "ffbffdg34/ecffefdfffffedg10/eeg16/cdffbfffffefeg11/ddg330/dg11/dfbfefefffefffffffcfffc",
  "fffefcg17/cg17/dffffbffffe9g19/dg18/eg16/bg41/bg23/9ffffffdg11/effbffdffdffffffffcffff",
  "f9ff9g19/eg20/bbfffff9ffffffffaffffbg21/bg22/eddg15/effcg15/befffffffffebcg115/bg149/e",
  "fffeg23/eg61/bffdffeg11/affffffffdfdfffdfdg48/bg33/eg15/efeg15/effeg14/efeeg42/efefeff",
  "fffcdg16/ddg17/dg14/efccffffffffefeg13/dffffdg21/dfdg12/dffdfdfffffdg29/cfffffffffdg42",
  "/eg12/eg10/eg49/effffeg46/efffffeg64/dffffffffefffffdffdffffffffcfffffdffffddffffdg11/",
  "eg15/dg23/dg121/bffffffafbfffffffefffffffbffffbbfffeg17/eeg18/bffffbffffefffffffafffeb",
  "g36/eg28/eg26/bbg10/bg12/dg17/dffffffffdg10/ddffffdg60/9g17/eg11/eg55/bg132/9fbfffffff",
  "fb9ffeffdffffffffeffffffffdg19/eg14/b9fbfffffffffdffffffffefb9faffffffbffbffffffff9fff",
  "cg25/dffdg10/efcg15/efdffffbffffffefffffffbfeg228/ddg11/dg13/efffeaffffcffffdcdg11/eg2",
  "8/eg121/"]

/-- Packed bitset 78 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask78 : Nat := sunMask% [
  "ffbffdg14/ag23/efffffffeg29/edg20/bffdg108/bffffffffbg35/bg41/bfffffbg132/dfffffffffbf",
  "efefffeg15/eg19/cg16/dcffffbffffa9g19/dg18/eg58/9g18/bffffdfffbffdg14/bffcffdg19/bg17/",
  "eg27/9ffffffffaffbg24/dg21/edg16/efccg15/bg10/efcg115/bg29/eg27/eg119/eg64/dffeg20/df9",
  "fffdg84/eg15/eg20/eg16/eeg44/efcfffffcdg35/dg16/ccffffffffefeg18/dg22/cdg17/dg16/eg17/",
  "ecg22/dg29/eg23/eg49/effffedffffdg22/ddg53/dg48/cffdg19/dg17/eg15/dg145/bffffffffbffff",
  "fffeg15/effbg16/eeg18/bffffbffffefffffffafffeg66/eg26/bbg10/bg12/dg14/dffdg17/dfddg65/",
  "9ffffbg12/eg22/bg171/bg16/bbg43/eg14/bbfbg20/bbfeffffffbffbg12/eg25/dg15/eg22/bffffffe",
  "g238/dg55/eg21/bg128/"]

/-- Packed bitset 79 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask79 : Nat := sunMask% [
  "g40/efffefcg41/efffffdfffffffffefdg235/afebg14/efefffbffbg40/efffffebffffffffafebg10/b",
  "9eaffffffdfbfceg17/affffcg17/cfefffeag10/dfffffffcff9g14/9ffffdg30/bffffbg24/efffc8g10",
  "/d9g18/bffdd9ffffff9fafffffffffcfe9fffffdffffffffefafff9ffdg35/dffffebg14/ag11/bfffdbf",
  "fffffafefeefffffdffffffbfffffffeddg15/eddcbg25/e9cg31/bg23/bg23/bg14/dffffffffbg13/bdg",
  "10/effeg33/beg19/bffffbffffffffbffbffffeg13/afabeg37/effffeg42/effffeg36/9ffdfdg12/eff",
  "ffffffdffdffdfcfffffffffdfcg15/df9g30/efffeeffffffefefeeg20/efeg18/eg298/eeg11/eg10/eg",
  "19/efffeeefffefffffffefffeedffffdffffeg18/dg11/effffefdg17/eg40/dg18/cfffccfffdddfffff",
  "fefffefdfffcg19/efffeefffffffffdg12/efffffffeffdcfffffffffbg11/bg17/bffffffbg34/bfffff",
  "fbg16/bbg10/afeaffffffafbffffffffdffffffbfbffbbfefeffffffcg30/bfeffag12/bfffe8g36/efef",
  "ebbffbeg19/bfffeeg18/efefefffffffafafffdfffffcg20/dffffffffefeffeffedfffffffcg12/eg17/",
  "efeffecfeg21/8fafdeffffffffeffdg12/efefffdfffdg19/bfffddg18/8fbfdg19/cffbfaffffffafabe",
  "g13/effffbg11/cffffffffefffffffe8g14/efea8febefffffffaffbf9ffffffeff9faffffffefb9fffff",
  "dffffffffeffffffffdg17/dfeg18/effffeeg11/efb9faffffffbffbefffffffdfffcffffddg13/dffdcf",
  "dffdg12/cg16/dffffebffdfffcfffffffbfefcg19/effdfcffffdfffffffefefeefffffffffdfdfffffff",
  "fefeeffffecg18/bfag159/effffadffbg19/cg17/dfffffeeg125/"]

/-- Packed bitset 80 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask80 : Nat := sunMask% [
  "g46/eg47/dg11/dg235/eg23/bg73/bffbffffffdfbfceg22/eg17/dg25/cff9g19/dg77/bg21/ddbfffff",
  "fffbg11/e9g20/bg43/ebg26/bffffbffffffafefeefffffdg14/eg17/edfcg27/dcg55/bg47/bg13/bdg4",
  "7/bg42/eg13/efffeg85/effffeg39/dg104/efffeeg41/eg322/eg19/efffefefffeg11/eefffffdg23/d",
  "g16/efdg77/eg83/eg50/bg41/bg17/bg10/bffbffffffafbg21/bfefeffffffcg30/bfeffag12/bfffeag",
  "45/beg43/efefefffffffefag30/dg16/effffffffdg32/effedfeg21/bfbg11/effdg66/8fbfdg24/bfff",
  "fffafabg31/cg32/effa9ffbffffffffaffbfbg11/bffffffefb9g43/eg18/effffeg14/b9faffffffbg15",
  "/cffffddg22/dg12/cg21/ebffffffefffffffbg23/effdfdffffdg22/dfdffffffffefeg241/eg125/"]

/-- Packed bitset 81 in the quad geo3r00neg y certificate. -/
noncomputable def certificateQuadGeo3R00NegYMask81 : Nat := sunMask% [
  "g44/efdg41/eg15/efdg334/bfbffffffdfbfcg23/cg17/dg25/eff9g19/dg77/bg21/df9g18/efebg20/9",
  "g43/ebg26/bffffbffffffafefeffffffdg14/eddg15/edfcg26/ebcg103/bg14/dg47/bg42/eg13/afabe",
  "g85/eg41/9ffdg23/dg17/dfcg17/bg42/efefeg21/efeg18/eg311/eg10/eg19/efffefefffeg11/eefff",
  "ffdg23/dg18/dg77/cg23/dg62/dg121/bffffffafbg21/bfefeffffffeg30/bffffbg12/bfffeag90/eg1",
  "1/efbg48/dfffffffdg60/bg13/eg21/dfffdg43/afbfdg22/bfbffffffafabg40/eg23/effbbg11/affbf",
  "bfffffffffbfbffffffefb9fffffdg17/dg17/dfeg18/efffffeg13/b9faffffffbffbg12/cg22/dcffffd",
  "g12/cg21/ebffffffefffffffbfeg261/dffbg19/cg150/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R00NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R00NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R00NegYMask2
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := (sunMask% ["g3240/"])
private noncomputable def m5 : Nat := certificateQuadGeo3R00NegYMask3
private noncomputable def m6 : Nat := certificateQuadGeo3R00NegYMask4
private noncomputable def m7 : Nat := certificateQuadGeo3R00NegYMask5
private noncomputable def m8 : Nat := (sunMask% ["g3240/"])
private noncomputable def m9 : Nat := certificateQuadGeo3R00NegYMask6
private noncomputable def m10 : Nat := certificateQuadGeo3R00NegYMask7
private noncomputable def m11 : Nat := certificateQuadGeo3R00NegYMask8
private noncomputable def m12 : Nat := certificateQuadGeo3R00NegYMask9
private noncomputable def m13 : Nat := certificateQuadGeo3R00NegYMask10
private noncomputable def m14 : Nat := certificateQuadGeo3R00NegYMask11
private noncomputable def m15 : Nat := certificateQuadGeo3R00NegYMask12
private noncomputable def m16 : Nat := certificateQuadGeo3R00NegYMask13
private noncomputable def m17 : Nat := certificateQuadGeo3R00NegYMask14
private noncomputable def m18 : Nat := certificateQuadGeo3R00NegYMask15
private noncomputable def m19 : Nat := certificateQuadGeo3R00NegYMask16
private noncomputable def m20 : Nat := certificateQuadGeo3R00NegYMask17
private noncomputable def m21 : Nat := certificateQuadGeo3R00NegYMask18
private noncomputable def m22 : Nat := certificateQuadGeo3R00NegYMask19
private noncomputable def m22c0 : Nat := certificateQuadGeo3R00NegYMask20
private noncomputable def m23 : Nat := certificateQuadGeo3R00NegYMask21
private noncomputable def m24 : Nat := certificateQuadGeo3R00NegYMask22
private noncomputable def m25 : Nat := certificateQuadGeo3R00NegYMask23
private noncomputable def m26 : Nat := certificateQuadGeo3R00NegYMask24
private noncomputable def m27 : Nat := certificateQuadGeo3R00NegYMask25
private noncomputable def m28 : Nat := certificateQuadGeo3R00NegYMask26
private noncomputable def m29 : Nat := certificateQuadGeo3R00NegYMask27
private noncomputable def m30 : Nat := certificateQuadGeo3R00NegYMask28
private noncomputable def m31 : Nat := certificateQuadGeo3R00NegYMask29
private noncomputable def m32 : Nat := certificateQuadGeo3R00NegYMask30
private noncomputable def m33 : Nat := certificateQuadGeo3R00NegYMask31
private noncomputable def m34 : Nat := certificateQuadGeo3R00NegYMask32
private noncomputable def m35 : Nat := certificateQuadGeo3R00NegYMask33
private noncomputable def m36 : Nat := certificateQuadGeo3R00NegYMask34
private noncomputable def m37 : Nat := certificateQuadGeo3R00NegYMask35
private noncomputable def m38 : Nat := certificateQuadGeo3R00NegYMask36
private noncomputable def m39 : Nat := certificateQuadGeo3R00NegYMask37
private noncomputable def m40 : Nat := certificateQuadGeo3R00NegYMask38
private noncomputable def m41 : Nat := certificateQuadGeo3R00NegYMask39
private noncomputable def m42 : Nat := certificateQuadGeo3R00NegYMask40
private noncomputable def m43 : Nat := certificateQuadGeo3R00NegYMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo3R00NegYMask42
private noncomputable def m44 : Nat := certificateQuadGeo3R00NegYMask43
private noncomputable def m45 : Nat := certificateQuadGeo3R00NegYMask44
private noncomputable def m46 : Nat := certificateQuadGeo3R00NegYMask45
private noncomputable def m47 : Nat := certificateQuadGeo3R00NegYMask46
private noncomputable def m48 : Nat := certificateQuadGeo3R00NegYMask47
private noncomputable def m49 : Nat := certificateQuadGeo3R00NegYMask48
private noncomputable def m50 : Nat := certificateQuadGeo3R00NegYMask49
private noncomputable def m51 : Nat := certificateQuadGeo3R00NegYMask50
private noncomputable def m52 : Nat := certificateQuadGeo3R00NegYMask51
private noncomputable def m53 : Nat := certificateQuadGeo3R00NegYMask52
private noncomputable def m54 : Nat := certificateQuadGeo3R00NegYMask53
private noncomputable def m55 : Nat := certificateQuadGeo3R00NegYMask54
private noncomputable def m56 : Nat := certificateQuadGeo3R00NegYMask55
private noncomputable def m57 : Nat := certificateQuadGeo3R00NegYMask56
private noncomputable def m58 : Nat := certificateQuadGeo3R00NegYMask57
private noncomputable def m59 : Nat := certificateQuadGeo3R00NegYMask58
private noncomputable def m60 : Nat := certificateQuadGeo3R00NegYMask59
private noncomputable def m61 : Nat := certificateQuadGeo3R00NegYMask60
private noncomputable def m62 : Nat := certificateQuadGeo3R00NegYMask61
private noncomputable def m63 : Nat := certificateQuadGeo3R00NegYMask62
private noncomputable def m64 : Nat := certificateQuadGeo3R00NegYMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo3R00NegYMask64
private noncomputable def m65 : Nat := certificateQuadGeo3R00NegYMask65
private noncomputable def m66 : Nat := certificateQuadGeo3R00NegYMask66
private noncomputable def m67 : Nat := certificateQuadGeo3R00NegYMask67
private noncomputable def m68 : Nat := certificateQuadGeo3R00NegYMask68
private noncomputable def m69 : Nat := certificateQuadGeo3R00NegYMask69
private noncomputable def m70 : Nat := certificateQuadGeo3R00NegYMask70
private noncomputable def m71 : Nat := certificateQuadGeo3R00NegYMask71
private noncomputable def m72 : Nat := certificateQuadGeo3R00NegYMask72
private noncomputable def m73 : Nat := certificateQuadGeo3R00NegYMask73
private noncomputable def m74 : Nat := certificateQuadGeo3R00NegYMask74
private noncomputable def m75 : Nat := certificateQuadGeo3R00NegYMask75
private noncomputable def m76 : Nat := certificateQuadGeo3R00NegYMask76
private noncomputable def m77 : Nat := certificateQuadGeo3R00NegYMask77
private noncomputable def m78 : Nat := certificateQuadGeo3R00NegYMask78
private noncomputable def m79 : Nat := (sunMask% ["g3240/"])
private noncomputable def m80 : Nat := certificateQuadGeo3R00NegYMask79
private noncomputable def m81 : Nat := certificateQuadGeo3R00NegYMask80
private noncomputable def m82 : Nat := certificateQuadGeo3R00NegYMask81
private noncomputable def m83 : Nat := (sunMask% ["g3240/"])
private noncomputable def m84 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [36307, 79166, 8109, 39156, 74536, 20164, 36334, 25339, 8187, 109772, 109779, 70020, 109793,
    74581, 8314, 82738, 51445, 109810, 74619, 8510, 156, 20342, 76680, 79322, 36393, 109826, 8513,
    70191, 25819, 20542, 25653, 20944, 8417, 28563, 109842, 109867, 109875, 35663, 109894, 109914,
    590, 109934, 109941, 20729, 94457, 21345, 38783, 109953, 28581, 109976, 52873, 109994, 110009,
    110020, 76792, 110039, 79965, 32327, 33276, 1028, 21665, 50897, 71059, 31905, 110061, 28886,
    26122, 110074, 110086, 28903, 110100, 110119, 80253, 30019, 36202, 33337, 36594, 9130, 8963,
    110133, 110149, 110168, 82667, 38721, 25871, 74750, 110178, 28742, 110206, 110219, 110229,
    110242, 110260, 76908, 110273, 110301, 36573, 100724, 110304, 9199, 60176, 39623, 110332,
    9622, 110341, 110352, 9315, 77816, 110372, 110393, 76967, 84844, 102742, 38910, 110406, 9217,
    52814, 38813, 8946, 70664, 33245, 110427, 29272, 3107, 110437, 110448, 110465, 110493, 110505,
    85759, 39926, 11143, 110518, 110541, 22397, 59994, 33184, 59615, 21283, 21436, 3286, 110554,
    10979, 110567, 110588, 110592, 54274, 110617, 110635, 110652, 110661, 110680, 110693, 110712,
    110725, 110750, 110759, 110775, 72647, 110792, 110808, 110830, 62004, 110846, 110851, 23291,
    102815, 30248, 77935, 21804, 11028, 110868, 110884, 110904, 30188, 110924, 110935, 22424,
    10610, 72668, 10163, 110947, 23164, 29639, 110972, 110988, 78008, 11394, 104733, 80899,
    111005, 111008, 111030, 55176, 103346, 111044, 111067, 37580, 4061, 111073, 111098, 26888,
    111112, 30537, 111125, 111148, 40329, 111153, 111176, 111186, 111210, 111217, 12875, 38893,
    11012, 10327, 111244, 111248, 111266, 111291, 37298, 111300, 10792, 111326, 111336, 11888,
    94666, 111359, 111365, 11338, 111384, 83583, 78026, 96975, 111392, 111415, 111430, 111448,
    111468, 83589, 111476, 111489, 111510, 30356, 37498, 3885, 111526, 111545, 37529, 103313,
    111563, 111569, 29872, 111596, 111606, 111628, 78133, 111647, 12393, 111648, 78203, 62547,
    111671, 111688, 111701, 111718, 111741, 111752, 111763, 111782, 111798, 111817, 83284, 111827,
    111849, 12633, 111856, 111885, 111890, 73019, 111914, 111925, 111945, 111961, 111970, 29929,
    13585, 4479, 111995, 112008, 37800, 112019, 112033, 12975, 83971, 112050, 112074, 22472,
    10778, 112092, 112096, 112118, 112139, 11997, 112157, 112165, 112177, 112207, 29752, 112222,
    36989, 112228, 103200, 112241, 112261, 112278, 112293, 75524, 112306, 37024, 2641, 62271,
    112333, 112346, 112359, 112380, 112387, 83790, 61738, 112414, 112427, 112441, 12556, 63499,
    112456, 112478, 112488, 36040, 112507, 112525, 112538, 72298, 112549, 112568, 112588, 112600,
    112612, 112629, 112644, 80036, 37090, 72323, 112667, 112675, 12880, 112696, 4673, 77805,
    112717, 37869, 4758, 112720, 112745, 112760, 112780, 112790, 112809, 33379, 112822, 112847,
    15517, 112861, 112870, 112892, 37940, 112909, 31088, 112925, 112941, 112951, 112965, 112987,
    113005, 113008, 113027, 113040, 113056, 113076, 113090, 113106, 113121, 113146, 33103, 113164,
    113181, 113193, 113202, 113226, 113235, 113259, 15869, 6703, 113275, 15890, 113282, 78551,
    113300, 113323, 113341, 80104, 113357, 113368, 113385, 24476, 16055, 38043, 113402, 113416,
    66915, 113431, 16137, 113449, 75690, 113470, 113475, 38056, 94075, 113494, 113510, 28127,
    113530, 113550, 113558, 113583, 16432, 113592, 113601, 7132, 113626, 113632, 113649, 113664,
    113695, 113702, 113722, 113734, 113749, 113768, 113788, 113793]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [67533, 113819, 113832, 113849, 113869, 113885, 113896, 113907, 113931, 16584, 113948, 113954,
    113974, 113992, 114011, 114019, 114032, 114063, 114068, 114093, 16761, 16788, 7329, 114104,
    114121, 114128, 16921, 114151, 114173, 114187, 114193, 16958, 67964, 114209, 114233, 114248,
    114259, 114284, 114296, 114317, 114326, 114341, 114354, 114376, 114387, 114401, 114423,
    114437, 114454, 114476, 17021, 114487, 114506, 114520, 114533, 114556, 114566, 50613, 114583,
    114593, 114610, 114637, 114644, 114664, 114680, 114692, 114710, 114721, 114738, 114760,
    114775, 114786, 68356, 114804, 114816, 114837, 114853, 114871, 114883, 114897, 114916, 114929,
    114955, 114975, 114979, 114993, 115009, 31385, 115036, 17944, 31417, 115054, 101209, 58135,
    115063, 115087, 115103, 115105, 115134, 115147, 115157, 115172, 115195, 115215, 115231,
    103904, 90633, 115247, 115257, 45003, 115270, 24850, 58583, 115290, 69200, 115303, 115325,
    115342, 115350, 115363, 115382, 79034, 79068, 115400, 115421, 45290, 115435, 69390, 115445,
    115462, 115474, 115495, 115517, 115533, 115549, 19349, 115552, 39133, 115576, 115585, 115600,
    115616, 115647, 115656, 115668, 115693, 115705, 115717, 115740, 115756, 115760]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [45, 58940, 25308, 20157, 38692, 25239, 20215, 115791, 115806, 341, 115817, 8255, 8148, 39195,
    25467, 47956, 115836, 115855, 115870, 115873, 25396, 36339, 115894, 26034, 49928, 70529,
    20547, 20493, 31881, 246, 115908, 33225, 115921, 31789, 33543, 20667, 115939, 115952, 1518,
    115971, 115989, 116006, 116025, 25623, 104222, 116042, 25327, 47142, 39830, 32913, 20425,
    8727, 9679, 29424, 116054, 116077, 36491, 116086, 116106, 28642, 501, 20684, 51999, 36525,
    80236, 116119, 9841, 9490, 77360, 60028, 116137, 28826, 21075, 8916, 9309, 1115, 9551, 1403,
    9018, 116157, 116163, 10554, 116179, 116205, 20875, 9212, 116223, 39532, 22145, 116235, 1281,
    100346, 52708, 21395, 22171, 9152, 116246, 54270, 2432, 116259, 10185, 116287, 116300, 26906,
    55485, 63991, 50017, 101691, 116306, 116320, 21363, 9967, 116337, 8940, 1321, 1173, 1668,
    116356, 1624, 1555, 38736, 21595, 116376, 11681, 21838, 22305, 116393, 116413, 116430, 30111,
    116443, 116462, 10465, 36852, 116475, 23116, 23188, 37318, 116486, 116510, 116520, 116536,
    54761, 116556, 116565, 116579, 116600, 116613, 116634, 12119, 37457, 116648, 37563, 40696,
    26871, 72888, 116667, 116683, 74982, 116703, 76071, 116718, 116723, 79480, 116736, 30630,
    36829, 116764, 75008, 33293, 116780, 31726, 980, 116792, 36649, 1691, 116805, 116829, 10371,
    116838, 29208, 116852, 2157, 33357, 13038, 116875, 116882, 116902, 29011, 22436, 27831,
    116926, 116939, 116953, 22496, 26751, 116960, 22518, 116978, 72016, 117003, 117010, 117030,
    117046, 117062, 117073, 117101, 117112, 117130, 34174, 117145, 2622, 33829, 12135, 91627,
    117153, 117178, 117191, 117204, 117216, 23498, 117235, 117257, 117273, 107913, 39008, 117285,
    117303, 117322, 117338, 23595, 4290, 117349, 117368, 117379, 117398, 117415, 12753, 117434,
    55566, 3071, 117446, 117457, 117486, 37930, 117489, 117504, 117526, 117547, 117563, 117576,
    117596, 117609, 117619, 117637, 117663, 117679, 117694, 117708, 67384, 117718, 7216, 7244,
    117739, 67899, 16887, 117746, 117761, 27090, 117784, 117798, 38318, 117820, 117836, 117847,
    117863, 17838, 117883, 117894, 8079, 33141, 101229, 117913, 117926, 117938, 117963, 117982,
    117985, 79019, 118012, 118031, 118045, 118062, 118068, 35056, 118089, 118107, 69807, 118126,
    118137]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [8086]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [8086]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [8118, 31663, 76655, 69927, 77, 74574, 118147, 28478, 25351, 25524, 28837, 74733, 33477, 27294,
    82892, 118165, 8364, 118177, 118203, 118222, 118238, 8992, 59571, 118243, 118264, 36588,
    21317, 118277, 118296, 48952, 32443, 59586, 118310, 118329, 118351, 53460, 40103, 29315,
    53880, 118360, 83190, 118378, 118396, 92014, 118404, 16449, 38175, 118419, 118434, 44325,
    118448, 118475, 118494, 19781, 118507, 19824]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [8118, 31663, 76655, 132, 74574, 118147, 118517, 461, 27294, 74714, 70155, 118531, 28478,
    118544, 118562, 118176, 45797, 118203, 118581, 118599, 118222, 118238, 118165, 118264, 118623,
    9266, 118296, 48952, 47792, 118627, 4594, 118652, 118665, 79207, 1061, 59586, 118683, 118329,
    118698, 77241, 118706, 118733, 118750, 118756, 118360, 118771, 83190, 118799, 4421, 118378,
    27638, 118396, 118809, 118829, 118840, 118419, 118862, 118875, 118475, 118895, 118905, 19010,
    118920, 118507]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [45, 58940, 25308, 20157, 31655, 25239, 38692, 69927, 25351, 77, 76655, 32661, 20234, 8255,
    8148, 25467, 25524, 115887, 25396, 118928, 8364, 36339, 48009, 104454, 51797, 118957, 8338,
    20547, 118177, 26034, 49928, 31785, 28478, 20493, 33225, 8557, 115908, 28837, 20801, 20667,
    82892, 36525, 25623, 116042, 118965, 32443, 25327, 31881, 8916, 29424, 36698, 21317, 116006,
    9679, 100346, 1321, 82426, 9763, 39830, 1281, 25954, 8992, 22171, 28642, 32913, 20875, 104222,
    1555, 31956, 9490, 22145, 116077, 21686, 9152, 1664, 38736, 21595, 2317, 10465, 36852, 23188,
    40583, 30212, 63991, 39532, 1042, 31718, 22951, 118243, 36588, 21075, 118986, 61007, 116413,
    33357, 13038, 22355, 53460, 2289, 53533, 118277, 116462, 77250, 40133, 37240, 116475, 119000,
    119019, 38828, 23208, 116287, 116300, 119035, 119043, 116609, 3720, 37434, 119067, 12119,
    37457, 4914, 12253, 37563, 48952, 26822, 26871, 50265, 77650, 117338, 117368, 39034, 50351,
    3071, 116736, 30630, 119075, 75008, 21343, 9309, 21522, 27685, 21142, 36649, 1616, 9018,
    116829, 83488, 10371, 118329, 3312, 116852, 29229, 30062, 119102, 119104, 29011, 119132,
    37255, 10527, 11205, 118296, 46313, 36872, 40563, 37318, 116510, 23318, 119146, 11873, 119163,
    22518, 29315, 119172, 22574, 117003, 119189, 93121, 117073, 117101, 34160, 119214, 34205,
    37414, 12135, 12160, 119217, 32081, 3943, 3982, 23498, 119246, 119257, 117285, 117349, 117379,
    117398, 117415, 74990, 117434, 12824, 77750, 37768, 119264, 37818, 37827, 119291, 5134, 36829,
    26289, 37890, 66145, 37930, 119301, 119314, 119341, 119351, 42848, 117504, 119371, 117547,
    95747, 43134, 37978, 37991, 119386, 16233, 16388, 117708, 16449, 38175, 38192, 119393, 119423,
    7244, 119427, 67899, 16887, 117761, 119448, 119466, 119474, 119495, 7597, 119511, 44325,
    24639, 119531, 119536, 44443, 119552, 24715, 119575, 119589, 119615, 17838, 119631, 119644,
    119654, 119677, 38415, 18211, 119684, 119711, 117985, 118494, 35001, 119712, 19169, 38637,
    19212, 119738, 118031, 19828, 119751, 118107, 119768, 69807]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat := [8086]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [8113, 8170, 20289, 20255, 25547, 353, 8384, 36369, 246, 115921, 38851, 36639, 70324, 8901,
    36507, 36436, 9977, 21440, 25443, 115971, 8727, 116794, 28869, 29116, 9813, 119790, 36531,
    39775, 13017, 2423, 23116, 10555, 10582, 119807, 119818, 10679, 53880, 12233, 26271, 9551,
    1534, 21395, 9148, 32797, 22177, 9994, 889, 9876, 119834, 36670, 10964, 22257, 119844, 53280,
    26496, 36776, 119868, 10493, 80603, 21930, 10235, 26751, 119884, 3590, 13802, 33829, 117153,
    37475, 119892, 11465, 119919, 41436, 12306, 26858, 13945, 119929, 12461, 119936, 17259, 84703,
    17889, 119963, 117913, 117928, 119979, 36098, 19065, 119996]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [20217, 8170, 27386, 246, 69960, 35529, 79606, 120007, 36507, 49800, 92712, 25443, 116794,
    10679, 116179, 120027, 70894, 32797, 29116, 120038, 28790, 119790, 36531, 120049, 80603,
    119807, 29737, 54761, 12233, 118360, 61713, 26271, 28729, 1534, 120079, 9148, 22177, 59966,
    120087, 36776, 119868, 61975, 116443, 10493, 3498, 84963, 21930, 10235, 120110, 26751, 119884,
    117145, 53865, 117152, 37485, 11465, 55436, 119929, 62623, 29984, 117457, 117486, 120119,
    120137, 117679, 67384, 119936, 118419, 118434, 32185, 120154, 120165, 17753, 17889, 120190,
    120204, 120217, 36098, 99547, 69317, 19065, 119996, 120232, 120244, 120264]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [20217, 115855, 341, 70201, 115817, 115921, 246, 115894, 69960, 35529, 79606, 47956, 92712,
    70324, 36436, 116306, 59586, 21395, 116179, 501, 381, 115971, 115939, 60028, 80236, 1173,
    116794, 116119, 119790, 9841, 889, 116163, 40103, 76266, 23116, 10554, 54761, 53880, 118360,
    2983, 120281, 9551, 101691, 116320, 120049, 116443, 3569, 120289, 26751, 119884, 116600,
    116634, 117145, 117153, 37485, 117178, 119892, 117216, 55436, 117322, 118376, 116754, 117457,
    117486, 117489, 117609, 117679, 117694, 67384, 118419, 118434, 117820, 117894, 117913, 120217,
    117982, 79019, 19065, 118012, 119996, 120232]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [58940, 8118, 25239, 31655, 20157, 69927, 20217, 69960, 48298, 32661, 76655, 340, 8364, 118957,
    36339, 115866, 118177, 82270, 49928, 20493, 51797, 33225, 48009, 120313, 79592, 35529, 33477,
    20429, 28478, 116002, 32443, 49960, 25701, 494, 108885, 79606, 20667, 82892, 9027, 36525,
    82792, 120281, 9547, 118222, 51874, 92712, 9841, 74714, 52389, 101691, 100346, 1321, 21067,
    120323, 1042, 1535, 22171, 76756, 21462, 120341, 118203, 28642, 28360, 31883, 31718, 59586,
    9018, 79648, 27546, 60323, 32913, 120360, 59571, 32797, 35962, 38736, 120380, 118351, 120049,
    116462, 76266, 119000, 39574, 26076, 47625, 118251, 116163, 50962, 120395, 30062, 120400,
    53460, 119102, 77260, 118296, 10554, 119807, 37318, 48952, 26271, 120416, 22951, 21522, 25964,
    27685, 36649, 107559, 120441, 31956, 36588, 118329, 29229, 33357, 120462, 54407, 3427, 2289,
    116475, 120470, 120482, 120508, 120522, 120532, 120552, 116613, 117145, 37457, 118360, 26820,
    55436, 120566, 105294, 40922, 120591, 120601, 26953, 120618, 55485, 4492, 37827, 116736,
    75008, 21215, 21343, 120633, 1624, 120643, 37191, 120658, 85639, 27611, 120687, 83542, 120695,
    75411, 120110, 119035, 30266, 26751, 119163, 120714, 116978, 120731, 117062, 93121, 117101,
    34174, 41364, 3786, 37485, 2665, 3943, 117235, 30508, 120737, 120753, 119257, 117285, 77650,
    117322, 117349, 12509, 120775, 120789, 97647, 105438, 2918, 74990, 117434, 116718, 120804,
    120831, 118376, 37772, 120839, 120854, 83964, 63726, 15402, 117486, 6052, 120865, 117526,
    117547, 120890, 120903, 66615, 120925, 120937, 37978, 120957, 120967, 120991, 121001, 121014,
    121037, 28107, 118829, 117679, 67384, 89270, 119936, 121055, 16739, 121057, 16781, 47854,
    118419, 121074, 121103, 121112, 117820, 17398, 121133, 121144, 121166, 17594, 121173, 121197,
    121214, 17753, 121220, 121232, 17838, 119631, 121263, 121270, 33141, 17994, 121294, 121308,
    118475, 120217, 121325, 78990, 74252, 121340, 27175, 19086, 19169, 121355, 118920, 121364,
    121381, 118031, 19781, 121396, 95623, 121419, 120232, 118107]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [45, 77, 38692, 25467, 69979, 8247, 115855, 25396, 8148, 115806, 25351, 115894, 115921, 20547,
    9679, 25530, 115908, 31785, 115971, 8916, 21317, 51424, 70345, 29424, 116306, 28837, 80236,
    39830, 52220, 60028, 1664, 10033, 25327, 20875, 70529, 9301, 39532, 1115, 8992, 1173, 980,
    104222, 116042, 28826, 21595, 54270, 116829, 10371, 121439, 10465, 36852, 32837, 40583,
    116520, 54761, 117178, 117216, 50017, 116780, 1281, 116794, 1555, 116119, 59966, 29208,
    121452, 3421, 2317, 71405, 29011, 121456, 121487, 23188, 23208, 116510, 116926, 121501,
    121505, 104706, 22518, 119172, 22574, 119884, 119189, 116600, 117073, 3721, 119067, 12119,
    119892, 23498, 121531, 121550, 117338, 117379, 76071, 63991, 2955, 119264, 37818, 119291,
    30630, 116754, 117457, 117489, 121564, 117504, 117596, 117609, 16449, 67899, 16887, 117761,
    121569, 121584, 119644, 117913, 117985, 121608, 79019, 38637, 19824, 121627, 119768]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [2, 45, 38692, 32216, 77, 8170, 25467, 32294, 8247, 69979, 25327, 25351, 115894, 36507, 25623,
    29424, 33260, 39830, 27386, 120038, 28790, 9301, 9535, 36698, 121641, 116829, 10371, 36776,
    13038, 10465, 36852, 23076, 53865, 12233, 26871, 13775, 25443, 21216, 104222, 22275, 22355,
    2317, 80603, 29015, 23318, 119146, 29315, 29737, 54761, 119189, 117073, 3721, 37414, 119067,
    12119, 12160, 121655, 2929, 50351, 29984, 30630, 26289, 117457, 37890, 37930, 119371, 6286,
    16233, 117596, 24532, 38111, 16388, 31195, 16449, 38192, 67899, 16887, 117761]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [2, 32216, 25367, 32248, 27273, 69979, 32294, 59117, 8468, 59067, 121664, 20234, 59136, 121692,
    59173, 70753, 70529, 121704, 116119, 75877, 115855, 59216, 39830, 70156, 118531, 32367, 60376,
    120038, 84911, 121641, 121439, 11749, 9945, 9535, 116780, 35636, 986, 75963, 27412, 33260,
    28790, 92842, 23076, 121724, 117178, 13453, 21216, 121732, 116040, 36776, 71836, 71405, 29015,
    26615, 29033, 80316, 84963, 63100, 29737, 3721, 119067, 121756, 87029, 55355, 121531, 121774,
    62481, 121786, 121796, 121818, 121827, 29984, 30630, 13775, 26289, 121852, 6856, 121868,
    16233, 121882, 121892, 121917, 67979, 121934, 121942, 121959, 121970]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [2, 38692, 59002, 25351, 25327, 59117, 115806, 20516, 115894, 8804, 115855, 121984, 51424,
    70345, 115908, 75877, 70529, 59136, 70314, 59215, 70156, 118531, 59216, 8916, 122004, 122031,
    60028, 121692, 82986, 33260, 84911, 121641, 121439, 25666, 9533, 80236, 980, 1555, 27412,
    122042, 54270, 116829, 10371, 11749, 3421, 117178, 122061, 118396, 8560, 9214, 9301, 1115,
    59828, 116780, 79215, 1280, 70786, 116805, 121732, 116040, 122073, 121452, 122092, 71405,
    122109, 29015, 119146, 95545, 54761, 119884, 2470, 117073, 3721, 122125, 48144, 117216,
    121531, 122140, 122155, 122167, 63484, 122190, 122207, 76071, 122214, 118635, 27638, 11588,
    55600, 30626, 116754, 117457, 121564, 122224, 122248, 121868, 117596, 122262, 16887, 122282,
    121584]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [45, 58940, 8118, 25239, 31663, 20217, 115791, 48298, 58996, 74574, 76655, 341, 8247, 115806,
    8148, 115855, 25327, 118517, 115870, 36339, 115873, 118177, 20547, 115894, 76689, 115921,
    79592, 35529, 25396, 115908, 74714, 95697, 116002, 70529, 31789, 51428, 31881, 20667, 36525,
    70345, 115971, 82892, 59557, 45797, 28478, 8916, 116054, 52220, 28360, 120281, 39532, 116137,
    116042, 9841, 118203, 32913, 52389, 9679, 1403, 118238, 1644, 873, 77012, 122292, 118531,
    60028, 120360, 59828, 121692, 100346, 70786, 122316, 20875, 9214, 9301, 1115, 10063, 118165,
    122327, 122042, 32451, 28826, 54270, 116462, 10554, 116223, 9551, 118222, 31726, 116337, 1321,
    1173, 59586, 980, 116792, 76756, 122347, 9266, 92566, 10371, 121452, 3421, 122092, 77241,
    122363, 122382, 26655, 120522, 118771, 50017, 101691, 116320, 26076, 1624, 116119, 77826,
    9569, 21595, 116829, 121439, 2157, 120400, 122397, 122409, 122428, 120482, 122443, 104706,
    72695, 54761, 116600, 117178, 122461, 122472, 48952, 118360, 117216, 26820, 121531, 50873,
    120566, 122167, 40922, 116703, 76071, 117434, 122214, 118627, 118652, 122061, 118396, 116780,
    80236, 21522, 116246, 1555, 120643, 76998, 120658, 22275, 118329, 122073, 29208, 29229,
    122495, 50962, 122499, 40206, 122525, 116510, 116926, 121501, 122539, 116953, 26751, 119163,
    116960, 95545, 26760, 122545, 122566, 122585, 116978, 22574, 37391, 117003, 119884, 93641,
    117046, 122603, 117073, 120552, 116613, 100871, 3721, 117145, 2620, 91627, 122618, 30420,
    2665, 122635, 117191, 55436, 22702, 121550, 117322, 117338, 4290, 37636, 117415, 12767,
    116718, 116723, 122647, 4456, 118378, 77752, 27638, 63991, 2955, 2975, 37827, 116736, 30626,
    14038, 54234, 122669, 36831, 116754, 117457, 122680, 122693, 122715, 117489, 121564, 118809,
    122248, 122732, 122740, 117526, 122752, 122769, 122787, 117596, 92127, 122808, 122816, 67384,
    117718, 122837, 84554, 122855, 122878, 16887, 117746, 118419, 121577, 118434, 122881, 122909,
    121584, 17174, 17210, 117820, 122922, 122937, 17753, 8075, 33141, 117913, 122956, 122970,
    122980, 123005, 118012, 123021, 123028, 19256, 118920, 123055, 118062, 121396, 123071, 123078,
    123102]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [84743, 38692, 85104, 118147, 47956, 20432, 33543, 118562, 246, 115939, 118544, 115952, 123113,
    47142, 31696, 52708, 21079, 1281, 116157, 28642, 59964, 55485, 118665, 20425, 20684, 25623,
    60110, 94496, 116306, 23188, 37318, 123133, 22518, 47792, 75008, 49928, 120417, 123150, 9533,
    82914, 8942, 21395, 1664, 1691, 118264, 9454, 21447, 38736, 118683, 116852, 83157, 118698,
    10465, 11808, 123161, 63090, 123170, 118750, 118756, 123198, 123209, 123227, 39008, 123232,
    26871, 122155, 116683, 23595, 118799, 123261, 4421, 117504, 15938, 117663, 123277, 123282,
    123310, 123314, 47854, 123329, 123349, 58185, 118875, 123360, 123382, 118895, 118905, 118507,
    121627]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [20157, 38692, 69927, 25351, 69960, 20432, 74733, 47956, 33543, 20493, 246, 8364, 82270, 52708,
    60323, 47142, 29424, 21075, 33225, 32443, 1281, 116157, 39830, 10033, 28642, 23188, 55485,
    82792, 20684, 115939, 116306, 92712, 118251, 1664, 118351, 10465, 32837, 118296, 119000,
    37318, 77650, 74990, 75008, 49928, 94496, 38736, 33357, 53460, 120049, 119102, 36852, 29011,
    11808, 123133, 22518, 117112, 37457, 26871, 117303, 23595, 117398, 4492, 117504, 117547,
    117663, 118829, 38175, 67899, 117761, 123395, 19169, 118031, 123422, 19781, 121627]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [84743, 38694, 69925, 69960, 74733, 59215, 118562, 51797, 118599, 82270, 52714, 60323, 47142,
    70314, 59136, 1280, 33260, 28642, 55485, 20516, 20425, 1535, 118251, 28968, 59964, 118351,
    123439, 123133, 11588, 75008, 49928, 94496, 9533, 82924, 8942, 47625, 92712, 123113, 38736,
    123450, 11749, 120057, 119102, 61106, 116475, 121487, 29658, 118756, 117010, 123198, 123209,
    30508, 122155, 77650, 123467, 123261, 5065, 55502, 120804, 4440, 4492, 123483, 123491, 122224,
    117547, 123282, 123515, 123329, 123530, 123349, 58185, 121325, 123545, 123395, 118031, 123422,
    19781, 123567, 123569, 92254, 95623, 58683, 120232]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [84743, 38694, 69925, 123586, 118147, 70194, 59215, 70243, 118562, 51796, 118599, 82270, 123606,
    60110, 70805, 47142, 115939, 52500, 80296, 60323, 21075, 70458, 52708, 33260, 20516, 59136,
    94496, 29425, 1280, 118251, 23188, 123133, 118665, 120417, 9533, 82924, 1535, 8942, 52341,
    123113, 118683, 123450, 83157, 11749, 120057, 36852, 32837, 11228, 123620, 53602, 123645,
    118750, 118756, 123209, 123227, 123649, 123232, 123674, 116683, 118799, 123261, 55465, 55502,
    4440, 117663, 123277, 123282, 123329, 123685, 119639, 123382, 118895, 118905, 123545, 123395,
    123567, 118068, 123703]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [31655, 8099, 28299, 20133, 25289, 69927, 25467, 25367, 123720, 25339, 35509, 20309, 69979,
    8364, 33225, 38851, 28837, 33441, 28360, 25530, 28393, 8314, 123736, 28400, 25584, 25653,
    79296, 33272, 25443, 31881, 490, 31785, 28478, 32443, 36393, 8468, 36557, 20429, 20493, 28563,
    25916, 32341, 123745, 36639, 36451, 32281, 25701, 121704, 39324, 36507, 32384, 28527, 49800,
    8642, 25664, 28581, 76758, 82874, 8946, 123773, 28531, 28544, 8784, 25871, 28742, 1028, 9547,
    70894, 29424, 22951, 38869, 107559, 9535, 9315, 70753, 21522, 26356, 118251, 38893, 9148,
    32797, 28618, 123781, 28635, 28642, 60317, 36531, 9945, 123805, 123816, 123824, 36698, 32913,
    38939, 8940, 75061, 74861, 9381, 33208, 28771, 9756, 38910, 120038, 123846, 38721, 33686,
    22171, 3107, 110219, 110074, 33260, 38917, 39881, 29447, 36588, 47640, 32379, 28790, 116040,
    31956, 59966, 25954, 123861, 39623, 110260, 123887, 36649, 26092, 82952, 110312, 11666,
    119844, 120087, 3312, 29219, 123890, 123905, 123933, 26615, 116475, 118298, 120027, 116204,
    2021, 92842, 27611, 110588, 53280, 110876, 123947, 110635, 83522, 30062, 47755, 37201, 2289,
    120695, 110775, 80603, 29015, 72647, 37251, 29033, 22397, 37283, 11844, 120532, 36872, 123962,
    123978, 36886, 30248, 123986, 108609, 36813, 21161, 10074, 83097, 61194, 124009, 124024,
    124045, 124050, 37191, 75233, 26166, 13015, 77211, 124067, 120380, 116413, 36776, 38962,
    77221, 26585, 29290, 110914, 120508, 26671, 11240, 37298, 37318, 116486, 30212, 124090, 30258,
    31840, 121505, 78024, 29680, 11385, 80903, 36963, 75463, 120731, 36997, 124103, 30368, 117152,
    3852, 26871, 111127, 111140, 26271, 63568, 32103, 30660, 124113, 75008, 71721, 124130, 124153,
    124169, 124181, 124194, 124222, 124226, 60841, 82467, 26450, 10099, 26159, 34015, 124242,
    11012, 29516, 108843, 26734, 124256, 78006, 124277, 30274, 29725, 29737, 124295, 124304,
    29341, 124330, 37434, 119067, 30401, 37498, 124345, 12233, 124358, 124381, 124391, 124411,
    124428, 13313, 36229, 81000, 12393, 105252, 30519, 124438, 124454, 124470, 111098, 13453,
    124495, 77650, 124496, 62623, 37660, 124525, 92776, 62733, 124540, 124555, 112629, 46466,
    121655, 30604, 37748, 30616, 11625, 30630, 5134, 4689, 37842, 124573, 37183, 26289, 32475,
    124589, 77853, 77196, 124597, 124608, 124628, 119043, 26751, 29315, 11408, 34144, 124644,
    29752, 124662, 112222, 36989, 83613, 2470, 119189, 93121, 37414, 13851, 30356, 75530, 124680,
    124698, 124718, 124722, 124751, 37051, 30498, 124756, 111628, 55390, 111073, 23574, 30539,
    124773, 12509, 30567, 124789, 22796, 32550, 37675, 26964, 121798, 124808, 33013, 29917, 37085,
    112551, 121818, 124824, 48717, 74982, 117426, 22881, 23665, 22108, 29984, 124841, 116736,
    124853, 14033, 13737, 14054, 13775, 124867, 111428, 124884, 12030, 112177, 124905, 34205,
    75511, 29819, 37515, 111545, 37529, 124912, 124935, 26822, 26858, 124947, 72235, 124962,
    63499, 96721, 124982, 34373, 111925, 111945, 12853, 120854, 30683, 30693, 75588, 81225,
    124999, 125013, 32596, 125028, 30758, 125048, 125057, 125072, 125103, 125111, 125120, 125139,
    14267, 125167, 125181, 125187, 125207, 125219, 125234, 33374, 125256, 125267, 78345, 125287,
    84073, 14461, 65093, 125311, 125326, 125333, 32157, 125344, 125364, 125391, 84234, 78456,
    27022, 42587, 125399, 125423, 125427, 125443, 125469, 125475, 31005, 15242, 31055]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [125497, 125515, 125522, 125549, 15304, 125554, 125575, 15381, 112760, 125589, 125606, 79512,
    125618, 73529, 125647, 125657, 125668, 125689, 37940, 84303, 31088, 125698, 125727, 125741,
    125746, 125763, 125789, 119351, 125798, 125808, 125836, 6242, 125842, 125871, 125880, 15633,
    125891, 125918, 125932, 125948, 113146, 125954, 125983, 32627, 125992, 126002, 78540, 78551,
    31148, 113323, 126027, 126044, 120925, 34667, 126058, 126071, 78564, 126095, 113368, 126105,
    126124, 126138, 126149, 126169, 113396, 126177, 126192, 16137, 113449, 126209, 126234, 120991,
    126249, 38056, 126270, 126278, 16194, 121868, 126293, 126312, 126322, 126349, 126357, 24519,
    121014, 126382, 126395, 16264, 24532, 126402, 126430, 126433, 31195, 113649, 126459, 126468,
    38135, 126491, 126507, 126515, 126540, 113768, 126555, 126561, 123289, 113832, 126581, 126594,
    33129, 89078, 126620, 126633, 126640, 126668, 126680, 113954, 126698, 126716, 57081, 16662,
    126730, 38175, 38177, 38192, 119423, 126745, 126761, 121057, 7397, 126780, 126794, 126808,
    50541, 126818, 119466, 126845, 119474, 126861, 114452, 119495, 126866, 119511, 39067, 126887,
    126901, 126913, 126930, 126958, 32185, 126970, 126988, 126997, 68184, 127015, 119552, 127034,
    127047, 127069, 127076, 127096, 31304, 127114, 114796, 127131, 114855, 127147, 127156, 127178,
    114883, 127196, 120165, 127200, 127218, 119575, 17838, 127246, 24802, 31399, 121270, 127258,
    127266, 82388, 127284, 17961, 127302, 58135, 127321, 127333, 127351, 127370, 127390, 38481,
    127406, 127419, 127433, 18440, 127448, 95611, 127468, 127472, 127499, 127508, 127524, 127547,
    127561, 127568, 127587, 127605, 127620, 18739, 127635, 27150, 127649, 127677, 118494, 99558,
    58655, 127695, 127700, 127712, 38585, 31592, 127734, 127758, 127769, 69317, 79018, 39099,
    19065, 79068, 127779, 19212, 119738, 39110, 19325, 127793, 127812, 127833, 69421, 38651,
    127848, 127870, 127876, 19572, 19588, 127890, 127911, 127930, 127940, 127957, 127968, 127993,
    128015, 75759, 128018, 123422, 92254, 128045, 128048, 121396, 19824, 128067, 115668, 128092,
    74465, 128109, 128118, 25156, 19860, 19877, 128143, 120232, 128151, 118107, 49884, 128175,
    115740, 128176, 128207, 128221, 107437, 20078]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [36307, 20157, 25308, 79166, 20164, 8170, 32248, 76655, 25351, 77, 25327, 25239, 8384, 49928,
    20234, 32294, 8247, 156, 8187, 25477, 20256, 8256, 25788, 118928, 8342, 36339, 8435, 70191,
    27386, 20801, 26034, 25830, 25819, 8557, 8866, 9116, 21665, 8916, 28729, 31718, 51874, 8561,
    1534, 9093, 74619, 82892, 9027, 33245, 21686, 630, 36415, 36426, 9225, 21419, 9977, 38784,
    20542, 25623, 33184, 110061, 9018, 20944, 25555, 109986, 128232, 9606, 9994, 33337, 77279,
    119807, 23274, 23289, 36369, 1042, 92712, 28886, 36184, 28917, 28826, 76908, 38736, 21317,
    128247, 128265, 10580, 21930, 110851, 38828, 116287, 128281, 36573, 1281, 36594, 21283, 9152,
    38813, 9763, 26404, 21462, 29140, 9490, 10921, 3286, 128292, 110884, 10407, 10116, 84963,
    30145, 110972, 37563, 78195, 21216, 38783, 82426, 128316, 110168, 10940, 110493, 128334,
    110592, 29193, 26496, 26517, 13038, 26200, 110693, 40133, 110541, 30132, 119000, 30188, 10608,
    10235, 10741, 128342, 23318, 119163, 11888, 11452, 53865, 37457, 29842, 13269, 128365, 29856,
    37580, 4061, 119257, 62547, 128370, 120591, 128399, 112456, 12633, 37711, 81156, 112612,
    12714, 12744, 37090, 29961, 12942, 31905, 26396, 110437, 110465, 11681, 128400, 33357, 22355,
    118277, 119104, 11194, 10752, 38832, 36943, 111336, 112092, 128431, 83583, 13174, 13189,
    103200, 117101, 13802, 34160, 112261, 12097, 3720, 12135, 62271, 63239, 2681, 30435, 12253,
    111030, 128446, 103346, 3943, 30482, 23516, 39008, 13945, 37611, 26888, 21972, 111782, 128456,
    112441, 12536, 111827, 12584, 128471, 12652, 13571, 12753, 2918, 111970, 29929, 2929, 37127,
    78249, 32575, 12875, 83901, 4677, 83964, 37869, 112050, 12978, 22128, 33387, 128484, 66145,
    15550, 112909, 128501, 119341, 128512, 42848, 6286, 95747, 33394, 128531, 113202, 15918,
    37978, 128554, 38043, 128564, 38072, 128589, 16233, 128606, 7132, 128622, 117708, 128627,
    16449, 38217, 119936, 16883, 114185, 128648, 44037, 128659, 128673, 128698, 17042, 17073,
    119531, 128719, 128732, 128738, 128765, 114692, 17618, 38334, 17699, 119589, 31385, 17868,
    17893, 31415, 128781, 128799, 38453, 128806, 128829, 39075, 18612, 128833, 18735, 38559,
    128858, 120204, 128869, 18878, 128890, 38623, 38637, 128898, 128918, 25098, 128937, 128959,
    39133, 19770, 128968, 39151, 19989, 25224]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [45, 8113, 39156, 32216, 25762, 38692, 8148, 74581, 82738, 25396, 8239, 20289, 353, 20547,
    109779, 20875, 109842, 51445, 110301, 9679, 167, 36525, 36436, 21595, 35663, 8901, 8727,
    128982, 9212, 8963, 28869, 22177, 1555, 9813, 9827, 21075, 10964, 110661, 37270, 23116,
    119146, 129000, 109772, 79322, 9309, 50897, 102742, 889, 9876, 10131, 23188, 36905, 22518,
    3590, 117073, 12215, 11465, 23498, 12300, 129022, 39034, 12440, 111176, 13585, 12824, 63991,
    119075, 11632, 37890, 112965, 129038, 119371, 129040, 15890, 37991, 38144, 129064, 24639,
    38358, 38415, 19007, 119996, 27209, 129073]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [2, 8137, 8113, 32216, 28287, 8148, 69960, 20199, 340, 28329, 28380, 76719, 167, 25968, 28485,
    8901, 20547, 9042, 59173, 26018, 9671, 28869, 22177, 36623, 9827, 33313, 129097, 9876, 30046,
    111186, 79606, 20960, 9212, 21309, 889, 10898, 10964, 29215, 10385, 129106, 32515, 129000,
    32081, 30456, 29391, 11532, 13585, 11632, 15654, 15890, 38018, 16075, 114169, 17849]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [2, 58940, 8137, 32216, 28287, 340, 69960, 28380, 27265, 28329, 79222, 167, 51445, 109779,
    129126, 28485, 32367, 20217, 8901, 35529, 79322, 121641, 36725, 129142, 82270, 59173, 28869,
    109976, 120441, 21309, 26134, 11771, 32515, 129161, 61507, 75475, 129180, 30456, 120783,
    30555, 129198, 37890, 129210, 129217, 129244, 89921, 129255, 129273, 129291, 17849]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [2, 58940, 32216, 45, 8148, 340, 35529, 20217, 69960, 82738, 25396, 51445, 109875, 129126,
    20547, 79322, 36525, 82270, 110301, 74581, 109779, 9671, 35663, 110133, 120441, 110086, 9813,
    119790, 110661, 3498, 120416, 76727, 32327, 116002, 79606, 9301, 50897, 110393, 1616, 22177,
    118986, 29215, 39926, 75475, 117073, 117145, 117368, 120783, 37890, 112965, 66716, 15890,
    113734, 24639, 120154, 17849]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [2, 20157, 27258, 28287, 25308, 32216, 8137, 25239, 32230, 20164, 20191, 69960, 8170, 77, 20199,
    27265, 20217, 32248, 82180, 28318, 32294, 20234, 28445, 8247, 32260, 8187, 8384, 25351, 79222,
    28329, 32314, 20257, 8256, 25506, 25499, 28380, 51874, 25745, 25968, 27386, 26034, 20542,
    32367, 28485, 8901, 9027, 129307, 25547, 31718, 129126, 8847, 21419, 9116, 28450, 25838,
    25623, 33245, 9093, 9018, 32813, 9375, 32327, 33297, 28729, 21555, 100381, 70402, 26018, 630,
    26134, 110880, 35663, 8461, 8783, 21665, 9217, 28869, 120633, 9396, 129327, 20924, 9606,
    129338, 26529, 119104, 129142, 79606, 9212, 27693, 26076, 82426, 128312, 924, 21309, 21462,
    32508, 29166, 29483, 29492, 10898, 10921, 10940, 10351, 29191, 26517, 10407, 10433, 129161,
    129349, 3560, 129375, 29361, 91648, 29842, 129382, 129392, 128370, 30555, 4545, 29980, 32575,
    12942, 22128, 21216, 1042, 26336, 28886, 32401, 9994, 10301, 40133, 129411, 31864, 22529,
    71145, 129430, 30314, 29351, 13210, 2681, 30456, 129452, 129022, 12536, 12584, 11532, 12714,
    12753, 129468, 32426, 29961, 63693, 30642, 12978, 129477, 129494, 30902, 30922, 5721, 15152,
    31024, 129514, 31079, 129524, 27084, 113202, 129539, 15918, 129557, 129210, 128589, 16324,
    128622, 129574, 128648, 44037, 128719, 17618, 129255, 31348, 17699]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [8113, 8148, 31677, 167, 20382, 20944, 20352, 129597, 33184, 1281, 1534, 129600, 20547, 82892,
    9042, 26105, 20821, 30009, 9152, 30046, 3543, 84963, 9671, 31905, 38813, 28765, 26404, 9876,
    83463, 21758, 128334, 33357, 11327, 11888, 100803, 12276, 37090, 129624, 129646, 33387,
    129651, 129668]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [8113, 25429, 20634, 8414, 167, 650, 20821, 31703, 9042, 48354, 129600, 48335, 20352, 25949,
    1534, 31950, 28665, 30009, 31805, 31828, 129684, 32482, 3543, 25603, 48733, 31905, 109976,
    28765, 60055, 9876, 21758, 129702, 129713, 33357, 11888, 30293, 11429, 129624, 104261, 4594,
    30728, 32174, 89921, 33140, 129668]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [36307, 8113, 58971, 80360, 25429, 25410, 650, 20352, 9042, 35529, 80408, 31815, 79648, 76735,
    82892, 25949, 76740, 82270, 25603, 48733, 21129, 1535, 60055, 110168, 29570, 3543, 84963,
    119919, 129731, 32980, 129746, 32174, 129772]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [36307, 58930, 59117, 129789, 167, 118928, 156, 35529, 1535, 80408, 9042, 33184, 110168, 121641,
    82892, 76735, 82270, 38783, 31905, 109976, 120441, 26404, 36184, 33357, 84963, 11888, 12276,
    129800, 78195, 81164, 129624, 89921, 119589, 129668]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [2, 36307, 58930, 27258, 28287, 32216, 8137, 20164, 32230, 32294, 27273, 58971, 8170, 69960,
    32248, 8207, 25351, 48298, 28445, 20234, 20257, 27386, 20217, 75867, 52127, 35529, 435, 28329,
    76664, 70156, 79854, 32367, 80408, 129307, 28485, 33545, 25838, 650, 129815, 82892, 129126,
    9027, 28729, 79682, 80253, 76740, 28450, 76735, 32327, 35663, 29074, 9606, 9994, 36725,
    121724, 70402, 79674, 1535, 1624, 60395, 110168, 36184, 129828, 129849, 79320, 8461, 8561,
    70696, 109976, 120633, 51197, 60952, 61416, 48755, 129866, 82270, 21343, 59994, 21216, 21129,
    35903, 32401, 60055, 129876, 129896, 71836, 74935, 10425, 30092, 28991, 32515, 119104, 129161,
    129411, 84963, 48810, 129914, 129923, 50251, 30555, 83260, 93532, 129468, 32426, 41556, 20803,
    25555, 85608, 79648, 10921, 77927, 50197, 129936, 129106, 77973, 11771, 129962, 23040, 48790,
    40133, 61507, 30132, 23318, 94666, 129975, 95502, 71145, 117014, 30314, 129989, 29361, 48160,
    40831, 78195, 129392, 21610, 81105, 13524, 130008, 112441, 79719, 12584, 130020, 81164, 29961,
    41614, 63693, 22128, 117472, 130044, 130059, 129524, 130077, 27084, 130090, 130106, 129559,
    130122, 130131, 129210, 130152, 78635, 120999, 130164, 128606, 130178, 31222, 16538, 130204,
    130209, 130225, 130254, 89921, 130268, 130275, 119589, 130291, 130307]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [20157, 79158, 25239, 25308, 59117, 20191, 8247, 156, 28380, 79222, 25623, 118928, 26034,
    122031, 39830, 9018, 110884, 32314, 21665, 9225, 33245, 52873, 38813, 121641, 10940, 82792,
    38783, 31905, 110061, 28886, 110178, 9763, 21462, 110617, 75475, 13945, 81080, 130335, 122716,
    129746, 113202, 117708]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [25429, 20191, 20199, 25239, 25308, 80360, 8247, 28380, 74595, 8901, 156, 25410, 26034, 122031,
    25623, 35883, 51874, 39267, 28869, 9018, 28713, 31805, 82461, 20924, 130336, 86463, 32314,
    28886, 21462, 10940, 72613, 94612, 11153, 31864, 72839, 4545, 129514, 31079, 122716, 129746,
    128622, 130357]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [25278, 115817, 20199, 25410, 74595, 50809, 130372, 49487, 35883, 95176, 121664, 52873, 130391,
    35549, 39267, 28713, 9763, 60376, 35948, 39699, 77382, 60258, 130405, 86463, 51183, 59164,
    82792, 77107, 9168, 60448, 10033, 11741, 95532, 94612, 129349, 130423, 128431, 130442, 22702,
    13945, 72839, 62681, 11575, 63607, 122716, 130450, 57997]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [20157, 79158, 25239, 115817, 59117, 25410, 49928, 121664, 49960, 25623, 35883, 118928, 130468,
    52873, 59067, 130486, 39830, 110884, 77107, 9214, 60376, 110039, 85639, 74595, 82792, 59264,
    36525, 52389, 38783, 110592, 130502, 94612, 75475, 51183, 22702, 81080, 83266, 130516, 120591,
    83964, 130335, 122716, 130537, 128566, 7132]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [2, 36307, 20157, 58940, 32216, 79158, 20164, 69960, 8170, 27273, 32248, 25239, 49928, 32294,
    59117, 20234, 156, 340, 35529, 20342, 20217, 28485, 48298, 49960, 120313, 32367, 118928,
    94457, 109941, 27386, 82892, 36525, 25623, 76727, 59173, 129126, 35663, 9027, 33545, 31718,
    1535, 38813, 110039, 21665, 28729, 52873, 80253, 82270, 50897, 110061, 36184, 9994, 121641,
    82681, 36727, 110592, 118351, 70124, 70156, 82792, 79606, 1624, 128232, 21462, 51874, 32327,
    21215, 21216, 9225, 71059, 33245, 92712, 120633, 9018, 32401, 120441, 85608, 110168, 110554,
    29193, 110884, 84963, 59994, 52814, 109976, 110178, 120658, 85639, 129896, 130548, 119118,
    23076, 121724, 53865, 78195, 81164, 93532, 72323, 129198, 21343, 36573, 120360, 38783, 28686,
    79648, 110617, 122499, 26200, 130562, 110541, 111336, 129914, 111359, 111008, 37387, 75475,
    129180, 117101, 121756, 55355, 119257, 62547, 130588, 61713, 81105, 120783, 130607, 111798,
    2896, 112414, 112441, 111827, 120591, 2929, 83964, 130613, 37869, 63726, 22128, 112745,
    130335, 112780, 33387, 117472, 66145, 112909, 130634, 130642, 112987, 113076, 120890, 15734,
    121852, 130658, 130679, 15890, 130697, 130711, 37978, 128566, 120999, 128606, 7132, 117708,
    113734, 114011, 114019, 89270, 130728, 80338, 130209, 121103, 122925, 128765, 130738, 89921,
    121197, 130761, 121942, 129273, 114993, 119589, 31385]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [25308, 8247, 25327, 8187, 25351, 77, 8256, 70191, 109867, 109875, 20667, 25819, 26034, 51445,
    120416, 110341, 74581, 25830, 8561, 109894, 110301, 26404, 109779, 36339, 116002, 33184,
    118222, 28886, 9763, 39830, 10921, 13038, 40133, 20542, 1042, 31905, 82430, 84844, 110242,
    33337, 110437, 110465, 3286, 128334, 128292, 26496, 128400, 33357, 22355, 39926, 130779,
    62004, 85900, 23318, 103200, 3720, 112333, 112387, 83266, 61738, 26938, 77334, 12619, 12633,
    12652, 112568, 112588, 112612, 2918, 37890, 112951, 6286, 130798, 38043, 16233, 128627, 16449,
    16883, 114692, 114775, 129291, 121220, 17893]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [27258, 28287, 25308, 8247, 8137, 8187, 25351, 8916, 28329, 26034, 25819, 121664, 76740, 51445,
    29074, 8561, 9214, 33184, 28886, 26404, 26134, 9606, 118203, 110437, 71836, 129142, 129161,
    40133, 48810, 41556, 20257, 80408, 79674, 20801, 25838, 31905, 82426, 116112, 21309, 39830,
    10921, 128292, 129106, 33357, 13038, 77973, 11771, 48755, 30132, 23318, 13945, 30555, 12584,
    41614, 113202, 130090, 16233, 128738, 114775, 129291, 17893, 130307]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [27258, 28287, 8137, 58971, 28329, 130468, 75867, 8207, 116112, 121664, 130486, 76740, 29074,
    120341, 71836, 20257, 59067, 80408, 79674, 77107, 20803, 8561, 9214, 33192, 60376, 48599,
    9606, 84911, 118203, 77973, 11771, 129161, 40133, 129411, 41556, 25830, 31905, 93414, 39830,
    29172, 10921, 129106, 33357, 120395, 48755, 30132, 48810, 23318, 40831, 130810, 30555, 83266,
    63693, 4733, 130090, 130106, 24398, 130829, 6856, 130178, 130844, 130855, 130875, 130307]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [27258, 8118, 8137, 8187, 109810, 70191, 109867, 25819, 51445, 130486, 84911, 76740, 109779,
    109875, 121664, 84844, 39830, 71836, 20542, 80408, 9214, 82924, 60376, 110341, 120323, 120341,
    3286, 39926, 120395, 40501, 59067, 120416, 79674, 116002, 71184, 52389, 118222, 39574, 31905,
    1280, 110242, 118203, 110493, 21804, 33357, 22355, 54407, 48755, 3427, 120049, 80316, 48810,
    103200, 103313, 112387, 83266, 77326, 12633, 111995, 78249, 130890, 41556, 130898, 130090,
    130925, 130931, 38043, 130954, 130829, 117820, 68280, 121144, 114692]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [79158, 27258, 58930, 39156, 74536, 20166, 25466, 82180, 48298, 115817, 32294, 70020, 20234,
    59117, 49928, 8338, 76932, 25584, 74619, 35529, 76680, 59067, 130969, 33441, 76689, 31889,
    31785, 74644, 32722, 79320, 51915, 76735, 33272, 82792, 79674, 25916, 59173, 70124, 70156,
    35602, 36557, 121664, 79620, 28510, 29090, 79592, 28665, 48446, 32365, 82874, 79633, 39396,
    120313, 9025, 28531, 28583, 76756, 36507, 59571, 8642, 33297, 130988, 59473, 74750, 76855,
    21343, 59994, 77361, 52389, 39574, 84868, 102742, 59810, 21216, 60030, 71059, 109994, 75061,
    25964, 27693, 26076, 9195, 9555, 82898, 9756, 76794, 130996, 60376, 84890, 79920, 131009,
    32379, 131036, 131049, 59613, 26356, 26092, 80519, 84784, 131063, 131079, 84911, 76898, 60317,
    80217, 59972, 36594, 71690, 92729, 82941, 85608, 77382, 122042, 80253, 118203, 31956, 9375,
    120441, 38917, 36698, 36727, 32787, 131092, 85398, 120341, 82952, 131118, 74861, 131129,
    36649, 131147, 131162, 131181, 131187, 75302, 131212, 131216, 131242, 124597, 48755, 77250,
    54481, 110518, 83394, 124181, 61877, 83097, 131259, 83111, 131275, 77897, 131283, 104176,
    83036, 77935, 92842, 131302, 83488, 53280, 23014, 33706, 77094, 130502, 83522, 36776, 71836,
    47755, 53460, 2289, 76042, 122109, 131322, 131341, 129866, 37251, 70696, 61161, 75150, 131357,
    131363, 77179, 83427, 131387, 131399, 83463, 77877, 29172, 75272, 74935, 63062, 26544, 83542,
    131421, 116882, 29258, 121724, 29033, 84963, 60635, 11259, 36872, 131436, 131443, 131465,
    131480, 75430, 111430, 131493, 78113, 120737, 55325, 131510, 131520, 50257, 78195, 61672,
    26897, 30537, 34342, 83266, 26918, 121786, 83284, 74990, 13585, 79478, 78277, 131536, 26289,
    100474, 75231, 77501, 131555, 40501, 116259, 119000, 131576, 22424, 110851, 110947, 131599,
    120532, 75411, 35970, 10792, 60658, 74974, 38846, 129918, 130423, 124875, 131607, 63100,
    129975, 96949, 26760, 78006, 29715, 131617, 12030, 83613, 129180, 124330, 131638, 63152,
    131661, 2580, 34265, 124411, 111562, 83707, 78096, 83723, 131672, 13416, 131692, 112359,
    30519, 131697, 78211, 77660, 77688, 131716, 111782, 77324, 131729, 12556, 47689, 91699,
    131757, 131770, 130020, 122214, 78249, 83877, 78269, 55584, 37151, 2968, 37831, 83971, 131788,
    75008, 83390, 131797, 119844, 131809, 30172, 111244, 30202, 29309, 72695, 78026, 124884,
    62156, 3807, 131829, 131853, 37475, 131856, 48144, 53959, 131876, 3943, 131902, 131907,
    131931, 117257, 124943, 78133, 63882, 26843, 83226, 77298, 22702, 131938, 77705, 131959,
    131973, 61713, 81105, 120783, 83260, 37660, 30565, 124791, 112441, 72221, 79719, 83818, 26966,
    121796, 131995, 124982, 80036, 83308, 77740, 132009, 93532, 26263, 118627, 71613, 73024,
    72336, 63984, 64007, 63656, 77777, 119265, 132024, 132036, 63726, 132050, 83640, 120552,
    112241, 75511, 29819, 124710, 80956, 26822, 26858, 36010, 111090, 111125, 132072, 132080,
    62623, 124773, 13530, 22778, 132099, 104896, 81156, 112551, 132120, 112612, 62916, 120839,
    30683, 14068, 64040, 85018, 132136, 124999, 132159, 64157, 30781, 132162, 132176, 132200,
    132213, 36247, 64284, 132235, 84026, 14204, 132249, 132258, 132272, 75647, 105783, 5230,
    132302, 132316, 132335, 132341, 132353, 78345, 84056, 132383, 14528, 132395, 132413, 132417,
    132441, 64729, 51242, 132463, 132474, 132488, 132497, 132522, 132536, 132549, 132570, 132581,
    132594, 132612, 132629]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [65042, 132648, 5510, 35781, 65128, 132661, 132679, 132692, 132710, 132735, 65525, 132742,
    132755, 65541, 132773, 132792, 132801, 132821, 132836, 132859, 132878, 65793, 132881, 132908,
    46591, 132917, 27022, 132931, 132959, 65860, 73397, 65877, 132965, 132978, 133005, 133015,
    133036, 24112, 133054, 133069, 133073, 133102, 94413, 125513, 133118, 133126, 133146, 133164,
    66095, 98924, 133171, 133188, 117472, 79512, 125647, 133206, 133217, 15513, 112861, 130059,
    129524, 118811, 133241, 133261, 133275, 94860, 133283, 85066, 133299, 133318, 133333, 133350,
    133372, 133388, 133395, 125846, 84336, 84353, 133422, 84398, 133435, 133440, 133464, 133480,
    56676, 130090, 113341, 130697, 133490, 133517, 117555, 133524, 43495, 80104, 122792, 133536,
    130537, 133555, 133579, 133593, 133613, 133617, 133640, 130829, 6856, 66983, 133659, 133676,
    133686, 133706, 133725, 133739, 133749, 133769, 78617, 133786, 128566, 126357, 133794, 121037,
    133819, 73699, 78646, 117679, 67327, 113558, 113601, 126435, 133828, 133847, 126507, 133859,
    133885, 133900, 133914, 133930, 78701, 31222, 31245, 113817, 133950, 81594, 133958, 133979,
    31253, 133988, 134008, 134029, 134043, 134056, 123509, 134075, 134083, 134109, 134125, 67808,
    134130, 134159, 134174, 79762, 134179, 134201, 134210, 134227, 134243, 134270, 134284, 134294,
    134316, 134333, 57635, 114401, 134343, 126883, 134366, 134377, 134393, 134404, 134422, 68004,
    126958, 24632, 134435, 134455, 32185, 84597, 134472, 134488, 134501, 38318, 78769, 134513,
    134528, 68280, 121144, 134559, 134567, 68307, 121166, 134587, 134600, 17609, 134608, 121197,
    134628, 130761, 134643, 134668, 127156, 134682, 68377, 74085, 134703, 47894, 121959, 134707,
    134735, 134746, 134757, 84678, 78826, 134768, 127216, 134794, 127258, 134814, 17988, 79548,
    134820, 115103, 134833, 134862, 134869, 38475, 134892, 121294, 69050, 134902, 134914, 134930,
    134953, 18895, 134963, 134978, 134998, 31592, 69276, 38600, 127734, 79018, 79028, 27173,
    35000, 79079, 135013, 79813, 135028, 135041, 135057, 135086, 135094, 135113, 135120, 135138,
    31609, 75759, 19770, 135164, 135170, 79100, 135186, 135214, 135218, 135238, 135251, 135276,
    69753, 128968, 120234, 69819, 79150, 135283]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [36307, 2, 69916, 8109, 8137, 31655, 69925, 20217, 58971, 32248, 27273, 8118, 33225, 25367,
    8364, 69979, 51797, 51709, 28360, 35847, 69960, 76740, 25339, 94457, 121704, 39326, 109793,
    135300, 49960, 75867, 82892, 74630, 36525, 28470, 8468, 129815, 82270, 25666, 80408, 79207,
    52814, 84844, 130486, 71184, 76840, 1624, 33260, 35663, 116780, 1280, 60395, 110168, 36184,
    28790, 82681, 120049, 119102, 32327, 36393, 20429, 20493, 52873, 71047, 135321, 79606, 419,
    33192, 28686, 70753, 80236, 21522, 47625, 109976, 9019, 116040, 39881, 79648, 121641, 38962,
    120395, 26200, 135333, 9547, 1535, 120633, 120643, 135349, 36213, 135375, 116413, 39926,
    122499, 129849, 30258, 2792, 34381, 48717, 22914, 135391, 21215, 9214, 120281, 82924, 70894,
    32401, 120658, 29193, 135404, 135411, 110904, 112088, 11970, 11408, 112157, 34144, 135438,
    112222, 135447, 53761, 117101, 3786, 121756, 121774, 135465, 124491, 117345, 83786, 26930,
    124525, 112414, 135474, 120591, 124808, 54096, 83964, 135492, 37869, 13775, 71649, 112734,
    33379, 135513, 135520, 122716, 135539, 135564, 120890, 130898, 43143, 43616, 121868, 126312,
    120999, 135576, 78680, 135584, 135604, 135622, 113768, 67507, 84491, 114011, 67751, 135645,
    135654, 135667, 118419, 135691, 135706, 122901, 80346, 126913, 121917, 135726, 121112, 17072,
    117820, 114855, 121942, 135743, 57997, 135757, 135767]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [28299, 25239, 32216, 59002, 109779, 20542, 135786, 74714, 20516, 38910, 110039, 28485, 109810,
    116002, 123745, 38813, 85543, 22397, 70191, 33545, 36573, 9945, 38783, 121732, 110242, 110260,
    85639, 110554, 11012, 54407, 8314, 109875, 118177, 32443, 116223, 1028, 21665, 50897, 79328,
    22951, 110074, 120323, 11666, 3286, 110592, 54274, 33357, 11771, 121452, 71405, 80316, 71906,
    116978, 36963, 29343, 103200, 103313, 11512, 111995, 87109, 130890, 30616, 112909, 16137,
    135797, 113449, 135810, 113788, 126555, 84554, 135835, 126716, 114019]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [28299, 25278, 32216, 8170, 76664, 135845, 27386, 58990, 110401, 123745, 110039, 28485, 77107,
    110260, 22397, 47584, 8314, 70402, 29074, 32443, 33545, 59264, 9945, 38783, 9225, 38910,
    93414, 60055, 110074, 135864, 85796, 129106, 30132, 48810, 87109, 49479, 79328, 85543, 48599,
    11666, 110554, 77973, 11771, 77221, 61416, 129411, 80316, 86382, 135883, 36963, 30314, 72839,
    13708, 55708, 135894, 130077, 135914, 130178, 135931, 126555, 73775, 126716, 57081, 130307]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [28299, 25278, 74557, 59030, 32216, 59002, 32230, 59557, 76664, 26035, 74714, 123745, 28485,
    20516, 77107, 59264, 38783, 9217, 76967, 60055, 110074, 75125, 74871, 135864, 135943, 85796,
    11771, 135956, 22397, 87109, 47584, 70400, 32443, 33545, 49487, 79328, 35899, 85543, 110401,
    70860, 11666, 77973, 61416, 135973, 129411, 80316, 30132, 63087, 48810, 63736, 30314, 72839,
    62681, 87183, 135987, 136006, 136026, 130178, 67444, 126555, 136035, 68408]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [74557, 59030, 59002, 74574, 32230, 51564, 8257, 20542, 135786, 116002, 70314, 74714, 26035,
    20516, 118177, 121732, 25396, 49479, 59264, 136055, 121692, 75125, 82738, 109810, 109875,
    116223, 9217, 76967, 85543, 60258, 85796, 61416, 63087, 70191, 52371, 79328, 35903, 38813,
    80296, 120323, 85639, 136074, 40077, 11749, 120400, 136095, 54407, 135956, 75377, 136097,
    135973, 80316, 71906, 116978, 11435, 36963, 75483, 29351, 136124, 103313, 55177, 72839, 62762,
    11512, 62781, 136137, 111925, 112525, 54119, 66658, 135797, 136006, 136149, 136026, 67444,
    84554, 136175, 136182, 57727, 84579, 68408, 136194, 17760]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [36307, 2, 8099, 28299, 25278, 8137, 32216, 69925, 25351, 25367, 32248, 58971, 8170, 20217,
    27273, 58990, 32230, 25339, 25804, 69979, 47584, 75867, 69960, 27386, 718, 28360, 28450,
    28329, 76664, 20493, 32751, 39326, 33545, 136218, 76740, 80408, 49487, 129126, 35883, 129815,
    36525, 25666, 76840, 33260, 32451, 28485, 79606, 28478, 82270, 435, 77107, 60395, 60055,
    28788, 116413, 20803, 32443, 52814, 52873, 9994, 121641, 82681, 136229, 129896, 59164, 31881,
    59264, 21161, 109976, 120633, 10921, 11666, 123947, 10425, 95532, 35663, 9547, 70894, 70753,
    70664, 82430, 9606, 79648, 60952, 26166, 77070, 79698, 26013, 135361, 135864, 129106, 38962,
    11771, 136245, 129849, 22397, 94666, 36989, 30314, 136258, 124491, 48717, 49115, 87109,
    136285, 70402, 26018, 32401, 39881, 136299, 72561, 93591, 85796, 11122, 77973, 30054, 94612,
    61416, 136305, 129411, 30132, 48810, 30258, 86382, 93105, 136321, 34144, 71147, 29872, 124438,
    50251, 51183, 72839, 21608, 136343, 30555, 130516, 62681, 32550, 63493, 136361, 124808, 34381,
    112629, 77768, 13708, 87183, 71649, 135520, 136368, 136397, 78551, 66859, 43616, 136415,
    136429, 136434, 136450, 135604, 130178, 135931, 126555, 136470, 136491, 130844, 75725, 126913,
    136509, 126970, 126997, 136514, 136539, 136553, 31354, 121942, 136565, 135743, 130307]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [69916, 31655, 8118, 123720, 8364, 74595, 33225, 94457, 74630, 650, 123745, 109793, 135845,
    1624, 8314, 85543, 110039, 135333, 29074, 9945, 38783, 130486, 39926, 36393, 25410, 8561,
    82892, 9214, 1028, 50197, 120049, 110775, 26751, 95502, 34105, 36963, 129989, 26930, 112414,
    37869, 113832, 135726, 122925, 114855, 57997]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [28287, 123720, 69942, 74595, 25410, 95176, 115989, 25838, 650, 50809, 123745, 1624, 136582,
    82204, 76824, 85154, 60258, 9945, 82461, 9763, 85490, 29447, 136596, 95502, 40942, 29074,
    36393, 8461, 59745, 60448, 10033, 51197, 50197, 136612, 61996, 23318, 63736, 26751, 129022,
    124454, 116667, 12584, 61814, 13654, 7132, 122925, 136627]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [35156, 62, 69942, 8118, 74557, 33417, 59030, 28381, 25410, 59540, 51709, 74595, 26035, 136654,
    74630, 650, 419, 85154, 76948, 9019, 76824, 27404, 35948, 70493, 136657, 40942, 20283, 76967,
    71047, 50197, 22996, 61248, 61405, 23318, 79289, 55536, 136676, 136691, 136715, 78742, 122925,
    136735]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [69916, 31655, 8118, 74557, 8364, 62, 59030, 51709, 28381, 31735, 74630, 109793, 26035, 136654,
    85543, 9019, 135333, 20283, 71184, 33192, 80236, 1624, 84844, 110168, 61405, 36393, 9214,
    116780, 79328, 76967, 120643, 71047, 60258, 110904, 63736, 34105, 26930, 136691, 136035,
    135726, 122925, 135757]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [36307, 69916, 28299, 25278, 74557, 8137, 32216, 8118, 25351, 69925, 62, 20217, 58971, 69942,
    51564, 32240, 69960, 27273, 35509, 76655, 25367, 69979, 25804, 59030, 59002, 32661, 59089,
    32230, 31735, 76664, 20283, 47584, 8257, 28339, 27450, 28381, 419, 74817, 47424, 75867, 26035,
    70191, 39326, 76740, 136218, 59540, 25666, 32698, 79207, 59454, 129815, 70922, 59709, 435,
    49487, 74630, 80236, 59684, 9019, 79868, 59966, 79606, 28544, 76840, 71090, 108796, 20803,
    25555, 52039, 74871, 135329, 59164, 82270, 59518, 71184, 33184, 76948, 109976, 60055, 70493,
    136750, 59941, 135361, 135943, 75360, 136763, 32327, 38781, 110009, 35899, 38893, 9148, 71047,
    70860, 52285, 60960, 135864, 136612, 54377, 61379, 61405, 61416, 26198, 61070, 75348, 61094,
    77279, 10173, 23189, 29066, 136775, 136321, 136787, 30314, 136814, 29872, 77587, 46321, 55536,
    62943, 79758, 77805, 71649, 52371, 70753, 75073, 76967, 60395, 79648, 85796, 129106, 29052,
    128431, 136829, 78041, 63291, 54088, 79289, 4224, 136839, 21608, 30555, 77334, 62681, 62713,
    62795, 61805, 62880, 77768, 49115, 136285, 49651, 13708, 63027, 136862, 136871, 136889, 88628,
    67155, 113494, 78629, 67250, 67535, 136468, 75725, 136898, 136035, 136715, 78742, 126997,
    136539, 136924, 68437, 136735, 58232, 136935, 78923, 78935, 121364, 69681, 39137]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [2, 8099, 8364, 136956, 51654, 51709, 28360, 109793, 52814, 33545, 59651, 9217, 110168, 121641,
    36525, 35663, 28478, 9214, 79328, 120633, 116040, 75125, 82681, 38962, 80316, 30258, 62197,
    136969, 62481, 34381, 111225, 43616, 135604, 136981]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [2, 25232, 8170, 33417, 35156, 74595, 35883, 70049, 59651, 28360, 33545, 8822, 32401, 28478,
    36525, 74812, 28485, 35663, 49490, 45820, 52814, 70664, 9606, 121641, 77459, 36838, 38962,
    136994, 137022, 80005, 137037, 136691, 79535]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [25232, 35156, 70267, 59135, 51654, 70420, 35883, 48486, 93299, 59651, 137041, 93278, 70049,
    74812, 52815, 79359, 49800, 27404, 77816, 137061, 79269, 36838, 29603, 49490, 45820, 79328,
    120633, 60245, 9606, 76924, 137079, 71327, 137088, 80316, 62481, 78228, 61732, 108644, 111225,
    55667, 43616, 80117, 136981, 79535, 45209]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [25232, 58949, 79180, 51654, 70079, 70049, 70529, 109852, 9217, 50896, 52815, 137041, 70194,
    36525, 59651, 39768, 70420, 77816, 59713, 36838, 38962, 77999, 60102, 79328, 84844, 60245,
    75125, 76924, 136095, 71327, 80316, 37318, 62197, 62481, 61662, 96594, 83315, 111225, 136981,
    80346, 137106, 118031]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [2, 69916, 74557, 31663, 69925, 58971, 27273, 28318, 32230, 51564, 74574, 8118, 59089, 33225,
    69979, 25367, 59030, 51709, 59002, 33428, 47585, 8257, 25389, 109793, 38855, 82738, 32754,
    20542, 75867, 70400, 26035, 49479, 74714, 59260, 59411, 59709, 71184, 59557, 76840, 79207,
    419, 59264, 52815, 59684, 25530, 36525, 25666, 80236, 71223, 82814, 82827, 52039, 33192,
    70922, 84817, 60408, 70191, 74630, 9217, 116780, 9019, 70529, 26018, 118243, 60395, 60055,
    80296, 135321, 137134, 29166, 72491, 72504, 82768, 52371, 47625, 76967, 70836, 84769, 28781,
    76891, 137142, 77012, 82681, 137160, 60693, 71243, 84861, 124226, 137176, 137198, 82924,
    50896, 70786, 59713, 3107, 84844, 77157, 59891, 71047, 60258, 75125, 50160, 137213, 60597,
    38962, 54407, 61416, 61094, 135973, 135333, 30258, 83626, 9214, 70753, 110013, 35899, 121641,
    46253, 124153, 60801, 137223, 60852, 60586, 137236, 29193, 135404, 85796, 77973, 121452,
    136095, 61405, 120049, 26200, 75348, 75377, 63087, 112088, 11970, 136787, 55020, 83693, 77587,
    63300, 2792, 83728, 77633, 137260, 137274, 62481, 72839, 61757, 112414, 112478, 137289, 11512,
    62795, 62825, 34373, 111925, 26990, 83315, 77768, 62943, 79328, 75117, 60865, 34001, 32014,
    61291, 135361, 137300, 120400, 61952, 135956, 136097, 80316, 71906, 63736, 83562, 75449,
    84977, 71525, 124295, 137319, 137343, 62188, 37414, 97219, 78067, 72813, 63819, 103313,
    121756, 55177, 80929, 111044, 62320, 12302, 62406, 13382, 78178, 54088, 129022, 135465,
    119261, 37630, 63428, 63447, 62681, 137350, 62713, 135474, 111849, 124808, 62781, 63522,
    54096, 83334, 62880, 121827, 54119, 77752, 30616, 55604, 37772, 79758, 63002, 83964, 37869,
    119075, 63027, 71649, 83998, 84012, 137363, 137389, 137396, 137419, 64575, 137431, 137452,
    137456, 64853, 85026, 65038, 84142, 137483, 78406, 137500, 137518, 84164, 137527, 137550,
    137560, 73387, 85052, 42587, 65940, 73449, 31038, 125497, 66144, 137578, 136862, 137597,
    135987, 135564, 66467, 137611, 137616, 137633, 84376, 137656, 66658, 136889, 88628, 137666,
    135797, 67155, 84447, 67250, 67293, 78680, 135604, 67444, 67535, 84491, 137691, 84554, 137698,
    80323, 136035, 137724, 137729, 137748, 89569, 57727, 51522, 80346, 17072, 137765, 68127,
    117820, 114853, 84649, 136924, 68408, 135743, 136194, 17760, 136735, 57997, 135757]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [36307, 8109, 8137, 44, 58949, 51797, 28360, 20217, 69960, 36339, 74581, 20516, 116002, 129815,
    70194, 31883, 82892, 35663, 121692, 25396, 109810, 60102, 82270, 60212, 137791, 116040,
    122292, 110119, 54347, 137796, 109875, 32327, 118177, 79606, 28470, 59828, 1280, 137816,
    52865, 71696, 85639, 137835, 77246, 137849, 112222, 122464, 118360, 26930, 73534, 67304,
    137867, 67507, 16877, 137876, 84579, 135767]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [36307, 8109, 32216, 8137, 25278, 51797, 20217, 28381, 32240, 76664, 31735, 51654, 109810,
    20516, 129815, 76740, 39326, 69960, 59540, 28360, 31883, 110168, 28788, 135943, 35663, 8468,
    76948, 120633, 116040, 70860, 74871, 79698, 135864, 11122, 48810, 112222, 30314, 78041, 26930,
    124525, 135391, 137901, 43616, 113494, 135576, 67304, 136026, 84579, 136539, 137904]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [36307, 32216, 25232, 8137, 25278, 58949, 20217, 69942, 51797, 76664, 28381, 28430, 51654,
    74817, 76740, 59540, 70194, 59651, 8468, 25555, 60102, 76948, 71696, 60226, 80272, 137928,
    60245, 894, 77999, 137939, 32327, 70545, 38781, 36616, 70860, 79698, 61365, 61379, 77246,
    10464, 129411, 77294, 78041, 79424, 137961, 61805, 63568, 61841, 137976, 67304, 67507, 84499,
    67690, 67767]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [44, 25232, 20133, 8137, 74691, 84741, 58949, 25396, 36339, 74581, 49454, 70000, 51808, 70194,
    109810, 70458, 129587, 20516, 60110, 121692, 51654, 82837, 82892, 71130, 82270, 59350, 59540,
    137991, 38781, 59586, 76948, 52818, 71696, 70562, 60212, 60226, 72429, 83415, 61365, 137796,
    122155, 137961, 138013, 31883, 59836, 1280, 107559, 60245, 36616, 83144, 29493, 60610, 128431,
    138025, 85003, 62137, 61624, 72795, 62269, 122464, 55159, 62374, 72151, 29945, 63568, 14038,
    112050, 61841, 64110, 138045, 35768, 84222, 138048, 73534, 84455, 67507, 84518, 137876,
    138079, 138081, 138106, 84579, 84721, 138121]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [2, 31663, 58940, 20133, 25289, 69925, 59002, 48298, 143, 138013, 109810, 118928, 20309, 25396,
    109779, 20516, 36339, 59067, 25530, 59215, 51709, 35847, 28393, 31883, 118531, 82792, 59216,
    20542, 74714, 70191, 74644, 70529, 59136, 129587, 35602, 135786, 116002, 82270, 138139,
    136055, 51999, 135300, 28856, 138159, 49960, 9214, 110352, 70864, 76756, 120633, 1624, 128312,
    118251, 138165, 28633, 32892, 130486, 31789, 79606, 71184, 52389, 116780, 79328, 1280, 21522,
    76967, 110149, 76998, 33260, 110086, 77826, 80296, 82667, 9595, 110119, 118203, 59586, 59739,
    3107, 84784, 122292, 110100, 121641, 36202, 25871, 74750, 76855, 120643, 28781, 138191,
    122042, 138196, 120323, 120341, 108885, 138208, 121692, 82924, 131121, 28622, 138237, 60071,
    121732, 9841, 85398, 59810, 109953, 30009, 137816, 118165, 28886, 38813, 107559, 116119,
    84911, 33184, 1535, 84844, 59571, 80236, 21129, 11113, 138250, 36594, 85639, 61270, 135404,
    120087, 71836, 120400, 121452, 135956, 138257, 110712, 40206, 9217, 9547, 8942, 70786, 70973,
    124226, 72506, 107582, 77897, 138281, 138292, 110505, 137236, 23014, 118329, 122073, 116838,
    130502, 138319, 138335, 11749, 120687, 50962, 120395, 54407, 3427, 120049, 138342, 122109,
    131322, 138365, 110904, 137796, 71721, 138374, 46253, 131373, 77398, 124194, 32498, 22973,
    72461, 60803, 138397, 137213, 110617, 30062, 61445, 71405, 131333, 135333, 75449, 124875,
    78024, 138409, 138416, 138025, 137939, 111428, 131501, 86008, 137319, 112261, 3721, 97219,
    55020, 122618, 83693, 131856, 30521, 96588, 61683, 117345, 138444, 34338, 138459, 129616,
    63002, 26076, 124589, 83427, 138465, 138483, 138506, 138517, 60841, 138543, 61078, 40501,
    30266, 138545, 26760, 112118, 122585, 11970, 138572, 138578, 138601, 111415, 138612, 124295,
    135447, 36997, 138632, 103200, 83640, 120552, 29361, 138640, 119066, 123198, 30356, 131853,
    138663, 122125, 117216, 83723, 138679, 78133, 55436, 138695, 138708, 61643, 121774, 50251,
    62481, 135465, 117281, 37630, 138729, 30539, 105294, 138741, 138765, 37636, 138777, 111127,
    111718, 128456, 135474, 11512, 138785, 112488, 138811, 132120, 112612, 138828, 138835, 23658,
    55502, 121827, 77752, 63568, 130890, 138848, 83929, 138866, 138889, 63022, 37842, 119075,
    60827, 71801, 138907, 138925, 116978, 37391, 11435, 136124, 138939, 124358, 124912, 103313,
    138948, 138967, 111044, 12302, 40736, 118771, 83185, 26837, 120753, 119261, 62572, 117322,
    111671, 138990, 77705, 138996, 130588, 132080, 120783, 83260, 139013, 13530, 62733, 120591,
    139034, 124808, 128399, 137289, 33013, 120789, 22827, 136137, 124980, 111925, 112505, 112525,
    130020, 82521, 139051, 112588, 112602, 111961, 83315, 22914, 139066, 55600, 29980, 118652,
    119289, 62977, 139074, 83964, 55735, 30699, 139095, 139106, 139135, 139143, 139164, 30781,
    139177, 139196, 139212, 139222, 139235, 139255, 139268, 139292, 14191, 139306, 87515, 139313,
    64372, 139336, 87610, 41896, 139358, 5190, 73251, 139367, 139388, 139398, 14337, 139419,
    139430, 5510, 109176, 139455, 78408, 139470, 139486, 139502, 139508, 139530, 139541, 139562,
    139583, 139584, 125326, 108273, 139609, 139616, 139633, 139662, 139665, 139689, 85052, 139708,
    132965, 133069, 139725, 139729, 139752, 139764, 139789, 139797, 139811, 139836, 139840,
    139862, 94836, 139879, 121564, 139897, 139913, 112941, 139922, 139944, 139952, 139971, 120873,
    139988, 140007, 140022, 140043, 66492, 140061, 133335, 140066, 122740, 117526, 125808]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [140089, 140100, 120890, 130898, 66568, 66581, 140117, 140140, 122769, 140158, 140166, 137980,
    137658, 66648, 140177, 140200, 56704, 140217, 140224, 66799, 15885, 15916, 130925, 130697,
    140240, 140264, 130537, 113370, 133555, 66873, 140282, 140301, 140313, 140322, 140348, 140364,
    140375, 140393, 140409, 113431, 140416, 140441, 135797, 140452, 140465, 16149, 140485, 136006,
    133715, 140505, 113475, 128564, 140518, 133794, 140528, 140557, 78680, 140562, 140576, 135584,
    113626, 117694, 113632, 140597, 67497, 126540, 67507, 133930, 122837, 31222, 140611, 113817,
    140632, 140652, 33129, 73837, 67670, 84554, 123515, 140665, 16594, 140672, 134075, 140691,
    140707, 80142, 67852, 57262, 140730, 136035, 140747, 140754, 140776, 140796, 140813, 122282,
    137876, 140828, 136182, 114284, 140844, 135706, 122881, 140849, 140865, 140882, 122901, 80338,
    134393, 140903, 121917, 140920, 121089, 121112, 140935, 140957, 84597, 140967, 126988, 68188,
    140990, 78769, 117820, 68280, 121144, 27131, 114710, 49290, 114738, 17609, 141007, 129255,
    141015, 141035, 76606, 141054, 141063, 134768, 114929, 141073, 141097, 114955, 57997, 127200,
    119575, 141118, 68497, 121263, 141131, 135767, 141140]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [44, 8109, 25239, 8118, 79166, 69960, 141166, 25339, 8181, 25327, 28318, 51796, 59030, 115855,
    58949, 115806, 74574, 115908, 141183, 82738, 141184, 120416, 70194, 118599, 28400, 141200,
    32281, 28360, 74581, 118517, 25819, 51424, 20944, 109875, 33276, 95701, 79320, 70314, 82892,
    20744, 8916, 118562, 36525, 47316, 76735, 59557, 141223, 781, 35529, 120360, 85341, 141240,
    79920, 60176, 120443, 110074, 60110, 1028, 141263, 52714, 52893, 110133, 52152, 28917, 109826,
    110301, 120281, 9301, 9533, 101691, 21283, 141277, 70458, 60478, 39674, 59828, 38783, 110372,
    116246, 76891, 79682, 110219, 60683, 121439, 3423, 59998, 116223, 118222, 79215, 116320,
    52632, 52341, 8963, 52500, 123113, 28581, 59795, 141290, 141307, 75166, 54268, 110493, 116829,
    123450, 29208, 122495, 47463, 61106, 112306, 94496, 100346, 116337, 38893, 52873, 60080,
    110406, 30019, 141315, 141338, 141356, 110465, 141368, 141389, 122092, 71130, 116462, 53580,
    95240, 122566, 141399, 86395, 93641, 117081, 111489, 117145, 75509, 117178, 123209, 121531,
    141420, 96563, 23574, 4376, 117426, 121655, 118635, 27638, 141438, 112717, 122061, 118396,
    71059, 110061, 33245, 122327, 52818, 110178, 28903, 141452, 141468, 141487, 141503, 120658,
    10979, 85759, 71842, 122499, 77241, 77260, 110792, 110808, 122382, 26751, 141519, 112139,
    141531, 54803, 83589, 141542, 117046, 141562, 3885, 141572, 111545, 122464, 117191, 48952,
    141594, 55176, 54013, 118360, 96518, 111067, 46378, 78165, 54072, 12393, 141600, 51224,
    137274, 22702, 123649, 123674, 141624, 72207, 112387, 111688, 122167, 83790, 141642, 123261,
    29929, 141659, 76071, 55465, 141670, 120831, 141682, 62894, 63991, 2955, 119265, 37827, 11630,
    30626, 14038, 54234, 83086, 141708, 123491, 141724, 141741, 141753, 141774, 141788, 141797,
    64345, 141819, 141829, 141848, 141869, 141887, 141895, 141918, 132917, 141935, 117457, 66311,
    66347, 122715, 112909, 130642, 141944, 141955, 113040, 113084, 141974, 66662, 141999, 142003,
    113300, 38043, 142024, 67384, 56938, 80116, 123282, 119393, 114032, 126792, 142032, 114317,
    114423, 114437, 142061, 142073, 142089, 142100, 121584, 122922, 46734, 142113, 142137, 142157,
    17753, 119639]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [38694, 84743, 20164, 118147, 123586, 20547, 8510, 20594, 115971, 341, 115894, 35663, 142167,
    9679, 21268, 92343, 142178, 1173, 9730, 70562, 33337, 20875, 1397, 80253, 51445, 8417, 77360,
    50017, 50897, 109994, 29493, 122140, 142200, 118176, 36573, 60028, 52814, 980, 116792, 59615,
    142218, 142229, 61181, 1987, 142252, 110600, 79876, 83157, 36852, 122363, 62004, 122539,
    142257, 116960, 118750, 142282, 119884, 116600, 142298, 142309, 118799, 5065, 4456, 4479,
    142328, 142344, 142354, 142375, 142398, 142405, 142430, 142438, 142452, 142464, 142492,
    122787, 117718, 142510]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [38694, 84743, 20164, 20217, 25852, 8510, 115971, 340, 115894, 35663, 1403, 9730, 92343, 20667,
    8417, 50897, 9555, 80253, 4492, 51445, 70120, 52814, 109994, 9373, 77033, 142526, 119102,
    122140, 61829, 26289, 33225, 36573, 60028, 50017, 47625, 116792, 92712, 59615, 84769, 142542,
    77435, 110600, 10371, 118351, 131242, 122363, 62004, 119146, 29715, 142554, 119884, 116600,
    37485, 111647, 142309, 136339, 142570, 142581, 5065, 55485, 4440, 4479, 116754, 142328,
    142354, 129646, 142604, 5464, 5754, 51270, 65828, 142608, 142430, 46591, 132959, 125513,
    142628, 142464, 117547, 122787, 113402, 142641, 123530]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [69916, 84741, 20166, 32230, 20217, 20433, 25852, 92981, 70156, 80406, 59117, 8375, 35663, 1397,
    9730, 92343, 77361, 70562, 49928, 79674, 50896, 9555, 85543, 60448, 142668, 29493, 4492,
    36393, 142178, 33501, 142675, 109994, 52929, 47625, 131145, 124153, 83463, 79876, 10384,
    119102, 29715, 26271, 26289, 33225, 50017, 84769, 61857, 2021, 110592, 77090, 118351, 83157,
    80316, 75430, 142694, 142711, 72714, 142729, 83728, 72151, 122140, 55485, 64112, 142354,
    129646, 142746, 65828, 132959, 84398, 15834, 142752, 142769, 123530, 142510, 142796]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [38694, 84741, 39201, 123586, 92981, 20433, 80406, 115971, 8375, 142801, 142178, 142817, 116792,
    92343, 48481, 1397, 70566, 50896, 9373, 9555, 142668, 4492, 142200, 70120, 74630, 33501, 9679,
    50017, 142675, 83463, 29493, 92849, 72151, 122140, 26289, 33225, 118176, 36563, 142847, 60028,
    70930, 52922, 52929, 59615, 142218, 84769, 71030, 26383, 142857, 61857, 142872, 142891, 10384,
    142901, 36852, 75430, 119146, 142257, 84977, 118750, 72714, 142282, 119884, 116600, 142298,
    111647, 142915, 13443, 142309, 118799, 55508, 142344, 142929, 142954, 142375, 142398, 5464,
    142970, 142746, 142628, 92911, 142464, 142492, 122787, 142991, 142995, 67539, 142769, 142510]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [8109, 25239, 8118, 79158, 69916, 20166, 69960, 20217, 25339, 32260, 28318, 51797, 59117, 82738,
    143020, 141179, 120416, 35663, 33225, 70156, 340, 49928, 93016, 32281, 121704, 28360, 8804,
    70124, 76735, 109875, 79674, 94457, 39396, 51919, 100724, 32327, 70314, 36525, 82892, 25666,
    36393, 59994, 116223, 120360, 419, 47625, 60176, 25819, 1028, 101691, 100346, 52632, 110242,
    35962, 52371, 52814, 71690, 28581, 9555, 71047, 110260, 110074, 35529, 79322, 79207, 8963,
    9019, 79920, 9730, 32401, 75963, 120281, 25964, 8946, 84769, 21067, 124153, 110592, 27787,
    121439, 131421, 119102, 22951, 109994, 92712, 38893, 143026, 60683, 131145, 137134, 83463,
    2021, 110465, 110554, 10979, 77935, 118351, 29229, 93641, 74990, 118177, 39574, 71059, 82952,
    9140, 32797, 102742, 82941, 38917, 116040, 141315, 131357, 141307, 143047, 124181, 3286,
    143071, 54274, 53280, 131242, 77260, 110792, 80316, 96975, 141399, 86395, 117145, 75509, 3885,
    141572, 111545, 118360, 83728, 112414, 75560, 143080, 143099, 55485, 4492, 119265, 30626,
    26289, 28686, 70894, 109976, 52873, 110178, 143114, 143135, 26450, 37191, 131302, 39926,
    83542, 122499, 76042, 110846, 112088, 112096, 112139, 111396, 29715, 111012, 62156, 112214,
    37414, 117152, 143138, 37485, 48144, 121756, 143159, 80943, 30508, 87029, 55355, 54072,
    137274, 22702, 143179, 78203, 112387, 121786, 112644, 97647, 105438, 141657, 142581, 116718,
    120831, 26271, 54119, 118635, 120839, 120854, 83901, 37869, 13775, 143197, 75590, 64063,
    23757, 64112, 141753, 129646, 143204, 129477, 143226, 125167, 143240, 143261, 143274, 30879,
    142604, 65099, 143290, 51270, 65828, 132917, 125513, 133146, 112734, 112745, 112909, 143299,
    130642, 92911, 137633, 43143, 133440, 66604, 143326, 66626, 67015, 143340, 113449, 143348,
    120991, 67179, 121868, 143374, 113550, 136149, 67327, 143377, 67384, 143407, 133847, 80116,
    133900, 84491, 143416, 114011, 16726, 122262, 57461, 114368, 114423, 123530, 126927, 67979,
    143436, 143446, 121166, 121944, 76554, 121959, 127196, 17753, 127246, 142796]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [36307, 84741, 8187, 32230, 74574, 8364, 115855, 51445, 118599, 33477, 115806, 95697, 143457,
    20744, 118517, 27412, 20944, 8417, 20667, 8510, 109826, 8513, 20493, 143477, 136654, 59557,
    110301, 9533, 38910, 110168, 36683, 80253, 116462, 9027, 60028, 33245, 52341, 52818, 110219,
    75877, 54268, 3423, 122092, 61106, 62004, 121531, 122061, 118396, 59265, 9301, 39674, 59828,
    38783, 50897, 31726, 110061, 21283, 116356, 120441, 110341, 110493, 116829, 21804, 110588,
    77094, 110808, 119146, 123133, 122566, 93121, 111489, 117178, 122464, 53959, 55176, 111596,
    51224, 122155, 4376, 123261, 13549, 143503, 143518, 76071, 117434, 61829, 121655, 27638,
    37827, 4673, 123491, 117457, 120903, 66662, 113275, 114317, 142641, 142073, 121584, 121197,
    142157]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [36307, 8137, 32294, 27273, 32248, 20234, 25367, 8364, 59173, 8314, 123745, 69979, 8417, 110301,
    8468, 21216, 20944, 120313, 27412, 110406, 115806, 8513, 85543, 109826, 20493, 39326, 9945,
    38910, 110168, 131063, 116462, 62004, 60030, 60376, 110061, 52347, 82245, 27546, 75877, 80253,
    36727, 36213, 116413, 47755, 63100, 121531, 70753, 120441, 110341, 21804, 77094, 75302, 36776,
    33357, 38962, 29033, 22397, 11888, 111359, 120731, 117101, 41364, 3786, 117178, 55176, 111562,
    13453, 77688, 124789, 131995, 111970, 77777, 37831, 63726, 75008, 112780, 15402, 143531,
    143541, 143567, 120999, 121014, 143571, 57081, 135645, 121197, 68408]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [36307, 44, 84741, 8137, 51564, 58971, 25466, 25367, 59030, 20234, 74574, 32230, 118599, 82874,
    74630, 77361, 85543, 80253, 75867, 131063, 36727, 60030, 59828, 32379, 110168, 36213, 10384,
    83157, 122092, 61106, 29033, 63087, 75430, 2792, 13416, 63726, 32722, 70753, 96079, 53228,
    33706, 77094, 71842, 71906, 122464, 131876, 55177, 3943, 111562, 62385, 62422, 77298, 72839,
    122155, 77688, 4376, 54096, 122214, 77777, 37831, 94750, 75008, 84353, 66662, 15834, 142752,
    138106, 57727, 84579, 121584, 84619, 74085, 142157, 68408, 78826, 17760, 84702, 68549]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [44, 51564, 84741, 25466, 20234, 59030, 115806, 74581, 58949, 115855, 32230, 118599, 141200,
    70194, 60110, 74619, 118517, 33272, 118562, 59557, 70836, 20744, 95697, 77361, 142675, 76932,
    33245, 781, 85543, 9533, 52929, 60448, 74574, 20944, 70458, 39674, 85341, 59828, 59617, 52341,
    52500, 96079, 76891, 120443, 86150, 79876, 10384, 83157, 3423, 122092, 71130, 116462, 61106,
    111489, 121531, 143593, 4376, 94496, 50896, 110061, 123115, 52818, 9375, 110406, 143601,
    142542, 141468, 141487, 141503, 72553, 29493, 54268, 110493, 53228, 21804, 77090, 77241,
    141519, 141531, 143618, 72795, 117178, 122464, 123209, 131876, 55176, 111562, 62422, 143637,
    72151, 131520, 96563, 72207, 143653, 123261, 27638, 37831, 116737, 83915, 112698, 14038,
    54234, 123491, 30682, 143673, 84012, 143680, 141848, 65793, 142746, 143705, 117457, 141936,
    66662, 15834, 142752, 117725, 142032, 114317, 142769, 121584, 143720, 142157, 17760]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [44, 8109, 74557, 69916, 79158, 8118, 84741, 20166, 32230, 51564, 28318, 32260, 69979, 59038,
    58949, 25466, 74613, 141198, 74581, 109793, 59117, 82738, 95863, 93016, 340, 70194, 143020,
    38851, 120416, 26035, 33225, 70156, 76735, 33272, 49928, 59260, 76932, 118517, 70400, 82892,
    74630, 70314, 36525, 143732, 120443, 79674, 74574, 79320, 59557, 77361, 70836, 32379, 109879,
    60110, 101691, 35899, 52632, 85543, 60258, 50896, 71690, 59617, 32787, 9555, 79920, 70458,
    96079, 52818, 59891, 38917, 71664, 52929, 59713, 71223, 143756, 84769, 86150, 29493, 77877,
    53228, 10384, 83157, 71130, 14038, 85341, 52371, 79207, 39574, 109986, 82941, 70562, 143770,
    124153, 84861, 143114, 137198, 143789, 72553, 2021, 2076, 53280, 83513, 85796, 121439, 29219,
    137300, 131242, 137835, 10510, 121724, 80316, 63087, 71906, 75430, 31848, 141531, 29715,
    85003, 137849, 93641, 62188, 83626, 75511, 141568, 55177, 111562, 83707, 83728, 62422, 56019,
    131938, 119265, 37831, 54174, 94750, 112050, 26289, 59836, 70894, 71059, 82952, 70711, 9140,
    52865, 9019, 91528, 131145, 83097, 141487, 86130, 83463, 77935, 77090, 135361, 118351, 143805,
    83526, 61038, 61316, 122092, 37201, 142901, 77260, 54481, 61106, 110792, 112088, 111396,
    143618, 142711, 111012, 141542, 34191, 37414, 143823, 72795, 122464, 48144, 121756, 131876,
    3943, 80929, 80956, 143839, 143840, 62385, 62406, 79424, 72151, 77298, 137274, 72839, 62512,
    122155, 72207, 143653, 141642, 29927, 29945, 26271, 118635, 37151, 116737, 83897, 30626,
    83915, 112698, 83084, 75008, 81224, 64112, 84012, 64157, 143857, 129646, 132235, 143877,
    143680, 132335, 143902, 143911, 65250, 84222, 143932, 65797, 143942, 15262, 143705, 133146,
    88164, 73534, 133217, 73562, 143953, 137578, 88314, 133275, 56460, 133318, 133350, 133395,
    84353, 133422, 122752, 84398, 56637, 66662, 15834, 143970, 142752, 143993, 143374, 67327,
    113558, 135604, 144014, 117725, 84491, 84518, 144027, 137724, 144035, 89569, 134294, 138106,
    142769, 123530, 89903, 51522, 84579, 17072, 84619, 144052, 68408, 17760, 135757, 68549]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [69960, 115806, 51796, 20552, 123720, 141200, 8375, 118599, 20217, 28360, 32327, 92981, 47625,
    20709, 82837, 142675, 70930, 8963, 144066, 51924, 51836, 142178, 118562, 9533, 33245, 52500,
    123115, 143026, 60176, 137791, 36616, 110406, 60683, 72429, 27787, 85814, 117145, 2809, 4376,
    54214, 59998, 120360, 100346, 116337, 144080, 110592, 144106, 54384, 112139, 111489, 3885,
    144123, 123209, 118360, 30508, 120736, 121531, 143637, 22702, 123261, 141657, 123491, 30682,
    64040, 138045, 141741, 143240, 144143, 141848, 125513, 112909, 130642, 141955, 144151, 142032,
    126927, 121584, 143720, 17753, 114975, 127246]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [69960, 58971, 75867, 8375, 20217, 28360, 32327, 28665, 82874, 144166, 47625, 32722, 123115,
    131162, 144066, 60934, 21343, 25964, 77133, 82898, 137791, 131063, 36727, 137134, 110592,
    33706, 11408, 117145, 13416, 77688, 4376, 74990, 76840, 52815, 27693, 144190, 71696, 9375,
    71243, 143135, 60586, 54347, 61020, 11718, 144106, 38962, 110518, 29033, 144205, 12030,
    144216, 61624, 3885, 118360, 30508, 2792, 120737, 22702, 123261, 77777, 14068, 64040, 138045,
    137389, 143240, 103642, 82531, 144239, 144245, 144265, 125513, 79512, 130642, 141955, 137633,
    67384, 133828, 137867, 67440, 144280, 144294, 126927, 121584, 17753, 127246]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [25232, 58971, 70000, 69998, 32698, 51808, 59089, 82768, 8375, 141200, 8338, 28510, 20709,
    82837, 82874, 59540, 60408, 71025, 32722, 59350, 118562, 123115, 76948, 77133, 82898, 26110,
    60212, 137791, 60682, 60695, 72429, 137134, 144315, 60934, 53334, 63064, 2809, 13416, 74990,
    59998, 52815, 70930, 25964, 27693, 71696, 82975, 60395, 60245, 36616, 144331, 71243, 60586,
    33706, 61020, 124597, 61365, 71856, 2289, 75377, 29033, 144205, 63736, 62124, 144216, 137022,
    61624, 86925, 29819, 62243, 63819, 55159, 30498, 120736, 80756, 143637, 22702, 123261, 64040,
    138045, 144346, 82531, 144362, 141848, 144377, 66250, 137633, 38110, 67440]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [8087]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [44, 8109, 74557, 69916, 84741, 8118, 69958, 141166, 115855, 51796, 123720, 59038, 58949, 85098,
    25466, 92981, 144397, 115806, 141183, 141184, 74581, 82738, 118599, 26035, 33225, 20944,
    70194, 70156, 79320, 49928, 8375, 118517, 80406, 141200, 33276, 142801, 142178, 70314, 52799,
    130372, 118562, 109879, 144408, 74630, 96079, 120443, 74574, 92343, 79920, 85543, 70120,
    59350, 60110, 77361, 143756, 141223, 82858, 9555, 144427, 144439, 51924, 82892, 590, 33501,
    33245, 59891, 60176, 110406, 9533, 29425, 141240, 76891, 70562, 59557, 59998, 39674, 59836,
    52714, 9019, 143026, 142668, 60683, 144066, 131180, 70458, 85341, 38781, 118222, 1397, 101691,
    50896, 144458, 71664, 70930, 59713, 71690, 122327, 124130, 60536, 137198, 143789, 53313, 3423,
    29691, 4492, 14038, 94496, 116320, 70898, 49534, 100346, 142675, 116337, 52933, 52632, 52500,
    59613, 116805, 52873, 52818, 84769, 72429, 141487, 131399, 83463, 29493, 77950, 144479,
    121439, 10384, 83157, 144106, 131242, 61952, 71130, 144489, 3440, 71375, 144504, 121724,
    75430, 23353, 130442, 142282, 144521, 83626, 41385, 141572, 144123, 144530, 123209, 83728,
    62422, 143593, 144557, 144569, 4376, 144580, 120831, 141682, 26263, 27638, 141438, 32105,
    119265, 37831, 83084, 123501, 26289, 80268, 79215, 110061, 52922, 82952, 52341, 123113,
    116356, 71765, 76166, 144602, 141503, 144618, 124067, 144631, 77090, 122092, 142901, 77241,
    110759, 61106, 53580, 80316, 63087, 84977, 112139, 141531, 111396, 142694, 143618, 142711,
    137849, 54803, 111012, 72714, 141542, 144645, 117046, 111489, 124680, 143138, 72795, 144664,
    103288, 144683, 122464, 121756, 142729, 117191, 143159, 54015, 118360, 80943, 120736, 46378,
    62406, 80756, 121531, 72151, 22702, 72161, 123649, 141624, 112387, 141642, 22721, 144695,
    136339, 62880, 118635, 4575, 144711, 54174, 30682, 141741, 129646, 144732, 144739, 144762,
    143680, 144143, 109164, 141848, 144375, 142405, 141935, 81409, 144776, 15262, 144799, 133146,
    144808, 84303, 112909, 42707, 144825, 144839, 144858, 56637, 56641, 66662, 15834, 142003,
    142752, 144877, 144151, 67327, 144890, 144902, 144918, 56942, 80116, 126602, 144937, 142032,
    142769, 114423, 123530, 126927, 121584, 84619, 143720, 142157, 144946, 17753, 114975, 135757,
    144964, 142510, 127246, 119639]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [25239, 79166, 28318, 36325, 25327, 123586, 115908, 32716, 27295, 76735, 109826, 25819, 20490,
    115971, 142817, 120417, 47316, 110074, 144980, 115894, 116223, 141263, 110372, 145006, 59795,
    142857, 131145, 92849, 93641, 117426, 55667, 112717, 142200, 31718, 52420, 8963, 142218,
    142891, 29208, 110792, 118750, 117145, 112306, 37031, 145020, 145027, 142309, 118799, 141659,
    76071, 55508, 122061, 142344, 64083, 141753, 142954, 143274, 142398, 145055, 142970, 130642,
    145065, 126792, 142796]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [25239, 79166, 28318, 20166, 51564, 25327, 123586, 76735, 32230, 74613, 76932, 25852, 8804,
    27295, 36525, 110372, 59117, 120416, 110074, 116223, 141263, 109986, 59617, 8946, 70836,
    82941, 142857, 131145, 137300, 93641, 79674, 8963, 145079, 2021, 85814, 119102, 110792,
    117145, 37031, 2809, 77298, 141659, 122061, 143274, 132335, 145089, 142970, 65793, 65828,
    88164, 130642, 141955, 84398, 46639, 145109, 17760]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [8087]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [8087]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R00.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,-8,7) (1,0,1) R00.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,-8,5) (1,0,1) R00.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,-8,5) (1,0,1) R00.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,-8,7) (1,0,1) R00.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-4,3) (1,0,1) R00.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,-8,3) (1,0,1) R00.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,-8,1) (1,0,1) R00.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,-8,1) (1,0,1) R00.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,-8,3) (1,0,1) R00.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-4,1) (1,0,1) R00.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-8,3) (1,0,1) R00.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-8,1) (1,0,1) R00.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-8,1) (1,0,1) R00.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-8,3) (1,0,1) R00.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-4,1) (1,0,1) R00.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-8,7) (1,0,1) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-8,5) (1,0,1) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-8,5) (1,0,1) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-8,7) (1,0,1) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-4,3) (1,0,1) R00.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-2,1) (1,0,1) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,-8,-1) (1,0,1) R00.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,-8,-3) (1,0,1) R00.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,-8,-3) (1,0,1) R00.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,-8,-1) (1,0,1) R00.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-4,-1) (1,0,1) R00.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,-8,-5) (1,0,1) R00.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (0,1,3) (7,-8,-7) (1,0,1) R00.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,-8,-7) (1,0,1) R00.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (0,1,3) (5,-8,-5) (1,0,1) R00.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-4,-3) (1,0,1) R00.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-8,-5) (1,0,1) R00.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-8,-7) (1,0,1) R00.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-8,-7) (1,0,1) R00.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-8,-5) (1,0,1) R00.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-4,-3) (1,0,1) R00.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-8,-1) (1,0,1) R00.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,-8,-3) (1,0,1) R00.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-8,-3) (1,0,1) R00.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-8,-1) (1,0,1) R00.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-4,-1) (1,0,1) R00.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,-2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-8,-1) (1,0,1) R00.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-8,-3) (1,0,1) R00.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-8,-3) (1,0,1) R00.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-8,-1) (1,0,1) R00.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-4,-1) (1,0,1) R00.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-8,-5) (1,0,1) R00.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-8,-7) (1,0,1) R00.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-8,-7) (1,0,1) R00.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-8,-5) (1,0,1) R00.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-4,-3) (1,0,1) R00.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,-8,-5) (1,0,1) R00.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,-8,-7) (1,0,1) R00.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,-8,-7) (1,0,1) R00.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,-8,-5) (1,0,1) R00.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-4,-3) (1,0,1) R00.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,-8,-1) (1,0,1) R00.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,-8,-3) (1,0,1) R00.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,-8,-3) (1,0,1) R00.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,-8,-1) (1,0,1) R00.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-4,-1) (1,0,1) R00.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-8,7) (1,0,1) R00.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-8,5) (1,0,1) R00.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-8,5) (1,0,1) R00.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-8,7) (1,0,1) R00.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-4,3) (1,0,1) R00.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-8,3) (1,0,1) R00.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-8,1) (1,0,1) R00.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-8,1) (1,0,1) R00.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-8,3) (1,0,1) R00.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-4,1) (1,0,1) R00.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,-8,3) (1,0,1) R00.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,-8,1) (1,0,1) R00.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,-8,1) (1,0,1) R00.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,-8,3) (1,0,1) R00.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-4,1) (1,0,1) R00.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,-8,7) (1,0,1) R00.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (0,1,3) (-5,-8,5) (1,0,1) R00.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,-8,5) (1,0,1) R00.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (0,1,3) (-7,-8,7) (1,0,1) R00.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,-4,3) (1,0,1) R00.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,-2,1) (1,0,1) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (0,1,3) (0,-1,0) (1,0,1) R00.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (0,1,3) (0,-1,0) (1,0,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo3.R00.NegY
