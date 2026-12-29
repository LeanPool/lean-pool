/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R03Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R03.NegX
/-- Packed bitset 0 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask0 : Nat := sunMask% [
  "g122/3f73ff3ff7g14/9f1fff7f77ff1f1fff9f13ffdfdfff1f1fff1f1bff1f1fff5ff5ff9fb9ff1f11ff9",
  "f17ff1f11ff3f11ffff77ffffd9ffbff3b79ff7g12/959ff395bffff59ff3959ff395dfff979ff3959ff39",
  "d9fffd5fff7fd9ffbbd9ff39f9ff79f9ffb95dff3f7fff7f5dff7bf3f33bf1ff5g12/9f9f319fbfbfff1f3",
  "f9f9f319fff3f9f1f359f9f3fdf1f3fdf5f75bf9ff99f1f31ffffff9f9f319f1ff1ff7ff79f1f39ffffffb",
  "3bf3g14/19f1df33f19f11ff9f19ff9995f1fff1f19911f5f999f9fd57f7d999fb9ffffffb33fff9f1f5b9",
  "11f19f7ffff915f99ffffffb51f15g12/919f15b33f37f11f11b1df55915f1f9b5f11913f13d55f5fdd5ff",
  "5f99fb9b15f119f1f15fffffff9bff9f77f77911f11bb3fbg20/7ff7ffffffff33f7fb3bf3fb37f7fbb3f3",
  "ffb3f3fb33f3fffffffbbbg10/3ff3fffffffb73f7ff77f7ffffffffbbf33b1ff17g13/19f13g13/3bf33f",
  "1df1fd7df57919f53919ffff5df77999fbb919ff3919f1fbf9f17f19f13ffffff959f13bf3f33g22/77b73",
  "f33f73f33b7bf33b77f3fbfbfbbbfff33b7bf3ff7ff77bfffbbf73f33b73f37bf3f37b73f33f77f7fb7ff3",
  "3bbff3fb1ff1g13/b3ff7f9bff9ff3ff3f91ff1f91ff1fffffff91ff1f91ffffd5ff7fffffff91ff1fb1ff",
  "1fffff1fbbff3ff7ffff91ff5fbbbf33b19ff5g12/b19f11bbbf33f19f11b19f11b9df1g14/19f1ff5dff7",
  "b99fb9f19f1ff5df55bf9f91f99f11ffffffb19f11bfbf33bf9f37g12/dfdf579fbf1bff9f539fbf139fdf",
  "1f9f9f139fff139fff1fdfdf77ff9ffbff9f17ff9f17ff9f139fbf9bffff779f9f53ff7f7fb91f3g13/ddf",
  "fff9f3f3ff99fbf99bf3fd9ffbf9b1f3f995f3f991f3fdd5f7f999fbfdf9f3f993f3f9f1f7fdd5f7fffff7",
  "f991f3fff7f77g19/bbf33f33f33ff7f77f3ff33f3ff3ff37f33fffffff33f3ff77f77fbbffbf33f3bf33f",
  "b7ff3f37f33ff3fffffff73f33bf7f33bf1f15g12/9ddf9f953f11ffffff9f9f9db77f3f971f11953f1397",
  "1f1fd75f75ffffffb51f199f3f1dffffff955f11f77f7795ff11fb3f33f11f15g14/9f99f57f55f11f11f1",
  "9f11f75f5ff31f13f31f13ff9f1ff75f75f99ff9f11ff1f15f15ff3f11f11f91f77f77f55fd5bbbf37b39f",
  "15g12/939f11b3bf33g12/93df1f939f11ffffffdb9f1fffffffbbbfbb93bf31939f159f9ff9d3ff19f7ff",
  "77939f11g126/b11f15g18/913f35fb7ff791df15915fff971f1791ff1f91ff1fdf5f7dff9fbdb37fff911",
  "f1dff3f37fffffff77f77f11f15bf3f33f51f17g12/bd9f9bfffffff11f13999f13b37f3f9b1f53911f139",
  "11f1fdf5f77999fbb9f1f17959f179f1f1f911f13f77f7f911f13fbff33ff9f35g12/d19fb1f1bff1f19f3",
  "1f1bf31d1ff3fd39f33d39f33d1ff3ff5df75d99fb9d19f31f3bf37dfbf31d19f33ffffffd99fb9ffffffb",
  "19f3g13/919f19b3bf33fddf5591df11f1ff1f9b9f99919f13f19f1fd7df75999fb991bf11919f159f9f11",
  "919f31f7ff77d19f11fb3f3bf33f3g14/7ff77f3bf33f33fb3f3bfb3f37f3ff33f33f73f33fffffff77f77",
  "fbbffbfffffff33f37ff3f3bf33f33f77f77ff3f33ff7f77fdff75g13/5df55fffffff55f55f5ff57f55f5",
  "ff75f75fffffff55f5ff55f77fddffdf55f55fddf75ff5f55f5ff55f77f77f5df55bffff3ff3f37g16/77b",
  "f3f73fffff3fffff7bf7fbfbfff33bf3fbbbf3f3fffff77g12/bfff37bfbf33bfbf37ff7f7fff3f33bb3f3",
  "3b11f15g12/919f11d13f11f11f31d19f11b3ff3fd35f1f913f179f1f1fd55ff59b9ffdffffff9b9f9d9f9",
  "f9f911f11f77f77b17f11ffffffb15f1dg18/937f11fddfdd91ff11915f5fd77f55915f53935f1ff5df75b",
  "9dfb9ffffffbb7f3f9f5f13d55fd7f77f77915f11ff7f7ff55f5g13/d5dfdfff7f7ffd5f5ff7ff7fd55f5f",
  "d75fffd55f5g13/dfdfffd55f5fd57f5fdfdfdfd5ff5fff7fffd55f7fbf3ffbb93ffdg12/99bff9993ff9f",
  "9fff9fbbffbdd7fff9b3ffb993ffb99bfffdd7ffd99bfffb9fff9df7ffd9fbff999bff9ff7fffdf7ffdfb3",
  "f3g19/b3ff37b73f37f33f33b3bff3b37fbfb33f33f77g10/77f77bbbfffb33f3ff3bf37ff3f33b33f33f7",
  "7f77f77f77"]

/-- Packed bitset 1 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask1 : Nat := sunMask% [
  "g122/3f33ff3ff7g14/9f1fff7f77ff1f1fff9f13ffdf9fff1f1fff1f13ff1f1fff5ff5ff9fb9ff1f11ff1",
  "f17ff1f11ff3f11ff7f77ffffd9bfbff3b79ff7g12/959ff395bffff59ff3959ff395dfff979ff3959ff39",
  "59fffd5fff7fd9ffbb59ff39f9ff79f9ff3959ff3f7fff7f5dff7bf3f33bf1ff5g12/9f9f319fbfbfff1f3",
  "f9f9f319fff3f9f1f359f1f3f9f1f3fdf5f75bf9ff99f1f31ffffff9f1f319f1f71ff7f779f1f31ffffffb",
  "33f3g14/19f1df33f19f11ff9f19ff9915f1fff1f19911f1f999f9fd57f7d999fb9ffffffb33f7f9f1f5b9",
  "11f19f77fff911f19ffffffb11f15g12/919f15b33f37f11f11b19f15915f1f931f11913f13d55f5fd55ff",
  "5f99fb9b11f119f1f15fffffff9bff9f77f77911f11bb3f3g20/7ff7ffffffff33f3fb3bf3fb37f3fb33f3",
  "ff33f3fb33f3fffffffbbbfffffffffb3ff3fffffffb33f7ff77f7fffffffbbbf33b1ff17g13/19f13g13/",
  "3bf33f1df1fd7df57919f13919ffff5df77999fbb919ff3919f17bf9f17f19f13ffffff919f13bf3f33g19",
  "/7ff77b73f33f73f33b7bf33b77f3fbfbfbbb7ff33b73f3ff77f77bfbfbbb73f33b73f37bf3f37b73f33f7",
  "7f7fb7ff33bbff3fb1ff1g13/b3ff3f9bff9ff3ff3f91ff1f91ff1fffffff91ff1f91ffffd5ff7fffffff9",
  "1ff1fb1ff1fffff1fb3ff3ff7ff7f91ff5fbbbf33b19ff5g12/b19f11b3bf33f19f11b19f11b1df1g14/19",
  "f1ff5dff7b99fb9b19f1ff5df55bf9f11b19f11ffffffb19f11bfbf33bf9f37g12/dfdf579fbf13ff9f139",
  "fbf139fdf1f9f9f139fff139fff1fdfdf77ff9ffbff9f17ff9f17ff9f139fbf9bffff779f9f53ff7f7fb91",
  "f3g13/ddff7f9f3f3ff99fbf99bf3f99ffbf9b1f3f991f3f991f3fdd5f7f999fbf9f1f3f993f3f9f1f7fdd",
  "5f7fff7f7f991f3fff7f77g19/3bf33f33f33ff7f77f3bf33f3ff3ff33f33fffffff33f3ff77f77fbbffbf",
  "33f33f33f37ff3f37f33f73fffffff33f33bf3f33bf1f15g12/9d9f9f953f11ffffff9f9f9db77f3f971f1",
  "1953f13971f1fd75f75ffffffb51f119f3f15ffffff951f11f77f7795ff11fb3f33f11f15g14/9f99f57f5",
  "5f11f11f19f11f75f5ff31f13f31f13ff1f1ff75f75f99ff9f11ff1f11f15ff3f11f11f11f77f77f55f55b",
  "bbf37b39f15g12/939f11b3bf33g12/93df1f939f11ffffff939f1fffffffbbbfbb93bf31939f159f9ff99",
  "3ff11f7ff77939f11g126/b11f15g18/913f35f33ff7919f15915fff931f1791ff1f91ff1fdf5f75ff9fbd",
  "b33fff911f15ff3f37fffffff77f77f11f15bf3f33f11f17g12/b99f9bfffffff11f13919f13b37f3f931f",
  "13911f13911f1fdf5f77999fbb9f1f17911f179f1f1f911f13f77f7f911f13fbff33ff9f35g12/d19f31f1",
  "bff1f19f31f1bf31d1ff3fd39f33d39f33d1ff3ff5df75d99fb9d19f31f3bf37dfbf31d19f33ffffffd99f",
  "b9ffff7fb19f37g12/919f11b3bf33f5df55919f11f1ff1f9b9f99919f13f19f1fd7df75999fb991bf1191",
  "9f159f9f11919f31f7ff77919f11fb3f33f33f3g14/7ff77f33f33f33f33f3bf33f37f3ff33f33f33f33ff",
  "fffff77f77fbbffbfffffff33f37ff3f33f33f33f77f77ff3f33ff7f77f5ff75g13/5df55fffffff55f55f",
  "5ff57f55f5ff75f75fffffff55f5ff55f77fddffdf55f55f55f75ff5f55f5ff55f77f77f55f55bffff3ff3",
  "f37g16/77bf3f33fffff3ffff77bf7f3fbfff33bf3f33bf3f3fff7f77g12/bfff37bf3f33bf3f37ff7f77b",
  "f3f33bb3f33b11f15g12/919f11913f11f11f31919f11b37f3f931f1f913f179f1f1fd55ff59b9ffdfffff",
  "f9b9f9d9f9f9f911f11f77f77b13f11ffffffb15f15g18/937f11fddfdd91ff11915f1fd77f55915f13935",
  "f1ff55f75b9dfb9ffffffb37f379f5f13d55f57f77f77915f11ff7f7ff55f5g13/d5df5fff7f7ff55f5ff7",
  "ff7fd55f5fd75fffd55f5g13/dfdfffd55f5fd57f5fdfdfdfd5ff5fff7f7fd55f7fbf3ffbb93ffdg12/99b",
  "ff9993ff9f9fff9fbbffbdd7fff9b3ffb993ffb99bfffdd7ffd99bfffb9fff9df7ffd9f3ff999bff9ff7ff",
  "fdf7ffdbb3f3g19/b3ff37b33f37f33f33b3bff3b37f3fb33f33f77g10/77f77bbbfffb33f3fb33f37ff3f",
  "33b33f33f77f77f77f77"]

/-- Packed bitset 2 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask2 : Nat := sunMask% [
  "ffffff9df9f9fa322e88e8884cf54d8fa8f849ff884ff0f8f26208fffffff8acf810300840202e042108g1",
  "2/4ffc5ce666ee8fa8ff032089ffffff98f8fbf2ba2e88f8a846fd6d8fa8aa00fca8f82afcf06828ffffff",
  "1f2ff9102828c1682c04296f446d6f80f828cf6c6ca22a2a06a82806f829ffffff9ffcf9f7b3bfffffff26",
  "ff3b8fb8880cff88fffffff47408ffffff9cbcf894720844322d0f310c447f6fc67808dffcccb77f3b0f31",
  "28063f09ffffffdff9f9ff2a3ecfbf886fff09cfa888cff88f5f3919ffecfcffffff5f2cf85f2c284f282c",
  "4f2f084f6e6ecf38084f6c4cff2a2acfa808cfaf89g126/8be8f9f3322e8ba8888ff9f9ffaa8843f0986f2",
  "048fbf999ffffff332ff813280863202cf72f3a47646ff32f08cf6c4ca322aa0720f8032009g126/eeeafb",
  "f622aeeeabaa66f7efefaaab77ffbf6f22aafe62fafffffff6aefafeaafae622ae6633fa6666efe62faa6f",
  "6eeefe22aa66a2aaeeaabbg133/2f22ffcfccff0f1cffff89ff4f08ff8f00ff1f01ffffffff8fcfff0f00f",
  "f1f02ff4f50ff4ff6ff1f90ffffccff2f22ff6f00ffff00ffffffff9f9fdf3b33ff8a88811f1598fa8f822",
  "f2aa48f00af262faffffff112g15/84210f4f646ec46c4c4f6ccfa22faa0f20f8g12/88f8fdfaf32eccffc",
  "c40f10d8ff8fd80ffcc4ff00cfff22effffff30f4fc10f00c40f22c24f1fc44f46f95f91fffffffaaf7ff0",
  "6f01f02f10dffffff88f8fbfaff2ec8f88808f10b8ff88808f088c8ff08f9f008ffffff19f4f8dcffccfff",
  "fff0ff1184df46e88f808fffc5caaf22a0ef0080ef00g14/2622effffff2ff3fffffaae22f2eeg24/3a622",
  "eeafaae26632e666f6ea26a2eef6e6eb3f33f26722eaaeaafffffff9df9f9f22a2e88af8800f9f99fa8880",
  "1f888c8af88f06a08ffffff112cf83f2afa402e2c2faf2affffff88a8284ffc4cf33b3bf628098ea8a9fff",
  "fff99f9f9f66f6e88e88800fb099ff99d44fccc496908f0e808ffffff106cf8106b0c40682c957b39557d7",
  "f8068084f6c4cffffff46ec4e537f1dffffffeeeefff666eeeeeeee66f7efeffeee66f6ee6ef6eef666eef",
  "fffff7f6ffe7666fef666fee667ff6e66fee6feeeffffffe667eeffffffeeeeeg14/337ff88acb884f5ab9",
  "ffcaa08f6a84824b8ff6c28ffffff1335f954e46cc8acaf052df8c66c6e802c284f7f6ce2262a8feca8422",
  "429g15/aaef8e889ffffff8faff8d4f4cf68f01ff4600fffffff1026f8f0241840202c0421087575ff9139",
  "19fffffff3232a86601c0320f9ffffffccecfdf66e6fccecefc4fd4ddffddd44fcdc4d7c4ff66c6cffffff",
  "f46cfc546f4c44ec6dddfddd54fceed46c5c5f7d5df7ff7f4e6c4c577dddffffff8ce8f9feafffacb8f9f4",
  "fffdffaaf926f2fbfc20f9f460f9ffffff1524f91f20f94424fd8fa9f94564ff9468f94f7ffda662fb9fbb",
  "f90620f9ffffffceedfff6767edcecceffffffcfeece55f5df4c664ef6666effffffddecff5f644ec464ff",
  "46654e4f6cffd56e4e4f6f4ee6667edffddfc6646ffffffffcecfdfffffffceccdfef54dfffdddfcf5cdfc",
  "644dfc644ffffffffd7ffdfc644dfd6f6dfc65cdff647ffeef6fff6e6ffe66fffe64fdg12/aaeafff2622e",
  "aaeaaf36f32fbffbbf22f2ae7ff33ffe6e2effffff326efe72662e73733ffffffff777ffb26a2e7f7f7fa2",
  "622e26622e22622fffffffcdf8f9f3322ff9f8c943ff09dfbbb9c1f0894d75cdf1700bffffff7776ff51f0",
  "f941b02d6733ab45f46fc5fc4d7fff6febbaab67326b6f332bg126/8ffcfdf2362eg18/08f68c48240cff6",
  "40cffffff5836fd10240e51353dffffff44646f802c4c6f6f6ff3f73f6f644c02240dffffff88edf9fffff",
  "f88acad00f589cfac8900f4896a262bf864fdffffff1424f9502409513d3d042d094464ff8c2e0befeeefa",
  "baeab2f262b022409ffffff98e8f9f222ff99b9bf80ff298ff8a900f0b9ca2029f0f429ffffff102cf9fff",
  "0a952202d8ca9a9ffffff8228294f6c6da2222b46af2946f46dffffff9fe8ffff227e9fa9cc1ff14ddfecc",
  "c1fffcdffffffff704cg12/5f644c5f24fc1f214c5f646e9f284cdfecccbf226e1f315d1f2f4d"]

/-- Packed bitset 3 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask3 : Nat := sunMask% [
  "ffffff99f9f9f2222e88a88844f54d8fa8f800ff884ff0f8f06008fffffff8acf810200840202c042108g1",
  "2/4ffc4ce6666e8fa8ff022009ffffff88f8f9f22a2e88f8a844fd6d8fa8a800f8a8f828f8f06828ffffff",
  "1f2ff810282840282c04292f446c6f80f8284f6c6ca22a2a06282802f829ffffff8ff8f9f7333fffffff26",
  "ff2b8fb88804ff88fffffff47008ffffff9cbcf814300844302c0f3108447f6e843808cffcccb73f3b0f30",
  "08063f09ffffffdff9f9ff2a2ecfaf884fff09cfa8884ff88f5f3919ff6cfcffffff5f2cf85f28084f282c",
  "4f2f084f6c6ecf28084f6c4cff2a2a4f2808cfaf89g126/8be8f9f3222e8ba8888ff9f9ffa88803f0884f2",
  "008fbf999ffffff132ff813200843202cf72f2a47646ff32f084f6c4ca3222a0720f8032009g126/eeeafb",
  "f622aeeeaaaa66f7efefaaaa77ffbf6e22aaf662fafffffff626fafeaafa6622ae6623fa6666eee62faa6f",
  "6eeef622aa6622aaeeaaabg133/2f22ffcfccff0f10ffff88ff0f08ff8f00ff0f00ffffffff8fcfff0f00f",
  "f0f02ff4f10ff4ff6ff0f80ffffccff2f22ff6f00ffff00ffffffff9f9f9f3333ff8a88811f1198fa8f822",
  "f2aa48f008f262faffffff102g15/04210f4f646ec46c4c4f6c4fa22f2a0f20f8g12/88f8fdf2f22eccffc",
  "c00f10d8ff8fc00ff8c4ff00cfff22effffff10f4fc10f00c40f02c04f1fc44f46e91f91dffffffa2f2fe0",
  "6f00f02f00dffffff88f8f9faff2e88f88808f1098ff88808f08848ff08f8f008ffffff18f4f8dcffccfff",
  "fff0ff1084cf46e88f808fffc4caaf22a0ef0080af00g14/2622effffff2ff3ffffeaae22f2aeg24/32622",
  "eeaeaae26632e666f6ea26a2e6f6e6eb3733f26622eaaeaafffffff99f9f9f22a2e88af8800f9f98fa8880",
  "0f888c8af88f06808ffffff102cf83f2afa40282c2f2f2affffff8028084ffc4cf33b3bf628098aa889fff",
  "fff99f9f9f26f2e88e88800f9099ff99944fccc486808f06808ffffff106cf810680840682c157919557d7",
  "f8068084f6c4cffffff466c4c137f19ffffffeeeefff666eeeeeeee66f7efefeeee66f6ee6ef6eef666eef",
  "fffff7f6ffe7666eef666ee6667fe6666eee6feeeffffffe666eeffffffeeeeeg14/337ff88aca800f5298",
  "ffca800f4a8482428ff6428ffffff1135f954646cc8acaf0425f844646e802c284f6f6ca2262a8faca8022",
  "429g15/aaef8a888ffffff8faff844f4cf48f00ff0600fffffff1024f8f0200840202c0421085575ff9139",
  "19fffffff2222a0620080220f9ffffffccecfdf66e6fcceccf44fd4ddffddd44fccc4c6c4ff46c4cffffff",
  "f46cfc546f4c446c6cddfddd44fc6ec46c4c5f7d5df7ff7f466c4c577d5dffffff8ce8f9feafff8ca8f9f4",
  "fffdffa8f926f2fbfc20f9f460f9ffffff1424f91f20f94420fd8fa9f94464ff8428f94f6ffda622fb9fb9",
  "f90620f9ffffffccecfff6666eccecceffffffcfecce55f5df4c644ef6666effffffdcecff5f644e44646e",
  "44654e4f64fec46c4e4f6f4ee6666edffddf46644ffffffffcecfdfffffffceccdfcf54dfffdddfcf4cdfc",
  "644dfc644dfffffffd7ffdfc644dfc6f6dfc654dff646ffe6f6fff6e6ffe66fffe64fdg12/aaeafff2622e",
  "aaeaaf22f32fbffbbf22f2ae7f733ff2622effffff3266fe32622e73733ffffffff777ffa26a2e7f7f7fa2",
  "622e26622e22622fffffffc9f8f9f3322ff9f88941ff09dfb99941f0894d744df17009ffffff7776ff51f0",
  "f941302d67332b45f46fc5fc4d6f7f6febbaab67322b6f322bg126/8ffcfdf2262eg18/00f48c48240cff6",
  "40cffffff1024fc10240c51353dffffff44646e802c0c6f6f6ff3f73f4f644c02240dffffff88ecf9fffff",
  "f88ac8900f5098fac8900f4896a262bf064f9ffffff1024f910240951353d0425094464ff802c09efeeefa",
  "aaeab2f262b022409ffffff88e8f9f222ff99b9bf00ff298ff8a900f0a9482029f0f029ffffff1024f9fff",
  "02940202d8ca9a9ffffff8028294f6c6da2222b062f2946f46dffffff9fe8fdff226e9fa8cc1ff14ddfecc",
  "c1fffccffffffff604cg12/5f644c5f20fc1f214c5f646e9f284cdfecccbf226e1f315d1f2f4d"]

/-- Packed bitset 4 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask4 : Nat := sunMask% [
  "g27/5fffffffafffffefff5g17/dfefffffffff5feg21/dg11/dg33/7fd6dfffffff1fdbg24/df5ff7ff5f",
  "d7df5f9fff7ff6ffff9bdfffd6df3fbfffffdeg16/dfdg13/7ff3bffff8afdffccg19/dfdf8f5f38af5f76",
  "dfff1acffff7ffff988fffdcdfffffffffbaaf7ff0g10/9fdg16/09ffff89fff98ffffddg18/cfffdaafff",
  "d6cffff88ffff6ffff99ffffd5dfffbfffff98afffff9g129/dfdg22/88f3ff98fff54g18/8f7fd5ffff56",
  "cfffffff7ff6fffff89fffd4g10/9f8f7f509g129/bg27/7ffbffff7g15/7g14/eff7f3fff7ffefffffaff",
  "fffeffff3fffffbbg374/bfbg17/57ffffffff1ffeg20/5f5fff3f12ff5ff7ffdf1ffffff7ffdf9fffffff",
  "ffbf7ffffffbff3f5affffffffdfdg15/dff4fffff89f9fd99fdffcg16/5f9fdffcg10/599ffff7ff9fd89",
  "fffd5dfbfffffffd89fff50g28/bffffffbefffbfeg27/bfefffffefffbbefffffefffffeffff7ffffbfff",
  "ffbfeg13/dfdfdg13/dfffdffffccf5ffddfdffcg14/5fffcfffffef5ffecg13/dfdfdg16/cffffdedffff",
  "fffbg17/7fffbfffffff7fffeg19/7fffafbfffef7fffff7fffbf7fffffffffeg17/ef7g29/7f7eg17/eg2",
  "0/7f7fffffffff7g14/effffffff7g14/eg26/5f5g11/7fffdfdg15/7f5fff5f57g10/dfff7ff7ff9fdbff",
  "fff7ff3f7fffffdbff3f53g36/df5ffeffdff7g14/5fffdf5ff7fffff6ff5ffedfffffffdfffdfffffff7f",
  "ffffffffdf7fffdfffffffdfffdg13/5fd4dffffddf5fddcfdfd7g14/5fdfcf5ff4ef5fd6ffdffddffffff",
  "fdfddcffff5dfffffffffdcffffdfdg11/dg23/9fffffffff7g15/dfff9fff3fbf5f5fdfff9f9fffffffff",
  "bfbfffffdf7f3fffffbf9f7fff9fffffffffdg24/cef5f5dg22/dfffff77efdfdfffff5fefffffffdffcef",
  "fff4g10/dfff7f56g10/dfdg25/dfdcdfff7cg18/dffffcffdff6dfff5fdg10/eg10/7fffffffdg13/bfbg",
  "15/7f32fffffbg10/77g20/3f7fefff77ffffffff7fffffbfbaeffff7ffbf3fffffbaef3f77ffffffffdf9",
  "g15/3fffffffff9f1f1f9fdfdg27/5f5fdfffffff7fffffdfdfdfffffffbfbfffffbfbfff7fbg157/9ffde",
  "fdffdg14/dfffdfffd9efdfffdg13/9fdfcfffffffbfffffffffeg255/9g17/14dfffffdg39/7fffff5fdf",
  "fff6ffff9cg10/3fffff9ddffff4d"]

/-- Packed bitset 5 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask5 : Nat := sunMask% [
  "g27/5g35/dg35/dg48/7dg37/5ff7ffffffff7fbg11/dfdfffdg29/dg61/bfffffffff1fdg11/bfffdg29/",
  "9g18/1g16/dg24/bg17/7ffffd9ffffd5g148/dg35/dg23/ddg23/ddffffdg17/9dg165/7g15/7g23/7g40",
  "1/bg53/dfffffbff7ffffffffdg11/dg35/dg20/5g14/dg23/dffdg10/d9dfffffffdfd99fffd5g16/7bg7",
  "0/bg12/bg46/dg83/dg87/7fffbfbg47/7g31/7g119/5g17/dg15/7f5fff7fd7g10/dfff7ff7fffffbg23/",
  "bg44/dff7g14/5fffff5ff7g20/dfffdg19/7fffdg165/7g15/dfff9fffffbfffffffffdfdg31/7fff9fff",
  "ffffffdg60/7g10/5fffffffffdffdfffff5g16/77g66/dg17/dg43/bfbg17/3g18/7g20/3g26/bfffff7g",
  "14/3f7fffffffffdf9g15/bg19/dg39/7fffffdfdfdg21/7fbg181/dg29/dfdg275/9g17/15dg51/5fdfff",
  "f7ffffddg23/7f"]

/-- Packed bitset 6 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask6 : Nat := sunMask% [
  "g35/ag29/eg83/dg49/dffffffffeffffffdffffeffbg164/0fffff9g11/dg41/6fffff9fffffdg173/aeg",
  "10/4g18/cg19/7ff6g26/7ff0dg181/7g23/7g14/eg386/bg53/5g17/dg23/bg11/bg11/dg20/4g59/7fff",
  "ff8fffffdffbg14/0g36/eg47/efffffefffffeg31/dg17/dfffdffffcffffffffdffcg14/5fffcg29/dg2",
  "2/edg25/7g35/7fffag19/7fffffffffeg49/7ffeg17/eg32/7g23/7g41/7g35/7g23/7ff7fffffbg20/3f",
  "f3g36/dfffffffdg17/dfffdg29/dfffffff7g11/7fffdg181/dfff9g17/dg17/df7g11/7fff9g34/ceg47",
  "/eg10/dfffffcg17/6g47/cg18/dg17/dg10/eg50/7ffeg17/7g47/eg20/7g11/dg27/bfffffffdg51/dff",
  "fffffbg15/bg181/dg41/bg284/4dfffffdg47/dffff6fffffdg23/6d"]

/-- Packed bitset 7 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask7 : Nat := sunMask% [
  "ffffffbffbfbg15/55dg21/33g10/dfbg33/d5g16/1f9g28/7dg19/dg22/dffdfdfffffffdffffdffdfdff",
  "fdffffffffd7ff7ff7fffdg11/bg53/bfffffffff7g43/bfffffffffbg10/bfffffff3g15/b9bffffdffff",
  "ffffdffdffffbfbfffb9g12/7fdffd5ffffd5fffffffdfbf3g145/bffbg23/17ffbf99fffffffb3ffffbff",
  "f9dfff3fdfffffff7ff7g11/5fffffffd7fffffbf9g167/7g15/7g23/7fffff7g173/dfdg15/9fdbffffdf",
  "ffffffff9fdfff9f9fffff9fffffffffdg13/dg17/9g150/7dg40/ddfffffdg16/5g34/bfbg15/77g14/9f",
  "f3ff9f13g14/dfffdg12/ddff7fdffd7dfffd7fffffffdfff7ffff3g131/bg10/bfbbfff9fbg14/bfbg13/",
  "dffffbg24/dffdffffff5g11/7ffff9fbg18/bffffffffbg15/bfffffbg10/bbffffbbfbg15/7g29/3g31/",
  "7g21/7g25/7g62/bfbffffff5bg15/b5g14/97fffffffdffffbfffffffffd7ff7g19/9ffffff7f5g21/bfb",
  "bbg19/9f33ff5f93fffffffb9f7fff9fdb9fff9g15/7ff7dg12/b7ff3ff3f5fdg126/bg14/bfbg20/b1fff",
  "5f3ffffffff95f5f9ffbbf9dfbfffffffffdffffffffdfdg19/7f5f9g52/7fffffffddfffffffddfdff5ff",
  "ffffffdfffffd7ffdfffff5fffffffdffffffff5g29/77g17/7g18/dg28/7g154/bg15/bfffbg15/dfff3g",
  "24/b9fffffffff7fffff7fdfdg23/bg126/bg38/dfffffdffffffffd9fffffdbdg20/dffdg23/dg20/bfbf",
  "bffdffdg14/bb7fffff5ffffffff9dfdfdf9bd9ddfbdfffffffffdffffdfff5g13/bfbf3g147/bbfffff3f",
  "dg21/1g17/dfdffbdfdg10/7ffffdfdg14/bfffffffff"]

/-- Packed bitset 8 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask8 : Nat := sunMask% [
  "g11/bg15/5g23/7g11/dg35/dg17/7fbg28/7dg55/dfffffffdfdg35/bg53/bg53/bfffffffffbg18/7g15",
  "/b9fffffdg36/7ffffd5ffffd5g160/bg23/bg15/bg38/dg184/7g15/7g23/7g197/9fdbffffdfffffffff",
  "9fdg21/dg13/dg168/7dg64/5g34/bfbg15/77g22/57g32/dff7fffff7ffffd7g16/7g131/bg10/bfbffff",
  "bg16/bfbg46/dffffff5g62/bg17/bg85/7g112/bffffff5bg15/bdg15/7g23/7ff7g74/df77ff5ff7ffff",
  "ffffdf7g30/7dg19/7fffdg141/bfbg21/1fff5f7fffffffff5f5f9g49/7f7f9g61/dg32/dfffff5g16/7g",
  "48/7g18/dg28/7g154/bg15/bg19/dg39/7fffffffdfdg23/bg171/dfffffffff9g31/dg286/bbfffff3fd",
  "g58/7ffffdg26/"]

/-- Packed bitset 9 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask9 : Nat := sunMask% [
  "fffffffffbfbg15/7g23/77g47/7g16/7fbg28/7g20/dg35/dg163/bg34/b9fffffdffffffffdffdffffbg",
  "19/7fdffd5g190/bffffffdffffffffbffffffff9g44/bg169/7g15/7g23/7fffff7g173/dfdg15/9fdbff",
  "ffdfffffffff9fdfff9f9g15/dg182/7g41/dg23/5g34/bfbg16/7g17/3ffdff7g14/dg16/ddff7fffff7f",
  "ffff7g16/7g131/bg10/bfbffffbg16/bfbg13/dg29/dffdffffff7g37/bg24/bg16/bbffffbbg17/7g61/",
  "7g110/bffffffff5g16/b5g14/dffffffffdg14/dfff7g74/df77ff5fd7g10/7g30/7g22/7g128/bg37/b1",
  "fff7f7ffffffff97f5ffffbg15/dffffffffdg87/dfffffffddg13/dfffffdfffdg52/77g17/7g47/7g154",
  "/bg15/bg19/dg45/7fdg25/bg126/bg38/dg14/d9fffffdbg21/dffdg54/dg14/bg16/9dfffff9bf9g14/d",
  "ffffdfff5g165/bbfffff3g41/dg18/7ffffdg26/"]

/-- Packed bitset 10 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask10 : Nat := sunMask% [
  "fffffffffbg17/5g23/7g11/dg53/3g30/7g80/7fffff7g15/bg53/bg53/bfffffffffbg10/bg23/b9ffff",
  "fdffffffffdffdffffbg19/7fdffd5g163/bffbg23/9fffffddfffffffbfffffffffbg46/bg167/7g15/7g",
  "23/7fffff7g173/dg17/bffbg14/9fffff9g17/dg182/7g102/bg15/77g17/3ffff57g14/dg16/ddff7fff",
  "ff7fffff7g16/7g131/bg10/bfbffffbg16/bfbg13/dg29/dffdffffff7g37/bg24/bg17/bffffbg48/3g3",
  "1/7g119/5g17/dg14/d7fffffffdg14/d7ff7g74/df77ff5fd7ffffffffdf7g27/7ff7g20/7f7g167/5fff",
  "7f7ffffffffd7f5g20/dffffffffdg86/ddfffffffdg14/dfffffdfffdg52/77g17/7g47/7g154/bg15/bg",
  "19/dg45/7fdg25/bg126/bg38/dfffffdffffffffd9ffffffbg21/dffdg44/bfbfbfffffdg14/bbg16/dff",
  "fff9bg16/dffffdfff5g165/bbfffff3g23/dg17/dg18/7ffffdg16/bfffffffff"]

/-- Packed bitset 11 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask11 : Nat := sunMask% [
  "g11/bg15/7g23/7bg64/7fbg29/dg19/dg35/dffffdffdfdfffdg19/dg129/bg18/3g16/9bffffdfffffff",
  "fdg27/7fdfff5g190/37g14/3g23/7ff7g11/7g184/7g15/7g23/7fffff7g191/9fdbffffdfffffffff9fd",
  "g21/dg13/dg17/dg151/dg99/bfbg16/7g14/9fffffbf53g31/dfff7fffff7ffffd7g16/7g131/bg12/bbf",
  "ffbfbg16/bg18/bg24/dffdffffff7g18/bg18/bffffffffbg15/bfffffbg35/7g61/7g110/bffffffff5g",
  "17/5g38/dfff7g28/5g45/df77ff5ff7g10/7g27/7ff7dg23/dg126/bg14/bfbg21/1fff5f3ffffffff95f",
  "5f9g18/dg32/5f9g60/ddg22/dfffffdfffdg22/dg48/7g18/dg28/7g154/bg15/bfffbg15/dfff3g35/7f",
  "ffff7fdfdg23/bg126/bg53/d9g28/dffdg23/dg27/dg17/bg17/dg23/dffffffff7g172/3fdg58/7g31/"]

/-- Packed bitset 12 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask12 : Nat := sunMask% [
  "ffffffdff9fffffbg11/dg14/dffdg17/dg17/9g14/dffdg10/bfffdffbg17/bbg43/bffffffbbbbg10/bg",
  "35/bg11/dfbfffbg47/df9g11/dfffdfdfffffffffdfdfffdfdg17/bffffffdff9fbffffffffbffbffffdb",
  "g12/dffdfffffdffffffffdffdffffbffbdffdg14/dffddfdffddfffffffffbfffdffffbg126/dffdg35/d",
  "fffffddfffffffbfffffffb99ffffdfdffffffdfffffffffddffffddg12/dffbfdg129/bfbfffbbg48/bg1",
  "5/bg35/bfbg136/bffffffffdffdg20/dffdffffffff9fffff9ffdffffffffdffdffdg14/dg146/bf9ffff",
  "fbbffffffffdfdddg15/dg15/bfdfdf9fd9ffffffdfdf9fdfffffffdfddg20/bfbfdfffffffdfffbffffbg",
  "10/d9bg12/dffffffffddg14/dffdg10/d9dddffffddfdddfffdddg12/dg20/bg51/bfbg11/bbg32/bfbff",
  "ffffff9ff9fffffbbg10/bg14/dg17/9g29/dffdffdfffdfffffffffbg15/b9f9fbffffffbbfffbfdg17/d",
  "fffffdfdffffffffb9fff9bffbfffffdfffffbfdfffffffdfffdg19/bfffdg145/dfdg14/dffdg14/dffff",
  "ffdfdg11/dffdfffffddffffdg17/dg48/dfffffdg11/dfffffdfffffffffdfffffdfdfffffdfffdg23/df",
  "fffffdffdg17/ddg13/dffdg17/dfdffffffdffdfffffddddfffffdffdddfffdfdg12/dffffdffffffddg3",
  "7/dfffdg10/ddfdfdffffffdffdfffffdfddfffffddfdfdfffffdg12/dg11/dffdg50/dffffffffdffdffd",
  "fffffdffdfffffddg22/dg70/dfdfddg10/dfdg163/df9fbfffbbffbfbfbfbffddg13/dfdg29/dfdfffbff",
  "fdfffffdfdddg23/bg126/bg35/dffdfffffddfffffffd9ffffbfbf9g19/ddfdg281/bffffbbfffff9fdg2",
  "1/dg23/dfdfffdfdfffffffffdg16/bfffffffff"]

/-- Packed bitset 13 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask13 : Nat := sunMask% [
  "fffffffff9g17/dg35/dg17/dg35/bg131/dfbg51/dfbg15/dg37/bffffffdff9g10/bfffffffdg16/dfff",
  "ffdffffffffdffdg46/bfffdg131/dffdg35/dfffffddfffffffbfffffffffbg43/dg190/bg51/bg147/dg",
  "41/dg11/dg188/dg98/dfffbg55/dg13/dg164/dffbg17/bg32/dg77/bg42/bffffbg48/bg149/dfdg17/d",
  "g21/dfdg176/dffdg17/ddg16/dg17/dg17/ddg43/dg38/dg14/dffdg17/dg32/dg11/dffdg50/dfffffff",
  "fdg11/dg32/dg74/dg177/df9g15/bg19/dg73/bg126/bg38/dfffffdffffffffd9ffffffbg342/dg29/dg",
  "28/bfffffffff"]

/-- Packed bitset 14 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask14 : Nat := sunMask% [
  "g11/bg15/5dfffeffag14/6698ffffffffeffeg33/dfefff7feffffffff64f9fffffffffafffffffff9ffa",
  "dfffffdffeg10/bfbfffdecag32/dedeffffdfdffedeffbfbg143/bg18/2fffff9g10/93fffecg10/7g23/",
  "6e6fff7f1fff7dcfffebg143/afffffffffbfa8dfffbfdffffaefffffffffa4g18/cg19/7fe6fffff4dfff",
  "fdffbfaaefffffff7f60dg147/7g17/efffffefefffffff7fffeg19/7feefffffeeffffeefff7g11/eg141",
  "/dfceffff7efffffbffffffff9fc2ffff43ffffffff9fcg21/dg17/bf6g11/46g128/bg11/dfffdfdfffdg",
  "23/efffffff9g41/bg23/bfafffffffffdf88fffff4g14/9fffffbf51g34/c6ffffc0ffffddffbff2g10/6",
  "2g28/7fffffffeg50/6f7effee7eff6ffefff77fffffffffeeg22/efcffffffdffefccffffffffefdg14/7",
  "6ffeg27/decfffffff77g11/ededg21/afafffbfbg13/b7bfffbeafffffffff76efeg19/77ffffffefaff6",
  "ffeg14/7g23/efeffff7eg16/eeff76g11/eg23/6eg15/76feg32/becbffff5bfffffbffffffffb7dg15/3",
  "75g21/76f7fffecafff7feffbfeaffffffff3642g20/9f9b9ffffffffeff8fffffff9fa1ff56f0ffffffff",
  "97ff9g26/7f19fffffff3fb2ag11/dg131/bfffffffff9f9g21/8fff5f2fdfffffff5f4f9g37/7f2fbffff",
  "fff7f4f9g19/decefffffffffefceg14/777ffffffffdfeg22/6cffff6fcfff6fcfffeefeffffffff646ff",
  "fffffffeg11/eccdg10/dffffffffdffdffd644ffffffffd7ffdg26/ef6fffffffffe6g22/eeg17/7g18/7",
  "fffeeeefffffff76eg28/6e6eff7ffff7676efffffff766eg10/bg15/bfffbfffffbffffffff7dfff373fb",
  "fffffff777g21/7fdfffffdfdfffffffbfbfbffffffff77fbg170/ec9ffffffff9feg21/defffffecdffff",
  "ffffbffbffffffffbecdg249/eag17/14dffefcdg50/ee6fffec5dfffffffff26fffffffffef6d"]

/-- Packed bitset 15 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask15 : Nat := sunMask% [
  "g11/bg23/ag15/7fbg11/eg53/bg22/edfffffdg13/bfbfffdffbg35/eg11/effbfbg143/bg18/2fffff9g",
  "10/bbg41/6fffff9fffffcffffbg156/cdfffbfdffffaeg10/4g18/eg19/7ff6g26/7f70dg147/7g33/7g2",
  "3/7g14/effff7g381/bg95/bg35/dffcfffff4g20/bf71g35/6fffff8fffffdffbg14/2g28/7fffffffeg5",
  "2/7efffffefffffffff7g36/cffffffdg16/dg14/7fffeg29/dg22/edg23/eg19/bfffffbg15/eg19/7fff",
  "ffffffag52/eg17/eff7g53/7g50/bffffffffbg17/7f7g21/7ff7fffffbffffffffbg11/3f73g36/affff",
  "fffbffbff7ffeg12/bg28/bbfffffff3g147/bg37/7f3fffffffff7f7fbg37/7f3fffffffff7f7f9g142/c",
  "dg10/dg59/eg10/7g41/7g18/7fffffeefffffff7g32/eg10/7fffffffff7f7eg10/bg25/bg13/7f7fffff",
  "ffff7g33/dg21/7fbg172/9g41/dffffffffbg265/bg17/34dffffcdg52/6g16/3g14/"]

/-- Packed bitset 16 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask16 : Nat := sunMask% [
  "g27/7fffffffbg15/7g67/bg29/dg19/dg35/dg13/dg168/3fffff9g10/9bffffdg36/7fffffdffffdg149",
  "/bg17/bfdg15/b5g38/7ff7g26/7f71g182/7g23/7g188/bffffffff9fd3ffff57ffffffff9fdg21/dg31/",
  "dg151/dg99/bg18/5g14/9fffffbf53g35/7fffffdffffdg18/3g150/dg16/dg48/dg21/dfdg27/bg15/bf",
  "bfffbg35/7g83/7g98/bfffffbffffffffbfdg15/3f5g21/7ff7g26/7f5bg44/bfb3ff7ff3ffffffffbg22",
  "3/9fff5f3fffffffff5f5f9g49/7f5f9g154/dffffffffdffdg18/dg100/7g82/bg15/bfffbg15/dfff3g1",
  "1/7f7g21/7fffffffffdg23/bg181/9g32/dg22/dg269/1fdfffffdg82/7f"]

/-- Packed bitset 17 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask17 : Nat := sunMask% [
  "g27/5fffffffbg15/7g47/dg17/5fbg22/bffffffdg55/dfffffffffdfffdg149/bg18/3fffff9g10/9bff",
  "ffdg36/7fffffdffffddg173/bg11/5g38/7ff7g11/dg17/9dg181/7g23/7g423/dg99/bg11/bbfffff5g1",
  "4/9fffffff55g35/7fffffdffffddg16/73g150/dffffddg10/dg48/dg21/dfdg23/bg19/bg41/7g61/7g1",
  "11/bfffffff5ffffffbffffffffbfdg15/3f5g21/7ff7g26/7f5bg36/dfffffffdff7ff5ff7ffffffffdg3",
  "3/dg23/dg141/bfbg21/9fff5f7fffffffff5f5f9g49/7f5f9g34/dg26/dg32/dfffffdg16/57g66/dg100",
  "/7g68/7f7g11/bg15/bg19/dfff7g35/7fffffffffdg23/bg171/dfffffffff9g325/1fdfffffdg52/7g29",
  "/7f"]

/-- Packed bitset 18 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask18 : Nat := sunMask% [
  "g35/ag15/7fbg11/eg35/efff7g13/bg19/dfffdfffffdg13/bfbfffdg53/bfbg162/2fffff9g53/6fffff",
  "9g10/bg143/bg12/ddfffbfdffffaefffffffffb4g18/eg19/7g29/7f70dg147/7g33/7g23/7g19/7g403/",
  "dg23/eg88/cfffff4g22/73g35/6fffff8g11/2g11/2g36/eg52/7ffffffefffffffff77g35/dffffffdg1",
  "6/dg18/eg29/cg23/dg29/bg19/bg15/eg19/7fffffffffag46/efffffeg20/7g56/eg47/bffffffffbg17",
  "/3g23/7ff7g14/bffaffffffff3ff2g36/efffffffffbbff7ffaffffffffbfffbg28/bbfffffffbfbag156",
  "/dg25/5f3fffffffff7f7fbg39/3fbfffffff7f7f9g142/edg19/dfffffdf76g41/eg10/7g41/7g18/7fff",
  "ffeefffffff7g32/eg10/76g11/eg10/bg19/bfffffbg13/7g11/7f7g31/dg21/7fbg181/bg32/dfffffff",
  "fbffbffffffffbg271/34dffffcdg69/3g14/"]

/-- Packed bitset 19 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask19 : Nat := sunMask% [
  "f0ff00f8ff01fffffff25f12f0df0ff37ffaf8ff00f07ff2f27fa3f45f44fafffefa7f22f25f00fc5f64ff",
  "7ff2fffffff6fff6f4ff64fffffff8dffaf05f51ff7f01fffffff05f01f4ff45f67ffff4ff45f07f03f15f",
  "19f1ff01f2fffbff7f2bf07ff5f8df23f67f6bf8df89f67f77f1ff39g13/adf88ffdfc8fffffff9df88fef",
  "f88fddf88f8ffcff8ffbaf8df88g13/affaaf8df88ffdfa8fffffff8ff98fcffccfbffbbfffffff8df88ff",
  "ffffff5f00ffffffff5f10ffdf00ff5f9fffff02ff7f13ffff00ff5f00ff7ff6ff7f22ff5f00ff7f62ff7f",
  "62ffdf88ff5f44ff5ff4g10/88f95ff1f95f91ffffffff5fd5fddfd5f95f9ff9fff9f97f97f95f95ffffff",
  "fb7ff3ffffbbf95f93ff5ff5fffffff9df99fd7fd5fd5ff5g13/1ff04fdff04fffffff1ff04f1ff04f7ffa",
  "ef1ff85f5ff46f5fffcf9ff9cfffff6f7ff66f1ff04fbff36f7ff66g25/5ff04g19/05f09f2ff23f8df89f",
  "8ff05f27f23f45ff5f15f01fafffbf27f27fffffff85f2ff67fe7f8dfc9fcdfcdf05f21fffffff55fc5f6f",
  "f4ffcdf4ffffffff4df4ff6df4ff5dffff4ff4ff4ff4ffcdffff4df4ff6fffff6ff6ff6ff6ffcdfeff6g11",
  "/4ff6ff4df6fffffffffdf4ffbdf88g13/9dfa8f8df88f8dfa8fcffccf8ff8af9df89f8df8afafffafbffb",
  "bfadf88faffaafffffbf8df8afcdfccfcdfecfffffff8df88g121/0df0ff8df00fffffff0df00f0df00f8d",
  "ffaf0ff00f0ff82f0df08f0ff10fffffff2ff22f0df00f8df20f6ff62fcdfccf4df44f0df20fffffff0df0",
  "4f15ff1f85ff4fffffff0fff0fffff0f05ff8f0fff1f07ff2f15ff0f1fff1f27ff2f27ff6f45ff4f8dff8f",
  "67ff2f8dff8fffffff07ff0fffffff0fff0fffffff8ff0fffffffff7f0ff4df4ff8dffff9ff0ffeffcff05",
  "f0ff05f2ff27ffff2ff2ff0ff0ff97f3fff7f6ff8ff8fff5f5ff05f2ffffffff05f0ff25f14ff5ff4fffff",
  "ff45f54f2df90f45f98f0ff18ff7f12f07f10f0ff5ff27ffef27f32f05f10f8ff30f77f72faffbaf67f76f",
  "1ff71fffffff05f18ff5fc4ff5fd5fffffff45fc6fcdfc4fc7fccf5ffd5f4ffc6f55fc4fc5fc4f77ff6f67",
  "ff6f45fccfc5ff4f77ffffcdfecffffffff5fe4fffffff4ffe4faffaafa7f22fffffff2fff2f2ff2afffff",
  "ff6ff66f27f22f27f6ff27fb2f27ff2f2ff26f37f22fa7f23f77f77faffaaff7f66f37fa2fffffffa7f26f",
  "25f08g13/35f11f6df44fffffff2ff00fe7f46f25f10f2ff00f27ff2fa7f22fffffffa5f22fe7f62ffdf88",
  "f75f55f27f28g13/8fffcf8ff20fffffff0ff20f5ff71f0ffa8f4ff66f1ff33f3ff20f8ff20f3fff3f6ff6",
  "2f1ff31f8ffa0f6ff62f8ffa8f6ff64f0ff22fffffff0ff20f05f80f85f80fffffff15f91f0df80f05f88f",
  "8ff80f0ff96f05f80f17f80f27ff2f27fa2f37fa2g13/8df88f45fcff0ffa0fffffff87f84f85f80f85f0f",
  "ffffffff5f00f0df00f05fc8f0fff2f17ff3f05f02f07f00fffffff27f22f05f4ff85f20f67f6ffadf88f4",
  "5f44g13/05f20f0ff21f8ff21fffffff0ff31f0ff61f1ffaff3ff33ffff23f2ff23f0ff23f2fff3f3ff33f",
  "0ff21f8ff29f7ff63f8ffabf4ff65f2ff23fffffff8ff29f55f40fddf68fffffff55fc0f5df40ff5fc8f5f",
  "f44f57f62f57f42f55f48fffffbffffffffdfcfff7f62ff7f62fddfd9f55f44fddfe8fffffff55f60f05f0",
  "0f85f00fffffff05f04fffffff0df8af0ff10f47fc6f05f00f47f00f27ff3ffffffff5f00ff5f31fffffff",
  "8df88fffffff1df3ffffffff8df88feffeefe7f66g13/6ffe6f67feef6ff66f77f7ffe7f66f6ff67f6fff6",
  "f67f66f67f66fe7f76fffffffeffeef67f66f67f66fffffff67f66fffffff85f08fffffff9ff19ffffaaf9",
  "5ffbf1ff19f8ff8ef15f28f05ff8f27ffaf27f2af05f08fa7f2ffffffff8df88f45f4cf05f28fffffff05f",
  "f8f05ff1f85f00fffffff45f00f0df00f05f8ff0ff01f4ff02f05f00f05f01f67ff6f27f33f07f00ffffff",
  "f67f66fadf88f45fc4f35fb1fffffff05f00f45f90g13/05ff0g13/0ff90fffffff05f90f05f94f37ff3ff",
  "7fb3f15f90fcdfb0f67ff2f8df98fffffff85fb0fffffff27ff2f05ff4f85g10/8dffcf0dffcf05ffcf8ff",
  "f4fffffff05ff4f0dff4fafffefffffff05ff4f95ff5f67ff6fafffefc5ff4f05ff5fffffff37ff6f9ff9d",
  "faffc8fffffff8ff88faffffffff99f8ff9ff8ff8af8ff98f8ff8afefffffaffaefaffaff8ffa8feffeafb",
  "ffbbfcffccf8ffabfffffff8ffccf0ff0ff9ff10ffffffffdf08f0ff08fcdfccffff11f4ff02f8df88f8df",
  "88g10/a6fffffff8df24f6ff62f8df88f4df44f0df22fffffff0df00"]

/-- Packed bitset 20 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask20 : Nat := sunMask% [
  "f0ff00f8ff01fffffff05f12f0df0ff37ffaf0ff00f07ff2f27f23f45f44fafffaf27f22f05f00fc5f64ff",
  "7ff2fffffff4fff6f4ff64fffffff8dffaf05f11ff5f01fffffff05f01f4ff45f67ffff4ff45f07f03f15f",
  "11f1ff01f2fff3ff7f23f05ff1f85f23f67f63f8df89f67f77f1ff31g13/8df88ffdf88fffffff9df88f8d",
  "f88f9df88f8ff8ff8ff9af8df88g13/affaaf8df88ffdfa8fffffff8ff98fcffccfbffbbfffffff8df88ff",
  "ffffff5f00ffffffff5f10ffdf00ff5f9fffff02ff7f13ffff00ff5f00ff7ff2ff7f22ff5f00ff7f22ff7f",
  "62ffdf88ff5f44ff5ff0g10/88f95ff1f95f91fffffffd5fd5fddfd5f95f9ff9fff1f97f93f95f91ffffff",
  "fb7ff3ffffb3f95f93ff5ff5fffffff9df99fd5fd5fd5ff5g13/1ff04f9ff04fffffff1ff04f1ff04f3ffa",
  "ef1ff05f5ff46f5fff4f9ff9cfffff6f7ff66f1ff04fbff36f7ff66g25/1ff04g19/05f01f2ff23f8df89f",
  "0ff01f07f03f45ff5f15f01fafffbf27f23fffffff85f2ff67f63f8df89fcdfcdf05f21fffffff55f45f4f",
  "f4ffcdf4ffffffff4df4ff4df4ff5dffff4ff4ff4ff4ffcdffff4df4ff6fffff6ff6ff6ff6ffcdfeff6g11",
  "/4df6ff4df6fffffffffdf4ff9df88g13/9df88f8df88f8df88fcffccf8ff8af9df89f8df8afafffafbffb",
  "bf8df88faffaafffffbf8df8afcdfccfcdfecfffffff8df88g121/0df0ff8df00fffffff0df00f0df00f0d",
  "ffaf0ff00f0ff02f0df00f0df10fffffff2ff22f0df00f8df20f6ff62fcdfccf4df44f0df20fffffff0df0",
  "0f15ff1f85ff0fffffff0fff0ffdff0f05ff8f0fff1f07ff2f15ff0f1fff1f27ff2f27ff2f45ff4f8dff8f",
  "67ff2f8dff8fffffff05ff0fffffff0fff0fffffff8ff0fffffffff5f0ff4df4ff8dffff1ff0ffcffcff05",
  "f0ff05f0ff27ffff2ff2ff0ff0ff95f3fff7f6ff8df8fff5f5ff05f2ffffffff05f0ff05f10ff5ff4fffff",
  "ff45f54f0df10f05f98f0ff10ff7f12f05f10f0ff1ff27ff2f27f32f05f10f8ff30f77f72faffbaf67f76f",
  "1ff31fffffff05f10ff5fc4ff5fd5fffffff45fc6f4dfc4f45fccf5ffd5f47fc6f55fc4f45fc4f77ff6f67",
  "ff6f45fc4fc5ff4f77ffffcdfccffffffff5fe4fffffff4ffe4faffaafa7f22fffffff2fff2f2ff22fffff",
  "ff6ff66f27f22f27f2ff27f32f27ff2f2ff22f37f22fa7f23f77f77faffaaff7f66f37f22fffffff27f22f",
  "25f00g13/35f11f6df44fffffff2ff00f67f46f25f10f2ff00f27ff2f27f22fffffffa5f22f67f62ffdf88",
  "f75f55f25f20g13/8fff8f8ff20fffffff0ff20f1ff31f0ffa8f4ff66f1ff33f1ff20f0ff20f3fff3f2ff2",
  "2f1ff31f8ff20f6ff62f8ffa8f4ff64f0ff22fffffff0ff20f05f80f85f80fffffff15f91f0df80f05f88f",
  "0ff80f0ff92f05f80f15f80f27ff2f27fa2f37fa2g13/8df88f45fcff0ffa0fffffff05f80f05f00f85f0f",
  "ffffffff5f00f0df00f05f88f0fff2f17ff3f05f02f05f00fffffff27f22f05f0ff85f20f67f6ff8df88f4",
  "5f44g13/05f20f0ff21f8ff21fffffff0ff31f0ff21f1ffaff3ff33ffff23f2ff23f0ff23f2fff3f3ff33f",
  "0ff21f8ff21f7ff63f8ffabf4ff65f2ff23fffffff0ff21f55f40fd5f40fffffff55f40f5df40ff5fc8f5f",
  "f40f57f42f55f42f55f40fffffbfffffffddfcfff7f62ff7f62fddfd9f55f44fddfe8fffffff55f60f05f0",
  "0f85f00fffffff05f00fffffff05f8af0ff10f47f46f05f00f05f00f27ff3ffffffff5f00ff5f31fffffff",
  "8df88fffffff15f3ffffffff8df88feffeefe7f66g13/6ff66f67feef6ff66f77f7ff67f66f6ff67f67ff6",
  "f67f66f67f66fe7f76fffffffeffeef67f66f67f66fffffff67f66fffffff85f08fffffff1ff19ffff2af1",
  "5ffbf1ff19f8ff8af15f08f05ff8f27ffaf27f2af05f08fa7f2ffffffff8df88f45f4cf05f28fffffff05f",
  "f8f05ff1f85f00fffffff05f00f0df00f05f8ff0ff01f07f02f05f00f05f01f67ff6f27f33f05f00ffffff",
  "f67f62f8df88f45f44f15f31fffffff05f00f05f90g13/05ff0g13/0ff90fffffff05f90f05f90f37ff3ff",
  "7fb3f15f90f85fb0f67ff2f8df98fffffff05fb0fffffff27fb2f05ff4f85g10/8dffcf0dff4f05ffcf0ff",
  "f4fffffff05ff4f05ff4fafffefffffff05ff4f95ff5f67ff6fafffef45ff4f05ff5fffffff37ff6f9ff99",
  "f8ff88fffffff8ff88f8ffffffff99f8ff9ff8ff8af8ff98f8ff8afefffffaffaafaffaff8ffa8feffeafb",
  "ffbbfcffccf8ffabfffffff8ff88f0ff0ff9ff10ffffffffdf00f0ff00fcdfccffff11f0ff02f8df88f8df",
  "88g10/22fffffff8df20f6ff62f8df88f4df44f0df22fffffff0df00"]

/-- Packed bitset 21 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask21 : Nat := sunMask% [
  "g23/6g11/afefffafffffffefff3fffffffefffeg35/efefff6g11/bg10/affffffffdffcdfdfffdg11/df",
  "afffff9ffbdg49/bffbg156/4ffff05ffff9g18/6g11/6g22/66ffff9g47/dffdfffdf9ff9ffbfffbfbffb",
  "ff9ffbffffffffbfffbg25/bffbbg34/eefffffff7ff45fffffdffffaefbfffdffff4g18/6g19/7fff6g25",
  "/7ff05g127/eg11/5ff5ff7g11/effffffff7ffcg11/6g41/eff6g35/efffffeffdg11/cff8fffffbg38/c",
  "ff8g20/dffeg248/afffefffffff7fff5fffff9fbfffffafff9fefffffffff0fffffff2g33/9fffffffaff",
  "fafffffffbfffdg22/4fffff4g23/3g35/6fffff8g11/2g11/0g30/7fffffefffffeg46/76fffffefffff6",
  "ffff77g31/5ffc6fdfffdfdfffffffffdfcffdg14/7fff6g19/7fffffcffecg10/eeg10/edg25/3fffbfff",
  "ffffeg11/ag11/efffeg23/7fafffafffff6fbfff3g37/7ffeffffffffeffffffffeff6fff7g49/effeg20",
  "/ag14/eff7fffffbffbffffffffbfffff3ff3ffffffff3g26/7ffeffaffffffffaffaffffffff3ff2g11/a",
  "ffffffff7fff7fffffffbfffafbfffbfbffbfffffaffffffffbfff2g25/bffbbfffffffbffag11/e7g127/",
  "efffbfffffff5fff5fffffffdfffffffffbfffffff6g11/6fff3g41/3fffffffdfff9g130/eg11/65fffff",
  "ffdffeffefffdfcffeffcff65g11/7g25/effeg11/7g20/effeg14/7ffe7g16/7g14/6g29/eg14/6efffff",
  "ff7ffeg30/bfbfffbfffffbf9fffff5g11/3g29/dfffdg23/bg169/dg11/bg23/efffff8ff9ffffffffbff",
  "bffffffffbg29/5fffffbfffdfafffeg11/4fffffffafffeg19/6fff6fafffefffffffbfff7fffffff3fff",
  "7fffffffaffeafffffffdfffffbffffffffbbfafffffbffaffcfffcfffffffeg26/eefbffbffffffefaffe",
  "bfffffffdfffdg28/0dffffcdg52/67ffffbg12/7g12/"]

/-- Packed bitset 22 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask22 : Nat := sunMask% [
  "g142/effdg242/07ffff9g30/6g22/66ffff9g59/9g26/bg33/bg34/eeg10/e7g10/aeg10/eg18/6g19/7f",
  "ff6g25/7ff8g128/eg14/7g23/7g14/6g44/7g380/ag35/eg17/2g33/9g11/bfffffffbg92/6fffff8g11/",
  "6g11/0g30/7fffffeg52/76g11/6ffff7g158/3fffbg59/7g11/7fffffbg40/eg17/eg59/eg20/ag14/eff",
  "7ffffffffbffffffffbg17/3g26/7ffeffag11/effffffff3ff2g11/ag50/bg32/bg11/eg11/eg132/bg49",
  "/7fff7g41/bg11/bg130/eg20/dffeffffffffeffeg18/7g25/effeg11/7g20/effeg14/7ffe7g16/7g14/",
  "6g29/eg14/6g11/eg30/bfffffbg83/bg181/bg23/effffffffbg20/bg29/dg35/ag23/efffffeg23/bg11",
  "/afffag13/bg17/bg63/bfffffffdg32/0fffffcdg53/7ffffbg25/"]

/-- Packed bitset 23 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask23 : Nat := sunMask% [
  "g23/eg11/ag17/3g47/efffff6g11/bg19/dffeffdg17/bfffffdg53/bffbg161/2fffff9g53/6fffff9g1",
  "67/eg11/beg10/cg18/6g52/8dg262/efffffeg14/dff8fffffbg41/8g272/bg15/dfffffbfbg21/2fffff",
  "ffbg33/bfffffffbfffag34/cfffff4g23/3g35/6fffff8g11/2g11/2g30/7fffffeg52/7ffffffefffff7",
  "ffff7g158/bfffbg19/bg15/eg23/7fffffafffffffbfff3g40/eg24/7g52/eg44/bffbffffffffbg17/bg",
  "26/7fffffaffffffffbffaffffffffbff2g32/bfffeg10/bfffffaffffffffbfffag28/bbfffffffbffag1",
  "2/7g131/bg19/dg33/3g41/3g11/9g142/edg19/dffeffdff77g11/7g40/7g42/7g16/7g59/6g11/eg30/b",
  "fbfffbg25/bg57/bg181/bg41/bffbffffffffbg29/dg27/4g11/eg23/6fffffeg172/0fffffcdg58/bg12",
  "/7g12/"]

/-- Packed bitset 24 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask24 : Nat := sunMask% [
  "g142/effffffdg13/bg59/bg164/0fffff9g53/6fffff9g167/effffffdffffaeg10/4g18/eg19/7g29/7f",
  "f0dg181/7g44/eg380/bg53/3g41/bg38/efffff4g59/6fffff8g11/6g11/0g36/eg52/7efffffefffffef",
  "fff7g158/3fffbg35/eg29/afffffeg43/7ffeg17/eg59/eg38/7ffffffffbffffffffbg17/3g26/7fffff",
  "affffffffbffeffffffff3ff2g36/afffffffbffbg14/bfffag28/bbfffffffbffeg144/bg19/dg29/7fff",
  "bg53/9g163/dffeg47/eg11/7g38/7g20/7g14/7g44/6ffffffff7ffeg36/bg59/dg23/bg181/bg41/bg11",
  "/bg39/dg67/bg164/0dffffcdg52/6fffffbg25/"]

/-- Packed bitset 25 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask25 : Nat := sunMask% [
  "g23/eg11/eg17/7g47/efffffeg31/dffeffdg80/bg156/cffff27ffff9g18/6g11/6g22/66ffff9g90/bg",
  "28/bbg34/eg11/e7g10/beg10/eg18/6g23/6g28/8dg262/efffffeg17/afffffbg41/8g20/dg255/eg11/",
  "dfffffbg23/8g41/bg11/ag34/5g29/7g35/6fffff8g11/ag11/0g30/7fffffeg52/76fffffefffff7g167",
  "/bg59/7g11/7fffffbg40/eg17/eg59/eg47/bg53/7fffffag11/ag11/2g11/ag41/ag41/bg11/bg11/eg1",
  "32/bfffffffdfff5g41/7g41/bg11/9g130/eg12/5g10/eg11/effdfffdg11/7g64/eg17/e7g16/7g59/eg",
  "11/eg30/bfffffbg83/bg214/bg11/bg38/dg27/7g35/7g29/7g11/afffffffdg26/bffdfffeg34/eeffff",
  "bg11/ebg40/0fffffcdg58/bg25/"]

/-- Packed bitset 26 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask26 : Nat := sunMask% [
  "g121/cffdbg16/abfcffcdfffffffcfffffag14/bffffffbffffaffffffff8ffaffeffeffcff89g11/bg17",
  "/afffffcg11/afefffafdfffff8g29/ag15/8fffffff8fff8fffffcg13/cfffdg10/0cg16/08ffff9g11/9",
  "g11/2ffffffeffff2g11/eaffff6bffff9fffff4cg16/99fffffff9ffddg13/dfffdffff9ff9fff9fbg26/",
  "bg12/dfffffff9ffd9ffffdg20/5ff4efdff0cg10/2ff5ff0cf7ffaef1ffffffff4g11/bffffffeg19/7ff",
  "6eg25/5ff0dg124/4ffcff5ffffffffeff6g14/4fffff7ff7g11/eff6fffff6g11/cffeff6g14/eff6ff6g",
  "254/6ff2ffbff2ffffffffaff3afffffffefffbf3fffbf2ffag11/3ffffffff2ff2ffffffffaffbaffff6f",
  "feffeeffffeffafffbg13/5fffff8g23/5fffff0fffff0g17/6fffff2g11/8fffff6fffffcg11/ag11/0g1",
  "1/cff1g11/2ffcff4ffcfffff9fffffeffcg11/3ffefffffaffag11/bfffff6ff8ff8fffff5ffaff6fffff",
  "fffcff0fffff7g41/7g11/7g41/7g17/7fffffcefffffdfffffffeffeefcffcefcffcff5fffdfcffcg11/e",
  "ff7fffef6g15/dfffffffcfffcg10/eg11/edfeffag14/afffaf2ff2afffffff6fffefaffag11/bff6fffa",
  "ffff2ffffffffbfffbf7ff7ffaffaaffff6ef3ffebg10/7ff6ff4g14/bff3bf6ff4dg11/bg23/bfaff2fff",
  "fffffaffabfeff7bffffcdfffffff2ff6bg133/6ffaag16/bbfffff8f4fffaf8fffff0ff9g11/aff6fffff",
  "2ffag20/9ff99ffffcff3ffebfffffff8ff8dfcffdefcff4g11/6fffffccf5ffddf4fffef5g14/6fffffff",
  "f6ff6ffffffffcffedffff6ffeffccffff5dg16/6df4fffbfffffdfffffffefffff4fff9f5fffff7fffbg1",
  "9/7fffbf7g11/cfff9f7fffffffffbfffffdf6fffbfffffffcfff9g10/7g11/eeg10/ceg10/6g11/eg24/e",
  "ffff6effffdfffffceg22/0af9ff0ffffffffafffefffffffcff8af4fff8f4ffcg11/3ff6fffbg17/9ffff",
  "fffaffaefffffff3ff7g18/effff6g14/7ffeefffffff7fffeffff7g11/7ffffffff7ff6g23/efffffeef7",
  "ff6ffffffff7ff6g30/efffffbfffffbg23/ag29/efffffefffffbg11/bf5ffffffff5cg10/2afcffccf4f",
  "fcff8fff9f4ff0g11/2ff6fffeffff3g20/affc9ffffccg13/3ff3bg19/eg50/bffffffffeffbffefffffa",
  "ffbg20/afffff6fffffeg11/efffff6g11/eg23/eg23/6fffffeg11/eg11/7fffffdfffffafffcfffffffb",
  "fffffbg11/8fffffag17/eg17/dfffdfffffbfbfffbfffffcfafffbfffffffafffdf6ff4ffbff1g11/2ff2",
  "ff0dfeffcdg22/ag11/effffffffafffdf6ff6fffff8ffffffff2g11/2ff0d"]

/-- Packed bitset 27 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask27 : Nat := sunMask% [
  "g178/bg23/bg42/bg23/bg53/bg64/bbffffbg23/bg59/bbg130/5g14/7ff5ff7ffbff3ffffffff5g11/bg",
  "26/7g29/7ff1g125/7fffff5g95/7g288/bfbfffbf3g35/bfffbg23/bg19/bg23/7fffff3fffff3g35/bff",
  "fff7g29/3g14/3g71/bfffff7fffffbg11/7g11/3fffff7g41/7g71/7g29/dfffffdg11/dg272/bffbbfff",
  "ffbg17/bg163/7fffffbfffff3ff9g11/bg32/bff9g23/9g11/5g17/dg14/7g44/7fffffdg23/7ffffffbg",
  "19/7fffbf7g51/bf7g33/bg10/7g35/7g41/7g35/3bfbff3g23/bbfffffbg16/bffffffbg17/bfffffffbf",
  "fbg11/7g23/7g14/7g20/7g59/7ffffffff7ff7g36/bfffffbg23/bg53/bg31/7fffffbfffff7g47/bg23/",
  "3fffbg82/bg11/bg50/7g59/7g29/7g29/bg17/bg45/bg34/7g23/3g29/bg29/7fffffbg25/"]

/-- Packed bitset 28 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask28 : Nat := sunMask% [
  "g149/dfffffffdfffffbg44/eg179/0fffff9g53/6fffff9g149/effffffdg17/dffffaefbffffffff4g18",
  "/eg19/7ff6g26/7ff0g125/effdg29/dg23/7g23/7g395/5fffffbg23/dfffff9g23/7g17/dg11/dg11/bg",
  "11/9g11/dg17/dff5ffdfffff9g50/6fffff8ffffffffbg11/dff0fffff7g119/eefffffdg13/dffffffff",
  "cffdfffdfdffcg14/7fffeg25/dfffcg22/eg26/7fffbg13/bg21/eg19/7fffffbfffffffffeg22/eg20/7",
  "ffeg74/7g140/eg98/7g137/5fffffffffdg13/dfffdfdfffffffffbg23/bg17/dg17/df7g11/dfffbg124",
  "/6g32/dfffdffffcg36/dg10/eg50/7ffeg17/7g68/7ffeg36/bfffffbg77/bg211/bg155/bfffdg13/bg1",
  "1/9fffffbg47/bfffffffffcfbg20/6g23/4dffffcdg47/dffff6fffffdg25/"]

/-- Packed bitset 29 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask29 : Nat := sunMask% [
  "g124/dg23/dg65/bg54/bfdfffffdg57/bg19/dg32/3bffffbg35/bg17/7g11/7g18/bg127/dg23/7ffbff",
  "1ffffffff7g38/7ff7g26/5ff1g125/5ffdg35/7ff7g14/7g17/dfffff7g281/bg27/bf3fffbf7g23/bffb",
  "g17/7g14/bg17/5fffffbg23/5fffff1g29/3g11/dg11/dg11/bg11/1g11/dg17/dff5ffffffff9g50/7ff",
  "9ff9fffff5g14/dff9fffff7g41/7g53/7g23/dg20/dffdfffffdffffffffdffdg14/7g29/dg149/7g23/7",
  "g77/7g167/5g11/5ffdg14/7fffff7g23/dffdg20/dfffffdffdffdg20/dffffffff5fffff5g23/7ff7fff",
  "fffffdg14/dfffff5g17/7ff5g23/5fffbf5fffff7fffbg23/bg19/7fffffffffbfffffff7g15/bg46/7g4",
  "1/7fffffdfffffdg23/7g140/7g20/7g20/7ff7g44/7ff7g36/bfffffbg23/bg53/bf5g29/5fffff9fffbf",
  "5g17/7g29/bg23/3fffbg70/bg20/bg173/bg11/9g53/bg11/bg20/5g23/5g59/7fffffdg23/df"]

/-- Packed bitset 30 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask30 : Nat := sunMask% [
  "g121/eg20/effffffdfffffffeg69/bg35/efffffbg65/cfffffeg28/ccg16/0dffff9g30/eg22/6fffffd",
  "ffffffcg28/ddg17/dffff9ffbfffbg49/bg32/eeffff8cg10/effffffdffffaefbffffffffeg18/eg19/7",
  "fffeg25/7ff8g125/6ffeg14/6g14/effffffff7g14/6g44/6g374/7fffffag29/bfffffeg17/6g23/6g29",
  "/bg92/7fffff9g11/7g11/1fffff7g41/7g77/eefffffdg10/eeffffcffeffcffffffdfeffeg14/7fffeg2",
  "5/efffcg22/eg398/bfffffbg47/bffbg23/eg122/7fffffffffdg13/7fff9g11/bg19/7g23/7g15/dffff",
  "fbg11/bg124/6effffcg20/effcefefffcfeffeg44/effeeg10/7g18/effffeg14/7ffeg17/7g59/6g11/e",
  "g335/bg26/7fffffeg17/7g11/eg23/eg23/6g29/7g15/cg13/bg11/efffffbg17/eg29/bfffffffffcfff",
  "ffbg16/6g23/2fffffeg53/7fffffbg25/"]

/-- Packed bitset 31 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask31 : Nat := sunMask% [
  "g23/eg11/effffffff7ff6feffeg12/eg20/7ff6g11/6ffff6eg31/dffeffdfffffeg15/bg10/cdg37/eg4",
  "2/dffcfffffbg17/affffeag40/dafffffeg14/dfdbg10/eeffffffff7ffcffff16ffff9g17/eeffffccff",
  "7ff6g22/66ffff9cfffff4ff7g26/bffffffffdg10/dff9g59/bbfffffdffdffdg22/a6g10/e7g10/beg10",
  "/e6g10/dcfffff6g23/6g25/dff9g21/7g23/7g41/7ff7g29/7fffffffeg11/dff5g20/eff7ffeg47/cfff",
  "fffdf7fffffffffdfdg23/efffffbbfeg14/afffffbg41/abfeg21/bg247/efff6g11/cfffffag13/e7ff6",
  "fffffbffffffff7ffag29/8g11/9g22/3g45/df7fff7g23/7f7fffff9fffdfffff7f7g11/1g21/7fffffff",
  "d6ffffdcg10/7g15/7g23/7f76ffffffff7ff6ffff7dg10/dg129/7ff7g16/3bg56/7f77ffffbfff7ff7ff",
  "7ffbffffffff7f7g29/deg16/eeffffbbffffdcfffffbg32/dffdffffe8g19/efff6g10/66fffff3fffffd",
  "g10/37ffffefffff7dfffff3g22/77ffffa8fefffdffff6ag10/3g11/afffffffff7g13/bg17/afff7g37/",
  "bg21/7g23/5f6fffffbffcffefffffffff7g10/eff6g26/e7f6fffdfefff7g16/d5f3g11/33fffffffdff7",
  "5fdff73ffffbg11/33feffaffeff6ffffff7g22/77g11/dffff7bg10/bbg128/7f2fffffffff5g10/dffaa",
  "ffffffff7fefffffaaffffffff7ff3g25/ddff8g10/7ffffffffddfbbfffffffe7f66g17/6g16/7fffffff",
  "feffeffffff6g38/7f6fffffffff7ff7ffffffff7g47/7g59/7g208/effffffffbg50/dg23/effffffdg28",
  "/e7g29/7g10/efffafffffffdfffdg19/efffefefffefffffeg25/efffefffffbfdfffdfffffbfffffffdg",
  "32/1bfcffcdg13/effafffdfeg35/abfcfffdg18/"]

/-- Packed bitset 32 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask32 : Nat := sunMask% [
  "g23/eg11/effffffff7ff6feg51/6ffff7eg31/dffeffdg234/7ffcffff37ffff9g18/effffffff7ff6g28",
  "/9cfffff6ff7g35/dg73/bbffffffffdffdg22/eeg10/e7g10/beg10/e6g17/6g52/9g21/7g98/7g19/dff",
  "5g23/7ffeg47/dffffffdf7fffffffffdg25/eg23/afffffbg41/ag272/efffeg11/dfffffbg14/7ffffff",
  "ffbffffffff7g32/bg11/9g74/7g31/9g11/7g11/9g21/7ffffffff7fffffeg62/7ff7ffff7g162/bg68/7",
  "ff7ff7ffbffffffff7g31/dg17/eeffffbbg11/bg40/eg20/eg86/ag11/eg11/3g11/ag41/ag41/bg156/b",
  "fffffffdfff5g25/eg15/7g41/bg11/bg130/efffffffff5g13/eg11/eg15/7ff7g40/7ffffffffdg14/eg",
  "18/7g16/7g57/7f6g12/7g116/7g268/dg90/7g10/efffafffffffdg27/efefffeg43/dfffffffffbfffff",
  "ffdg32/1fffffcdg58/bg25/"]

/-- Packed bitset 33 in the quad geo6r03neg x certificate. -/
noncomputable def certificateQuadGeo6R03NegXMask33 : Nat := sunMask% [
  "g151/eg111/efffffbg23/ag41/efffffeg29/eg16/16ffff9g18/eg11/6g22/76ffffdcfffff4g52/9g59",
  "/bffffffdg28/beg11/7g10/beg29/6g23/6g28/9g128/eg14/7g26/eg56/7g380/eg15/efffffag23/bg1",
  "54/7fffff9g11/7g11/1g30/6g16/7g41/7eg11/6ffff7g281/deg22/bbg11/bg61/eg14/7g65/7fffffbg",
  "23/3g11/bg83/bg156/bg17/bg19/eg51/dfffffbg11/bg185/7g40/7g20/eg21/6g16/7g59/7g12/7g334",
  "/bg110/eg45/ag37/efffeg47/dfffffbg40/3g65/bg25/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R03NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R03NegXMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := (sunMask% ["g3600/"])
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := certificateQuadGeo6R03NegXMask2
private noncomputable def m6c0 : Nat := certificateQuadGeo6R03NegXMask3
private noncomputable def m7 : Nat := certificateQuadGeo6R03NegXMask4
private noncomputable def m8 : Nat := (sunMask% ["g3600/"])
private noncomputable def m9 : Nat := certificateQuadGeo6R03NegXMask5
private noncomputable def m10 : Nat := (sunMask% ["g3600/"])
private noncomputable def m11 : Nat := certificateQuadGeo6R03NegXMask6
private noncomputable def m12 : Nat := certificateQuadGeo6R03NegXMask7
private noncomputable def m13 : Nat := certificateQuadGeo6R03NegXMask8
private noncomputable def m14 : Nat := certificateQuadGeo6R03NegXMask9
private noncomputable def m15 : Nat := certificateQuadGeo6R03NegXMask10
private noncomputable def m16 : Nat := certificateQuadGeo6R03NegXMask11
private noncomputable def m17 : Nat := certificateQuadGeo6R03NegXMask12
private noncomputable def m18 : Nat := (sunMask% ["g3600/"])
private noncomputable def m19 : Nat := certificateQuadGeo6R03NegXMask13
private noncomputable def m20 : Nat := (sunMask% ["g3600/"])
private noncomputable def m21 : Nat := (sunMask% ["g3600/"])
private noncomputable def m22 : Nat := certificateQuadGeo6R03NegXMask14
private noncomputable def m23 : Nat := certificateQuadGeo6R03NegXMask15
private noncomputable def m24 : Nat := certificateQuadGeo6R03NegXMask16
private noncomputable def m25 : Nat := certificateQuadGeo6R03NegXMask17
private noncomputable def m26 : Nat := certificateQuadGeo6R03NegXMask18
private noncomputable def m27 : Nat := (sunMask% ["g3600/"])
private noncomputable def m28 : Nat := certificateQuadGeo6R03NegXMask19
private noncomputable def m28c0 : Nat := certificateQuadGeo6R03NegXMask20
private noncomputable def m29 : Nat := (sunMask% ["g3600/"])
private noncomputable def m30 : Nat := certificateQuadGeo6R03NegXMask21
private noncomputable def m31 : Nat := certificateQuadGeo6R03NegXMask22
private noncomputable def m32 : Nat := certificateQuadGeo6R03NegXMask23
private noncomputable def m33 : Nat := certificateQuadGeo6R03NegXMask24
private noncomputable def m34 : Nat := certificateQuadGeo6R03NegXMask25
private noncomputable def m35 : Nat := certificateQuadGeo6R03NegXMask26
private noncomputable def m36 : Nat := certificateQuadGeo6R03NegXMask27
private noncomputable def m37 : Nat := certificateQuadGeo6R03NegXMask28
private noncomputable def m38 : Nat := certificateQuadGeo6R03NegXMask29
private noncomputable def m39 : Nat := certificateQuadGeo6R03NegXMask30
private noncomputable def m40 : Nat := certificateQuadGeo6R03NegXMask31
private noncomputable def m41 : Nat := (sunMask% ["g3600/"])
private noncomputable def m42 : Nat := certificateQuadGeo6R03NegXMask32
private noncomputable def m43 : Nat := certificateQuadGeo6R03NegXMask33
private noncomputable def m44 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [38266, 75391, 261387, 27442, 257022, 102362, 214786, 22475, 127053, 22435, 103797, 22405,
    129382, 222138, 214823, 33538, 63205, 215, 130258, 9373, 214869, 200146, 22652, 158916, 31083,
    9518, 27766, 27962, 242683, 103430, 38322, 86279, 22559, 9545, 23099, 22997, 265236, 146700,
    27983, 164478, 207006, 155101, 155210, 214997, 338655, 285119, 55206, 231709, 222161, 170089,
    707, 226120, 222242, 35322, 64663, 246987, 161253, 10497, 85558, 35655, 112047, 223569, 76686,
    23628, 129968, 317423, 265260, 100262, 31393, 127541, 136968, 247015, 55465, 120464, 89373,
    129487, 83480, 55904, 160940, 91846, 55656, 34488, 235940, 338662, 219588, 164721, 196600,
    10416, 136680, 111957, 249220, 111582, 83341, 1276, 243017, 242220, 64443, 24279, 32173,
    40459, 188691, 112110, 234843, 1128, 23245, 120447, 1053, 120415, 28749, 104542, 248715,
    76841, 23289, 262529, 23145, 76651, 55738, 23823, 10167, 89316, 101103, 243268, 30363, 209232,
    249074, 147132, 306089, 78194, 89395, 215633, 185489, 25155, 24394, 224848, 207231, 251696,
    232773, 289146, 226351, 162529, 252426, 175650, 146594, 82441, 220062, 28940, 121371, 13029,
    195296, 56398, 42200, 92192, 147165, 323045, 162653, 181495, 271142, 163538, 145837, 224426,
    57023, 30436, 38985, 147334, 101193, 118075, 42355, 54047, 130408, 2380, 143120, 188914,
    225102, 195411, 91001, 103527, 120703, 51770, 183585, 293852, 87050, 43189, 131958, 41703,
    87223, 29041, 11820, 263254, 127822, 252725, 241210, 111171, 11379, 92271, 122055, 111195,
    115063, 112599, 98870, 295123, 15330, 66832, 78319, 243571, 122226, 138168, 112471, 128376,
    2843, 48614, 207295, 119763, 66318, 276416, 165826, 263453, 294891, 288937, 25169, 41477,
    247402, 33748, 247137, 270295, 53376, 213790, 278031, 102960, 122036, 13216, 110019, 276220,
    143338, 112455, 186217, 222560, 118211, 40533, 147961, 128356, 148269, 98988, 14659, 102754,
    121738, 42650, 127886, 176995, 13611, 53450, 253273, 207490, 106423, 145577, 166402, 241370,
    275124, 161797, 138294, 114724, 52101, 240997, 314766, 266751, 28637, 29276, 113903, 36457,
    29294, 29298, 316393, 215940, 152279, 123269, 235717, 68357, 253388, 68866, 166647, 183686,
    276361, 39705, 84014, 67449, 203458, 220364, 43744, 39116, 57588, 198133, 24205, 207352,
    115615, 57864, 12394, 252744, 162753, 14229, 177264, 222353, 135170, 122894, 132393, 112630,
    15325, 147596, 104026, 237193, 232998, 189125, 35817, 232860, 318970, 211993, 232921, 87574,
    226499, 238155, 232933, 67167, 77622, 42862, 161722, 66344, 275369, 25842, 68817, 114929,
    90344, 190050, 68397, 294741, 84024, 166670, 185410, 68478, 106839, 261520, 24249, 25050,
    160124, 70867, 84671, 17204, 228040, 160144, 240604, 178719, 304201, 338672, 338697, 95117,
    79273, 223929, 183407, 90741, 132680, 333995, 338706, 95253, 44981, 132726, 238924, 328092,
    291889, 6403, 167846, 254378, 217378, 45567, 338721, 183708, 239065, 338748, 324962, 26431,
    17824, 338762, 319479, 338778, 195751, 315600, 303464, 128853, 314071, 330667, 212628, 195776,
    309467, 283456, 288077, 140656, 157856, 157913, 313225, 338791, 295692, 145165, 191446,
    319515, 337175, 266521, 303254, 323732, 310036, 160254, 213950, 313495, 268605, 7490, 18263,
    7567, 150268, 268675, 245290, 72590, 338803, 338822, 306726, 135642, 136363, 18520, 245398,
    158196, 309655, 60428, 195871, 338839, 233963, 96164, 158240, 292180, 190957, 196484, 141046,
    179418, 282437, 273948, 18807, 18823, 338854, 228836, 270824, 248294, 284467, 325435, 325522,
    315740, 269111, 311252]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [179500, 179523, 46354, 338873, 18882, 297065, 289897, 338890, 61018, 338911, 286172, 8031,
    283792, 254942, 172241, 260095, 323910, 239450, 26786, 265630, 150772, 26845, 88048, 338926,
    84988, 130782, 150829, 205076, 313150, 320484, 141423, 294562, 125574, 264598, 338938, 272037,
    19883, 245859, 333128, 269348, 47198, 187765, 218369, 221125, 323995, 33160, 183135, 304591,
    175004, 221171, 136429, 33184, 163983, 88115, 310322, 338950, 27041, 27079, 324020, 73800,
    213254, 231302, 234392, 338964, 334165, 319112, 319739, 231336, 319086, 314312, 296151,
    205314, 250079, 62222, 300075, 316301, 62288, 39995, 269554, 246258, 249047, 312562, 203086,
    229479, 312934, 206551, 338981, 188155, 338997, 231124, 194561, 97666, 33382, 234529, 118720,
    339016, 194629, 213401, 208798, 310396, 323293, 318102, 126426, 339034, 229693, 50546, 246568,
    302378, 129146, 339049, 180762, 143951, 21438, 264936, 126580, 323210, 325266, 277754, 339071,
    339076, 21523, 310711, 265029, 29678, 205929, 74841, 278646, 199958, 246658, 195014, 252260,
    313324, 297348, 142708, 270106, 182921, 142748, 293026, 281408, 29689, 322816, 113575, 188454,
    181173, 47908, 319931, 169781]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9061]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9061]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9061]
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [9061]
private theorem eq5 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [9100, 27424, 75434, 22296, 27497, 94, 75460, 34190, 158, 221450, 248684, 75528, 91398, 98407,
    52713, 30984, 114061, 33631, 9267, 9283, 22504, 214823, 54349, 82153, 130258, 83093, 232525,
    113752, 82097, 33556, 91483, 22701, 27954, 388, 55036, 38322, 707, 219480, 63291, 9518,
    111641, 164441, 129438, 252554, 242973, 240172, 35529, 111889, 219510, 52760, 271102, 232535,
    281734, 134596, 120560, 120158, 76311, 250775, 63655, 224304, 48399, 76331, 285119, 10143,
    137185, 237858, 37571, 63938, 1458, 153113, 27983, 242863, 63903, 175459, 164721, 55660, 1494,
    1621, 1540, 49897, 10685, 164508, 82165, 28144, 1448, 203595, 91701, 34473, 104333, 100253,
    265271, 38528, 151953, 28387, 22892, 1252, 10692, 181323, 51705, 131772, 27898, 10324, 206074,
    231717, 76178, 144141, 234859, 137295, 83624, 64466, 231041, 10654, 56121, 40459, 76633,
    89348, 120449, 120480, 120366, 120317, 131085, 35342, 314624, 55518, 31407, 10023, 219925,
    91789, 23130, 197635, 935, 279738, 120377, 246985, 77165, 1356, 80753, 181354, 137322, 104445,
    109737, 248719, 76826, 215610, 176447, 24319, 89585, 219722, 65080, 323540, 111165, 113840,
    11467, 35716, 104824, 185872, 252426, 30370, 28940, 65018, 85583, 28800, 164792, 92040, 65630,
    335222, 12048, 49672, 93572, 92635, 87387, 146892, 147050, 206426, 173353, 81142, 2309, 12204,
    173386, 240311, 207231, 144887, 155543, 317439, 48646, 173434, 56398, 77404, 267427, 165410,
    137380, 85605, 224439, 166228, 121453, 65004, 137002, 206102, 92029, 2172, 155628, 184154,
    67605, 87150, 119088, 170574, 1819, 41551, 248933, 12114, 101488, 236845, 1841, 11571, 185237,
    163116, 145866, 98838, 243421, 171210, 102914, 56941, 42245, 51469, 247426, 41703, 57885,
    127488, 153753, 42286, 76987, 104691, 28302, 129630, 127835, 263352, 232690, 235009, 51909,
    252905, 66123, 215791, 250839, 32016, 339089, 226436, 93800, 90206, 102254, 220204, 210211,
    138881, 177595, 210857, 42906, 12816, 211395, 143407, 202264, 192228, 154220, 318951, 176457,
    51755, 161729, 39158, 241254, 290433, 173206, 146987, 261643, 215718, 93640, 197701, 317004,
    247137, 24486, 105058, 252725, 83854, 39357, 267462, 226800, 13202, 40500, 101645, 112599,
    115164, 252917, 188819, 36310, 213806, 43423, 210082, 226925, 93771, 32365, 203251, 90176,
    258668, 210203, 276507, 101313, 165609, 198275, 262558, 284596, 115278, 3856, 39533, 114601,
    176970, 207477, 102262, 154362, 175801, 148099, 42650, 132109, 138260, 67081, 66223, 3055,
    82656, 123104, 13850, 50014, 309405, 156651, 270322, 152093, 42928, 165057, 12844, 12852,
    15508, 110348, 67449, 143432, 297560, 68478, 271233, 261520, 160962, 118157, 3192, 24428,
    118050, 102689, 152772, 80973, 57206, 25587, 305294, 98901, 307548, 279820, 256311, 84209,
    232836, 223668, 122226, 136740, 66141, 83883, 221801, 152148, 260885, 131425, 249494, 224355,
    231509, 145994, 110187, 67934, 53154, 205695, 184271, 66959, 42585, 13570, 112772, 68649,
    122391, 171398, 156314, 253262, 78454, 173558, 53467, 289167, 67047, 173271, 42757, 105612,
    3077, 147702, 81498, 42862, 200431, 48880, 39061, 192033, 123157, 89050, 51625, 30287, 156506,
    192071, 159624, 14044, 105831, 3173, 201501, 15574, 77138, 163242, 184228, 156109, 81380,
    102456, 92951, 183290, 13293, 317376, 39436, 222564, 145899, 177348, 132032, 43505, 165619,
    78403, 53450, 24669, 153283, 12772, 24727, 303644, 29249, 257386, 287345, 216108, 68343,
    13969, 68353, 32104, 106805, 94116, 34598]
private theorem eq6c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1)
  c6c0 = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [276517, 216218, 160777, 222633, 257222, 115688, 156791, 300273, 297775, 339117, 339125, 233030,
    285339, 160799, 328706, 69250, 87697, 267001, 177882, 15732, 319318, 286932, 308670, 69423,
    15791, 297227, 253608, 272497, 339138, 267013, 36538, 296500, 94521, 339153, 339176, 212030,
    253643, 242720, 139390, 43994, 250394, 139439, 69551, 339197, 212068, 69639, 222768, 206640,
    339213, 339224, 300712, 16114, 44146, 328394, 317534, 339245, 285653, 285679, 167171, 216534,
    220419, 211182, 148858, 174124, 157050, 5422, 16372, 5467, 318277, 308978, 26095, 259283,
    281839, 5588, 178251, 220471, 334454, 334789, 253916, 336216, 192983, 339250, 339272, 307777,
    220529, 90663, 330993, 70376, 339282, 339309, 198686, 193083, 208168, 204304, 167486, 44479,
    339322, 330504, 193095, 270442, 193110, 339334, 94674, 5707, 332036, 178582, 175492, 244572,
    116894, 330302, 44663, 94848, 332639, 339352, 167797, 198785, 311153, 32845, 160097, 339365,
    146078, 339376, 178722, 336517, 337736, 154755, 247904, 295547, 339399, 333976, 17352, 237141,
    71130, 236378, 270491, 6063, 289411, 44849, 267076, 95323, 244860, 289126, 45134, 331562,
    280272, 146494, 149712, 6590, 220661, 249876, 220695, 272427, 206965, 221989, 235275, 222918,
    244922, 17638, 71604, 339421, 233702, 320035, 193542, 329112, 312736, 317131, 339424, 195780,
    168091, 39829, 168116, 193794, 30678, 228556, 150122, 204721, 339451, 305474, 193926, 265860,
    72409, 289773, 7539, 299448, 258095, 283554, 60163, 268675, 7762, 305146, 228717, 339458,
    330677, 305820, 145275, 72731, 327440, 179384, 18762, 286113, 308101, 290348, 338890, 339482,
    61018, 72982, 8031, 309346, 83037, 46435, 283809, 202980, 314793, 298698, 239338, 311773,
    282186, 314211, 339503, 236493, 330704, 125320, 172263, 84944, 282236, 323910, 155030, 339508,
    301229, 339521, 176067, 294518, 265658, 150884, 125589, 150901, 79804, 303554, 141562, 282719,
    187737, 141640, 297452, 308321, 255117, 35202, 189733, 306078, 229217, 281022, 174915, 339543,
    61733, 134575, 317888, 83068, 141836, 33279, 175019, 169367, 269576, 199428, 188134, 218778,
    339556, 339005, 339568, 218855, 297148, 199450, 223990, 118724, 40080, 213405, 326435, 266733,
    329863, 308465, 175091, 319776, 311407, 126288, 328989, 337395, 206157, 126360, 316686,
    272180, 339597, 126461, 21387, 52406, 50546, 305175, 129140, 197523, 266631, 339612, 325266,
    180805, 339624, 339641, 294717, 21598, 232367, 288909, 194853, 278388, 109083, 181051, 339657,
    327892, 296351, 277864, 255855, 50605, 240035, 202098, 225657, 286796, 281424, 265739, 286809,
    339674, 339691, 321411, 169823, 318186, 203194, 339701, 219322, 126757, 281637, 336132,
    281675, 21990, 301990, 117679, 339718, 299400, 325366, 195203, 339729, 339755, 85272, 88347,
    234785, 339768, 339790]
private theorem eq6c450 : m6c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [221768, 54771, 22320, 27517, 29838, 27442, 257022, 9125, 63105, 22392, 52748, 52942, 103799,
    129396, 246896, 75600, 75577, 161544, 80263, 9202, 33827, 109579, 113774, 252535, 54845,
    37652, 34205, 172812, 37315, 272, 55003, 34882, 80453, 9775, 99541, 287221, 111064, 215058,
    860, 229973, 155210, 183868, 64361, 34827, 170047, 1020, 91765, 117866, 76570, 89120, 223613,
    23245, 100876, 28074, 184875, 209124, 258179, 91516, 184577, 10424, 34256, 49660, 51016,
    251660, 86702, 55702, 103446, 89395, 80783, 81045, 55674, 226040, 13029, 252672, 55810,
    243017, 64172, 64501, 80895, 185489, 13045, 181493, 271142, 15219, 105301, 36350, 84272,
    320514, 23823, 104383, 1045, 1191, 23523, 77952, 82514, 93531, 88976, 263296, 328352, 131806,
    3365, 249459, 92750, 67617, 316204, 185910, 155763, 78189, 215524, 11305, 11880, 320536,
    127794, 138033, 162753, 147596, 176621, 240402, 267494, 266101, 93195, 122981, 215881, 243893,
    110214, 198069, 99006, 29299, 339795, 323394, 43694, 260709, 2137, 51690, 136215, 130298,
    28400, 129469, 99927, 11434, 1719, 238174, 155602, 219959, 92573, 161584, 171044, 156072,
    3382, 173757, 175650, 28503, 38831, 185589, 11888, 28575, 25375, 263340, 220133, 213790,
    147492, 177247, 226779, 15174, 250488, 201657, 94153, 29133, 132405, 78295, 260771, 101294,
    36021, 122345, 106184, 13464, 138576, 29139, 93860, 191967, 128424, 148032, 119200, 146002,
    328074, 4610, 41847, 186286, 276416, 173594, 339810, 170823, 315153, 186077, 266764, 170910,
    13901, 177143, 14963, 294891, 238359, 297780, 296860, 94427, 308675, 186360, 107082, 111732,
    186390, 192605, 202778, 339837, 323448, 339850, 139998, 228054, 86735, 254201, 268122, 6042,
    212477, 273499, 140155, 211212, 339866, 339872, 339900, 283343, 309097, 59910, 336685, 60011,
    6963, 295648, 339915, 339935, 158004, 160279, 317180, 124836, 268941, 271946, 314183, 217889,
    217934, 60999, 315779, 294388, 339948, 194337, 292505, 239631, 330144, 202021, 339016, 266596,
    126394, 40205, 196112, 246658, 255832, 195014, 339954, 332325]
private theorem eq7 : m6 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [9061]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [38267, 53, 50674, 90911, 37558, 35275, 54799, 52918, 31072, 75763, 86778, 111867, 225687,
    185079, 27716, 146751, 55217, 134849, 31100, 183148, 172712, 113803, 146821, 120350, 28103,
    226090, 76761, 34851, 129557, 10295, 318239, 232505, 30140, 202555, 10526, 237922, 54409,
    14194, 121955, 101588, 78327, 14607, 185209, 252663, 10167, 100830, 54048, 85898, 127698,
    10059, 10751, 166003, 56333, 241664, 231452, 173486, 65494, 11272, 243514, 135170, 147860,
    242352, 324463, 67871, 216047, 57458, 203344, 24620, 58982, 202533, 166479, 211834, 93324,
    93368, 59153, 339968, 29511, 324345, 59857, 30617, 306745, 241865, 339988, 297503, 296184,
    191183, 40060, 250910, 37084, 340008]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9061]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -1, -3) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [75391, 53, 82044, 50674, 90911, 75482, 37558, 86778, 103430, 275248, 91613, 22652, 75811,
    75547, 38490, 35350, 55217, 34851, 232505, 172712, 10295, 34562, 338655, 136680, 23656, 54048,
    120350, 159362, 226351, 240385, 34998, 143388, 105680, 63257, 38305, 48441, 28377, 234843,
    252663, 30140, 100830, 10059, 102413, 185458, 87018, 92732, 92148, 241664, 247126, 181507,
    101588, 147860, 242352, 78319, 42843, 211834, 93368, 139014, 69397, 227281, 339968, 298443,
    297503, 180562, 142664]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -3, -1) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38267, 40260, 53, 29809, 261386, 35275, 54799, 257022, 9125, 170073, 40302, 52748, 37558,
    33534, 63121, 83081, 134121, 48221, 52942, 249178, 202228, 98390, 9388, 232084, 28103, 113760,
    52918, 109548, 222138, 50774, 27773, 172812, 224035, 225687, 86778, 85844, 33827, 252535,
    83292, 41024, 30995, 63257, 37315, 185079, 275248, 215058, 127037, 80263, 31072, 226065,
    242912, 111867, 49660, 113803, 29865, 183148, 200882, 91765, 10295, 75995, 226162, 23869,
    146821, 55432, 55464, 185172, 10751, 55486, 232505, 246949, 31100, 376, 159332, 38490, 10167,
    120580, 30054, 236614, 173096, 38772, 80576, 80501, 31504, 181493, 229973, 33843, 80551,
    85858, 155470, 23385, 51016, 202555, 55674, 103941, 10040, 10059, 209124, 120350, 33698,
    147093, 284856, 219801, 145818, 78189, 201668, 27607, 100830, 64172, 53958, 10639, 236094,
    131806, 166094, 120939, 65811, 224864, 29013, 183041, 240278, 121955, 53376, 135170, 78327,
    261488, 191912, 192176, 83951, 29160, 154350, 84319, 94008, 93308, 76761, 80406, 103446,
    320518, 28377, 38912, 103915, 100859, 104383, 30175, 85898, 64501, 166003, 98673, 41611,
    56333, 173757, 144490, 322018, 287105, 173774, 11705, 147323, 173486, 185303, 129613, 101185,
    24502, 184916, 88472, 173263, 220133, 189033, 253168, 58017, 226855, 29133, 186189, 33967,
    43308, 260771, 15355, 242352, 243570, 237956, 51517, 98974, 4592, 3752, 87079, 224094, 324463,
    183312, 177508, 203344, 58933, 215854, 93906, 132067, 159549, 58982, 4610, 14676, 202533,
    14725, 110214, 145024, 166479, 198069, 156434, 266764, 166525, 315172, 13912, 93324, 270173,
    93368, 15497, 114872, 77054, 248812, 15090, 67429, 15126, 201022, 174027, 340025, 159654,
    59153, 162125, 228054, 340042, 305752, 331527, 271607, 84732, 335700, 209659, 283343, 59857,
    149790, 262447, 146400, 225305, 340058, 174503, 202882, 264321, 152476, 306745, 35157, 88043,
    96289, 236471, 223093, 125161, 199098, 204972, 284542, 306802, 340071, 340086, 325103, 292505,
    239631, 262636, 191183, 40026, 231119, 234574, 231614, 282429, 62646, 318133, 199638, 219187,
    142664, 191228]
private theorem eq12 : m6 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-4, -3, -3) (0, 1, 1) c12
  = m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [221768, 82044, 50674, 63105, 129940, 90911, 272, 134849, 75763, 37652, 287217, 63322, 30027,
    1020, 1223, 248911, 100876, 34827, 237877, 185489, 31542, 91001, 318239, 143388, 42843,
    146051, 53931, 63923, 54048, 155061, 23523, 10526, 65494, 25375, 15174, 262583, 266947,
    146002, 58493, 84352, 238243, 336685, 193878, 317180, 268941, 305617, 340098, 339948]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [88375, 90911, 222115, 272, 129940, 90929, 134849, 48248, 75763, 127280, 287217, 54946, 235956,
    63322, 91564, 75482, 257564, 111936, 444, 55866, 237877, 1594, 1223, 155061, 134197, 31542,
    192089, 87051, 166344, 42843, 146051, 127979, 234844, 164749, 144748, 10793, 10526, 31864,
    166068, 318239, 131958, 173809, 67701, 216047, 57458, 67916, 243893, 201716, 340121, 122611,
    106590, 84352, 51633, 336685, 95886, 317180, 305617, 340132, 340098, 8888, 20869]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [50672, 88375, 272, 129940, 103775, 90929, 134849, 131572, 100776, 75763, 119834, 127280, 86968,
    203531, 54946, 63322, 196709, 129924, 237877, 185190, 134197, 223613, 130384, 82250, 31542,
    192089, 87051, 318239, 42442, 146051, 34423, 83297, 127979, 234844, 76487, 10793, 10526,
    120764, 65494, 340144, 25375, 173809, 67701, 251688, 216047, 67916, 156291, 38084, 339795,
    263453, 84352, 238243, 51633, 77067, 12902, 336685, 305617, 239396]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [82044, 50674, 90911, 272, 37185, 257564, 287217, 248911, 54946, 127280, 80295, 75482, 35350,
    111936, 1223, 185190, 31542, 75811, 444, 127979, 41112, 100876, 55866, 131374, 155061, 23521,
    285102, 91001, 137702, 143388, 262583, 42843, 34423, 23100, 54048, 237115, 164749, 144748,
    10793, 10526, 152888, 31864, 154257, 166068, 266828, 197888, 146012, 58493, 243893, 122611,
    113901, 336685, 340164, 323361, 317180, 282630, 339948, 8888, 286649]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [38267, 0, 53, 54799, 9125, 63105, 35275, 170073, 40302, 52750, 103797, 246896, 129940, 203531,
    134121, 249178, 103775, 272, 100776, 131572, 109548, 50898, 63121, 119834, 50774, 63322,
    129924, 131585, 85844, 80461, 185079, 83292, 134849, 376, 222138, 113760, 22493, 9237, 55217,
    104123, 252535, 31072, 37652, 225687, 37315, 29865, 41024, 86968, 30995, 40995, 265745, 83459,
    113803, 34496, 10295, 109579, 55432, 38772, 80263, 33841, 226090, 91765, 164742, 258179,
    237877, 223613, 232505, 31100, 49660, 23685, 249211, 209124, 173096, 130384, 82250, 236301,
    120580, 28400, 23869, 55674, 30054, 226040, 80501, 166094, 147093, 271142, 103857, 184577,
    83297, 38912, 155470, 226162, 155283, 51016, 64172, 236614, 127698, 236094, 131806, 120939,
    83663, 166176, 78189, 147860, 14725, 339795, 263453, 93368, 159654, 117784, 27671, 89240,
    57635, 32173, 80783, 30140, 100859, 23245, 23345, 23248, 85898, 41611, 3382, 56333, 24394,
    120764, 287105, 67617, 28503, 238058, 120970, 183041, 190142, 15174, 58017, 94153, 226990,
    135170, 90160, 186224, 260771, 67744, 185773, 3752, 85660, 224094, 324463, 216047, 203344,
    29160, 43526, 119200, 132063, 14676, 152190, 106324, 110214, 84319, 165814, 173594, 36456,
    99006, 266764, 170910, 238243, 13912, 146051, 185795, 67429, 34040, 77067, 49963, 59153,
    264010, 340187, 254125, 273499, 209608, 340195, 29511, 254342, 59857, 262447, 336685, 30617,
    204713, 285896, 241844, 150130, 72221, 158004, 245094, 262227, 160275, 268941, 306745, 72847,
    217934, 130682, 61027, 333108, 306802, 292505, 239631, 61936]
private theorem eq17 : m6 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-4, -1, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [9061]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [88375, 80201, 257022, 90929, 50672, 54845, 75541, 52918, 52942, 27773, 242912, 202228, 196709,
    86778, 163378, 63257, 10059, 103941, 55464, 185172, 134197, 246949, 23268, 99672, 64422,
    302537, 33698, 181493, 260810, 83951, 75995, 85858, 202555, 23743, 10751, 11588, 173757,
    197917, 65811, 31892, 102910, 77471, 29133, 78327, 261488, 101784, 67916, 106604, 315168,
    93324, 114872, 43721, 12902, 340210, 225305, 340058, 223467, 150235, 47245]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [9061]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [9061]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [221768, 82044, 50674, 90911, 40260, 53, 257022, 27517, 63105, 9125, 52748, 75482, 37558, 37185,
    9202, 113774, 33534, 52942, 161544, 33837, 172812, 86778, 52918, 103430, 35350, 22652, 80263,
    28103, 252535, 75811, 53931, 27671, 75995, 30027, 9674, 9583, 236614, 63257, 275248, 91613,
    215058, 111867, 1223, 41186, 10295, 37315, 287221, 27716, 172712, 54048, 185172, 258179,
    242774, 23385, 51018, 237115, 76570, 155061, 232505, 183148, 100876, 103941, 184875, 1020,
    103446, 136215, 113803, 248911, 64361, 860, 136205, 41112, 38912, 130298, 251660, 197661,
    76069, 223553, 129965, 307454, 215524, 181507, 143388, 48441, 76761, 320518, 202555, 23893,
    10059, 120350, 28799, 156016, 1762, 147027, 92660, 181493, 237132, 66784, 34562, 4592, 13464,
    58493, 253057, 315172, 229973, 120529, 28377, 252663, 103915, 100830, 64172, 23685, 80811,
    23521, 99927, 185190, 207040, 190089, 176382, 92619, 100988, 185458, 166003, 166050, 154257,
    166094, 226351, 91001, 137702, 183041, 38989, 129992, 81288, 136708, 226855, 256289, 240385,
    163091, 266101, 14607, 262583, 197888, 284431, 191937, 84228, 146012, 93916, 243893, 110214,
    49989, 165739, 42675, 278040, 122611, 42843, 84319, 177143, 164690, 129469, 1191, 23268,
    237922, 159087, 64892, 12073, 265354, 30223, 92732, 173757, 144490, 231452, 102433, 315185,
    88472, 238077, 226779, 15193, 13195, 297707, 115107, 57289, 58773, 29133, 261915, 66829,
    242352, 51516, 267494, 101299, 106184, 67833, 183312, 119200, 130093, 58982, 68611, 202533,
    36090, 129663, 176631, 340225, 165789, 51589, 166479, 113901, 166525, 93324, 270173, 93368,
    78714, 114872, 98763, 238359, 244011, 329351, 331302, 340245, 69397, 331407, 279888, 159932,
    340270, 340286, 227281, 216437, 216451, 317516, 340303, 340312, 329970, 276629, 222810,
    227397, 340324, 171886, 305752, 340340, 95154, 59411, 339968, 270576, 284269, 95409, 59857,
    340360, 262447, 146400, 174503, 340164, 339915, 254488, 202882, 317180, 82978, 7865, 282437,
    316558, 282630, 335810, 201939, 284542, 339948, 281559, 292505, 252200, 73483, 187765, 297503,
    231119, 339016, 136541, 229697, 108902, 199811, 74841, 142664, 191228]
private theorem eq22 : m6 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-4, -3, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [54771, 22320, 40282, 22392, 127001, 129396, 27474, 163385, 75577, 40800, 34205, 23869, 257564,
    55003, 170047, 99541, 34882, 91516, 9775, 38490, 65932, 54845, 109579, 184577, 31292, 55702,
    38513, 102413, 77952, 285102, 100600, 34998, 176873, 333742, 37652, 136680, 23656, 1594,
    234843, 202449, 226040, 243465, 121025, 185521, 78189, 48698, 184916, 220133, 176812, 330895,
    147860, 289252, 78319, 195365, 263383, 191717, 14866, 14963, 105680, 253141, 329194, 115979,
    177986, 340380, 298443, 268941, 294388, 46578, 37505, 239631, 175065, 266596, 40205]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [38267, 35275, 29809, 170073, 127001, 27478, 163385, 75577, 119933, 257564, 40302, 23869,
    202228, 27773, 222138, 80295, 83292, 76237, 55432, 38490, 41622, 226725, 220102, 58933,
    263383, 246949, 225687, 1594, 56219, 1053, 152022, 51177, 85898, 64501, 109972, 28761, 31347,
    31504, 285102, 236094, 56333, 322018, 284856, 184916, 220133, 104748, 135170, 186189, 189109,
    3752, 87524, 159549, 191717, 14725, 266764, 59153, 162125, 143564, 164159, 124850, 204972,
    339988, 239631, 311369, 282429, 175065]
private theorem eq24 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [38267, 35275, 54771, 170073, 22392, 129940, 272, 75577, 119933, 23869, 40302, 27773, 83292,
    91516, 184577, 55432, 209124, 236672, 240278, 222138, 37652, 155210, 38490, 104383, 63923,
    30175, 55674, 120939, 225687, 1053, 51177, 85898, 64501, 226040, 34827, 10526, 236094, 56333,
    92750, 185521, 78189, 184916, 220133, 15174, 135170, 147860, 260771, 3752, 58933, 159549,
    14725, 266764, 253141, 59153, 340387, 193878, 164159, 268941, 294388, 236471, 339988, 239631,
    311369, 288540, 282429]
private theorem eq25 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [54771, 22320, 40282, 22392, 127001, 27478, 163385, 75577, 40800, 119950, 118886, 27773, 111826,
    55702, 257564, 55003, 35374, 241052, 22816, 428, 91516, 31292, 38490, 63976, 102413, 65932,
    54845, 159332, 56219, 76237, 285102, 41622, 226725, 226739, 176873, 290600, 200776, 109523,
    23656, 1594, 234843, 127449, 85898, 202449, 91930, 109972, 28761, 31347, 1696, 99719, 2290,
    215432, 35947, 48698, 184916, 176812, 215742, 66613, 330895, 283027, 89001, 34998, 186189,
    78319, 58933, 191717, 14725, 105680, 329194, 5057, 143564, 124850, 289896, 294388, 46578,
    37505, 52345, 141586, 175065]
private theorem eq26 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9061]
private theorem eq27 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [75391, 221768, 75420, 37185, 90911, 257022, 22392, 54845, 127066, 40800, 75577, 144, 30984,
    206192, 35497, 63247, 103430, 55003, 27954, 55063, 35350, 54349, 52942, 232527, 31058, 22652,
    161544, 28103, 53931, 76200, 75995, 231175, 185066, 338655, 38396, 35546, 50884, 232375,
    38352, 271081, 272448, 146700, 100253, 11072, 184875, 64316, 82165, 64361, 860, 252632, 10295,
    76663, 261703, 89373, 144009, 98493, 102413, 99927, 215113, 129965, 129968, 317423, 252453,
    76081, 48443, 1020, 260709, 197347, 23823, 54047, 100876, 64737, 164654, 247013, 120449,
    91008, 80811, 23289, 320514, 34851, 1252, 129459, 164721, 1191, 10424, 63938, 10167, 109704,
    54048, 76841, 41399, 10081, 76768, 55702, 164690, 1439, 80753, 136680, 136215, 170312, 38490,
    234843, 252663, 130298, 51135, 51142, 1246, 23893, 120447, 10019, 249220, 23656, 129557,
    215432, 249442, 87022, 23973, 120889, 236848, 25169, 226353, 173757, 165359, 297380, 48698,
    215524, 121459, 11305, 165564, 112048, 307532, 94157, 291007, 57289, 226410, 112455, 316772,
    58173, 35817, 114531, 32002, 128332, 198257, 339091, 122279, 145981, 171593, 270173, 35010,
    122676, 43694, 189172, 270359, 175841, 25089, 28800, 159054, 219733, 113840, 11152, 52828,
    219955, 251113, 93499, 266931, 104824, 92619, 272475, 88984, 315113, 318951, 265354, 102815,
    92660, 290936, 119088, 340412, 53273, 127716, 78059, 152888, 12204, 143177, 209157, 2390,
    155575, 226351, 146594, 81272, 261738, 30370, 28930, 241276, 103545, 51778, 56926, 91991,
    181653, 267437, 137724, 78161, 261643, 293852, 235693, 225106, 165410, 102914, 30254, 2725,
    197701, 121981, 104691, 114242, 129616, 221605, 185338, 340155, 28575, 263340, 307436, 104911,
    92886, 250488, 240375, 189045, 256289, 77508, 111672, 105215, 110019, 198217, 263287, 163091,
    66784, 66829, 136742, 34562, 32365, 99784, 313049, 243712, 14866, 105663, 50012, 200951,
    339795, 156434, 105680, 192071, 98763, 231242, 219726, 156016, 159360, 34541, 137661, 160620,
    248755, 155618, 336153, 171044, 93572, 65645, 155852, 117914, 188757, 130312, 185237, 262138,
    100600, 243421, 134188, 13029, 120994, 146468, 54618, 121025, 185521, 181495, 185319, 12443,
    147353, 136262, 189004, 121626, 240385, 105244, 78319, 13379, 128374, 190294, 203261, 14633,
    34576, 216190, 58388, 48614, 147651, 165739, 161783, 52860, 42675, 78454, 122442, 115331,
    253319, 68139, 130104, 114701, 161797, 153283, 166458, 34004, 36426, 122579, 265432, 176662,
    113903, 39075, 339810, 177143, 41961, 156474, 225188, 185458, 266705, 232428, 101588, 88472,
    38697, 132341, 195437, 92283, 248956, 14455, 267494, 266101, 220229, 121745, 29209, 170798,
    13672, 230115, 129681, 106445, 198031, 67085, 232935, 202709, 165789, 67140, 53237, 78604,
    123104, 203817, 165053, 123269, 160720, 15607, 340420, 249557, 192475, 159793, 340434, 110366,
    238393, 311929, 329194, 110423, 265810, 340452, 15709, 235166, 340471, 319318, 107044, 249618,
    285435, 253608, 207766, 36558, 94500, 198406, 274932, 242404, 159932, 115979, 94521, 279934,
    339176, 340487, 233172, 296755, 340508, 15966, 328782, 182097, 178296, 30582, 270414, 90671,
    214146, 300852, 16814, 270429, 204304, 198695, 221659, 332471, 241024, 198731, 227771, 225262,
    296648, 82793, 330537, 273337, 320815, 287711, 331037, 44557, 102294, 178494, 59193, 94959,
    157330, 79196, 70920, 291519, 140031, 317647, 238815, 330561, 338686, 338697, 340517, 256604,
    95124, 291603, 71003, 134387, 340532, 340340, 233532, 59411, 204423, 270491, 6042, 6063,
    196878]
private theorem eq28c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1, 1)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [44849, 309536, 309235, 302699, 59683, 123609, 95381, 149696, 291889, 45530, 71702, 254382,
    17804, 236932, 324962, 217426, 210498, 326101, 316484, 340553, 7110, 233789, 301073, 232224,
    174482, 259634, 45693, 340572, 124141, 283431, 95635, 320051, 309467, 303485, 288077, 286944,
    157889, 256682, 298443, 150151, 168238, 45909, 327349, 193905, 305500, 72313, 124315, 88003,
    328915, 280686, 222083, 315693, 202882, 228717, 258174, 162226, 124693, 245382, 245398,
    334520, 254669, 140906, 305820, 340588, 200533, 271891, 160279, 317180, 262502, 201877, 72716,
    187501, 196347, 336711, 179362, 72760, 214286, 124887, 310132, 212880, 96233, 7865, 18807,
    335329, 311248, 315752, 305548, 125054, 245609, 198981, 125112, 310952, 294388, 61123, 331074,
    283792, 339948, 218241, 313524, 340592, 286322, 335453, 332232, 322631, 335067, 297452,
    335920, 125832, 187765, 218336, 277648, 230445, 234392, 294974, 292683, 264771, 218721, 62188,
    300313, 318002, 62222, 107916, 79962, 237039, 318406, 213285, 246200, 340617, 180328, 274276,
    234416, 188094, 39995, 317245, 312559, 304745, 206549, 304758, 286541, 74250, 308408, 240732,
    74350, 339016, 20782, 188284, 328962, 180562, 288581, 200684, 108441, 136541, 80011, 321883,
    180816, 129188, 338012, 21615, 265029, 332646, 286648, 276092, 322740, 279027, 246626, 277864,
    252260, 47853, 98037, 142730, 202098, 325306, 322816, 188452, 113592, 169704, 286809, 109174,
    29742, 181173, 332325, 142801, 109264]
private theorem eq28c450 : m28c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1,
  1) c28c450 = m28 := by decide +kernel
private theorem eq28 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1, 1)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat := [9061]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-4, -1, 3) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [54771, 9100, 50674, 27424, 40260, 82044, 27497, 52748, 37558, 75460, 27474, 75482, 63176,
    127001, 33534, 113774, 80263, 214823, 119950, 229973, 118886, 100634, 248684, 52713, 22701,
    232505, 75732, 390, 163385, 33631, 242774, 252535, 75811, 63257, 164368, 22504, 242973,
    130258, 33837, 210832, 270125, 197628, 111826, 82153, 240172, 91398, 203553, 271102, 23012,
    76178, 1594, 251660, 10324, 82189, 183148, 91722, 185135, 64663, 257564, 169999, 41186, 55660,
    104333, 76570, 120350, 38513, 234859, 221450, 172812, 219616, 64172, 241052, 120366, 136205,
    103915, 175459, 202449, 237115, 10059, 28761, 89348, 258179, 176873, 258668, 93308, 77165,
    41112, 104952, 1223, 131772, 248911, 63976, 55866, 91930, 109972, 10650, 30363, 41477, 170721,
    226739, 226855, 40500, 115107, 78295, 290600, 32016, 210082, 101299, 81498, 31292, 36119,
    131669, 91661, 56238, 100830, 127449, 117866, 103941, 104469, 10040, 197661, 65080, 65630,
    161267, 119081, 146892, 173353, 285102, 11571, 251696, 215318, 209175, 317439, 137702, 65932,
    51469, 247126, 315185, 184916, 263352, 236776, 176812, 105953, 191875, 15219, 13195, 89001,
    34998, 155926, 200776, 51516, 143388, 226925, 333742, 148300, 226436, 185730, 4592, 113876,
    147993, 152093, 84373, 103446, 104445, 28377, 1448, 202555, 55810, 1276, 1494, 248719, 31347,
    176447, 271272, 2211, 154220, 236831, 42016, 176382, 65154, 303834, 12073, 185872, 65201,
    41551, 247094, 133642, 131734, 92732, 252426, 175650, 85605, 181507, 56583, 92271, 102928,
    147511, 330895, 184167, 131397, 112599, 114489, 153786, 98901, 29133, 237778, 261495, 256325,
    57353, 93784, 257893, 122611, 265776, 311091, 84319, 30287, 173965, 166553, 253370, 323394,
    123217, 288979, 216108, 240271, 148201, 238468, 338110, 329353, 331302, 156900, 69397, 340625,
    331407, 340270, 340286, 339250, 182136, 79002, 212282, 116790, 44500, 193110, 238759, 337736,
    70952, 241587, 233574, 213900, 238975, 204721, 339919, 45860, 309162, 317721, 340641, 60595,
    212922, 305525, 86211, 231871, 272048, 79804, 187684, 282719, 332761, 213180, 255109, 290765,
    296108, 103288, 62072, 340667, 329660, 340682, 197154, 296166, 297503, 339556, 326435, 189904,
    340702, 142664, 240048, 191228, 308568]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-4, -3, 1) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [29838, 53, 127013, 94, 170072, 50209, 214786, 75710, 23099, 158916, 9545, 143065, 172712,
    75621, 31272, 164451, 75942, 229954, 31155, 109760, 10639, 67724, 91357, 197576, 10863, 37585,
    226040, 243274, 94168, 240291, 14652, 173616, 63205, 82208, 101116, 111135, 64501, 55774, 882,
    101132, 226530, 271142, 181681, 226784, 122894, 153188, 289252, 3676, 282496, 308871, 156394,
    294891, 340708, 241722, 208172, 340727, 337175, 248294, 141586, 199237, 117243]
private theorem eq31 : m30 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -5, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [27517, 80222, 9125, 127013, 34190, 53, 98407, 86778, 33556, 143065, 172712, 83093, 275248,
    56219, 23385, 35529, 153117, 200882, 76761, 91908, 137295, 109760, 78113, 283027, 81380,
    93324, 120631, 76237, 23130, 882, 120480, 99719, 155638, 11504, 176457, 166003, 243274,
    166094, 145866, 166734, 144490, 65901, 57885, 101050, 215742, 57986, 297707, 289252, 235009,
    186202, 145950, 189143, 14607, 309725, 13932, 156663, 102275, 5057, 5089, 43988, 339376,
    154755, 59432, 124850, 303554, 281559, 141586, 199237, 107817]
private theorem eq32 : m30 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -7, 1) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [29838, 27517, 22296, 9125, 127013, 53, 34190, 94, 170072, 98407, 34882, 214786, 33556, 31272,
    164451, 86778, 172712, 34205, 91701, 10639, 275248, 137295, 171605, 93324, 35529, 153117,
    200882, 76761, 1540, 64501, 23130, 11016, 176457, 243268, 65901, 81380, 235009, 14607, 240291,
    43988, 124275, 193926, 268941, 303554]
private theorem eq33 : m30 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -5, 1) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [52522, 27517, 80222, 127013, 53, 75710, 143065, 31155, 91357, 104181, 91483, 91701, 75621,
    209092, 63205, 83093, 231403, 56219, 109760, 67724, 1106, 23385, 80790, 111135, 226040,
    137295, 78113, 136605, 13441, 240291, 82208, 275248, 76761, 10863, 91908, 55774, 882, 64249,
    101132, 99719, 155638, 11504, 325873, 57704, 144490, 226530, 11733, 38680, 24075, 215742,
    181681, 297707, 200942, 186202, 145950, 189143, 3676, 105395, 2823, 308871, 94460, 5089,
    43988, 340742, 339376, 59432, 45167, 193879, 199237, 117243, 36959]
private theorem eq34 : m30 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -7, 3) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [54771, 22296, 29838, 50674, 102362, 214786, 94, 75460, 40870, 63176, 170072, 83131, 214823,
    388, 229973, 34882, 27754, 9545, 9283, 119822, 158916, 33827, 31083, 129382, 248684, 113774,
    232505, 75811, 23099, 242973, 185095, 144239, 155210, 38305, 214423, 111064, 75942, 170047,
    296416, 197576, 31272, 136181, 76178, 200146, 63257, 77165, 143118, 76633, 251660, 275748,
    164451, 76570, 265271, 10324, 224304, 175459, 10058, 11016, 63205, 130258, 172812, 136968,
    64501, 31393, 103446, 219588, 219925, 37585, 226040, 262529, 172746, 160914, 104445, 80783,
    219700, 76045, 1458, 28749, 65080, 147050, 65756, 11571, 153174, 15219, 305294, 276220, 78295,
    210082, 226925, 78350, 240291, 143238, 186286, 265776, 165836, 263453, 84373, 93336, 42961,
    122786, 92474, 51690, 89335, 111135, 1268, 76651, 41416, 85583, 92040, 171027, 82514, 272824,
    173353, 165278, 243268, 251696, 1990, 175650, 120703, 90095, 221819, 87197, 112398, 316757,
    122055, 135170, 112599, 34998, 132393, 286906, 290600, 32336, 147596, 122226, 112471, 275300,
    276416, 13850, 51625, 30287, 287345, 25842, 138785, 253141, 294891, 211421, 28387, 55810,
    103941, 213742, 176447, 159386, 137978, 197284, 99983, 92639, 65217, 185489, 41448, 297622,
    155543, 317439, 173206, 195296, 258727, 323045, 221581, 57885, 64964, 135102, 38831, 185589,
    105058, 127822, 252725, 220133, 111171, 80973, 15174, 184167, 102456, 226800, 13195, 122894,
    112587, 98870, 98901, 289252, 307548, 122172, 29133, 237778, 15355, 4457, 248991, 256325,
    311091, 89050, 12824, 257386, 42980, 138776, 77049, 165878, 166621, 340762, 139014, 340708,
    159770, 340775, 78844, 203982, 331302, 249597, 340791, 262603, 15732, 331407, 15791, 186390,
    204010, 285449, 328759, 340286, 340815, 207811, 113926, 209797, 233211, 237774, 339272,
    100474, 208172, 193110, 36627, 175963, 333910, 238759, 16904, 228040, 157384, 212432, 204516,
    331573, 204721, 176021, 339915, 337175, 182524, 315718, 340828, 158332, 248294, 325435, 96525,
    245708, 236665, 150884, 158669, 272002, 79804, 255017, 332772, 141667, 278959, 239631, 188182,
    338997, 262890, 108199, 181051, 205929, 21837, 293559, 111821]
private theorem eq35 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-4, -1, 1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [38266, 102197, 88377, 82044, 27442, 22362, 50209, 109555, 34190, 119950, 55082, 207006, 127053,
    22701, 27824, 155101, 137224, 120464, 33538, 82208, 55465, 75710, 215, 9422, 100338, 82153,
    75727, 118888, 242683, 120246, 81044, 91846, 188699, 246987, 10650, 173511, 242363, 120725,
    321727, 24279, 56238, 30140, 111957, 63980, 84074, 243017, 83341, 242220, 23145, 112110,
    289146, 252426, 226530, 226373, 316220, 78189, 105923, 201657, 200776, 67724, 185730, 98988,
    122611, 190343, 161025, 72588, 279187, 97069, 35482, 277908, 181158]
private theorem eq36 : m35 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -1, 3) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [27517, 27497, 37558, 52748, 27442, 82044, 33556, 75482, 9100, 34190, 75547, 119950, 272,
    129396, 86778, 27474, 163385, 252535, 33631, 22701, 100634, 131056, 34205, 240172, 1594,
    229954, 120366, 63105, 91398, 82153, 22504, 271102, 104333, 176873, 258668, 242774, 234859,
    169958, 35529, 136205, 1540, 77184, 63976, 28074, 231717, 137295, 10650, 92750, 317106,
    181681, 143388, 226436, 185730, 240442, 42928, 221450, 184577, 91661, 28377, 32169, 30140,
    100830, 1448, 117866, 176457, 12233, 252426, 241664, 137702, 163242, 85605, 247126, 127794,
    184916, 263352, 24556, 147511, 81380, 235009, 145899, 232836, 84319, 173594, 123157, 111367,
    14963, 278859, 68817, 93382, 226715, 338110, 285384, 233094, 69397, 340625, 192605, 116079,
    193926, 339935, 158004, 340641, 308101, 292505, 297503, 40201, 339657, 142664, 229852]
private theorem eq37 : m35 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -3, 1) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [38266, 88377, 27442, 22362, 33556, 9100, 75547, 272, 34190, 109555, 33631, 22701, 215, 22504,
    246896, 120464, 34205, 129396, 242683, 55674, 63105, 169958, 112110, 234859, 10654, 82153,
    91846, 231717, 246985, 221450, 83341, 242220, 258179, 173434, 92824, 42928, 184577, 127541,
    56121, 24279, 77184, 117866, 232144, 23145, 232773, 289146, 252426, 220062, 13045, 65465,
    85605, 76987, 11888, 127794, 235009, 105301, 260771, 240402, 78383, 308871, 29276, 173594,
    123157, 156651, 270322, 278859, 215940, 68817, 340836, 302707, 248008, 158004, 254593, 196476,
    340861, 296184, 339568, 40205, 339657, 109132, 98127]
private theorem eq38 : m35 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -1, 1) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [102197, 27497, 82044, 22362, 40260, 52748, 37558, 50209, 9100, 27474, 22712, 127001, 22701,
    119950, 75710, 33631, 33538, 100634, 52713, 37841, 82208, 91357, 75727, 31102, 240172, 229954,
    131056, 1594, 91722, 109760, 197628, 153565, 169958, 91398, 82153, 22504, 270125, 155101,
    271102, 242774, 210832, 120246, 136205, 258668, 221450, 163385, 118888, 56238, 237115, 89706,
    23145, 119081, 30363, 67724, 185730, 147993, 173616, 190343, 127541, 91661, 100830, 10863,
    63980, 117866, 188699, 1523, 185135, 10650, 89585, 65630, 154220, 302179, 165282, 100580,
    65761, 252426, 198152, 226530, 170721, 85605, 247126, 101050, 263352, 317107, 153188, 235079,
    200776, 3676, 14652, 257893, 282496, 122611, 69397, 186344, 278487, 116790, 340876, 60595,
    340881, 332761, 97069, 297503]
private theorem eq39 : m35 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -3, 3) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [52522, 80222, 50674, 27424, 53, 40260, 82044, 27497, 52748, 27474, 127013, 40823, 33534,
    164230, 100608, 119950, 127001, 50209, 75710, 91387, 91357, 145406, 111884, 9373, 214865,
    75621, 232505, 242774, 23099, 63205, 82208, 75811, 22712, 163385, 89226, 158916, 51098,
    270125, 170089, 63257, 37240, 169999, 63452, 197628, 31272, 257564, 143065, 251660, 221450,
    229954, 31155, 184804, 11100, 113752, 209092, 231403, 33837, 31102, 153565, 229981, 120246,
    28377, 1594, 172812, 175459, 55677, 185135, 35710, 63964, 241189, 127451, 237115, 31449,
    76285, 91722, 243049, 241052, 163427, 41330, 120350, 109760, 131669, 91661, 41112, 103915,
    63976, 188699, 28761, 882, 263226, 173177, 38513, 285102, 30363, 219616, 41235, 28749, 104469,
    248719, 89706, 226040, 161267, 51742, 12073, 103834, 78113, 24075, 222299, 115107, 276220,
    153188, 132393, 113876, 76761, 136205, 28735, 51670, 104952, 111135, 91908, 64501, 55774,
    55866, 10040, 111076, 101132, 114178, 119081, 11726, 151985, 220064, 191860, 85605, 184916,
    258549, 285188, 105953, 340905, 319140, 122912, 58095, 176530, 58122, 290600, 145950, 94168,
    110078, 210082, 138546, 67724, 240291, 14652, 4592, 287325, 253420, 25803, 31292, 36117,
    51690, 56121, 56238, 100830, 63789, 64480, 131772, 248911, 10863, 1276, 55660, 202449, 91930,
    231384, 65080, 184636, 154237, 236831, 100285, 65154, 215279, 173353, 185872, 242008, 65761,
    185254, 127633, 155543, 65364, 175650, 56355, 164956, 226530, 137702, 30105, 41477, 11733,
    24428, 137506, 87050, 247426, 39292, 232028, 235767, 101050, 136938, 111171, 215742, 181681,
    226784, 122894, 130068, 118179, 89001, 93686, 297706, 200776, 138139, 261495, 247225, 189143,
    3676, 148300, 185730, 256325, 105395, 257895, 301669, 128496, 290659, 25737, 289280, 13629,
    159269, 112852, 249404, 78517, 293990, 68199, 308871, 67205, 323620, 173616, 165056, 67346,
    42961, 294891, 276517, 159726, 115727, 340918, 227111, 331302, 69375, 94460, 331407, 328759,
    139301, 236027, 161359, 207795, 5089, 44001, 208109, 175944, 100493, 113956, 227755, 178388,
    212282, 333893, 36627, 340943, 233574, 59432, 99293, 45167, 178952, 340957, 273708, 309162,
    198823, 103697, 295836, 18700, 96136, 140996, 152845, 204855, 60595, 212923, 245708, 340881,
    300160, 296108, 199237, 329660, 260241, 197154, 296166, 117243, 36959, 297503, 180455, 326435,
    197518, 313199, 232367, 151717, 237249, 194922]
private theorem eq40 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-4, -3, 3) (0, 1, 1) c40
  = m40 := by decide +kernel
private noncomputable def c41 : List Nat := [9061]
private theorem eq41 : m40 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -5, 7) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [30931, 9100, 37558, 75482, 80263, 52713, 390, 33631, 91483, 183148, 119, 130258, 82193, 252535,
    152979, 75732, 1223, 64172, 104333, 11571, 77476, 131131, 109972, 197661, 10324, 49918, 13195,
    226855, 143326, 13441, 103446, 104445, 53993, 1448, 1080, 23268, 64249, 120366, 258179, 99719,
    65630, 155638, 11504, 42016, 77283, 306107, 144490, 163488, 170721, 48670, 181507, 33949,
    236776, 147511, 237778, 78295, 32016, 147993, 171413, 39564, 166393, 93308, 69397, 43988,
    16856, 179332, 86211, 231871, 326928, 126429, 108900]
private theorem eq42 : m40 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -7, 5) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [54771, 246881, 9100, 102197, 80263, 113774, 390, 22362, 214786, 94, 33631, 37558, 52713,
    170072, 130258, 155101, 33538, 82193, 300121, 9155, 248684, 104333, 22997, 31083, 22701,
    131131, 77476, 13195, 226855, 75727, 104445, 1223, 37585, 10324, 65630, 11571, 306107, 120703,
    198152, 243465, 163488, 170721, 173511, 305008, 147562, 237778, 78295, 147993, 311091, 93308,
    190343, 340708, 241722, 296151, 74196]
private theorem eq43 : m40 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -5, 5) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [9061]
private theorem eq44 : m40 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-8, -7, 7) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R03.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (1,2,4) (-4,3,3) (0,1,1) R03.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (1,2,4) (-4,1,1) (0,1,1) R03.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (1,2,4) (-4,3,1) (0,1,1) R03.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (1,2,4) (-4,1,3) (0,1,1) R03.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done1 : Certified 19 29 dirs19 dirs29 (1,2,4) (-2,1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-1,-1) (0,1,1) R03.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-3,-3) (0,1,1) R03.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-1,-3) (0,1,1) R03.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-3,-1) (0,1,1) R03.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (1,2,4) (-4,-1,-1) (0,1,1) R03.union m6 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-5,-5) (0,1,1) R03.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-7,-7) (0,1,1) R03.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-5,-7) (0,1,1) R03.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-7,-5) (0,1,1) R03.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (1,2,4) (-4,-3,-3) (0,1,1) R03.union m6 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-1,-5) (0,1,1) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-3,-7) (0,1,1) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-1,-7) (0,1,1) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-3,-5) (0,1,1) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (1,2,4) (-4,-1,-3) (0,1,1) R03.union m6 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-5,-1) (0,1,1) R03.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-7,-3) (0,1,1) R03.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-5,-3) (0,1,1) R03.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-7,-1) (0,1,1) R03.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 29 dirs19 dirs29 (1,2,4) (-4,-3,-1) (0,1,1) R03.union m6 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 19 29 dirs19 dirs29 (1,2,4) (-2,-1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done27 : Certified 19 29 dirs19 dirs29 (1,2,4) (-2,1,-1) (0,1,1) R03.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done29 : Certified 19 29 dirs19 dirs29 (1,2,4) (-4,-1,3) (0,1,1) R03.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done31 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-5,3) (0,1,1) R03.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-7,1) (0,1,1) R03.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-5,1) (0,1,1) R03.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-7,3) (0,1,1) R03.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done30 : Certified 19 29 dirs19 dirs29 (1,2,4) (-4,-3,1) (0,1,1) R03.union m28 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-1,3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-3,1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-1,1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-3,3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done35 : Certified 19 29 dirs19 dirs29 (1,2,4) (-4,-1,1) (0,1,1) R03.union m28 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-5,7) (0,1,1) R03.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-7,5) (0,1,1) R03.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-5,5) (0,1,1) R03.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (1,2,4) (-8,-7,7) (0,1,1) R03.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done40 : Certified 19 29 dirs19 dirs29 (1,2,4) (-4,-3,3) (0,1,1) R03.union m28 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done28 : Certified 19 29 dirs19 dirs29 (1,2,4) (-2,-1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done35 done40
private theorem done0 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,0,0) (0,1,1) R03.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done28

theorem complete : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,0,0) (0,1,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo6.R03.NegX
