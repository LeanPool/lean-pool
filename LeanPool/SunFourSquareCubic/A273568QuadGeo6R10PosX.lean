/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R10Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R10.PosX
/-- Packed bitset 0 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask0 : Nat := sunMask% [
  "f4f9c0ffafe2ffc1aff08f88ff8ffff08f80fc89f9ffffffff8580f1b1aff881f0f08180ff91fff2a3f2f0",
  "83aff08980f48181ff8190fa8fcff98fe4f6fba2fffffff2818f108f889fd1ffffffff8889894fc5e40f81",
  "8889b9af8081f0119399g12/0481e0f889f804c1811f8998ffffffefe7feg243/9a844fff5ffffff80ffa8",
  "ffa1ff008fbf8c8baf4fc7ec0fa5af89b9af4fc7f40883b08ff1fff3a3a2f0c1b0a0b1a0f481a1ffffff42",
  "83ffc989acg121/ef9a8fffffffb9999fe8ff8ff99fffa8fa8fa898bffcdecff898ffbbdaffa89f8fa8b8c",
  "ffcffcfaabaaff89a8ff8988fe8989fff999fbc9cfff89acf5fff1858ff9838ff1059ff96f8fff898ffbab",
  "affbcfcfff1faff18dbfff018ff1119ff10faff5fbbffb158ff1af8ff105aff1ffffff139fff898ff5ffff",
  "80c88f88f6cdc4408f894f81ffffffffd8f9c94fc5e6cf898845b9aff2a3f24081904f81f4f2afa24c81a0",
  "e081f044a1c15f8d904281cfc981a4f6f9d0f28fc4a281c0339fd93f91ff628fc0aa8df9efc5ec2f81cf2f",
  "b1ef22f1f0aa89cf6fc5f4f2a3e22381e8a2a9c02681cfffffff2281cfaf85e4ffff800fffc08f8f800f8f",
  "890f8fff4fcfc48f8f89cfdfec0f9f901fbfaf0f8ff08fff88ff8ffcffffff0fcfafef8f801f8f812f8ff0",
  "8f8fcfff8fa4fffb8000afafa2f3a200af8f2fafff64efcf88a9c94fefe40fb1801ff1bf10a1f0f4e5cf0f",
  "a1f4f2afa200e5a0afa180f4e1818ff99802a9cf9fb1b5f4f9af159ff1c6c5c4f4cfcc5fd5ff168f908f89",
  "89cfcde40f81800ff1ff0485f0ffffff0f81f4ffffff15d1b1e481800481918ff9900683dfaff7a6f6ffaa",
  "ffffffe6afaa73bfbb6fa7ff62afaaeaafabefefee7fb7bf63b7af66e7fef2e7aaefa7feg13/2a7aa6eafb",
  "f6fa7ba62a7effbb7aeg121/cf9cc3cafc496a98516af8cdfedfff4afaf9ca98d5fedef1ff9843fb9af14a",
  "9f415af869fabf4f6fbb614a9a4bca98cf4a9f51fad9416e9cf9da9a4fffdf5cfcfc5ffffffffcfcdcfc5f",
  "fefefe7efefefdfc5efcfc5cfffffffdff5f5cfc5c5cfc5f5ffe7e7cfc5e5efc5c7cff5c5cfcdddcfc7cfc",
  "fcfe5fefba2008f81838988028f881f99ff008f8088a9896fffe60fa98045fdeffffffff599910f99f4f2a",
  "ba20089a0b0a9801d99950fffbf0289cffffffff6fbbf2f9f9faf959f64dfdf6fd1ffa89f9fbabbbfefddf",
  "faf999f31b1bfa091fff0919f3fd3fff2b3bf20f1bfa8999f249b9f2f919f22f1dfa991bffcf99fc88fdf9",
  "b999f8c9f9f9f99ff888f9ffeefffcfcfffffabbg13/888b9fff8ffffaabbf9ff9bfa8a99f8c899fffffff",
  "caf9df898dfff4f9ff808fa88a81f8888ff88f81ffa2afaa8f89b9cfcdeccff1f891b1aff081f88fefa8bf",
  "b3fff2a3aa8081a8e083a88481a99fc1bf9393ff9f81acf7f99f539ff1f3b3bb1b9f993ff3ff9b9f999b99",
  "9b5fd5f51f91d137b7bf1b91f11399911fdff5g13/7d5d71793993fb3b3139bdf9b91bdf4f9a0288f82b28",
  "18060ff89af81ff208fc0aa8b896fc7e42ff1882fb1af208ff020f1822f8ff4fbb3b32081a0a08180adc9a",
  "93f8398bb89cfa9f1a4f5f980008fb08fa18000ff88afebff018f8588898dffffff9fc98865fdef44c5f41",
  "081800f83f4f2bba2ffffffb191912fa3a3ffffff2f89cf89f3a4fdf9c1ffffffefe3e2199fd9ff81ff08a",
  "fd88989f94fd5f40ff1c019b1ff0891f0f8f3c00f81fffaf3e20881f1a889da4ca1c1ffffff1b8fcfc983f",
  "5f6fdcf66cfcfdfd5g10/c7fff6efdfcecdffffffffdfc5cf47f5ef46c5ff46c5ef5fd5fff7f7ff77f7ffe",
  "6c5cf4ef5cf4fc5df46f5cfcfc5eff6f98400af8c82818400cf8c0ff1ff00af848889adffffff0f81af25b",
  "1af8889fc008f842fa3fffaabae5191b5f081850481850f819493d1df998bacg13/3a7aff1af88ffag10/9",
  "e989ffe5e4ffe180f1f5aff1a1f0f5e5cfffa1f4fff7f6f3f3b3f3a3a2ffefe7ffa3b4f3a1ffffa1a4g121",
  "/cfdfc0fdfb4c2859400ff9f0f85ff0f8f94ccddddffc5ff0f8f9401f5bff2a7f60f8f940f85f4f2a7b645",
  "f5b4a2fd940485950f85946285df8987b4"]

/-- Packed bitset 1 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask1 : Nat := sunMask% [
  "f4f980ffafa2ff818ff08f88ff8ffff08f80f889f9ffffffff8180f1b1aff081f0f08180ff81fff2a3f2f0",
  "81aff08180f48181ff8190f28fcff98fa4f6fba2fffffff2818f008f881f91ffffffff8889894fc5e40f81",
  "8089b9af0081f0119191g12/0081a0f889f80481810f8190ffffffefe7f6g243/9a044ffe4ffffff00ffa8",
  "ff81ff008faf8889af4fc5e40f81af89b9af4fc5f40081a00ff1fff2a3a2f081a0a081a0f481a1ffffff02",
  "81ef8989acg121/ef988fffffffb9999fa8ff8ff99fffa8f88fa8989ffcdecff898ffbb9affa89f8fa8988",
  "ff8ffcfaabaaff89a8ff8988fe8989fff999fa89cffb89acf5fff1018ff1838ff1018ff90f8fff898ff9ab",
  "affbcfcfff0f8ff189bfff018ff1119ff10f8ff5fbaffb018ff1af8ff1058ff1ffffff038fff898ff5ffff",
  "80c88f88f6c5c4408f884f81ffffffffc8f9894fc5e4cf898841b1aff2a3f24081804f81f4f2afa24081a0",
  "e081f04481814f81904281cfc981a4f6f9c0f28fc0a281c0339fd93f91ff228fc0aa89f96fc5e42f81cf2f",
  "b1ef22f1f0aa89cf6fc5f4f2a3e22281e0a281c02681cfffffff2281cfab81e4ffff800fff808f8f800f8f",
  "880f8fff4fcfc48f8f89cfcfec0f8f800fbfaf0f8ff08fff88ff8ffcffffff0f8fafaf8f800f8f810f8ff0",
  "0f8fcfff8fa4fff98000af8fa2f3a200af8f0fafff44efcf88a9894fefe40fa1801fb1bf00a1f0f4e5cf0f",
  "a1f4f2afa200a1a0afa180f4a1818ff99802a1cf9fb1b5f4f98f159ff1c6c5c4f4cfcc5fd5ff048f808f89",
  "894fc5e40f81800fb1ff0481f0ffffff0f81f4ffffff1591b1a481800481810ff1900681cfaff3a6f6ffaa",
  "ffffffe2afaa73bfbb6fa7ff62afaaeaafabefefee7fb7bf63b7af66e7fef2a7aa6fa7feg12/e2a7aa66af",
  "af6fa7ba62a7efeba7aeg121/cf98c14af8496a98414af8c5fedfff4af8f9ca98d5fedef1ff9841fb9af14",
  "a9f414af841fa9f4f6fba614a9a4bca98cf4a9f51fa99416a9cf9da9a4fffdf5cfcfc5ffffffffcfcdcfc5",
  "ffefefe7efefefcfc5efcfc5cfffffffcff5f5cfc5c5cfc5f5ffe7e7cfc5e5efc5c5cff5c5cfcdddcfc5cf",
  "cfcfe5f6fba2008f80828980008f881f99ff008f808889896fefe60f898045fdeffffffff199910f89f4f2",
  "aba20089a0a089801599910fff9f0289cffffffff6fbbf2f9f9faf919f64dfdf2f91ffa89f9faabbbfefdd",
  "ffaf999f21b1bf2091fff0919f2f91fff2b3bf20f1bfa8999f24919f2f919f22f1dfa991bffcf99f888f9f",
  "9b999f888f9f9f99ff888f9feeefffcfcdffffabbg13/88899fff8ffffaabbf8ff9bfa8899f8c899ffffff",
  "f8af9df8989fff4f9ff808fa88281f8808ff88f81ffa2afaa8f89a9cfcdec8ff1f881b1aff081f88f8fa8b",
  "fb3fff2a3aa8081a8a081a88481a98f81bf9391ff8f81acf7f99f139ff1b3b3b3139f991ff1ff9b9f999b9",
  "9995fd5f51f919133b3bf1391f11391911f9ff5g13/7d5d51791913fb3b31391df9b91b5f4f980208f80a2",
  "818020ff882f81ff208f80a889896fc5e42ff1802fb1af208ff020f1802f8ff4f3b3b32081a0a08180ac89",
  "892f8190aa89cfa9f1a4f4f980008f808f818000ff88afabff008f80888989ffffff8f898845f5ef44c5f4",
  "0081800f81f4f2a3a2ffffffb191912fa3a3ffffff0f81cf89f1a4fcf9c0ffffffafa3e2199fd9ff81ff08",
  "8fc08889f94fc5e40ff1c009b1ff0881f0f8f1c00f81fffaf3e20881e0a889c80c81c1ffffff0a8fcf8981",
  "e4f6fdcf46cfcfd7d5dfffffffffc5fff6cfcfcecdffffffff4fc5cf47f5ef46c5ff46c5cf5fd5fff7f7ff",
  "77f7ffe6c5cf46f5cf4fc5df46f5cfcfc5eff4f984008f84828184008f8c0ff1ff008f8488898dffffff0f",
  "818f01b1af8889fc008f842fa3fffaabae1191b5f081840481850f81941391df8989acg13/3a3aff1af88f",
  "fag10/9a989ffe5e4ffa180f1b1aff1a1f0f5e5cfffa1f4f7f7f6f3f3b3f3a3a2f7e7e7ffa190f3a1ffffa",
  "1a4g121/cfdfc0f8f9482859400ff9c0f85ff0f8f94cccdddffc5ff0f8f9401b5bff2a7f60f8f940f85f4f",
  "2a7b600f5b4a0f5940485950f85940285df8985b4"]

/-- Packed bitset 2 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask2 : Nat := sunMask% [
  "f7fff7fffffffffbg15/bfff3fffbg13/bfffffffbbbg21/bbfffffbg12/bfbfbbg10/7fbf3g12/33bffbg",
  "12/bfbg11/bfffbbbfffb3bbff3fbbfbg32/bffbg257/9dg11/bg11/7fffff9f9bffffffff9fbfffbfbfff",
  "fffffd1f9ff1g14/d9f1bfbffdg12/7fbg132/bfbfffffffb9bfdfffffbffdffffffff9ff9bg10/bffffbb",
  "g29/9ff9ff9ffdg15/bfffffffff7fff5f7ffffd3bff7b7bfffffffffd9ffffbfbg15/dfffffbf9ffdg23/",
  "dbf9g15/bbbg15/ddfffff7dffff7g28/df9fff55fffff3bfffdfdg16/ddg22/bbg10/7fff3f3fff7f3fff",
  "f37fffbffffff73fffbg12/bfffff3fffff77ffffbg22/bg18/bbg22/df9ff5ffbfffdfdfffffffffdfbff",
  "fffffffdf9ff5ffffffdffffddffffdg14/dfffffdffdffffffffbfffffbg12/bfdfffffffbfbfffbbg18/",
  "9g10/bg10/bf9g23/dg17/bfbfbbg134/bfffffff7ffff73g10/77fffbg20/bg14/bg20/bg16/bbg132/9f",
  "dfffff5f7bffff7bg10/5ffffdfb9g14/7fffff7fbbffdfbff7g30/7fbff7g15/df5g29/7g12/dfdffffff",
  "fffdfffffffdffdg14/ddf7g115/7g37/bffbfdfffff9dff77ffff7fdffffbffffffbbffffffffbf9fff31",
  "bg11/ddg15/1f9g14/7fffffbbfbg11/bfff9g10/bg11/dg59/bdbg16/bg11/7ffff95fffd9f9fffffbfff",
  "dfdg26/dd5ffffff9fffdffffdg20/9ffdg12/b7bg130/7fdfffbdffff399fff3ffffffdg11/9g23/dg29/",
  "9g16/bbbg131/9f9g12/bbbffbfffffff9fff9ffb9g13/bbbffffbfbdfdg25/dbg15/bbg131/7f9ffbbfff",
  "fb3ddff77g10/73ffffffddffffffffbf9fff77bffffb99ffbf9g16/399ffff9g15/bffbg21/3bffff7g33",
  "/dg50/bffff3bg141/df9ff53fffffdfdffffffff7dfddg14/1g34/5g14/bfff7g11/"]

/-- Packed bitset 3 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask3 : Nat := sunMask% [
  "fffff7g25/bg21/bffffffffbg44/bfbbg10/7fff3g13/3bffbg14/bg11/bfffbbbfffb3bfffbfbffbg35/",
  "bg257/dg30/dg28/dg23/7g18/7g144/b9bfdfffffbffdffffffffdff9bg15/bbg29/dfffff9g28/7fff5f",
  "fffffd3bff7bfbg17/bg15/dfffffbfbffdg23/dbf9g15/bbbg22/7dffff7g30/bfffd5fffff3bfffffdg1",
  "6/ddg34/7fff3fffffff3ffff37fffbffffff73g16/bfffffbfffff77ffffbg41/bbg22/df9ff5ffffffdf",
  "dg26/7g11/dfffffdg51/bg15/bg19/9g21/bfbg181/bg50/bg14/bg20/bg17/bg132/9fdffffffffbffff",
  "fbg10/dffffffb9g22/bbffffbg38/7g15/df5g29/7g24/dg10/dg14/dg156/bffbfffffffdffff7ffffff",
  "dffffbg18/bffff5g29/dg22/bbg13/bg14/bg73/bg16/bg11/7ffffbfffff9f9fffffffffdfdg27/d5g36",
  "/9g16/7bg130/7g11/39bfff3ffffffdg65/dg16/bbg132/9f9g12/bbfffbfffffff9fffdffb9g13/bbfff",
  "ffbg30/dbg15/bbg131/7g10/b3dfff77g10/73ffffffddffffffffbfbffff7bg11/9g16/7dfffff9g15/b",
  "g25/bffff7g89/7g142/df9ff5bfffffdfdffffffff7dffdg14/bg34/dg30/"]

/-- Packed bitset 4 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask4 : Nat := sunMask% [
  "fffff7fffffffffbg23/bg13/bffffffffbg29/bg12/bfbffbg374/9g12/bg11/7fffff9ffbffffffffbg4",
  "1/bg152/bfbffffffff9bfdffffffffdffffffff9ff9bg10/bg41/9g32/5ffffffdfbff7bfbg15/bfbg15/",
  "dfffffbf9g27/bf9g17/bg23/dg35/bfffdfffffffbfffdfdg41/bg14/3g12/3g16/bg12/bfffff3fffff7",
  "fffffbg65/df9ff5ffffffdfdg23/bff7g12/dffffdg20/dg17/bg12/bfdfffffffffbffffbg18/9g23/bg",
  "46/bg164/bg20/bg14/bg20/bg17/bg132/9fdffffffffbfffffbg15/dfb9g20/7fffffdfbff7g35/7g15/",
  "df5g29/7g24/dg185/bfffffff9fff7fffffffdg21/bfbfff7g83/bg71/bfbg39/9f9g39/dfffffff9fffd",
  "ffffdg20/9g17/bg143/99g10/dg11/9g23/dg29/9g17/bg132/9g14/bfbg14/9ffb9g13/bbg37/bg281/b",
  "g95/bg141/df9ff53g16/7dffdg14/3g65/"]

/-- Packed bitset 5 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask5 : Nat := sunMask% [
  "fffff7g29/7g449/9g12/bg11/7fffffdffbffffffffbfbg14/dg23/7bfbg17/bg142/b9bfdfffffbffdff",
  "ffffff9ff9bg15/bbg29/dfffff9g18/bfffffffff7fff5f7ffffd3fff7bg35/dfffffbfdffdg23/dbfdg1",
  "6/bg23/7dffff7g30/bfff55fffff3bfffdfdg52/7fff3f7fffff3ffff37fffbffffff73fffbg12/bfffff",
  "3fffff7fffffbg42/bg22/dfbff5ffffffdg25/bff7g11/ddffffdg51/bfdg13/bbg18/9g10/bg10/bf9g1",
  "89/7fffffbg11/7fffbg20/bg14/bg20/bg16/bbg132/9fdfffff7ffbffff7bg10/7ffffdfb9g20/7fbbff",
  "ffbg38/7g15/df5g29/7g32/dg17/ddf7g153/bffbfffffff9dfff7ffffffdffffbg18/bfffb9bg11/ddg1",
  "5/7fdg21/bfbg26/bg73/bg16/bg11/7g10/9f9fffffffffdfdg27/d7ffffff9g29/9g16/7bg130/7fdfff",
  "ffffff399fff3ffffffdg11/9g23/dg29/dg16/bbbg131/9g14/bbbffbfffffffbfff9ffb9g13/bbbffffb",
  "fbdfdg26/bg16/bg131/7fbffffffffbbddff77g10/73ffffffddffffffffbfbfff7fbffffb99ffbf9g16/",
  "7dfffffbg18/bg21/3bffff7g89/7g144/9ff53g16/7g18/1g34/5g30/"]

/-- Packed bitset 6 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask6 : Nat := sunMask% [
  "g121/7g17/7g41/7g304/dg29/dg11/dg17/7g187/dffdffffffffdffffffffdffdg53/dffdg25/7fffdff",
  "ffffdffff7g36/dg37/dg33/ddfffff7dffff7g30/dfffd5fffff7g59/7g11/7ffff77g11/7g28/77g70/d",
  "fdff5ffffffdfdg21/dffff5g551/dfffffdg19/dffffdg23/7g10/7g30/7ffff7g47/7g12/dfdffffffff",
  "fdg187/dfffffdffff7ffffffdg23/dffff5g185/7ffffddffffdfdg38/dd5g36/dffdg13/7g131/7fffff",
  "fdffff7dffff7ffffffdg11/dg53/dg388/7g11/7dfff77g11/7ffffffdg11/dg41/dg46/7g33/dg55/7g1",
  "42/dfdffdffffffdfdfffffffffdg83/"]

/-- Packed bitset 7 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask7 : Nat := sunMask% [
  "ffffd0ffeff6fffbg40/bfffff8ff5ffcfddffdfffffeff6ffabg10/8bd9fffbf2ff8fdfff8g368/85ffff",
  "dffffff9ffff8ffffff3g34/49ffff8dg10/6fffff2bffff1fffff9g141/ba8ffffffff9bf9ff8ff8fffff",
  "fff8fe8g22/afff9bf9ff8b8cffcffcffffffffabaafffbd9ff8b89ffffffffdfdfffcbg126/a8df8fa8ff",
  "effe5fcfedg32/bfafffaffa5fffbf7feffefffffe7fafaffffff95fafefffafbaff8fffff8ffffffff0ff",
  "8fffbf87ff3f9ff9ffffffff9ff0g18/3fbfff3ffbf5bfcbffffcffcg15/bf93f83g10/8fffbfc7ffffffa",
  "8bfffc09faff09faf89g34/afdfaff09fff88fffffdffffffbfffbfffff819fbf99ffffffffafcg12/a3ff",
  "fffbff3faffafffffffff7feg27/3ffffbfffffffff7feffffff3fe7fabff3fbfffffffffbfaffbfffbfb3",
  "ffffffffdfdff5dfc7fcffdfddffffffdfcff4g38/c7g17/7f5ffe7fffffff6ffcfdffff7g19/bffffbbg1",
  "0/ebg22/bg11/abfff7g17/7abffffbffff7bbfff7effff7g125/bfd3faff7bfbbf7ffaffdffffffffag21",
  "/3fbfffffffff1fafffdffffdfffff7ffefffbffbg10/aff7ffefffbfbbfffffff5dfdff5ffffffffcffdg",
  "11/7g24/dffff7fffff7dfc7fdffe7f7ffe7f7fff7f7dffffdffefffffc7ffffcfffffffef5fdfcfdfcfff",
  "7fffeg31/5fffefffffffffdfdf7fffffffefff7fefffffffcf5fdfdfffffffffcfcg10/bbf3f9f9fffd7f",
  "f7fffdfffffffbf9fdg33/979fffd7g11/bbfbffb9fbf9bfffff7fffff7dfff93ffffffdfffefffbfbbffb",
  "fbf9fffffffbfafdg33/abg14/bffbbfffffdfffabg12/dfffeffffffbffffffff9ffbfe9ffffcffffffbf",
  "ffeeg18/9ffffffffbfc9fffbcg12/bffbaeffffed9ffbadfffbbfffffff9ffbfffffb9f5fdffdffb3fb1f",
  "ff99g30/3fbfbf1f9ff19f9ff9dfdffdg15/7f73fb3bbffb3bfff9fdfffd7ffffffe6ffafe6ff93f5ffffc",
  "dffffffff9fddg20/bfefff8ffcfff3c6ffcffdffffffffabeefff3f5ffcbeffff3feff8feffff3ffffffe",
  "e5fcff4ffe7f4dfffdcffffff7fdfdg19/7fffefffffff5fc7c45fc7fdfffff6g12/7fe7efffffffffcfcf",
  "fff7fffffbg14/1f9ff9ffffff3fbffbg20/bfff1ffbf0ffffff5fc7fffff7f63fabf3bfffffffe7fdffff",
  "ffff8fffdf8bffffffcfffdfdfdff7g18/dg19/7fffff5fdfff5fdfef5ff7fffff7fffff7fffff7cf7ff7f",
  "ffff7fffff7dg141/b7ffffff9g35/bfffbbfffff7fffffffdfffffffff7b7fffbb7g14/b7ffffbbg127/e",
  "1fdff4df8ff41g13/bg21/1g10/effffff5fc7fcffeff6g10/d53fb7ffffaff7fff7dfdf8fff"]

/-- Packed bitset 8 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask8 : Nat := sunMask% [
  "ffffd5fffffffffbg46/9g35/dfddfffbfbffbg374/9g12/bg47/9ffff9g18/bffff5fffffbg141/bf9fff",
  "fffff9bfdffbg14/9g32/9f9g24/dffbfbg11/dg131/b9ffbffbg50/bg35/bfffffffbbffbg14/3ffffffb",
  "fffff3g16/bg18/3fffff3fffffbg29/bg27/bdffffff9fbffdbfbg39/dfffff9fff99g22/b59fbf99ffff",
  "ffffbfdg12/bfffffffffbffffbg84/bfbffbg164/bg22/bg11/bbg22/bg148/bfdffbff7ffbbffffbg35/",
  "bfffffffff5fbg38/7g17/5fffff7g23/7g24/dg10/7g24/dffffdg30/dfdfff7g35/5g13/dg27/dfdfdg1",
  "1/dg13/bfbfbfffdfff7g15/dg35/9g25/bf9g13/dg25/bg79/bg24/bffffffff9ffbg38/9g40/ddffffff",
  "ffbbg27/bg39/3fbfbf1f9fff9f9ff9g24/bfffbbffffbfffbfdg12/7ffbfffff9bg19/dg26/dg32/dffdf",
  "fffffbffffbg132/bg14/3fbg14/bg24/7g63/dfffffffdg21/dg31/5fdg43/dg141/bg47/bg47/bg140/7",
  "df9ff53g35/3g40/7ffbg21/"]

/-- Packed bitset 9 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask9 : Nat := sunMask% [
  "ffffd5ffeff7fffbg40/bfffff8fffffcffdffdfffffeff7g14/8fd9fffbf3ffafffff8g381/9g46/e9fff",
  "f9dg10/eg11/9g388/aaffafffffeffeffcg35/bfefffbffbffffffffeffeg17/ddfafefffffbbffbfffff",
  "8ffffffff2ffafffff8fff3f9g11/9ff2g18/3fbfff3fffffbfcbffffcffeg15/bfb3f8g15/bfd7fffffff",
  "cffffffffaffa9fafcg35/efdfbff39fff89fffffdg16/b19fbf99ffffffffbfdg12/a3ffffffff3fag12/",
  "7feg27/7ffffbg11/eg15/3g11/bfbffffffbff3g13/7ffe7fdffdfdfffffffffcff5g57/7f5ffefffffff",
  "f7ffeffffff7g36/eg35/eg22/7g17/7eg147/ag11/ag23/bfffffffff3fag14/7g23/7ffefffbfbffffff",
  "ff5fffff7ffffffffdg14/7g24/dffff7fffff7g11/7g12/dffffdg14/dfffffffefffffefffcfff7fffeg",
  "31/5fffefffffffffdfdf7fffffffeg15/5fdg11/efcg13/7g11/7fffdfffffffffdfdg33/dfdg27/dg13/",
  "dfffdg25/dg89/dg10/bg13/e9g11/bffffeg18/9g41/9fffbffffbbfffffff9fffffffffdf7g10/b9fffd",
  "g31/7fffff1fdff39fdff9g23/7g10/bfffffffffdfffffffe6ffbfe7fff3ffffffdfffffffff9fddg22/e",
  "fff9ffefff7f7ffdffdg15/3f5ffdfeffff3ffffbg13/ee7feff7ffe7f4g12/7fdfdg19/7fffefffffff7f",
  "c7c55fcffdfffffeg12/7feg11/efdg10/bg31/bg29/ag17/eg17/dg15/bg17/7g18/dg25/5fdfff5fdg12",
  "/7g14/7ffffffff7fffff7dg141/b7g46/bffffff7fffffffdg15/bb7g15/7ffffbbg128/7ffff7ff9ff51",
  "g13/bg21/3g17/5fdffdg18/7fbffffffff7ffffdfdf9fff"]

/-- Packed bitset 10 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask10 : Nat := sunMask% [
  "ffffd4ffeg53/cfffffcfddg14/eg11/cfddffffffffcg374/8g17/9ffffff7g34/c9ffff9g17/6g153/bb",
  "8ffffffff9bfdff8ff8ffffffff9fe8g32/8fcdg14/efeffffbffffafabffffffffdfdg131/bfffbg11/dg",
  "75/7fbfffffffbfff9g14/0ffbfffffafff3fbff9ffffffffbff0g18/3fbfff3ffffdbfeg27/3fag11/ag1",
  "4/8ffffffffbffd9fafa9g34/efdffff99fffc9g24/9fbf99ffffffffafcg12/b3g13/efffffffff7g34/b",
  "g20/e7fffff3g16/bg163/eg35/eg172/bfdbfafffffbbffffaffdffffffffbg33/1fag38/7ffeg14/5g14",
  "/dffdg11/7g24/dg10/7g17/7ffffffdffffdffffffffdg15/7fffffffcfff7g35/5fffefffffffffdfdff",
  "fffffffefffffefffffffff7g13/cfcg10/bbf3fbfbffff7ff7g13/dfdg33/97dg25/bf9ffffff7fffff7d",
  "g130/bg11/bfeg36/9ffffffffbg37/dfffbbg17/9f7fffffffbfff9ffff9g30/3fbfff1fdff99f9ff9g24",
  "/3fbfbbffffbfffffdg12/6ffbfefff93f5fffffdffffffff9ffdg22/efffdffcfff3e7g21/bffffdfefff",
  "f3ffff9g132/bg14/1fdffdffffff3fbg27/1ffbfcg15/7fffffff7g11/dg22/dg10/7g18/dg25/5fdfff5",
  "fdfeg10/7g23/7fffff7dg141/b7g53/7g17/7f7g21/7g134/3ffff7ff8ff41g13/bg21/1g10/eg14/eg15",
  "/3fbffffffff7g12/"]

/-- Packed bitset 11 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask11 : Nat := sunMask% [
  "ffffd5ffeg53/8fffffeg11/eg17/affbfffbf2ffffffff8g369/dg11/9g47/bffffbg18/bffff3fffffbg",
  "382/aadfafacffeffedfcg37/efffag32/9ffafefffbfbaffffffff8ffffffff2ffefffffefff3g16/2g18",
  "/3fffff3fffffbfeg26/bbfeg15/bg15/eaffaffadfafeg37/dfffffffffbbg22/b1ffbfbbg10/dg12/ag1",
  "1/affbg84/bfag149/bg17/bg35/bg23/bg15/7g133/dg14/bg33/7fbfffffffff7fbg35/bff7ffffffffb",
  "ffffffff5dfdffdg23/7g24/dg10/7ffffffffe7g34/cfffffffefdfdfffffcfff7g35/5g25/eg15/7g15/",
  "cg15/9f9g23/dg35/bg23/bfffbg13/dg25/bg104/bg13/eg16/eeg18/9g11/bfffbg25/bfffaffffbbfff",
  "ffffdg11/dffffdfff7fbg36/7fffff1fdfffbffffbg33/3bfffffffffd7fffffff6ffefefffb7ffffffeg",
  "11/ddg20/bfefff8g32/5ffefeffff3feffffeffff3g125/bg31/bg81/bg12/dffff7g18/dg25/5fdfff7f",
  "ffeg25/7ffffffff7fffff7dg141/bg47/bg53/bg129/dfdffdff9ff51g35/3g40/77fbfffffbff7ffffff",
  "ff9fff"]

/-- Packed bitset 12 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask12 : Nat := sunMask% [
  "f5fdd5fffffffffdg15/5dff5g17/7ffffffffdg22/7dg11/dfd5g382/b9g12/bfffbbffffff1fffff9f9f",
  "bffffffd3fbfffdfffff5fdffd9f9ff9g14/dff7bfbfffffffb3ffffffffbg132/9b9fffffffb99fdffbff",
  "bffffffff9ff9ff99fffffffdffbffffbbfbfffffffff9fdg15/ddffff99dfffbfbbfffbbbfbfbffffffff",
  "f7fff5f7ffffd3fff5b7fffbg12/bbffffdfffffbffff39dffff9fdff99fdff9g18/bfdffffffff7ffffff",
  "fbg23/7fffff7g16/d9f9g10/bfff5dg10/5fd9fffffffff7ffffdfdfffffffff7fbfffffffbffbbbfffff",
  "ffff7fff1f7ffffb3ffff37fffbfffffff3fff9fbfffffffffd3fffff3fffff7ffffdbg29/3g12/3g15/1f",
  "fffff9fbffdbfbfbbffffffdffff5bfbfbfdffffdbfbff3ffffffdffff99ffff9g12/dfffffffbfbf9fbfb",
  "1g21/bf3f7ffbfffffffffbfbffffffff5fffffffbfffffff5ffbff7fffffffff9f9g19/7fff5ffb9g15/7",
  "bg142/7fffffbffbffffffff7fffbg19/bffbg12/bg22/bfffffbffffffbg135/9fdbffff7d7bbff37bg10",
  "/7bfff9fb9g20/3fbbffffbff7g26/bff5fffff7fffbg11/df5g29/7g24/dffdffffdff7g12/dfdff7ffdd",
  "ffdffff5g21/bbfbfffffdffdff33bg15/9dbbbf7fffff3fbfff5dg12/99dffffffff7ffffd7ddffbfbfbf",
  "5f9f9ffffffffbbg12/bbfbfffbfff9dff77g11/b9fffbbbbbfffffffbfbfffbdbfbfffffffff9ddg14/7f",
  "dffffffff3fbg10/3fbfffffffffdfddg13/bfffbfffffffbfbg33/bg23/bfb99fffbf9ffffffffbg11/5g",
  "10/9ffffdg18/9fffbfdffffdffffff9dg23/7ffffd7fffdffffbffffffdffffbff7g14/9ffffffbffbfff",
  "7g11/df9ff9dfdfdf5ffff77ffff73fbfbf1f9ff91f9fd1g20/dfff3fbfbbffffb7g13/5f9f1fffffff399",
  "f5f3fffbffffffff9ff9fb9fff7ffff57ffffb7fffffff9ff9g20/dff7ff99ffffdffffffbfbfbbbg131/9",
  "g14/3bbfffffffff3bbffdfd99ff7ffff73ffff7fbffff3fb9fdfffbf5g14/ddf5ffddff7fbff5fffffffb",
  "g263/3bffff7g17/9f99ffffff5fffff7fdffbfffb9fffffdg23/bfffffff7fffffff3bbg134/bfffb7ff9",
  "ff53g13/bg21/1fffffffbfff9fdffdg12/dffff5fffdbf1f9ff5fffff7ffbfffffffff"]

/-- Packed bitset 13 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask13 : Nat := sunMask% [
  "fffff7g479/9g17/bffffff3fffffdg11/bg11/7ffffdg23/7g11/bg151/bfbfdfffffbg11/dfffbg15/bg",
  "71/7ffffd3fff5b7g40/bffffdg24/bg42/7fffff7g34/5dg10/7g17/dg36/7fff3f7fffff3ffff37fffbf",
  "ffffff3fffdg12/bfffff3fffff7ffffdbg65/9ffffdg30/bffff7g11/d9ffffdg12/dg38/bf3g25/7ffff",
  "fffbg23/9g25/5g163/7fffffbg11/7g23/bg187/9fdbffff7dffbfff7g11/7ffffdff9g20/3ffbfffffff",
  "7g29/dfffff7g15/df5g29/7g48/dg120/7g37/bffbffffffffdfff7g11/bg16/bfffffbdg13/dg15/7fdf",
  "fffffffbg41/bg47/bg23/bg30/5g10/dffffdg36/dg46/dg48/dffffdg18/3fffff3ffff9bffffbg24/bf",
  "fffbg19/7fdfffffffff3f9fff3g223/9g14/3bg10/bbfffffff9g15/bffff3ffdg309/3fffff7g19/bg13",
  "/7g192/bffff7fffff53g35/1g11/9ffffdg12/dffff5ffffffdffffdg18/"]

/-- Packed bitset 14 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask14 : Nat := sunMask% [
  "f7ffd5fffffffffdg46/dg22/7g12/dfddg383/9g17/bffffff3g29/7ffffd9ffff9g171/9b9fffffffb99",
  "fdfffffbffffffff9ffdg11/dfffffffbbg11/bg23/99dfffbfbbg151/7g40/5dg23/7g16/7fbg26/1f7g1",
  "0/3ffffbfffffff3fffdg11/dffffff3fffff7ffffdbg29/3g28/9ffffffffbffdffbfbbg18/dffffdg17/",
  "99ffff9g20/bfff9fbfb9g23/3f7g12/bg10/5g15/5g15/df9g23/7ffb9g177/7g211/9fdbffff7ffbbfff",
  "fbg11/bg35/bff7g35/7g15/df5g29/7g27/dffffdff7g17/7ffddffdffffdg33/dff7g35/5dg12/ddg26/",
  "7g26/bbfbfffbfffbdg15/bbg22/dg12/bdg15/7g10/bfbg10/7g11/dfddg13/bfffbg71/dfffffdg20/dg",
  "15/dg24/dffffdffffffdg46/dg22/9ffffffbffbg27/5ffff7ffffff3fbfff3fdff99f9ff1g20/dfff3fb",
  "fbbffffbg14/dfff5fffffffb9bf5fffffbffffffffdffdffffff7ffff7ffffff7fffffffdffbg26/9bfff",
  "fdffffffbfbg135/9g14/3fbfffffffff3fbg22/bffff3ff9g28/ddffffbg274/7g33/5fffffffdfffffff",
  "dfffffdg23/bg15/7g136/bffff7ff9ff53g13/bg21/1g11/9fdffdg17/7fffdff3fbffffffff7g12/"]

/-- Packed bitset 15 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask15 : Nat := sunMask% [
  "fffff7g95/7g383/9g17/bffffff3g16/dg12/7ffffdbffff9g173/9fffffffbf9fdfffffbg11/dg11/dff",
  "fffffbg37/9g11/bfbg19/7ffffd3fff5bffffbg18/dg11/9fffffbfffff9ffff9g29/7g31/7g41/dg13/d",
  "fffffffff7g41/7fff3f7g10/3ffffbfffffff3fffdg11/dffffff3fffff7ffffdbg29/bg28/5ffffff9ff",
  "ffdg17/dffffffdffffdg17/d9ffffdg12/dg66/5g15/5g15/9f9g19/7fff5fff9g159/7g17/7g211/9fdb",
  "ffff7dffbg55/7g35/7g15/df5g29/7g35/7g12/dg47/dffdffbg35/5dg13/dfffffffff7fffff7g37/bff",
  "bffffffffdg15/bg22/bdg13/dg15/7g10/bg116/dg27/5g10/dffffdg24/dffffdffffffddg45/dg29/bg",
  "30/dffff7ffffff3fffff3ffff99ffff1g24/bffffbg19/5fbf1fffffff3fbf5fffffbg11/dg11/5g17/bg",
  "23/7fffbg13/bg135/9g14/3g11/3g29/3ff9fffffbg23/dg512/bffff7fffff53g35/1g11/9ffffdg12/d",
  "ffff5fffdffbffff7g18/"]

/-- Packed bitset 16 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask16 : Nat := sunMask% [
  "fffdd5fffffffffdg16/dff5g26/dg35/dfddg382/b9g17/bffffff3fffff9fffbg24/d9ffff9g18/bffff",
  "fffffbbg141/9f9ffffffff99fdffbffbffffffff9ff9ffb9g16/bg11/9g23/9fdfffbg26/5g11/5bg35/9",
  "fffffbfdffdg24/bfdg81/5g43/bg11/bg14/3ffffffbfffff3ffffbg11/9g18/3fffff7ffffdbg29/bg28",
  "/5ffffff9fbffdg18/bfbfbg19/dffff99ffff9g22/bf9fbfbg22/bfbg14/bfbg16/bg23/9fbg26/bg17/b",
  "g151/bg12/bg22/bg12/bg22/bfffffbg142/9fdbffff7ffbbffffbg11/bfffdfb9g28/bff7g35/7g15/df",
  "5g29/7g24/dfffffffdff7g24/dffffdg72/7g68/bffbfffffff9dff7g17/bfbbg29/dg26/bfbg39/bfffb",
  "fffffffffbg33/bg31/bg33/9ffffdg18/dg17/dg51/bg17/bfffffffffbg15/dfdffdffdg15/3fbfbf1f9",
  "ff99f9ff9g20/dfffbfbfbbffffbg16/dg10/99g16/9fffff9g23/9g29/9fffffdffffffbffffbg132/9g1",
  "4/3fbfffffffff3fbffdff99g20/3ffdfdg26/dffffffffdg272/bg24/d9g28/dg40/bg135/bffff7ff9ff",
  "53g13/bg21/1g39/bg15/bfffffffff"]

/-- Packed bitset 17 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask17 : Nat := sunMask% [
  "ffffd4ffefffffcbg10/cfffffffdffffbf9ffffffff8ff8ffffffffbg17/eg14/8fffffffffbf2ffafdff",
  "fcffffffff3g14/bg15/bfbfddffffffffab89bfffefbfafffbfbbbbg32/afbbffffffffe7g246/badg11/",
  "9g15/bf9ffbafffffff9fffffbfffafffffffbff3bag18/bffffag147/bfbffffffff9bf9ffdfffffdg11/",
  "8bcbffffffffbb9fffffffff8fffffffbfffffffffeg14/9g16/cg12/5ffffff9fbff71f9g15/bfbg11/bf",
  "f59fbfff3f9g27/bg19/bfffdffffdffffa0dfffa8ffcff4df8feg13/dfffe9ffffffff8ff8ffffefffaff",
  "fffbfbfffffffffeg14/9ffffffffbfb3ffafffffcfecfffff2ffeffefffff73g16/2g12/bfefff3fffff3",
  "fffffbfeg21/bffffbg14/efffffeffeffff8fffffc8df9ff1df9fffdfcg13/89ffffffdf9f91ffffff5ff",
  "fffffffbbg22/a8g11/3ffafcfffffecffffaaffffffbffbfbbfbfffffeg11/abfbg18/bfag17/eg13/eef",
  "ffffffffbbaffbfeg141/affa7fbg13/aaffafag10/7ffffbfbg11/aag22/aaffffffffe7feffb7eg130/b",
  "fdfffffdffffffffbg15/dfbbfdffffffdffbf57fbfff5fffffffbg35/bff7ffffffdffffdffffffdfcffd",
  "g12/dfcffffffff7ffeg21/dffffffff7f7ffffffffe7g22/efffffefffffcffdffffefdfcfcfdfcfff7g1",
  "5/efffefefffffffdfefff5g39/eg15/efcg13/bfdf9fffdg11/dfffffff9fffbfbfffffffbf9fbg17/bg1",
  "9/bfffbfffffffffbfbg25/bffbffbg32/bbg37/bfffbg28/bffffffff9f83faff8g13/aag15/3f89fbfbf",
  "ff8fffbfffaag22/ecfffffffff3bfffb7g133/6ffcf8fff93ffffffefffcfffffffddff8ffdfffffffff3",
  "ccffbfafff8g18/7g12/acfffffffff3beffafeffff7g125/bfbfffffffffbffbfbg14/bbfabg13/bbg35/",
  "bffffag14/afeg11/cfffffcfdfd7g10/dfffffffdfdfdfffffffffdfdfcfdg15/eg34/7fffff7dfdfd7eg",
  "135/bg25/99g10/99ffffffffbg41/bfbfffbffffffffdg132/df9ff51fffffdfdffffffff7dfffddfffff",
  "fdf9ffd3g35/bg13/b7fffff7ffffd7fd"]

/-- Packed bitset 18 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask18 : Nat := sunMask% [
  "g486/dg29/dg11/dg205/dffdg20/dg13/dg42/dg29/dffffffdffff7g35/7dg71/dfffffffdg21/dg13/d",
  "g123/7fffff7g71/dfdff5ffffffdfdg21/dfdfd5g41/dg11/7g497/dfffffdg24/dg11/dffff57fffff7g",
  "46/7g18/dffffdg12/dg10/7g24/dg65/dfffffdfffff7g29/dfffffdg73/dfffffdg11/dg23/dg201/dfd",
  "g38/ddg40/dg152/dfdfffdg11/dg11/dg325/dfffffdfdfdg11/dfffffffffdfdfffffffffdfdfdg439/d",
  "fdffdffffffdfdfffffffffdg11/dffffdg66/"]

/-- Packed bitset 19 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask19 : Nat := sunMask% [
  "ffffddg28/dffffbg22/bg32/dfffffffffbf3ffffdfffdg39/bfbg15/bfffffbfafffffbbg46/e7g248/d",
  "g11/bg17/9ffbffffffffdfffffbg14/bfbg18/bffffbg388/bbdfffbdfffff7g18/dg13/dffdffffffffb",
  "fffffbfbg24/9ffffffffbfb3ffffffffdg11/effeffffff3g16/2g18/3fffff3fffffffeg47/efffffffa",
  "fffffeaffbffbffbg19/8fffffffdfdfd5ffffff5fffffffffbbg22/b9g16/dg11/afffffffbffffbbfbg1",
  "7/bbg22/bg42/bbaffffeg147/bg14/affbg17/bg14/bg23/bg15/7g133/dg14/bg15/dfbfffffffffdfff",
  "f57fbfff7fffffffbg35/bfffffffffdg11/dfcffdg23/7g24/dffffffff7f7ffffffffe7g22/eg11/cfff",
  "ffffefdfffffdfffff7g21/efffffffdfffffdg57/cg13/bfdf9g23/dfffbg11/dg19/bg33/bfbg25/bfff",
  "ffbg104/bffffffff9ffffag16/eag17/c9g15/abg23/dfffffffffbbg138/effcfcfff97ffffffeg11/dd",
  "ff8g13/ddffbfafffcg32/dfffffffff3beffffeffff7g246/cfffffcfdfd7g18/dfdfdfffffffffdfdfcg",
  "17/eg34/7fffff7dfdfdg137/bg25/9g11/ddffffffffbg189/df9ff53g17/dfffdfffffffdffffd3g35/b",
  "g13/bg11/dfff"]

/-- Packed bitset 20 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask20 : Nat := sunMask% [
  "ffffd5fffffffffbg18/dffffbg13/bffffffffbg42/bfbg376/bbdg11/bg17/9ffbbfffffffbfffffbfff",
  "bfffffffbffffbg18/bg152/bfbffffffff9bfdg20/bbg10/bfbg17/bg24/dg148/bfdfffbg25/dg13/bg1",
  "1/bfffffffbg33/bfbg18/3g12/3g16/bg12/bfffff3fffff7fffffbg57/bfffffffdf9ff5ffbg19/9ffff",
  "fffffbfb3ffffffdfffffffffbbg22/bdg28/bg10/bffffbg18/bg65/bfbg167/bffbfbg15/bfbg11/bbg2",
  "2/bg148/bfdg14/bg15/dfbbg14/7fbfff7fffffffbg35/bff7g18/dffffdg23/7g24/dg10/7g54/dfffff",
  "dfffff7g35/dg71/bfdfffffdg23/bfffffffffbfbg87/bg113/9f9fffffbg33/dfffffff9g32/dg10/bg1",
  "41/dfdfff9bg18/dfff9g17/bfffffdg42/bg137/bg14/bfbg14/bffbbg13/bbg69/dfffffdfdfdg19/dfd",
  "fdg215/bg25/9g21/bg189/df9ff53g16/7dg17/3g49/bg15/"]

/-- Packed bitset 21 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask21 : Nat := sunMask% [
  "ffffddffffffffdg19/dg15/dg44/dg16/dfffdg53/efddffffffffeg54/7g248/dg29/dg11/dg437/dfff",
  "fdffdff5g18/dg13/dffdg41/dg29/effeffefffff7g17/eg14/efffffffff7fffffffeg55/dffffffefff",
  "ff7g30/dfdfd5ffffff5g34/dg11/7ffffdg261/eg230/dg30/dg11/dffff57fffff7g53/dg11/dfcffdg1",
  "4/effffffff7g24/dffffffff7f7g32/eg11/dfffffffffdfffdg37/dfffffdg57/dg15/dg41/dg203/cff",
  "effeg14/eg17/cdfffffffeffffffffeg23/dg152/cfdfffdg19/dfffcg12/7g53/7g11/7g246/dfffffdf",
  "dfdg21/dfdfffffffffdfdfdfdg57/dfdfdg375/dfdffdg18/dg11/dfdffdg62/dfff"]

/-- Packed bitset 22 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask22 : Nat := sunMask% [
  "fffd55ff9801ff0811ff4c45ff7ef7g26/2ae3ffccf5ff0ff1ff0821ff18f1ff0e11ff5d55ff0f01fff809",
  "ff0921ff2f01g123/8a3ff98a1ff888fff888fffeef7g21/ba3ff88f3ffddd5ff88d1ffffffff88f3ffaaa",
  "3ffffffff9f91ff9a89ffddfdff9f81g12/5f1d115f15113f37f7df5d55g12/1f15519f9dd95f55551f155",
  "5g12/dfdfdd5f55571f1f137f373b5f1539df5fd72ff0ff2ff0ff3f2cff3f20ffafaaffff6eg14/2f20ff2",
  "f20ff6f64ffbfa8ffaf2fffff20ff2f22ff7f75ff3f2fffefb8ff2f21ffaf2fff6ff445eff7677f4f457f5",
  "555ff77f7ff5d55g12/6ff445efc4f7fffddd7fcc456fc465ff66f76fc6457f5555ef4f456f54ff6f4565e",
  "f4f454ff445fff545df4c55ff44f56f66f7df5d55g12/6f44456f6667ff55555fd5554f4465ff44fd6f666",
  "75f555d5f5f474f5c4dffffffcf4f4d5ffff11ffff13ffff31ffff13ffff3dg17/3ffff13ffff15ffff71f",
  "fff11ffff1ffffff1ffff15fffff7ffff35fffff1ffff1dffff58fff010f902f1f0a25ff00012f22f3g18/",
  "0f00090f044f4f46451ff1514fc675ffffff0f02815f55d51f1f114ff009ff11218f0f812ff6630f9341ff",
  "08410f00412ff2f3cfccddg12/0f00410f00414f44651f044f0f0061ff00f5g12/0f0f414f10490f01e18f",
  "0fc5fff4f1afb6239f0c018f8889ef26f3cf4c45g12/9f9d998f4241cff4459f00699f1935ffffff8f1201",
  "dff5559f2f01cfd0099f1531af2f232fff010f9021ff0829ffffff6f66f7cf4f45g12/0f00010fc0514ff4",
  "f51f00411f01a1fff4f5ffffffff5555ffffff6f3009ff01a18f0f09affaab8fd88d9fc8898fc889afeaff",
  "cfcccg13/8fc8c9g12/bfc8c9ffffffffd8f99fca89dfdddd8fcf89dfd88d8fc9ab8fcf8d5ffd555fdd55f",
  "fffffff5d557ffff7ff7f77g12/5f5d5f5f5f55df5d55df5d5d5f5d75ff7fff5f5f555f5d5f5f7f555f5d5",
  "d5f5d7fdf5fd50fffcb0f90433f2c430f00432f2af3cf4c47g14/08430f1f434f4447ffffff0f0063ff20f",
  "30f82435f55570ffff35f115b0f01638f8fcb2fff27ffffff3f1f152f0f052f2ff7cf4f4g25/4f4f451f0f",
  "f50fff27ff1ff58f0f155f5f55ff2ff75f1f0f8fcfadff2f274ff465ffd4c55f4e455fc445ffffffcf4d45",
  "g12/4f444fffffff4f46455ff5454ff4e5ff44f56f6f67dfdfdd5f4f475f7d5d4f456fcf5f472ff22bff90",
  "013faaa30ff0112f32f3cfcc55g12/4f00f10f00494f4445ff00410f0021ff09f10ff2f1ffffff0f2f036f",
  "322b4f11218f0f09g126/6ff7e75f5cdd4f44c56fe6f7df4cc5g12/4f44e56f45f5cf45c5ffffff7f77f7f",
  "f4cf55f57d5ffffff6f6fe75f54cf6f67e7cf4fc51ff021ffffff1ffa210ff22fffffffcffce5g12/0ff06",
  "f0ff0f54ff4651ff0610ff321fff4f5fff2a95ff7758fffa94ff02f0ff1a18fff2b0ff1410ff0013f6a23c",
  "f4f013f73f3cf4f4g13/8fc989ffffff4fcf451f4061ffffffff4fff0f4a415f555f0f4f014f500d0f4121",
  "af4f210ff0432ff0411f09610f0f512f22ffff4c45g12/0f02412ff263cf44451f00418f0061ff11f1ff9b",
  "d95f55f59f8ff94f10490f09618f0f418ff8890ff1211ff901ffffff3ff2f3effc45g12/0ff8010ff4414f",
  "f4f5fff041fffffffff0f10ff201ffffff2fff215ff3196ff131afff230ff3011f90811ffa01afe2233fb3",
  "f7efee6g13/0ff0210f8041cfcccd1f80410fc021ff88f9cf8201dffddd1f9f115f90094fcf658fff05fff",
  "fff0fd4015f0f010f02012f22f3cf4c45g12/3f222fffffff4f44451ff0415f55f5ff00f36f02015f55752",
  "fff23cf98890f09258fff41fff6f7fff2f3ff3bf3ff23f3ff22f3ff6ef7g14/2af3ff22f3ff66ffffaafbf",
  "f62fffffafbff22f7ff77ffff2fffff32ffff33f3ff2ff3fff209ffffffff0f01ff2223ff33f3g20/120ff",
  "f0641ffc645ffa2f3ff4665fff2f1ff1b11ff5755ff4f0fff1229ffc7e5ff1f016fff6f4fff6f5f6f4f4f4",
  "f4f6fefffcf4g15/4f4fcf4f4fff4fcf4fffffff4f4fffffcfff4f6f4f5f5f5f4fcf4f6f7f6f4f4f6fdf5f",
  "5f0ff40f0f940f1f0f0f0f040fffffffff5d5g13/0f040f2f044f4f554f9f8ccf0f1f3fff04g14/0f0f2f4",
  "f940fffffff8f8f8f"]

/-- Packed bitset 23 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask23 : Nat := sunMask% [
  "fffd55ff9801ff0811ff4c45ff7ef7g26/2a63ff4cf5ff0ff1ff0821ff18f1ff0a11ff5d55ff0f01fff809",
  "ff0921ff0f01g123/881ff9881ff888fff888fffeef7g21/ba3ff88f1ffddd5ff88d1ffffffff88f1ffaaa",
  "3ffffffff9f91ff9889ffddf5ff9f81g12/1f1d111f15113f37f3df5d55g12/1f15119f9dd95f55551f155",
  "1g12/dfdfdd5f55571f1f137f373b1f1531df5f572ff0ff2ff0ff3f28ff3f20ff2f22ffff6cg14/2f20ff2",
  "f20ff6f64ffbfa8ff2f2fffff20ff2f22ff7f75ff3f2fffefb8ff2f21ffaf2fff6ff4456ff7677f4f457f5",
  "555ff77f7ff5d55g12/6ff4456f44f5ffdddd7f44456f4465ff66f76f46457f55556f4f456f54ff6f4565e",
  "f4f454ff445fff5455f4c55ff44f56f66f7df5d55g12/4f44456f6667ff55555f55554f4465ff44f56f666",
  "75f55555f5f474f544dffffffcf4f451ffff11ffff13ffff31ffff13ffff3dg17/1ffff11ffff15ffff51f",
  "fff11ffff1ffffff1ffff15ffff73ffff35fffff1ffff1dffff50fff010f900f1f0801ff00012f22f3g18/",
  "0f00010f004f4f44451ff1514f4475ffffff0f02015f55551f1f114ff009ff11218f0f012ff2630f9141ff",
  "08410f00412ff2f3cfccddg12/0f00410f00414f44451f004f0f0061ff00f1g12/0f0f414f10490f01618f",
  "0f41fff0f1afb2239f08018f8889af22f3cf4c45g12/9f99998f0041cff4459f00419f1131ffffff8f1201",
  "dff5559f0f01cf10099f1131af2f230fff010f9001ff0801ffffff6f66f7cf4f45g12/0f00010f00514ff4",
  "f51f00411f0121fff4f5ffffffff5555ffffff4f1009ff01218f0f01affaab8fd8899fc8898fc889afeaff",
  "cfcccdg12/8fc889g12/9fc8c9ffffffffd8f99fca89dfdddd8fcf89dfd8898fc9ab8fcf895ffd555fdd55",
  "ffffffff5d557ffff7ff7f77g12/5f5d5f5f5d555f5d555f5d555f5d75ff7fff5f5f555f5d5f5f5f555f5d",
  "5d5f5d7fdf5f550fff430f90431f08430f00432f22f3cf4c47g14/00430f1f434f4447ffffff0f0063ff00",
  "f30f02435f55570ffff35f115b0f01638f8fcb2fff27ffffff1f1f150f0f052f2ff7cf4f4g25/4f4f451f0",
  "ff50fff25ff1ff50f0f155f5f55ff2ff75f1f0f8f8fadff2f274ff445ffd4455f4c455f4445ffffffcf4d4",
  "5g12/4f444fffffff4f44455ff5454ff465ff44f56f6f67dfdfdd5f4f475f555d4f456fcf5f472ff223ff9",
  "0013f2a230ff0112f32f3cf4c55g12/0f00f10f00414f4445ff00410f0021ff01f10ff2f1ffffff0f0f036",
  "f322b0f11218f0f01g126/6ff7e75f5cd54f44c56f66f7df4cc5g12/4f44c54f45f54f45c5ffffff7f77f7",
  "ff44f55f57d5ffffff6f6fe75f54cf6f67e7cf4fc51ff021ffffff1ff8210ff02fffffffcffc65g12/0ff0",
  "2f0ff0f14ff4651ff0610ff121fff4f5fff2215ff5758fffa94ff02f0ff1218fff230ff1010ff0013f6a23",
  "0f4f013f73f3cf4f4g13/8fc989ffffff4f4f451f4041ffffffff4fff0f42015f555f0f4f014f50090f412",
  "18f4f010ff0410ff0411f09410f0f512f22ffff4c45g12/0f00412ff2634f44451f00410f0061ff11f1ff9",
  "bd95f55f59f8ff94f10490f01618f0f418ff8890ff1011ff901ffffff3ff2f3cffc45g12/0ff0010ff0414",
  "ff4f5fff041fffffffff0f10ff201ffffff0fff015ff1190ff131afff230ff1011f90011ff8012fa2233fb",
  "3f3efee67g12/0ff0010f8041cfcccd1f80410f8021ff88f90f8201dfdddd1f9f115f90094fcf658fff01f",
  "fffff0f90011f0f010f00012f22f3cf4c45g12/3f222fffffff4f44451ff0415f5575ff00f10f02015f555",
  "52fff23cf98890f01218fff01fff6f7fff2f3ff3bf3ff23f3ff22f3ff6ef7g14/22f3ff22f3ff66f7ffaaf",
  "bff22fffffafbff22f3ff77f7ff2fffff32fbff33f3ff2ff3fff201ffffffff0b01ff2223ff33f3g20/120",
  "fff0241ff4645ff22f3ff4665fff2f1ff1311ff5755ff0f0fff1209ff4765ff1f014fff4f4fdf4f5f4f4f4",
  "f4f4f6f6fffcf4g15/4f4f4f4f4fff4f4f4fffffff4f4fffff4fff4f4f4f5f5f5f4f4f4f6f7f6f4f4f6fdf",
  "5f5f0ff40f0f940f1f0f0f0f040fffffffff5d5g13/0f040f0f044f4f554f9f8ccf0f1f3fff04g14/0f0f0",
  "f4f140fffffff8f8f8f"]

/-- Packed bitset 24 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask24 : Nat := sunMask% [
  "ffffd5ffbf91ff0f91ff4fd5g32/aff3ffcff5ff0ff9ffcff5ff5bf1ff2ffbffffffff0ff9fffb99ff0fb1",
  "ffaff3g124/efffffffffcfcfffcfcg33/eg11/cfdg15/efefffffffffdffdffdfddffdffdg20/1ff5ffbf",
  "ffffffffdf7fd5g18/9fbffd5f5fd51f17d5g24/5f1fffff37ffdf17ffdffff72fffff2g11/3fag33/6f6f",
  "ff6f6fffbfeg11/7g15/3f2fffffffffaf2fffefeg363/8fffa30f9fffff6fe7ff4ff5g32/2fefcfffedff",
  "ffff5fcff5ffffff2f2fafffffff1f1fffffffbfff1fa1ff8ffb7ff7f34fdbffff0bf30f2bffffffffdfcg",
  "21/0f2ff34f4fff1f0fffcfcfffff43f7g12/1f0fffff17ff8f8ffb8fdff7fffff9afbfa3ff2fab9fabc9f",
  "fffffff6fc5g18/cf6fe5dfffd59ff3e9fffffdffffffbf33bbffffff9f3ff9fffbd9ff37b1afaff3fffff",
  "b2fbbfbff2bfbg14/6g27/6fffff3f33fb7ff7g29/3fbff3fffafaffbefffefcfdfcdffcfcdffdfddfffff",
  "fdfcg35/cg11/dffdg12/cfcffdffdfddefefefdfeg25/ddg11/7g18/5ffff5g10/dddg23/5ffffdffffff",
  "dg10/72ffffbffbbffff2ff3g14/6ff7g18/2f3ff36f6ff7ffffffefefffff73f32g11/2ffffbff33fbafa",
  "ffbafaffbag13/1f95ff0fd5ffffffdf4g33/1f1ff56ffff7ff5ff5bfbfbg15/1f9f8fcfbdffeffffffff5",
  "ffdfc5ffcfd5ffcfc5g36/cfdfcfffffc7efffefffeff7efefefffffffdfcfffffffddcfcfefcfdfff6ff3",
  "ebff9bc9ffabeb4ffbd1ffffffdfcff5g18/4f2fef5fffd5ff03c14ff7e7ff4bf96ff3ffffffff6f2ffbff",
  "ffffcf1fe1ff8ffbg134/7fddef4fc5ffffffff4fc5g18/effff7ffffc5g17/5ff7fffffffffef6fffff5f",
  "dfef6fe7cfcff7bfffa9fffffffffbab8ffbffffffffdffffdg18/8ffffdcfffedbffbefcfffedfffffdff",
  "fbabffffffbffff9fffbbf9fffa98ffffb8ff3d14ffffdff6bbfdf7fd5ffffffff7g27/4fcff5df43f1g12",
  "/afebfbg14/73bf9f4ff1efcff7fffbc3fffbe3ff7bf7ffffd1ffffffff5fc5g22/e3ffdfcdfff3f1ffd7f",
  "5ffdbf9fffbfbffffffffdffffff3d9ff5fe1ffdff3efffef4fffe5ffffc5g16/d5g18/6fffe74ffff5fff",
  "7c5fffffffff7f5efffefffffff6ffffdfff7ddeffff5ffffff1ff381ff9ff5ffffffffebebg30/5ffff1d",
  "fffedffffff5ff7e5fffbfbffababffffff5fdffdff93d9dfdff5dffff7ffffffffdf9fff2feg13/df6fcg",
  "25/4f4fff1ff3cfffffffff43ffff3bafffffff3fffffff9b9f8f0fafag139/0fc9ff2be3g32/2fe1ffcfc",
  "7ffa3f3ffcfedffffffff3bg10/6g11/c7edff9ff3g120/1ff7ff5f9fffff9fff1g13/5g21/3f7fffdg11/",
  "5fdfffff57g14/3f3fffff9fffffffffdf9fff"]

/-- Packed bitset 25 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask25 : Nat := sunMask% [
  "ffffddfffff7ff0ff1ff7g35/ag11/0ff9ffcff7fffff7ff7g11/0ff9fffbfbff8ff5ffag257/5fffffbff",
  "fffffffdfffdg19/9fbfffffffff9f1fdg25/df1fffff3fffffdfffffffffafffffeg47/ef6fffffffffbf",
  "eg11/7g15/bf7g11/bfffffeg363/8fffaf8f9fffff6fffff4g35/2feg13/dfcg11/7fffffffffbf1fffff",
  "ffbfff9fffff8g11/dfffff0ff32f2g11/dg21/2fafffffffff3f0fffefcfffff67f7g12/3f0g15/afdfff",
  "ffffffbfbff3ff2ffb9fafc9ffffffff6fc5g18/cf6fefffffff9ffbe9fffffdffffffff77ffffffff9f3f",
  "f9fffffffff7f1bfaffffffffb2ffffbff6ffbg14/6g35/73ff7g32/3fbffffffafefffeg16/dffdfddfff",
  "fffdfcg63/cfcffdffffffffefefdg27/ddg11/7g35/ddg167/bg19/0ffdffffffdf4g33/1f1fff7ffff7f",
  "f7ff7g20/bfffffcffdg11/5fffff5ffeff5ffeffdg47/7efffffffeff7g12/dg13/eg19/dfffefff6g35/",
  "4f6g11/dfd56ffff7ff6ffffff7ffffffff6f6g11/dfe5ffcg140/dffffcdg10/c5g47/7g28/efdg10/9g1",
  "1/b8g11/dffffdg18/9g41/bffffffffbfffffff99fffffcfffd54ffffdff6fffdf7fddg42/df47f5g32/7",
  "7ffffcff5efcffffffbc7ffffefff7fffffffddffffffff7fe7g22/eg10/3f5ffdff5g20/dffffff3fffff",
  "ffdffffffefffef4ffff5fffff5g16/dg19/6fffeg11/c5g24/6g16/5fffffffffbfffffff5g11/bg53/5g",
  "23/dfff7fffffff5g14/df9fffag15/dfefdg31/dffbdfffffffffeg15/bfffffffbbffffcfffbg139/3ff",
  "bff7ffbg32/7g11/b3g28/7g12/7fdffbg123/1fffff5f9fffffffff1g13/7g21/3f7g15/5fdfffff77g14",
  "/3f3fffffbfffffffffdf9fff"]

/-- Packed bitset 26 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask26 : Nat := sunMask% [
  "ffffffffbff9ff0ff1ff6ff5g32/aff3ffffffff0ff9ffcff5ffdff9ff2ffbffffffff0g17/ag137/cfeff",
  "fdg35/eg29/efeg24/dg20/5g15/dfffdg31/3f3ff7g24/5f1fffff7g14/7g20/eg35/6g11/eg11/7g35/e",
  "g371/9fffff6fffff4g35/2g17/cg23/1g17/8fffffffff4fdbffffaffb0f6bffffffffdfcg21/0f2fffff",
  "ffff1f0fffffcfffff43g14/1f0fffff7g11/dg137/6ffbg14/eg33/3f7ffbfff7g40/effbffffffefffff",
  "ffffddg12/dfcg47/dffdg12/cfdffdg10/eg30/dg47/dg24/dffffdg18/3g16/bg36/3f7ffbg24/bg11/b",
  "g37/1ff5ffeffdffffffffeg33/9f1ffdfffff7ff5fffbfbg17/7fffag25/efd5ffcff5g47/7ffffefffef",
  "f7ffefefffffffffdg13/efffdg12/bf9ffefebeffbf1ffffffdfcffdg20/6g11/cfc1fff7e7ff4bf9fffb",
  "g20/cfffe1ffcffbg134/7fffff4g11/effdg47/dff7g29/cffffffffdg11/baffbffffffffdffffdg18/8",
  "ffffdffffffbg10/dfffffdfffbfbffffffbffffdg17/bg124/d7ffffffff7ffffffff5g34/eg15/d7f5g2",
  "0/dg13/e5ffdfffffffff4ffffdffffcdg16/dg35/d5g11/7efffefffffff6g11/effff5g10/9ffffffdg1",
  "1/bg35/9g16/e5fffffbfffffbg11/dg11/5fffff7ffffffffdfffffag17/eg33/dfffdg10/bg14/bg11/c",
  "g145/8fffffeff3g32/aff3ffffffffaffbg14/bg11/eg14/dff9ffbg120/1ff7ff5f9fffffffff1g13/dg",
  "21/3f7g17/dg21/3g19/bfff"]

/-- Packed bitset 27 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask27 : Nat := sunMask% [
  "ffffffffbff9ff0ff3ff4ffdg32/aff7ffcfffff0ff9ffcff7ffdff9ff2ffbffffffff0ff9ffffffff0ff1",
  "g260/5fffffbfffffffffdfffdg19/bfbfffdf5fdfff3g29/1fffff7fffff5fffdg61/7g23/7g17/3g11/3",
  "g369/9fffff1f9fffff6fffff4g35/2fffeg11/5fcfffffffffaf2fffffffff7f1g11/bfffff8fff7fffff",
  "ffdfffff8fff0f2g11/dg21/0f2fffff4fff1f0fffdfcfffff4g15/1f0g11/8fff8fdffffffffdg17/dg10",
  "/ddg23/5g11/dfffffdg23/dg11/dg20/2ffbg14/eg27/7fffffff3fff7g37/3fffafafffffffffefffeg1",
  "2/dffffffdg52/dg12/cffffdg12/dg28/dg11/7g36/dg23/dffffdg18/3fffffffbfffff3ff3g36/2ffff",
  "76f7fffffffffefffffff7ff3bg11/2ffffbg12/afffffbg13/1ff7ff8ffdffffffdf4g33/9f1ff57ffff7",
  "ff5ff5bfbg23/eg14/5fffffdfffff7ffcff5g47/7efffffffeff7g12/dfdg11/cfffefdg14/9ffaffbeff",
  "ff1g32/2fefffffffff1fc1cfffe7ff4ff9eg11/ef2ffbffffffff9ff1ff8g137/7ffffffff5ffffffff4f",
  "f5g47/5ff7g11/6g15/dfcfffbffffdg11/bag11/dffffdg18/8ffffdg12/cfffedfffffdffffabffffffb",
  "ffffdg12/8g129/d7ffffefff7ff7fffff1ffffffff5fc5g22/efffdfdffffff1ffdffdg11/bffffffffdg",
  "14/9ffdfffffffff4ffffdg22/dg19/6fffe77fffffffffc5g12/efffefffffff6ffffdg11/5ffffff9fff",
  "ffffdffdg11/bg35/5dg11/5ffff5fffffbffbffbffffff5fdffdg11/5dg13/df9fff2g17/6g27/4f4fff1",
  "fffdfffffffff4fffff3fbfffffff3g13/cfffag139/bffbfffff3g35/5ffdfffffbff3ffdffdffffffffb",
  "g26/dff9g123/1fffff5f9fffffffff1g13/7g21/3f7fffdg11/5fdg21/3f3g17/bfff"]

/-- Packed bitset 28 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask28 : Nat := sunMask% [
  "fffff7fffff7ff2ff3fffff7g32/ag11/2ffbffefffff7ff7ff2ffbffffffff2ffffffffbffffffffag257",
  "/7g39/bfbfffffffffbf3g29/3fffffbg15/2fffff6g11/3g35/6f6fffffffffbfeg11/7g15/3g19/eg363",
  "/affff3afbfffff7ff7fffff7g32/3g41/3g14/3ffbg12/bffffaffb2g13/eg21/2g11/3f2fffffefffff6",
  "7g14/bfafffffbg14/7g11/3fffffbfffbfbg63/7bbg22/bbfffff3fffffb2ffbfbff6ffbg14/eg33/7f7f",
  "ff7ff7g40/efffeg13/eg17/eg35/eg27/efeg17/eg123/2g13/6ff3g14/eg21/2f7g15/efefffffffff3g",
  "35/eg31/eg33/3f3fff6fffffff7fffbfbg17/3g11/effffffff7fffff7ffeff7fffff7g47/7ffffffffef",
  "f7ffeg43/efffefff6ffff7ffffffffeg35/efe7fff7efff6ffffff7ffffffffeg15/e7ffeg260/baffbg3",
  "2/bg11/bg22/bffffffbg16/bfffffbffffff6fffffff6ffffffff7g44/effbg12/bffbfbg14/7fbffffff",
  "fffeff7ffffe7ffffe7g11/7g34/eg53/efffffffefffef6fffe7fffff7g36/6fffeg11/e7g11/7g12/6g1",
  "6/7fffffffff7e3fffff7g10/ebg51/7eg12/bg23/7g16/bfffag17/eg53/bbffffffffbfffffffbfbffff",
  "fbg141/3ffffffbf3g32/3g11/bffbg14/3bg10/7g12/7ffffbffbg120/3fffff7fbfffffffff3g35/3f7g",
  "15/7fffffff7g15/3g19/bfff"]

/-- Packed bitset 29 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask29 : Nat := sunMask% [
  "fffffdfffff9ff4ff1ff6cf5g32/3bffffcffdff0ff1ff1bffff9ff9ff2ff9ffffffffcg11/6dffffag128",
  "/7ffdefdffc8ffffc8ffffeeg25/7ffd9g22/affbffaffbg20/ddfdfffff5g14/5dff7f7ff3fffffffffdg",
  "14/3f5ff7ffffff7f5fff7f9ff7g24/7fdfffffffff7f5fbbffdff7g26/bg29/7fffff7fffffbfffff3fff",
  "ff7g29/7g134/dfffffdfffffdg30/efffedg11/dfffffdffffeffffffdefffeg159/ddffff4ef7ff4cf7f",
  "f7g23/5fffff5g14/7ffdeg25/7g11/7ffcff7ffffff6fdffbffeafb2f68ffbff2ffefccg20/3f15ffff4f",
  "ff3f0fffff98ffff0g15/6fcff7ffffff2f45f7ff9g137/6eabffffffff7fffffefeg13/afffeffffbff6f",
  "ffff3f7ffbff7bg34/6fafffefbbffffbfafffffffffbdfffbfffffeffeffcg49/dbffafdffffffeg15/bg",
  "30/dg30/7ffff5g11/dfffdg13/dg11/dffffff7g10/73fffff7ff7fffffffbffffffbffbg22/7fffbffff",
  "b7f7g21/bg35/7g13/5fffffefffff6fffefcg29/4fffff5g11/5fffefcg11/efffffffffefdfffffeg12/",
  "4ffffffe5ffc6f5g24/7fffefffffff7fdfeffffff7fff6efffeg15/7fdfffffffff7fc7fffffff7bfffbf",
  "ffd2f9fffab3aff0f1fff6ffefdcfdg12/effff7ff55ffff5fffff5fe1ffffffffdff9fffafdg18/ef75a1",
  "ffdffdg135/cfdff45ffffe6ffffeeg16/dff5ff57f5ff4ffdg20/57fdg11/7g14/cffdfffff5fffffffff",
  "abdaff2ffffffffeffcg14/afffffbff3fdffffffbffffffff7fffffffdfff2fbffffffeffffdg16/bbbff",
  "fff7ff3ffff7bbg43/7g10/3ffffffff7fff3f7bfbffffff7ffff7g16/b37fffff6ff6ffff5fe76ffff5ff",
  "feffffdffdg14/dfed7ff7ffff5ffdffffffff54g13/dffffffffdffdffffff6f7df5ffdfffffffff6ff5f",
  "dfffde7g12/effdeg13/6fffe5ffffff6ffffdfffff7g12/6ffeeg19/6ff5f5fffff73fffbd7fffffffffa",
  "7fffffbg24/3fffb5fffff9fffffd7fffe5g11/9ffffe9ffffff7ffffdffffff7fffe5ffffb5g254/4ffff",
  "f66g34/77g10/eg17/7g11/cg11/cfeg21/6fef6f4g11/cg15/efdfef7f7g17/5fffffdg15/7fcffffffff",
  "f6f4fefffdfffffffff7g11/3f6eg26/bfffff3fffff7g35/7feg17/efff"]

/-- Packed bitset 30 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask30 : Nat := sunMask% [
  "fffffdfffff9ff5ff1ff6ff5g44/0ff1ffdfffff9ff9ff2ffbffffffffcg17/ag128/7ffdffdffdbffffdb",
  "fffffeg25/7g26/bffbffaffbg23/dfffff7g14/5g33/7f7ff7g12/7fbff7g24/7fdg17/dff7g26/bg29/7",
  "g23/7g407/dfffff5ff7ff4ff7ff7g23/7fffff7g17/dg38/7ffcfffffffff6fdffffffbfb2f6bffbff3ff",
  "efcg21/3f7fffffffff3f0fffffdfffff0g15/7fcfffffffffafffffffdg137/7ffbffffffff7g39/3f7ff",
  "bg47/bffffffeg10/dfffffffffeffeffeg49/dg12/eg46/dg47/dg29/dg18/3fffff7g10/bffffffbg29/",
  "bffffbg24/bg35/7g13/5fffffefffff7fffefeg35/5g11/5fffefeg21/efffffffeg12/efffffff5ffcff",
  "5g47/7fffeefffeg17/dg20/7fffffffffaf9fffbfbeffbf1fff6ffeffefdg12/eg21/e1g11/9fffag23/7",
  "f1g146/4ffffff7ffffeeg22/7ff7g56/cffffffff5fffffffffbffaffbffffffffeffeg14/efffffbffff",
  "dffffffbffffffff7fffffffdfff6fbg11/dg138/7fffff6fffffff7ff76ffff5g30/7g19/dg33/effff5f",
  "fdfffffffff6ffffdg18/efffeg13/6ffff7g17/7g12/eg23/effff5g10/bg11/b7fffffbg29/7fffff9g1",
  "0/e5g11/bfffffbg11/dg11/5fffff7g486/7g11/3f7g33/3g41/7g23/"]

/-- Packed bitset 31 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask31 : Nat := sunMask% [
  "g11/9ffffffff6ffdg32/7bffffcfffffcff9ff5fffffdff9ff6ff9ffffffffcg17/eg131/dffdffffffff",
  "dfffffeg29/dg23/efffffeg26/dg24/7f7g27/7f5ff7g42/7g11/7ffffbffdff7g62/7fffffbfffff3fff",
  "ff7g407/dg11/4ff7ff7g23/5g20/7fffeg25/7g11/7ffcff7ffffff6fdffbffffff2f7ffffff2ffefceg2",
  "0/3f57ffff4fff3f4fffffdaffff4g15/6fcff7ffffff2g157/7g33/7fffff3f7ffbff7bg42/bbg27/efff",
  "ffeg49/dfffefdg53/dg65/dg11/dg17/7ffffff7ff7g44/bffffb7f7g21/bg35/7g19/efffffefffefeg2",
  "9/dfffffdg11/dfffffcg11/efffffffffefffffffeg26/5g47/7g47/7fffffffff2f9ffffffaff3f1fff6",
  "fffffefdg12/effff7g16/e1g11/9fffafdg23/1g146/6fffffe6ffffeeg19/5ff57f5ffeg23/dffdg35/5",
  "g12/aff3g11/eg14/efffffbff3fdg15/7fffffffdfff6fbg11/dg16/bg121/7g53/7fffffff5g11/5g14/",
  "dg18/6ffff7ffdfffffffffeff7g20/efffeg13/efffe5ffffffeg52/5fffff77fffff7g41/7ffff7g16/e",
  "7g24/7g16/7ffffb7g378/6f4g11/cg15/efdfef7f7g17/5fffffdg27/6fffffffdfffffffff7g11/3f6g3",
  "3/3fffff7g35/7g19/efff"]

/-- Packed bitset 32 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask32 : Nat := sunMask% [
  "g11/9ff7fffff6df5g32/7fffffefffffefffff7ffffffff9ff6ffbffffffffeg11/6dffffeg134/dfff9f",
  "fffe9fffffeg29/9g22/affbffeffbg21/dfdg20/7dff7f7g27/3f7ff7ffffff7f7fff7fbg27/7g11/7fff",
  "fbfffff7g26/bg35/7fffffbfffff3fffff7g29/7g134/dg42/efffeg23/effffffdffffeg165/7fffff6d",
  "f7g26/7fffff7g18/eg25/7g11/7ffeff7ffffff6g11/2f7ffffff2ffffecg20/3f75ffffefff3f2fffffb",
  "8ffff2g15/6fefffffffff2fedg142/7g11/7g21/bffffffffbff7fffff3f7fffff7bg34/7ffffffffbfff",
  "fffafffffffffbffffbfffffefffffcg49/dfffaffffffffeg46/dg51/dg25/dg24/7g17/bg29/bffffb7f",
  "7g21/bg49/7fffffefffff7fffffeg29/7fffff7g11/7fffffeg11/efffffffffefffffffeg26/5g24/7g1",
  "1/7g35/7g11/7g10/7g11/9fffbbfeff1fffff7fffffeg14/eg21/eg12/9fffag23/df1fffffdg140/67ff",
  "fff6ffffeeg19/7ff77f7ffeg53/effdfffff5fffffffffbbfaff3g11/cg14/afffffbff3fdg23/dfff2fb",
  "g11/dg16/bg127/6fffffff7g20/dg16/ef7g19/7g33/6ffff7g12/effffffffdg17/deg13/efffe7g54/e",
  "ffdf5g12/7fffffffffbg31/7fffb7g12/7fffeg25/7g21/b7g374/7fff6f6g11/eg15/efffeg21/7g33/7",
  "f6g15/7g11/3f6g33/3fffff7g35/7feg17/efff"]

/-- Packed bitset 33 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask33 : Nat := sunMask% [
  "g20/6g35/7bg10/efffff3fffffbfffff2ffbffffffffeg17/ag128/7g20/eg26/7g32/ag47/7fff7f7g27",
  "/7f7ff7g12/7ffff7g24/7g11/7ffffbfffff7g56/7g17/3fffff7g413/7ff7ff7ff7ff7g23/7g24/eg37/",
  "7fffff7ffffff6ffffbffffff2f7ffffff3ffefeeg20/3f7fffffffff7f6ffffffaffff6g15/6fefffffff",
  "ff2g145/7g11/7g39/7f7fffff7bg36/bffffffbg27/effeffeg140/7ffff7g48/7g11/7g53/bffffbg24/",
  "bg164/efffffff7ffeff7g47/7fffeefffeg38/7fffffffff6ffffffffaffbf3fff6fffffeg14/effff7g1",
  "6/e7g15/ag20/effff3g146/6ffffff7ffffeeg22/77f7g26/77g37/7g12/affbg11/eg14/efffffbff3g1",
  "7/7g11/6fbg30/bg83/bffffbg30/7fffff6ffefffffff7fffff7g30/7ff7g16/76g32/6ffff7g12/6g10/",
  "7g12/efffeg13/6ffff7g59/7g10/bg12/7fffffbg29/7fffffbg10/e7g17/bg23/7fffff7g486/7g11/3f",
  "7g33/3g41/7g23/"]

/-- Packed bitset 34 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask34 : Nat := sunMask% [
  "ffffffff9ff9ff0fbfff4df5ff7g29/2fefffcfffff0ff1ff1ff5ffd9f9ff2fb3ffffffff0ff1ffffffff2",
  "9f1ffag131/dffdffccffffcffffffeg28/cg23/eeffffeg23/ddfdfffffdg14/5dffdf9dfdffffffdffdd",
  "dg12/3f37f7ffffff5f5ddf7fbff7g26/1ff7ff77ff5fdffddffff7g20/bfffffbg35/7g11/3fffff7ffff",
  "fbg23/7g23/5fffffdfffff7g44/dffdffdff7g17/5ffdffffffff5ffdfffffffffdddfffffdff5dffffc5",
  "f76f76ffdfdfddg12/6f77ff6f7fe7ffddffdfdfddff7fe7ff55fdeff6e7ffffff5f5ff7g12/cfcg123/df",
  "fff7cfdfffff4effff45f7effeg20/6f77ffcf4fff6ffeg10/def7ffffffef66f7ffffff7f7ff7ffffffff",
  "dfffffcfffffffff4fdfffff89ff0f01ff3ff3ffdfcdg20/0f0fffff4dff1f0fffff99ffff4bg14/1f0fff",
  "ff77ff0f8fff8fdg137/1fffffffff7f7fffdfdg15/3ffbf35fdff35ffdff1f1ff3ff19f7g26/7fffff19f",
  "3bfbffbffffff8ffffdffff9f9ff9fdaffaffdffcg17/bg31/dfffaffffffff8g11/bffbffbg26/dfdg51/",
  "df5g18/dffff5g17/dbfffff2fbfffff3fffffffffag28/bafbffb6f7g12/bf7ff73f3bg11/2ffff3g12/a",
  "ffffb7ffff7ffffffff1fffff8ffd2f3fffdfcg29/5fff9f0ff5fffff7ff5ff5afag11/6ff7ffffffafeff",
  "fffeffffffdf5ffffffffefcfffcff5g24/7g11/4fdecfffffd7fffee7ffeef7g12/5fcfffffffff4fcfff",
  "efdff7fff3ffff9ff9ffaaffeff1f1ff33ffdfdg15/ef33ffff0fefdf5fdfff1fc1fffbe7fff9f9effaf3g",
  "20/11f1cf8ff9g135/effff67fffff7ffffcefdg14/7ff7g20/7ff7fffefdg24/efffffcfcff51ff1b5fff",
  "ffffffaaf2ff3ffffffffdffcg14/6ff3ff0ffffd4ffcef3fffeffffbe5fff5f5fff2abffffff9ffff9fff",
  "7ff1ff1ff8g129/d7ffffffff7g17/dfddg22/efffdfdfffffc5ff5ff5g20/dffdff7fffff7ff5ffdfffff",
  "ffffeffffffffdcg16/ccdg12/effff7ffffffcffeffffffd5fffffffffef7effee7ffffffeffff7fff7ff",
  "eff5f5ffffff1ffb975fdffdfffaafbffbfb3fbbg20/3ffbf3ff9ff9dfdcdf5fffcffffee5fffafbffbae3",
  "ffffff1fdff1ffffff5ffff59ffff5ffffffffdfffff2fdf8fabff3f33ffffeeg26/4f4eff1fffdfffffff",
  "ff40ffff7fffffffff3g11/4fcdff8g130/dffffffff8fefffaff7g32/8ffdffefefffafffffdfe5fffff5",
  "ffbff7ffffffffcg11/cff5ff9ffd7g13/6fef4f5fff6fffffdfcg15/6f7fffcfcfffcfcfefffffffff5ff",
  "fffdfffffffefffffffdfcfffff7fff5f6fffffdfff3ff7ff2g11/2f6g33/2f6fff6fffffbfeg27/2f7g15",
  "/afefff"]

/-- Packed bitset 35 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask35 : Nat := sunMask% [
  "ffffffffbff9ff0fffff4ffdg32/bfefffcfffff0fffffdff5ffdff9ff6ff3ffffffff0ff9ffffffff2ff1",
  "ffag137/cfffffcg35/cg23/efffffeg23/dffdg20/5fffffdg41/5fdfffbg29/1fffff7fffffdg29/bg41",
  "/7g17/7g29/7g133/ddffffffff5fffffcff7ffffffdfdfddg18/6f7fefffdfffdfdfdfffffe7fffffdeff",
  "fe7ffffff5f5g15/cfcg129/dfdfffff7fffff4g33/cf4fff6g13/dfffffffffefefffffffff7f7g11/dff",
  "fffcfffffffff4fdfffff8fff0f0fffffffffdfcg21/0f0fffff4fff1f0fffffdfffff4g15/1f0g11/8fff",
  "8fdg137/3g45/7fffffff3ffffffff7g26/7fffff3fffbfbffbffffff8ffffdffff9ffffffdg59/dg12/8g",
  "17/bg28/dg53/5g18/dffffdg18/bfffffffbfffff3g39/affffb6f7g14/7ff7ff3bg11/2ffffbg18/7fff",
  "f7ffffffff1fffff8ffdffffffdfcg33/9f0ffffffff7ff5ff5afeg23/eg14/5g17/5g53/7fffff7g12/5g",
  "17/eg16/9ffafffeg11/dfdg23/0fefffffffff1fcfffffe7fffff9effff3g23/1ef8ffbg140/6g11/cffd",
  "g47/dg30/cfcff7bffffdg10/afag11/dg23/8ffffdffffffbfffefffffedfffffdffffabffffffdffff9g",
  "12/8g129/dfffffffff7g17/dfddg22/efffdfdfffffcfffdffdg20/dfffff7fffff7ff5ffdfffffffffef",
  "ffffffffeg17/ddg34/dg13/efffe7ffffffeg16/5ffffff9fffffffdg47/9fffdfdg33/1fdg15/9g13/df",
  "ffff6fffcfeg11/eg27/4f4fff5fffdfffffffff4fffff7fffffffff7g13/cfffeg141/effffff7g35/dg1",
  "6/edg35/5g20/7g15/dfcg27/dg13/dfffffdg17/efffff7fffff6fffffdfff3fffff6g11/2g35/2f6fff6",
  "g35/2f7g15/efefff"]

/-- Packed bitset 36 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask36 : Nat := sunMask% [
  "g11/9ff7fffff6dfdff7g29/7fffffefffffefffff7ffffffff9ff6fbbffffffffeg11/7fffffeg138/dff",
  "ffeffffffeg52/efffffeg47/7dg32/3g11/7f7fff7fbg39/7g10/7g26/bg35/7g11/3fffff7g29/7g134/",
  "dg17/7g11/dg12/6g27/effffffdffffefffffff7ffff7g152/7fffff6df7g32/7g18/eg10/7g14/7g14/e",
  "fffffffff6g11/2f69fffffbffffedg20/3f3fffff6fff3f2fffffb9ffff6g15/3fafffffffff2fag143/7",
  "g11/7g21/bg11/7fffff3f7fffff79g34/7ffffffffbffffffafffffffffbfbffbfffffefffffcg49/dfff",
  "affffffffag46/dg77/dg17/dffffff7g17/bg29/bffffb7f7g21/bg11/3ffff7g32/7fffffefffbf7ffff",
  "feg33/bf3g11/7fffbfeg11/efffffffffafffffffeg26/5g24/7g11/7g22/7g12/7g11/7g10/7fff7ffff",
  "fff9fffbffeff1fffff3g20/eg21/eg12/9fffafbg23/1fffffdg140/6g11/effdg17/7g20/7ffffffffdg",
  "32/effdfffff5fffffffffbbfaff3g11/cg14/efffffbffffdffffffbg16/5fff2bbg11/dg152/7g20/dg3",
  "4/efff7g26/dg24/effffffffdg17/dedg12/effff7g29/7ffffefffffffeffff7ffffffeffff5g12/7fff",
  "fffffbbffffbg26/7g17/7fffeg16/bffffffff3g397/7fff6f7g11/eg15/eg25/7g23/eg11/6g15/3g11/",
  "3f6g33/3f7fff7g35/3g19/efff"]

/-- Packed bitset 37 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask37 : Nat := sunMask% [
  "ffffffff9ff9ff6fffff4ffdg32/bfffffcfffffag14/9ff6ff3ffffffff0g11/3fffffag131/dfffffcff",
  "fffcg35/dg29/eg47/7ffffffffdg38/7fdfffbg29/3fffff7ffffffffdg68/7g47/7g29/dg89/5ffdg10/",
  "ddffffffff5fffffdff7ffffffffdfddg18/7f7ff7ffdfffffdfdg12/dfffff7ffffff7f7ff7g14/dg129/",
  "dfdfffff7fffff4g33/df5fff6g23/efefffffffff7f7g11/dfffffcfffffffffcfdfffffcfff0f4ffffff",
  "fffdfcg21/1f1fffff4fff1f0fffffdg21/1f0fffff7fffff8fffag139/7g15/dfdg27/7fffff1f5fffffd",
  "g29/7fffff5ff3bffffbffffff9ffffdffff9f9ffffdg59/dg12/ag17/bg28/dg77/5g17/dffffffafffff",
  "ff7g39/bffffb6f7g20/3g12/2ffff3g32/7fffffcfffffffffdfcg33/9f1g15/efeg23/eg32/5g59/7g12",
  "/5g34/9ffefffeg11/dfdg23/5g11/1fcfffffeffffff9effff3g23/1cfcffdg140/6g11/cffdg47/dg30/",
  "cfcffddffffdg10/efeg35/dffffdffffefffffefffffeffffffdffffefffffffdffffdg12/cg129/dffff",
  "fffff7g17/dfddg26/dfdfffffcfffdg23/dffdff7g21/eg27/ddg47/7ffffe7g11/7g11/5ffffffdfffff",
  "5fdfffffffffbg37/9fffffdfff5g29/1fdg15/9g13/dfffff6fdfefeg39/7f4fff5fffdg15/7fffffffff",
  "7g13/cfffeg259/7fff4f5fffffffffdfcg55/efffffffdfcg11/6fffffdfffffffff3g11/3g35/3f7ffff",
  "fffffbfeg27/3f7g17/efff"]

/-- Packed bitset 38 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask38 : Nat := sunMask% [
  "g11/9ff4fffff6ff5g32/bfffffcfffff0ff9ffdfffffdff9ff2ffbffffffff0g11/6fffffag131/dffdff",
  "cfffffcffffffeg52/eeffffeg23/dffdg20/5g45/7f5fff7fbff7g26/1g11/dffffffff7g26/bg35/7g17",
  "/7g29/7g377/dfffff4fffff4g35/7g17/dg11/7g11/7g17/cfffffffff6fdfffffebff2f6bffbffbffffc",
  "g21/3f3fffff4fff3f0fffffdfffff4bg14/3f0fffffffffafcfffffdg137/7g11/7g33/7fffff3f7ffbg3",
  "8/7ffffffffbffffffeg20/efffffeg49/dg12/eg46/dg77/dg18/bfffff7g17/bg29/bffffb7f7g21/bg1",
  "1/bg23/7g13/7fffffefffbf7fffffcg33/bf1g11/5fffafag11/6fffffffffag27/efffcff5g36/7fdfef",
  "fffff7fffeefffeef7g12/7fdg11/cfffffdff7fff3fffffff9ffeaffeff3f1fff3ffffdg23/7fffff5fff",
  "ff1fe1ffffeffffbf9fffafbg23/1ffcg143/6g11/eefdg45/efdg32/cffffffffdfffffffffabfaffbg11",
  "/eg20/bffffdffffffbg16/dfffabbffffffbffffdg152/7g17/dffdg26/dfffffffe5ffdg23/dffdfffff",
  "fff7ff5ffdfffffffffefffffffffeg18/dg24/eg10/5fffffffffef7effeefffffffeg11/effff5ffffff",
  "3fffbf7fffffffffaffffffbg35/9ffffff7fffeg12/bffffebffffff3ffffdg11/5fffff7ffffffffdfff",
  "ffefffefeg11/eg27/efcg18/eg26/efcg263/6feg15/cg27/efffefffffffffdfffffdg17/eg11/6fffff",
  "dfff7ff7ff6g11/2g35/3f7fff6g35/2f7g17/efff"]

/-- Packed bitset 39 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask39 : Nat := sunMask% [
  "fffff7ffbaf3ff2ff3fffef7g32/2g11/6ff7ffeef7ff7ff7ff2efbffffffff2g17/2g127/b3fffef7ffaa",
  "fffffbg31/7ffag23/bbf3ffaffbg29/7g12/7f3f7b7ffff3g24/7f7fffbfbfffffffff7fff77g22/773f3",
  "fff7fff7ffffffbff7ff73fffff2ff2ffbfafff3ffag28/eeffaf2g23/7fffeffaffffffff3fffffefffff",
  "aff7ffff2g249/bfffffbfffffbg89/bg15/bbffbf3fff7f67fffff3g32/3f6g18/7g17/7ff3f7fffff6ff",
  "ffff3ff3ff7ffffff6fb3f3ffaafb2g11/efeeg20/2f2fffffffff7f6fffffe6ffff23g14/2f2fffff7g11",
  "/7g123/3fff3bffffffff6a6bg14/efeg13/efeeff3fff7fffffff7f7f7fffe7eg16/77fffffff6fff6fff",
  "f7afffeg17/efeffffeffffffffefeeeg33/efeg25/efffffffffefffffffffefffffffff7ffff7g11/7g3",
  "0/7g35/7g29/3g11/3f7f733ffbf3g30/3f7f7g25/3ffbffffffffbg11/bfff7bg135/6f7ff6f77fffef7g",
  "26/66g18/77fff6efffe7f7ffeg11/7f6fff7ffffff76fff7ff7fffffffff6f7ffeeff6ffef7ffffffefee",
  "g14/6f6ef7g14/ef67ffe667ff6ff7fff6g14/7fff7fefffe7ff6g135/7fffff7g14/eg17/eff7g32/7fff",
  "fffff7g14/7f7g11/7ffffffbffaffaffaffffffffeffeg14/eff6ff2g11/7ffff7fff7f7fff7f7fff6fb7",
  "ff7f7afffff6fffffbff7f3fffffbbffffb6ff67f3f6a6ffffff3g44/eff7g12/2f6a7b7ff7ffffffff6f7",
  "f6fffffffff6ff77fff776fff777fff6f6ffff7g24/efffff6fff6g16/7e7g12/7ffff7g10/6fefff67ff7",
  "fffffffff6fff777fff67g12/efffeg13/6ffff76fff6g24/7effeffffffff6fffff7fff7fefff77g10/3b",
  "fffff7g11/bg29/7ffff7g12/7ffff67fffffbffff7bg10/7fffff6fffff77fffff7ffffffaffeffffafff",
  "affaffffffffefeg48/bfffffeffffffffbfffffefffffafffbg141/3ffffffaf3g26/76ffff3f6g22/3ff",
  "ff3b7fffff77ff7f6fff7f6ffff7efff3g123/bfff7f7fbf7f3fbf7f3g29/7f7fff3g21/7fff7g15/3fff7",
  "g15/bfff"]

/-- Packed bitset 40 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask40 : Nat := sunMask% [
  "fffff7ffbg12/ef7g32/2g11/6fffffeeffff7fffff2efbffffffff6g17/2g127/bbg15/bg67/bg44/7fff",
  "fffffbg30/bfbfffffffff7ffff7g23/77f7g14/bff7ff73fffff6ffeffffefff3ffeg29/effff6g23/7ff",
  "ffffeffffffff7g14/7ffffeg367/bbffbfbfff7ff7fffff3g32/3g41/7g14/3ff3g11/bbfbffefff3g35/",
  "3f2fffffffff7f6g11/67g14/7f6fffff7g11/7g128/bffffffff6eg50/7f7fffffe7g17/7g17/7ffffeg1",
  "7/efeg51/eg27/eg19/eg26/7g30/7g65/3g13/7ff7g36/3f7g27/3g28/bg135/ef7ffeff7fffef7g26/e6",
  "g19/7fff6ffffe7ffffeg32/7fffffffffeffffeeffeffef7g24/6f6eg16/efe7fff6efff6ffffff6g25/7",
  "ff6g174/eg86/affag26/efffffbg71/6ffeffff6efffffff7g44/eg15/3f7bfb7ff7g10/7g11/6ff7ffff",
  "f7fffff7g11/7g34/eg16/7g19/7g16/e7ff7fffffffff6ffff7ffffe7g30/6ffff77fffeg28/effffffff",
  "6g16/7g17/7g41/7g22/eg49/bfffffffeg72/eg166/7ffffffafbg27/6ffff3feg27/3bg10/7fefff7fff",
  "fff7efff3g123/bfffff7fbfffffffff3g29/7f7fff3g25/7g15/7g19/bfff"]

/-- Packed bitset 41 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask41 : Nat := sunMask% [
  "g21/eg34/7g11/6ffffffeffff7fffff2ffbffffffff6g17/ag127/bg48/7g35/bg44/7fff7ffff3g42/7f",
  "fff7g24/7f7g14/bfffff73fffff6ff7ffffefff3ffbg34/7g23/7g15/7g11/eff7ffffeg377/7ff7fffff",
  "7g74/7g14/7fffff7ffffff6ffffbffeeff2g11/efeeg20/3f7fffffffff7f6ffffffeffff63g14/7f6g14",
  "1/3fff3bffffffff6eeg31/efeg15/7f7f7ffff7eg16/77g16/7afffeg17/efeg13/efefeg33/efeg55/7g",
  "16/7g30/7g65/3g53/3g29/3g164/6fffffff7fffef7g26/eg19/77fff6efffe7ffffeg11/7g13/7ffffff",
  "7fffffffff6ffffeeffeffef7ffffffffeeg14/ef6g17/ef67ffffffffeffffffeg20/efffe7ffeg156/eg",
  "107/ag11/eg41/7fffff7fffff6g32/bfffff7ff7ffff7g69/3fff7bfff7g26/7fff77efffffffffefffff",
  "f7g24/efffff7fff7g16/7g14/7ffff7g12/efff77g12/6fffffffffe7g12/efffeg13/6ffff7g59/7g10/",
  "3bg47/7g34/7bg29/7ffffffbfffffffefffaffaffffffffefeg48/bfffffeg173/ef7g57/7ffffff7ffff",
  "f7g17/eg127/bfff7f7g11/3g35/3g21/7g19/7g23/"]

/-- Packed bitset 42 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask42 : Nat := sunMask% [
  "ffffffffbffbff6ff3fffef7g32/3g11/6fffffeef7ff7fffff2ffbffffffff6g17/ag132/effffeffffff",
  "bg58/bbfbffaffbg44/7g33/7f7g15/7ffff7g24/7f7g20/73fffff6fffffffefff3g37/7g23/7g15/7g11",
  "/efffffffeg249/bg11/bg89/bg25/7ff7fffff7g32/7g20/7g20/7g14/7g12/6ffbffffebfb2g13/eg21/",
  "3f3fffffffff7f6fffffefffff23g14/7f6g155/6afbg14/eg15/efeg15/7f7fffffe7g35/7ffffeg17/ef",
  "eg15/eeg62/eg143/3g16/bg36/3f7g27/3g164/efffffff7fffef7g26/eg20/7fffeffffeff7ffeg32/7f",
  "ffffffffeffffeeffeffef7ffffffffeeg14/ef6g17/efe7ffffffffeffffffeg20/efffe7ffeg156/eg53",
  "/7g47/affaffag11/eg14/efffffbg32/efbg29/bbfffff7fffffff7bfffffff7g47/7g12/3f7bfbg29/7f",
  "ffff7g17/7g51/7g36/e7g12/6fffffffffe7g16/eg13/6ffff7g29/7effeg20/effff7g10/bg18/bg29/7",
  "g29/bfffffbg23/7fffff7g14/efffaffag10/eg48/bfffffeg173/af3g32/bg24/3ffffbbg24/efffbg12",
  "3/bfffff7g11/3g35/3g41/7g23/"]

/-- Packed bitset 43 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask43 : Nat := sunMask% [
  "fffff7ffbag11/ef7g32/2g11/6ff7ffeeffff7fffff2efbffffffff6g17/3g127/bffffff7fffffffffbg",
  "31/7g27/bfffffffbg42/7fff7ffffff3g30/bfbfffffffff7ffff7g24/7f7g14/bff7ff73fffff6ff7fff",
  "fefff3g37/2g23/7fffeg11/7g19/eg380/7fffff7g34/7g36/7ff7f7g12/7g17/bffefff2g35/3f6fffff",
  "ffff7f6g11/63g14/ef6g17/7g123/3fffbbffffffffeeeg49/7f7fffffe7eg16/7ffffffffefffeffff7a",
  "fffeg17/efeg51/eg37/efffffffffefffffffff7ffff7g11/7g30/7g35/7g29/3g17/3ffbf3g30/3g29/7",
  "g28/bg135/6fffffff7fffeg28/eg20/7fff6ffffe7ffffeg11/7g17/7ff7fffffffff6ffffffffeffef7g",
  "24/ef6g17/ef67ffe66g10/6g25/7g267/ag107/6ff7feeeffffff3g44/eg15/3fff7b7ff7ffffffffefff",
  "efffffffffefff7fff77fffff7ffff7feffff7g24/efffff7fff6g16/7g14/7ffff7g10/efffff67ff7fff",
  "ffffff6ffff77fff67g30/6ffff7ffff6g28/effffffffeg16/7g132/afffffffefffaffag59/bfffffeg1",
  "73/efbg32/3f6g22/3ffff3b7fffff7fff7f6fffffefffffefff3g123/bfff7f7fffff7fff7f3g35/3g21/",
  "7g43/"]

/-- Packed bitset 44 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask44 : Nat := sunMask% [
  "a22941c01f4188f5679f0f69ffffffd44545b00141aff9f1ffffffaba7638f4f55800141c44fc594d14180",
  "03e1ffffff8f0741f32363f00141g128/efeeffffefffcdceffefefffffffffcdccffcdccffcdcefffffff",
  "fcdecffcddcffffffffddddffefeeffefecffffffffcdddffefeeffddddffcffcf46d4cf01f0df5454fff8",
  "ffcfffffff445ccfaabaeff210cfffffff9016cff411cf0414cff4d4cff6f2fff9bfdffffffff050ef32f2",
  "ef04f4cf1fffca12d00a99f89ffffffff8f20fffffff5f5f6b10580af4508ffffffed4de4af4710ad4540f",
  "55d55b54d08b10722ffffffaf151ffb27f2f11540f18ff0666fee565f4f474f4e4f4fecffffff766f6e764",
  "fecdf5f5fffffff5fff6c4f4f5c464f4ccecfccf64f4cg12/cf6f4cf7ff6eff4f4c4feffc042900113f110",
  "001364fcf21ffffff5445443f210f2f6f22ffffff0901600fc110100340e44f44144100800320ffffff4f0",
  "700f36322f15f514fcff4ffffff117f1f3373371f7f31g18/1f511fffffff1959791f5313115151557d551",
  "55119g12/5f5575fffffff1595913dff103a9ff011ffff32f2fff4f6g13/710f0f8f010fffffff09096f2f",
  "633fffffff4f4d7f15f90f81036fffffff3f054ff3f72ff1014ff38fff042fc0445f4f0401460f0f60ffff",
  "fff45544760160ff01f1ffffff0f01f10f41500f01504c4d54f4c1448d8bf8ffffff1f056ff73773fc89cc",
  "0fcff0842ff8841f01850f0e8f0fa0ffffffd44f45bc0f009f1f11ffffff8d0f60df4f1084ff40dccf44b6",
  "ff22951f39ffffff9f3f11fffffff40f40878ff0ffffff44df65f421260f0f20ffffff54456f3623224f41",
  "20g12/0ff530f40162555d7514f1a0c44764g13/723a2f41160258ff00f2911041f0104010f4f4f65fffff",
  "f5fc5f5340f030f4101g12/0f41110401c1444fcff44f01840b21ffffff2fa723ffababf623e315fff1446",
  "d54f45ff5ffffff4f6f6cffffff7465c4766f66dfcddcffffff4d45644f4554f44544444f44ffffffc4c76",
  "4ffffff5ffd54f76766ff45c475fffc66afafa23fff22272fafafafffffff76e7ee33f3222f6322ffffff2",
  "bf3622f63322223f266ff663f6322b22326ffffff2f6722f32322ffabeeabaffa0a29f0223ff30301f60f0",
  "ff0ffffffd645f43311f3g13/b01f0ffffff8201f0575df5164ff48223f0g13/3a7fffa41f023fffa5039f",
  "0501ff1401df6ff1ff0ffffff767ff67239f85f39f0ffffff49f9f05ff9f04f19f0667ff65459f0c01ff0f",
  "fffff4f1df0f33bf2f019f0e99ff800fb0011ff010981860f0f20g12/3401002f2b22ffffff0901602fe33",
  "3f0114244fd45f449008003f0ffffff6f27a2fffffff881400f8ff4263b26001f0d2891260f1f24fffffff",
  "455453013040f5184ffffff8d99edffd9fcf011ccc45df7ffffff8833f4ffffff0f17f4f3f326f8d9ccf19",
  "ff4846964807f058849068f4f24ffffffd44d44b049048f4b04g19/0f9f4d55d57b44904935b35ffffff8f",
  "4d04fbebfff0494681cff4202940ffffff0881068f8fa8ffffff5445543001108f8988ffffff0901f01f49",
  "1f002144444fc4154900844320ffffff1f0510f32327f00148039ff01f39915f1fb91f13b79f3fb1g12/3f",
  "11931f1191g12/1f51911f11d1dfdddd1f51f19f13ffffffff1f1791ff33bfff11d11f9ff9f0f900f2bf2f",
  "f111f7ff9f31fffffff45544f01300ff1140fffffff9f161ffdb98f01140f45d4df55101f89320ffffffff",
  "9d8ff73322f01150f19ff0cfedcc445f45444566cfcffcffffff5fd5557445444f4f44ffffff4d45647ff5",
  "5544c5445cff45dccfcec44764ffffff6fe766f76766ff455465cff48429ff001ff12223f60f0ff8ffffff",
  "5465f43001f05f1ff1fffffff901f00fc1f00001f0444ff41441f28003f0ffffff0f05f0f3f3f2f131f101",
  "aff01229012a1f110221070f2f21ffffff5f45553a8123g18/4f45d50a0141466d45164101f33333ffffff",
  "1ff511fb23f3f7c54523fff3g120/0f2f0001ff010285064f6f67ffffffdf454fffffff5f5575ffffff290",
  "1680fc112108540544d44ffffffb01321ffffff4f4544f3f322f0f140018ff0ffffff2b3f231d31170f0f2",
  "0ffffff5c4fc5790101ff010fffffff0901f00ff150ffffffcc4df41f43288903a0ffffff8f8d8ffb232ef",
  "80150199ff10f29000f1f91018f060f0f20ffffff7767663101000f0142ffffff0f03f01f41188989c8454",
  "d441f4148810ff4ffffff0f15f1fbabaaffffff438ff0"]

/-- Packed bitset 45 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask45 : Nat := sunMask% [
  "802941801f4180f1478f0f61ffffffd44545b001418ff1f1ffffffab23638f4f51800141c44d4594414180",
  "0361ffffff8f0541f32363f00141g128/efeeffffefffcdceffcfefffffffffcdccffcdccffcdccfffffff",
  "fcdecffcddcffffffffddddffefeeffcfecffffffffcdddffefeeffddddffcffcf46d4cf01f0df4454fff8",
  "ffcfffffff4454cfaabaeff010cfffffff9016cff411cf0014cff4d4cff6f2fff9bfdffffffff050cf32f2",
  "ef00f4cf1fffca12d00a99f89ffffffff0f20fffffff5f5f4b10500af0500ffffffed4564af4510a10540f",
  "55d55b54500a10720ffffffaf051ff327f2f10540f18ff0666f6e465f4f464f4e4f4f6cffffff766f6e764",
  "f4c5f5f5dffffff4fff6c4f4f5c464f4ccecfccf64f4cg12/4f4f4cf7ff6eff4f4c4fcffc002900111f110",
  "001060f0f21ffffff5445443f010f2f2f22ffffff0901600f4110000140444f44144100800320ffffff0f0",
  "500f32322f11f514fcff4ffffff115f1f3373371f5f31g18/1f511fffffff1951711f5111115151555d551",
  "55111g12/5f5555fffffff1515111dff10129ff011ffff32f2fff4f6g13/310f0f0f010fffffff09016f2f",
  "633fffffff4f4d5f15f10f81032fffffff0f050ff3f32ff1014ff18fff042f40041f4f0401460f0f60ffff",
  "fff44544340140ff01f1ffffff0f01f10f41500f0150444d54f441408c8bf8ffffff0f054ff73373fc89c8",
  "0f8ff0842ff0841f01840f068f0f20ffffffd44f45b40f009f1f11ffffff8d0f608f4f1084ff40c44f44b6",
  "ff22951f31ffffff9f1f11fffffff40f40858ff0ffffff445f65f401260f0f20ffffff54456f3623220f01",
  "20g12/0ff130f40160555d7514f120c44764g13/72322f40160058ff00f2901041f010401074f4f65fffff",
  "f5f45f5340f010f0101g12/0f4111040141444f4ff44f01840321ffffff2f2723ffababf6236305fff1446",
  "d44f45ff5ffffff4f4f64ffffff544544766f66cfcddcffffff4d45644f4554f44544444f44ffffffc4476",
  "4ffffff4ff554f76766ff454445fff4222f2f223fff22232fafafafffffff76676632f3222f2322ffffff2",
  "bf3622f63322223f266ff663f6322a22322ffffff2f2722f32322ffabeaabaffa0229f0223ff30201f60f0",
  "ff0ffffff5645f43311f1g13/b01f0ffffff0201f0575df5164ff08203f0g13/323fff201f023fff24039f",
  "0401ff14019f6ff1ff0ffffff767ff67019f04f19f0ffffff49f9f04ff9f04f19f0667ff65459f0c01ff0f",
  "fffff4f1df0f33bf2f019f0c99ff800f90000ff010001060f0f20g12/3001002f2322ffffff0901602f633",
  "3f0014044fd45f441008003f0ffffff2f2722fffffff001400f8ff0223b26001f050011060f1f24fffffff",
  "455453011040f1104ffffff8999edffd9fcf01144445df5ffffff8013f4ffffff0f15f4f3f326f899ccf19",
  "ff4806904805f058049068f4f24ffffffd44d44b049048f4904g19/0f9f4d55d55944904915b35ffffff8f",
  "4d04fbebfff0494481cff4002900ffffff0001068f8fa8ffffff5445543001108f8988ffffff0901f00f41",
  "1f000140444d44144100800320ffffff0f0510f32323f00140018ff01f39911f1f911f11971f1fb1g12/3f",
  "11911f1191g12/1f51911f11d1dfdddd1f51f19f13bfffffff1f1591ff33bfff11d11f9ff1f0f900f23f2f",
  "f111f7ff1f31fffffff45544f01100ff1100fffffff9f161ffd998f01140f45d45f45101f01320ffffffff",
  "9d8ff33322f01150f19ff0ccedcc445f45444546cfcffcffffff5f55557445444f4f44ffffff4d45645ff5",
  "5544454444ff45dccdccc44764ffffff6f6766f76766ff455445cff40029ff001ff12223f60f0ff0ffffff",
  "5445f43001f01f1ff1fffffff901f00f41f00001f0444df41441f08003f0ffffff0f05f0f3f3f2f111f101",
  "8ff0022901021f010201070f0f21ffffff5f4555320101g18/4f4555020141464d45164101f33333ffffff",
  "1ff511f323f3f6454523fff3g120/0f2f0000ff010001064f4f65ffffff5f454fffffff5f5555ffffff090",
  "1600f4110000140444d44ffffff800321ffffff4f4544f3f322f0f140018ff0ffffff2a3f231911170f0f2",
  "0ffffff5c4f45380101ff010fffffff0901f00ff110ffffff4c4df41f4100880320ffffff8f8d8ffb2322f",
  "80150199ff10f29000f1f01010f060f0f20ffffff7767663101000f0100ffffff0f01f00f41108989c8454",
  "d441f4100810ff0ffffff0f05f1fbabaaffffff018ff0"]

/-- Packed bitset 46 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask46 : Nat := sunMask% [
  "f7ffd5ff7g53/5fdfff6ff7fffffff7fffff7fff5ffffffff6ff7f77ff7g376/b9g16/a9g11/7g10/b9g10",
  "/effffff5ffcff9ffffffffefffffcg13/bg139/cfff98ffffffdf9fffcfcff9ffffffdfdfccffffffafff",
  "aaffffff8b9feffffffdffaffbg12/efffeeffffffefefaafbffbbg18/b77fffffffff9f7ff9g18/9g11/9",
  "d7fffbf7ff39f7ff9g26/7ff7g18/8fffff2f7ffff72fffffcfeg19/cfffafffffff4d1fefff7g15/77fff",
  "fd7g10/3f0feff3ffbg13/8ffff0f77fff4fffff1f3ff9fffffff57ff4g11/1ffffff1fbfffaffffc8feff",
  "dg24/1f2g21/85fff8ffffff8f2fffffafa9ffffffd77fc5ffffff9fff99fffffffdffefffff908ffff1g1",
  "2/d7g10/9f3f91g24/67ffe7ffffffffefa8ffffff55ffefffffff5fffa0g12/bfffb8g12/77ffffc7efe4",
  "g30/afffb3ffffffbf2fffff6feg12/7ffffffafffabg38/efefffffffafafe3ffffbbg12/e7fff7f7fff7",
  "ffffffdg12/7ffe7ffffffdfffddg48/dfffdff7fff7g12/efffbfafffff27afffefffag11/eeffffffaff",
  "fa2g12/2ffffaaf2ff3g13/7ffe6ffffff2f6feaffffbbg12/9ffff43f7fff1f0fff1f1ffdffffffff5ffc",
  "g20/5g11/8ff5ffffffffefffdfeffcg35/0g14/9ff8ffffff7f7ff7g24/7ffff65f1ff1g12/cfdfffffff",
  "ff4f1ff0g18/afffbf3fffef0fffff0f0fbg23/efffffff5d5fef3fffffff1g10/7efffc7cfffffffff6f2",
  "fag19/afffb6bfffaf2fbfffff7ffefffffff77fe7ffffffafffaeffffffafbfefffffffffbg15/effff7g",
  "31/dg10/efcfffffffeg57/eg15/efdfcg19/edg10/dg17/ddg22/ddg28/cfffecg11/cg139/1fff0ffffe",
  "ff79fffff9ff9ffffffffdff5g11/0g10/efffdffaffbff1g14/dfe6ffffffffdfeff7fffbg132/ag17/3f",
  "1fffffffff777g27/2fffffbf1fffffffff7fffffe7dfffffffff2f1g21/dfffdfffffbf8fag17/dg27/ef",
  "dfdfefeg27/bg150/7fff7f7g20/dg12/5fffffff9ffffffff97g19/7fff5g10/d5g24/efffab9fbfff9f8",
  "fa8ffffffdddfedg10/9g18/dg14/efffefcfedffffffafaffffbg22/2f7ff3ffafff0f8ffaffffffff7ff",
  "7ffffff0g11/0f5fffffffba8f8ffdffffff7fefffcffff4ffffff2f3ff3fffffbg12/"]

/-- Packed bitset 47 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask47 : Nat := sunMask% [
  "fffff7g58/dg36/7g382/bg17/bg77/bg144/9g17/9g31/bg45/bfbfffbg19/7g10/bffff9g18/dg11/9df",
  "fffbfffff9ffff9g29/7g73/dg23/7fffff7g39/3f7g10/3ffffbfffffff7g15/7ffffff3g11/bg29/bg28",
  "/9ffffff9fffffffffb9g11/5ffffffdffffdg16/b99ffff1g12/dg15/b1g29/7g18/d5g10/dffff5g12/b",
  "fffb9g18/d7fff5g181/7g71/7g142/3g64/7g53/5g17/dg47/5g12/dg11/dffff5g30/dfffff7g35/5dg2",
  "3/7ffffd7g38/bfbfffbfbg207/dg20/dg10/dg41/ddg28/dffffdg11/dg139/5fff1g17/9g11/5g11/5g1",
  "7/bfffff1g17/7g17/bg150/7g11/7g29/bfffffbg11/7g527/3ffff3ffffff3ffffbg11/7ffffff5g11/1",
  "fffffffffbb9ffffdffffff7fffffdffff5ffffffbffff7fffffbg12/"]

/-- Packed bitset 48 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask48 : Nat := sunMask% [
  "fffffdff7g53/5fffff6g20/7ffffffff6ff7ff7ff7g440/dg171/efff9cffffffffdfffffcffdg32/dfef",
  "ffffffffeg15/effffeffffffffeffeffffbg133/8fffffaf7fffff7g39/cf5g39/bf6g21/9ffff2ff7fff",
  "ffffff3f7ffbffffffff7ff6g18/1fffffbfffff9feg27/1f6g21/effffcffffffff6fffffefedffffffdf",
  "7fd5g22/efffffdfdffff5g24/df7ff5g24/6ffff7g18/5g29/bg23/efeff6g116/efefffffffafeffbfff",
  "fbbg46/e7g71/7g12/efffffafffffffeg20/eg24/2fffffaf6ff7g17/6ffffff2f6ffafffffbg12/bffff",
  "63f7fffff5g17/5g23/5g14/5g53/1g14/dff9g42/5fdff5g24/4ffff3g24/7g11/6g35/5f5fff7fffffff",
  "5g27/efeg21/afffbfbfffafffffffff7g13/eg19/efffeg75/dfffffffeg57/eg15/eg23/eg29/dg23/dg",
  "29/efffeeg11/cg143/0ffffeg12/9g11/5g22/eg12/5g17/7g17/bg132/bg17/7fdfffffffff7g29/7g17",
  "/7g17/3g23/dfffdfffffffffeg47/dfdfefeg27/bg269/efffabffffffbfdfb9ffffffdfdffdg44/efffe",
  "fefefffffffafeg27/2f7ff3ffffff2ffffaffffffff7ff7g18/0f5fffffffff8fcffdffffff7fffffefff",
  "f6ffffff2f7ff3fffffbg12/"]

/-- Packed bitset 49 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask49 : Nat := sunMask% [
  "f7fff7g58/dffffff7fffffff7fffff7fff7g11/7f7fff7g617/dffffffdg10/dg18/bg11/9g240/dg23/7",
  "fffff7g17/bg16/bffff3f7g10/3ffffbfffffff7fff7g11/7ffffff3g11/bg29/bg28/dffffffdg10/dg1",
  "8/dffffdg17/5dffff5g24/dffff5g24/7ffff7g18/55g10/5ffff5g12/bffff9g12/77fffff7fff7g30/b",
  "g11/bg22/7ffffffbfffbg49/bffff3ffffbbg13/7fff7f7fff7g19/7fff7g67/7fff7g18/bfffffbg47/b",
  "ffffbbg18/7fff7ffffffbffffbfffffbg12/bfffff3fffff7g58/7g53/1g17/9g42/5ffff5g24/dffff3g",
  "30/dfffff7g35/5dg23/7fffff7g34/bfffb7bfffbf3g18/7fff7ffffffbg198/dg10/dg41/dg46/dg139/",
  "5fff1g17/9g11/5g11/5g17/bfffff5g17/7g17/bg132/bg17/7g11/77g34/bg11/7g413/dg10/dffffffd",
  "dfffdg29/dg60/3ffff3ffffff3ffffbg11/7ffffff1g11/1g10/b9ffffdg17/7ffffffbffff7fffffbg12",
  "/"]

/-- Packed bitset 50 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask50 : Nat := sunMask% [
  "ffffd5g718/b9g17/9g77/bffffbbg186/5g41/7g28/1g12/3ffff9g11/5g11/5ffffff3fffffbffffdbff",
  "ffdg24/3g28/9g16/b9ffffffdffff5ffffffdffffdg17/19ffff9g24/9ffff9g24/7ffff7g18/5g11/5ff",
  "ff5g12/bffff9g23/7g395/d3g16/dg47/7g53/1g17/9g41/7dffff3g24/dffff9g24/7g11/5g35/5g41/7",
  "g27/bfbfffbg283/dg46/dg143/1g17/9g11/5g11/5g17/bfffff1g17/7g17/bg150/3g11/7g29/3g35/7g",
  "310/7g17/7g180/3ffff7ffffff1g35/1g11/9ffffdg17/7ffffff3g23/"]

/-- Packed bitset 51 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask51 : Nat := sunMask% [
  "ffffffff1ff1ffffffff0fe9g32/afe3ff4fffff0fffff4ff5ffdff9ff6fe3ffffffff0ff1fffff3ff0ff1",
  "g140/cg17/cg23/cfffffdg17/efffffeg11/dg35/5fdfffcffcg32/2feeff5f9fffefeg27/0ffeff3fbff",
  "fcffcfffffdfffff7g14/bff9g35/5ff7g11/7ff5fffffdff7ff3ffffffff3fffffbffbff3ff1fffff5fff",
  "fff7f7g11/dffdg35/e6f6fffefcg11/cffcg12/effffcffffffff4ffcefffffbfff9dffffffff1fbfffcf",
  "adffffffdfefdcg18/0f4fe5ffcfbf1f8fcfef6fe7fffffdefffe6ffffff4f1ff4ffffbfffffffcfcg123/",
  "bfffff0f1fffff3fffff4g33/8f0fff6g11/dfcfffffffffefefffffffff3f0g11/9fffffcfffffffff4f5",
  "fffffffff0f0g11/dg21/0f8fffff4fff0f0fffdfcfffffcfffffefffffffff1f0fffff3fffff8fffcfdff",
  "ffffffdcf7fe5ff6fcfcf6ffcffffffdfefcdg18/cfefe4ffffffdfffcfdffff5fffff6g12/df7ff5fffff",
  "fffeffdefefffffffff4fdfffff3g15/dfcg27/3fffffff0fffdf5ff5ffffffef6ff6g14/3ff3ff1ff1efe",
  "ff5g14/9f9fdfdffdffffffffcffdg24/afefbg15/dffdffefebffffffafbffbffbfbbffaffbdg27/ecg10",
  "/ccg24/efffffffffefcfffc5g23/4fffff7fffff6fffffdffffffafbfffff2g17/effeg18/affffa6f6ff",
  "fafafffeffff6ffeff2fffffeffffff2f6ff2ffbffbffffffefefff3ffff7ffffffff1fffff8ff8ffffffd",
  "fcg23/4fffffffff8f0fffdffff5ffdffdefeffag20/effaefffff5ffff5ffffffff9fffff9ff8g30/efff",
  "f8g12/effff7fffff6g12/5f9ff2ffffffff9fffffdffdbfffbfffffa1ffafbf8fffb9g32/0fefbfffbfff",
  "1fdfcfffc5ffeff9effff3ffffffefaffbffffffffaff1cfcff5g125/dffffffff7fffff6fecg10/cdg38/",
  "7ff7ffcffeg29/ecfcff57fffd5g10/eg13/dffffeg18/4ffff57g11/cfffccfffff4ffffeeffffffdffff",
  "cfffff7ffffffcg130/5ffffefff7ffffffff9ffffffffdfccg22/edffdfdfffffcfff5ffdg11/bfffffff",
  "fdfffff7ff3ff5ff0g12/ef7fe7ff6fffcfcffeffffffffdfddg18/cf4fe4ffffdfcfcfcfdfffc5ffcffee",
  "f7fe6ffffffefeff6ff7fffff4ff4efeff79fffff5fdfffffbfff5fdg35/9fffffdfff5fffffdfdfffffdg",
  "15/1f9g11/bfffdfffff9fffffff5ff7ff2fdf4f6fffffffffdfeg27/6f4fdf0f8fdfffffffffcff3ff7fb",
  "7ffffff3ffffbffbffbffcff7eg125/9fffbdcfffadffffafefffeg31/effffcffffbfbfffffdfffecg10/",
  "efffffffcg16/cfffffdffffff2f3fabff3fbf0f1fa9ffffffdfcg27/7g11/cf6ffeffcff8ef6faaffffff",
  "8fafffff3fbfff6ffcdfdffdffffff0f1ff9ffffff0f0ff8ffffffffeffeg18/0f4ff8ffffff8f8fffcfff",
  "fcfffff8g12/2f3ffbg12/efefff"]

/-- Packed bitset 52 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask52 : Nat := sunMask% [
  "ffffffff7g11/4fedg32/efefff4fffff6fffff4fffffdfffffffe7ffffffff6ffffffff7g266/5fffffdg",
  "35/3fffff5fdg33/7fffff3fbg18/7g17/9g35/dg17/dg20/3g145/9dg16/edg30/afffeg25/efffefffff",
  "ffdffffcffffbg133/bfffff2f7fffffbg39/9f1fff6g11/dfcfffffffffeg11/3f0g27/7f7fffffffff1f",
  "7g33/1fafffff6fff1f6fffdfefffffeg15/1f2g26/dffffffff6fffff6ffcg30/cfefe4ffffffdg10/5g4",
  "8/6g23/dfeg27/7g23/efeff6g17/7g26/bfffdfdffdffffffffcffdg24/efeg17/dfffffefefffffffafb",
  "ffbffbfbbg34/ecg10/eg37/cfffc5g23/cfffff7g18/afffffff2g17/effeg23/e6f6fffafafffeffff6f",
  "feffffffffeffffff2f6ffafffffbg12/bffff7ffffffff3fffffeg11/eg23/eg20/5ffffffefeffeg35/5",
  "ffffffffdfffffdffdg30/effffdg17/7g18/5fdg35/afffcg37/0g11/1fffcfffdfffefffeg11/efag155",
  "/7fffffffecg50/7ff7ffcg44/dg24/dg23/cffffdg12/cfffecg10/eeg11/cg143/5ffffefff7ffffffff",
  "9ffffffffdfecg22/edffdfdfffffffffdffdg20/dfffff7ff3g18/ef7fffff6fffcffffeg30/df5ff5fff",
  "fffdfcfffdfffc5ffffffefffe6ffffffffeffeff7g15/9g17/5fdg35/9fffffffff5fffffdfdg21/1f9g2",
  "1/9fffffff7ff7ff2fffcf6fffffffffdfeg29/4fdf8f8g11/cffffffff7ffffffbffffbffbffbg137/dff",
  "ffbg48/dg17/dg48/efffabffbfffbfdfb9ffffffffcg39/efeffeffcfffefefefffffffafag27/2f7ffbf",
  "fffff0ffff8g30/0f4ffcffffffcf8fffcffffcg18/2f3ffbg18/"]

/-- Packed bitset 53 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask53 : Nat := sunMask% [
  "ffffffff9ff9ffffffff4ff9g32/bfefffcfffff2fffff7ffffffff9ffffe3ffffffff4ff1fffffbff2ff1",
  "g140/cg41/cg29/eg53/effdg38/7fdfffefeg27/2fffff3fbfffeffdg11/7g17/9g35/5ff7g11/7ffffff",
  "ffdff7ff3ffffffff3g11/7ff5fffffdg20/dffdg44/dg14/dg17/dffffffff5ffdg10/9dffffffff5fbff",
  "fdffdg10/ddg18/7f5ff5ffdfffff9fffff7ffffffffdfffff7ffffff7f1ff5ffffbfffffffffdg129/cfd",
  "g45/cf4fff6g23/efefffffffff7f7g11/dfffffcfffffffffcfdfffffffff0f4g11/dg21/0f8fffffffff",
  "1f0fffffcg21/1f0fffff3fffff8fffeg10/dffffffff6fcfff6ffdffffffdfefcdg30/dg43/effdefefff",
  "ffffff5fdfffff7g15/dfdg27/7fffffff1fffff5g11/7ff7g14/3ffbff1ff1fffffdg16/9fdffffdg59/d",
  "ffffebffffffafffffffffbbfffffbg29/dg77/5g24/afffffff7g39/affffb6f7fffbg16/3g12/2ffff3f",
  "ffffbffffffefffffbffff7ffffffff7fffffeg11/eg33/bf2g14/defeffbg20/effbffffffdffff5g17/d",
  "g30/eg28/7g12/5g22/dbfffbffffff9ffefbf8g37/4g11/5g14/9effff3g23/1cfcff5g140/6ffdg11/dg",
  "38/7g39/cfcffdfffff5g10/eg37/cffffdg16/effffff5ffffefffffffdffffdg12/cg130/7ffffffff7g",
  "17/dffdg22/efffdfffffffefff5g23/dfffff7g21/eg11/cg15/ddg52/e7g11/7g11/5effff79fffff5fd",
  "g47/9fffffdfff5g29/3fbg15/dfffffdfffffffdfffff6fdf6f6fffffffffdfeg27/7f4fdf5g19/7fffff",
  "ffff7g13/cfffeg371/2g11/2ffffbg30/3f6ffbffffffbfeg14/bg12/2f7ffbg12/efefff"]

/-- Packed bitset 54 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask54 : Nat := sunMask% [
  "ffffffff7g11/4fedg34/e7ffcfffff6fffff7g13/e7ffffffffeff7g314/3fffff7fdfffffeg33/7fbg18",
  "/7g17/9g35/dg17/dg11/bffffffffbg29/7g11/dffdg38/7fffffdg32/dg22/bdg16/adg34/edg16/e7g1",
  "0/e7g11/5ffffbg133/bfffffafbfffffbg39/9f9fffeg11/dg11/eg11/bfag39/3f7g33/1fafffffffff1",
  "f6fffdfeg21/1fag26/dffffffff6fffff6ffdg30/cfefedffffffdfffffdffff5g48/7g23/dfdg27/7g11",
  "/dfdff5g11/7g48/dffffdg11/dg52/ebffffffaffffbffffbbg34/edg36/efffffffffefdfffc5g23/5g2",
  "4/afbfffff3g39/efffff6f7fffbfbfffeg23/3g23/bffff7ffffffff3fffffeg35/6fffffffffbg10/5ff",
  "ffffefeffbg35/5g17/9g30/eg22/7g18/5g37/efffcg37/4g11/5fffcfffdg19/efeg146/dg17/dg50/7f",
  "f7g47/5g24/dg23/4ffff57g11/cfffedg10/efffffffdffffdg143/5g28/edg22/edg10/effffffdg11/b",
  "g17/bg18/eg63/efdfffc5ffffffefffe7g30/9fffff7fffffffbfff5fdg35/9fffffffff5fffffdfdg21/",
  "3fbg21/dfffffff7fffff6fffef6fffffffffdfeg29/4fdfdfcg20/7g17/bg132/bffffdg53/dffffffbg1",
  "0/dg48/7f3ffbff3fffbf5fb9ffffffffdg27/7g13/7g14/bffffffbfbfffffffbg19/2f7ffbffffff0f4f",
  "f9g30/2f4ff9ffffffdfcfffdffffdg18/2ffffbg18/"]

/-- Packed bitset 55 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask55 : Nat := sunMask% [
  "ffffffff9ff9ffffffff4ffdg32/afefffcfffff0fffffcffdffdff9ffffe3ffffffff0ff9fffffbff0ff1",
  "g260/5fffffdg35/3fffff5fdg33/1fffff3fbfffdg32/9g35/5ff7g14/5fffffdff7ff3ffffffff3g11/3",
  "ff1g26/dg47/cg11/cffdg12/effffdffffffff4ffdefffffffff9dffffffff1fffffcffdffffffdfefddg",
  "18/6f7fefffdfffdf9fdfefefe7fffffdefffe7ffffff5f1ffdffffbfffffffcfcg123/bfffff0f9fffff3",
  "fffff4g33/8f0fff6g11/dfcfffffffffefefffffffff3f1g11/9fffffcfffffffff4fdfffffffff1f1g11",
  "/dg21/0f8fffff4fff1f0fffdfcfffffcg15/1f0fffffbfffff8fffcfdffffffffdefffffff6fffefeffdf",
  "fffffdfefcdg18/cfffe5ffffffdg10/5g32/effdefefffffffff5fdfffff3g15/dfdg27/7fffffff1fffd",
  "fdff5g26/3ffbff1g27/dffffdg59/dffffefffffffaffffbffffbffffffbdg28/dg10/ddg36/dffff5g23",
  "/dg26/bfffff3g39/affffb6f7fffffffffeffff7fffff3g12/2ffffbffbffbffffffefffff3ffff7fffff",
  "fff1fffff8ff9ffffffdfcg33/9f0fffdffff5ffdffdefeffbg20/effbg11/5g17/dg30/eg17/effff7fff",
  "ff7g12/5g34/9ffafffcffff9g32/0fefffffffff1fdfcfffe7fffff9effff3ffffffefaffbffffffffbff",
  "1cfcg146/dg11/dg44/dg33/efeffffffffdg24/dg23/cffffdg12/cfffedfffffdffffefffffffdffffdg",
  "12/cg130/7ffffffff7ffffffff9ffffffffdfcdg22/efffdfdfffffcfffdffdg11/bffffffffdfffff7ff",
  "bff5ff1g12/eg11/cg15/dg35/cfdfffe5ffffffefffe7g23/5ffffff9fffffffdg47/9fffffdfffffffff",
  "dg23/1f9g15/dfffff9fffffffdfffff2fff4f6fffffffffdfeg27/6f4fdf1fffdfffffffffcfffff7ffff",
  "fffff3fffffffbfffffcfffeg184/dg17/dg35/dg12/7fffffff7fff5f5fffffffffdfcg27/7g11/cfefff",
  "ffdfffffffefffffffefeg11/6fffffdfffffffff0f9fffffffff0ffff9g30/2f4ff9ffffff9f8fffcffff",
  "dfffff9g12/2f3ffbg12/efefff"]

/-- Packed bitset 56 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask56 : Nat := sunMask% [
  "f7fffff77g11/4f6dfffffffdcfcfffcffffffff7ffffffffef6fff5fdfff6ffff54fcff5df4ff7ffe7fff",
  "fffff6ff7f77ff7g373/1ff73g16/69g22/5dfffffffdffefffff5fffdffffdffddffdf4fffffeg15/7g13",
  "5/efffbcffffff9fffffffff6dg12/bg17/8fffefefff7g11/779fff0fefff66ffffffcffff4ffff37g132",
  "/afffffag15/eg15/cfffcg11/99dfffeg11/cfcfffffff8g13/bfeg21/bffff2777ffff7ffff3f7ffbg11",
  "/effeffffffff7ffffff3fefffffffff3f6fff7f6ffef7eg15/3f6g22/5fffcffffffd76fffffffecg18/d",
  "fff75ffffffcd6fefffff5fdfffffddff57ffff7g43/67g22/ddefff3fffff5g35/55ffffe7fff6g13/7ff",
  "f7g24/bfffffffcfedffffffffcffdffffffafffag15/dfdg17/bfffefefffffffafeffbffffbbg13/5fff",
  "ff77ff7ffffffff7f7dg10/efff7fffdfffddg14/7f7fffffffcf7f45g23/df77ff7g12/efffffafffffbf",
  "eg17/efee3g17/7fff6f6f7fffaf6fff67ff66bfeffff7ff66ffffff2f6ffafffffbg12/affff22f7fff3f",
  "7fffafeg14/c3f7g17/6g15/7ffff5bfefffefeff6g31/3fff0ffffff57dfffffdff8g12/7g17/4g11/6fd",
  "fff77fff757dg15/4ffff2g18/d7ff7f7fffffdfefff6fff7g13/7f4fff6fff7fffffff5d4f7f6fffffff5",
  "fff4fff5ff7ff7ff7g10/efeg21/afff3fbfffaf3fffffff7f2g11/ef3fffffag11/efffeg13/ef7g45/e5",
  "ff7fffffffff4fffffff7dg22/77g25/55f77ffcfdg38/5ff7fffffffdg17/ddg22/4fffff7fff7fffffff",
  "cdffef75ffffe7ffe6g11/cf7ff77g133/1fff0f7ffeg12/9g10/ecg11/4g10/6ffffffffbfffffffffdg1",
  "0/66g13/7fff3g17/eef7fffd75fffefdffeg14/5fffcfffc6ffffffdd5f7fffffffefdfffddff45ffffef",
  "efff66g11/ef77g15/9fffff77ffff37ffff7fdg15/7g23/7fffff7bffff55ffff55dg15/1g23/9bfff9ff",
  "fff7d7efffefefffffffffdfcffdbfeg23/dfffcfcfffffffffdfcffff7fff7ffffffbffffbfbfffbg258/",
  "6f7fa39f7fff2f5f28ffffffddcffd7f7g21/7fff7fffffffcf6ff69fcfefefefe6ffffffafeffffb7f7g1",
  "9/2f7ff3ffffff2f5ff8g18/1g11/0f5fffff5fff8fdfff5ffff43fffffeffff6ffffff0f7ff5fffffbg12",
  "/"]

/-- Packed bitset 57 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask57 : Nat := sunMask% [
  "g23/dg40/dg14/5ffdff7fff7g11/7f7fff7g418/dg17/dg17/dg162/cffffffdfffffffffedg30/8fffeg",
  "19/dfffffeffffeffffffeffffeg258/bffff277g10/3ffffbg11/eg11/7ffffff3g11/3g29/3g24/5fffc",
  "ffffffdfffffffffedg18/dffffdfffffffdg10/dg59/6g35/5g35/55ffffe7fff6g42/bg29/ag53/affff",
  "bfffffbg13/7fffff7fff7g11/dg10/efffffffdfffddg55/7fff7g12/efffffafffffbg21/eeg24/effff",
  "fag18/7ffe6ffffff2ffffafffffbg12/affffa2fffff7g22/eg48/effff6g35/0g17/8g30/7g11/6g11/d",
  "g17/4ffff2g30/dfffff6g35/5dffffeg18/7fffff7g10/eg23/afffbfbfffaf3g29/ag11/efffeg62/dg8",
  "0/dg38/7g10/dg41/5g24/dffffe7fff6g11/cf7g137/1fff0ffffeg12/9g10/eg12/4g10/effffffffbg2",
  "0/e6g13/7fff3g132/bg17/7g47/7bg10/75g16/3g23/9bg10/dfffffeg59/dg17/bffffffbg267/bbffff",
  "fbffffbg72/bffffffbg22/2ffff3ffffff2ffff8g18/1g11/0g11/8g17/effff6ffffff0ffff5fffffbg1",
  "2/"]

/-- Packed bitset 58 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask58 : Nat := sunMask% [
  "ffffffff7g11/6feg33/efefff7fffff6fffff7fffffffefffffefffffffffeg403/eg35/eg23/efffffeg",
  "15/7g139/bg17/eg35/eg23/bffffffeg11/effffbg259/7f7fffffffff3f7g17/eg15/3fefffffffff3f6",
  "fffffefffffeg15/3feg35/6ffffffffeg30/efefeg67/6g25/efff7g47/effffeg52/eg59/bfffffeffff",
  "fffaffffbffffbbg46/eg37/efffeg49/afffffffeg17/efff7g23/ef7fffaf6fff6fffffffeg15/3feg21",
  "/bfffff2f7g11/eg14/eg20/6g15/7g11/efeffeg53/ag12/7g17/6g17/7g23/7ffffeg32/efffeg19/7g1",
  "7/6g11/7fffeg23/efeg155/6g59/7fffffeg93/6g17/efffefffffffeffffeg11/eg148/eg12/bg10/eeg",
  "22/eg29/eeg17/bg18/efffffff7ffffffffeg14/7g17/7fffffffffefffffffffefffffefefffeeg11/ef",
  "f7g15/bfffff7g11/7g17/7g35/7g23/3g23/bg17/eg47/eg40/bg258/7f7fbbff7fffbfffbbg12/7f7g35",
  "/7g21/bfffffff7g21/2f7ffbffffff2f7ffag30/2f7fffffffffefffff7ffffeffffffeffffeffffff2g2",
  "3/"]

/-- Packed bitset 59 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask59 : Nat := sunMask% [
  "g22/eg35/eg14/7fffff7fffff7g17/7g377/3g242/bg17/eg35/eg23/bffffffeg11/effffbg259/77g10",
  "/3g35/3g11/3fffff7ffffff7g16/3g24/7g21/eg102/67g71/7ffffe7fffeg42/bg83/affffbffffbbg13",
  "/7fffff7g26/eg37/efffeg26/7g28/bg21/eg25/efffffafffff67ffeg11/efffffff3g23/bffffbaffff",
  "f7g22/eg36/7g11/effffeg31/3fffbffffff7g10/ag30/6g11/6fffff77g22/7ffffeg19/7g58/eg11/ef",
  "fffff7g16/eg29/bfffaf3fffffffffag31/efffeg13/eg168/7g52/7g17/effffff7ffffe7fffeg11/ef7",
  "g137/3fffbf7ffeg12/bg10/eg23/effffffffbg20/eeg13/7fffbg35/eg52/eg11/eeg11/eg18/bg11/7f",
  "ffff7g54/7fffff7g16/3g23/bbg64/eg299/7fffffbg83/bffffffbg22/2ffffbffffff3ffffag30/2g17",
  "/7ffffeffffffeffffeffffff2g23/"]

/-- Packed bitset 60 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask60 : Nat := sunMask% [
  "ffffffff7g11/cfedg32/efefff5fffff6fffff4fffffdfdfffffe7ffffffff6ff7ff7ff7g394/eg35/eff",
  "fffdg11/dfffffdfffffeg155/bdg16/edg30/8fffeg23/bfeffffeffffffeffffeffffbg133/bfffffag4",
  "7/dfdg15/dfcg21/bfeg27/7f7fffffffff3f7ffbg11/eg18/3fefffffffff3f6fffffeffeffeg15/3f6g2",
  "6/dffffffff6ffffffffdg42/dg10/7g48/6g23/dg53/effff6g50/dffdffffffffdffdg50/efefffffffa",
  "ffffbffffbbg35/dg10/eg37/cfffc5g29/7g18/afffffffeg20/eg18/7fffff6fffffaf6fff6ffff6ffef",
  "fffffff6ffffff2f6ffafffffbg12/bffff72f7fffff7g41/6g15/7ffff5ffffffefeffeg35/5g14/dff8g",
  "30/6g11/6fffff7ffff7ffdg15/5ffff2g32/efffeg35/df4fffefffffff5fffcfffdg19/efeg21/bfffbf",
  "bfffafffffffff7g13/eg19/efffeg13/ef7g59/eg59/dfffffcfdg67/dg23/dg17/cfffefffffffeffffe",
  "g11/cg143/5ffffeg12/9g10/ecg22/eg18/dg10/e6g17/3g132/9g17/7fdg39/7fffff7g29/1g23/9g13/",
  "efffefefffffffffdg31/dfffcfcg11/cg15/bg273/bbffffffbfdfbbffffffffdffdg44/dg15/bg29/2f7",
  "ff3ffffff2fdff8g30/0f5fffffffffcfdfff5ffff4ffffffeffffeffffff2f7ff7g18/"]

/-- Packed bitset 61 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask61 : Nat := sunMask% [
  "fffdc1ff7fe7fffdf7ff4fedg32/afe7ff4ff5ff09f9ff4ffffffff7ff6fe7ffffffff0ff9fffbf3ff0fe1",
  "g260/4dffffcg11/4ddg21/0fffff599fff4fdg27/0fffff3fffff4fdfffffffaffff8afbffbg11/8g11/6",
  "g18/ef6fffaf6ff4afeff9fffff5ff6ffeff6ff6ffffffbf3g11/3ff0ffeg123/8ff98cffbfbfff99feffc",
  "fedffffffffcfccg20/8fef9fd99d9f8bcdefeffeffffffefefefffffffdf8ffcfffbbfffdfddcfcg123/0",
  "fffff2f3fffff2fffff4feg31/8f0fef6g11/5fcdff7fffffef67efffffff3f0fffffffbfff11efff8fff0",
  "ffff0ff7fffff01f61f1ff9ffffffff5ff4g18/0f8ff50f49f50f09f5cfcdfcfff7f7g12/1f0g11/8fff8f",
  "dfff8ffff8ffffffff2ffe9fafa8ffffffdf6fc5g18/cf6fe4df6f948fffc1fffff5ffffffff7fffffffff",
  "9f3ff9ffffffff2fd1afafffffffff6ffff7ffffffff6ffcffffff5f6g27/1ffdf4ff21g14/ef67f6g15/3",
  "f3ff39ffafafffaffbb3af3ff7ff01ffff5ffdffffffdfcdf5g24/8fc99dffffffdf5fffff6fffff6fefff",
  "ffffafaffbffbbbbff2bfb9g27/ecg10/e6g33/dcdcffff4g18/dffffcfffff7fff5cfffffff6fffffff3f",
  "ffff2g17/effeg18/3ffff62f6bf6ffffffeffffe7f77f7fff7f7ffffff2f6ffaffbbfbffabfeafafff3ff",
  "bf2ffffffff1bf7ff0ff8ffffffdf4dg22/8ff4ffffff9f0bf15ffdf5ff7ff7ffeffeg14/bfffffc9f8bff",
  "ffffffdf5fffff7ffdff7ffdffdffffff7ffff7g24/5ffdf54fddf56fffff7ffff7effff7ffffff4ffffdf",
  "fffffffdff5ffdfff4ffbcf7fffefffabff4fffeg31/4f0fef7fffffff13cf4fffffff6fffeff7ffffffff",
  "6f2g11/8fcfcf8fff6fffef7f7feffff5ff6f7g11/7feg19/efdfefffddffff55cfef5dffffffffeg20/7f",
  "fffddcfffdffffffdefffffffff5df7ffffecffffffff4fc4g33/dfdffffffff6ff6ff7ff7ffffffef4ffd",
  "g10/eeefcfffaff9e8fffffffffbfe8g11/dffffcg18/8ffffc9ff9ffffffffcffffcffffffefffeefffff",
  "f9ffff8fffbbffff9f98fffff1ff9917fffffff13ff9f3fb9g36/1fdf951f13f1ffffff7f7ff7g12/3f3ff",
  "bff37bfff13d1ffdffffff9c0ffbfefff73f7fffff9ffffffff5dc4g22/e5ffdbdcfff1c1ff5ffdg20/dff",
  "fff33f3ff99d8ffffffefffee6f7ff7ff65f6cffffcffffff7fdddg19/6f6fe6ffffff5fc7c55ffff5ffff",
  "feg12/6feffeff77ffff4fd4ffffff9ff9ffffbff7ffffff1fdff9ffffff7g25/8ff41fc9f4ffffff5fcff",
  "47ff7f6ffeff6ffffff1f8ffcfff3f3ffbff1dfafff1ff993ff3fb3ff2ff7g12/5f6dd5g24/4f4dd50f01d",
  "1ffffff7f67f7ff7ff7ffffff3ffffbff33f3ffc5d5ag135/b7fffff7g41/dffff97g11/dg11/7g11/dg10",
  "/d5g12/afbfabffb9ff9f9fb9ffffffdfcfedg24/cff9fcffffffcfcdfcffeffeefefefffffffafaffffff",
  "bffffb9f9dfdfff0ff9ff2f3ff3fffff60ffff8ffffffff7g21/0f4ff49ff9fc8f8ff94f4ff47f67feg12/",
  "2f3ffbffbbfbffffffcf8fff"]

/-- Packed bitset 62 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask62 : Nat := sunMask% [
  "ffffddg11/7g44/cfffffcfffffcg11/eg11/cffdfffff7ffcg263/dfffffdg13/dg21/bfffffdfffffdg2",
  "9/9g13/dg12/9g17/9g38/eff5ffeff9fffffdffefffffeff7g154/bcffffffff9fffffcffdffffffffdfc",
  "cg22/efffdffdffag17/efefffffffffaffeffffffffdfdg133/efffffffefffffcfeg33/bfeg13/7feg11",
  "/efffffffff7f8fffffffbfffdfeg12/0ffffffffafff3fbff9g11/4g18/2fbfff2feff5afefffffeffcg1",
  "8/3fag11/eg14/8ffffffffaffeffafa9ffffffdfffc5g22/effffff58ffff9fffffdg18/9fbff9fffffff",
  "fefdg13/6g13/effcffffff7g34/dg18/efeffeg44/efffffdffdffffffdfdff5g36/dfdg21/efeg11/eg4",
  "3/eg37/eg39/eg141/9ff7ff8ffdffffffffdg35/8fff5ffff5g32/cg14/5g14/dffdg11/7g29/7dfdff7e",
  "g11/effff7ffffffcffffdffffffffdg15/7fffefffefff4fffeg31/5fffefffffffff9fff4fffffffefff",
  "eg11/7fbg11/cfcg25/6g49/dfffefdfffffffffeg25/dfdg21/dfffffffeg57/eg15/eg15/eg42/eg18/d",
  "g29/efffeeg11/cg143/0ffffeffffff7fffff9ffffffffdff5g22/efffdffcfffff1ffdffdg20/dffffff",
  "ffbffdg147/1fdfffffffff7g29/3g13/dg21/1fbg25/dfffffbfffbg15/dg29/6fcfff0f8g27/bg15/dg1",
  "92/7g11/dg11/7g11/dg10/dg133/2ffff7fffff60g35/0g10/effffff4fdff4ffeg15/2fbg21/"]

/-- Packed bitset 63 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask63 : Nat := sunMask% [
  "g11/7ffffffff4ffdg32/aff7ffcfffff0ffbffcffffffff7ff6ff7ffffffff0ff9fffff3ff0ff1g260/5f",
  "ffffdg13/dg21/3fffff5fdfff7g29/1fffff3fffffdg32/9g11/7g26/7ffffffff9fffff5ff7ffffffff7",
  "ffffffff3g11/3ff1g130/ddffffffffdfffffcffdffffffffcfccg22/efffdfffffdfddffeg13/effffff",
  "fffdffcg14/cg123/9fffff2fbfffff6fffff4g35/2fff6g11/5fcfffffffffef6fffffffff3f1g11/9fff",
  "ff8fff7ffff7ffffffff0fff1f1g11/5ff4g18/0faff50f4fff0f0fffdfcffcfffff7g12/1f0g11/8fff8f",
  "dffffffffdffffffff6fffdfefecffffffffefcdg18/cf6fe5ffffffdfffedfffffdg18/df7ffdffffffff",
  "effdefefffffffff6g25/eg27/3fffffff2g38/bff3fffafafffffffffafffffffdfffffdffdffffffdfcf",
  "fdg60/affffbffffbfffeffb9g28/dg11/7g34/dfdffff5g18/dffffdfffff7g20/bfffff2g17/effeg18/",
  "3ffff76f6fffffffffeffffeff7ff7g12/affffaffbffbffffffafafffbg13/1fffff8ff9ffffffdf4g33/",
  "9f0ff17ffff5ff7ff7ffeg17/bfffffeffbg11/5ffffffffdfffffdffdg42/cffff7eg10/7g12/dg13/dff",
  "fffdfff7g13/afff4g37/2fef7fffffff1fcf4fffffff6fffeg11/6f2g11/9fffcf8g137/5fffffffecfff",
  "fffff4fc5g44/6ff6g12/ef6g14/eefefffbffffdg24/dffffcg18/8ffffd9g11/cffffcg10/eeffffff9f",
  "fff8ffffbfffffff8g130/7ffffefff7ffffffff9ffffffff5fc5g22/efffdfdffffff1ffdffdg20/dffff",
  "f7ff3ffdff8g12/effff7g22/dg19/efffe7g10/c5dffff5fffffeg12/effffeg11/4ffffff9g17/3g37/b",
  "fffdfdfffffffff5g23/1f9g15/dg19/2g15/df6g27/4f4fdf0f8fdfffffffff6fffff7fffffffff3fffff",
  "ffbfffffcfffag135/b7g47/dffff9g12/dg35/dg126/1fffff2fbffbffffff0ffff9ffffffff7g21/2f6f",
  "fdbg11/4ffffcg18/2f3ffbffbffbffffffefafff"]

/-- Packed bitset 64 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask64 : Nat := sunMask% [
  "fffffdff7fefffffffff5ffdg32/efefff4fffff4fffff4g13/e7ffffffff6ffffffff7ff4ff5g260/dfff",
  "ffdg13/dg21/9fffffdfdg33/bg26/bg17/9g11/7g26/7g14/dg11/7g20/7ff5g126/afff9cffffffff9ff",
  "fffcfedg32/8fefffdfbfffag15/efffefffffffdfbffcffffbg133/8fffff2f7fffff3fffffcg33/cf0g1",
  "5/5fcfffffffffefefffffffff3f2g11/dfffffffff8ffff2ff7fffffffff1f3ff9ffffffff7ff4g18/0fa",
  "fff2f6fff0f6fffdfeffcg18/1f2g11/eg14/dffffffff6fffffefedffffffdf6fc5g20/6fefffffdfdg10",
  "/5g18/df7ffdffffffff6ff5g12/6ffff7g18/5feg27/bg23/efeff6g44/bfffffdffdffffffffcffdg36/",
  "dfdg11/efefffffffafaffbffffbbffeg32/dg10/e7g36/cffff5g18/dg10/7g12/eg13/2g17/effeg24/6",
  "g11/effffeg11/7ffffff2f6ffafffffbffefffffffffbffff2ffffffff1fffff8ff8ffffffff4g23/cg15",
  "/5ffff5ffffffffeffeg20/eg14/5g14/dffdg42/4fffff6g23/4g13/dff5g16/efffafff4g35/5f0fef7f",
  "ffffff1fff4fffffffefffeg11/efag11/cg143/5fffffffeg57/eg15/ef6g26/eg24/dffffcg18/cg17/d",
  "ffffdg10/eeg11/cg143/0ffffefff7ffffffff9ffffffff5fe4g22/efffdg11/dffdg26/7ff3ffdffdg11",
  "/eef7ff7ff6fffcffffeg32/7fffffffffdfcfffdffff5g18/efeffeff7fffff4ffdffffff9g17/5fdffff",
  "fffff7g25/dfff7g11/5fdg21/1fbg21/dfffdfff7fffff2g15/df6g27/6f4fdf0f8g11/eg15/bg13/cg14",
  "0/7g52/9g12/dg11/7g23/5g12/efffabffbfff9fdfb9ffffffdfcg39/cfeffeffefffefefefffffffafag",
  "14/dg12/2f7ff3ffffff0ffff8ffffffff7g21/0f4fffffffff8f8fff4ffff4g18/2f3ffbfffffbg12/"]

/-- Packed bitset 65 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask65 : Nat := sunMask% [
  "ffffddff7ff7fffff7ff5ffdg32/afffff4ff5ff0bf9ffcffffffff7ff6g11/0ff9fffbf3ff8ff1g260/5g",
  "17/7fdg21/bfffff5fffff7g29/9fffff3fffffffdfffffffafffffeg16/8g30/efefffefeffcafeff9fff",
  "ffdff7fffff6ffeffffffff3g11/bffcffeg363/8fffff2f3fffff6fffff4g35/2feg13/5fcfffffffffef",
  "6fefffffff3f0fffffffbfff9fefff8fff7ffff2ff7fffff0bff3f9ff9ffffffff5ff4g18/2faff52fcbfd",
  "afcbffefcffcfff7f7g12/3f0g11/8fffafdfff9ffff9ffffffff2ffe9fafa9ffffffff6fc5g20/6fecdff",
  "ff58fffc9fffffdffffffff7fffffffff9f3ff9ffffffffafd1bfafffffffff6g25/eg27/7fffffffbg41/",
  "bfffbfbfffeg13/dfffffdffdffffffffcffdg60/efeg11/efffdg27/ecg10/e6g34/cdcg38/7cg127/bg1",
  "3/1ff7ff0ffdffffffff4g23/affdffffff9f0fff7ffff5ff7ff7g20/bfffffcffdg11/5fffff7ffdff7ff",
  "dffdg11/7g24/dffff5effff7eg10/7effff7ffffffcg13/dfffffdfff6ffbefffffefffabff4fffeg31/4",
  "f2fefffffffff1bdf4fffffff6fffeg11/6f2g11/8fcfff8g145/eg11/cg77/efefffffbffbg11/bfe8g16",
  "/cg18/8ffffc9ffbg24/eeffffff9ffffcfffbbffffffd8fffffdfffdf7fffffff7fffdffffdg36/5fdff5",
  "df5ff5g24/7f7fffff7fffffdff5ffdffffffbe6ffffeffffbf7fffffdffffffffdfd5g22/e5ffdffcfff3",
  "f5ffdffdg20/dffffff3f7ffdffcffffffefffee6f7ff7ff6ff6g14/dfdg19/6f6fe6ffffff7fc7c57ffff",
  "7g18/6feffeff77ffffcfd4ffffff9ffbffffbff7g11/bg32/aff49ffbfcffffff5fcff4fffffeffeff7ff",
  "ffff5feffcffffffffbff1dg13/7fbfff3g17/6fdg25/4f4fff0f83g10/67ffff7fffffffff3fffffffbbf",
  "fffffdfag184/dfffff7g11/dg34/ddg126/9fffff3f3fffffffff1g13/7g21/3f7fffbg11/5fdfffff77g",
  "14/3f3fffffbfffffffffdf9fff"]

/-- Packed bitset 66 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask66 : Nat := sunMask% [
  "5f7f556ffe760f0ef06f2e72ffffff8f8a990f0a30ffffff4f4eff0f2f9f1f8f1fff0ab15fdedf6f6ef71f",
  "1bf95ffff50f0a100ffab0ffff124f0b916f6e7f1f931f0f06f0g12/0f02020f0241ffffffcfcefc0f220f",
  "ffffff8f82814fc64cffffff5f131dffffff0f02f00f1230ffffff2f22237f3bb33fb3331f17f11f3bd1ff",
  "ffff3f931f3f333bffffff5f57f51ff3ff1f1f5fff9f957g11/1f1f591ffbff1f13111ff339fff7111f171",
  "1df5f551f93115f17f19f3b71g12/1f1fd1g12/9fbb9f1f1f151f7391dfff5d7f77f71f13195ff3115f13f",
  "13f3333ffff133f33332f0b0f4ff6010f86f10f2af1ffffff0f02011f0203ffffffdfeefd0f220fffffff0",
  "f02814fc6fd6f7fe79f1b191ff7310f02210f02affff601cfcedd0f0f040f9f000fcff04f4f4fffffff1f0",
  "f101f2f40ffffff5f4ff40faf8fff1f00ff4f814fcf4c6f6fe63f1f191fff118f1f0f0f0f20ffff002f6f2",
  "3g240/af4f228f9f24ef2ff28f0f70ffffff9f0f2f8f0f21ffffffef4ff4ff2f2f8f8fa99f1fbfcfcf6cg1",
  "2/9fff318f0f218f0f22ffff30ff8fad2f2bf2ffb3f22f2ff23f2bf2ffffff6f23f22f23f2ffffffefeffe",
  "2f23ff2ffff3afabfb6fe7feefeffe7f7fff3ff3fbafabfeaf23f2ffffff2f73f38f8a8f2fb2a26f2efa9f",
  "1bd1g15/200ffffff4f56f44f664f0fff100f02a14fc6cc6fffe63f13193ff3111f17111f4220fff7110f0",
  "201af2eaa2fb2aa2f26fa3f3bffffffff2f22ea2f22aaffffff7f66feffffff2f2fab3f33bb6fe6eeg12/7",
  "ff3bf2f22af6ff2aafff7aeff22ab8fda8f8fdba88feef8cfcbd8ffffff8fcaf8cfca88g18/9fdf998fca8",
  "9efeeeeefeeeebfdb9f9ffb998fca989fcaacfffeaa8fca894f4efffff6f66f66f64f4ef4ffffff4f46f45",
  "f57f5ffffff4f46f44f66ff4f4ff4cfdefdcfc6ff7f77f75fd7fd5ff7f5g15/6f4ffffff0ffa00ffffff0f",
  "06f00ffa50ffffff0f22001f0202ffffff5f46f42f222f0f0f00ff02afcfceccffffff1ff3195ff755ffff",
  "ff0f0222fff6080f06010f0f040fff06ffffff0f0f44ffffff0f4f2f4f0f04ffffff5f4ff41fbf1f0f0f04",
  "2f0f8f6fff6e6f6fe61f1f9d1fff17ffffff0f0f24ffff8c0f0f05af0af08f92f0ff06f0af2af0ffffffaf",
  "02f0g12/cf46f48f22ff8f0ff2aff2f1dfc6fcef66f69f33f99ffffb8f0af08fa2f0fffef09f1ff3ffffff",
  "4fd6cf4f46f56ffe67ffffff6f6e674f4f45ffffff4f46f54f664f4fff454fcfc56ff66fff66e75f57dddf",
  "ffdd4f4755ef4665ffff457f46450f0ff00f9f12ff6ff44f4f54ffffff0f0f103f2f33ffffff4f4ff41f2f",
  "1f0f0f500f0f91dfcfdc6f6ff61f9f191fff110f0f108f2f30ffff10ff4fd5ffffffdfffc8bffffa9ffac9",
  "ffffff9ffa889ffaf8fffffffffefe9ffa9f9fff88g18/9ffb99fffffffffa889ffab8ffff889ffef9ff8b",
  "888ffa8c8f8ffa8f8ad8ffffffafaaaa9fdb9fffffffcfeffc9faa8f9f8f888f8b89efceceefeeee9f9b99",
  "dfffddaf8a8f8ffaa8ffff999f9f89ffffff4fd6cc4f46f01f5bd1g12/9f5391ffffffcfcefc4f66cf1fdf",
  "b18fca89g12/1f53991ff395ffffff0f42affffff00f42810f0b060f93041f17ff0f0f4fffffff2ff326ff",
  "2304ffffff4f47ff0f230f0f0f044ff7f54fc7fc6f67e61f13ff1ff3158f070f0ff324fff7040f03850fca",
  "484fd2402fc7f00fef50ffffff0fc25f3fd351ffffff4fc6fc6fe66f0fcf501fd3d14fc6cc6ff6e6ffd7d9",
  "1ff3512fe2f20fc260fff6407ff3732ffa002ff200ffffff3ffa60ffffff2ff2002ffa01ffffff6ff6f42f",
  "f21f2fff202ff2f16ff64ceffeee7ff319bffb117ff6442ff224fff604affa89cfcfcccfdeccdfdffdcfce",
  "ccffffffcfceccefeefeffffffcfceffcfeecfdfdfddcfcfcdffffffefeffedfdfdfdfffddcfcecdefeefe",
  "fffecccfcecdaf0a2g13/2f0a6fffffff2f022f2f022fffffff6f46ffafbaaf2f8f2f2f06af6ff6efff66f",
  "f3f133f3ff33f3f133f3f122ffff67f2f023g13/0f16ff0f1a48ffffff0f12084f1208ffffff4f56fc0f32",
  "0f0f1ff80f12894fd64cffffff3f333f5ff75d2f3a2f4f566ffff6a80f12092faa220f9f002f0ef0ff1b51",
  "ffffff0f0af2ff0af0ffffffefcefc0f2a0f0f0f84ff1bb94fee4c6f6ee65f3b9f1ffb110f0bf00f0a20ff",
  "ff114f4e451f1f715f9f5f5f9ff11f1ff1ffffff1f1f715fff51ffffff5f5ff53f3fff9f9fd99f9fd95fdf",
  "5d7f7ff7ffffff3fff735f1f591f1f71ffff559f1f51"]

/-- Packed bitset 67 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask67 : Nat := sunMask% [
  "5f5f556ffe760f0ef02f2a72ffffff8f8a990f0a10ffffff4f4eff0f2f1f0f0f1fff0a914fde5f6f6ef71f",
  "1bf95ffff50f0a100ffa30ffff100f0b116f6e7f1f931f0f06f0g12/0f02000f0201ffffffcfcefc0f220f",
  "ffffff0f02814fc64cffffff1f1319ffffff0f02f00f1230ffffff2f22233f3b333fb3331f17f11f1b51ff",
  "ffff1f131f3f3333ffffff5f57f51ff3ff1f1f1fff1f917fff7fffffff1f1f191ff3ff1f13111ff331fff7",
  "111f13115f5f551f93111f17f11f1b51g12/1f1f11g12/9fbb9f1f1f111f13915ff75d7f77f71f13191ff3",
  "111f13f13f3333fff7113f33330f0b0f0ff2010f06f10f0af1ffffff0f02010f0201ffffffcfcefd0f220f",
  "ffffff0f02814fc6fd6f7fe71f13191ff3110f02010f022ffff601cfcedd0f0f000f9f000f0ff04f4f4fff",
  "ffff0f0f100f0f00ffffff4f4ff40f2f0fff1f00ff0f814fcf4c6f6fe61f1f191fff110f1f0f0f0f20ffff",
  "002f2f23g240/8f0f208f9f20af2ff28f0f70ffffff8f0f2f8f0f21ffffffcf4ff4ff2f2f8f8fa99f1fbfc",
  "fcf6cg12/9fff318f0f218f0f20ffff30ff8fa92f2bf2ffb3f22f2ff22f2bf2ffffff2f23f22f23f2fffff",
  "fefeffe2f23ff2ffff3afabfb6fe7feefeffe7f7fff3ff3f3afabfa2f23f2ffffff2f33f38f8a8f2fb2222",
  "f26f21f1b51g15/200ffffff4f56f44f664f0fff100f02814fc64c6fffe61f13191ff3111f13110f0220ff",
  "f7110f02012f2aaa2fb2aa2f26fa3f3bffffffff2f22aa2f22aaffffff6f66feffffff2f2fab3f33bb6fe6",
  "eeg12/3ff3bb2f22af2ff2aafff7aaff22ab8fda8f8fdb888fcef88fcbd8ffffff8fcaf88fca88g18/9fdf",
  "998fca89efeeeeefeeee9fdb9f9ffb998fca989fcaa8fffeaa8fca894f4efffff6f66f66f64f4ef4ffffff",
  "4f46f45f57f5ffffff4f46f44f66ff4f4ff4cfdefd4fc6ff7f77f75f57fd5ff7f5g15/6f4ffffff0ffa00f",
  "fffff0f06f00ffa50ffffff0f02000f0200ffffff4f46f42f222f0f0f00ff028fcfceccffffff1ff3195ff",
  "755ffffff0f0220fff6000f02010f0f040fff04ffffff0f0f44ffffff0f0f0f0f0f04ffffff4f4ff41f3f1",
  "f0f0f040f0f8f6fff6e6f6fe61f1f1d1fff15ffffff0f0f24ffff8c0f0f058f0af08f92f0ff06f08f0af0f",
  "fffff8f02f0g12/cf46f48f22ff8f0ff08ff2f1cfc6fcef66f69f13f99ffff98f02f08f02f0fff6f09f1ff",
  "1ffffff4fd64f4f46f56ffe67ffffff6f66674f4f45ffffff4f46f54f664f4fff454f4fc56ff66fff66e75",
  "f575ddfffdd4f47554f4665ffff455f46450f0ff00f9f10ff4ff44f4f54ffffff0f0f102f2f33ffffff4f4",
  "ff40f2f1f0f0f100f0f91cfcfdc6f6ff61f1f191fff110f0f100f0f30ffff10ff4f55ffffff9fff88bffff",
  "a9ffac9ffffff9ffa889ffaf8fffffffffefe9ffa9f9fff88g18/9ffb99fffffffffa889ffab8ffff889ff",
  "af9ff8b888ffa888f8ff88f8ad8ffffffafaaaa9f9b9fffffffcfcffc8faa8f8f8f888f8b89cfceccefeee",
  "e9f9b99dfffdd8f8a8f8ffaa8ffff999f9f89ffffff4fd6c40f46f01f5bd1g12/1f5391ffffffcfcefc4f6",
  "6cf1f5f918fca89g12/1f53991ff391ffffff0f42affffff00f42810f0b040f93041f17ff0f0f4fffffff2",
  "ff326ff0304ffffff4f47ff0f230f0f0f044ff7f54fc7fc6f67e61f13fd1ff3150f030f0ff324fff7040f0",
  "3050fca400fd2400fc7f00fcf50ffffff0fc25f1fd351ffffff4fc6f42fe26f0fcf501fd3d14fc64c6ff6e",
  "6ffd3591ff3512fe2f20fc260fff6403ff3732ffa002ff200ffffff2ffa40ffffff2ff2002ff201ffffff6",
  "ff6f42ff21f2fff002ff2f16ff64ceffeee3ff3193ff3116ff6442ff220fff600affa89cfcfcccfdeccdfd",
  "ffdcfceccffffffcfceccefeefeffffffcfceffcfeecfdfdfddcfcfcdffffffefeffedfdfdddfffddcfcec",
  "defeefefffecccfcecd2f0a2g13/2f0a6fffffff2f022f2f022fffffff6f46ffafbaaf2f0f2f2f02af6ff6",
  "6f6f66ff3f133f3ff33f3f133f3f122ffff67f2f023g13/0f16ff0f1a48ffffff0f12080f1208ffffff4f5",
  "6fc0f320f0f1ff80f12894fd64cffffff3f333f5ff75d2f322f4f566ffff6080f12092f2a220f9f000f0ef",
  "0ff1b51ffffff0f0af0ff0af0ffffffcfcefc0f2a0f0f0f00ff1b914fce4c6f6ee61f1b1f1ffb110f0bf00",
  "f0a20ffff114f4e451f1f511f9f5f1f1ff11f1ff1ffffff1f1f511fff51ffffff5f5ff53f3fff9f9fd99f9",
  "fd95fdf5d7f7ff7ffffff3fff731f1f511f1f71ffff551f1f51"]

/-- Packed bitset 68 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask68 : Nat := sunMask% [
  "g18/7fbg15/3fbff3g26/bbfb7g29/3ffbb3ffffbfffbfbg36/73fbbf7ffffffefefffbfffefffffffffb3",
  "bbefffeg25/2ff3bbffffffafe7af7ffbfbffffffbfbffbffbg13/7f3ff33bg12/bg13/bfb7g30/3ff33ff",
  "ff77fbfb73g121/3ffb3g13/ag15/67bffbag13/2fff2fffffffeffbab6ff7g18/bbffffff6ff7g14/3fff",
  "feffffffbffff3ffeg14/7bfaff6ffffff7ffff7ffbfffffbfffffeff36feffeffeg14/bffffffafaffbg2",
  "56/2affffafeffff6efbf7g11/6fffff63ffffffeffff6ffbf2fefbfffffbfbfefff6g18/bffffffffbf3f",
  "ffff3fffbfaf7ffffefffffeefaff33fbg14/63fb7f3ffffffefefff2g13/abg32/ag11/bff3ffffffafff",
  "ffaaefaffaffbg18/722ffffff7ff7f77fff7f6fffffffffbfffefeeg16/bbffffff7ff7f3fff73feff76f",
  "bfffafffffffafaffbbg17/bfabaag18/efafffffffffefeg27/effbbbffffafffafag18/eg17/effeffeg",
  "24/efefffefefeeg34/efefefeg12/effe7fe7g20/7ffffffff7ff7g59/7g11/b3bfffffffff7ffffff7g1",
  "6/333fffffffff7f7g16/bg34/33ffff73ffff7bg21/bg17/bfffffffff7ffff77fbfff7fffffffbg33/7f",
  "bg11/bg14/eg23/7g26/efffeff7f7ffe7feffe7g20/efeg25/efffffff6fff7g11/6f7fef6fffffff6fe7",
  "ffefffefffffff6fffefeff76ffff7g22/ef7fffff6ffff77ffffffaffffbafffff7ffff7g11/76ffbf33g",
  "28/bffffffeg16/bbffffffffbfbg24/ebffffabg16/efffffeg12/bfffbg64/bffbfffffafaffaefag13/",
  "eeg17/ebfbfefffefffefbbebg30/bffbfbg10/eg13/eff7ff3g17/bff3g14/6fffff3fffffefffbg23/bf",
  "ffffff6ff3bfffffffaff3bffffffeffffaeffffffffaf6g11/6effa3a6fffffffff7ffffbf2fffag11/ef",
  "feffeg13/bg10/3bfffffbfffb3ffbffbeaffffeeaffffaafeg15/bffbg13/eefffeg10/bfbefeg37/eg13",
  "1/eeffffeeg29/eg12/eg11/efffeg31/eg15/effffb3g13/6fef7g13/3fbb3fffffff6fefffefbfbfbfaf",
  "ffffffff6ff7ffffeg21/3fb33ffff77fffa3bg13/bfbg19/7f7fbf3bffffff7g11/bfbg39/7fff7ffffff",
  "fbfbfbg135/bff73fbg13/777fff77g12/3fbg15/7fff7g25/3fbf77ffffffffbfff"]

/-- Packed bitset 69 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask69 : Nat := sunMask% [
  "g107/7g47/7g14/efffffffeg57/e7eg346/7g19/eg11/7g17/7g17/7g14/eg295/6fffffeffffff6g16/7",
  "fffffeg12/6ffff6g47/7fffff7g24/7g17/7g14/eg17/eg61/eeffeg25/eg12/7g53/7ffff7g11/eg107/",
  "eg141/eg36/7g59/7g181/7g101/7g26/effffff7f7g32/eg25/eg23/7fffffeg65/7fffff6g261/effeg1",
  "7/eg17/effffefffefffffffeg179/eg11/eg11/7fffeg12/7ffffff6g46/7g11/7g19/eg40/eg53/eg137",
  "/eg59/eg99/eg11/eg48/7ffffeg37/7g71/7g150/7g16/77g84/"]

/-- Packed bitset 70 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask70 : Nat := sunMask% [
  "g102/7ffbf3ffffbfffbg128/bg339/7g378/2ag11/6efbg19/eg15/bf2fffbfffffffffeg22/bg36/efef",
  "f7bfbg33/eg13/eg33/eg14/3g12/aaefeffeffbg19/eeg12/7fff7f7g13/effeg16/bbffffff7ff7f3fff",
  "73ffff7ffbfffafffffffefefffbg19/efeeg18/efefffffffffefeg27/effbffffffafffeg20/eg20/eff",
  "eg24/efeg43/efffeg14/effeffeg106/7bfffffffff7g89/3fffff73ffff7g22/bg33/7fbfff7g41/7fbg",
  "11/bg14/eg50/effffffff7fff7fefff7g22/eg25/efffffffeg21/eg13/efffefffffff6fffeffff7g41/",
  "7fffffffaffffbafffff7g59/eg16/bbffffffffbg147/effffeeg47/eg65/eg41/6fffff3fffffeg27/bf",
  "ffffff6ff3g24/aeg10/eg18/eg14/bf2fffag11/effeg16/bg10/3ffffffbffff3ffbfffeaffffeeeffff",
  "eg36/efffeg53/eg137/eeg29/eg12/eg11/efffeg31/eg73/bfffffag12/7g28/b3fffff7fffffbg64/bg",
  "53/bg141/bg37/bg15/7g29/7fbg11/bfff"]

/-- Packed bitset 71 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask71 : Nat := sunMask% [
  "g68/bbfbg33/bf3ffffffffbg363/3ffbg14/bg35/3g14/bfbfff7g19/bg388/aaffffaffffff6ffbg19/e",
  "g17/efffbfffffbfbg24/bffffffffbfbfffffffffbg14/effeff73g16/6g18/3g13/eg45/bg15/eaffaff",
  "affbg19/eg13/7fffff7fffffffffbfffeffeg16/bbg24/bfffag12/bbg19/eg23/ag42/bbbffffeg42/ef",
  "feg73/eg21/effeg93/7g148/bg33/7fbfff7fffffffbg35/bg11/bg38/7g26/effffffff7ffe7fffff7g2",
  "2/eg25/efffffff7g21/eg71/eg17/bg59/bg23/bfffffffffbfbg31/bg104/bffbg10/ag16/eeg18/bfff",
  "eg11/ebg33/bg144/eeg10/eg15/eg17/bfafffag11/effeg16/bg10/3bg10/3ffbffbeafffffefffffabg",
  "39/eg10/bfbffeg37/eg137/eg59/eg52/bbg13/7feg35/bfbfffefffffffff7ff7g35/7fffffbg16/bg47",
  "/bg53/bg137/bff73g35/3fbg15/7g31/bg11/bfff"]

/-- Packed bitset 72 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask72 : Nat := sunMask% [
  "g107/7g62/eg54/7g10/e7g107/7fffff7fffff7g227/7g19/eg32/eg32/7ffeffeg299/6g35/6g80/eff7",
  "g32/eg17/eg62/effeg26/efffffffff7f7g20/effeg27/7f7fff7fffff7g40/effeg32/eg41/eg134/eff",
  "effeg33/7g59/7g23/7g89/7g11/7g55/7g137/7g32/eg66/7g65/7fffffffefffffefffff7g59/eg59/eg",
  "23/eg92/effeg35/eg197/eg29/efffffffff7g22/effeg39/7fffffffefffffefffffeg56/eg176/eg29/",
  "eg128/eg54/7fffff7fffff7g259/7g102/"]

/-- Packed bitset 73 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask73 : Nat := sunMask% [
  "7f7ff77g11/7ffff3g30/3f2g11/6ff7ffffff7f7fffffbffbffffffff6ff77ffbf3ffffffff3bg126/bff",
  "ff777fff7fffffbg29/7f7fffbg31/bg10/77fff7fffff77ffff7ffff7ff7ffffff7f77ffbffb73g30/bfb",
  "bffffffff7ffff7g14/bfffffffff7f7fffffbbfbfffff3ff37ff2f3f7f6ff77fefffff3ffbg18/eg15/3b",
  "6fffffffefffffeff7ff7f7ffffffbfffff7ff6fffffef73ffffff6g371/23afbf2fef7ff7fffff3g16/ef",
  "ffffffeffff7ffbf6g13/efffeg17/77ff7f7feg10/3g14/bff3efefff3ffff7g24/efefff3ffbffffffff",
  "efefffffffffefeg15/efefffef23f3ffffffff73g11/7b3fffffffffbfbg27/7f7ffff7g16/7g13/bfff7",
  "77fffffffff3f3fff7b3fff7ffbfffabefffefefefffbffbg16/efeg31/efefeg25/efffffffffafffefff",
  "efffefffffffefeg23/eg27/efefffffffffefffeg13/efefffffefffffffefffefffff7ffffffff7g11/7",
  "g30/7f7g21/7f7fffffffff7g29/efff67g12/7ffb73g14/efeg13/7f6f6g13/efeg14/bg21/76bffeg125",
  "/effffff7f7ff67f7g53/7fff7ffffe7g16/7fffffeff7ffffffff7fffffffffeff7efffffffefff67g24/",
  "6f67g16/efe7fff76fff6feg13/efff77fff7f7fffff7ff67g140/bfffebg30/bffbg26/bffbfbg10/efff",
  "fbffffffeg19/efffffaffbfbg24/efffffbfbbffffffffeg19/bffbffffffeg16/bffbfffffffff6ff7ff",
  "6f67ff7g35/7f7fffffffffefeg15/bfffff7ff7ffffffff6f77g10/6fff3fbf37fff327ffffff6fff7g17",
  "/efffffffefffff3f3b6g13/eff7g11/bff7fff77ef7fff7ff3f7ffff67ff33ffefffefefffefefeg33/ef",
  "ffffffefeg19/efffeg13/eg15/eg133/eg11/efffeg15/eg17/efefffffffefffeg31/efeg65/6fffffbb",
  "g17/7fffff7ffffbbfffff7g10/3bfffff7fffff3g16/7ffffffb6bg27/7ffff3b6g11/effff76ffffffff",
  "fbbfffff77fff7f6fff77fffff7efff33g122/3f3f7f7fbf7f7fffff3g29/7f7fff3g21/7fff7g15/7fff7",
  "f7fffffffff7fff3fff"]

/-- Packed bitset 74 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask74 : Nat := sunMask% [
  "g105/bf3fffffffffbg143/bg100/7g11/77ffffff7g43/7ffff7g44/77ffffff7fffff7g29/eg17/6g16/",
  "7g17/7g18/6g371/2bffff6fef7ff7g22/efffffffeffff7ffbf6g13/efffeg18/7ffffffeg25/bff3efef",
  "ff3g29/efefff3g13/eg11/eg21/efag11/73g12/b3g39/7f7ffff7g34/777g15/7b3fff7ffbfffaffffff",
  "fefefffbffbg16/efeg31/efefeg25/efffffffffafffefffefffeg33/eg27/efeg47/efffff7g51/7g25/",
  "7g43/6g16/b7g17/eg17/eg52/76g129/effffffff7ff67f7g53/7fff7ffffe7g25/7g22/efffffffefff7",
  "g25/6f77g18/e7fff76fff7g181/eg89/eg19/efffffeffbg26/efffffbg11/eg46/bg18/efefff7g35/7f",
  "7fffffffffefeg21/7ff7ffffffff6ff7g10/efffffff3fffff27g10/7g17/eg15/3f6g35/77fffffffff3",
  "f7ffffefff33ffefffefffffefefeg33/efffffffefeg53/eg165/eg17/efffffffffefffeg31/efeg65/6",
  "fffffbg18/7g17/7g10/bbfffff7fffff3g16/7g79/7g21/3g123/3f3f7f7fbfffffffff3g35/3g21/7fff",
  "7g31/7fff3fff"]

/-- Packed bitset 75 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask75 : Nat := sunMask% [
  "ff7ff7g17/7g44/6ff7ffffffff7fffffbffbffffffff6g17/3g127/bg16/bg67/bg22/7fffffffff7ff7f",
  "fffff7fffffbffff3g30/bfbfffffffff7ffff7g26/7g14/bff7fffff3f7ffff7g30/eg15/3f6g16/7ffff",
  "7g31/6g371/23g11/7fffff3g16/eg15/bf6g36/7ff7f7g12/3g17/bffefff3g29/efefff3g13/eg11/eg1",
  "7/efffef6g11/77g122/bfffabefffffffeg59/efeg25/efffffffffafffefffefffefffffffffeg23/eg2",
  "9/efffffffffefffeg15/efffffeg11/eg14/7g11/7g30/7g35/7g47/7ffbf3g30/7fff7g53/7g136/7f7f",
  "feff7g53/7fff7ffffe7g16/7g17/7fffffffffeff7ffffffffeffff7g24/6f7g19/e7fff76fffffeg30/7",
  "g267/bg104/6ff7ff7feg39/7f7g11/eg15/bfffff7ff7ffffffff6f7g11/efff7fff77fffff7ffffffeg2",
  "1/efffffffefffff7fff6g16/7g14/7ffff7ffffff7fffffffff67ff7fffffffffeg41/efffffffffeg19/",
  "efffeg163/eg11/eg19/eg131/6g24/7g10/bg17/7ffffff7fffff7g58/3f6g27/bfffffff7fff7f6fff7f",
  "ffffffefff3g123/bf7f7f7fffff7fffff3g35/3g21/7fff7g31/7fffffff"]

/-- Packed bitset 76 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask76 : Nat := sunMask% [
  "fffff7g17/7g32/2g11/6g11/7g17/6ffffffffbffffffff3g144/bg103/7ffffff7f7fffffff77g42/7ff",
  "ff7g24/7f7g17/77g58/3g18/7ffff7g12/7g390/23afbf2fff7ff7fffff3g24/efffffffbf6g36/7ff7f7",
  "feg25/bffbffefff3g29/efefff3g13/eg11/eg17/efffef3g11/77g12/b3fffffffffbg36/7g34/777g15",
  "/7b3g10/abefffefffeg59/efeg25/efffffffffafffefffefffefffffffffeg53/eg27/efeg17/eg14/7g",
  "11/7g30/7g25/7g93/7fff7g52/77bg137/7ffeff7g53/7fff7ffffe7g48/efffffffefff77g24/6f6g17/",
  "efe7fff76fff6g15/efff7g12/7ffeg261/affbg26/efffffbg41/eg16/bg12/6fffff7f6g39/7f7g11/eg",
  "21/7ff7ffffffff6f7g11/efffffff77ffff67g10/7g35/6g36/7g16/efff7fffefffefefffeg37/efffff",
  "ffffeg37/eg149/eg95/eg67/6fffffbg18/7g17/7g10/3ffffff7fffff7g16/7g36/7ffff3f6g35/7fff7",
  "f6fff7ffffff7efff37g122/bfff7f7fbf7f7fffff3g29/7f7fff3g21/7fff7g15/7fff7f7fffffffff7ff",
  "fbfff"]

/-- Packed bitset 77 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask77 : Nat := sunMask% [
  "7fffff7g11/7ffff7g47/7g29/77ffff7fffffffffbg143/bg35/bg53/77fffffffff7fffffffff7ffffff",
  "fff77g42/7ffff7g26/7g14/7ff7fffff3f7g16/bg18/eg15/3f6g16/7ffff7g31/6g371/2bffffffeffff",
  "7fffff3g16/efffffffeffff7ffbf6g17/eg17/77ff7f7feg28/3efefff3g29/efefff3g23/efeg17/efff",
  "efeg11/77g122/bfffafffffffffefffbffbg52/efeg25/efffffffffafffefffefffeg33/eg27/efeffff",
  "fffffefffeg15/efffffeg11/eg14/7g11/7g30/7g25/7fffffffff7g33/7g16/b7g17/eg17/eg52/76g12",
  "9/effffffff7ffeg56/7fff7ffffe7g22/eff7ffffffff7g21/efffe7g24/6f7g19/e7fff7eg30/7g264/e",
  "fffffeffbg26/effffffffbffffffffeg65/6fefff7g35/7f7fffffffffefeg21/7ff7ffffffff6g13/eff",
  "f7fff7ffffff7ffffffefff7g17/efffffffefffffff7f6g16/7g14/7fff77g16/67ff77g14/efeg33/eff",
  "fffffefeg19/efffeg195/eg27/efffeg31/efeg65/6fffffbg18/7g35/7fffff7g58/7f6g11/efffff7g1",
  "7/7fff7feg11/efff7g123/bf3f7f7fbfff7fffff3g35/3g21/7fff7g31/7fff3fff"]

/-- Packed bitset 78 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask78 : Nat := sunMask% [
  "7ffff76ffff6ffafff6feg15/6feff6g14/afbf3fafffffabfbffffffffeff7g12/2fabbafffbb2ffffb2f",
  "fabf3g123/bfbffbfbbffbfffffbg47/bg24/bffffbbbbfffbbbffffbbffbg123/2fffff6g11/2g17/7ff7",
  "g14/2g11/aff7ffeff7g14/3ff7ff3g14/7g368/afffa2afbfa6ff6ff6bf2g19/e7g14/2fafafaffbfffff",
  "fefefeeg12/bfffb3af2fafff3fbfffffb2ffag11/bffaff2ff33f2g11/6ff26f67f6g12/2fffff2ffffba",
  "fabffefeffeffeffeffffff3ffbffbfabffffafffffffffaf73f3affbffafbfa2ff2ffabfbg19/e6g12/ef",
  "6fefbffff3affbebffefeeg15/7b3bf3fbbfffffffff7b3af23f3afffaa2fffaaff67fa3f7g11/6fef6f67",
  "eeg18/6feffb7f73ff6ff7eeg12/7ff3bg10/3bafff7afff67ffeg16/eg14/effeefefeeg24/efeg14/eg1",
  "2/efeffefffffeffffeeefeg23/7g11/7ff6ff77f7g12/7f7g15/eff7g17/7g17/7f6g126/bfffffbg13/2",
  "g11/6fff7f6ff7g12/3fbfff7f6ff73f2g11/6ff7ffffffbg13/2ff7ffffffbf2fffeffff7fffff7ffe7f7",
  "ffeg14/7g24/efeff7eff7f7ffe7ffffe7f7g12/eg10/7g18/6fffefffefff6fffefffffffffeff76f6fe7",
  "g12/6f6fef7ffff7ffffe76ff7efff67f7g12/6feg13/e7ff67g10/bfbfffffffff7g17/7g17/7fffff3ff",
  "fff3g25/bfffbfbfffbfbfffffffff7g20/bbfffeg11/eafffffeg23/bg33/bfbg10/aafffffffffbefeff",
  "feffffffaag15/eag18/bfffffbffffaaffbebg11/eg12/affbaffffbbaffffbbbffffbffffff6fffffff6",
  "7ff3f7g17/77g14/6f6fff3ffffbafeffbg18/3ff3g10/73bffffffbef6ffffffba6ffffa6ffb7ffffffeg",
  "11/e7ff67e6g14/afafff2ff6fff7f7ffeffeg15/3b7ff6ffffff3b6ffffaeff6ff72fffea6fffe2ffe7f2",
  "g21/7f7g12/6fefef6feff23ff3f3fffffffff7f6g12/2febfafff3f7ffffe2fffffffffbe2fffff2g10/e",
  "g12/bfffff7g23/bfffffffff7eefffffefffffffffbffffffeefff3f6fffff7fffbfbffffffefffeeg20/",
  "efefefeffeg12/efefffffffffefefefffffffffeffeg12/efffffffeffefffffefffffffffbg16/2g11/6",
  "fffff67g16/bfffffafffffaffffff7ffff67g11/3ffff3bffff33fffff7fffffbg16/37ffff7g17/77g16",
  "/3fbfff3ffbff33fbfff7g17/7ffff7fffff77fffff7ffff33fbg120/3fffff7fbfffffbfff3g13/7g21/3",
  "f3fffbg11/7fffffff7fffffffff3fffff7f3fffff3g11/bfff"]

/-- Packed bitset 79 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask79 : Nat := sunMask% [
  "g14/efffffeg41/afffffabfbffffffffeg17/bbfbfffbf2ffffffffag363/3g17/bg35/3g35/3g393/aaf",
  "fbfaeffeff6ffeg35/bfafffag11/effeg17/3ffafefffbg11/ag11/bfffffaff33fbg14/2g18/3fffff3f",
  "ffffffabffffeffeg12/3ffbffbfabg14/bff7g12/eaffaffaffbg50/bffeffeg15/7b3ffbfbbfffffffff",
  "7fffff7ffffffaag11/abg43/eg14/eg27/bfaffffeg24/eg17/eg71/effffffffeg38/eg18/7g38/7g17/",
  "7g148/bg33/7fbg11/bg35/bg11/bg38/7g35/7ffe7ffffe7g48/efffefff7g53/7g23/7g31/bfbg83/bff",
  "fbfbg37/bg80/bg23/bg13/ag16/eag18/bg15/ebg24/bffbeg13/bg19/e7ff3g35/7fffff3fffffffeg21",
  "/7ff7g11/3g10/efffffffeeffffeeffb7ffffffeg11/eg21/bfefffag11/effeg15/3f7ffeffffff3feff",
  "ffefffffffbfffeafffffaffeffag40/eg12/bg24/bfeffbg10/eg137/eg59/eg183/bg47/bfffffbg47/b",
  "g123/3fffffffbfffffbfff3g35/3g17/7g17/3fffff7fbfffffbg11/bfff"]

/-- Packed bitset 80 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask80 : Nat := sunMask% [
  "fffff7ffffffffafffffeg35/ag11/eg29/affffffbfbffffffffaff3g360/2fffff6g11/3g77/3g383/af",
  "ffa3afbfafff7ff7ff7g35/3feg36/7ff3g29/bfffffaffb3f2g33/3g13/eg11/eg15/bfafffffbg11/77f",
  "3fffbffffffe3fffffbg40/eg11/eg22/7f7g15/7b3fff7f7fffffbaffffbffeffbg98/efffeg67/eg27/e",
  "feg13/efffeg57/7g205/3g47/7g11/7g35/7g14/7ffeff7g53/7fff7ffffe7g48/efffefff6g51/e7fff7",
  "efff6g15/eg16/7ff67g144/eg89/eg10/bg13/bag35/bg41/ag16/bfffffbffffff6fffffff6fffff7g33",
  "/7f6g11/eg21/7ff7g10/73g10/6ffffffbe7ffffe7ffbg43/eg36/7fffffffff3ffffffefff7ff7efffef",
  "6fffe7fffff7g36/7fffeg37/6g16/7g10/e7fffff7g10/eg52/7eg28/7fffffff7g146/6g35/bg18/7g17",
  "/7ffffbfffff3ffffff7g22/3fffff7g35/3g36/7ffff7fffff77fffff7ffff37g122/3fffff7fbfffffbf",
  "ff3g35/3f7g15/7fffffff7g15/7fffffffbg11/bfff"]

/-- Packed bitset 81 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask81 : Nat := sunMask% [
  "fffff7fffff7ffafffffeg35/afffffafffffabfbffffffffeff7g14/affbfffbf3fffff6ffag363/2ffff",
  "f6g11/ag35/6g11/ag23/bg389/afffa3afbfafffeff6ffeg35/afeg15/effeg12/bffff7bfbfffffffbff",
  "ffff2ffag11/bfffffaff33fbg14/2g18/2fffff2ffffbafafffefeffeffeffeg12/bfag15/aff7fffffbf",
  "fbffff3ffaffabfbg35/efeffffff3affbebg21/7b3bfbfbbfffffffff7f3bfa3fffffffb3ffffbffe7fag",
  "14/eg27/7ffffbfff3ff7ff7feg15/3g11/bfbfffffffff7ffeg31/eg65/eg13/efffeg243/bg19/ag11/e",
  "g33/3fbg14/7g20/bff7ffffffffefffeffff7fffff7ffeff7ffeg14/7g29/7effff7ffffffffeff7g46/e",
  "fffefff6g35/6feg15/6fffffffeg15/7feg13/efffeg145/eg11/eg77/eg10/bg13/aag16/eg18/bfffff",
  "bffffeg30/bffffffffbfffffffbbg11/6fffffffe7ffbg35/6fefff3ffffbafeffbg18/7ff7g11/3bffff",
  "fffefeffffffbe7ffffe7fff7g18/e7g22/effffffefff7f7g21/3f7fffffffff3f7ffffeeffffffefffef",
  "6ffff7ffeff6g36/6fefef6ffff67ffff7g24/7feg14/6fffffffffbeffffff7g23/bg29/bfffffffff7fe",
  "fffffefffffffffbffffffeffff7f7fffff7fffbg34/eg33/efffefffffffffeg173/b7g46/bffbffb3g41",
  "/7ffffbbg122/3fffff7fbfffffbfff3g35/3fffffbg11/7g23/7fbfffffbg11/bfff"]

/-- Packed bitset 82 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask82 : Nat := sunMask% [
  "7g13/efff6feg20/eg26/eg11/eg24/bf3ffffb2ffag126/bg311/7g17/7g390/abbfbfaffffff6bfbg19/",
  "eg15/bfeg13/eg22/7g32/bffeffeff73fag17/effeg12/2g13/eg11/efffffffff7g13/eg12/3g12/bbg8",
  "1/7f7g15/7b3fff7ffafffabffffffffeffebg19/efeeg30/effffeg27/bfbffffafffffffeg16/eg20/ef",
  "feg24/efeg43/eeffeg57/7g205/bg33/7fbg59/bg17/e7f7g53/7fff7ffffe7g25/7g22/efffffff6g21/",
  "eg29/effff7g41/7g10/bfbg127/bfffeg89/ebfffffffffbg13/eeg35/bg11/eg46/bg20/e7ff7g35/6g1",
  "1/efeg21/7ff7g11/3g10/effffffbbfffffaeg28/eeg14/bfeg18/eg15/7f7fffffffff3f7ffffaefffff",
  "fafffebffffeeffeffeg36/efffeg46/bffffffeg138/eg26/effeg12/eg11/efffeg33/eg35/eg35/bg18",
  "/7g17/7g10/b3fffff7fffffbg118/bg123/3fffffffbfffffffff3g35/3fbg15/7g31/bg11/bfff"]

/-- Packed bitset 83 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask83 : Nat := sunMask% [
  "g36/bffffbg29/7g35/7ffffbbfffbffffeg12/7g20/bfbbffffffffefeffeffebag13/efe7eg25/eff7g1",
  "0/a7fffffffbfffffffff7fffffbg17/bbbg15/bg13/7g33/7fffff77ffff7ffffff7g10/7ffffff7g48/7",
  "g45/7ffffff3fffffeffffff7fffbg17/bag16/b2g11/eg22/73g10/7ffffff2bffffffefef6effffeeg26",
  "/effeg14/efeg12/7efef6eg16/7fffffffefefffffffeg251/2bffffffeffff6efbg19/efffffffeffff6",
  "ffbf2g13/efff6g17/33ffffffeg25/bffbefeff7ffbg27/efeffffffbg10/efffffffffefeg12/7ffffff",
  "ffefeg12/3g12/bbg27/bbbfffffffff7f7ffff7g16/7g17/733fffffffff7f7fff73bfff7ffafffafffff",
  "ffefefffbffbg14/bfebaag30/efefeg25/efffffffffafffefffafffag12/eg20/ebfag24/efefefefefe",
  "eeg25/efffffffabffebffffeffffffffeffeffeg35/eg70/2ag15/bg17/baag15/bag11/eg22/777fffff",
  "ffff7fffff72bffffffffbfbg15/bf7g30/7ffbfbg17/7g35/bfffbfffffafffffbffaffe7g55/7fff7fef",
  "fe7g13/bffffffffeff7fffffbg16/efffffffefffeg17/eg10/7ffffffefffffffefffe7fff7eg28/7f7f",
  "ffffffff7ffffeffeffbfbaffeff7ffff7g15/afbbffffffffeff6ffeg20/eg16/33ffffffffeg11/eg25/",
  "eg18/eg15/bbg53/efffffffffeffeffffffefeffeeffbg31/effabffffffffefefffefeg38/bffbg13/ef",
  "eg45/efffffffefffeg22/7bfffffffeff7g14/bfff3fffffaeffffffefbf6g16/bafffffffeff7ffffbb2",
  "g13/eff7feffeg13/37ffffffefffffffffefffb3ffafefeaffffeeeffffeg18/bffbfbffffffeffffeffe",
  "feg19/eg23/efefffffffeg137/eeg26/effeg14/efefffffffefffeg31/efeg33/eg29/efe7ffffbbg14/",
  "eff7g17/7g11/7fffff7fffff3g96/7g145/bfbf7g13/bfbg55/7g17/7g21/bfff"]

/-- Packed bitset 84 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask84 : Nat := sunMask% [
  "g71/7g35/7g14/eg12/7g32/efeg51/eff7g10/e7g17/7g55/7g33/7fffff7fffff7g119/7g107/7g16/ef",
  "feg32/eg32/7g30/efeg267/effff6eg29/effff6g41/7g36/efeff7g30/efeg17/eg33/eg14/7g53/7f7g",
  "57/7fffff7g14/efeg23/effeg60/eg13/eg20/eg20/effeg24/efeg53/eg11/effeg35/eg161/7fffffff",
  "ff7fffff7g61/7g68/eg68/7fffffffff7g22/eg33/eg32/7g14/eg50/7ffffeffeffffffffeff7g20/eg1",
  "1/eff6g41/7g20/eg44/eg80/efffffffffefeffeeg34/eg12/eg65/eg53/eg35/eg68/7g65/7ffffeffef",
  "fffffeffffeg263/eg128/eg54/7g11/7g362/"]

/-- Packed bitset 85 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask85 : Nat := sunMask% [
  "g71/7g35/7fffffffffbg137/7g41/bg47/7fffff77g11/7g17/7g48/7g52/7g35/eg16/b6g11/eg34/7ff",
  "ffff6g371/2bffffffeffff7g22/efffffffeffff7ffbf2g13/efffeg17/77ffffffeg25/bffbefeg33/ef",
  "eg27/efeg12/7ffffffffefeg12/7g122/bfffafffffffefeg23/efeg31/efefeg25/efffffffffaffffff",
  "fefffeg33/eg27/efefffffffffeg165/7g35/eg17/eg52/76g129/efffffbffbffe7g55/7fff7ffffe7g2",
  "2/eff7g30/efffeg28/7g14/efffe7fff7eg28/7f7g154/eg34/bbg53/eg19/efffffeg38/bffffffffeg4",
  "6/bg18/eg53/eg35/eg17/bfff3g13/efff7g17/efffffffefffffffbb2g13/eg21/7g17/efffb3g14/eg3",
  "5/efffffffefeg19/eg33/eg165/eg17/efefffffffefffeg33/eg65/efffffbg18/7g17/7g17/7fffff3g",
  "96/7g145/bfbf7g71/7g17/7g21/bfff"]

/-- Packed bitset 86 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask86 : Nat := sunMask% [
  "g71/7g35/7fffffbg147/bg169/7g45/7g23/bg83/7g379/bffffffeffff7eg29/effff7ffbg15/eg22/7f",
  "fffffeg28/befeg33/efeg17/eg33/efeg12/3g13/bg39/7f7g41/7fffffffff7f7fff7fbfff7ffbg11/ef",
  "efffbffbg16/eg33/efeg27/eg13/efffeg37/eg27/efeg47/eg144/bg73/7fffffffff7fffff7g10/bg50",
  "/7ffbg59/bfffffeg11/e7g55/7fff7fffff7g22/eff7g30/eg32/7g19/7fff7g55/bfffff7g35/7g198/e",
  "fffffeffbg34/bfffffffffeg46/bffbg15/eg53/eg35/eff7g65/7ffffbg38/7g20/b3ffafeffbffffffe",
  "g265/eg27/eg35/efeg65/efffffbg18/7g35/7fffff3g242/bfbg113/bfff"]

/-- Packed bitset 87 in the quad geo6r10pos x certificate. -/
noncomputable def certificateQuadGeo6R10PosXMask87 : Nat := sunMask% [
  "g71/7g35/7g14/eg12/7g89/7g10/eg18/7g89/7fffff7fffff7g17/7g55/7g45/7g107/7g16/eg35/eg32",
  "/7g30/efeg267/effff7eg29/effff7g41/7g36/efeg33/efeg27/eg23/efeg12/7g134/efeg23/eg63/eg",
  "55/eg27/efefffffffffeg25/eg240/7fffff7g61/7g68/eg12/7g55/7fffffffff7g22/eff7g30/eg32/7",
  "g14/eg38/7f7g29/7g35/7g41/7g146/efffffffffefefffeg47/eg65/eg53/eg35/eg35/eg29/eg83/eg6",
  "5/eg199/eg27/eg37/eg65/e7g65/7g362/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R10PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R10PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R10PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R10PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R10PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R10PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R10PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R10PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R10PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R10PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R10PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R10PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R10PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R10PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R10PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R10PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R10PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R10PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R10PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R10PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R10PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R10PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R10PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R10PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R10PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R10PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R10PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R10PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R10PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R10PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R10PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R10PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R10PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R10PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R10PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R10PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R10PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R10PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R10PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R10PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R10PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R10PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R10PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R10PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R10PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R10PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R10PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R10PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R10PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R10PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R10PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R10PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R10PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R10PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R10PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R10PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R10PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R10PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R10PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R10PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R10PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R10PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R10PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R10PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R10PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R10PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R10PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R10PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R10PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R10PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R10PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R10PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R10PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R10PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R10PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R10PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R10PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R10PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R10PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R10PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R10PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R10PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo6R10PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo6R10PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R10PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R10PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo6R10PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo6R10PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [22329, 40775, 29814, 9126, 127017, 22369, 54811, 75473, 75512, 246903, 130263, 127154, 22509,
    100625, 83523, 109545, 83134, 91419, 50211, 48218, 9227, 143008, 258488, 152978, 172730,
    55089, 27622, 9213, 91458, 27575, 98387, 30989, 50848, 219445, 111877, 75703, 50909, 111520,
    80245, 214909, 31111, 22737, 214809, 50800, 28021, 89267, 209118, 242983, 75932, 76318,
    120115, 185080, 210837, 80359, 10140, 242845, 9727, 275238, 185088, 9766, 63484, 163229,
    91549, 137192, 55294, 271056, 170184, 40985, 281731, 37880, 23672, 252656, 76260, 111563,
    266016, 35575, 64513, 226035, 237274, 191292, 279016, 213710, 219612, 226099, 173101, 185138,
    10498, 131723, 31289, 1385, 1651, 104248, 830, 33678, 197427, 195264, 183505, 82333, 80480,
    104933, 76565, 104352, 300122, 240196, 314629, 10331, 181349, 76302, 146837, 248694, 154006,
    55627, 91909, 10043, 225904, 980, 170143, 23557, 28038, 27852, 30159, 23286, 219662, 247008,
    76505, 219538, 98511, 51139, 54059, 10443, 248716, 134082, 30081, 91811, 260706, 127347,
    215170, 219634, 50293, 64108, 104448, 76122, 1059, 202556, 55974, 266403, 90077, 165377,
    76040, 114190, 265774, 155601, 81116, 102789, 102804, 185875, 117980, 33908, 166006, 82573,
    136652, 181413, 56304, 267357, 297629, 31722, 220033, 42149, 175682, 51454, 164970, 53113,
    154294, 164992, 188796, 42223, 290799, 235526, 121059, 170728, 232654, 3237, 2165, 65060,
    2194, 251118, 138364, 159159, 215419, 101491, 152887, 221965, 127619, 24397, 185510, 232768,
    234903, 127645, 225097, 86079, 252708, 87395, 261875, 25246, 65948, 147182, 243484, 147000,
    128141, 109940, 215332, 231462, 122060, 92922, 67650, 131398, 105235, 36261, 77550, 31937,
    32315, 185650, 341682, 200958, 156654, 32558, 112956, 115495, 68865, 115581, 15116, 58598,
    154423, 138841, 115604, 3265, 185854, 253159, 78010, 13002, 236195, 162712, 1999, 197809,
    30413, 154128, 181500, 173462, 33755, 134999, 41742, 82633, 77428, 87444, 136707, 215364,
    185366, 293958, 258651, 105931, 81374, 253175, 192261, 103578, 13162, 232801, 249309, 250957,
    67668, 203764, 241282, 185971, 115108, 293894, 112629, 226894, 89788, 227023, 242359, 236908,
    58328, 87525, 145011, 201691, 284593, 307499, 216038, 57461, 53163, 154347, 43556, 320568,
    4002, 171422, 171431, 129652, 39559, 29188, 122420, 290675, 53470, 24696, 289164, 133761,
    23800, 238139, 68789, 13680, 232918, 106476, 211932, 4182, 253348, 112883, 195380, 77600,
    132502, 13834, 276423, 172847, 166481, 82448, 192062, 300146, 156509, 77762, 24896, 78725,
    105793, 189962, 91136, 4229, 29394, 297565, 24933, 272948, 3157, 43017, 350752, 4769, 185838,
    67504, 25983, 105874, 220387, 311118, 215248, 336156, 80832, 265345, 104625, 117961, 336804,
    144932, 131744, 42231, 48682, 64957, 41713, 183617, 129614, 101595, 92829, 137816, 226399,
    101217, 185948, 240355, 173513, 200858, 41769, 121587, 112055, 192253, 122112, 66074, 128242,
    110044, 32343, 209295, 93741, 134270, 105358, 147958, 267583, 289265, 78354, 144784, 147996,
    231782, 271187, 118275, 43824, 295114, 105457, 85689, 3834, 13558, 235822, 67913, 25672,
    215884, 59045, 253415, 237971, 173520, 25734, 148143, 78426, 30486, 130558, 66171, 154379,
    89818, 143253, 13730, 216093, 122605, 308878, 186295, 123103, 33801, 230735, 67264, 253129,
    256382, 248795, 105747, 173309, 176706, 34047, 216124, 123305, 58668, 77906, 89935, 176398,
    29071, 53149, 191709, 77008, 66092, 92320, 184928, 52583, 114532, 68572, 195480, 48819, 13662]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [253329, 13704, 82663, 156606, 165807, 106707, 132579, 310542, 78799, 192386, 291059, 15618,
    183370, 359458, 334728, 333392, 118509, 358135, 285369, 330909, 106995, 311983, 314825,
    115881, 350964, 319327, 323423, 43938, 364032, 204005, 209414, 267797, 5055, 107126, 272520,
    304059, 15876, 160980, 189224, 325965, 203273, 307665, 244324, 5317, 116449, 300793, 157049,
    297940, 276663, 207989, 5535, 249706, 253866, 297963, 280136, 351348, 333813, 346567, 275762,
    26116, 337884, 350108, 275784, 253925, 167435, 287643, 356350, 360465, 291414, 328607, 178474,
    201060, 313436, 355083, 157120, 220585, 32782, 328823, 161176, 167736, 268040, 363705, 330301,
    70578, 26168, 49158, 193207, 160043, 84644, 160073, 99847, 116961, 70629, 331877, 5863,
    118682, 94851, 161445, 107751, 355949, 208285, 29468, 304190, 140012, 359506, 95077, 184019,
    311640, 71024, 298199, 289379, 348390, 228074, 228082, 244823, 351034, 340396, 244871, 359339,
    6366, 334817, 358525, 274646, 328095, 6410, 283308, 304303, 140271, 6442, 228175, 321759,
    217139, 290582, 280281, 337093, 359522, 204535, 249846, 26334, 123717, 123733, 309060, 276782,
    204569, 220674, 289515, 17562, 230175, 17600, 341762, 283340, 162971, 309098, 6844, 59897,
    362165, 307904, 327776, 222985, 271776, 217393, 178968, 17807, 279266, 157704, 351040, 129797,
    223019, 71778, 84809, 7173, 241420, 287978, 208673, 280529, 172062, 217458, 124118, 140523,
    32945, 273761, 298470, 145661, 361331, 212744, 349152, 268566, 196459, 214189, 311233, 314096,
    305226, 81863, 355364, 310089, 187351, 72541, 326810, 153721, 200532, 359553, 96177, 18781,
    232126, 141117, 96385, 356715, 61023, 214323, 158390, 154906, 351778, 81918, 199011, 274088,
    325028, 230323, 310651, 158402, 310668, 19131, 288251, 50507, 152560, 351145, 295961, 179713,
    234238, 125236, 280873, 300012, 326397, 265606, 351205, 282239, 306860, 150748, 135733,
    351968, 158599, 26805, 46808, 351244, 326316, 130733, 229055, 322948, 332867, 240701, 280902,
    150793, 162275, 266356, 294490, 260137, 196902, 294505, 359575, 35458, 33135, 172348, 96999,
    322610, 169049, 313525, 282694, 333493, 277464, 288405, 286374, 281573, 333468, 323975, 49231,
    282889, 194392, 218372, 141717, 61547, 353575, 281028, 218475, 284086, 285019, 218514, 356125,
    323577, 301850, 299009, 260213, 61876, 169347, 332254, 218608, 73743, 351572, 290157, 306955,
    62043, 269479, 294971, 218657, 300052, 300310, 136501, 318409, 110806, 180312, 318427, 74082,
    74108, 62295, 262987, 315955, 169416, 119559, 86756, 118758, 135882, 278326, 335416, 97838,
    74434, 151320, 289105, 301858, 194770, 270087, 74522, 49310, 225577, 109100, 327058, 27265,
    21778, 74959, 325280, 172604, 200759, 296907, 326324, 358286, 195076, 75082, 344775, 47953,
    338587, 62811, 342975, 278584, 117654, 40230, 246826, 272792, 278469, 200120, 195206, 126922,
    344998, 48106, 343958, 62980, 175382]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [38260, 22266, 219394, 27467, 9076, 50681, 63120, 65, 27482, 75396, 170064, 119825, 75548,
    248687, 27502, 127114, 63193, 80279, 22465, 40836, 203530, 257563, 31125, 119925, 199, 75743,
    83107, 145402, 34758, 158868, 75568, 40912, 144821, 708, 9499, 22694, 22612, 232502, 30005,
    129416, 155103, 172713, 9838, 242860, 89137, 38400, 246972, 49616, 49588, 76171, 323353,
    232005, 127295, 585, 234837, 22844, 80566, 206315, 55303, 76183, 100702, 129889, 136214,
    10122, 23240, 28409, 171008, 10870, 80264, 38376, 144839, 22898, 1218, 64405, 55390, 250776,
    63643, 55932, 1149, 23352, 38723, 188703, 35391, 10552, 50929, 49663, 81050, 236617, 252589,
    80804, 134883, 206938, 23736, 38525, 82266, 252808, 209259, 80395, 1645, 104518, 120597,
    91770, 51321, 241185, 76608, 37937, 10227, 37955, 39275, 183587, 152908, 327548, 51676,
    112243, 28132, 10174, 40462, 111572, 1603, 257064, 56073, 250930, 196286, 261843, 32224,
    222045, 226547, 306090, 65455, 152117, 87438, 166221, 166235, 200198, 121430, 171282, 43223,
    236783, 138482, 85634, 156175, 152076, 316781, 122390, 220215, 88559, 128536, 147403, 243399,
    123139, 171614, 266757, 284868, 13931, 226947, 173636, 10144, 240883, 1597, 1419, 41234,
    76443, 112076, 164734, 102529, 56034, 64502, 23612, 219583, 55579, 145506, 252627, 307385,
    166087, 262213, 91965, 81264, 85945, 165020, 265361, 92207, 232168, 136227, 136696, 56578,
    57165, 11954, 54518, 25451, 15178, 13180, 207248, 13239, 190270, 250913, 122989, 258785,
    32409, 3801, 202682, 166806, 175746, 121673, 132434, 205684, 42575, 200300, 145027, 42680,
    166407, 118342, 118119, 3026, 145715, 171518, 153207, 294875, 156353, 118394, 36432, 99010,
    249147, 93383, 93396, 59067, 4247, 122814, 220371, 127943, 53014, 100011, 136779, 59108,
    82477, 105856, 251542, 340028, 114992, 261749, 293230, 181902, 25052, 138345, 345042, 251974,
    190652, 268088, 341514, 333450, 327737, 167888, 7193, 196432, 45678, 17972, 140536, 349536,
    168177, 322474, 182487, 132961, 124466, 268691, 217845, 340644, 18631, 60459, 294328, 346084,
    320444, 96588, 96620, 311766, 184083, 330713, 279507, 225882, 351230, 19431, 360788, 19488,
    334719, 152599, 322587, 230367, 344922, 262570, 73369, 190987, 332237, 229180, 249152, 20057,
    236725, 317895, 350694, 9007, 107807, 81992, 62168, 296608, 199939, 319867, 172995, 299501,
    47887, 75099, 142845, 335172, 200067, 224816, 188541, 209029, 357670]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [30971, 40830, 33529, 221455, 102384, 52716, 119870, 229977, 85843, 34808, 134827, 214837,
    88731, 22974, 309312, 214967, 89540, 86273, 31143, 1279, 155528, 164533, 23573, 50458, 132240,
    63220, 164476, 28719, 105086, 56168, 28447, 164649, 100905, 76529, 112018, 172859, 91977,
    236590, 77401, 78555, 173996, 102364, 51306, 63918, 215139, 120621, 41215, 63798, 206332,
    100381, 234979, 90052, 171236, 226532, 56479, 89114, 191686, 36211, 176501, 78268, 112567,
    25566, 163521, 43579, 161765, 207288, 146022, 249402, 3015, 111332, 297657, 270228, 106771,
    174019, 128622, 93466, 58674, 344933, 17734, 268478, 316608, 310268, 245769, 325105, 332212,
    20200, 194976, 109237, 317375, 169920]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [43, 22350, 30941, 27599, 40830, 336, 33529, 100783, 89540, 109572, 214837, 100665, 134827,
    246919, 52716, 27663, 31139, 175633, 309312, 105086, 103509, 64165, 76529, 146978, 137706,
    132240, 189085, 130527, 242955, 64492, 120621, 41215, 63798, 64044, 82379, 50921, 100381,
    41676, 77401, 265377, 207288, 146022, 111332, 293907, 128622, 118444, 4798, 217073, 268478,
    310592, 96676]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [27599, 231396, 40830, 33529, 221455, 100783, 89540, 120391, 214837, 134827, 214967, 33682,
    23573, 55817, 1279, 172859, 242786, 27799, 40319, 164476, 28719, 105086, 215139, 56168,
    103509, 28447, 64044, 164649, 76529, 91977, 236590, 41676, 77401, 130527, 297657, 102364,
    27663, 41215, 63798, 54577, 82379, 41281, 120201, 206332, 234979, 90052, 236885, 112567,
    241332, 284426, 161765, 111305, 106606, 317297, 106771, 84403, 118444, 4327, 58674, 344933,
    217073, 279436, 283383, 132889, 347819, 316608, 20200, 345454, 52492, 109237, 336064]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [88362, 30941, 40274, 127056, 224838, 102384, 52716, 63214, 206990, 91502, 22974, 100665,
    229977, 164533, 23573, 63220, 51306, 64165, 120289, 100783, 336, 1279, 55880, 23684, 206332,
    100381, 176501, 185993, 163521, 111332, 317297, 173996, 115469, 128622, 93466, 294200, 300469,
    128912, 310592, 62187, 98258]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [43, 29825, 235618, 40274, 52, 22350, 27599, 75396, 22282, 29847, 119825, 75807, 22649, 98430,
    248687, 75548, 35297, 33569, 54840, 100783, 103794, 249179, 53924, 80264, 35353, 83107,
    252536, 214703, 336, 704, 98436, 27663, 9443, 55168, 102515, 75749, 49588, 242823, 296672,
    33834, 120066, 54567, 136633, 23240, 120208, 309312, 10220, 75680, 170303, 37937, 236617,
    206315, 31635, 101401, 38767, 104341, 197656, 145510, 231718, 64592, 1052, 113792, 309381,
    33682, 120201, 202438, 63945, 91770, 1603, 23612, 64044, 83369, 103962, 118012, 175418, 55390,
    119996, 131345, 28734, 1404, 31350, 76543, 38710, 80762, 1578, 56213, 22844, 252627, 12132,
    39183, 313365, 196286, 250913, 51676, 82379, 176448, 104655, 102853, 65362, 43167, 261843,
    80469, 56362, 266712, 262309, 132240, 152117, 132380, 241332, 130527, 118106, 83952, 114964,
    114993, 101437, 55959, 104486, 111249, 164027, 165214, 275340, 1741, 321796, 164857, 43116,
    318944, 146891, 28859, 65747, 131799, 92733, 1935, 41650, 163320, 1976, 131925, 241673, 56479,
    51826, 80917, 265377, 101190, 65503, 243507, 185571, 278835, 65541, 111653, 112532, 58764,
    276351, 243528, 12578, 196820, 186227, 211036, 145951, 33989, 200241, 4478, 250469, 2978,
    290661, 42680, 146022, 42712, 249402, 166407, 177040, 121871, 297664, 115556, 293283, 42007,
    99805, 29410, 113043, 51117, 34854, 171000, 251045, 2228, 224073, 155668, 54644, 3330, 1833,
    284175, 120897, 137372, 121319, 41676, 83708, 232170, 65458, 215506, 200199, 247460, 24518,
    185594, 109800, 57910, 236008, 50649, 165561, 281782, 181446, 92899, 112560, 176591, 51494,
    250516, 34563, 36363, 2905, 138877, 67901, 175746, 89797, 128459, 147618, 200300, 59032,
    284438, 66197, 53198, 211373, 340119, 235712, 137019, 211427, 165903, 81581, 4247, 122814,
    135339, 159287, 220371, 4798, 293932, 15591, 350005, 216267, 341015, 329925, 148410, 148423,
    87722, 198365, 338131, 352852, 207812, 139565, 294920, 212183, 349963, 5432, 212208, 352512,
    116648, 353068, 217073, 268088, 17389, 333450, 271527, 299745, 238830, 244810, 350190, 300976,
    210509, 342533, 281912, 45930, 298525, 254570, 187270, 132975, 26697, 124466, 206866, 60270,
    194039, 363645, 317183, 335336, 61212, 29583, 311766, 299975, 96831, 296004, 168794, 134042,
    172288, 130757, 239574, 352824, 33202, 110744, 62187, 328198, 293711, 299117, 62276, 39988,
    230464, 266886, 47422, 213427, 240757, 133259, 260474, 47454, 281293, 287070, 301993, 343820,
    301626, 62905, 246846]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [38260, 219394, 30941, 50681, 170064, 9076, 33529, 100665, 63120, 65, 145402, 236554, 22529,
    224838, 246919, 119925, 120106, 155099, 129889, 232005, 158868, 91641, 323353, 219413, 22612,
    250776, 490, 89137, 134827, 215139, 63220, 22923, 10174, 49663, 222223, 10870, 37955, 257580,
    63214, 240883, 10552, 23352, 171008, 1510, 145523, 50921, 32224, 215484, 85932, 165020, 13342,
    207288, 109572, 38376, 185206, 120597, 51321, 75826, 111572, 64492, 241185, 55427, 241051,
    100381, 317430, 146978, 230713, 87438, 57091, 11827, 25451, 128206, 336468, 13180, 132384,
    152076, 186061, 112703, 98750, 121673, 145027, 147403, 153207, 118444, 340028, 228039, 247898,
    6156, 71313, 291952, 84892, 259849, 153531, 130715, 292236, 152599, 322587, 151020, 352353,
    107807, 296608, 74124, 108044]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [75461, 30941, 33529, 246919, 281, 22528, 117783, 82106, 33842, 164313, 63258, 9288, 236554,
    314613, 49496, 222166, 22923, 134096, 120106, 106, 109572, 48277, 9807, 35534, 10051, 144453,
    112310, 219413, 91511, 50823, 57642, 215139, 37955, 103411, 50921, 136154, 490, 134827, 24292,
    196747, 35650, 55493, 56297, 294979, 11047, 170981, 103992, 10246, 49888, 55755, 23888, 38597,
    23403, 183865, 23193, 159349, 170434, 101520, 147472, 135125, 243555, 112703, 78374, 68550,
    118444, 33742, 175633, 41101, 224969, 80740, 41113, 37895, 75826, 54582, 250454, 117950,
    77287, 76896, 56701, 100381, 247346, 225774, 120812, 91982, 266077, 230713, 65439, 78201,
    87438, 147329, 121936, 57105, 11908, 128206, 207248, 13238, 13342, 14374, 147903, 3614,
    198244, 226431, 242372, 93188, 68642, 114652, 222491, 24206, 261749, 32132, 325903, 296743,
    347414, 344032, 69380, 161356, 139595, 198585, 208015, 316447, 6156, 240920, 315618, 297026,
    343019, 18464, 349587, 351628, 153531, 39966, 151020, 191040, 352367, 349741, 327960, 108044,
    118859]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [50681, 9076, 63120, 65, 221455, 33529, 214843, 219459, 22529, 82106, 63258, 232005, 9288,
    231396, 120106, 38400, 49496, 75743, 22923, 541, 35552, 303363, 98, 136154, 9807, 211017, 478,
    50823, 37955, 144453, 38376, 260691, 250776, 134827, 54393, 171008, 41215, 112310, 55493,
    63220, 85881, 35534, 458, 215139, 112076, 28447, 10678, 153560, 81191, 257580, 105086, 136214,
    55755, 23725, 241051, 38537, 184638, 170434, 2306, 215484, 163493, 137573, 135125, 207248,
    145027, 39551, 118444, 261749, 165133, 1558, 10552, 104518, 10122, 75826, 31448, 80804, 55427,
    117950, 230713, 165020, 152908, 56936, 11821, 57091, 114383, 32271, 13239, 132384, 152076,
    112450, 185667, 312681, 37726, 113883, 112703, 78374, 121673, 132092, 84303, 290187, 238372,
    341818, 344032, 69380, 139316, 227408, 313902, 116659, 6156, 240920, 291952, 322587, 350280,
    310263, 191040, 47364, 107807, 74124, 108044, 108523, 47430, 118859]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [75461, 50681, 30941, 63120, 65, 100665, 235659, 127056, 90932, 246919, 52716, 145402, 22529,
    119925, 82106, 75786, 33842, 164313, 48277, 158868, 109580, 117783, 23112, 224838, 120106,
    541, 9618, 134096, 127295, 10174, 323353, 89137, 106, 75622, 38376, 34748, 9779, 490, 57642,
    49616, 63220, 34758, 9807, 1510, 145523, 120289, 50921, 2017, 316781, 219413, 91511, 163395,
    80740, 38597, 23403, 101520, 83665, 42131, 219782, 65439, 165020, 294979, 113883, 78374,
    147403, 127908, 340028, 30005, 33742, 224969, 91010, 23352, 55755, 51321, 241185, 219583,
    250930, 159349, 159402, 51378, 77287, 76896, 285100, 185490, 100381, 225774, 251726, 271302,
    133987, 87438, 184235, 11827, 121936, 13342, 132384, 33960, 14374, 37726, 242372, 338079,
    98750, 207288, 51596, 53224, 290922, 15698, 211637, 139595, 316447, 6156, 45535, 240920,
    228419, 217500, 351628, 125547, 151020, 191040, 352353, 108044, 85090, 85246]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38260, 219394, 22350, 63120, 65, 9076, 27599, 50681, 22282, 221455, 40830, 170064, 75548,
    22465, 33529, 231396, 248687, 27502, 214837, 63193, 242786, 91437, 22529, 144821, 214828,
    22612, 83107, 33569, 75743, 100783, 80264, 27663, 53924, 38376, 22923, 129416, 22694, 9499,
    54890, 40851, 478, 38400, 120391, 38306, 120131, 323353, 232005, 199, 252536, 9443, 27799,
    250776, 54393, 261262, 131345, 100722, 242823, 134827, 242860, 129889, 1603, 31635, 214967,
    88410, 10552, 10870, 33682, 35391, 153560, 206315, 10174, 171008, 1279, 303363, 76529, 55390,
    80754, 10122, 56233, 49663, 22844, 143097, 120201, 76183, 82266, 33834, 98438, 104518, 120597,
    111572, 1218, 55817, 28447, 103960, 39183, 152908, 92800, 31759, 102515, 28734, 105086,
    215139, 76608, 64044, 37955, 82379, 55427, 145506, 41281, 38544, 257580, 34375, 252808,
    163134, 144898, 196286, 317430, 41676, 181428, 42203, 152117, 13931, 84403, 1404, 50929,
    101401, 1419, 127440, 112076, 23612, 56073, 241051, 252627, 2349, 65326, 41650, 137473,
    261843, 215484, 82608, 39275, 48424, 165020, 92207, 265377, 202591, 263249, 181446, 85634,
    250913, 132384, 130527, 211036, 42434, 183299, 130009, 196851, 38103, 226947, 114964, 118444,
    303337, 198139, 29410, 10144, 28132, 34854, 101091, 41234, 41215, 236617, 80804, 307385,
    128054, 12283, 230713, 24454, 166235, 121432, 114322, 35953, 57910, 236008, 13180, 207248,
    13239, 241332, 137868, 156175, 152076, 290601, 203141, 101711, 31961, 176591, 40512, 4478,
    100406, 250477, 213744, 36363, 37726, 113883, 112703, 87274, 78374, 36383, 57438, 122985,
    250539, 202682, 110165, 170780, 110186, 175746, 121673, 147618, 42575, 200300, 145027, 39551,
    161765, 24652, 84303, 166407, 147407, 118119, 145715, 153207, 256363, 122500, 121871, 320550,
    106649, 201405, 278738, 93383, 290187, 4247, 122814, 220371, 4286, 136779, 113037, 12941,
    4798, 57603, 261749, 4327, 138345, 228039, 309902, 251982, 344933, 236357, 217073, 152340,
    268088, 268099, 350190, 297210, 279436, 358529, 320040, 311214, 184043, 172017, 347819,
    322474, 280677, 291952, 310592, 283590, 153959, 254695, 335336, 282517, 311766, 135780, 19488,
    322587, 245845, 245862, 248387, 286342, 332237, 249152, 90856, 277543, 33202, 151069, 169389,
    53826, 9007, 107807, 333172, 293711, 299117, 296608, 108044, 39988, 299268, 172995, 255820,
    52492, 30866, 75099, 188478, 111047]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [54783, 22266, 90900, 75396, 31125, 119925, 40912, 127114, 119825, 98459, 120066, 257563, 91641,
    164476, 246972, 55303, 40319, 49588, 34809, 28409, 89540, 164649, 100702, 55932, 63967, 38723,
    37937, 104400, 100890, 134883, 206332, 103773, 51676, 104436, 54577, 76171, 3373, 65541,
    236783, 316781, 68412, 114992, 708, 91770, 22898, 51321, 1510, 63798, 219583, 23736, 38525,
    243412, 207132, 32224, 215469, 28944, 77401, 51826, 232168, 171282, 57165, 13093, 176500,
    25451, 80968, 78268, 191892, 138482, 32409, 54154, 205684, 173599, 166651, 284644, 82477,
    118152, 165133, 181902, 341514, 132889, 84892, 132961, 124466, 259849, 18631, 184083, 237724,
    292601, 129004, 62168, 130889, 336064]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [52, 29847, 29825, 54840, 22434, 119825, 91441, 63258, 98459, 82106, 120066, 35552, 55755,
    38767, 31036, 75680, 336, 40319, 458, 50823, 75749, 34809, 51676, 170303, 37937, 155310,
    64128, 41298, 12132, 81191, 226358, 136154, 103773, 35353, 113784, 38710, 10651, 76857,
    132240, 276375, 232170, 176500, 30470, 177172, 114993, 28719, 136214, 91770, 55902, 258418,
    120930, 215327, 81264, 229986, 200199, 247460, 81297, 281782, 111653, 135125, 93777, 59032,
    2961, 173599, 166605, 115556, 159287, 59095, 129710, 160689, 118152, 3195, 165133, 186852,
    132889, 212763, 132975, 124466, 61420, 299975, 315894, 344913, 330874, 322894, 118859]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [54783, 22266, 52, 29825, 90900, 91441, 63118, 98459, 257563, 91641, 9290, 111544, 40319, 34809,
    55303, 83295, 136154, 63258, 104436, 55934, 170303, 114151, 104400, 155310, 163300, 206332,
    103773, 113784, 708, 38710, 38767, 91935, 54577, 12132, 80968, 135125, 234922, 48806, 177172,
    68412, 111967, 100944, 230893, 63798, 81191, 28881, 37914, 240826, 81297, 153744, 285137,
    176500, 236783, 111653, 78268, 101809, 129710, 347644, 118152, 165133, 32143, 186852, 140142,
    279403, 168179, 259849, 19104, 312815, 330874, 355401, 313202, 322894, 322905, 118859]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43, 29825, 30941, 75396, 119825, 119925, 31125, 127114, 120066, 336, 91641, 309312, 104133,
    28409, 63220, 49588, 23240, 170303, 63798, 131141, 91770, 22898, 37937, 12132, 56362, 31036,
    51676, 38710, 76171, 215469, 132240, 235756, 232795, 65541, 80968, 207288, 105588, 173636,
    114993, 34758, 708, 41113, 51321, 242223, 1510, 219583, 38537, 1935, 207132, 32224, 81264,
    80469, 226547, 51826, 232170, 236783, 25451, 111653, 128206, 186227, 105397, 93776, 205684,
    83952, 42712, 249402, 284644, 82477, 165133, 341514, 283273, 59759, 167888, 124031, 84892,
    182487, 132961, 124466, 233868, 259849, 153531, 184083, 351230, 285036, 292601, 209029]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [43, 27467, 40274, 235618, 30941, 50681, 22350, 63134, 65, 27482, 75396, 100665, 127056, 119825,
    50734, 75807, 75548, 248687, 145402, 246919, 33569, 40836, 100783, 75622, 219413, 224838,
    119925, 63214, 83107, 214703, 158868, 164313, 54567, 80264, 52716, 336, 63220, 30005, 34758,
    102515, 252536, 708, 109572, 127295, 38376, 48277, 490, 75568, 236554, 63580, 64044, 197656,
    89137, 98438, 541, 9618, 226050, 232540, 246972, 81050, 120208, 49616, 9779, 120106, 309312,
    242860, 242955, 49663, 83369, 76171, 119996, 164326, 55589, 120621, 231718, 323353, 49588,
    10174, 232142, 184882, 63643, 104924, 111572, 37937, 104539, 38597, 184878, 103960, 31350,
    23240, 91770, 28409, 55985, 252589, 188703, 219583, 82379, 120289, 202438, 189085, 316781,
    224969, 51676, 23352, 222219, 64492, 76443, 64165, 236617, 50921, 155225, 209259, 32224,
    219782, 132240, 132380, 13342, 145967, 147403, 293907, 171518, 240887, 1597, 1419, 40462,
    102529, 54582, 250934, 23573, 89452, 190079, 251045, 159402, 311873, 118922, 156079, 176448,
    77287, 114310, 98831, 2306, 66504, 131824, 196286, 65362, 241673, 146978, 128105, 133714,
    165020, 265361, 56479, 232168, 87438, 284524, 121613, 35393, 185993, 40512, 14535, 210629,
    247221, 2978, 290661, 42680, 67088, 127908, 118394, 173636, 57598, 340028, 114993, 93466,
    40407, 1558, 101091, 51321, 241185, 85889, 64502, 56073, 77233, 249283, 2228, 35884, 266940,
    137992, 224073, 311033, 318944, 260796, 332940, 28859, 276284, 285100, 38794, 31867, 101519,
    100381, 207114, 262213, 91965, 137706, 152908, 80917, 185594, 56618, 43223, 340149, 42331,
    243156, 53379, 57165, 12020, 25451, 112560, 132384, 345595, 33960, 250516, 279837, 226431,
    37726, 105397, 338079, 98750, 258785, 3801, 2905, 58442, 262702, 138877, 121673, 42575,
    220215, 210000, 4680, 106425, 207288, 146022, 210113, 42712, 111332, 340119, 223747, 177056,
    290922, 137019, 211427, 165903, 99805, 127943, 53014, 100011, 293304, 105856, 103637, 77147,
    138345, 351343, 318532, 344004, 15698, 303988, 87722, 198365, 211637, 116017, 190481, 328773,
    139577, 220420, 212183, 16429, 70239, 345042, 333450, 327737, 238830, 244810, 270543, 361629,
    45535, 354397, 7193, 342533, 17972, 228419, 182487, 132975, 128912, 310596, 273915, 190935,
    60489, 245459, 335336, 125086, 72905, 338896, 254817, 130715, 283793, 158460, 330713, 343444,
    96886, 26738, 34683, 322587, 360434, 344922, 151043, 255186, 355406, 62187, 299117, 85090,
    318120, 108598, 202212, 333679, 188541, 62905, 98258]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [88362, 38260, 219394, 9076, 170064, 257563, 75743, 144821, 134134, 206990, 22465, 91502, 22974,
    31125, 120131, 203530, 76198, 38498, 37955, 82266, 128622, 104133, 75826, 104546, 55880,
    56061, 252808, 303398, 171282, 250913, 14518, 113883, 224378, 131219, 300976, 45678, 107807,
    62168, 296608]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [129939, 29847, 75461, 219459, 37837, 22282, 235659, 106, 144821, 53924, 75786, 98431, 27929,
    75749, 170064, 63337, 76198, 9419, 23112, 75680, 49543, 206990, 33742, 9807, 80740, 31818,
    225774, 249179, 199, 91511, 214913, 131345, 28734, 1404, 77941, 10552, 56178, 11515, 41650,
    83665, 85471, 163521, 294979, 113883, 52859, 156353, 243008, 1603, 103461, 159349, 252808,
    120897, 171247, 152117, 51871, 243507, 263251, 171282, 250913, 145951, 250469, 128363, 224378,
    3026, 121871, 122814, 84533, 305327, 271527, 316447, 300976, 240920, 248134, 351628, 245695,
    152599, 191040, 184483, 293711, 108044, 22168]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [38260, 40830, 29847, 219394, 27599, 75743, 9076, 22282, 144821, 235659, 104133, 170064, 155099,
    22465, 199, 250768, 31635, 31125, 129416, 22612, 131345, 37955, 206315, 226547, 76198, 28734,
    1404, 171008, 10870, 56362, 85945, 10552, 75826, 41234, 76608, 23612, 55427, 252627, 76529,
    55390, 34375, 252808, 41650, 261843, 39275, 152117, 171282, 250913, 130527, 188826, 128304,
    183299, 113883, 132434, 166407, 224378, 3026, 145715, 294875, 156353, 121871, 131219, 4247,
    122814, 136779, 271527, 300976, 124031, 320444, 245585, 19488, 152599, 236725, 107807, 296608]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [88362, 246885, 29847, 75461, 219459, 27929, 219433, 31125, 98431, 170064, 144821, 91502, 76198,
    106, 235659, 127094, 75680, 134134, 206990, 31818, 98406, 85881, 160896, 225774, 104133,
    22974, 80740, 89542, 38498, 23725, 83665, 37837, 37611, 243008, 160543, 35901, 28834, 51756,
    252808, 101550, 243507, 206384, 171282, 251750, 181523, 306165, 118163, 85471, 294979, 14518,
    52859, 243688, 191732, 84533, 305327, 271527, 316447, 214604, 240920, 7821, 107807, 296608]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [41, 75396, 52, 82018, 34170, 27585, 219433, 40292, 155146, 29874, 106, 119996, 48169, 22528,
    219453, 50909, 22576, 50848, 209101, 160461, 9288, 22509, 63258, 54915, 242802, 214893, 53924,
    27673, 172730, 377, 27620, 104110, 27706, 214909, 75749, 91511, 22737, 33643, 34836, 82058,
    400, 85428, 54988, 226075, 285114, 83295, 31152, 318934, 9598, 109598, 119707, 163395, 63523,
    40985, 31172, 219518, 158949, 478, 50823, 188683, 63642, 103909, 101401, 24292, 75826, 76810,
    120581, 146819, 23157, 279288, 163300, 183839, 35592, 195262, 265263, 80762, 56213, 76608,
    99705, 23888, 64034, 23403, 55390, 164328, 34448, 1035, 23591, 76040, 104424, 109978, 100881,
    34311, 86701, 235738, 10051, 247012, 202438, 28360, 49888, 23352, 164683, 266024, 10043,
    10084, 76302, 134096, 55974, 37895, 55605, 31643, 10731, 197431, 159340, 38924, 10220, 54582,
    146839, 54604, 77941, 113793, 91915, 55902, 170981, 1578, 30139, 89330, 23485, 103509, 64165,
    64177, 154154, 3348, 161092, 131813, 211359, 25158, 92733, 290822, 240327, 220033, 101551,
    121319, 83665, 236746, 190202, 134661, 121950, 101190, 173497, 114269, 285194, 201638, 243233,
    159039, 311118, 243248, 321796, 164857, 165221, 311033, 43116, 161060, 159095, 2296, 284175,
    89745, 236563, 295075, 323024, 220012, 285168, 207191, 131153, 128054, 90037, 83492, 87394,
    24000, 207133, 53351, 91982, 155197, 293831, 120977, 271139, 2713, 147314, 109834, 128141,
    41715, 202591, 11908, 29076, 12020, 165561, 51494, 14535, 78374, 106233, 25660, 66920, 152197,
    335499, 230102, 59036, 59045, 135288, 253253, 253300, 13658, 153816, 53198, 91133, 83952,
    340127, 106763, 78740, 84388, 85723, 261749, 32132, 77208, 159349, 183207, 64847, 89584,
    238007, 117898, 3265, 155218, 225062, 82385, 171069, 77270, 1833, 160628, 53301, 12214,
    185242, 91936, 247346, 120812, 155599, 137389, 87438, 51470, 38806, 104684, 41742, 81320,
    263251, 278026, 177254, 15241, 15260, 249309, 114437, 147535, 89006, 289259, 232639, 36280,
    66751, 186220, 89788, 231760, 186045, 198244, 200269, 112672, 226577, 222446, 80725, 93128,
    58328, 171352, 267621, 128459, 68628, 43856, 209358, 42680, 148143, 225041, 146022, 166407,
    147407, 42738, 68785, 67066, 291033, 223747, 4229, 102548, 24935, 30307, 14135, 181893, 67583,
    247237, 215959, 165141, 243229, 251118, 266940, 92654, 65704, 54652, 76896, 2349, 176486,
    176414, 191838, 25261, 89117, 65458, 147472, 144496, 12533, 105930, 181541, 156106, 15194,
    226789, 192243, 197994, 122112, 77008, 25613, 185981, 290857, 152128, 14416, 145943, 143211,
    251680, 250477, 181590, 222449, 145011, 170780, 152169, 206634, 200300, 258851, 114684,
    166902, 222329, 230009, 53505, 183685, 15544, 166669, 284818, 48971, 3237, 12051, 32278,
    306162, 183893, 153480, 181716, 58885, 68170, 12771, 51596, 68804, 216093, 29410, 24206,
    67526, 347414, 113102, 241761, 207743, 333772, 251237, 235203, 267272, 242731, 107183, 43987,
    69520, 111389, 341075, 16087, 302092, 328380, 259111, 356995, 306367, 44097, 342305, 167131,
    259194, 356637, 16232, 110555, 107277, 113177, 257167, 307742, 227386, 355898, 209499, 359227,
    211520, 318986, 203295, 107327, 198585, 16354, 26061, 154610, 313902, 345878, 192887, 356655,
    167274, 44347, 361643, 222832, 178521, 233438, 298053, 157178, 208218, 313904, 268044, 345983,
    268056, 178606, 342384, 70629, 359246, 167806, 333595, 272403, 162107, 278508, 264003, 305076,
    123348, 94930, 327400, 190625, 345031, 291492, 345046, 293651]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [189378, 190663, 320217, 182257, 59376, 289348, 351856, 238816, 313989, 270484, 228074, 350174,
    143489, 270499, 193342, 44957, 342196, 309232, 244863, 334035, 358733, 239021, 268315, 328095,
    6410, 284342, 45191, 307874, 337077, 271616, 26317, 359266, 309060, 281841, 261069, 359284,
    217256, 360669, 6811, 316449, 343164, 308743, 312759, 143652, 149867, 53650, 358548, 265555,
    329046, 157652, 71709, 254373, 303444, 84760, 39792, 301036, 334866, 323115, 195752, 212649,
    341306, 332395, 45930, 268566, 168333, 289728, 357496, 230261, 322527, 323748, 311001, 7692,
    187280, 26697, 273863, 217851, 350778, 18427, 324994, 18462, 308772, 179226, 306709, 190881,
    323762, 283588, 135621, 158177, 314566, 310106, 18592, 187472, 268942, 18704, 60569, 205786,
    248224, 79628, 214313, 214406, 289881, 179639, 359325, 96620, 280810, 152560, 311304, 357208,
    19223, 280842, 280873, 201972, 308232, 61507, 277338, 279550, 315052, 306821, 265604, 26738,
    290020, 8552, 53740, 280902, 130757, 310263, 223171, 321124, 218438, 97130, 79866, 284102,
    306898, 61826, 317946, 151087, 350355, 54767, 47400, 324017, 277659, 300168, 277669, 269460,
    187926, 144094, 319105, 319073, 229336, 304646, 191113, 223216, 33285, 199292, 351989, 180297,
    318427, 62270, 97574, 341417, 62326, 321594, 97591, 108175, 313167, 142055, 312571, 213300,
    231079, 203073, 20639, 246308, 352947, 274323, 205421, 180430, 356721, 142114, 108296, 20981,
    328122, 288614, 282365, 62536, 169437, 117369, 361130, 62602, 308468, 194682, 311398, 30807,
    328978, 21254, 316685, 234653, 318642, 357453, 180741, 246557, 255548, 302383, 47653, 288822,
    213505, 277759, 199738, 246587, 342944, 199767, 357350, 250727, 151637, 29657, 180846, 111799,
    359677, 180979, 21639, 223388, 332547, 223394, 219317, 260662, 126804, 356157, 246820, 27403,
    211293, 33478, 343990, 136123, 219349, 109464, 118859, 229905, 169937, 63072]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [29825, 40775, 22329, 40274, 22282, 80193, 75461, 22369, 9126, 22350, 29847, 54840, 249171,
    103794, 27663, 119949, 82106, 127150, 54567, 35297, 22649, 80244, 704, 9356, 75680, 164313,
    83107, 9443, 98436, 49496, 49588, 242823, 120066, 127177, 230840, 607, 55168, 55188, 91770,
    76122, 35353, 229963, 215080, 83276, 30195, 103411, 209118, 490, 151923, 170303, 34285,
    120115, 309312, 57642, 64380, 144453, 118012, 200183, 28734, 129464, 28459, 55426, 240210,
    63244, 55755, 23612, 219662, 33682, 76685, 154006, 10144, 185132, 31483, 41137, 101437,
    104486, 248716, 82379, 839, 197656, 55493, 103992, 23240, 40462, 103962, 231718, 144743,
    83619, 2496, 51826, 99805, 293932, 38710, 130275, 76260, 31448, 237876, 155621, 104655,
    136652, 128020, 289141, 1976, 80469, 24476, 200199, 243507, 11315, 278835, 11364, 202518,
    191927, 170785, 219842, 23792, 253433, 4182, 211427, 15112, 114993, 24254, 32157, 4344, 41101,
    80740, 309620, 92513, 113841, 155601, 165214, 219969, 170434, 318944, 102820, 56701, 12132,
    12199, 2377, 56297, 3391, 252987, 101520, 225774, 41650, 163320, 2532, 43165, 120818, 133987,
    41676, 152117, 121059, 128147, 11251, 24518, 109800, 57910, 112055, 281782, 118163, 181446,
    112532, 98725, 135029, 134015, 200238, 226864, 122179, 241332, 243555, 14510, 101732, 34571,
    112701, 210641, 290661, 25734, 4038, 123038, 206478, 133761, 249402, 24105, 241369, 275123,
    78525, 196851, 112883, 87676, 135339, 105836, 118491, 1651, 28038, 55959, 171000, 165175,
    164019, 82513, 81100, 206346, 146891, 11524, 258603, 65747, 81199, 171126, 175661, 92811,
    42254, 240826, 136227, 65503, 29071, 166769, 152781, 105937, 289247, 58764, 14374, 13380,
    14471, 148270, 36030, 289265, 242372, 67762, 118283, 2886, 57430, 87336, 59017, 130558, 42712,
    58598, 34047, 160689, 347643, 15575, 25983, 312001, 161375, 116092, 139595, 212183, 238652,
    266172, 5432, 359383, 16396, 70504, 107646, 139796, 149357, 313628, 190531, 259316, 311840,
    87922, 139991, 244724, 217073, 336536, 59324, 152342, 352133, 333450, 316447, 337046, 146154,
    359339, 334819, 240636, 291890, 287896, 157637, 302397, 228380, 280529, 135584, 300569,
    259670, 281912, 323691, 305447, 82944, 321767, 245103, 291993, 26639, 347858, 270794, 295758,
    150381, 18499, 250993, 233915, 79553, 334931, 262073, 337277, 61096, 274088, 316557, 19347,
    254922, 168794, 222100, 332867, 282284, 352824, 218372, 151039, 235592, 47262, 352367, 187892,
    306931, 296107, 218637, 180182, 218702, 306982, 328198, 327960, 260301, 296169, 352170,
    108044, 39988, 85075, 169416, 86756, 47430, 47454, 126332, 314411, 142473, 199873, 21672,
    40226, 322895, 310525]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [63103, 127017, 221455, 248687, 100783, 33569, 119825, 83134, 27910, 98430, 75512, 75473, 48277,
    214703, 75743, 33842, 63665, 9266, 75548, 127094, 102515, 55294, 185138, 397, 86769, 117783,
    175582, 120208, 91458, 33834, 9727, 271056, 1603, 38597, 196747, 23193, 23112, 314613, 11047,
    111996, 279016, 50921, 221975, 27575, 80480, 10078, 56178, 250454, 23441, 92741, 65362, 36190,
    80917, 130527, 252536, 1404, 215139, 23664, 55792, 191292, 10414, 81116, 33908, 170569,
    249449, 127619, 252708, 76931, 128206, 13162, 112560, 12578, 316781, 195380, 279848, 137019,
    272948, 220387, 98387, 54393, 38767, 31350, 76543, 253159, 114231, 147069, 133699, 266403,
    225861, 131797, 196286, 131744, 76581, 137774, 170728, 173462, 190215, 57105, 92829, 232801,
    13342, 132384, 12633, 122929, 66776, 122214, 207461, 101760, 93874, 203347, 171422, 272871,
    253415, 78426, 200793, 34877, 165903, 165133, 106860, 344032, 211643, 325965, 349370, 139565,
    16303, 350985, 352512, 359490, 313436, 49126, 160073, 178725, 225373, 315618, 291952, 358571,
    81918, 133048, 358604, 316580, 240701, 239574, 361040, 20513, 108803, 137093, 21482, 339631,
    108891]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [63103, 52746, 27473, 235659, 248687, 128, 232082, 214863, 48196, 91397, 33629, 127272, 34794,
    186, 111545, 75743, 397, 260, 33842, 54905, 130026, 127094, 37649, 117783, 145500, 101072,
    219576, 63461, 206922, 31231, 32174, 250452, 164591, 211758, 31322, 252537, 75658, 23112,
    80549, 11047, 55741, 51056, 55792, 86879, 111996, 127596, 243107, 170330, 192110, 221975,
    127284, 55252, 222022, 155289, 56178, 196747, 92741, 66572, 39345, 130002, 243084, 38591,
    260731, 10174, 23672, 10078, 170388, 34502, 55482, 147069, 166038, 24403, 135078, 203632,
    76581, 57895, 137400, 53403, 183640, 121606, 306187, 138449, 307540, 36261, 3704, 58364,
    289286, 4029, 78489, 279848, 135352, 75786, 54393, 83310, 224969, 2128, 104448, 1292, 162688,
    23441, 176455, 173370, 42080, 266407, 146577, 128039, 65350, 83792, 56801, 137774, 87421,
    190215, 275283, 131184, 25327, 42281, 52808, 65560, 284519, 331391, 267454, 319150, 12578,
    13342, 66720, 118214, 113884, 251806, 207461, 226478, 272871, 253415, 210234, 34877, 106823,
    267688, 43942, 216337, 36534, 211643, 195614, 302253, 272624, 103173, 309932, 44935, 276989,
    326117, 71944, 206859, 315626, 352232, 18214, 335275, 145247, 124968, 361040, 73768, 61995,
    348119, 99429, 358450, 351734, 327831, 336403, 111764, 347138, 20513, 175093, 21482, 339631,
    188534]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [75376, 27473, 248687, 129882, 100783, 33569, 100670, 75473, 128, 98430, 34794, 131582, 127272,
    48196, 219474, 82085, 214703, 75743, 38333, 102515, 214938, 161565, 170330, 86769, 33834,
    27646, 145500, 31231, 219682, 130026, 50235, 75965, 1603, 219576, 211758, 31322, 55792,
    111996, 37649, 260730, 250454, 10414, 192110, 221975, 153207, 305266, 220387, 163069, 54393,
    252683, 80555, 243084, 104951, 215139, 10678, 42080, 166038, 147239, 24403, 173462, 190215,
    137400, 12578, 130527, 113884, 210234, 131466, 279848, 34877, 272948, 195543, 114964, 135352,
    252536, 104448, 76543, 11163, 98782, 49606, 4356, 146577, 184190, 170628, 56304, 98565,
    196286, 65350, 131744, 56801, 76581, 137774, 161573, 87218, 275283, 98695, 247448, 57105,
    121549, 285146, 191892, 232801, 132384, 272871, 48623, 132092, 171431, 154379, 200793, 195376,
    207331, 4798, 325965, 195615, 26077, 352512, 363063, 279161, 160043, 183379, 178725, 287807,
    189487, 146534, 225373, 360402, 206859, 352232, 45944, 291952, 204780, 145247, 195848, 362282,
    358604, 240701, 239574, 229238, 163972, 358450, 352624, 269532, 33309, 274701, 336403, 20513,
    357864, 21329, 21362, 108803, 21482, 332291, 229767, 325687, 188534, 27410]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [37173, 63103, 235659, 9311, 119825, 91397, 54905, 100783, 83134, 178, 232082, 33569, 33629,
    27646, 214703, 397, 75548, 214809, 130026, 82085, 235645, 127094, 102515, 136633, 222022,
    33842, 50235, 222235, 243107, 117783, 55252, 23112, 10078, 56178, 250452, 85540, 196747,
    84083, 86769, 31322, 252536, 37649, 48277, 10419, 32174, 111996, 127596, 50921, 78201, 130002,
    343890, 75658, 83310, 234876, 2128, 252656, 38597, 89416, 980, 10812, 76543, 10414, 23753,
    80917, 87218, 184235, 65541, 183640, 112218, 121606, 39345, 289286, 38890, 106823, 40546,
    220387, 224969, 243084, 31797, 11047, 1370, 1404, 10174, 1292, 23441, 11163, 176455, 92685,
    2017, 286883, 137774, 215506, 173462, 247448, 52808, 284519, 232801, 36261, 13342, 226894,
    316781, 207461, 284607, 200371, 78489, 279848, 53260, 106860, 43942, 139565, 195614, 363063,
    160073, 250986, 72589, 33015, 259893, 60762, 81916, 163951, 241636, 229238, 361040, 61790,
    260238, 73768, 61995, 99429, 110966, 339631, 136059, 21959]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [35277, 40775, 52911, 9107, 27503, 52744, 22369, 22350, 80193, 198, 29843, 186, 119913, 164240,
    156, 48196, 219419, 33629, 169970, 50807, 260, 214863, 83523, 22861, 22649, 119873, 34794,
    23098, 54567, 127272, 33567, 117779, 91397, 232082, 82106, 85352, 83327, 242823, 9443, 219474,
    38277, 91419, 37263, 318459, 33545, 9356, 200155, 246951, 38407, 230840, 242955, 31231,
    161565, 119949, 111545, 301661, 127177, 9618, 80549, 120428, 144453, 243107, 34227, 236697,
    103411, 127375, 235928, 102383, 145500, 34502, 753, 164591, 31084, 262240, 234876, 219576,
    86936, 170330, 37649, 243084, 30195, 76415, 41129, 41137, 9700, 214913, 614, 10174, 155289,
    129464, 315095, 28459, 111986, 206086, 76677, 248695, 98436, 130026, 309312, 215013, 55741,
    101117, 51056, 86879, 27902, 118008, 31322, 252537, 206922, 91659, 104951, 222022, 219923,
    87095, 196747, 129517, 38353, 120004, 38591, 260731, 248716, 170388, 82379, 114151, 56178,
    54016, 10812, 54085, 188797, 226214, 31909, 190215, 262321, 136596, 121606, 39345, 109986,
    148111, 2943, 156270, 87336, 219840, 241369, 27968, 101072, 32174, 171001, 23240, 23672,
    63920, 170497, 202462, 64478, 206346, 32219, 154222, 155621, 176455, 66494, 247290, 104655,
    2377, 128020, 57722, 203632, 2496, 83792, 163320, 221564, 120702, 77379, 181500, 137774,
    161573, 87421, 131184, 25327, 247165, 278835, 65560, 340158, 85956, 38681, 252752, 11990,
    137400, 53403, 183640, 112218, 284519, 267454, 138463, 240845, 99749, 307540, 200238, 226864,
    262549, 122992, 166857, 253078, 68096, 207495, 170785, 210234, 28329, 112883, 279848, 81456,
    32061, 36425, 132595, 303863, 106823, 220359, 12896, 305266, 181848, 32597, 83310, 87370,
    135060, 104539, 55841, 88679, 159041, 171034, 92574, 98808, 282541, 92603, 226247, 311882,
    318944, 162399, 65264, 65291, 207378, 13002, 159188, 146577, 171124, 56297, 308651, 128039,
    166101, 248779, 31726, 221975, 120818, 56377, 41676, 323046, 92811, 65503, 38830, 243156,
    92268, 12485, 215389, 243203, 102688, 331391, 90110, 152781, 128214, 275853, 207248, 135029,
    319150, 134015, 122897, 12578, 29127, 276495, 66720, 258779, 181552, 14467, 36346, 3704,
    106170, 295099, 253029, 207461, 210641, 306012, 36412, 153348, 3948, 14729, 41852, 171431,
    4029, 106376, 220242, 123042, 42712, 105541, 4097, 200793, 200414, 220372, 114964, 247660,
    90417, 94129, 15575, 58664, 114993, 25983, 101851, 105896, 344032, 235174, 43924, 36534,
    186435, 360539, 322118, 253736, 210797, 139595, 5296, 16396, 190523, 107724, 311161, 352881,
    17265, 295501, 217073, 162621, 336968, 341222, 149662, 153918, 337089, 258154, 258142, 193509,
    45408, 305407, 333085, 308759, 45479, 171976, 302397, 225373, 132769, 171998, 304974, 146197,
    326117, 259670, 71944, 352232, 103249, 18499, 250993, 283668, 294819, 283701, 212992, 308202,
    19270, 330055, 318497, 350534, 282284, 163972, 153099, 352367, 351578, 187892, 27076, 348119,
    274978, 151125, 260274, 239713, 296169, 180356, 111764, 347138, 20513, 21138, 175093, 329321,
    320172, 21482, 307169, 359842, 27210, 231976, 199873, 188534, 221408]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [63103, 40274, 9126, 27473, 102340, 235659, 63118, 75461, 54840, 83107, 40830, 76193, 33842,
    41065, 131578, 103794, 35297, 83276, 129949, 30034, 127325, 229963, 209118, 200183, 55188,
    215080, 249171, 54890, 164313, 225894, 120066, 55792, 86854, 202518, 75658, 257049, 241979,
    320516, 185132, 144743, 31483, 55493, 92741, 195329, 397, 35353, 49588, 54393, 41101, 38710,
    55755, 41234, 183174, 155601, 80832, 173370, 12199, 192110, 135078, 101520, 11943, 166769,
    296626, 242328, 76736, 317378, 241332, 68612, 119258, 43883, 266172, 313628, 190531, 352133,
    333450, 309932, 163951, 168794, 222100, 230440, 218637, 336403, 169416, 169445, 142473]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [257010, 40274, 235659, 27473, 63118, 75461, 63214, 76193, 131578, 37844, 41065, 129949, 169962,
    30034, 127325, 86319, 34771, 323358, 37329, 100670, 48267, 75658, 22876, 23369, 153575,
    153560, 196374, 63244, 326, 229963, 252667, 50283, 55806, 55493, 35297, 320516, 56021, 127704,
    303379, 146863, 153301, 92741, 195329, 156148, 226935, 153366, 67014, 75910, 257049, 219490,
    129447, 215140, 222235, 104487, 41190, 55770, 236601, 76529, 173370, 80657, 101166, 13008,
    135078, 102871, 320085, 122853, 224454, 260825, 296626, 242328, 53169, 200371, 289286, 13630,
    121793, 238225, 219881, 81552, 237695, 43887, 289225, 77881, 99102, 273202, 355527, 313628,
    44742, 303138, 362030, 163951, 324392, 29586, 352448, 48013]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [75438, 27473, 102340, 119849, 129379, 27575, 63118, 91801, 131578, 37844, 30034, 41065, 54840,
    169962, 127325, 607, 86319, 100670, 37329, 40830, 76193, 22876, 302001, 153575, 153560, 63244,
    38333, 225894, 219490, 55792, 77031, 35353, 314613, 252667, 222235, 55568, 340985, 195329,
    84155, 156148, 200371, 241979, 41101, 320516, 129447, 215140, 1052, 1218, 1091, 23286, 236601,
    31483, 55493, 76529, 41493, 265345, 101166, 102871, 122853, 57910, 260825, 118051, 43267,
    296626, 138046, 76736, 290801, 83867, 68612, 114653, 153366, 238225, 177035, 43887, 112983,
    77881, 355527, 362920, 313628, 352135, 259458, 348855, 199147, 168794, 324392, 237719, 230440,
    363280, 224781, 52414, 352448]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [37173, 63103, 9126, 102340, 85303, 22355, 63118, 91370, 235659, 54954, 33842, 41065, 54890,
    35297, 30034, 75461, 129949, 232004, 249171, 48267, 22876, 200183, 252667, 323358, 164313,
    75658, 120066, 146863, 222235, 56021, 10078, 85540, 241157, 55493, 80832, 252325, 28576,
    156148, 32334, 237695, 57608, 257049, 241979, 41101, 224969, 134916, 55755, 104487, 41190,
    55770, 81056, 89416, 303379, 237876, 23441, 92513, 155601, 173370, 43165, 224454, 38850,
    166769, 296626, 242328, 152077, 110202, 200371, 226943, 38897, 67014, 15519, 289225, 77881,
    210310, 353430, 266172, 355527, 313628, 44742, 163951, 348855, 29596, 126088, 151512, 352462,
    136059]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [40775, 52746, 27473, 80193, 22350, 248687, 40830, 29847, 186, 27575, 128, 214863, 54840,
    249171, 83107, 48196, 49496, 119849, 127272, 33629, 169970, 119949, 33567, 82106, 100670,
    22649, 33545, 9356, 38333, 127150, 242823, 34794, 91397, 30034, 9328, 80244, 704, 131578,
    54890, 127284, 9443, 127325, 219474, 91419, 27663, 38295, 230840, 41065, 161565, 114076,
    31231, 55182, 214913, 607, 314613, 54393, 38469, 252537, 9700, 243084, 30195, 767, 98436,
    225894, 101072, 34495, 211758, 63244, 130026, 151923, 51139, 10678, 144453, 206086, 76685,
    235928, 35353, 51056, 104448, 86879, 120428, 129464, 83445, 28459, 127375, 252627, 170334,
    76529, 34285, 137192, 98601, 219576, 86854, 219682, 31483, 55482, 37329, 41137, 85835, 31084,
    145500, 1218, 87095, 82379, 250454, 55493, 129517, 120115, 120004, 129447, 104951, 23672,
    153575, 55568, 185132, 155621, 192110, 24403, 1976, 202518, 293932, 31322, 103992, 55755,
    155289, 40462, 55792, 41404, 114151, 56178, 131362, 309620, 2194, 166038, 12199, 2377, 207214,
    56801, 76581, 66572, 77379, 161573, 190215, 195329, 262321, 43267, 240865, 137400, 57185,
    121606, 242122, 109986, 258678, 221832, 148111, 2939, 219840, 314586, 206478, 241369, 207331,
    12896, 305266, 114964, 41101, 103496, 10144, 38591, 55959, 152018, 248716, 89359, 144743,
    1741, 98808, 318944, 12076, 51417, 265345, 65291, 56701, 207378, 146577, 11584, 171126, 56297,
    128020, 102871, 137774, 275283, 98695, 65503, 247165, 57895, 243507, 196963, 84155, 92268,
    13110, 284519, 247195, 134015, 99749, 76736, 307540, 230924, 34571, 253029, 207461, 147618,
    166857, 225149, 130002, 207495, 173578, 123042, 133760, 238225, 177035, 153947, 166921,
    279848, 81456, 147429, 211427, 43883, 220372, 135352, 32597, 43065, 58668, 114993, 118491,
    170497, 31448, 165175, 171034, 154222, 41493, 176455, 117961, 104655, 147069, 266407, 3391,
    56304, 65350, 31726, 101520, 272904, 163320, 43135, 120818, 65824, 247391, 240826, 188709,
    122853, 38830, 81306, 42281, 278835, 52808, 109844, 42293, 57910, 65560, 12485, 243203,
    317114, 296626, 102688, 90110, 275853, 191892, 67668, 290801, 121648, 66720, 122179, 14471,
    101732, 118214, 148270, 36030, 67762, 258694, 210641, 262549, 306012, 13558, 29164, 243640,
    68612, 320568, 3948, 48623, 220236, 3007, 171431, 198295, 4038, 210234, 220242, 123038,
    289159, 14800, 42712, 171494, 28329, 13694, 200793, 191732, 303863, 112983, 123305, 160689,
    4821, 216337, 36534, 186435, 312015, 360539, 330428, 309433, 256433, 338213, 110543, 192787,
    139595, 349963, 26077, 16386, 216651, 334739, 233384, 107646, 362920, 149347, 272624, 190523,
    313628, 190531, 312186, 333419, 311161, 244724, 217073, 341222, 359928, 309932, 348018,
    287807, 59640, 135484, 240636, 358525, 337089, 6610, 261329, 268392, 258154, 157505, 193484,
    259458, 208551, 333085, 59979, 167860, 146523, 146534, 225373, 171998, 193685, 236415, 362030,
    281912, 206859, 352232, 124330, 45944, 321767, 150233, 195833, 46147, 145247, 72568, 250993,
    124968, 61096, 348855, 286234, 361282, 168794, 358604, 364189, 298846, 222100, 141416, 282284,
    163972, 277569, 301850, 187892, 73768, 61995, 296107, 230440, 218637, 191058, 351302, 218702,
    358450, 97539, 269532, 260274, 136510, 239713, 296169, 20513, 47430, 21138, 175093, 301865,
    74473, 324623, 357864, 224781, 21362, 52414, 108803, 21482, 359842, 343652, 260639, 199873,
    325687, 277963, 188534, 248886, 256124, 102177, 281474]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [75376, 29825, 22282, 100783, 296, 129379, 98459, 22369, 54567, 326, 33834, 75680, 120066,
    215080, 127161, 102515, 113821, 229963, 247044, 103794, 75743, 86769, 85337, 75896, 163069,
    83310, 104486, 147239, 77031, 279791, 195543, 32157, 38710, 101437, 23240, 91770, 170303,
    31350, 221535, 105015, 271112, 2532, 152781, 191996, 4182, 34877, 272948, 25983, 24254, 51702,
    171000, 1091, 23286, 1306, 49606, 92603, 146891, 65747, 184190, 41650, 88898, 42254, 247448,
    57105, 24518, 181446, 289247, 181552, 272871, 249386, 24105, 131466, 133840, 15575, 44332,
    211553, 183379, 336983, 334819, 45180, 305447, 82944, 204780, 295758, 362282, 340097, 352824,
    311506, 352367, 352624, 199329, 274701, 292858, 142473, 27410]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [75438, 52911, 27503, 63118, 9107, 22861, 164240, 102340, 129379, 119913, 98459, 232082, 76193,
    134114, 219419, 198, 35277, 169962, 37844, 37263, 86319, 34227, 111545, 22369, 248695, 301661,
    242955, 246951, 102383, 127177, 196747, 219490, 206922, 63721, 302001, 76415, 27902, 260,
    63387, 85523, 55252, 85337, 614, 155259, 32174, 101117, 170388, 34502, 323046, 39345, 77031,
    262240, 135060, 236697, 23240, 183174, 243107, 41129, 52830, 203632, 181500, 175696, 38681,
    152781, 267454, 122897, 114653, 59017, 27968, 83310, 80549, 1052, 1091, 23286, 111986, 10812,
    87129, 282541, 92603, 247290, 221975, 221564, 56377, 226214, 25327, 85956, 53403, 92856,
    31923, 181552, 83867, 36074, 122992, 49700, 36412, 175805, 13630, 275123, 137906, 81566,
    132595, 181848, 15575, 43924, 212086, 5296, 313265, 311506, 237719, 176140, 348119, 151125,
    274701, 269757, 329321, 352448, 292879]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [75376, 29825, 63118, 22282, 100783, 22861, 164240, 129379, 104113, 98459, 103773, 33834, 326,
    40319, 75680, 614, 215080, 22772, 102515, 127161, 246951, 113821, 104486, 27902, 41341,
    103794, 75743, 85337, 206922, 302001, 31456, 169962, 63387, 83310, 155259, 196747, 221535,
    39345, 267454, 77031, 279791, 9950, 38710, 170303, 75896, 1091, 170388, 31350, 243107, 33886,
    105015, 80657, 147239, 221564, 106147, 131543, 4182, 263423, 34877, 195543, 114350, 1052,
    23286, 87129, 282541, 146891, 33907, 65747, 279807, 263297, 313371, 84132, 41650, 88898,
    188797, 42254, 28587, 14218, 181552, 36346, 272871, 121793, 249386, 137019, 221644, 248748,
    106801, 3157, 133840, 148988, 211553, 262425, 279161, 183379, 70897, 123978, 353118, 210515,
    214533, 223947, 352401, 150315, 326771, 352824, 348119, 274701, 307155, 292858, 352448,
    318438, 142473]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [52911, 75461, 29825, 40274, 63118, 9107, 22861, 164240, 232082, 75680, 22369, 127094, 83327,
    127161, 35297, 103794, 35277, 120066, 49588, 117779, 134114, 54567, 246951, 111545, 614,
    215080, 229963, 209118, 127177, 83276, 242955, 32174, 76415, 219419, 260, 55252, 215013,
    206922, 247044, 102383, 104486, 34502, 87421, 39345, 75743, 37649, 23240, 170303, 170388,
    54016, 243107, 196747, 118008, 83619, 146891, 221564, 279791, 78489, 249386, 200414, 4182,
    34877, 36425, 83310, 80549, 51702, 135060, 202462, 111986, 159041, 155601, 52830, 282541,
    92603, 78010, 271112, 203632, 2496, 83792, 221975, 188797, 323046, 226214, 131184, 53403,
    152781, 267454, 29127, 181552, 226478, 15482, 272871, 68096, 170785, 32061, 106823, 15575,
    101851, 148721, 5296, 276989, 326117, 259670, 71944, 214533, 313265, 352367, 27076, 348119,
    328198, 347138, 269757, 329321, 142473]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [37173, 22282, 63103, 52746, 22369, 75461, 22350, 22355, 9126, 129949, 128, 91370, 127094,
    119825, 48196, 249171, 127274, 9311, 103794, 235659, 83107, 260, 91397, 54905, 33629, 54890,
    22649, 35297, 178, 232082, 83141, 164313, 33842, 111545, 83134, 37649, 83327, 397, 49588,
    98438, 214863, 48277, 119873, 75658, 120066, 63461, 111632, 127177, 117783, 55252, 83276,
    219576, 75807, 75786, 200183, 215080, 34436, 234876, 257049, 9732, 1292, 309312, 57642,
    120428, 144453, 118008, 80244, 101072, 32174, 55741, 222235, 250452, 85540, 111996, 76171,
    38353, 11047, 10174, 31322, 23612, 56178, 111910, 33861, 243107, 23441, 51826, 31909, 49682,
    136596, 2128, 222022, 260731, 127990, 38763, 31448, 219662, 10812, 64478, 103537, 81306,
    11315, 38850, 38681, 243156, 112218, 122929, 130002, 224969, 31797, 1370, 80740, 130275,
    171000, 55755, 98601, 63920, 41190, 129464, 89416, 10078, 170388, 82379, 914, 231718, 196747,
    64821, 155601, 206346, 336156, 120702, 66572, 161573, 87421, 25327, 64978, 38830, 224454,
    83849, 166769, 183640, 92856, 251761, 121606, 39345, 14255, 200238, 36261, 226864, 147903,
    215788, 200241, 3704, 262549, 262702, 200371, 2943, 289286, 170785, 78489, 4097, 181624,
    156542, 106823, 41101, 83310, 38591, 63945, 63960, 237876, 92513, 2165, 165175, 81100, 37357,
    318944, 176455, 102822, 173370, 78010, 43165, 2017, 2576, 121059, 104838, 247130, 131192,
    42281, 52808, 185594, 12485, 284519, 331391, 152781, 289247, 98725, 57225, 128239, 31928,
    307540, 13342, 101677, 276495, 300131, 37694, 235057, 176591, 39439, 36346, 100404, 58364,
    113884, 57430, 119174, 37412, 43510, 105457, 138626, 53169, 3948, 148111, 231820, 290663,
    129652, 25734, 4693, 14826, 87581, 279858, 196851, 67395, 135339, 220359, 90417, 94129, 25983,
    106860, 319327, 36534, 312001, 360539, 161375, 285615, 322118, 116285, 139595, 195614, 302253,
    238652, 266172, 116490, 293734, 250986, 250993, 163951, 168794, 320253, 318497, 182673,
    352367, 187892, 180182, 229306, 99429, 306982, 111764, 347138, 40648, 229472, 311778, 328492,
    250675, 281273, 316005, 272188, 151512, 130898, 86253, 307169, 339631, 359842, 130943, 21672,
    136059, 234764, 256052, 282794, 327157, 195179, 126903, 99524, 62971, 343715, 221408]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [40775, 85303, 54796, 75680, 49496, 146, 704, 100783, 75548, 214809, 232004, 27663, 82106,
    235645, 35353, 136633, 55188, 30195, 76685, 9254, 63244, 302055, 76122, 235962, 102515,
    159009, 81056, 35636, 23753, 25104, 29847, 89247, 104486, 1157, 248716, 145523, 10661, 250930,
    258603, 41676, 202518, 152077, 87336, 220387, 4344, 28116, 101437, 91770, 64380, 86854,
    104655, 28859, 120818, 92811, 215506, 48682, 56574, 65541, 12633, 43284, 32334, 14471, 14510,
    12668, 210641, 68642, 206478, 166921, 106810, 15112, 53544, 250560, 313628, 190531, 295050,
    260238, 218637, 328198, 133245, 341655, 250267, 311425, 346648]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [35277, 85303, 164248, 156, 198, 83523, 230840, 235962, 31231, 196778, 169970, 232004, 119949,
    82106, 200155, 214809, 236697, 33567, 89247, 30195, 146863, 211756, 48267, 241979, 88449,
    29843, 9700, 86334, 135060, 104487, 146784, 153740, 248694, 34285, 130026, 28116, 80549,
    91659, 24272, 252667, 51056, 215099, 81056, 753, 323358, 170330, 258603, 170729, 340158,
    242282, 53403, 13360, 253078, 87336, 32061, 57608, 134916, 91770, 86879, 103945, 241157,
    104655, 120818, 65826, 41676, 92811, 56574, 278835, 65560, 144985, 247502, 152077, 230071,
    14467, 203411, 118214, 106170, 138600, 210641, 306012, 215894, 68642, 253415, 210234, 131457,
    67014, 166921, 36425, 237695, 202262, 15519, 15112, 289225, 344032, 235174, 190531, 271845,
    286082, 286194, 213208, 347365, 352625, 133245, 85090, 175093, 332536, 320172, 40671, 200087,
    311427, 229933]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [40775, 35277, 75680, 164240, 82106, 156, 83523, 230840, 80193, 198, 31231, 169970, 242823, 704,
    614, 35353, 607, 236697, 30195, 211756, 63244, 145500, 55188, 86334, 86854, 185132, 55493,
    76685, 41137, 119949, 80549, 243084, 91659, 135060, 23672, 104486, 86879, 114151, 753, 170330,
    258603, 41676, 190215, 340158, 202518, 53403, 15482, 87336, 130026, 31084, 91770, 51056,
    55792, 248716, 104655, 120818, 65826, 92811, 170729, 57895, 278835, 226830, 76736, 241332,
    14471, 34571, 67762, 106170, 210641, 306012, 253415, 166921, 32061, 15112, 293932, 235174,
    339146, 313628, 190531, 350534, 282284, 218637, 218702, 358450, 328198, 296169, 20513, 175093,
    320172]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [85303, 37837, 54796, 22427, 75680, 156, 100783, 198, 169970, 86800, 214809, 102515, 232004,
    89247, 33567, 302055, 55408, 136633, 88449, 235962, 34285, 159009, 10661, 146784, 35636,
    323358, 23753, 29847, 235645, 76551, 103440, 24272, 104487, 1221, 1157, 88941, 221484, 81056,
    145523, 753, 250930, 170330, 25106, 65487, 152077, 13360, 253079, 314586, 91154, 82303,
    220387, 134916, 86334, 160926, 1651, 38498, 86854, 241157, 81079, 28859, 120818, 318230,
    48682, 135093, 65541, 205671, 77520, 12633, 66720, 230071, 32334, 14467, 14510, 203411,
    106170, 12668, 258785, 210641, 68642, 131457, 67014, 166921, 32061, 15519, 106810, 93409,
    43745, 30116, 53544, 69941, 52650, 207923, 351172, 125934, 213208, 347365, 260238, 133245,
    341655, 250129, 21030, 332536, 50572, 142874, 246849, 98343]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [80193, 29825, 22282, 22329, 22350, 27599, 248687, 103794, 29874, 249171, 214828, 91437, 152978,
    91441, 100783, 63244, 9356, 22649, 63258, 242802, 127150, 27663, 48169, 91468, 27575, 83523,
    164328, 75743, 33834, 102515, 252536, 704, 113821, 31111, 38306, 377, 38295, 54354, 230840,
    63523, 210837, 225678, 80359, 214938, 88410, 35534, 83295, 314613, 271056, 54393, 76318,
    120115, 541, 55203, 151923, 35552, 163069, 31246, 83188, 607, 250776, 120084, 63898, 89330,
    31095, 9727, 50823, 119740, 76260, 1306, 114151, 478, 101437, 34854, 75826, 104448, 164687,
    104486, 1059, 34448, 80754, 55755, 64044, 51139, 242219, 38469, 33886, 215170, 1603, 55902,
    104400, 176310, 144453, 112310, 113832, 56233, 127440, 183865, 237272, 38710, 170303, 99958,
    185132, 55390, 197689, 10144, 266024, 163300, 64440, 779, 23193, 252683, 101414, 76808, 1279,
    41281, 214380, 41298, 55493, 41137, 1404, 76507, 120365, 146839, 31350, 127347, 89123, 35636,
    302543, 83619, 100269, 38767, 35841, 154062, 120391, 91811, 131680, 50418, 38544, 155288,
    196286, 57105, 202591, 159039, 165214, 243248, 92566, 105015, 56701, 266407, 81191, 313371,
    23769, 262133, 56297, 147239, 128054, 185508, 343843, 256281, 247342, 225097, 41650, 176486,
    272904, 1999, 222045, 34972, 166218, 24476, 200199, 240826, 104853, 122853, 81295, 101055,
    236008, 53149, 185948, 165561, 111249, 164027, 2194, 160945, 98782, 219969, 51394, 215405,
    207060, 146891, 171126, 56304, 163134, 226348, 31726, 163320, 146597, 76581, 25246, 146475,
    41676, 152908, 147000, 137774, 173441, 130483, 275283, 128141, 173497, 240347, 57910, 235791,
    50649, 262681, 166277, 32271, 81374, 135125, 207248, 93006, 115101, 130527, 101711, 211036,
    67762, 112703, 78374, 177338, 132092, 148135, 23800, 3054, 121871, 143266, 106649, 118421,
    235712, 211427, 297555, 24933, 272948, 114964, 118444, 185411, 202747, 261749, 14135, 77208,
    92513, 165141, 181477, 215232, 49606, 119756, 65670, 109928, 65747, 284175, 236195, 261286,
    2532, 101032, 43135, 82608, 42254, 51470, 11302, 306162, 77500, 181446, 284211, 66092, 147551,
    115108, 241332, 137868, 300132, 66776, 36295, 94173, 222571, 51496, 143211, 3624, 4478, 66879,
    339094, 34571, 13448, 4595, 181766, 34579, 48725, 207461, 166322, 221830, 147618, 3888,
    211870, 106296, 200300, 253415, 220236, 127877, 223727, 209358, 130379, 153816, 66197, 301689,
    206478, 84303, 249386, 166407, 42738, 253326, 131466, 171494, 138311, 196851, 144564, 34877,
    42826, 77638, 132510, 38101, 32068, 270345, 25841, 215951, 112948, 190358, 105789, 36494,
    90410, 211454, 159287, 34047, 237343, 58668, 77906, 14163, 165175, 117950, 28859, 152117,
    111653, 276351, 37673, 232639, 34914, 132384, 122179, 103585, 154306, 213793, 4515, 100404,
    222438, 250477, 155329, 101760, 202674, 145989, 48769, 232755, 93932, 48787, 115325, 284438,
    135288, 272871, 148126, 165732, 198295, 123017, 123042, 293866, 154379, 4750, 82663, 156606,
    173911, 68233, 170488, 203360, 93265, 89041, 14957, 326555, 190325, 331890, 177164, 165903,
    67446, 12933, 4798, 165133, 202518, 32278, 14269, 200943, 248922, 232708, 170780, 37439,
    49708, 257619, 13558, 326528, 230102, 77659, 256368, 135339, 299554, 99106, 197054, 303902,
    253492, 350007, 216267, 156826, 347980, 352511, 139083, 275879, 238404, 94356, 106987, 156865,
    227145, 203981, 274780, 244035, 265440, 309573, 347414, 344032, 69380, 350966, 148487, 139250,
    103043, 333772, 281813, 312026, 272520, 304063, 161356, 352852]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [111389, 15953, 207812, 139542, 139565, 70100, 212183, 16303, 349963, 350985, 202810, 313902,
    26077, 352512, 70322, 190509, 253933, 119652, 149106, 331468, 339337, 291414, 212298, 167654,
    280199, 273369, 293577, 355058, 16883, 178474, 44582, 107646, 313628, 352967, 190531, 178552,
    44619, 312186, 118658, 254012, 49142, 352550, 248835, 227935, 116954, 279161, 193207, 272687,
    91285, 118682, 139940, 309885, 227972, 174369, 254071, 311543, 352220, 157324, 291492, 236357,
    143446, 289317, 335634, 228049, 359796, 312224, 152340, 182271, 296543, 140103, 251282,
    359822, 311632, 241389, 285728, 346006, 17389, 103663, 196875, 305341, 343767, 228127, 132721,
    352566, 59716, 45180, 95426, 270622, 135484, 358525, 291890, 291919, 123717, 123733, 289478,
    228243, 149753, 193445, 261329, 281841, 258154, 17600, 352298, 325719, 162971, 193497, 6844,
    362165, 319027, 217291, 306621, 306634, 217357, 146534, 39792, 86551, 157717, 124011, 45578,
    210509, 223019, 71778, 144367, 167967, 128867, 124031, 172062, 352585, 157796, 236415, 300561,
    233815, 124068, 124106, 212649, 281912, 223947, 289648, 358024, 323723, 272547, 347789, 82898,
    162162, 270047, 354805, 320995, 344118, 328478, 275518, 328912, 212763, 341983, 45944, 321767,
    195833, 291952, 214064, 7505, 245219, 204780, 213955, 146265, 158120, 60197, 187359, 295758,
    124555, 198830, 271847, 103263, 161024, 60342, 202917, 250993, 293679, 314564, 233915, 317183,
    141117, 79628, 310626, 320456, 60846, 359832, 249985, 362282, 310199, 310668, 316557, 19131,
    141202, 299975, 199147, 280873, 61500, 201980, 19347, 168794, 172264, 265604, 351205, 358604,
    73076, 218101, 221062, 222100, 19508, 150826, 8696, 283948, 130785, 360513, 174828, 344913,
    282284, 290378, 213162, 133119, 245862, 286342, 180042, 287165, 264750, 141709, 20071, 288962,
    352824, 277543, 354610, 33202, 218567, 281097, 246014, 160445, 47341, 293788, 351572, 187892,
    61951, 126083, 306955, 296111, 230440, 296115, 191076, 210535, 304661, 349741, 229371, 73889,
    62129, 352624, 40635, 235390, 97539, 126174, 180310, 197492, 33309, 260301, 296169, 274701,
    62276, 108044, 39988, 62312, 113385, 229463, 20535, 230963, 191181, 282451, 346159, 237842,
    250671, 143890, 269633, 74279, 205428, 260435, 234526, 200658, 188281, 234594, 232350, 229523,
    352775, 34102, 142226, 142240, 20981, 208809, 282365, 321302, 108466, 117348, 313736, 287070,
    318120, 311398, 286592, 328213, 218989, 74522, 296290, 74542, 288757, 301895, 357864, 21329,
    108803, 21409, 40132, 310437, 85190, 334702, 21482, 305189, 246581, 277760, 250727, 234695,
    318438, 343652, 142473, 255655, 313607, 332291, 312907, 334208, 260639, 199873, 21664, 352255,
    74739, 279619, 223394, 80037, 194921, 213584, 278403, 40677, 299268, 102133, 337435, 255820,
    194983, 338025, 142633, 210725, 199998, 200759, 293564, 181161, 75082, 200055, 49371, 75099,
    321412, 219284, 308577, 219317, 117634, 343820, 338622, 188534, 129342, 256133, 297269, 22106,
    118859, 324232, 27410]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [75376, 52, 50681, 90900, 9076, 40775, 63120, 27516, 54811, 27473, 22369, 221455, 33529, 75512,
    83134, 40851, 219453, 232005, 63193, 49496, 33569, 50800, 75473, 127089, 98459, 53924, 172730,
    75548, 31036, 119849, 89211, 231396, 163382, 80264, 296, 103773, 111877, 206201, 75680, 9443,
    28021, 27620, 75858, 27799, 9806, 242860, 214967, 184824, 34794, 211017, 80373, 80245, 197262,
    260691, 40319, 55294, 9290, 214809, 89267, 242845, 134827, 133629, 302001, 214703, 113784,
    9499, 89411, 56073, 82266, 23672, 37955, 303363, 98438, 56120, 28038, 113792, 75896, 76122,
    23612, 35391, 120201, 214909, 1419, 40462, 100960, 219592, 219634, 345738, 197656, 191292,
    33682, 31635, 28734, 105086, 101401, 100944, 91040, 55806, 41215, 64513, 219662, 309381,
    10678, 241051, 175418, 22692, 80480, 236617, 28447, 80804, 247008, 64108, 175561, 76302,
    146779, 257580, 226358, 54428, 113043, 4327, 54529, 215139, 76040, 134619, 23286, 120556,
    104248, 219612, 30081, 252627, 31400, 76529, 117972, 12132, 271112, 171115, 207191, 258418,
    181413, 54082, 290818, 30106, 188796, 243484, 258896, 98695, 109940, 118051, 176500, 130051,
    78268, 203772, 130009, 195380, 256363, 177056, 216124, 42007, 129710, 3195, 31289, 32174,
    101091, 202556, 103960, 23629, 221535, 164857, 171053, 176448, 203648, 185875, 215419, 160568,
    2349, 215652, 84134, 261843, 138022, 120993, 154294, 57057, 263249, 109800, 114383, 101217,
    104873, 28587, 191709, 13162, 191892, 13239, 240394, 226894, 88496, 196820, 58328, 290675,
    111305, 198311, 118340, 128549, 238225, 153207, 263484, 166481, 13931, 278738, 166605, 105793,
    84403, 118152, 293932, 220385, 28132, 260730, 27852, 55974, 22844, 230893, 55427, 80586,
    35323, 185854, 1741, 89644, 155621, 137992, 325886, 65196, 43116, 102804, 53079, 337686,
    261737, 164979, 48424, 147147, 65503, 81297, 114322, 101595, 203332, 263333, 240355, 92899,
    122060, 66110, 152076, 51933, 352714, 2788, 68519, 159237, 226431, 36363, 93777, 165753, 4038,
    249403, 293978, 147407, 111316, 43632, 48908, 177172, 93383, 231237, 290187, 112979, 3157,
    29410, 185838, 43067, 25983, 68901, 118490, 340717, 361243, 139138, 333392, 364032, 308927,
    43985, 227408, 184389, 216952, 149404, 160043, 162093, 274791, 204365, 103924, 297234, 101989,
    309902, 186852, 268088, 289379, 299743, 305360, 71484, 45608, 254427, 347819, 288150, 79364,
    298525, 160255, 228665, 72556, 254668, 201863, 363645, 124958, 305522, 363899, 228837, 60901,
    361403, 204938, 35181, 306860, 334123, 172288, 332867, 350280, 245774, 277466, 288411, 90884,
    79882, 61865, 262115, 355401, 274223, 246068, 20286, 269479, 136452, 107834, 333172, 353603,
    352755, 315955, 339062, 108891, 199824, 332547, 341670, 265062, 265082, 173027, 344771,
    188478, 277921, 21886, 338587, 336139, 48013, 75234, 50625]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [38260, 54783, 246903, 127017, 9126, 63118, 258488, 158869, 65, 34835, 111544, 52943, 119824,
    27502, 130261, 111520, 55089, 91643, 22509, 37882, 143097, 240196, 206332, 103474, 75703,
    91579, 38400, 131147, 154006, 9244, 131067, 112076, 104540, 91935, 98511, 81264, 56936, 92922,
    68412, 185088, 49663, 111563, 171008, 129468, 248716, 54577, 82379, 56801, 39275, 136696,
    11907, 200858, 112055, 234922, 293896, 320550, 115556, 220371, 347644, 32143, 138345, 289834,
    200532, 347313, 326890, 53826, 107807, 296608, 347534, 313202]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [75396, 41, 37184, 82106, 100670, 54840, 29847, 119949, 129882, 63118, 34835, 91579, 119824,
    34285, 35353, 104540, 22576, 75703, 22604, 91935, 305259, 75749, 144384, 41404, 28459, 103410,
    195262, 50926, 130020, 86652, 129468, 76565, 161565, 224958, 173346, 293896, 340127, 145587,
    10122, 82379, 196359, 76685, 243233, 161264, 104655, 120812, 232025, 185971, 13679, 4182,
    171520, 235928, 104951, 55959, 30195, 248716, 12051, 170549, 78010, 54652, 147069, 77379,
    146981, 132240, 65993, 200858, 93128, 138193, 210234, 241369, 166461, 279848, 248748, 293284,
    195543, 30307, 267753, 291245, 211553, 345983, 26220, 262425, 191301, 190625, 208395, 130648,
    280529, 236641, 72568, 326890, 328198, 20513]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [38260, 54783, 29847, 63118, 129882, 54840, 158869, 34835, 111544, 160454, 119824, 27502, 52943,
    130261, 152857, 91643, 111520, 305259, 119949, 91579, 297361, 37942, 10731, 9244, 35353,
    86652, 104540, 131147, 55315, 130020, 63400, 131067, 34293, 112076, 129468, 91935, 143097,
    293896, 185651, 235928, 185088, 111967, 171008, 164713, 54577, 56801, 146981, 39275, 136696,
    57895, 166769, 53404, 112055, 177269, 3669, 93172, 90326, 176685, 181893, 32143, 113062,
    190625, 236641, 289834, 218475, 347313, 326890, 53826, 344164, 347534, 313202]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [38260, 54783, 41, 246911, 82106, 127017, 29847, 54840, 258488, 9126, 34835, 65, 119949, 30989,
    130261, 120066, 10331, 50909, 55089, 185138, 240196, 154006, 27502, 129861, 75703, 31483,
    114993, 75749, 104540, 143097, 144743, 183505, 56936, 350752, 50929, 91770, 111563, 171008,
    112076, 129468, 10043, 132240, 92829, 258651, 112055, 92922, 185971, 293894, 128301, 303337,
    217073, 95077, 140271, 200532, 218475, 107807, 328198, 293711]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [41, 75376, 40775, 52, 75396, 34170, 27473, 29847, 129379, 48196, 100670, 82106, 54840, 91397,
    119996, 49496, 50734, 119949, 53924, 50909, 98459, 131582, 219445, 119849, 129882, 38333, 296,
    22576, 9443, 27620, 103773, 100644, 242966, 235928, 85337, 75749, 40319, 133629, 188683, 9950,
    40985, 136613, 34285, 85835, 75896, 98436, 145500, 55294, 10678, 63387, 31084, 34794, 76102,
    23157, 129447, 89411, 23286, 33682, 195262, 76685, 35353, 103992, 23672, 31448, 28459, 130026,
    23591, 55792, 80804, 10051, 161565, 297614, 279288, 305259, 240210, 111085, 49888, 1091,
    109976, 160527, 345738, 131362, 31643, 170334, 9288, 114350, 215139, 10220, 41215, 82379,
    41404, 252627, 85555, 37329, 28360, 56213, 104951, 28038, 260730, 55959, 30195, 56073, 56417,
    65993, 144496, 101623, 340127, 177056, 114993, 243084, 54529, 120556, 56178, 250454, 89359,
    76529, 321796, 104655, 2296, 42080, 12132, 131153, 207214, 102871, 1976, 87394, 134015,
    171431, 220242, 42712, 279848, 263423, 220372, 305266, 166669, 135352, 30307, 80555, 91915,
    152018, 248716, 10084, 243233, 12051, 1741, 155621, 147069, 232687, 1833, 279807, 89745,
    166038, 2377, 192096, 236215, 98565, 101551, 120812, 56801, 261725, 77379, 161573, 147314,
    87218, 109834, 98695, 188709, 38806, 104684, 232025, 195329, 65503, 247165, 147770, 109844,
    112379, 262321, 13110, 42425, 57185, 296626, 90110, 177254, 185981, 32304, 14471, 36327,
    198244, 145972, 3007, 42672, 131543, 253300, 173578, 210234, 53198, 133760, 146022, 147407,
    241369, 128569, 48921, 3157, 43067, 48971, 293932, 32132, 55605, 129468, 203850, 243229,
    137652, 221535, 112334, 225062, 54652, 11548, 215413, 56263, 65291, 263297, 295075, 91936,
    13008, 184190, 308650, 170628, 92733, 247346, 101520, 83492, 88898, 147117, 241269, 120993,
    146981, 230021, 230713, 51864, 297387, 190215, 121432, 101190, 11290, 42281, 114322, 131508,
    278835, 263249, 11908, 185341, 137400, 28587, 53424, 317114, 102688, 176554, 247553, 251680,
    226577, 118214, 93128, 159237, 148270, 106147, 338079, 177387, 4038, 191996, 289159, 238225,
    112883, 105631, 137019, 248748, 84388, 112983, 195543, 160693, 133840, 68901, 318719, 203928,
    161880, 148394, 192539, 294034, 184705, 306275, 78958, 233164, 43987, 340808, 69520, 360539,
    341075, 103060, 139595, 198585, 302255, 16354, 157028, 174151, 334739, 222832, 211553, 313904,
    84601, 363063, 259316, 26220, 139919, 160043, 190625, 17274, 352864, 59376, 241584, 341222,
    299719, 189441, 210357, 59640, 132755, 228154, 167860, 146523, 132768, 273611, 149903, 353118,
    195752, 280529, 7230, 362030, 124118, 323690, 174648, 26697, 236641, 72568, 251998, 124702,
    296585, 254753, 286158, 343365, 61096, 314729, 182596, 332867, 350278, 130181, 310263, 340097,
    350861, 345298, 331281, 326890, 205263, 292668, 103283, 337382, 304646, 218702, 191117,
    358450, 269532, 20513, 52414, 292858, 277759, 255602, 342944, 359842, 319825, 108891, 248886,
    281474, 63072]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [90900, 9076, 232005, 33529, 37256, 22369, 31036, 33569, 231396, 75473, 214703, 206201, 80264,
    155146, 303363, 221455, 50800, 22509, 75680, 120066, 213705, 206922, 184824, 98582, 37942,
    86769, 242860, 1419, 104540, 37955, 10903, 224958, 214031, 88441, 137979, 127563, 76565,
    196359, 120167, 83461, 144743, 261480, 274500, 13679, 4182, 171520, 75965, 302001, 80480,
    1651, 28447, 247008, 31483, 238273, 247256, 43116, 173346, 171115, 54082, 290818, 286884,
    24020, 31769, 103578, 266842, 253348, 153207, 84403, 3195, 101401, 1052, 40462, 23612, 219612,
    23629, 219758, 117972, 12199, 258418, 84132, 176796, 121358, 164970, 322979, 81297, 207146,
    136939, 77428, 132292, 58067, 240394, 152076, 144924, 283111, 111305, 198311, 249403, 118340,
    221644, 290187, 58598, 24254, 118490, 340717, 238372, 320101, 216370, 161984, 325965, 345983,
    49158, 262425, 354076, 238906, 324504, 289797, 305522, 201371, 260086, 172288, 180093, 90884,
    246068, 20286, 73988, 246246]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [82018, 9121, 63118, 22861, 214893, 214863, 22772, 104113, 33545, 219474, 127161, 169970, 326,
    155146, 30034, 9328, 109598, 219518, 196707, 614, 111583, 219682, 127272, 33567, 206922,
    31152, 31231, 155259, 51056, 213705, 41341, 31456, 104110, 285114, 101072, 127563, 86879,
    33629, 22509, 80244, 302001, 109712, 767, 164590, 243107, 275106, 171520, 31322, 104424,
    23485, 196359, 83461, 248695, 80657, 1847, 290818, 240327, 83665, 65824, 261737, 114269,
    99749, 77031, 274500, 198311, 121793, 91133, 4182, 3195, 38591, 101401, 55974, 1052, 113793,
    153575, 54582, 247012, 117898, 98808, 43116, 176455, 170568, 207378, 84132, 128020, 131813,
    236746, 196963, 12485, 132292, 14218, 156575, 12533, 275853, 122167, 161688, 106082, 279791,
    253253, 123038, 81456, 53505, 221644, 106801, 102548, 222699, 216337, 44332, 262425, 354158,
    123348, 59352, 351856, 238816, 238906, 240636, 171998, 210515, 150233, 150315, 326771, 125370,
    348119, 277669, 218652, 351302, 260274, 29657, 299252, 102177, 169937]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [90900, 9076, 82018, 232005, 33529, 104113, 37256, 119824, 214893, 55098, 50743, 33569, 231396,
    75473, 219474, 214703, 35496, 22604, 219518, 134827, 301651, 303363, 155146, 33567, 326,
    196707, 30034, 80264, 63320, 206922, 31152, 184824, 51056, 37942, 219682, 213705, 9328, 31231,
    10903, 41341, 214031, 23629, 88441, 302001, 127563, 224958, 120167, 83461, 767, 190019, 13679,
    441, 131067, 1419, 109712, 104540, 153575, 37955, 821, 196359, 134897, 247256, 1847, 171115,
    261480, 54082, 290818, 31769, 14218, 103578, 274500, 121793, 153207, 171520, 115624, 3195,
    86769, 101401, 1052, 113793, 28447, 247012, 161264, 219758, 98808, 155218, 43116, 117972,
    207378, 84132, 283001, 286884, 261737, 243772, 303293, 121358, 128117, 322979, 135093, 81297,
    121148, 175707, 77428, 84205, 161688, 106082, 122969, 111305, 198311, 249403, 118340, 41888,
    81456, 221644, 118490, 216370, 94538, 44332, 314684, 261030, 37782, 262425, 59352, 238906,
    210515, 297027, 322527, 326771, 223084, 172288, 180093, 246068, 351302, 307155, 108831, 29657,
    299252, 98335]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [82018, 214893, 160461, 98430, 219474, 33569, 75473, 172730, 326, 155146, 127272, 33567, 109598,
    30034, 27706, 75680, 80244, 219518, 120066, 215080, 219682, 104110, 51056, 285114, 31152,
    31231, 4182, 22509, 54988, 127563, 104424, 275106, 211359, 152781, 91133, 214703, 86769,
    31322, 1651, 103909, 91770, 120581, 31483, 155218, 165221, 117972, 219985, 240327, 83665,
    2713, 114269, 99749, 122167, 161688, 207495, 198311, 153207, 24254, 32157, 118490, 41101,
    101401, 55974, 171000, 1052, 113793, 23612, 54582, 247012, 144743, 117898, 171034, 164857,
    43116, 173346, 271112, 12199, 131813, 236746, 66572, 24020, 247448, 196963, 12020, 12533,
    92899, 58067, 12578, 121648, 294989, 283111, 253253, 314586, 123038, 128558, 195376, 81456,
    53505, 221644, 303863, 58598, 102548, 107327, 257426, 216651, 345983, 311161, 244724, 59352,
    351856, 274587, 336983, 238816, 124330, 322527, 194012, 135621, 199265, 29657, 109464, 169937]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [75376, 90900, 9076, 37184, 63118, 27516, 22369, 54811, 29847, 27473, 91397, 54840, 33529,
    129379, 63183, 144830, 232005, 100670, 83134, 221455, 33569, 40851, 119949, 40914, 49496,
    31036, 22576, 75473, 158869, 37256, 35496, 53924, 119849, 27620, 219445, 163382, 103773,
    119824, 235928, 98459, 129882, 63400, 109556, 155146, 9290, 35353, 80264, 22604, 158949,
    184824, 34794, 91579, 113784, 10107, 55294, 231396, 197262, 242845, 230624, 75703, 98438,
    40319, 302001, 211017, 133629, 10678, 29946, 131067, 152857, 214967, 9565, 75896, 55792,
    184614, 88441, 37329, 144384, 80373, 98582, 34293, 294832, 28459, 224958, 213705, 195262,
    76685, 129449, 28034, 103992, 49888, 1081, 37942, 56073, 22692, 63355, 260730, 100964, 41404,
    309381, 196359, 161565, 33682, 83461, 80519, 23672, 219592, 104540, 30195, 89411, 37955,
    345738, 203580, 120201, 305259, 55315, 23629, 76529, 54529, 80480, 56120, 127563, 104951,
    164713, 55817, 41215, 80804, 241051, 247012, 31635, 175593, 146582, 261480, 54082, 98695,
    31769, 28132, 215139, 100944, 84077, 173184, 23286, 219612, 89374, 10731, 35323, 321796,
    238273, 247256, 171053, 89509, 188911, 143144, 290818, 81297, 131508, 53404, 29103, 143325,
    274500, 293896, 226894, 144924, 93118, 340127, 118152, 113043, 4327, 31289, 101401, 1052,
    109712, 230893, 56168, 28447, 120556, 89359, 161264, 137652, 219758, 137979, 261404, 185875,
    117972, 160568, 295075, 207214, 28199, 308650, 337686, 92733, 176796, 1976, 261737, 138022,
    56417, 65993, 104684, 232025, 11290, 65007, 42281, 207146, 137402, 130051, 28587, 42425,
    57185, 58026, 103578, 240394, 66110, 238296, 153800, 68519, 3669, 220242, 13679, 118340,
    238225, 153207, 191749, 171520, 177056, 203810, 177426, 240853, 166481, 278738, 84403, 181893,
    77924, 215959, 1419, 129468, 221535, 65196, 112260, 43116, 54652, 147069, 258603, 271112,
    171115, 13008, 258418, 84132, 133645, 120812, 88898, 56801, 261843, 286884, 25261, 128117,
    322979, 161573, 109834, 57057, 135093, 114326, 203332, 185594, 263249, 114383, 175707, 101217,
    112184, 121217, 83849, 166769, 215743, 203772, 189082, 122140, 32304, 152076, 176890, 279812,
    203141, 128293, 303125, 51933, 14471, 93128, 240294, 338079, 138193, 130009, 4038, 111305,
    198311, 210234, 53198, 24696, 249403, 147407, 110263, 145715, 128569, 166461, 195376, 279848,
    188741, 90326, 132516, 89037, 123168, 305911, 36479, 156405, 171590, 176685, 13931, 175836,
    231237, 166605, 105793, 221644, 290187, 248748, 293284, 112979, 3157, 195543, 332849, 113007,
    211963, 133840, 25983, 3195, 30307, 118490, 184705, 263532, 262779, 285446, 161988, 325965,
    103060, 259258, 291245, 352912, 334739, 211553, 216952, 261030, 26220, 262425, 160043, 162093,
    354076, 204365, 101989, 6003, 278508, 191301, 190625, 352864, 304195, 223922, 34621, 299719,
    189441, 136803, 59640, 71382, 353118, 298266, 306659, 273635, 135552, 354412, 71961, 79364,
    150242, 350570, 46066, 297027, 26628, 72568, 289834, 305522, 146547, 201371, 97220, 61671,
    317884, 61756, 90884, 347313, 61865, 262096, 326890, 54767, 246068, 20286, 136452, 337382,
    107834, 223973, 210965, 246246, 20513, 246308, 362778, 36997, 200648, 356557, 274353, 180538,
    108462, 108891, 342040, 75060, 169782, 188478, 337469, 75234, 182986, 230596]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [54783, 50681, 40771, 63120, 52, 27541, 50743, 111544, 75548, 80245, 40951, 9244, 34835, 297361,
    197656, 9499, 900, 50800, 130020, 28021, 35391, 214809, 158919, 105086, 10263, 91040, 51163,
    91935, 23612, 219634, 64517, 214031, 131147, 111976, 51378, 257580, 153744, 129710, 89205,
    127089, 111877, 75858, 101091, 202556, 164857, 137992, 100314, 54428, 243484, 57895, 240355,
    112055, 104762, 105931, 191709, 250321, 42007, 32143, 68901, 113062, 148442, 333394, 267753,
    207798, 308927, 44695, 310913, 59594, 303321, 174648, 72556, 53826, 274223, 286451, 188103,
    344771, 313202, 21886, 338587, 336139]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [37172, 41, 40775, 22290, 34170, 50743, 82, 75396, 48196, 50909, 82106, 63320, 22664, 9443,
    55098, 145500, 170334, 80231, 34285, 219474, 301651, 297361, 38333, 76419, 10220, 98808,
    243772, 278835, 173824, 220372, 114993, 34835, 91761, 63988, 56178, 12051, 1741, 155621,
    261725, 303293, 262321, 102668, 250321, 42672, 42712, 115624, 267753, 340808, 349416, 313904,
    314684, 180093, 319825, 307222]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [37172, 54783, 40775, 22290, 75396, 251510, 48196, 50743, 82, 50909, 9244, 63320, 55098, 297194,
    297361, 38333, 75858, 247043, 170334, 80245, 103405, 900, 214809, 34835, 91761, 91040, 64513,
    23146, 315095, 51378, 66411, 32154, 54987, 158919, 206052, 105086, 81028, 27852, 91935, 56178,
    98808, 137992, 261725, 243772, 303293, 121512, 104762, 250321, 58234, 226917, 94073, 148442,
    267753, 241761, 148599, 340808, 313904, 314684, 96946, 218608, 53826, 189915, 74912, 21886,
    297293]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [41, 40775, 75396, 52, 63120, 82106, 50743, 50909, 48196, 206201, 80245, 34835, 9443, 260691,
    170334, 75680, 50800, 34285, 130026, 145500, 214809, 75858, 10220, 91935, 51378, 113792,
    56178, 23157, 214031, 104655, 12132, 257580, 278835, 185971, 36327, 42712, 94073, 111877,
    105086, 27852, 219634, 64513, 248716, 12051, 164857, 137992, 12199, 170628, 87394, 261725,
    243484, 191686, 65503, 24074, 191709, 250321, 165745, 146022, 293978, 58598, 216124, 42007,
    333394, 267753, 308927, 340808, 302255, 313904, 259316, 310913, 59594, 210353, 208395, 280529,
    323690, 174648, 180093, 79882, 319825, 199824]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [41, 52, 75396, 40775, 22369, 29847, 221455, 75512, 98430, 82106, 33529, 54840, 75548, 75473,
    219453, 83107, 49496, 50800, 33569, 119949, 53924, 80264, 214703, 206201, 98387, 22528, 75680,
    75703, 172730, 281, 22509, 9443, 27622, 119996, 296, 86769, 127284, 23672, 75749, 9807,
    318934, 55168, 91770, 200164, 120066, 55294, 9288, 235928, 75965, 40985, 76122, 76565, 76685,
    34285, 98436, 120581, 195262, 35353, 242823, 103992, 215139, 40462, 75896, 10220, 28447,
    37955, 82379, 28459, 33682, 23157, 252656, 98582, 55792, 10051, 305259, 175418, 23612, 91689,
    120201, 31483, 202438, 80480, 56120, 56213, 28038, 1052, 76040, 219654, 191292, 219612, 31635,
    314629, 1651, 55959, 24292, 171000, 23591, 30195, 31448, 247008, 252627, 144743, 76543,
    173346, 1976, 24000, 152781, 112450, 4182, 340127, 113043, 41101, 101401, 109976, 250454,
    89359, 173101, 164857, 104655, 117972, 236563, 12132, 39183, 252987, 92733, 165313, 290822,
    120812, 48424, 51826, 173462, 98695, 243507, 278835, 12533, 222317, 185981, 289259, 144924,
    145011, 57438, 203347, 68628, 133761, 42712, 153207, 279848, 145587, 114993, 293932, 28734,
    104933, 55974, 30143, 10084, 170534, 2167, 243233, 11163, 12051, 82513, 275340, 1741, 35743,
    321796, 155621, 43116, 318944, 102804, 78010, 54652, 271112, 295075, 207214, 91936, 101520,
    101551, 252421, 43167, 133987, 56936, 2713, 80917, 190215, 147322, 101190, 65503, 11315,
    185594, 263249, 11350, 242326, 103578, 232801, 58067, 12578, 198244, 289265, 147996, 144530,
    258678, 201685, 235822, 128459, 59045, 171422, 25734, 42680, 253300, 53198, 241369, 253348,
    112883, 195380, 48971, 30307, 24254, 32157, 220387, 118490, 91909, 248716, 103962, 64469,
    2228, 112334, 89745, 120818, 64957, 24518, 317095, 109800, 104873, 12020, 166769, 215743,
    92899, 13162, 200241, 106233, 171352, 284593, 94217, 14715, 283111, 78426, 30486, 4038,
    130550, 266842, 24696, 51596, 137019, 112979, 58598, 29410, 203713, 43067, 25983, 67575,
    247237, 68901, 318719, 227063, 340717, 238372, 148410, 314825, 321670, 308927, 325965, 139595,
    53581, 198585, 233384, 345983, 268056, 259316, 49158, 160043, 354076, 311840, 101989, 182332,
    6156, 208395, 290582, 337093, 268394, 206823, 17571, 344443, 206960, 312743, 306596, 271732,
    208551, 149867, 53650, 311214, 146517, 280529, 342533, 124118, 240920, 45930, 26697, 275204,
    201863, 334931, 205786, 305522, 338849, 60859, 201371, 288221, 26714, 296004, 306860, 332867,
    310263, 340097, 39966, 218372, 205850, 343507, 62114, 306982, 328198, 293711, 318427, 74092,
    315955, 213427, 86756, 21097, 135882, 47430, 47454, 281293, 126332, 277759, 151637, 47683,
    108891, 281672, 248882]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [75376, 29814, 9076, 27473, 63120, 9126, 258488, 127017, 109545, 83134, 80245, 98459, 31036,
    35297, 30989, 111877, 89267, 40319, 22434, 209118, 34794, 260691, 23240, 303363, 130261,
    103773, 231396, 211017, 242860, 232005, 55089, 154006, 134827, 345738, 197656, 10903, 185138,
    50909, 113792, 309381, 33678, 10678, 10331, 118012, 236617, 104341, 241051, 76302, 183505,
    240196, 41215, 219634, 10043, 89411, 65060, 155601, 253159, 238273, 170434, 176448, 257580,
    127619, 102853, 258418, 127645, 109940, 112560, 13239, 250913, 226886, 226431, 237971, 94073,
    84403, 216124, 42007, 99805, 3195, 105086, 51676, 10122, 27852, 22844, 111563, 80804, 23286,
    120556, 41404, 185854, 137992, 185875, 159159, 53079, 215419, 181413, 176796, 165377, 188796,
    31759, 121059, 258896, 11821, 29071, 31769, 92829, 114383, 130051, 258651, 112055, 92922,
    249309, 105235, 36261, 152076, 51933, 159237, 58328, 156300, 130009, 249403, 211373, 290187,
    3157, 185838, 329925, 359458, 333392, 227408, 345879, 212208, 216952, 363063, 149404, 99847,
    162093, 217073, 256567, 268088, 289379, 71484, 140271, 217393, 178959, 276982, 135585, 305226,
    172288, 322587, 350280, 191040, 269479, 20513, 48091]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [75376, 27473, 9126, 100670, 48196, 34170, 98459, 129882, 80244, 119849, 131582, 214893, 54915,
    22576, 34794, 104110, 55089, 209118, 23240, 27706, 145500, 113793, 50909, 242703, 109598,
    10678, 161565, 37329, 103909, 23403, 345738, 34311, 154006, 130026, 104424, 23888, 188683,
    197656, 215080, 31172, 243084, 41215, 104341, 240210, 111085, 135352, 99805, 54567, 80555,
    28360, 28132, 104951, 49888, 120556, 41404, 118008, 155601, 155218, 42080, 166038, 323028,
    192110, 170628, 240327, 87394, 207133, 56801, 65993, 87218, 285146, 112055, 144496, 249309,
    200238, 243555, 253253, 210234, 220242, 147407, 200793, 23352, 129468, 80804, 117898, 137652,
    147069, 219985, 181413, 131813, 175661, 236746, 146981, 230021, 121059, 161573, 121432,
    109834, 247165, 11290, 29071, 11908, 137400, 177254, 289247, 191892, 294989, 159237, 58328,
    338079, 43856, 173578, 170785, 123038, 146022, 211373, 238225, 84388, 102548, 195543, 347643,
    32132, 215959, 233018, 148394, 148445, 184705, 359458, 43987, 349370, 107327, 302255, 16354,
    313904, 363063, 26220, 190625, 217073, 256565, 238816, 44957, 59640, 291993, 322527, 135621,
    96440, 306931, 180182, 33285, 269532, 20513, 52414, 255602, 29657, 229767, 126738, 281474,
    63072]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [75376, 27473, 9076, 100670, 129379, 34170, 83134, 22434, 119849, 98459, 131582, 31036, 80245,
    129882, 232005, 40319, 22576, 34794, 242860, 303363, 103773, 246936, 111877, 211017, 144384,
    134827, 184824, 133629, 302001, 10903, 50909, 231396, 113792, 104540, 37329, 158899, 10678,
    161565, 130026, 188683, 41404, 309381, 345738, 13679, 1419, 56073, 241051, 238273, 137979,
    220242, 128569, 177056, 28360, 105086, 104951, 91040, 129468, 41215, 89411, 23629, 253159,
    114231, 262267, 166038, 258418, 261480, 87394, 258896, 232025, 226431, 130009, 293978, 147407,
    84403, 216124, 42007, 80555, 27852, 219634, 80804, 23286, 120556, 221535, 185875, 147069,
    171115, 192110, 176796, 146981, 230021, 155075, 65993, 121432, 109834, 11821, 207146, 31769,
    114383, 77428, 137402, 28587, 177254, 191709, 152076, 93128, 159237, 138193, 156300, 173578,
    198311, 210234, 146022, 249403, 290187, 84388, 3157, 195543, 166669, 185838, 133840, 3195,
    32132, 333392, 43987, 16354, 211553, 363063, 26220, 162093, 6003, 278508, 191301, 190625,
    352864, 241584, 299719, 178769, 140143, 189441, 59640, 353118, 135585, 236641, 72568, 96440,
    204938, 172288, 350278, 355573, 90884, 79882, 326890, 246068, 234383, 20513, 255602, 265062,
    48091]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [75461, 40274, 9126, 127017, 34170, 9266, 35297, 33643, 80245, 164313, 48277, 111877, 22576,
    30989, 63665, 185138, 27706, 209118, 50909, 175633, 103909, 23403, 197656, 309312, 31172,
    113793, 104341, 120208, 35650, 22923, 31289, 105086, 23240, 23888, 188683, 76302, 146779,
    154006, 91511, 9598, 206315, 197427, 240210, 240327, 170728, 109940, 98725, 294979, 99805,
    54567, 49588, 215080, 130275, 49888, 10043, 118012, 23557, 23629, 232654, 155601, 81100,
    253159, 170434, 176448, 262267, 249449, 92689, 127619, 192110, 87394, 80469, 109834, 147472,
    11908, 112055, 144496, 112560, 250913, 112629, 226886, 243555, 89797, 43856, 237971, 249402,
    216124, 42007, 15575, 80740, 27852, 111563, 54582, 54604, 113841, 81116, 114231, 159159,
    147069, 33908, 181413, 220033, 207133, 175661, 154294, 121059, 87438, 222276, 29071, 92829,
    121549, 136939, 77428, 285194, 121587, 177254, 191709, 289247, 92922, 249309, 105235, 36261,
    14374, 242372, 271187, 53163, 156300, 146022, 147407, 177040, 115581, 84388, 32132, 15618,
    340768, 329925, 333392, 212208, 70504, 49126, 79086, 278508, 87922, 190625, 217073, 238816,
    244810, 351034, 283308, 217393, 135584, 259684, 82944, 291993, 297026, 26639, 322527, 187386,
    172288, 223171, 191040, 306931, 180182, 327960, 357645, 73988, 20513, 62536, 255602, 117492,
    322735, 322895, 310525, 63072]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [43, 75396, 22282, 40274, 29847, 75461, 106, 27910, 75548, 103794, 129939, 75512, 83134, 33571,
    235659, 100783, 127094, 75680, 214809, 22576, 54890, 219413, 75807, 164313, 27706, 235645,
    127154, 119825, 63258, 54567, 158868, 232504, 102515, 117783, 109572, 91511, 49588, 38291,
    75786, 98436, 48277, 33742, 242966, 9807, 185061, 209118, 63523, 490, 127177, 136633, 215080,
    109598, 111059, 104204, 309312, 23112, 200183, 271056, 57642, 10419, 38763, 37937, 219662,
    145523, 103461, 10043, 1292, 154006, 50921, 38710, 10199, 100828, 80566, 35384, 111910, 86854,
    111996, 118012, 120526, 202438, 243008, 1096, 33678, 197656, 184647, 103960, 120208, 55408,
    50308, 10078, 33861, 76302, 231718, 120506, 279731, 34311, 250930, 24292, 160527, 345738,
    80740, 185206, 1597, 104486, 38597, 1196, 224969, 82333, 56213, 54582, 134096, 113832, 222022,
    130275, 32174, 30159, 103992, 23352, 164683, 170376, 23612, 103909, 55959, 77941, 101437,
    127990, 1157, 37895, 171000, 164027, 104608, 92632, 155851, 173346, 102820, 77287, 114310,
    252421, 120818, 203867, 80917, 130483, 155918, 87438, 48682, 11047, 146878, 80823, 77252,
    154105, 203317, 206346, 261622, 232586, 154169, 114295, 159159, 1804, 76896, 1833, 56263,
    133699, 82573, 101491, 266403, 13002, 131797, 170598, 165301, 170609, 127763, 232768, 120669,
    92741, 127637, 207114, 65362, 36190, 83665, 2532, 252708, 143188, 43135, 261875, 251726,
    80469, 271302, 241673, 222505, 171247, 163473, 266077, 133987, 51826, 215506, 184235, 129985,
    185571, 35785, 65541, 185594, 109942, 109800, 184203, 285192, 201638, 39333, 243156, 53379,
    176501, 281784, 111655, 226768, 13238, 12578, 128278, 121648, 88496, 115189, 92341, 110080,
    93128, 290661, 42672, 146022, 147403, 293907, 263486, 173902, 39738, 77068, 30548, 128629,
    159639, 134324, 283058, 293230, 51117, 64769, 170534, 2165, 159349, 266940, 64868, 28859,
    222350, 161092, 285100, 252696, 225774, 41650, 121335, 65439, 243474, 56535, 147472, 11315,
    202587, 11364, 85956, 37381, 181446, 128206, 267538, 36227, 132380, 337506, 161296, 39391,
    185981, 276219, 153192, 36261, 122167, 155936, 238296, 185650, 316781, 294979, 92320, 14374,
    235057, 106064, 250503, 13382, 14471, 216146, 215788, 222463, 122287, 34571, 105399, 98750,
    4680, 25734, 195494, 4034, 133761, 24105, 238131, 111332, 220270, 235712, 67361, 211427,
    106810, 143425, 89899, 99805, 52631, 24225, 220387, 106860, 56701, 100381, 252987, 82597,
    24389, 131841, 236677, 56479, 147314, 121936, 92015, 198181, 177254, 181669, 159227, 92899,
    98725, 103578, 112560, 197994, 241308, 13342, 12633, 57298, 147903, 236319, 243555, 36363,
    93188, 43832, 2886, 57438, 262549, 84240, 262702, 93874, 24619, 253047, 84258, 138905, 267507,
    58536, 41852, 123017, 192005, 115358, 340119, 147715, 53224, 216093, 81581, 36494, 14163,
    91965, 290434, 289247, 293894, 104031, 100404, 105358, 201685, 58885, 198282, 32440, 152197,
    68642, 114652, 206478, 53198, 4049, 279128, 253483, 325903, 329925, 148410, 296743, 162831,
    238471, 353007, 94391, 148461, 335521, 282836, 303988, 274534, 198365, 267711, 94442, 227200,
    359639, 319327, 115945, 338157, 279908, 312001, 156962, 240509, 5093, 352852, 233183, 261537,
    340741, 354967, 328773, 279961, 244180, 69605, 233244, 178043, 192691, 84504, 327632, 250560,
    69941, 110555, 317540, 69993, 307747, 5276, 259239, 70100, 139595, 347211, 297928, 253798,
    300785, 174138, 276663, 263755, 208019, 261008, 249706, 139778, 313436, 70504, 294150, 157178]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [272666, 5704, 330229, 26168, 116925, 186698, 279160, 322248, 160073, 99845, 356356, 79121,
    17076, 274807, 293734, 94851, 317609, 333579, 298107, 36696, 332065, 118706, 295050, 305076,
    139991, 149568, 59217, 186780, 140012, 353068, 360768, 309902, 291565, 268088, 291620, 340864,
    241584, 339404, 333450, 35099, 271527, 238816, 316447, 353081, 59523, 356677, 214514, 95309,
    44957, 259436, 337046, 146154, 140245, 349464, 359339, 149681, 268292, 322309, 242447, 157670,
    71711, 334866, 17827, 353109, 363567, 352732, 241410, 140448, 124036, 174487, 7255, 326283,
    124089, 259686, 124106, 240920, 315618, 168003, 82944, 248044, 245103, 270777, 277071, 190844,
    313500, 7552, 26639, 343019, 7628, 128912, 248087, 217818, 135609, 270794, 212813, 206866,
    168514, 316529, 168541, 250986, 60316, 271870, 72589, 135621, 150381, 296575, 18464, 96054,
    351398, 140917, 160278, 150524, 351628, 153708, 353314, 60887, 259976, 198963, 347002, 254817,
    269168, 154906, 230323, 96573, 228874, 152554, 154941, 183469, 346621, 282165, 311302, 280863,
    223143, 343444, 168794, 8448, 26738, 303065, 19508, 329626, 288290, 283967, 361489, 61528,
    152691, 174933, 151020, 151039, 294585, 298970, 47207, 306898, 185038, 8927, 195923, 297107,
    285036, 158790, 299009, 169372, 126079, 332240, 73743, 27068, 229292, 47400, 352353, 61910,
    290157, 260238, 73807, 229306, 195944, 223185, 110744, 187998, 182757, 316670, 108044, 39988,
    272102, 108132, 269584, 199425, 312571, 20574, 339553, 282451, 313180, 345712, 286512, 262896,
    326991, 20718, 180446, 269633, 272116, 301455, 356721, 142205, 142226, 20935, 296235, 74383,
    274740, 85090, 142267, 335416, 133259, 229616, 37054, 307061, 21193, 133302, 343608, 316702,
    250238, 219078, 85190, 339631, 130915, 255643, 201255, 151637, 29659, 47683, 111799, 353247,
    21672, 133463, 234764, 279252, 321638, 304887, 335163, 202155, 175287, 219317, 27390, 129296,
    246804, 40226, 136565, 98258, 297550, 175543, 98343, 322912, 336641, 188590]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [37173, 29814, 22329, 27467, 30941, 9126, 37837, 54811, 29875, 75568, 52716, 109545, 246919,
    75622, 49511, 100665, 271, 708, 30989, 98431, 224838, 22509, 35297, 219445, 85835, 34748,
    214703, 27929, 83107, 232004, 34758, 252536, 55014, 50909, 336, 145402, 197568, 89267, 127295,
    226027, 49543, 88855, 37880, 242983, 9931, 206990, 40989, 91458, 242860, 237274, 9213, 119925,
    27575, 75634, 83188, 252589, 85540, 127570, 119996, 80335, 55784, 83369, 99603, 89137, 102208,
    80264, 64362, 10331, 49616, 183505, 304, 1385, 159009, 51321, 55985, 76260, 219583, 155508,
    260706, 1419, 241185, 55856, 219642, 64380, 830, 240204, 185187, 253159, 112179, 103496,
    230684, 88941, 89708, 56073, 184878, 159402, 102789, 184672, 261737, 164970, 42223, 226201,
    130322, 92829, 263251, 173258, 15322, 338079, 305266, 173675, 40407, 31303, 10174, 111563,
    120621, 81050, 160543, 76122, 30061, 109733, 89416, 226043, 81079, 49607, 51378, 311033,
    184157, 154242, 156079, 42131, 120682, 241579, 132240, 65455, 121059, 78184, 170728, 173462,
    57066, 64957, 247448, 38984, 29071, 38008, 171282, 340149, 127522, 104873, 200342, 118163,
    40511, 34915, 226894, 163521, 345595, 32343, 143368, 58465, 181802, 333536, 118466, 41101,
    1578, 215170, 27852, 10246, 55607, 23240, 63920, 1255, 82379, 80620, 30347, 89452, 190079,
    35884, 89500, 155668, 28834, 159095, 117980, 131925, 155197, 219782, 128105, 137706, 92208,
    83708, 232170, 243507, 203333, 121969, 215332, 28297, 43223, 87444, 325565, 112055, 306165,
    105937, 112525, 147816, 252365, 247502, 249309, 77008, 67650, 128242, 115110, 31937, 186177,
    66751, 200943, 185993, 176879, 33960, 110044, 43284, 3578, 260768, 227023, 42495, 94176,
    14510, 198245, 250516, 243794, 236908, 93772, 266100, 271187, 211083, 87525, 258785, 295114,
    85679, 284607, 67901, 15482, 39559, 52859, 211907, 262718, 207288, 23800, 42712, 154393,
    343890, 13680, 232914, 87581, 106476, 119781, 127908, 166460, 12758, 290922, 165903, 251165,
    94051, 58606, 84408, 155992, 3157, 43017, 332849, 132198, 53014, 82710, 82725, 58668, 114993,
    25994, 43079, 49015, 350005, 26025, 241073, 318532, 344004, 43985, 44006, 203273, 139565,
    190481, 244311, 306413, 5451, 178208, 26077, 5516, 334640, 227461, 359490, 328823, 157220,
    193207, 275989, 70629, 331877, 124642, 18574, 33015, 359553, 60472, 60489, 18781, 125086,
    302966, 214323, 277182, 242486, 316557, 125236, 61474, 125329, 152614, 360434, 277524, 353341,
    237825, 191040, 350694, 347365, 292652, 355406, 224994, 269479, 294971, 300310, 328198,
    299117, 108051, 301436, 359174, 108148, 338449, 33344, 314975, 194634, 21252, 108644, 239978,
    99512, 206191, 142916, 274492, 62980]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [88362, 235618, 261377, 100625, 50681, 127017, 69, 75473, 75749, 63484, 98406, 75703, 197609,
    31111, 196956, 83229, 31818, 27482, 111877, 85429, 76198, 240177, 23557, 80245, 1373, 37616,
    237284, 38376, 55589, 76551, 1645, 76785, 111572, 219630, 248716, 76565, 81116, 176448, 65244,
    262261, 42231, 200858, 105235, 85471, 86345, 132384, 135188, 89011, 290908, 145967, 3801,
    243688, 106499, 177056, 311954, 342764, 211637, 116017, 189288, 5338, 151148, 361419, 194690,
    286639]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [80231, 100624, 29825, 91370, 54796, 22369, 85303, 249171, 129397, 27585, 98406, 34797, 75749,
    98387, 232082, 63244, 82058, 119873, 53924, 63642, 90945, 85428, 83229, 197609, 49888, 181366,
    33643, 397, 89247, 172730, 75662, 226144, 1035, 76839, 23403, 56178, 86936, 196747, 86701,
    32334, 122929, 78374, 159248, 115631, 34836, 76551, 64034, 240177, 170434, 65244, 43165,
    155875, 129571, 2713, 42231, 251750, 305014, 145967, 25655, 175749, 138690, 171422, 209358,
    225041, 78544, 4182, 112883, 40546, 216124, 210134, 77906, 353372, 151087, 296080, 246411,
    311398, 324802]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [235618, 40775, 80231, 22369, 100625, 29825, 75473, 27585, 27482, 127017, 249179, 75703, 75749,
    53924, 232540, 63484, 82106, 9727, 63643, 98387, 111877, 1645, 31111, 38376, 83229, 323353,
    23557, 80245, 172730, 27622, 1404, 49888, 56178, 76565, 86936, 176448, 50458, 129571, 165020,
    78374, 159248, 112883, 13730, 1651, 23672, 266016, 236617, 63849, 248716, 23403, 31350,
    232654, 81116, 65244, 2017, 42231, 25451, 105931, 105235, 145967, 36030, 57461, 171422,
    253415, 4182, 253348, 24933, 211637, 116017, 325965, 5432, 245459, 245695, 81918, 293711,
    317258, 286639, 246820, 22168]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [88362, 22266, 235618, 261377, 100624, 54796, 69, 63103, 197609, 83229, 314612, 22912, 86936,
    41190, 76565, 240177, 38376, 1373, 155288, 76785, 219630, 248896, 31448, 23403, 65244, 24476,
    76732, 109882, 86345, 159248, 225041, 14802, 78544, 13730, 340448, 311954, 5338, 311398,
    194690, 317258, 286639]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [37173, 54796, 82018, 22329, 63103, 22369, 9126, 27585, 34170, 37837, 22355, 80231, 91370, 146,
    100624, 49511, 85303, 48158, 9311, 40292, 129397, 232082, 249171, 98431, 34758, 22509, 50233,
    172730, 82058, 27632, 35297, 377, 85428, 22649, 34836, 397, 33643, 302055, 63642, 127205,
    161558, 89247, 2128, 109978, 56178, 85540, 75658, 50823, 146741, 144453, 89430, 197665,
    232004, 22528, 119873, 82087, 75634, 38353, 86701, 37649, 83188, 136613, 88941, 221484, 99603,
    260731, 222235, 41190, 203580, 173446, 24286, 81056, 241157, 33710, 102441, 49682, 226144,
    80754, 1035, 49888, 159009, 10174, 120581, 99705, 109733, 55902, 64034, 262530, 23403, 64380,
    55315, 165175, 31909, 87234, 136596, 205671, 183640, 159248, 343890, 91154, 170981, 38924,
    63945, 91010, 55784, 76040, 98601, 63920, 31448, 89416, 10731, 243107, 196747, 183207, 117898,
    81100, 287255, 65244, 155197, 286883, 155875, 87421, 101171, 263251, 39345, 118163, 232639,
    13360, 32334, 122929, 33968, 14416, 222559, 253079, 128508, 129652, 209358, 38884, 166902,
    4097, 24935, 43745, 261749, 209388, 76551, 55755, 76432, 23888, 309620, 25106, 104647, 2017,
    120686, 153158, 65455, 52808, 12020, 144496, 12533, 32278, 128214, 112532, 191885, 226789,
    128239, 77520, 36280, 66751, 152077, 185993, 43284, 257874, 181754, 14510, 43442, 243794,
    242372, 58364, 78374, 215991, 266824, 258785, 279773, 163621, 53183, 200371, 57492, 231820,
    135288, 289286, 112817, 130002, 170785, 25746, 225041, 91133, 28328, 87581, 279858, 278720,
    230009, 122529, 251165, 15544, 84388, 165088, 262277, 263018, 53260, 40546, 90417, 48971,
    77924, 267797, 107183, 203273, 190481, 207923, 346263, 195614, 313902, 224530, 5516, 178225,
    154631, 16567, 214502, 32780, 117022, 272403, 82863, 295761, 154846, 343340, 352788, 259893,
    271958, 351453, 163951, 46470, 96620, 168670, 279550, 26758, 161204, 182673, 47229, 169347,
    151087, 144094, 33285, 133245, 327978, 111764, 74168, 194562, 250675, 246411, 169437, 169464,
    117369, 151305, 311398, 21252, 133366, 312588, 130898, 359842, 199795, 321375, 352048, 21936,
    21959, 197240, 282794, 346648, 343715, 248670, 281481]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [27467, 30941, 246919, 34797, 63278, 63244, 704, 127295, 127186, 83107, 27575, 27620, 336,
    88855, 214703, 80335, 206990, 50909, 55014, 111103, 1404, 86936, 119996, 9288, 37880, 51321,
    132280, 53924, 1651, 76122, 318230, 173462, 181510, 247448, 340149, 14230, 31797, 55870,
    219583, 35636, 240196, 64847, 65821, 65487, 42254, 29071, 105937, 163521, 250516, 93776,
    211083, 85679, 284607, 138690, 39559, 12758, 4748, 59068, 155992, 25994, 82289, 43987, 316557,
    19340, 347365, 205295, 187926, 328198, 20639, 33344, 264798, 130943, 229791, 311425]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [52744, 54905, 34797, 33567, 260, 33629, 127274, 127295, 127036, 83107, 27620, 158949, 128,
    9288, 111545, 219518, 31152, 86800, 235738, 86936, 235962, 53924, 287226, 9584, 241185, 753,
    214863, 31322, 214893, 131712, 160922, 101072, 55741, 75826, 1221, 188683, 91733, 88449,
    35636, 302176, 24485, 198, 80335, 630, 50259, 31797, 1370, 1651, 103440, 320516, 87370, 55870,
    89704, 250452, 939, 54604, 323358, 64478, 64847, 53351, 65821, 202560, 2713, 132280, 65458,
    65487, 41742, 173258, 267454, 200238, 300131, 230067, 145943, 68550, 119174, 52007, 314586,
    42738, 211454, 333772, 37759, 301241, 213208, 347365, 187926, 180297, 341655, 20639, 282365,
    281273, 151512, 86243, 130943, 219150, 246849, 118859, 221408]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [30941, 54905, 34797, 63244, 704, 260, 63278, 219453, 83107, 52, 27575, 27620, 158949, 75749,
    31152, 33629, 219518, 30195, 50909, 163395, 287226, 55870, 119996, 9288, 31322, 9584, 55741,
    250452, 76685, 214863, 214893, 53924, 120066, 188683, 318230, 173462, 29076, 14230, 80335,
    224308, 31797, 1404, 1651, 75826, 76122, 35636, 2713, 65458, 65487, 128141, 41742, 29071,
    105937, 289259, 200238, 300131, 145943, 211083, 68550, 37412, 284607, 42738, 32132, 4344,
    347414, 333772, 37759, 43987, 190531, 268973, 187926, 328198, 180297, 341655, 20639, 282365,
    272188, 130943, 311425, 118859, 221408]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [52744, 30941, 54905, 34797, 33567, 127186, 63278, 33629, 127036, 127295, 27575, 88855, 80335,
    206990, 111103, 86800, 128, 214863, 9290, 9584, 86936, 200155, 31322, 55014, 104300, 235962,
    50259, 131712, 76214, 75826, 241185, 1221, 55870, 76122, 91733, 939, 260746, 302176, 132280,
    76732, 24485, 173258, 14230, 37672, 134916, 31797, 103440, 320516, 101072, 89708, 323358,
    64478, 49666, 170676, 65821, 2713, 65487, 247448, 200238, 290873, 163529, 211083, 85679,
    110202, 78426, 314586, 12758, 59068, 77823, 67458, 25994, 14135, 82289, 347414, 100118, 69561,
    309291, 347365, 205295, 191529, 264798, 110897, 281273, 272188, 130943, 219150, 246849,
    221408]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [37173, 22329, 40775, 9126, 22369, 127017, 27585, 30941, 29825, 54811, 80231, 224838, 27663,
    246919, 219453, 82106, 22509, 35297, 63244, 75703, 704, 33842, 336, 249171, 82058, 34748,
    172730, 9213, 30989, 83107, 27575, 75749, 33643, 252536, 50909, 53924, 34836, 85428, 214703,
    237272, 91458, 242983, 80762, 76565, 478, 131345, 313797, 1404, 104341, 191292, 76685, 191586,
    55390, 119996, 377, 120066, 129439, 56178, 40985, 1578, 1035, 40462, 980, 196747, 153741,
    55902, 41101, 260706, 49888, 91770, 23888, 203580, 35636, 215170, 55755, 266016, 76122, 31448,
    89416, 23403, 137257, 64380, 253159, 43165, 25246, 181510, 247448, 243507, 92829, 166769,
    118163, 31937, 159248, 343890, 112883, 57582, 63945, 55974, 23240, 76040, 91909, 10220,
    248716, 82379, 92513, 183207, 251118, 170434, 318944, 104655, 131925, 2017, 91982, 137706,
    129571, 132240, 121059, 191846, 173462, 129614, 278835, 137573, 112055, 105937, 115110,
    226894, 14416, 186227, 250477, 78374, 68550, 23792, 106476, 4182, 24935, 114993, 48971, 1651,
    76260, 64847, 155621, 224073, 146891, 155668, 78010, 120843, 241579, 2713, 65458, 42231,
    42254, 57066, 247460, 41713, 29071, 11908, 12020, 144496, 152781, 81366, 112532, 226789,
    147814, 232801, 249309, 36280, 186177, 176591, 14510, 250516, 147958, 191927, 211083, 145011,
    144530, 284607, 216038, 87286, 129652, 39559, 148143, 78426, 66965, 25746, 42712, 12758,
    165903, 133820, 310542, 29373, 58598, 34047, 105836, 235847, 82725, 58668, 67583, 227063,
    327594, 359588, 238488, 148445, 344004, 87722, 357924, 267272, 139565, 212167, 346263, 306472,
    5432, 26077, 359490, 190531, 268056, 161445, 167814, 292118, 124638, 194039, 284319, 362283,
    316557, 154966, 332422, 8434, 320232, 306860, 239574, 125551, 352824, 61790, 353341, 191040,
    300168, 296107, 328198, 327960, 318427, 341655, 246411, 117369, 151320, 313683, 74732, 301524,
    335457, 118804, 359677, 136059, 279619, 117654, 246820, 324802, 62905, 109396]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [29814, 235618, 52, 37837, 109545, 22350, 75473, 100665, 49511, 34758, 52716, 98431, 232004,
    127295, 89267, 75622, 9727, 31265, 49543, 27622, 49616, 183505, 145402, 219583, 89137, 98387,
    111877, 242823, 206990, 31635, 9766, 226144, 219634, 830, 83369, 219566, 155508, 23557, 80245,
    80264, 80480, 10174, 51321, 241185, 90077, 219782, 241332, 2978, 115581, 75634, 131723, 23672,
    1419, 22844, 111563, 170303, 160543, 64044, 127570, 31350, 240196, 232654, 65060, 159063,
    307456, 35884, 81116, 159402, 49607, 51378, 117980, 152117, 232170, 64957, 206105, 171282,
    13160, 152077, 32334, 227023, 93772, 271187, 87525, 57461, 171422, 165732, 262718, 207288,
    154379, 127908, 13730, 77600, 84408, 3157, 43017, 4344, 314825, 211637, 43985, 325965, 141117,
    81918, 158402, 332867, 35458, 347365, 269479, 184483, 299117, 317258, 62980]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [82018, 52, 63103, 54796, 91370, 40292, 75473, 34758, 27632, 34170, 50233, 22649, 35353, 27620,
    397, 219518, 232082, 9254, 9288, 302055, 31152, 85540, 232004, 75622, 287226, 9598, 31643,
    22528, 37649, 242823, 222235, 144453, 214893, 243056, 104424, 86701, 9443, 75658, 163395,
    55254, 31265, 9734, 50823, 226144, 1551, 159009, 10174, 250452, 939, 89137, 23441, 117898,
    286883, 152117, 41742, 52808, 183640, 14230, 39345, 209358, 289286, 40546, 43745, 32132, 4344,
    104110, 76551, 234876, 170981, 38924, 55784, 75826, 188683, 64034, 165175, 238007, 321796,
    219969, 258603, 175661, 120682, 65455, 128141, 24518, 165561, 251761, 12533, 241332, 66751,
    152077, 185993, 32334, 122929, 175749, 38884, 166902, 78489, 225041, 91133, 42738, 127908,
    84408, 347414, 333772, 107183, 43987, 313902, 342388, 259316, 272403, 81918, 332867, 229238,
    151087, 169464, 151305, 311398, 246557, 312588, 21959, 282794, 118859]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [29814, 52, 22350, 75473, 22649, 49496, 98430, 35353, 27620, 281, 35534, 9288, 397, 270195,
    31643, 80264, 274767, 183865, 144453, 98387, 242823, 215139, 31350, 23441, 55493, 22528,
    104110, 9766, 38924, 170303, 104424, 240210, 23557, 86701, 80245, 111877, 9727, 50823, 170981,
    23664, 75826, 188683, 240196, 117898, 321796, 258603, 170569, 175661, 90077, 152117, 130527,
    241369, 115581, 216124, 32132, 4344, 215959, 28734, 80480, 104514, 111563, 1603, 64044, 10051,
    76543, 232654, 2228, 12051, 219969, 81116, 102804, 117972, 87152, 65394, 76931, 41676, 64957,
    33755, 57105, 24518, 57910, 165561, 215743, 105931, 13162, 241332, 66751, 227023, 87525,
    209358, 225041, 91133, 154379, 166407, 77600, 183685, 272948, 42007, 340768, 216267, 347414,
    211643, 304059, 107183, 43987, 325965, 359383, 233324, 352512, 107646, 49126, 342388, 259316,
    193207, 160043, 358571, 349587, 152486, 295834, 235339, 334931, 141117, 81918, 158402, 280810,
    332867, 240701, 33202, 266882, 86756, 260474, 282794, 118859, 62980]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [29814, 27467, 63103, 91370, 54796, 100624, 37837, 40292, 82087, 49511, 34797, 85303, 34758,
    52716, 98431, 232004, 127295, 88855, 31265, 232082, 89267, 75622, 197568, 83188, 219583, 397,
    274767, 50823, 206990, 86936, 85540, 98387, 27632, 89247, 50233, 159009, 222235, 144453,
    89137, 86701, 14230, 104110, 80264, 75658, 226144, 1551, 10174, 89708, 181366, 155508, 155197,
    155875, 203732, 40546, 209388, 75634, 76551, 170981, 91010, 55784, 51321, 241185, 109733,
    262530, 240196, 232654, 90975, 89500, 65244, 102895, 65455, 92208, 263251, 13121, 247502,
    66751, 152077, 13360, 32334, 122929, 243794, 87525, 258785, 85679, 175749, 209358, 225041,
    91133, 127908, 84408, 155992, 107183, 43985, 207818, 154631, 18781, 271958, 318372, 151087,
    347365, 311398]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [37173, 261377, 54796, 29814, 22329, 27467, 63103, 30941, 128, 91370, 9126, 37837, 85303,
    100624, 246919, 249171, 52716, 75622, 98431, 82087, 232082, 129397, 232004, 63278, 27929,
    49511, 214703, 242802, 200155, 85428, 336, 34797, 197568, 31202, 75662, 158899, 34748, 197609,
    206990, 127205, 119873, 397, 80335, 302055, 9931, 90945, 186, 27575, 88855, 27726, 55014,
    83188, 86936, 85540, 34758, 33643, 75634, 127295, 119996, 304, 219583, 56178, 99603, 86701,
    89247, 89416, 76839, 240177, 27632, 127186, 1035, 55985, 82346, 262530, 23403, 196747, 104300,
    65244, 92790, 137726, 50233, 40407, 24286, 159009, 41190, 248896, 56675, 164737, 88941,
    221484, 31448, 89708, 226043, 89137, 240204, 86924, 102208, 185187, 102789, 184672, 36159,
    42223, 65455, 225843, 91010, 80780, 251604, 55784, 10174, 98601, 120621, 81050, 76122, 30061,
    64034, 241157, 38199, 2239, 156079, 155197, 132240, 267435, 170728, 87421, 121086, 76732,
    247448, 129614, 173258, 25478, 290873, 185993, 163529, 122929, 243794, 159248, 253326, 343890,
    78544, 115631, 209388, 41101, 76551, 226144, 1551, 1579, 63945, 31303, 51321, 241185, 63920,
    55870, 109733, 81056, 188703, 258537, 137584, 297405, 90975, 224073, 42026, 154242, 78010,
    314741, 2017, 120686, 153158, 219782, 92208, 65487, 57066, 38986, 243507, 87234, 192122,
    203333, 92829, 263251, 109882, 203732, 162760, 14230, 200342, 118163, 34981, 147816, 15205,
    58026, 252365, 247502, 92941, 188725, 128246, 112609, 33962, 32334, 33968, 33989, 105376,
    242372, 78374, 211083, 266824, 258785, 43510, 85679, 25655, 53183, 200371, 138690, 231820,
    66961, 25746, 148158, 222491, 225041, 91133, 207288, 14802, 4097, 13680, 232914, 87581,
    232956, 127908, 12758, 4748, 251165, 15553, 40546, 155992, 59126, 25994, 91164, 43079, 26025,
    241073, 318532, 311954, 260974, 190489, 212175, 244311, 287563, 5516, 227461, 214498, 162917,
    60489, 271958, 259942, 274046, 351778, 242486, 61474, 19340, 360434, 125547, 169347, 151087,
    347365, 296080, 151089, 292652, 133245, 108051, 269604, 325805, 33344, 314975, 240720, 264798,
    142211, 21071, 169437, 117369, 311398]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [88362, 22266, 158862, 80344, 119927, 89267, 314612, 258488, 704, 83229, 31246, 271, 80264,
    82058, 1385, 219642, 83369, 184657, 136228, 34836, 22912, 23906, 184878, 111922, 213713,
    190079, 64957, 89671, 267656, 226894, 295114, 39559, 181802, 300240, 77792, 340448, 313884,
    178208, 169395, 21252]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [82018, 80231, 52744, 34170, 22369, 27585, 127003, 22355, 33567, 40292, 35297, 91733, 89430,
    82058, 49888, 55315, 49682, 34836, 22912, 64380, 203576, 260746, 64478, 183203, 65821, 37649,
    131712, 76767, 134916, 31797, 2128, 260731, 120581, 76214, 222235, 111922, 213713, 287255,
    170676, 82417, 87186, 136596, 183640, 39345, 128239, 13360, 14510, 284607, 258831, 110202,
    39559, 300240, 53260, 261749, 107183, 69561, 32780, 82863, 259893, 350896, 353372, 168670,
    194562, 250675, 169464, 281273, 21252]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [22266, 82018, 80231, 27585, 22369, 83107, 237272, 119927, 9311, 22509, 63244, 704, 89430,
    40292, 35297, 82058, 83229, 31246, 34836, 89267, 242860, 1385, 49888, 203576, 88731, 23906,
    253159, 65821, 318230, 183617, 29071, 183640, 13360, 295114, 284607, 39559, 24935, 331877,
    82863, 259893, 194465, 79945, 169464, 21252]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [88362, 22266, 82018, 158862, 52744, 237272, 119927, 50762, 314612, 258488, 83229, 127322,
    82058, 1385, 203576, 117824, 34836, 22912, 131712, 76767, 76214, 111922, 213713, 190079,
    184657, 4356, 49682, 316382, 183640, 128239, 213809, 300240, 178208, 16565, 32780, 175087,
    169395, 169464]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,7,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,5,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,7,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,5,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,3,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,3,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,1,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,3,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,1,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,1,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,7,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,5,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,7,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,5,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,3,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,3,7) (0,1,1) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,1,5) (0,1,1) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,3,5) (0,1,1) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,1,7) (0,1,1) R10.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,1,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (5,2,5) (2,1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-1,-1) (0,1,1) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-3,-3) (0,1,1) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-1,-3) (0,1,1) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-3,-1) (0,1,1) R10.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,-1,-1) (0,1,1) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-5,-5) (0,1,1) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-7,-7) (0,1,1) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-5,-7) (0,1,1) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-7,-5) (0,1,1) R10.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,-3,-3) (0,1,1) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-1,-5) (0,1,1) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-3,-7) (0,1,1) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-1,-7) (0,1,1) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-3,-5) (0,1,1) R10.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,-1,-3) (0,1,1) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-5,-1) (0,1,1) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-7,-3) (0,1,1) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-5,-3) (0,1,1) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-7,-1) (0,1,1) R10.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,-3,-1) (0,1,1) R10.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (5,2,5) (2,-1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,7,-1) (0,1,1) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,5,-3) (0,1,1) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,7,-3) (0,1,1) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,5,-1) (0,1,1) R10.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,3,-1) (0,1,1) R10.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,3,-5) (0,1,1) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,1,-7) (0,1,1) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,3,-7) (0,1,1) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,1,-5) (0,1,1) R10.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,1,-3) (0,1,1) R10.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,7,-5) (0,1,1) R10.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,5,-7) (0,1,1) R10.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,7,-7) (0,1,1) R10.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,5,-5) (0,1,1) R10.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,3,-3) (0,1,1) R10.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,3,-1) (0,1,1) R10.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,1,-3) (0,1,1) R10.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,3,-3) (0,1,1) R10.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,1,-1) (0,1,1) R10.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,1,-1) (0,1,1) R10.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (5,2,5) (2,1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-1,7) (0,1,1) R10.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-3,5) (0,1,1) R10.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-1,5) (0,1,1) R10.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-3,7) (0,1,1) R10.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,-1,3) (0,1,1) R10.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-5,3) (0,1,1) R10.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-7,1) (0,1,1) R10.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-5,1) (0,1,1) R10.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-7,3) (0,1,1) R10.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,-3,1) (0,1,1) R10.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-1,3) (0,1,1) R10.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-3,1) (0,1,1) R10.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-1,1) (0,1,1) R10.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-3,3) (0,1,1) R10.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,-1,1) (0,1,1) R10.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-5,7) (0,1,1) R10.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-7,5) (0,1,1) R10.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-5,5) (0,1,1) R10.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (5,2,5) (8,-7,7) (0,1,1) R10.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (5,2,5) (4,-3,3) (0,1,1) R10.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (5,2,5) (2,-1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (5,2,5) (1,0,0) (0,1,1) R10.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (5,2,5) (1,0,0) (0,1,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo6.R10.PosX
