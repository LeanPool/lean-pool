/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R03Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R03.NegX
/-- Packed bitset 0 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask0 : Nat := sunMask% [
  "g148/99ff3f33ffff55ff1f51g14/5f55ff5ff1ff5f5ffffff1ff5f55g11/1ffff1fff9f99ff1f13ffffff",
  "ff9ffdffffffff1f53ff9f3fffffd7ff1f51ff3f39ddfffbd59ff3d5dff7f5dfffb7bff3bfbff7d5dff79f",
  "fff395dfff9ffff3ffffff95bff3dddff795fff3bd9ffb959ff7959ffff5fff7f59ffbg12/d5dff7959ff7",
  "9ffffb9fffbfffff35ff1f3fdf1ff19f1f319f1f31ff7f77ff5ff1bfff3f9fff33bf1f7f9f7f399f9ff1bf",
  "ffbb9f9fb99f1f399f5fff9f5ff5df1f71ffffff9f3f31ff7f779f1f71ff3f3f99fff991ff1fffffffd11f",
  "59911f99d55f5dd55f5dff5ff9955f1f9fff99ffffff9f3f199b1ff991ff9b999f9db19f19951fff911fff",
  "f33f7b9b1f5bb3ff3bffffff911f59d57f7d99fff9b33f33ffffffd11f5ff11f9991ff99dd5fd5bffff391",
  "5f3fbffff3b11ff1ffffff999ff191ff139f9f99d55f55bf3fff911ff5d11f55db5f5b913ff1d55f5fd55f",
  "55933f31bbffbfb33fbfb3ff3ff77ffff33f3fb33f3ff77f7fbfffffb37f3fbfff3fb33f3ffffffffb3fff",
  "b3ff3fbbffbff33f3fbf3fffb33ffff3bf7fbf3g10/77f7ffffffff33ffff9ff9fd1bf13b3bf33d19f53d7",
  "df57919f13f5df579fdff3f9dfbfbfff33b19f1b99bfdb99dff79fff1b999f9bd1ff9bf19fff919ff7d1ff",
  "539b9ff3f19f33d5ff57d5df5791bf33ffffbbffffffff7f77f7ff73bfbffbb77f33ffffffbf7ff3b7ffff",
  "bfff33b73ff3ffffffbf3ff3b7ff33bfbfbbb77f33b73fffb7bff7f77f73bf3ff3b7bf33ffffffff3f73bf",
  "3ff3ddffdf99ff1f9fff9fd1ff7f93ff1f99ff7fd5ff5f9fffff95ff1f9fff1fb9ff1f93ff3f99ffff91ff",
  "1fddff9fdfff5f91ffff99ffffd1ff5f9bff5f91ff3fd5ff5f99ff5f91ffbfbbffbbb1ff13b19f15fbbfff",
  "b19f11b9fff9f5df55bfdff1b5df1fffff11b1bf11f1bf11b99ff1bdfffff99f99f5ff55bfdfffbf9ffff3",
  "9f5fffdfdfb3ff33f5df5fb5df51b1bfb19fff9b9fdf13ff9f13df9f539fbf1b9f9ff3dfdf77dfdfff9fff",
  "1f9fff13bfbf33ffffff9f9ff39fff139f9f9b9f9f93ffffff9f9ff7df9ffb9f9ff3ff9fb3dfff57ff9f5f",
  "bfbf7399fffffb3f3f99ff3fdd7f7fb91f3fbb3fbfdd5f7f9fffffff7fff9fffffbf5f3f99bf3fdd5fff99",
  "ffff999fff991f3ff99fff9f1fffd91f7fffffff9d1f3fdd5f7fffffff9b3f3ffffffffbbfbbf33ff3f33f",
  "73f73fbfff3f33f7ff77fffff3g10/33f73f33f33f33ff7ff7f3ff33fbbffff33f33f33ffff33ffff33f73",
  "ff3f73f73f33f7ff77f37f73f33f339fff99d51f11f51ff1d51f51d75f55955f11dddffdbf5ffd955f1f9f",
  "ff11f59ff1f53ff1fd1ff9d5ff139d9f99d5ff93b53fffb73ff7dd9fd99f1fd397ff33df5f779d5f51b73f",
  "31fbff99f19f31f11f11f51f53f11f11f1fff1ff5f55ff7ff1ff5fffffff13f11f11fd7f57f99ffff1ff13",
  "fbbfbbfbbfbbff1ffff1fff5f11f71fb1f53ff1f31f5ffd7f51f51f17f319fff9f93df1193bf11d39f519f",
  "9f11d7ff55f7df559fdff393df1f9fff11b3bff393bf9f9b9ff193ff139f9fd9979f19939fff9f9ff5d39f",
  "519b9f53ffffffd7df57g156/99ff9d911f15ffffffd55fdfd55f559fff55dfdfdd9f5ff5915f1fffffffb",
  "11ff5ffffff991fffd5ffdfd99f9d999f9d931fff9fbff5d11f5ddb1ff7991f75d57f5f911f55f13f35fff",
  "ffb9f9f93911f53d11f73f31f1bd55f57f55f5f9f5ffb91ff1f9fff33b11f13d1bf13f91ff3b1ff13999f9",
  "b911f3f911fffb33ff7d19f53fb1ff3fffffff77f77d99fdb913f3bdffffdd19f39d39f31d19f71d99fb9f",
  "fbf33d5dff5dfffffd9dfbfffffb3f3bf71d3bf31d99ff1d5ff77df9ff9d5df75d5dffff19ff5d19ff1db9",
  "f7fd19f31d5df77d59f71g12/919f11919f11f19ff1g12/dddfdd9fdff1ffff1f9fff99ffffff91bf31db9",
  "fff93fff3999fd9999f99f1bfff9f9ff5d19f51bfbf53919f3fd5ff57919ff1d1bf31fbffbbf73f33f33f7",
  "3f33f7bf33f73f33f37f77f77ff7ff3fbffbfffff33f33f33ff3f33fb3ff7f3ff33fbffbbf33f33f33ffff",
  "33ff7f33f77fbbf73fffffff77f77fffffffbbfbbfdffddf55f55f55f55f57f55f55f57f7ff77f57f5fff7",
  "ff5g10/5ff75f75f5ff55fd5ff5f5ff5ffddfddf55fd5f5fffff55ff5f77f77ffdf5ffffffff5df57f55f5",
  "5f57f75bffffbbfbf3fbf3f33ff3f73bf3f33bf3f33ffffffbf7ff3ff7f3fbfff33bf3f33bf3ff3g11/7bf",
  "bfbbbf3f33ff7fffbf7ff7ff3ff3bf3f73ffffffff7f77bf3f73bf3f33fbffbbb99f99991f15df1f51951f",
  "11ffffffd55f5fdf5fff935f1f9fff51f11f15b13f11991ff1f3ff33999f99999f999f1fffd57ff5ffffff",
  "9b1f53911f31ff5f57999fdff13f3g13/995f51d9dfd9b15f11915f11d55f559f5ff1d15f1f9fff11b35f1",
  "1917f159d5ff1d1ff13dddfdd915f11b55fffb15ff5d1df719b5fdf915f31d55f5fd1dff191ff71ddffdff",
  "55f5fdd5f5fd55fffd55f5fdddfdfd55fdfdfffffdf5f5fdfff5ff75f5fd5ff5fdd5fffd5ff5fdddfdfd5f",
  "f5fd55fffd55fffdddfdfdf5f5fd55f7fd55fffd57f5fd57f7fd9fff9997ff9993ff9d93ff9ddffff993ff",
  "bffffffbf7ff9997fff9ffffff93ff9993ff9bb3ffb9dfffbddfffddd7ffdbd3fff9f3ffddb3ff99b3ffbf",
  "93ff9ff7fff993ff9993ff9bfffbbfb7f3fbb3f33f37f73bf7f33b33f33f77f77bf7ff3bf7f3fbfff33b33",
  "f33b33ff3bb3ff3ffffffbbbfbbbb7f33b33fffb3bff7fbbffbbf3f73f77f77f77f7ffb3f73b37f3b"]

/-- Packed bitset 1 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask1 : Nat := sunMask% [
  "g148/99ff3f33ffff55ff1f51g14/5f55ff5ff1ff5f5ffffff1ff5f55g11/1ffff1fff9f99ff1f11ffffff",
  "ff9ffdffffffff1f53ff1f3fffff57ff1f51ff3f319dfffb959ff3d5dff7d5dfffb7bff3bfbff3d5dff79f",
  "fff395dfff9ffff3ffffff95bff3dddff795fff39d9ffb959ff3959ffff5fff7d59ff3g12/d5dff7959ff3",
  "9dfffb9fffbfffff31ff1f3fdf1ff19f1f319f1f31ff7f77ff5ff1bf7f3f9fff31bf1f3f9f3f319f1ff19f",
  "ffbb9f9fb99f1f319f1fff9f1ff5df1f71ffffff9f1f31ff7f779f1f71ff3f3f99fff991ff1fffffffd11f",
  "59911f19d55f5dd55f5dff5ff9915f1f9fff19ffffff9f3f19991ff991ff1b999f99911f19911fff911ffd",
  "f33f7b9b1f5bb3ff3bffffff911f59d57f7d99fff9b33f33ffffffd11f5ff11f1191ff11d55f55bffff391",
  "5f1fbffff3b11ff1ffffff991ff191ff139f9f99d55f55bf3fff911ff5d11f519b1f53911ff1d55f5fd55f",
  "55913f31bbffbfb33f3fb3ff3ff77f7fb33f3fb33f3ff77f7fbfffffb37f3fbfff3fb33f3fffffffbb3fff",
  "b3ff3fbbffbfb33f3fbf3fffb33ffff33f7fbb3g10/77f7fffffffb33ffff9ff9f919f13b3bf33d19f53d5",
  "df57919f13d5df579fdff3f9df9fbfff33b19f1399bf9b999ff39fff13999f9b91ff13f19fff919ff7d1ff",
  "539b9f53f19f33d5ff57d5df5791bf33bfffbbfffffff77f77f7ff73bfbffbb73f33ffffffbf7ff3b77fff",
  "bfff33b73ff3ffffffbf3ff3b7ff33bfbfbbb73f33b73fffb73ff7f73f73bf3f73b73f33ffffffb73f73bf",
  "3ff3ddffdf91ff1f9fff9fd1ff5f91ff1f91ff1fd5ff5f9fffff91ff1f9fff1fb1ff1f91ff1f99ffff91ff",
  "1f99ff9fdfff5f91ffff99ffffd1ff5f9bff5f91ff3fd5ff5f91ff5f91ff3fbbffbbb1ff11b19f11fbbffb",
  "b19f11b9fff9f5df55bfdff1b1df1fbfff11b19f11b1bf11b99ff1b9ffffb99f99f5df55bf9fffbf9ffff1",
  "9f5fffdfdfb3ff33f5df5fb19f51b1bf319fff9b9f9f13ff9f13df9f539f9f139f9ff3dfdf57dfdff79fdf",
  "1f9fff13bfbf33ffffff9f9ff39fff139f9f9b9f9f13ffffff9f9ff7df9fdb9f9ff3ff9f33dfff57ff9f5f",
  "9fbf3399ffffbb3f3f99ff3fdd5f7f991f3fbb3f3fdd5f7f9fffffff7fff9fffffbf1f3f993f3fdd5fff99",
  "ff3f999fff991f3ff91fff9f1fffd91f7fffffff991f3fdd5f7fffffff993f3ffffffffbbfbbf33ff3f33f",
  "73f33f3fff3f33f77f77fffff3g10/33f33f33f33f33ff7ff7f3ff33fbbfbff33f33f33ffff33ff7f33f73",
  "ff3f73f33f33f7ff77f33f73f33f339dff99951f11f51ff1d51f51d55f55951f11dddfdd9f5ff1955f1f9f",
  "ff11b51ff1f53ff1fd1ff195ff139d9f9995ff11951fffb73ff7dd9fd99f1f5395ff31df5f57951f51953f",
  "31f9ff99f11f11f11f11f11f51f11f11f1fff1ff5f55ff5ff1ff5fffffff11f11f11f57f55f91ffff1ff13",
  "fbbfbbfbbfbbff1ffff1fff5f11f51fb1f53ff1f31f5ff57f11f51f13f319bff9f939f11939f11d39f5193",
  "9f11d7ff55d7df559fdff193df1f9fff11b3bff393bf1f9b9ff193ff139b9f99939f11939fff9f9ff5d39f",
  "519b9f53ffffffd7df57g156/99ff9d911f15ffffffd55f5fd55f559fff15dddfdd9f5ff5915f1fffffffb",
  "11ff5ffffff991fffd5ff57999f9d999f9d911fff9f1ff5d11f559b1ff7911f35d55f5f911f55f13f35fff",
  "ffb9f1f13911f13d11f53f11f13d55f57d55f5f9f5ff391ff1f9fff13b11f13913f13f91ff391ff13999f9",
  "b911f1f911fffb33ff7d11f53fb1ff3fffffff77f77999fdb913f33ddfffdd19f31d19f31d19f71d99fb9f",
  "fbf33d5dff5dfffffd9dfbfffff33f19f31d1bf31d99ff1d5ff77df9ff9d5df75d5dfffd19ff5d19f71db9",
  "f7fd19f31d5df77d19f71g12/919f11919f11d19ff1g12/dddfdd9fdff1ffff1f9fff99ffffff91bf11999",
  "fff91fff3999f99999f99f19fff9f9ff5d19f519b9f53919f3fd5ff57919ff191bf31fbffbbf33f33f33f3",
  "3f33f73f33f33f33f33f77f77ff7ff3fbffbfffff33f33f33ff3f33fb3ff3f3ff33fbffbbf33f33f33ffff",
  "33ff7f33f73fb3f73fffffff77f77fffffffbbfbbfdffddf55f55f55f55f55f55f55f55f7ff77f55f5fff5",
  "ff5g10/5ff55f55f5ff55fd5ff5f5ff5ffddfddf55f55f5fffff55ff5f77f77ff5f57fffffff55f57f55f5",
  "5f57f75bfffbbbf3f3fbf3f33ff3f73bf3f33bf3f33ffffffbf7ff3bf7f3fbfff33bf3f33bf3ff3g10/77b",
  "fbfbbbf3f33ff7fffbf3ff7ff3ff3bf3f73ffffffff7f77bf3f73bf3f33bbffbb999f99911f11df1f51911",
  "f11ffffffd55f5f9f5fff915f1f9fff11b11f11913f11991ff1b3ff33999f99999f999f1fffd55ff5fffff",
  "f9b1f53911f31df5f57999fdff13f3g13/915f11d9dfd9915f11915f11d55f559f5ff1915f1f9fff11b15f",
  "11917f11995ff191ff13dddfdd915f11915fff915ff5d15f519b5f5f915f31d55f57915ff191ff31ddffdf",
  "d55f5fd55f5fd55fffd55f5fdddfdfd55f5fdfffffdf5f5fdfff5ff55f5fd57f5fdd5fffd5ff5fdddfdfd5",
  "ff5fd55fffd55fffdddfdfdf5f5fd55f7fd55fffd55f5fd57f7f99fff9993ff9993ff9d93ff9ddffff993f",
  "f9ffffff9f7ff9997fff9fffffb93ff9993ff9bb3ffb99fffbddfffddd7ffd993fff9f3ffdd93ff99b3ffb",
  "f93ff9ff7fff993ff9993ff9bbffbbb33f3fb33f33f33f73bf3f33b33f33f77f77bf7ff3bf7f3fbfff33b3",
  "3f33b33ff3bb3ff3ffffffbbbfbbb33f33b33fffb33ff7fbbffbbf3f73f77f77f77f7fb33f73b33f33"]

/-- Packed bitset 2 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask2 : Nat := sunMask% [
  "cdeffc20f109fffffff2223ea23ffcffffff22200ff1226a15f82b0061c9ffffff98ac8840212f8caa8823",
  "2abad4644c88acc8002008ffffff88a9883f2509262f2f113319802f088defa9203928f82928666f6ea33a",
  "feffffffa02ff8f57e7c11f9fb0079ecffffffc8a8a82028acafaeaf822838546c6c082e69002828ffffff",
  "8aa9a8ffa9bf2f2f681b3ff9113f39edffcc6475cf1f380826322a8534fcffffff26326bfd333995f80f9c",
  "f9caffffff04320854b0289fbb990e381854744c1535f9043008ffffffccbba8af71f9153f19153399ffff",
  "ffcfaf886f39087f2c087ffb3bdff9fdffffff6f2f0fff2a285ff80fff69f8ffffff4f28485f3939dfff9b",
  "4f28987f6f6e6f2e6a4f2828ffffffefabaa6f6d4d6f2faa5f7f5f4f2f08g144/cfefdc23f3085764cc23f",
  "22aabbbfeffffff733119f322a813f00a2ff3eag12/03222f8faaf803ac38f7644c8bedc8033028ffffff9",
  "ba9882f2909072f081b73199f3f39g144/efefee6f33aa7622aa6622aae636feffffff6622aaffaeae77f6",
  "ee6663faffffff6622aa6e22baeeeaaa662afb77f6ee6666fe6622afffffffeeabafff33bb672faa7737bb",
  "662faag145/dff8ffffffff0f00ffffffff0f0fffffffff4f48ffff33ffffffff1ffdffffffff2f06ff8f8",
  "fffcfafffaf81ff4f46ff8f44ff8f88ffffffff8f9affff98ff4ff0ff1fb1ff4ff4f8daf88f83168122028",
  "22222ad133fdffffff20a01cf1262c51f00a0661f8fffffff02f0a0f20388caa8c022c1954644c0fa64800",
  "260fffffff8caf88afff8f06ffc855775dffaff8afffae20f10ef0f10efaf22e90f0fdg13/1fa2c11f06e0",
  "0f1ccffffff88f8fc40f0fc8cfa8c46fc5c76f66e02f64c44f44cffffffccfdcc2ff32g13/44ff4c8dff88",
  "acf30f18f8182af22a99f1g15/9f229ffffff2ff3eaffffff08f0080af0288cfa880af85c5cf54f28f5681",
  "9f1d9g12/aff109ecffcc1dff1d88ff08afefae2273aef2622e22622ea27ffeffffff2fe2aef3626e3bf22",
  "f2263eeffffff22622e2262aefffffff26a3e76666e326e6e23f22effffffaaefaf2f632fa6ff2e37733fa",
  "aefaf8daf8affffffb8a88g19/70680af12a6cf1fc0e44edfcffffff00a808ffffffccaa8f022c1c557f5f",
  "622efa00280fffffff88e98f2f291b262f2a113f19002f089dff99a9fb8c946808aaeaaa8278fcffffff30",
  "68f8f56e6c11f8fa0469c8g12/00e8af8cea882e6b7a746c6c446c4c806808fffffff8e988fffb3b046f0f",
  "ffffff016f08ffffff6677eefeeefeff66eee777feg13/766ee77feee6667eeffffff6666fe6666eeeeeee",
  "e666ffe766fff6666ee67feeefffffffeefee6f67ef666feeff77ff66efef8dafa8203528f02f2f23262a8",
  "034fcffffff62262ff1262815f46a5175f9g12/0024f88faea8fffffff46c6cffffff002f29g12/2f25292",
  "4af28ffffff44ff6c8dafd820b10af0200f2f222fa430fcffffff222018f9aaa833f2abf261c8g12/02202",
  "88cae8c02285c54ff6c02a448802008g18/042f08133319022f08cfefdcffffff576c4c6e6e6fc47cfcfff",
  "fff646c4cf57f7df5fc4ef46dccffffff466c4c446c6fcfeeec466c5e766e6e446cfe4f6c4cffffffccedc",
  "cffffff4c6f4c777f7f446f4cbfbffbffffff1531f9eefefff47ffdffffffa420f9ffffff17f4fb0461fdf",
  "fffff1f3ff90421ff8fbaffffffff5564fd4464fd0421f9g12/2f2ffd242ff9ffffff442ff9cfefcfe4fd4",
  "f5c644f66666ed474feffffffe4644efdeeeedffcce4465feffffff466f4ecceceeceeecec67c5ed4744ef",
  "fffff44644effffffccfdce6fff4fffffff55f75f4c6f4efdefcdfe777ffffffffe666ffd74fffffffffcf",
  "44dfffffffdf44ffc65cdfffffffc744dff666dfffffffe6c5ffc644dfc644dfe74cdg14/655dfc6f4dfdf",
  "f5dfc6f4dafffae23732ebbeaae22f22ea2f2feg13/3633e33fffea263feffffff22622e22662eaeeffe22",
  "6a3ef6666e22667f2af22effffffaaebae2fe32f266f2e33733f627f2ecfbf89e575fd71380967766fc130",
  "fdffffff613009f1322953f00b4171c9ffffff77322b413229cdba89433f595574fd413c49513119ffffff",
  "cfb98fffffff45bf09f13319c13ff9g144/cdefcc20358e50640f22262e8f34fcffffff22362ef1262c11f",
  "40e0065fcffffff0faf4c002f2cffffff566c5c56f54fa0264c00640cffffff8fad8cafad8d042f0c1137f",
  "d113f1d8dafa964754d11644b22262bg13/02409f1262911ff0b0065cfffffff22262b002429ccfecdf66c",
  "5f55755d802649g12/c8bda92fa58d042f0b11ff19002f89ffafab31713f54646f2a222f8a70fdfffffff0",
  "2129f33f2b55f46f0f65e9ffffff1171390820298cbaa98aacbfd474fd98ace9202229ffffff8ba9a92f2f",
  "298cafa91f3339042ff99fefcc7f714c1f304f7f226e9f30fdffffff7ff44cff6e6c1ff1ce1f6fdcffffff",
  "1f204cffffffbfaeee3f285c7f7f7f9facec3f2f6effffff9fb9fd3f315dffffff1f33df1f2f4c"]

/-- Packed bitset 3 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask3 : Nat := sunMask% [
  "cdeffc20f108fffffff2222a803ffcffffff20200ff1222811f00a0061c8ffffff88a88800202f8caa8822",
  "2a3a54644c88acc8002008ffffff88a9882f2109262f2f113319002f088dafa8203928f02828666e6ea23a",
  "feffffff202ff8f56e6c11f9fb0069e8ffffff88a8a8002828aeaaaf022838546c6c002c68002828ffffff",
  "88a9a8afa9af0f2f28113bf9113f39cdffcc64754f1f300826322a8430fcffffff26322af5333915f00f8c",
  "f9c8ffffff0430080430289dbb9906381854744c1535f9043008ffffff8cb9882f31f9153f19153319ffff",
  "ffcfaf886f39085f28087ffb3bdf39fdffffff6f2f0fff2a285ff80fff69f8ffffff4f28085f3939dfbb99",
  "4f28187f6e6e6f2e6a4f2808ffffffefabaa6f6d4d6f2f2a5f7f5d4f2f08g144/cfefcc23f10857644c23f",
  "22aabbafeffffff333119f3222813f00a23f3eag12/03202f8faaf803281857644c8bacc8032008ffffff8",
  "ba9882f2109072f08133319133f19g144/efefee6633aa7622aa6622aae632feffffff6622aaffaaaa77f6",
  "ee6663eaffffff6622aa6622aaeeaaaa662aba76f6ee6666ee6622afffffffeeabaf7f33bb662faa7733bb",
  "662faag145/dff8ffffffff0f00ffffffff0f0fffffffff0f00ffff33ffffffff1ffdffffffff0f00ff8f8",
  "fffcfafff2f81ff4f44ff0f44ff8f88ffffffff8f98ffff10ff4ff0ff1f31ff4ff4f8daf88f03108102008",
  "22222a9131fdffffff202008f1222811f00a0061f8fffffff02f080f20288caa8802281854644c0f244800",
  "200fffffff88af88afff8f04ff0855775dffaff8afffae20f10cf0f00cf2f22e80f0fcg13/1f22c11f00e0",
  "0f1ccffffff88f8fc00f0fc8cfa8c46fc5c76f66e00f44c44f44cffffffccfdcc2ff32g13/44ff4c8dff88",
  "28f10f18f0082af22a99f1fdg13/9f228ffffff2af3eaffffff08f00808f0288cfa880af8185cf44f08f44",
  "819f119g12/2ff109ccffcc19ff1908ff08afefae22732e32622e22622ea27ffeffffff2f622ef3622e33f",
  "22e2263eeffffff22622e22622efffffff26a3e76666e22666e22f22effffffaaebae2f632f26ff2e33733",
  "faaefae8daf88ffffff98a88g19/202808f12a28f1f80a446dfcffffff002808ffffff8caa8f022818557d",
  "5d222efa00280fffffff88a98f2f2909262f2a113b19002f089dff99a8f988106808aaeaaa8078fcffffff",
  "2068f8f56e6c11f8fa0069c8g12/00682f8cea88226a3a546c4c446c4c006808fffffff8e988fffb2b046f",
  "0fffffff006f08ffffff6677eefeeeee6666eee676feg13/766ee77f6ee6667eeffffff6666ee6666eeeee",
  "eee666efe766fee6666ee66f6eeffffffeeefee6f67ef666fee7777ff666fee8dafa8203528f02f2f22262",
  "a8034fcffffff22262ff1262811f42a1175f9g12/0024f88faea8ffffff54646cffffff002f28g12/2f252",
  "9042f28ffffff44ff6c8daf88203108f0200f2f222f8030fcffffff202008f9aaa833f22af061c8g12/002",
  "0288caa8802281854ff4c002448002008g18/042f08113319002f08cdefccffffff546c4c666e6ec47cfcf",
  "fffff646c4cf57f7d55fc4ef46dccffffff446c4c446c6fcfeecc466c5c766e6e446cfc4f6c4cffffffcce",
  "dccffffff446f4c777f7f446f4cbfbffbffffff1531f9eeeefff43ffdffffff2420f9ffffff15f0fb0461f",
  "9ffffff153ff90420ff8faaffffffff5464fd4464fd0420f9g12/2f2ff9042ff9ffffff042ff9cdefce647",
  "54e54644e66666ec474feffffff64644efdeeeeddfcce4465feffffff446f4ecceceecceece466c5e54644",
  "effffff44644effffffccedce6fff4fffffff55775f446f4efdefcdfe776ffffffffe666ffc74fdfffffff",
  "cf44dfffffffdf44ffc65cdfffffffc644dfc646dfffffffe6c5dfc644dfc644dfc644dg14/654dfc6f4df",
  "d775dfc6f4dafefae22732ebaeaae22f22ea272feg13/3622e33fffe2263eeffffff22622e22622eaeeffe",
  "226a3e76666e22666e22f22effffffaaebae2f632f266f2e33733f226f2ecdbf896575fd51300967766fc1",
  "30fdffffff613009f1322951f00b4171c9ffffff63322b413029cdba89433f195574fd413449513119ffff",
  "ffcfb98fffffff453f09513319413ff9g144/cdefcc20350c10240f22262e8f34fcffffff22262ef1262c1",
  "1f40e0065fcffffff0f2f0c002f2cffffff466c5c54f44f00244c00240cffffff8fad8cafad8d042f0c113",
  "7fd113f1d8daf8964754d10240922262bg13/02409f1262911ff0b0065cfffffff22262b002429cceecdf6",
  "6c5d55755d002449g12/88ad892f2509042f0911f719002f09afafab31313f54646d22222b8030fdffffff",
  "f02029f32f2b55f46f0f61e9ffffff1131390020298caaa98aa8bf5464fd88ace9002029ffffff88a9a92f",
  "2f298cafa91f3339002ff99fafcc3f314c1f204f3f226e9f30fcffffff7ff44cff666c1ff04e1f6fccffff",
  "ff1f204cffffffbfaaee1f285c7f777f9faccc3f2f6effffff9fb9dd3f315dffffff1f335d1f2f4c"]

/-- Packed bitset 4 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask4 : Nat := sunMask% [
  "cdeffc20f109fffffff2223ea23ffcffffff22200ff1226a15f82b0061c9ffffff98ac8840212f8caa8823",
  "2aba54644c88acc8002008ffffff88a9883f2509262f2f113319802f088defa9203928f82928666f6ea33a",
  "feffffff202ff8f57e7c11f9fb0079ecffffffc8a8a82028acafaeaf022838546c6c082e69002828ffffff",
  "8aa9a8ffa9bf2f2f681b3ff9113f39edffcc6475cf1f380826322a8534fcffffff26326bfd333915f80f9c",
  "f9caffffff04320854b0289fbb990e381854744c1535f9043008ffffffccbba8af71f9153f19153399ffff",
  "ffcfaf886f39087f2c087ffb3bdff9fdffffff6f2f0fff2a285ff80fff69f8ffffff4f28485f3939dfff9b",
  "4f28987f6f6e6f2e6a4f2828ffffffefabaa6f6d4d6f2faa5f7f5f4f2f08g144/cfefdc23f3085764cc23f",
  "22aabbbfeffffff733119f322a813f00a2ff3eag12/03222f8faaf803ac38f7644c8bedc8033028ffffff9",
  "ba9882f2909072f081b73199f3f39g144/efefee6f33aa7622aa6622aae636feffffff6622aaffaeae77f6",
  "ee6663faffffff6622aa6e22baeeeaaa662afb77f6ee6666fe6622afffffffeeabafff33bb672faa7737bb",
  "662faag145/dff8ffffffff0f00ffffffff0f0fffffffff4f48ffff33ffffffff1ffdffffffff2f06ff8f8",
  "fffcfafffaf81ff4f46ff8f44ff8f88ffffffff8f9affff98ff4ff0ff1fb1ff4ff4f8daf88f83168122028",
  "22222ad133fdffffff20a01cf1262c51f00a0661f8fffffff02f0a0f20388caa8c022c1954644c0fa64800",
  "260fffffff8caf88afff8f06ffc855775dffaff8afffae20f10ef0f10efaf22e90f0fdg13/1fa2c11f06e0",
  "0f1ccffffff88f8fc40f0fc8cfa8c46fc5c76f66e02f64c44f44cffffffccfdcc2ff32g13/44ff4c8dff88",
  "2cf30f18f8182af22a99f1g15/9f229ffffff2ff3eaffffff08f0080af0288cfa880af85c5cf54f28f5681",
  "9f1d9g12/aff109ecffcc1dff1d88ff08afefae2273aef2622e22622ea27ffeffffff2fe2aef3626e3bf22",
  "f2263eeffffff22622e2262aefffffff26a3e76666e326e6e23f22effffffaaefaf2f632fa6ff2e37733fa",
  "aefaf8daf8affffffb8a88g19/70680af12a6cf1fc0e44edfcffffff00a808ffffffccaa8f022c1c557f5f",
  "622efa00280fffffff88e98f2f291b262f2a113f19002f089dff99a9fb8c146808aaeaaa8278fcffffff30",
  "68f8f56e6c11f8fa0469c8g12/00e8af8cea882e6b7a746c6c446c4c006808fffffff8e988fffb3b046f0f",
  "ffffff016f08ffffff6677eefeeefeff66eee777feg13/766ee77feee6667eeffffff6666fe6666eeeeeee",
  "e666ffe766fff6666ee67feeefffffffeefee6f67ef666feeff77ff66efef8dafa8203528f02f2f23262a8",
  "034fcffffff62262ff1262815f46a5175f9g12/0024f88faea8fffffff46c6cffffff002f29g12/2f25292",
  "4af28ffffff44ff6c8dafd820b10af0200f2f222fa430fcffffff222018f9aaa833f2abf261c8g12/02202",
  "88cae8c02285c54ff6c02a448002008g18/042f08133319022f08cfefdcffffff576c4c6e6e6fc47cfcfff",
  "fff646c4cf57f7df5fc4ef46dccffffff466c4c446c6fcfeeec466c5e766e6e446cfe4f6c4cffffffccedc",
  "cffffff4c6f4c777f7f446f4cbfbffbffffff1531f9eefefff47ffdffffff2420f9ffffff17f4fb0461fdf",
  "fffff1f3ff90421ff8fbaffffffff5564fd4464fd0421f9g12/2f2ffd242ff9ffffff442ff9cfefcf64fd4",
  "f5c644f66666ed474feffffff64644efdeeeedffcce4465feffffff466f4ecceceeceeece467c5e54744ef",
  "fffff44644effffffccfdce6fff4fffffff55f75f4c6f4efdefcdfe777ffffffffe666ffd74fffffffffcf",
  "44dfffffffdf44ffc65cdfffffffc744dff666dfffffffe6c5ffc644dfc644dfe74cdg14/655dfc6f4dfdf",
  "f5dfc6f4dafffae23732ebbeaae22f22ea2f2feg13/3633e33fffe2263feffffff22622e22662eaeeffe22",
  "6a3e76666e22667f2af22effffffaaebae2fe32f266f2e33733f627f2ecfbf896575fd71380967766fc130",
  "fdffffff613009f1322953f00b4171c9ffffff77322b413229cdba89433f595574fd413c49513119ffffff",
  "cfb98fffffff45bf09f13319c13ff9g144/cdefcc20358e50640f22262e8f34fcffffff22362ef1262c11f",
  "40e0065fcffffff0faf4c002f2cffffff566c5c56f54f20264c00640cffffff8fad8cafad8d042f0c1137f",
  "d113f1d8dafa964754d11644b22262bg13/02409f1262911ff0b0065cfffffff22262b002429ccfecdf66c",
  "5f55755d002649g12/c8bda92fa58d042f0b11ff19002f89ffafab31713f54646f2a222f8a70fdfffffff0",
  "2129f33f2b55f46f0f65e9ffffff1171390820298cbaa98aacbf5474fd98ace9202229ffffff8ba9a92f2f",
  "298cafa91f3339042ff99fefcc7f714c1f304f7f226e9f30fdffffff7ff44cff6e6c1ff1ce1f6fdcffffff",
  "1f204cffffffbfaeee3f285c7f7f7f9facec3f2f6effffff9fb9fd3f315dffffff1f33df1f2f4c"]

/-- Packed bitset 5 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask5 : Nat := sunMask% [
  "fffffffff7g11/7fffffffefffffffffdfffff7fafffffffff5fbg15/5g13/afff5fefffdfafffffeg15/5",
  "g11/7fffffffafdffffffff2ff9fb3df7ff6ff3fbg15/5ff7df1fbffffffedfffffffffbaffdf9adffffef",
  "f3fdfdf5fd6fffff6ff9ffbdfffffffbfffdfff9bffffffdfffffff9ffbfffffcefffdcg14/7g11/7f76ff",
  "ff339fdff8ffffbeafffffffffb2afdf9a8ffffddfff9fff5ff5ff5fffbfdff8cfffffffdffe8fffff9fff",
  "ffff5f3g12/8efffffffffd59fffb3bfffbg12/4ffffb38g21/b6afff9b9g16/6effff6affffacg11/bfff",
  "d5dg16/8g149/defff328f7f5fff3f33afbfffefffffff7f55df7f7fcfbfbcfffffeag15/baffffffcf7fd",
  "f9f7f5ecffffcbfbffaeg10/cffff939fffffffbf3f9ffffbbg153/3bff7f3ffffffaff7g23/7f7eff7f3g",
  "12/affffbbfffffeff7fbfff7f7eg11/ag16/3bg17/ag437/affff92ff5f57fffffaff3fbg21/1fb6ff3f1",
  "eg10/bfff5f5ffffffeffffdfff7f76ff7f77ffdffeg16/33g14/dfffffdfffffff74ff9fd39fbf76bfbg1",
  "7/9f739fffffffff7eg12/bfffda9fdffcdfbfffdfdf54ffdf5fff9ffddg15/7bffdfffdfdfffffbff8bff",
  "fffffffbbffffbbffffbbefffffeg11/efffb7efffb7ffffbg17/bfefffffffffbfeg10/7eg21/b3ffffff",
  "efffbffffffbffdffcffffffffdfddg20/7fddff5fffcf5ffdff7fdfcg10/eefffffffdffcff7fdfef5ffd",
  "ff7fffeffffcffffffffdffcfffffdffffffef5fffdg17/efffffbfffffef3fffeg17/efffffff7fffeg13",
  "/7fffffffffefffffaf7fffef7fffeg13/bfffag19/bfffbg21/7eg26/7ffeff7f7g15/7ffefffffeff7ff",
  "fff7fffff7f7efffffeg11/effff7g24/bffffffff9fffff7f77ff7g11/7f77fffffbff5f7fff7f5g17/5g",
  "27/9ffbg16/d7ffdg17/dffffffff6g14/7g11/7ff7dfdfffff7fffff7g17/7ffedfdfffdfffffdf5ff7df",
  "fffeffdffedg19/dfffff7fffdffffeg14/7fd5dffff6ff7fffefffffff7fdfcf5ff7ff5ff4ff7fdfcg10/",
  "6ef7fdfffffffff7fffefffffffdfdfeg13/dffccfffffffdfffdfffffffdffdeg13/5f1f9g19/7f7fdfff",
  "ffff7g23/5g17/5f5fdf5f5fffdg21/dfdfff9fffffffdfffbffffeffffd6ffdf55ff7f7fef7fffeffffff",
  "f7ff4efdfffeg22/6efdfdeeffffcefffdfef5f74efffffffdg15/effff5ffffffff5f7fffdfffffdffdff",
  "ff77g10/7g17/d6dfffffffff74fffffddg10/6ffff7edfffffffffdfffdff5dfdf54fffffcdg15/5ddg13",
  "/dffcg10/3fefffbfff3f32ef7fbg15/bf37ffffffffbfbfeg10/3eg17/ef7f7fef7f77ffbffaefffffffb",
  "ffeefffb3ffffffefbf3fffbffbg10/5fff1f9f9f7f7g19/df1f3f9fffbfff3f1f9fffffffffbfbf7f3fbf",
  "dfffdf7fff9f5f7fdf7fdfbf9fffdg19/dfff9f1f3fdfffffbg145/dffdffffd9ef9fd9ffbffbefffffeg1",
  "3/bffbef9ffbffbfdfdg11/efdffbdfffffffffdfcfffdfffdffdff9fffcg10/dcfffffffdfffcfffffdf9",
  "ff9g298/74dfff15ffff36ffffbg11/74dfffffdfff3cg16/bg12/effffbffffff7ffffdefffffeg12/dff",
  "f15dg16/cf"]

/-- Packed bitset 6 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask6 : Nat := sunMask% [
  "fffffffff7g11/7g53/5g17/7g29/5g11/7fffffffffdffffffff3ff9fb3dfffffffffbg15/5fffff3fbg1",
  "7/bbffdf9bffffffff7fffdf5ff7fffff7ffffffdfffffffbfffdg11/dfffffff9ffbg10/dg35/3g13/bff",
  "fffffffbfbfff9f9fffffdg17/bg17/bfffff9fffffffff7g12/9g11/5g28/bbg28/9bg17/7fffff7g191/",
  "dffffbbg38/bfbdg22/bbg10/dfdfffffdffffdg22/9g13/dffffbg154/7fff7f7g33/7f7fff7f7g27/7ff",
  "fffff7g29/7g462/7ffdg86/7g44/dg11/9ffb9fff7g23/73g10/7g17/db9fdffddfffffdfff55g11/ddg1",
  "9/dfffffdg25/bbg34/b7g22/bg59/bg12/dg11/dg65/dffffdffffffdg11/dg54/bg37/7g17/7g15/bg25",
  "/bfffbg19/bfffbg148/bg41/bff7f7fffff5g17/5g47/dg21/dffffffff7g32/dg11/7g21/dfffffdffff",
  "fff5fffdg31/dfffff7g167/5f3f9g31/7g23/dg17/5f5fdg31/dfffdfffffffdfffbg10/7ffdffdff7f7g",
  "21/dg43/dfff7f75g38/5fffffdfffffdfffffff77g10/7g29/75g17/7ffff7g11/dfffdff5dffff7fffff",
  "ddg17/dg13/dffdg10/3fffffbfff7fffffffbg17/37ffffffffbg14/3g20/7ffffffff7g32/bfbfffbffb",
  "g10/5fff1fff9f7f7g21/bf3fffffbfff3f5fbfffffffffbfbg13/7fff9f5f7fdfffffbfffffdg27/3fdff",
  "fffbg148/dfffffbffdffdg38/bfdg15/dffbg10/dg39/dg11/9ff9g298/75dfff35ffff77ffffbg24/dg3",
  "4/bffffff7g24/dfff1fdg16/df"]

/-- Packed bitset 7 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask7 : Nat := sunMask% [
  "g59/bg41/ag41/afdffffffffaff9fffdg25/dfffffbffffffffedg10/bffdffedffffeffffffffdffefff",
  "fffffbfffdfffffffbfffdg19/9ffbg149/8g11/dg23/efffffbg47/efffff6fffffag35/8g149/dfffffa",
  "ff7g15/efffffff7ff7ff7fffffbffcg23/effffffefffffff7fffdffffcg24/dg11/dg163/7g38/eg29/e",
  "ffffffff7g14/eg482/dg35/5g41/7g53/dg11/9ffbg29/3g29/effdffcg11/5ffffffffbffdg20/dfffff",
  "dffffffffdg30/eg11/eg35/eg22/7eg43/dffcffffffffdffdg20/7fffff7fffff5ffdffffffcg22/efff",
  "fffff5ffdffffffeffffcffffffffdffeg14/dfffdg35/eg29/eg23/efffffff7fffeg19/bfffeg19/bfff",
  "bg49/7ffeg20/7ffffffffeffffffff7ffffffffefffffeg11/eg38/bg89/bffbg38/dffffffffeg26/7ff",
  "fffdfffff7g23/7ffeg14/5fffdffffefffffedg19/dfffffffffdffffeg158/5fff9g19/7g11/7g41/5ff",
  "fdg43/dfffbg10/6fffffdg12/eg10/6eg28/7fffffeeffffceg10/6eg23/eg25/dffdfffff7g41/4fffff",
  "ddg10/7g20/dff5dffff6fffffcdg17/dg13/dffcg47/7g12/eg10/7g20/7ffffffff7fffffeg11/eeg37/",
  "bfffbg25/7g11/bfffbg11/bf7fffbg13/5fffdfffffbfbfffdg25/9fffdfffffbg148/dffffffffdffdg3",
  "2/dfffffbg17/dg53/dg11/9g302/cdffffdg23/6g11/cg41/7fffffefffffeg12/dfffffdg16/cf"]

/-- Packed bitset 8 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask8 : Nat := sunMask% [
  "ffffffbff33bffffffffb33fbg13/bfbfffbbffbffb3bbfffdg15/b1bfffffddfffbfbg24/bfbfffbff559",
  "ffffffbff7ffffbf3bfffffffffd7ffffffff7ff7g20/5ff7fd5ffffd7fdffffffffdffffff5g10/d7fd7d",
  "ffffffdffffff7fd7dffffffdg16/ddffffffdff7g22/3fbfff7g11/bfbfff3fffffbfffffbg13/bfffbfb",
  "g23/bfff7g29/3fbg15/d5g46/9g14/dfb9bfffffdg15/bf7g15/bg23/bg154/bf31dfffffffff7ffbg12/",
  "bfbbff7f7ff93f35g19/dbfbbfffffff9ffdbfffffff9g17/9ffffdbff9ffffffff9ff7fdffff3g154/7g1",
  "7/7g23/7fff7f7g27/7g17/7f7g17/7g11/7g179/bg12/bg28/dg53/9fffdfffff9fbfffdg158/5g11/7g3",
  "5/dg41/7fffff7g17/7g17/7g20/bf3fbbff3g17/bbfffffffbffbffffffffbffffddbf1bdddfffdfffffd",
  "ffffffbfff7bfff7fdg12/bffffbfdffff9dfffdg27/7g29/7fffff7g17/7g47/7g24/bg47/bfdg11/dffd",
  "9bffffffdffffffffddg16/d5fffffffdfffffffff5bg16/1bffffffbbfbg14/bg11/bffbffffffffbffbf",
  "ff7fbg14/bbfbffffffffbffbg15/7g11/bg23/bg25/7g27/7fffff7f7g65/7fff7g18/bfbg22/7g21/7f7",
  "7fdff5g14/d7f5g44/bff7fff7g14/7fffffffb9f17bffffffbff3bfbff3ffffffffbbffbff9fbffbbf3bb",
  "f3f1g14/bffff9fffffdf7fd7dffffffbffffffff57dg19/5fffff7f7ffffff7g193/d7f7ff97f1fffffff",
  "f9fbff9ffffffdg41/bffffdfdfffdfffffffdbffbfffffffdff5ffffffff7f77ffff7g26/dff5g30/dg14",
  "/7g20/5fffffffd5fffffdff5g10/77g10/7fffff7g23/77g16/57ffffffdfffffffffddg16/5ddg15/5fd",
  "fdfffdfffffffdffdg147/bffffdfdfdg25/bbffbffbbfffffbfbf3fbg13/bg13/7fff9ffffffffbffbfff",
  "dfdg19/7g11/9bg153/bbffbg26/bbffff9ffff9dff9f9bfdffffffff9fbfdf9dbfbfffffffdffddffffff",
  "fffbffffffdffffffff9ffffffffddffdffff9ffffff9bfffffbfbffdf55dffffffbbf77bg19/dff7g19/b",
  "fb73bf9b5b9g10/7fffffff9ffffbg13/bbff9fff5ddfdffff99fffffdff9bg153/57dffffffffb37ffffb",
  "g18/7g23/7dg14/b9fdffffffffbg17/bffdfff17dg18/"]

/-- Packed bitset 9 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask9 : Nat := sunMask% [
  "fffffffff7g11/7g16/bg36/5g13/bg33/5g11/7ffffbffbg43/5ff7ff7fffffffdg15/5g11/7fdfdg17/d",
  "g23/dfffffffdg43/bfffff3g25/bfffbfbg23/bg33/3fbg63/dg16/b9g22/bf7g15/bg23/bg154/bfbfdg",
  "37/bfbdg22/bbg46/bg13/dffffbg154/7g41/7fff7f7g27/7g37/7g191/bg95/9fffdfffff9fbfffdg206",
  "/dg41/7fffff7g58/7fffffbg17/bbg28/9bdfdfffdfffffdg11/bfffffdg19/dfffffdg31/7g29/7fffff",
  "7g17/7g47/7g24/bg65/bg35/5g35/9ffffffffbfbg29/bg15/7g19/bg11/bg15/7g11/bg23/bg150/bfbg",
  "46/77ffff5g15/7f5g47/7fff7g25/5g11/7g21/dfffffff7fff7f7g19/dfffffdf7g20/7g20/dfffff7f7",
  "ffffff7g194/7fffff7f5g13/bg53/dfdfffdfffffffdfffbg19/7f77g34/5g45/7g29/5g19/7g11/7g29/",
  "77g17/7ffffffdfffffffffdg18/ddg15/5fdg13/dffdg154/dg31/bfffbfffffbfff3g15/bg13/7fff9g1",
  "1/bfffffdg19/7g167/bg44/bffbfdg10/bffffdbfbg10/dg39/dg11/9g301/5fdfffffffff77ffffbg18/",
  "7g39/bbg10/bg17/bffdfff1fdg18/"]

/-- Packed bitset 10 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask10 : Nat := sunMask% [
  "fffffffff3g10/b33g15/bfbfffbffffffb3bg20/bbbg10/bfbg26/bg23/bffbg19/7g23/5ff7fd5ffffff",
  "fdg15/5g10/dffdffffffffdffffff7g35/dg205/9g14/dfb9ffffffdg17/7g15/bg23/bg154/bfbg39/bf",
  "bdg20/bfbg12/bg34/bg18/bg154/7g41/7fffff7g27/7g17/7g19/7g191/bg41/dg53/9fffffffff9fbff",
  "fdg206/dg41/7g41/7g22/3fffffbg17/bg11/bg14/dbf1bfddg20/7bg23/bfdffffddg31/7g29/7fffff7",
  "g17/7g72/bg49/dg14/d9g43/dg27/9fffffffbg17/bg11/bffbffffffffbffbfff7fbg14/bbfbffffffff",
  "bffbg51/bg199/77fdff5g17/5g44/bff7g18/7ffffffffdf7g11/7g21/dfffffff7fff7f7g27/7fd7g38/",
  "5g208/dff7fff7f5g10/bfffffffffdg41/bg30/dg46/dffdg30/dg43/ddffffffffdg22/7g29/7g17/57g",
  "16/ddg34/5fffdg11/dffdg152/dg33/bfffbfffffbfbg17/bg13/7fffbg11/bg25/7g11/dg154/bbg40/b",
  "fffbffbfdg10/bfdf9dbg39/bg12/dg11/9ffffffffbg13/bbff7g20/dg24/bf3ff9bfbg11/7g43/99ffff",
  "fdff9g154/7g10/b37ffffbg18/7g23/7g52/1g20/"]

/-- Packed bitset 11 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask11 : Nat := sunMask% [
  "fffffffff3g10/bfbg15/bfbfffbbfffffbbg22/9bg10/bg28/bffffff5g16/bg46/7ff7ff7g23/7g68/7g",
  "42/bfff3g25/bfffbfbg57/bfbg15/dg47/dg14/dfb9ffffffdg15/bf7g15/bg23/bg156/bg14/bg23/9ff",
  "bdg23/bfffffff9ffdg26/9fffffbg11/9fffffffffbg154/7g41/7g71/7g204/bg92/9fffffdg206/dg41",
  "/7g64/7fbg22/bfffffffbg11/bfffffdbfdbfddg16/bfff7bg18/bffffffdffff9dg31/7g29/7fffff7g1",
  "7/7g72/bg49/dg11/dffd9g16/dg26/dfffffffff5g17/9fffffffbg17/bg11/bffbg32/bbfbffffffffbf",
  "fbg51/bg197/7ff7fdff5g15/7f5g47/7fff7g25/5g11/7g21/dfffffff7fffff7g69/5g208/d7f7fffff5",
  "ffffffffdg11/dg122/dg66/dfffffffddg31/7g29/77g16/57g16/dg35/5g18/dg154/dg31/bfffbfffff",
  "bfbfbg15/bg17/bg11/bg25/7g166/bbg29/bbffffdffff9fff9ffbfdffffffff9fbfdf9dbfbg37/9g17/9",
  "ffffff9bfffffbfbg13/bbff7g20/dg22/bfbf3ff9bfbg19/9g30/dffffbbfffffdff9g154/5g10/b37fff",
  "fbg18/7g51/bg24/1g20/"]

/-- Packed bitset 12 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask12 : Nat := sunMask% [
  "g21/7g18/bg11/bg23/bg12/bg33/7fbfffffffff7fffffffbg43/dg10/dffdffffffffdffffffdg22/dg3",
  "4/dfffffffdg205/9g17/9ffffffdg17/7g194/bfffdfffffffff7g21/7f7fff3fb5g20/bfbg12/bg34/bg",
  "11/7ffffff3g196/7fffff7g27/7g37/7g191/bg95/9fffdfffff9fbfffdg313/7fffff3g17/bg11/bg13/",
  "dfbf1bfddfffdg17/bg23/bfdfffffdg31/7g29/7fffff7g17/7g47/7g74/dg11/dfffbbg34/7fffffffdg",
  "27/1bffffffbg17/bg11/bffbffffffffbffbfff7g17/bfbffffffffbffbg15/7g11/bg23/bg25/7g35/7g",
  "65/7g47/7g23/77fdff5g17/5g44/bff7g41/7fffff7g15/dfffffff7fff7f5g25/df7fd7dg16/7g20/dff",
  "fff7f7g200/d7ffffb7f1ffffffffbffff9ffffffdg48/dfffdfffffffdfffbg54/dffdg30/dg43/ddg31/",
  "7fffff7g23/7g18/7ffffffdfffffffffddg17/dg16/5fdg13/dffdg186/bfffbfffffbg19/bg13/7fff9g",
  "11/bg192/bbg40/bfffbf9bfdffffffff9fffdfbdg40/bg12/dg11/9g26/7g20/dff7g19/bfff3ffdg41/b",
  "g16/99fffffdffbg156/dfffffffff77g23/7g23/7dg15/9fdg29/dfff1fdg18/"]

/-- Packed bitset 13 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask13 : Nat := sunMask% [
  "ffffffbff9g10/bfffbg13/bfffffbbff9ffbff9g17/dff9ffdfffffbffbffffffffdg17/9fbffffffdfff",
  "fffff9fbbffffbfffffffffbffffffbbbbfffffffbffbg20/bbfbfffbg11/bbbbfbbbbbg19/bbbg15/bbbf",
  "fffffbbfffffffbbbffffbbfbffffffdg33/bfbfffbfffffbfffffdfbfffffffffbfbfff9f9fffffdfff9f",
  "bg11/bg17/9fff9f9g11/dg14/bdfbffbfdbfffffffffbg16/bbfffffbdg19/dfb9fbdfffdg15/bffbg14/",
  "bffbg12/dfffdfffbffbg148/ddfffbfddfffddffffffbffbg10/bfbffffbbf9ffb9g19/dfbbbfffffff9f",
  "bdfdfffffd9g17/9fbfffbff9bfffffff9fffbdffffbg154/bfbfffbbbffffbbg16/bg18/bg15/bbbfffff",
  "ffffbfbg33/bfbg10/bbffffbg158/dg26/bfffffbg20/bg11/dg17/dg26/9fffffdff9ff9ffdffdg161/d",
  "g40/ddffffffffbfbg17/dfdfffffffbffdg14/dfffdfffbbg20/dfffdbfffffd9ffb9fbfffbbg21/bffff",
  "fffbg11/bbfffbdbfdb9ddffdddffffddfffdfbbfffbg18/bfffbffdffdf9dff9g13/bffffffffbbffbfbb",
  "fbg11/bfffbfffffffbbfbffbbg10/bbfbbfbbfbbg19/bbg16/bfffffbffbbfffffffbffbbffbffbfffbf9",
  "fffffffbfbbbg22/bbg13/dg11/bffbbfffffffdfffdfdffdffdfffdfffbg15/dfffffbfff9g15/bf9ffdf",
  "ffdbffbfdbdfbf9bbfbfbbffbg11/bfbfdg11/dfdg14/b9f9ffffffffbffbfbfdfffffdg21/9g19/9fffbg",
  "145/dg11/dg34/ddffffdffdg17/dg47/dg15/dfffffdfffdg37/dg33/dfffffdg43/dg28/dfffddg39/dd",
  "g37/dg17/dffffdg10/dg11/dg13/ddg34/dffffffdfdg14/ddffffdg11/ddfffdddg27/dfdfffdfffffff",
  "dg13/dfffdg29/dg40/dffdffdg24/dg17/dfffffdfffffdfffdg46/dg24/dfffffffffdfffdffddg27/dd",
  "dfdffddfffffffdffdg149/ddfffdfdf9ff99g22/bbfbfbbffffb9bf9fddbfffffffffbbbg17/9fdfffdff",
  "ffdbg33/bfdg154/dfbfffffd9ff9g20/bbfbffdffff99ffbf9bfdffffffffbfbfff99bfbfffffffdffdff",
  "fffffffdffdg13/9g17/9ffffff9bg296/dfffdfdffbbffffbbfffffbg23/bg17/bg16/bbg10/bg20/dfff",
  "9fdg14/bfff"]

/-- Packed bitset 14 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask14 : Nat := sunMask% [
  "fffffffffbg10/bg17/bfffffbbfffffbg23/9g11/bg28/bffffffdg10/bfffffbg188/bfffbg25/bfff9f",
  "bg23/bg17/bfff9fbg26/bdg41/bdg29/dg15/bg17/bg23/bg151/dffffbg14/bg23/9ffbdg23/bfffffff",
  "9ffdg26/9fffffbg11/9g164/bg65/bbbfffffffffbfbg33/bfbg11/bg190/bg98/dg248/dg44/dg21/bg2",
  "2/bfffffffbg11/bffffffbffbbddg10/dfffffbffffbg18/bffffffdffff9g157/bf9g34/bbg13/dg15/b",
  "fffffffdffffffffdffdfffdg19/dfffffffffdg17/dfffffffbffbffffffffbbfbffbffbg11/bg32/bbfb",
  "ffffffffbffbg51/bg149/dg47/dfffffffdg17/dg47/dg15/dg205/ddg37/dg45/dg49/dffffffffdg20/",
  "dg11/dfffffdg90/dg40/dg54/dg91/dffffffdg28/dg18/dg149/dffffdg30/bbfffbbffffb9bfbg14/bb",
  "g17/bg10/dbg192/bg33/bffdffff9bffbffbfdffffffffbfbfff9dbfbfffffffdg15/dg13/9g17/9fffff",
  "f9bg300/dg10/bbfffffbg70/bg24/9g16/bfff"]

/-- Packed bitset 15 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask15 : Nat := sunMask% [
  "g11/bffffffff66feff7g11/6ebfffefffffffbfffffddg10/99ff75bffffedffffebaffffffffeffaff7f",
  "99ffffffffedfffff5fdffffffff77ffff7fbaffefffffffaff9f9bdffefeffffafffffffffbeffffdfeff",
  "fbfbffffffedfffffffffbbffdffadffeeaffbefbdffffffffefeffbffbdfffffffbfdfdffffffffeffdff",
  "fffff9ffbg147/efafffffffff7ddg21/6faffffabg10/9g12/dfff793fffff9g15/6f6fff6g29/7fffff6",
  "f2g152/3ff6ef7f7ddf7f6fefffffefffffff3f33ff7f6fff3fb4g22/22g11/3dg10/eeg17/dfffbg11/3f",
  "dffff3g158/7f7g23/6eefffffff7f7effff7feg15/efffffefef7feg13/effffeg16/7fffffffeg160/af",
  "fffffff5f3bg10/3fffffffff7f6eg29/7g10/ag18/effbffag10/dfffff9fff5fffff1fbfffdff7g152/b",
  "fffffdfffffffffeg25/dfffffffffdg19/dfffffffffcg11/efffffefffffffdfffcg23/effffefffffff",
  "f9f9bffff6fffff3g17/23g10/3eg11/5ffff02ffdfecfffffdg14/bffdg20/dfffffdffffffff0g21/667",
  "eff7g11/e6feff66fffff77ffff7g17/6g22/6f7eg14/effffff7fffffffeffffffffeg18/dg21/77fffff",
  "6ffff7ffdffffdfcg11/dg10/eg15/6ffef76fcg10/dg10/effef77ffdffffcefffffffbfffffffffbffee",
  "fefffffefffffffffbfbf76efffffbfff7g17/7faffffeafaff6bfaffffffff6ffff76ffafffffffbeffef",
  "fffffff6g10/b7ffbfffffff77fefffffffff66eg21/6ffff7ffeff7f7g16/7ffffffeeg15/6feff7ffeg1",
  "6/7fff76g11/efffffefaff3fffff37ffff76f6ffff6g23/77ff7f5g15/774ffffeeag20/36f2g16/7ffff",
  "eg13/6g11/0affffffff6e6ffffafcfffffff36a3af9fafff3fbbff3f9ccg14/7829ffeeccf3685cg10/ee",
  "f76f4cg19/d7ffdf77ffdfb7f2ag157/5f1f9g11/dfffffff7f6fffffffff7fffff7f1fdg11/9fffffffff",
  "eg25/bg19/dfffdfffffffdfffbffefeff7ff6ffdfddff7676eff76fefffffff7666effeefffffffff7f5f",
  "eg10/5ffdfcefffffdffffcdg14/7ef5g12/eg13/5f7fffd7fffffefefff7f7fffffffff66ffff76g11/ef",
  "ffffffffdf74fffffddg10/7dff7f7fffffffffecdfffffffff6fffffffcdg15/7fdff6ffffdfffffd6fcf",
  "ffffeeg13/7f66eg20/777ff7fffffffffeg10/7ff7766ffffffff76e7effffffff6f7fffff6fffffffffe",
  "ffefffffff7effeff77ffff7f7efffffff77ffff37ffbf777g15/b7ffbfff7fff3f3fffbf9g11/bfbf773f",
  "bfffffff37ff9ffffffff7ffbfbfff9g19/7fffdffffffff7ffbg146/effffbffbffdffdg35/bffbfdg12/",
  "dffdg12/ecdg14/befbfffffffffedfffffffffdeg10/9g294/efffffffcdfff1dfffe67g17/7fffeeffff",
  "ffcg17/5dg15/85dffffffffefefffefeg10/dfdfff1fdfffffffff3ffffffff"]

/-- Packed bitset 16 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask16 : Nat := sunMask% [
  "g11/bg59/bfff7g13/ag11/bg21/7g11/7fffffffag10/aff9fbfdfffffffffbg15/dfffffbfbffffffedf",
  "ffffffffbbffdffadfffffffbffbg14/bffbffffffffbg23/bffbg149/ag11/dg29/bg28/b7g23/6g41/ag",
  "155/eff7f7g13/eg13/7f7fff3ff4g22/beg11/3g11/eg22/bg11/3fdg163/7f7g33/7ffeffff7g48/eg16",
  "/7g609/9fbbg28/33g10/3eg16/b2g11/dg14/bffdg20/dfffffdffffffffag58/7g17/7g24/7g22/7g69/",
  "7ffdffffffcg46/cg24/ef7fffdg35/eg53/eg19/7fffefffffffbfffeg19/bfffbg10/eg38/7ffeffff7g",
  "42/eff7ffeg16/7g33/3g37/77ff7f7g17/7g27/3ff3g47/abg17/eg13/bfffff3ffbg23/abfffffefbfff",
  "eg10/eff7ffeeg25/7g167/5f3f9g31/7fffff7fffdg83/bg148/eg44/dff4fffffddg10/7fffff7g11/dg",
  "17/cg18/dfffffffdffffffffeg46/77ff7fffffffffeg10/7g14/7ff7eg10/7fffff7g12/eg11/eg11/eg",
  "13/3g31/7fff3fbfffbfbg11/bfbg13/3fff9g11/bfbg39/bg154/bffdffdg38/bg17/dg14/dg38/dg11/b",
  "g302/cdg40/cg35/5dg10/efffffeg12/dfff3fdg18/"]

/-- Packed bitset 17 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask17 : Nat := sunMask% [
  "g75/7g13/bg33/7g19/bg43/dg29/dg65/dg205/9g12/dffff9bfffffdg17/7g194/bg29/bfbbff7f7fff7",
  "fb5g22/bg12/bg34/bg13/dffff3g196/7fffff7g65/7g191/3g42/7g52/9fff5fffff5fffffdff7g334/3",
  "7g10/3g17/1bg11/dg14/bffdg20/dfffffdffffffff5g52/7fffff7g17/7g47/7g72/dg53/dg35/dfffff",
  "fffbg31/bfff7fffffffbfff7g19/bg11/bg15/7g11/bg23/bg53/7fffff7f7g65/7fff7g43/7g23/77fff",
  "f5g15/7f5g27/bff3g16/7g18/7g12/bg15/bg15/bfbfffffbbff3fbg19/bfffffff7ff7g17/7g26/7g203",
  "/7fffff7f1g81/dfffbg171/7g21/df75fffffdg11/7g35/dg16/7fdfffffffdfffffdffdg46/77ff7g20/",
  "7g14/7ff7g11/7fffff7g20/7g14/7g42/bfff7fff7fbfffbg13/bfbg13/7fff9g11/bfbg39/bg151/bffb",
  "g41/bffbfdg12/dffdg13/ddg14/bffbg20/dg11/9g303/dg58/7dg15/bfdg29/dfff1fdg18/"]

/-- Packed bitset 18 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask18 : Nat := sunMask% [
  "g11/bfffffffff7g53/5g13/bg33/5g11/7fffffffbg10/bg16/bg15/dfffffbfbg18/bffdffbffffffffb",
  "ffbdg17/dfffffffbg15/dfffffff9ffbg190/bbg10/9g17/9bg23/7g208/7g15/bfbbff7f7fff3fb5g22/",
  "bbg11/bg34/bg11/7fdffff3g194/7f7fffff7g27/7g37/7g617/7fffffbg17/33g10/3g17/9bffdffdfff",
  "ffdg17/dg20/dfffffdffffffff5g22/77g28/77ffff7g17/7g47/7g72/dg53/dg35/dg42/bf7g11/7g33/",
  "bg13/7g11/bg23/bfffbg21/7g35/7g65/7g24/bg46/77ffff5g17/5g78/7g32/dg11/7g21/dfffffdffff",
  "fdg13/7ff7dg19/dfffff7ffffffff7g194/7fffff7g15/bg67/dfffbg10/7ffffffff7f77g34/5g29/ddg",
  "14/7g29/5f7fffdg25/7g29/75g17/7g16/ddg17/ddg15/7fdg13/dffdg20/7g25/77ff7g20/7g14/7ff7g",
  "11/7fffff7g20/7g14/7g22/7g19/bfff7fffffbfffbfbg11/bfbg13/7fff9g11/bfffffdg19/7g15/bg15",
  "4/bg44/bfdg15/dg13/ddg38/dg11/9g303/dfffffffff77g64/bfdg29/dfff1fdg18/"]

/-- Packed bitset 19 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask19 : Nat := sunMask% [
  "g11/bg59/bfff7g13/ag33/7g19/ag10/bg16/bg15/dfffffffbg18/bffdffbdg37/bg23/bffbg149/ag41",
  "/bg10/bg17/b7fffffdg17/6g194/3ffeeg17/eg13/7f7fff7ff4g22/36g11/bg11/eg22/bg13/dg199/7f",
  "feffff7g48/eg16/7g595/effffeg40/33g10/3g17/3bg11/dg17/dg35/ag58/7g17/7g47/7g72/dg53/dg",
  "44/bg35/7g39/ag23/afffffffbfffeg19/bfffbfffffff7ffeg38/7ffeffff7g42/efffffeg16/7g72/7f",
  "f7g17/7g29/bff2g35/eg11/aag15/bfeg13/bfbfff7fbbff3fbg18/abg22/efffffeeg25/7g183/dg19/7",
  "fffff7f3g85/bg148/eg22/7g21/dff6g17/7fffff7g29/eg16/7fdfffffffdffffffffefffffeeg39/77g",
  "23/7ff7ffeg12/eg10/7fffff7g12/eg11/eg11/efffffff7g37/7fff7f3fffbg13/bfbg13/bfff9g11/bf",
  "bfffbg35/bg151/bffbg41/bffbg17/dg14/dg14/bffbg20/dg11/bg302/cdg40/cg17/7g18/dg10/effff",
  "feg12/dfff3fdg18/"]

/-- Packed bitset 20 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask20 : Nat := sunMask% [
  "f4df82f45f41f1df11fffffff27ff6ff5f11f05f01f0df98f0ff8fff5f40fffffff37f33f4ff08f45f4ffa",
  "df9af0df00f35f21f95f09f2ff81f8df8ff1ff35fffffff3ff62f27fa2f45fa3f05f01f1ff51fffffff27f",
  "27ff5f35f05f01f0df11f05f2fff5f41fffffffb7f33fcff89f67f6bfaff99fcdfcffffffff85f29f0ff81",
  "f85f01f15f33ff5ff5f15ff3f37fa3ffffaafddfcdf9dfd9fffffff9dfacfffffff8df88fcdfdcf8df8ffa",
  "ffeafffffffbffbbfcff88fcdfcbfadf9cf9df98f9dfa9f8df88faffaaf8dfc8f9dfb9fcdffcf9dfcbffff",
  "ffff5f8fffffffff5f59ffffffff5f44ffff11ff7fa3ffdf10ffff0fff5f40g10/37ffff51ffdfdaffdfdc",
  "ff5f82ff5f21ff5f08ffff88ff7f00ff5fb1ff5ff4ff7f42ff7fafff5f93fd5fd7ff5f91fffffffbffb7fd",
  "5f91f95f91fbfff3f95fbffb5ff1fffffffb7fb3ffff91ff5fd3fbdf99fffffffb5fb5f95f99fbfff3f95f",
  "91f95fb3fd5ff5f95fd1fffffff5ff8ff3ff27f1ff15fffffff9ff8cf1ff15f1ff17f5ff54f1ff0ff3fff4",
  "fffffff3ff37f5ff44f7ffc6ffff9df1ff15f9ff27f9ff0cf3ff8cffff5ff5ff35fffffff1ffc4fffff6ff",
  "5f83f07f01f15f11fffffff45f45f15f31f05f41f0df11ff5f0ff25f49fffffff37f3ff4ff01f4ff47fadf",
  "d9f0ff01f15f21f85f09f0ff81fc5f01f15f31ff5ff5fffffffefffff5dfdff6ff6ff7dg10/cdf4ff5ff5f",
  "f4df4ff4df5ff4dfeff6df4g11/7ffcff4ff6df4ffedfdff4ff4ff5df6fffdf4ff4ffcfffdfcff5df7g14/",
  "6fffffcdf9af9fff9f9df9dfffffffadf8cf9df99f8df88f8df98f8dffffadfcg20/edfcafadff8f8df98f",
  "9dfb9f8df88f8ff89ffffaafddfb9ffdffff9ffdffbffaag145/4ffcff8ff2ff3ff33fffffff4df04f1ff1",
  "5f0df01f4df74f8df8ff3df51fffffff3ff33f4ff10f4dfc6fedfddf0df00f5df21f8df2af2fff1fffffff",
  "3ff3ffdfff5fddf44f6ffa2fc5ff2f05ff3ff5g10/1fff5f37ff3f05ff0f8dff8f05ffff25ff1g17/8f45f",
  "f2ffdff8f05ff0f37ff3f8fff8f0fff8fffffff9dffffc7ff4f15ff1f27ff2f45f9ff07f0ff9df9g14/15f",
  "fff05f8ff0ff1ff05fffff5f4ffffffff37f3ff4ff2ffcdfcffadf9ff05f0ff15f3ff95f1ff0ff8fff7f2f",
  "f15fbffcfffff55fcff27faff45f92f15f11f17f11fffffff05f94f15ff3ff5f92f2ff32f8df9ff35ff1g1",
  "3/4ffd4fcdfdafaffbef05f10f15f31f9fff9f0ff90f85f3ff97f31fcdff4fbfffafaffbafcdfcefffffff",
  "55ff5fffffff45fc4f55fd5f45fc4f4dfd4f45fcff6dff4fffffff77ff7f4fffff45fc6fedfdff5ffc6f77",
  "fe5fc5feef4ffc4fc5fc5f55ff5fcdffcfd7fc4f6ffeef67fa2f67ff3g13/27f26fffffffa7ff2f2ff32fa",
  "fffffeffeeg13/effaaf67f62faffbaf27f22ff7f67fe7f2af3ffa3fa7f22fffffffe7ff6f37ff2f27faaf",
  "ffffff25f01f35f11ffffffffdf04f35f91fffffff2ff12f25f0ff25f50fffffff3ffbbf6ff00f67f42fad",
  "f98f35f19f35fa1fbff28f2ff80fa5f20f37ff7fe5ff4ffdfc8f67feff4ffe2g19/4ff64fffffff0ff20f8",
  "fff8f0ff2ff6ff60g13/4ff20f6ff62g10/20fffffff8ff28f0ffa0f8fff0f1ff31fcfff4f1ff6ff2ffa2f",
  "45f8afc5f81g13/05f84f97f91f05f80f0dfd2f15f9ff25feg12/3f4ff81f45fc2fadf98f07f80f9ffadf9",
  "5f88ffff80fa7ff2f1fff1fc5ff5f55fd4f27faaffffffff5f45f15f11fffffff15f15f15f13f05f20f0df",
  "10f0ff0g14/3ff33f4ff80f45ff2fbdf98f0df01f15f21f85f0cf0ff80f8ff88f15f31fc5ff5f1dfc0f67f",
  "b2fffffff0ff21f1ff31g13/1ff31f1ff21fffffff2ff2ff2fff1g13/4ffa1f4ff77fffffff5ff71f1ff25",
  "fcfffdf2ffa3f8ff3ffffffffefff7f1ff61f3ffa3f5dfc2f55f61f5df51fffffff55f4cfffffff55f48f7",
  "ff72fffffff75fc0fffffff77f77f5ff40f7df42ffdfd8f77f6afffffffdff5ff5ffc0ff7f62f55ff1fddf",
  "f5f55ff6f77ff2f45f83f07f21g13/05f4ff15f95f0ff20f0df10f0df0ff25f41fffffff37f33f4ff10fff",
  "ffffadf98f05f10f15f21f85f4cf4ffc4f85f8ff15f35fc5ff4f55f44f27faff77fe6f67ff7f7ff77fffff",
  "ff7ff7ff77f77f6ff6ff7ff7ff67f6fffffeefffffff7ff77f6ff66f67f66fefffef67f66f77f67fe7f6ef",
  "ffffffe7f66f77f77fefff6ff7f66f67fe6f45f8af05f0ff15f59fffffff8df8cf15f1bf8df88f4df5cf05",
  "f0ffadfc8fffffff37f3bf6ffaaf45fcafadff8f05f08ff5f29f95f09f4fff9f95f08f5ff39fcfffcf15f4",
  "9f67faafc7f82f55f55f15f11fffffff05f04f15f11f05f60f0df12f05f8ff25f40g13/4ff08f47f42ffff",
  "fff1df80f9dfaff85f1ff0ffa0f95f11f35f35ffdffcf17f40fffffff45f93f15f91f15fd3fffffffc5fd4",
  "f9df91g13/05f9ff25fd0ffffffff7ff3f4ff90f45fd2fadf9cf05f90f37fb3ff5f99f0ff90ff7f90f1dfb",
  "5fcfff4f35ff0f3ffb3f45ff6fffffff15g10/05ff4fbdffdf05ff4f0fff5f05ffffa5ff4fffffff37ff7f",
  "4fff4f45ff6fedffcf45ff4f15ff5fffffff1fff6fa5ffff77ff7fe7ff6f17ff4fb7ff7fcff8affff89f9f",
  "f99g13/9ff99f9ff88faffbafffffffaffc8fffffffbffbbfcff88fcffcaffff98f8ff88f9ffa9faffaaf8",
  "fff8faff88f9ffb9g10/ccfafffaf6df92f0df85f9ffd9fffffff1df15f1df11f1df00fadf98f0df0ff2df",
  "42fffffff3ff33f7ff33f4df42fedfdcf8df00f1df21f8ff08f0fff0ffdf11f1df31g13/6ffe6"]

/-- Packed bitset 21 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask21 : Nat := sunMask% [
  "f45f82f05f01f15f11fffffff27ff6ff5f11f05f00f0df10f0ff0fff5f40fffffff37f33f4ff00f45f4ffa",
  "df98f05f00f15f21f85f09f0ff81f8df8ff1ff31fffffff3ff62f27fa2f45f83f05f01f1ff11fffffff27f",
  "27ff5f11f05f01f0df11f05f0fff5f41fffffff37f33fcff89f67f63faff99fcdfcdfffffff85f09f0ff81",
  "f85f01f15f31ff5ff5f15ff1f27fa3ffffaafcdfcdf9df99fffffff8df8cfffffff8df88fcdfdcf8df8ffa",
  "ffeafffffffbffbbfcff88fcdfcbfadf98f8df88f9dfa9f8df88faffaaf8df88f9dfb9fcdffcf9dfc9ffff",
  "ffff5f8fffffffff5f11ffffffff5f44ffff11ff7f22ffdf10ffff0fff5f40ffffffff7f33ffff11ff5f42",
  "ffdfdcff5f00ff5f21ff5f08ffff88ff5f00ff5f31ff5ff4ff5f40ff7fafff5f93fd5fd5ff5f91fffffffb",
  "7fb7f95f91f95f91fbffb3f95f9ffb5ff1fffffffb7fb3ffff91ff5fd3fbdf99fffffff95fb1f95f99fbff",
  "f3f95f91f95fb1fd5ff5f95fd1fffffff5ff8ff3ff27f1ff15fffffff9ff8cf1ff15f1ff15f5ff54f1ff0f",
  "f3fff4fffffff3ff37f5ff44f5ff46ffff9df1ff15f1ff25f9ff0cf1ff84ffff5ff1ff35fffffff1ff44ff",
  "fff6ff5f83f05f01f15f11fffffff45f45f15f11f05f01f0df11ff5f0ff25f41fffffff37f33f4ff01f4ff",
  "43fadf99f0ff01f15f21f85f09f0ff81f85f01f15f31ff5ff5fffffffefffff5dfdff6ff6ff5dg10/4df4f",
  "f5ff5ff4df4ff4df5ff4df4ff6df4ffffffff7ff7ff4ff4ff4df4ffedfdff4df4ff5df6fffdf4ff4ffcfff",
  "dfcff5df7g14/6fffffcdf8af8fff9f9df99fffffff8df8cf9df99f8df88f8df98f8dffffadfcg20/cdfca",
  "fadff8f8df88f9dfb9f8df88f8ff89ffffaaf9dfb9ffdffff9dfdffaffaag145/4ffcff0df0ff3ff33ffff",
  "fff0df04f1ff11f0df01f4df54f8df8ff3df51fffffff3ff33f4ff00f4df42fedfddf0df00f1df21f8df08",
  "f0fff1fffffff1df3ffdfff5f5df44f2ffa2f45ff2f05ff1ff5g10/1fff5f37ff3f05ff0f8dff8f05ffff2",
  "5ff1g17/0f45ff2ffdff8f05ff0f37ff3f8fff8f0fff0fffffff9dffffc5ff4f15ff1f27ff2f45f8ff05f0",
  "ff9df9g14/15ffff05f0ff0ff1ff05fffff5f4ffffffff37f3ff4ff0ffcdfcffadf9ff05f0ff15f2ff95f1",
  "ff0ff8fff7f2ff15f3ffcfffff15f4ff27faff45f92f05f11f15f11fffffff05f14f15ff1ff5f10f2ff32f",
  "8df9ff35ff1g13/4ff54fcdfdafaffbaf05f10f15f31f8fff9f0ff90f85f1ff15f31fc5ff4fbfffafaffba",
  "fcdfcefffffff55fd5fffffff45fc4f55fd5f45fc4f4dfd4f45fcff65ff4fffffff77ff7f4fffff45fc6fe",
  "dfdff4ffc4f55fe5fc5fccf4ffc4fc5fc5f55ff5fcdffcf55fc4f6ffe6f67fa2f27ff3g13/27f26fffffff",
  "27ff2f2ff32fafffffeffeeg13/effaaf67f62faffbaf27f22f77f67fa7f2af2ffa3fa7f22fffffffe7ff6",
  "f37ff2f27fa2fffffff25f01f35f11ffffffff5f04f35f11fffffff2df10f25f0ff25f40fffffff37f33f6",
  "ff00f65f42fadf98f35f11f35f21faff08f2ff80fa5f00f37ff3fe5ff4ffdfc8f67feff4ffa2g19/4ff64f",
  "ffffff0ff20f8ffb8f0ff2ff2ff60g13/4ff20f4ff62g10/20fffffff8ff28f0ffa0f8fff0f1ff31fcfff4",
  "f1ff6ff2ffa2f45f82f05f81g13/05f84f15f91f05f80f0df90f15f9ff25fcfffffffff7ff3f4ff81f45fc",
  "2fadf98f05f80f9ffa9f85f88ffff80fa7ff2f1fff1fc5ff5f55fc4f27fa2ffffffff5f45f15f11fffffff",
  "15f15f15f11f05f00f0df10f0ff0g14/3ff33f4ff00f45ff2fadf98f05f01f15f21f85f08f0ff80f8df88f",
  "15f31fc5ff5f15f40f27fa2fffffff0ff21f1ff31g13/1ff31f0ff21fffffff0ff2ff2fff1g13/4ff21f4f",
  "f67fffffff1ff31f1ff21fcfffdf2ffa3f8ff2ffffffffefff7f1ff61f2ffa3f55fc2f55f41f55f51fffff",
  "ff55f44fffffff55f40f7ff72fffffff75f40fffffff77f73f5ff40f55f42ffdfd8f77f62fffffffdff4ff",
  "5ffc0ff7f62f55f71fd5ff5f55ff0f77ff2f45f82f05f01g13/05f0ff15f11f0ff00f0df10f05f0ff25f41",
  "fffffff37f33f4ff00fffffffadf98f05f00f15f21f85f08f4ffc4f85f0ff15f31fc5ff4f55f44f27faff6",
  "7fe6f67ff7f77f77fffffff77f7ff77f77f6ff6ff7ff7ff67f6ffeffeefffffff77f77f6ff66f67f66feff",
  "fef67f66f77f67fe7f6efffffffe7f66f77f77fe7ff6f77f66f67fe6f45f8af05f0ff15f19fffffff8df8c",
  "f15f19f8df88f4df5cf05f0ffadfc8fffffff37f3bf6ff2af45f4afadff8f05f08ff5f29f85f09f0fff9f8",
  "5f08f1ff39fcfffcf15f49f27faaf45f82f55f55f15f11fffffff05f04f15f11f05f00f0df10f05f0ff25f",
  "40g13/4ff00f45f42fffffff05f00f9dfaff85f0ff0ff80f95f11f15f31ffdffcf15f40fffffff45f92f05",
  "f91f15f91fffffff45fd4f15f91g13/05f9ff25fd0ffffffff7fb3f4ff90f45fd2fadf98f05f90f37fb3ff",
  "5f99f0ff90ff5f90f15fb1fcfff4f15ff0f3ffb3f45ff6fffffff15g10/05ff4f9dffdf05ff4f0fff5f05f",
  "fff25ff4fffffff37ff7f4fff4f45ff6fedffcf05ff4f15ff5fffffff0fff4f85ffff77ff7fe7ff6f15ff4",
  "f37ff7fcff8affff89f9ff99g13/9ff99f8ff88faffbafffffffaffc8fffffffbffbbfcff88fcffcaffff9",
  "8f8ff88f9ffa9faffaaf8fff8f8ff88f9ffb9g10/ccfafffaf4df82f0df01f9df99fffffff1df15f1df11f",
  "0df00f8df98f0df0ff2df40fffffff3ff33f7ff33f4df42fedfdcf0df00f1df21f8df08f0fff0ffdf11f1d",
  "f31g13/6ffe6"]

/-- Packed bitset 22 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask22 : Nat := sunMask% [
  "fffffff6ff73g13/6fff7g13/7fffff7ffffffff77g10/7fffff7ff6ff7ffffffafeg14/7ffffffffeffff",
  "f7fff7fffffff7fff2fefff2fcfffffaff8df9ffddfffffffag17/dffdffbffffffffcdg10/bffcffadfeg",
  "14/cffffffffaffbffffffff9g15/dfffffffbffbg149/ag11/dg12/dg16/9g11/66g16/75ffffdfffffdf",
  "ffffeeffff6fffff2g11/bffffff5g11/6ffffafffff9bffffdfffff99fffffffbg26/bffbfffdg10/bfff",
  "ffb9ffffdbfbff99g10/bdffffdffffffff9ffbff9fffbfdfffdf9fffdg10/9ff3ffe7f3ff95fffffffbff",
  "feg13/7fffff3ff4ffffff6g10/3ff7ff65fffffeffffbdffffddffffefffff2g14/7g15/4g151/dffdff7",
  "ff7ff7g29/dffdff5ffeffeg17/cffeff6ff7ffeffdfffffeg11/4g11/eff5g26/9ffffffffdg11/eg20/9",
  "ffdfffffeffeg20/eg26/8g11/bg14/dg299/efffef2fff3g13/3g23/7fffff7fff5g17/9f6fff6fffff8f",
  "efffefffff3g19/bg11/3fff1fefff6ffff9g11/bg29/1g11/6g17/3g11/dfffffeg11/dg35/ag30/6g16/",
  "7g12/7g17/7g22/7g24/7g17/eg13/dg29/5ffdff5ffdffefff4g13/cfffff6g11/dffceffffe7feffefff",
  "fffffcffeff5fff5fcfffcfffffcfeffeffefffafeg17/2fff6g13/3g11/eg21/bf6fffafbfffffefffeff",
  "fffffeg11/bfffeg11/6fbfff2fbfffbfffffff7ffe7g17/7g19/7ffeffefff7g19/efff7g16/e7ffffeff",
  "ffffffeffeff7fffffeg41/6g26/7ff7ff7g14/6fffff6g14/eg11/2ffffffffag17/3ffffffffeg11/a3g",
  "13/bfffeg13/bfffff3ffbff3ffeg17/a3fffffefbfffefffffeffffafffffeffffffffbfffef7fff3ffff",
  "fff7fff6fbffag152/6fff5f5fff1g31/7fffff6fff5g19/4g11/dfffdfffffffeg11/eg15/7fffff7g151",
  "/cffeg20/dg23/dff6ffffff5g10/7fffff7g14/dfffdfffffdfeff6ffffffffcffeffdfff5fefffffdfff",
  "ffeffeffffffeg19/7g20/7ff7fffffffffeg10/7ff6ff67fffffffefffeg10/7fffff7ffffffffefffeff",
  "fff7fefff6g11/efffffbf7fffffbfffbfffffff9g23/3fffffbg17/7fffbfffffffbfff9fdfffdfffff9f",
  "bg15/df5fffffffffdf3fffbg151/cff9ffbffbffdffdg32/dfffffbg17/cfffffcffdffeffdfffffdffff",
  "fbfffff9g11/bffffffffcfffffbfffffbfffffcg11/9g29/1fffff1fffffag17/4fff7fcfffefefffefff",
  "ffcfffffdg13/afffff7fff7fefff6f1fff4fbfff7g13/dffb9g25/bffbffffffffeffecg16/a9fdfffbff",
  "ffb9fcfffcffffabfaffag11/acfdfffdg11/dfafffag10/85ffffdg12/dg16/dfffffcg17/3g11/77ffff",
  "ddg10/adffffag12/dfffff5g18/"]

/-- Packed bitset 23 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask23 : Nat := sunMask% [
  "g145/cffffffff8ffffffdfffffffag17/dg14/edg10/bffcffedg16/effffffffag11/9g15/dfffffffbf",
  "fbg161/dg12/dg46/75g10/dfffffeeffffefffffeg42/bffffdfffff99fffffffbg26/bffbfffdg10/bff",
  "ffff9fffffffbff99g10/bdffffdffffffff9fffffbfffffdfffdf9g20/eff3fff7fffffffbfffeg13/7ff",
  "fffbffcffffff6g16/e7g10/bdfffffdg10/bg14/7g15/dg151/dffffffff7ff7g29/dg11/eg17/eg11/ef",
  "fdg17/dg14/7g455/efffffffff3g13/3g23/7fffffffff5g17/9g13/efffefffff3g19/bg11/bfffffeff",
  "f6g16/bg89/dg35/ag30/6g29/7g17/7g22/7g42/eg149/bg19/3fff7g13/bg33/bfffffffbg53/bfffbg1",
  "0/eg41/eg47/efffffeg11/eg50/6g29/7ff7g14/eg20/eg11/affffffffag26/eg11/ag32/bg32/efffff",
  "fffbg14/eg20/7g17/bffag156/df5fff1g31/7fffffefff7g31/dfffdfffffffeg11/eg15/7g157/cg23/",
  "dg26/6ffffff5g10/7g20/dfffdfffffdfeffeffffffffcffeffffffffeg11/effeg26/7g23/7fffffffff",
  "eg10/7ffeff67fffffffefffeg10/7g14/efffefffffffefff6g17/bg11/bg71/bg47/bg163/dffdg32/df",
  "ffffbg17/cg11/effdg11/bfffff9g20/cfffffbfffffbg17/9g29/dfffffdfffffag17/cg41/ag11/eg11",
  "/bg17/dfffdg25/bg11/efffcg17/9g11/9fcfffcfffffbg17/cg17/dfafffag10/cfffffdg35/eg35/ddg",
  "10/efffffeg12/dg24/"]

/-- Packed bitset 24 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask24 : Nat := sunMask% [
  "g11/bg17/7g28/77g10/7fffff7g12/ag16/7g18/7g11/3fffff6g10/affffffdfffffffbg17/dg14/edg1",
  "0/bffdffedg37/bg23/bffbg161/dg29/bg11/6g17/7fffffdg17/6fffff2g35/ag152/bffeffbffb7ffff",
  "fffbfffeg22/cg17/bfffffeg11/bdg47/5g340/bg11/eg47/9g26/dg305/bfffbg13/bg33/dg23/eg17/7",
  "g19/bg11/bfff1fffff6g16/bg29/3g41/dg17/dg35/ag30/6g29/7g17/7g47/7g167/eg19/bfffeg13/bg",
  "39/afbg29/bfffeg19/bg14/eg18/7g22/effffff7g40/efffffeg89/7fffff7g47/2g35/eg11/abg13/bf",
  "ffeg13/bg11/bg20/a3g22/afffffeg30/7fbffag156/dfdfff1g61/dg257/dff6ffffff5g10/7fffff7g2",
  "9/6g14/dfff5fffffffdffffffffeffffffeg40/7g12/eg10/7fffff67g11/eg10/7fffff7g12/efffff7g",
  "17/eg13/bg41/bg21/bfffffffbfff9g11/bfbg17/dg173/bffbffdffdg38/bg17/dg14/dg17/bg20/dfff",
  "ffbfffffbg17/9g29/9fffffdfffffbg17/dfff7fdfffefffffeg25/bfffffffff7fffffff9fff5fbfff7g",
  "154/8dg40/cg17/3g18/dg10/afffffag12/dfffff5g18/"]

/-- Packed bitset 25 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask25 : Nat := sunMask% [
  "g154/adf9fffdfffffffbg17/dfffffbffffffffedg10/bffdffedg16/effffffffbffbffffffff9g23/bf",
  "fbg149/ag11/dg29/bg29/7g17/efffff6fffff2g35/ag149/9fffffeff3g11/bfffeg13/7fffffbffcg23",
  "/6ffffffeffffbdffffddffffeg36/dg163/7g35/7ffeg53/eg494/3g23/7fffff7g65/bg38/bg29/3g29/",
  "bg17/eg11/dg35/ag30/eg70/7g192/eg19/3fffeg53/efbfffffffffeg19/bfffeg19/bfffbg10/eg38/7",
  "ffeg47/efffffeg11/eg50/7g29/7g17/7g32/2g35/eg11/abg13/bfffeg13/bg32/abfffffefbfffeffff",
  "feffffeg38/bffag156/df5fff9g31/7fffff7g23/dg11/dfffdg193/dffeg20/dg23/dff6ffffffdg10/7",
  "fffff7g14/dfffdfffffdffffeg18/dfffffffdffffffffeg26/7g20/7ff7fffffffffeg10/7g18/eg10/7",
  "fffff7g12/eg11/eg11/eg13/bfffbg31/3fffffbg17/7fffbfffffffbfff9fdfffdfffff9fbg29/bfffbg",
  "163/dffdg32/dfffffbg17/dg14/dg11/bfffffbg20/dfffffbfffffbg17/bg29/bfffffbfffffbg39/dff",
  "fffdg13/bg21/dfbg158/cdffffdg35/cg35/ddg10/edffffag12/dfffffdg18/"]

/-- Packed bitset 26 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask26 : Nat := sunMask% [
  "g10/7g18/7g28/77g10/7fffff7fffff7ffffffeg16/7g30/6fffff6g10/8ffffffdg25/dffdg11/edg10/",
  "bffdffedg37/dg26/bg161/dg12/dg16/bg11/66g16/75ffffdfffffdg11/efffff6g30/6g16/dfffff99g",
  "34/bffffffdg10/bffffff9ffffdfffff99g10/bdffffdg26/dg20/efffffb7g11/eg22/cg17/bfffffe7g",
  "10/bdg47/4g307/dg32/9g11/eg74/dg309/bg47/5g23/eg17/3g35/1fffff6g16/bg29/1g59/dg35/ag30",
  "/6g16/7g12/7g17/7g65/eg221/bfffffbg53/3g16/eg41/eg47/efffffeg95/7g47/6g35/eg11/ag47/eg",
  "17/ag23/ag41/ag156/dfdfff1g41/7g19/dg209/dg50/6ffffff5g10/7fffff7g24/dffff6g14/dg11/dg",
  "56/7g12/eg10/7fffff67g11/eg10/7fffff7g12/eg101/bg11/bg11/bg196/bg146/dg29/dfffffdg23/d",
  "fff7fdg53/dfff5fffff7g13/dg44/eeg16/abg10/bbg10/efffffeg12/efdg21/eg10/8fffffdg35/eg17",
  "/3g11/77ffffddg10/adffffeg12/dg24/"]

/-- Packed bitset 27 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask27 : Nat := sunMask% [
  "g145/cfffbffffabf9ffd9fffffffag17/dfffdf9ffafffffc9g10/bbfcffe9feffeffaff9ffdffcffffff",
  "ff8fff9fffffff9ffd9fbffbbg13/bffbbfffffafffffdg13/9fffefffffffefffcfffffcf9fffffafffag",
  "11/bfcfff8fefffffafffff9fffdfbfff9f8fff8fffffff8fff8fbfff9fdfffff9g14/8g11/dg12/dffff5",
  "dffffefffff38g22/3fffff79fffffeffffdfffffeaffff69ffffa8ffffddg11/9g11/bffffafffff9bfff",
  "fdfffff99fffffffbfffffdfffdffffddg10/bffbfff9g10/bbfffff9ffffdffbff99fffffffbffbff9ff9",
  "9fffffff9ffd9fbffbbfdfffff9fff9fffffffdff8fffff2ff1ffdffffffffbfffef5ffdff7ff5ff7fffff",
  "9ff8ffffffeg13/5ff6cffffceffff9df1ffddffff2fffffaefffffdffff5ff7fffdfffffff9fffdg151/d",
  "ffdfffff7ff7g26/4ffdfffffdffeffeg14/7ffeffeff6ff6ffeffdff5ffcff7ffffffffcff5ffdfffffff",
  "f7ff7g14/6g302/2ff3ffbbfffffff7fffff7g14/7effffaff3ff7g11/3bffff7af6ffeffefffff2ffeaff",
  "ff2bfaffeaf7g32/aafcg23/3fffff7g11/dfffff1fffff2g23/5g11/0fffff3fffff8fffff7g11/bg11/9",
  "fffff6fffffcg11/9ff9g20/effcff9ff3g26/cffeffcffcffafffff9ffdff9fffff9ffdfffffdg11/bffc",
  "g11/affbg47/7g53/7g17/7fffff7g20/cffcffffffffdg17/5ffdff7fffff5fffcf5ffcff6fffcg13/4ff",
  "fff4ffcffeffdff5ffcef7ffefffffeef5ffddfcffcffffffffcfffefdfffdfffffffeffaag19/2fffeg13",
  "/bff3afffffffeffeeg16/eaf6ff6efaffbaf6ffeaffff6ffeffaafffffffaff6afffffffeg11/3ffaag10",
  "/99fbff99g11/dffffddfffffffbffbbf3ff0ff2ff59g13/6ff6ffeffcffaffd9f3ffd9f3ffa9fbffa9f7f",
  "ffdfaff6ffffffffeg11/6g149/dff9affff89g13/7fffcfdffddffffdcf9fffff5ffdg20/4ffeff4fffef",
  "affd8f0fff8fbffedfbffaaffffddfffffff7fff9fcfffffdfffdf2ffaag10/4dfffffdfffffff7fffdf5f",
  "f5ff6ff6cf5ff7df5ff4g17/7g12/effffdcf6ffeffdg11/5ffddfcffccfffffffcg15/eg11/9f5fff9g13",
  "/dfffdf7fffdfffffff7fffff6fff9g19/4g11/5fff9f5fffdfcfffff7fffffdg38/6g29/4efffffeg10/c",
  "g11/7fffff6effff4effffdeffffeeg10/dfffffdfffff6eg23/efcff8bffff29g13/8fffff5ffddf6ff6c",
  "fffffff3ff2ff7ff59g10/3bf4fffefffffffeff9af1ffd9f9ffa9f8ffccf7ffddf8ffcff3ff3dfefffeff",
  "fffff2ffag26/7fffff7ff7g11/7ff7fffffffffeg10/7ff7ff6eg11/ef7ffeef7ff7fffffeg11/6eg11/e",
  "fffffff7ffeefffffbg11/bg29/eg11/ag11/bfffffafffffefffffafffffag11/bg11/efffffbfffffeff",
  "fffbfffffaffffbbffff5df1ff9dg13/dff5dfefffef1ff3fffffaff2ff49g16/68f7ff6efffffff1ffc8f",
  "9ffaff8ff9ff5fffdfffffff7ff3dfffffef9g23/dffdffffffffcfffffdffdg14/dfffffag17/cfffffcf",
  "fdffeffdff8ffffffffbfffff9ffdffdfffffdffffffffcfffffbfffffbfffffeg23/eg11/7fffff7fffff",
  "7fffffeg17/6fffffefffffefffff6g17/7fffffefffff7fffffeg17/cfffafffffffdfffdg13/dfffdfff",
  "ffffbfffafffffffefffag11/bfefff8fcfffffffffcf8fff8fdfff9fffffffdfffdfbfff8fbfff9g11/df",
  "afffaffff9fffffcdfbffddg11/df7ff5df7ff6dfffffdf7ff0ff2g17/7ff7ff7ff7ffeffddfaffcfffffe",
  "dfaffeff7fffdffff7df3ff3dg13/6ffef"]

/-- Packed bitset 28 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask28 : Nat := sunMask% [
  "g154/bfffffdg35/bg65/dfffffbg17/bg60/bg59/bg28/bg42/bg22/bffffffbg17/bg202/3g20/7fffff",
  "fffdffffffffbg68/dff7g170/dffffffff7g95/7g11/7ff7g14/7g305/3g11/7g51/bg13/bfffbg13/7g5",
  "9/7fffff7g17/3fffffbg35/bg11/bg17/bg11/bg134/bg137/7g29/dg26/7ffdg14/7ffdg65/dg182/bff",
  "bbg31/bffbffffffbg35/bg19/bg182/9g23/dfffffdffffffff7ffdg38/bfffffbg41/3ffbg11/5g14/7f",
  "ffff7ff5g35/7g38/7g45/bf7fffbg41/bg49/7g44/7g29/dg17/dg11/7g77/bbffff3g38/bffbfffff7bg",
  "10/7g26/bg17/bg26/bg26/7g44/7g47/7g20/7fffffffffbg11/bg41/bg35/bg41/bg11/bfffffffbg41/",
  "bfffbg35/bfbg11/7g11/7g11/bg375/bg41/bg19/bfffbffffbg29/7g17/bg65/7g25/"]

/-- Packed bitset 29 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask29 : Nat := sunMask% [
  "g145/dffffffffaff9ffddfffffffbg17/dfffffbffffffffcdg10/bffdffedffffeffffffffdffcffffff",
  "ffbfffdfffffff9ffddg19/bffbg149/8g11/dg29/bg29/7g17/efffff6fffffag35/ag149/9fffffeff3g",
  "11/bfffeg13/7fffffbffcffffffeg16/effffffeg10/ddffffafffffaeg29/dg163/7g29/dfffffdffeg2",
  "9/effffffffdffcg11/cg494/3g23/5fffffbg23/dg65/dg11/9ff9g29/3g29/effdffcffffffffdffdfff",
  "fffffbffdg20/dg11/bffbg47/7g53/7g44/dffcffffffffdg29/7fffff5ffdffffffcg22/effffffffdff",
  "dg11/effffffffdffcg12/efdfffdg11/ag19/3fffeg29/eg23/eg11/eg11/efffffffbfffeg19/bfffbg4",
  "9/7ffeg29/eg17/efffffeg11/eg179/eg38/7g23/7ffeg23/efffffeg35/eg156/df5fff9g31/7fffffff",
  "ffdg19/dg11/dfffdg193/dffdfffff7g41/6fffffddg10/7g20/dffddffffedffffcdg17/dg16/eg26/7g",
  "20/7ff7fffffffffeg10/7g29/7g18/eg11/eg17/bg11/bg59/bg59/bfffffbg199/bg44/bg32/bfffffbg",
  "191/bg15/eg17/9fdg11/dfffcfffff9g17/cfffff9g11/dfffffag10/cdffffdg12/dg22/cg41/efffffe",
  "dffffeg12/dfffffdg16/ef"]

/-- Packed bitset 30 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask30 : Nat := sunMask% [
  "g154/bfffffdg53/bg71/bffffffbg43/dfffffffffbg31/dg11/dg15/bfffffffdfffffdg14/bg29/7g11",
  "/3bg22/7ffffffbg28/bg35/bg146/dffbfffff3g29/dff7fffff9g23/dg17/5g14/bg11/dff7g11/9g164",
  "/7ff7g26/5ffdfffffdg41/5g14/dg14/7ff7g317/7fffffbbfffffff7g20/7fffffbg17/3bfffffbg13/7",
  "g77/7fffff7g17/5g29/dg23/dg17/bg23/dg41/9ff3g32/dffdffffffffdfffff9fffff9ffdg17/bffdg1",
  "1/bffbg47/7g77/7g23/dffffffffdg17/dffdffffffff5fffff5ffdg26/dffdffffffff5fffff7g20/dg1",
  "4/dg203/7g41/7g197/dffdfffffdg14/7fffffdffdfffffdffdfffff7g23/dfffffdg74/5g14/7fffff5f",
  "f5ff7ff7ff5ff7ff5ff5g17/7g26/dg59/7fffbg31/7g29/dg11/5fffff5fffffdg50/7g29/dg17/dg11/7",
  "g11/dg71/7g29/7g29/7g98/7g20/7g23/7g20/7fffff7g51/bg11/bg41/bg77/bfffffbfffffbfffffff5",
  "g29/bg15/bg31/5fffff9fffffdg29/9g143/bfffffbg153/bfffffffdg17/dg11/bfffbg23/bfffffbfdg",
  "11/dfffffdg21/bg23/bffffdfffffdfffffdg17/5fffff7g11/dg91/"]

/-- Packed bitset 31 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask31 : Nat := sunMask% [
  "g145/effffffffaffbffd9fffffffeg21/dffffaffffffdg10/bffeffe9g16/effffffffafff9fffffffbf",
  "fdg20/bffbbg29/eg17/dg11/eg17/9g23/9g17/dg28/8g11/dg12/dffff7g35/7fffff7dg10/dfffffeef",
  "fffeffffffeg41/bffffdg41/bffbfffdg10/bffffff9fffffffbff99g10/bffffffdfffffffbffdffbg11",
  "/bg14/afffffeg18/eg13/7fffffbffcffffffeg16/edg10/bdfffffdffffag20/7g15/dg154/dfffff7ff",
  "7g38/effeg17/effeffffffffeffdfffffeg26/7g455/eg23/7fffff7g17/7fffff3g35/eg11/eg17/bg11",
  "/bfffffeg248/7g44/effcg38/7fffcf7ffdffefffcg13/eg20/eeffffeg17/dg12/efffffdg448/ag32/b",
  "g32/effffffffbg14/eg20/7g17/bffag156/df7fff9g31/7fffffefffdg35/dfffffffeg185/effcg47/6",
  "fffffddg10/7ffeg14/dffffffdfffffdfefffcfffffffeg11/efffefffffffeffeg26/7g33/eg10/7ffff",
  "f7g12/effffeeffff7g18/eg11/eg400/bg44/eg41/7fffff7fffffeg17/eg41/eg11/eg33/dg25/bfffef",
  "ffffffeg21/bg11/cfefffcfffffbg17/cg17/dfafffag52/eg23/7g17/efffffeg41/ef"]

/-- Packed bitset 32 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask32 : Nat := sunMask% [
  "ffffffff7f77g13/efff7ff7f7ffffffffeg14/66ffffffff7f7fffff7ffefffffefffefeffefffffefff7",
  "g31/eefe7fe6ffffffffdf9fffffd9fffffffeg17/cdffdfeffafffffedg13/cffedfefffbffffffffdfef",
  "fffffffcfffffeffabfdg26/bbg10/dfffffddffffffffdffcg14/dffcffdfffffffeeg16/e9g20/dff9g1",
  "0/eeg14/dfffffdfcg23/ddg11/cg22/8fffff46g10/7fffff55fffffeffffdfffffaeff7fafff7fcfffff",
  "dg15/7ffffffffeg16/dfffff99g16/bbg14/dfbffffffdg10/bffffff9ffdfffffff99g10/bdfdfffffff",
  "ffbg13/dfffffdffdg24/7fffffffdfffcg22/8ffffff6g10/bffdffc7fffff6ffffbdfdffbdfffffffdff",
  "fffffffeg22/ccg11/bff7ff3ff7ff3g11/7ff7ff3g32/7g26/bfffffbff7ffffffff3g14/7g25/7g32/cd",
  "ffffedffffeff5g14/cffdffefffffedfdg11/7fffffdffeffdg36/bfffffbg13/eg23/eg29/efffffefff",
  "ffffffbffffbbg11/bg29/bg289/effffff5g23/7ff3fffffffefffcfe5ffffffff5g17/dff7ffaffdffff",
  "efffaff7ff3g11/8g13/effffffdffdfe7ff6g16/dg69/dg11/5fffffffdfffffdg21/dfdfff7g13/ddff7",
  "g11/7ff4ff7g26/5g17/5fffffeg17/dg11/6g29/eg155/bg14/7ff7g46/bbff7ffbffffbfffffbbff7f7f",
  "ff7fffffffbg15/7g11/7fbg17/9bg11/cfffffbg11/effff8fffffdcg16/89ffffffffdfd9ffdfb9ffdfe",
  "g12/ag14/dfffffdfecg31/eg17/efffcg10/75g16/b9feg14/a9g10/effeffb8fefffcg22/ag59/eg17/a",
  "g11/bg11/ag11/bg15/7g13/afffffffffdf7fff7g10/d5fffff7g10/cg29/effefff5fffffdffffcdffff",
  "f7f7g11/affcg11/efffffddfeffe7g14/5fdfff1g16/33g13/effaffefff7g19/cfff7fffffffdfff9fff",
  "ffffcfffffeffa3fcg20/edg155/bg19/d5fffff7ff7g11/effff2ffffff5g10/7ffdff3fffffffffdfbff",
  "dffb9ffffb9fd7feffdffe4fdg24/7g35/7f77g16/6fffffeeg10/7g14/efffefefffeff7f67g13/efffef",
  "ffffffeffffffffeeff7g11/7fffff7g35/7g17/7g71/7g157/bg23/bg14/eg23/efffffefffffeffbffef",
  "fbfffffbffffffffeg47/d7g28/cfffffcfffffeg12/7ffffcfffffcdg11/dfffffdg10/dfffffeg11/e7f",
  "fffdffffff7g14/dfdfffdg17/bfffffffefffefffffffeg17/efffbg11/9fefffafffffffefffffefff8f",
  "ffffcg17/dfefffafffffbffdfdffdffd9g25/edffdfcdf2ffeff6g11/3g12/bfedfddffffebffdfe9ffff",
  "cffcfff9fffffdg24/"]

/-- Packed bitset 33 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask33 : Nat := sunMask% [
  "ffffffff7f77g31/eg14/77ffffffff7f7fffff7ffefffffefffeg14/7g32/efefff6g10/9fffffddg25/c",
  "fffffeffbfffffedg13/cffedfeg23/eg11/dg26/bg161/ddg40/eg17/55g10/dfffffffff7fefff7feg21",
  "/7ffffffffeg16/dfffff99g17/bg14/dfbffffffdg10/bffffff9ffdg19/bdg31/dg27/7g34/dffffff7g",
  "10/bfffffc7g10/bdg47/cg11/bff7ff3ff7ff3g14/7ff3g32/7g59/7g25/7g32/cdffffedffffeg17/cff",
  "dffefffffeffdg17/dg86/eg29/eg353/eg33/bg13/e5ffffffff5g20/7ffag14/7ff3g32/dffffefff6g9",
  "8/5fffffffdg27/dg35/7fffff7g26/7g17/7g65/eg227/bg14/7fffff7g23/7g31/bbg17/bg16/9fffffd",
  "cg16/99g10/d9ffffffffdfeg27/dg58/eg32/bffeg26/effffffffeg26/eg59/eg17/ag23/ag236/effff",
  "fefff7g19/cg35/eg197/d5fffff7ff7g16/7ffffff5g13/dff7g24/dff7feffffffffdg87/eg10/7g14/e",
  "g12/7f7g14/efffefffffffeg24/7fffff7g35/7g247/bg38/eg23/efffffefffffeffbg68/d7g28/dffff",
  "fcfffffeg12/7ffffcfffffcdg34/eg11/e7ffffdg23/dg21/bfffffffeg11/eg17/efffbg11/bg49/efff",
  "eg10/dffdffdg26/efffffcfffffeg14/3g14/effdg11/efffffcg12/dg24/"]

/-- Packed bitset 34 in the quad geo8r03neg x certificate. -/
noncomputable def certificateQuadGeo8R03NegXMask34 : Nat := sunMask% [
  "g154/9ffffffbfffffffeg17/effffffffbg20/eg29/efffffeffbbg28/bbg17/dg11/cg17/cg11/eg17/9",
  "g23/9g71/cg40/7fffff55g10/dfffffbeffffbg11/dg41/dg24/bg16/bffffffdg10/bffffff9g10/99g1",
  "0/bdg11/bg59/cg22/dffffff6g10/bfffffd7g10/bdffffbdg17/eg23/dg160/7g32/eg11/eg17/effdff",
  "ffffffeffdg11/7g11/dg464/eg33/3g23/5g17/dg13/efffafffff3g11/8g29/6g112/dg60/6g29/7g53/",
  "7g29/eg304/bbg17/bg11/effff9fffffdcg16/99g11/9ffffb9g17/ag23/dg31/eg17/eg14/7g17/bg17/",
  "bg14/effbffeg104/bg23/bg11/bg29/bg156/dfffff9g37/eg39/9g19/eg21/dg185/7g16/7ffffff5g35",
  "/dfffffdg11/dg65/7g23/eg10/7g14/efffeg10/7g14/efffefffffffeg392/bfffffbfffffbg86/eg11/",
  "eg17/eg41/eg11/eg33/dg17/bfffffffefffefffffffeg17/efffbg11/dfefffag13/efff8fffffcg17/d",
  "fffffag144/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R03NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R03NegXMask1
private noncomputable def m2 : Nat := (sunMask% ["g4320/"])
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := (sunMask% ["g4320/"])
private noncomputable def m5 : Nat := (sunMask% ["g4320/"])
private noncomputable def m6 : Nat := certificateQuadGeo8R03NegXMask2
private noncomputable def m6c0 : Nat := certificateQuadGeo8R03NegXMask3
private noncomputable def m6c450 : Nat := certificateQuadGeo8R03NegXMask4
private noncomputable def m7 : Nat := certificateQuadGeo8R03NegXMask5
private noncomputable def m8 : Nat := (sunMask% ["g4320/"])
private noncomputable def m9 : Nat := certificateQuadGeo8R03NegXMask6
private noncomputable def m10 : Nat := (sunMask% ["g4320/"])
private noncomputable def m11 : Nat := certificateQuadGeo8R03NegXMask7
private noncomputable def m12 : Nat := certificateQuadGeo8R03NegXMask8
private noncomputable def m13 : Nat := certificateQuadGeo8R03NegXMask9
private noncomputable def m14 : Nat := certificateQuadGeo8R03NegXMask10
private noncomputable def m15 : Nat := certificateQuadGeo8R03NegXMask11
private noncomputable def m16 : Nat := certificateQuadGeo8R03NegXMask12
private noncomputable def m17 : Nat := certificateQuadGeo8R03NegXMask13
private noncomputable def m18 : Nat := (sunMask% ["g4320/"])
private noncomputable def m19 : Nat := certificateQuadGeo8R03NegXMask14
private noncomputable def m20 : Nat := (sunMask% ["g4320/"])
private noncomputable def m21 : Nat := (sunMask% ["g4320/"])
private noncomputable def m22 : Nat := certificateQuadGeo8R03NegXMask15
private noncomputable def m23 : Nat := certificateQuadGeo8R03NegXMask16
private noncomputable def m24 : Nat := certificateQuadGeo8R03NegXMask17
private noncomputable def m25 : Nat := certificateQuadGeo8R03NegXMask18
private noncomputable def m26 : Nat := certificateQuadGeo8R03NegXMask19
private noncomputable def m27 : Nat := (sunMask% ["g4320/"])
private noncomputable def m28 : Nat := certificateQuadGeo8R03NegXMask20
private noncomputable def m28c0 : Nat := certificateQuadGeo8R03NegXMask21
private noncomputable def m29 : Nat := (sunMask% ["g4320/"])
private noncomputable def m30 : Nat := certificateQuadGeo8R03NegXMask22
private noncomputable def m31 : Nat := certificateQuadGeo8R03NegXMask23
private noncomputable def m32 : Nat := certificateQuadGeo8R03NegXMask24
private noncomputable def m33 : Nat := certificateQuadGeo8R03NegXMask25
private noncomputable def m34 : Nat := certificateQuadGeo8R03NegXMask26
private noncomputable def m35 : Nat := certificateQuadGeo8R03NegXMask27
private noncomputable def m36 : Nat := certificateQuadGeo8R03NegXMask28
private noncomputable def m37 : Nat := certificateQuadGeo8R03NegXMask29
private noncomputable def m38 : Nat := certificateQuadGeo8R03NegXMask30
private noncomputable def m39 : Nat := certificateQuadGeo8R03NegXMask31
private noncomputable def m40 : Nat := certificateQuadGeo8R03NegXMask32
private noncomputable def m41 : Nat := (sunMask% ["g4320/"])
private noncomputable def m42 : Nat := certificateQuadGeo8R03NegXMask33
private noncomputable def m43 : Nat := certificateQuadGeo8R03NegXMask34
private noncomputable def m44 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49210, 93903, 315675, 127258, 260642, 269858, 43588, 42562, 78933, 327, 161794, 10173, 260709,
    69703, 314909, 239538, 27260, 303683, 100674, 199193, 45210, 10384, 103075, 94206, 26928,
    103105, 26975, 128534, 49266, 10478, 34598, 34778, 293643, 193348, 38875, 68228, 107815,
    26719, 27291, 27781, 10441, 66946, 163345, 70126, 53547, 94495, 10672, 10751, 293817, 279261,
    10812, 160751, 104472, 103269, 235288, 43800, 286020, 403190, 112221, 53521, 279858, 771,
    53457, 211467, 45274, 79575, 299147, 196037, 11793, 107078, 46023, 139951, 111825, 95294,
    27596, 161424, 378799, 319340, 272376, 79739, 11237, 279887, 299047, 70361, 150448, 125174,
    39473, 268066, 211451, 157961, 79470, 11426, 271383, 158126, 104759, 105249, 39872, 163789,
    205859, 35892, 53784, 300281, 29289, 101093, 12176, 11676, 70584, 260840, 38126, 70750, 30701,
    35875, 242859, 1580, 30707, 49647, 300561, 206230, 222188, 266594, 53917, 28494, 35039, 35868,
    70903, 1363, 112525, 158081, 28681, 112549, 205710, 29250, 266577, 136613, 196084, 63702,
    364373, 211819, 199846, 2777, 187752, 50492, 72992, 166997, 13145, 210989, 269896, 124514,
    39931, 196059, 45314, 185898, 108396, 81214, 270014, 82878, 177276, 81299, 16393, 95770,
    185858, 311499, 109696, 82947, 82077, 13033, 180018, 201134, 351858, 50531, 14931, 82327,
    312891, 329625, 151488, 272645, 247680, 108944, 130472, 267051, 223637, 316690, 65351, 164465,
    259198, 140359, 304303, 142801, 12263, 312955, 151275, 229304, 54257, 104846, 354738, 81294,
    186368, 13802, 13839, 221139, 113037, 294214, 311539, 96368, 402523, 350417, 270896, 71828,
    161876, 359979, 255640, 44844, 279304, 46362, 325272, 201684, 128831, 226816, 236607, 140240,
    96535, 48980, 301824, 209176, 31068, 67475, 29877, 211893, 250306, 360509, 131581, 228229,
    109785, 164520, 299531, 167437, 211948, 292490, 159235, 116894, 294571, 130740, 55796, 125267,
    83485, 124745, 236692, 46932, 97981, 109009, 56377, 278183, 255837, 109875, 220424, 17164,
    344160, 287464, 51085, 171208, 38463, 393438, 15787, 15865, 368903, 152859, 97012, 290237,
    51115, 31707, 211155, 181712, 144410, 304620, 250734, 200643, 304975, 244166, 271501, 252776,
    320638, 180353, 327249, 159023, 217782, 294462, 166322, 167287, 200268, 168500, 4062, 300619,
    292304, 303647, 233709, 48365, 50143, 158664, 160863, 212459, 40145, 104966, 280474, 131647,
    15041, 72328, 177081, 181650, 44714, 278097, 212264, 181374, 290917, 123736, 29971, 72399,
    153196, 212315, 244247, 138788, 301898, 97838, 53069, 176121, 128901, 218296, 273668, 65108,
    53097, 299547, 72458, 55837, 50804, 162219, 212018, 164576, 40990, 170367, 40998, 55082,
    50935, 164271, 181495, 46523, 48309, 194287, 162317, 218065, 67067, 286232, 403201, 304579,
    179591, 344073, 164679, 132339, 167263, 144264, 98221, 85210, 144315, 175845, 51094, 346077,
    403220, 97029, 132445, 372498, 132508, 209375, 261834, 164738, 111693, 186446, 14660, 200635,
    16088, 97128, 123900, 123908, 123453, 129507, 109071, 84116, 29196, 233833, 65766, 116586,
    218163, 18172, 47183, 367118, 30577, 74083, 228127, 179130, 3659, 72766, 84279, 165899,
    153632, 223532, 143743, 208989, 313069, 96521, 270106, 117459, 127837, 168440, 73194, 103762,
    131692, 195851, 127076, 187789, 278122, 244318, 341128, 346269, 127326, 189816, 40903, 170840,
    131964, 250451, 337600, 73712, 212584, 201339, 55226, 170968, 278028, 102201, 96935, 151901,
    250536, 166393, 221117, 3458, 152733, 179603, 190250, 149291, 131179, 370722, 187823, 326690,
    46627, 273601]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [149337, 186048, 31831, 270831, 62499, 250604, 74041, 97180, 35793, 131484, 105237, 143720,
    117950, 350911, 247231, 112882, 62080, 178418, 403243, 381941, 368957, 367589, 403261, 235045,
    371994, 355866, 128023, 312419, 332362, 403264, 75032, 119154, 196336, 88079, 393063, 318176,
    403292, 119187, 403305, 176274, 166868, 397960, 183058, 214424, 129549, 159787, 301047,
    397968, 37098, 287095, 287125, 167882, 88704, 362965, 7605, 234347, 7684, 234364, 252077,
    359410, 33005, 58621, 51410, 328046, 179719, 360015, 88938, 367783, 207394, 263983, 382068,
    321716, 341792, 257024, 119775, 33099, 119798, 203012, 387404, 214706, 173047, 403322, 293579,
    257149, 58866, 186138, 345369, 403341, 275559, 341884, 22224, 154834, 341897, 387444, 311006,
    59096, 403359, 33224, 283682, 394736, 403373, 183783, 403379, 203267, 317484, 8028, 397099,
    75846, 162625, 403398, 364320, 302803, 281200, 403414, 363214, 22578, 364791, 332815, 243251,
    403435, 403446, 378503, 377380, 227409, 89849, 392831, 377982, 403469, 363302, 155346, 382172,
    90065, 110928, 319812, 66709, 351285, 387884, 339788, 168879, 403483, 378359, 403490, 76535,
    240130, 128293, 403512, 297260, 281801, 59611, 276107, 173879, 114586, 297276, 174125, 345505,
    314189, 179997, 403527, 23674, 9161, 195093, 297324, 371007, 33537, 184441, 403548, 360126,
    221005, 403561, 23818, 234510, 168805, 339322, 403578, 367193, 358847, 91076, 276518, 178660,
    382289, 312573, 333112, 349708, 361865, 60254, 378006, 177226, 276595, 121229, 66023, 184688,
    260473, 60327, 382345, 264858, 396436, 197225, 165450, 156358, 403596, 387552, 386912, 403615,
    396655, 329061, 349779, 211367, 257689, 174598, 77166, 51793, 232481, 310062, 403623, 219572,
    403636, 121643, 350347, 403660, 339620, 44541, 307866, 91674, 384303, 403667, 100057, 386637,
    379993, 225656, 216340, 259350, 24644, 403690, 281958, 363463, 138933, 314424, 252267, 232654,
    77679, 297891, 299816, 234655, 111116, 403706, 280000, 280021, 160215, 377806, 307999, 403713,
    160234, 225870, 403740, 234684, 403749, 318924, 42253, 403770, 403776, 336895, 326844, 403794,
    388775, 403815, 285294, 216696, 308035, 125103, 371468, 403824, 403845, 78149, 398458, 314528,
    403870, 373710, 277150, 238824, 403876, 342784, 403894, 374490, 319926, 403918, 135212, 61101,
    363605, 345942, 377105, 403928, 403938, 37373, 33972, 403954, 403969, 141725, 385987, 277425,
    319086, 185463, 168269, 298358, 382860, 92989, 397382, 397419, 157249, 108227, 25893, 217081,
    363703, 239208, 329374, 217119, 217130, 175368, 42458, 61254, 298599, 334450, 226230, 403988,
    146937, 61316, 321867, 205064, 404011, 377233, 374541]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9941]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-4, 3, 3) (0, 1, 1) c2 =
  m2 := by decide +kernel
private theorem sp2 : fastSparse 24 30 m2 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9941]
private theorem eq3 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-4, 1, 1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9941]
private theorem eq4 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-4, 3, 1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [9941]
private theorem eq5 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-4, 1, 3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [69620, 63074, 195206, 93946, 26616, 34377, 110, 93956, 43582, 63098, 208481, 260660, 266347,
    160733, 314899, 42543, 10211, 10227, 26920, 68989, 103097, 161794, 104053, 69776, 108738,
    34663, 199367, 79099, 528, 388, 26877, 34770, 69884, 37629, 49266, 266456, 79051, 10478, 771,
    180205, 249565, 61694, 69003, 272280, 45917, 42688, 115618, 79370, 125194, 331053, 79276, 730,
    195228, 243557, 221963, 28459, 104277, 37810, 308875, 115433, 44736, 70843, 300281, 125762,
    123209, 158126, 79476, 373542, 100861, 279277, 300186, 37910, 94974, 79588, 42780, 681, 34838,
    312132, 11004, 64581, 1595, 39490, 266625, 1738, 243515, 43769, 129789, 125213, 319303, 11716,
    217594, 247962, 236339, 217643, 150653, 163085, 45406, 1345, 112331, 115733, 335514, 169530,
    281633, 1706, 11293, 112196, 150464, 150590, 280965, 150489, 11454, 377870, 261037, 61731,
    11300, 199644, 35434, 903, 94866, 176941, 284635, 52671, 95324, 39515, 28537, 48926, 101629,
    103237, 49456, 299145, 104232, 80066, 279841, 39487, 267648, 112525, 1298, 28365, 35854,
    35869, 53879, 267678, 111864, 375408, 28055, 268212, 129915, 150433, 185729, 54059, 123182,
    1557, 169592, 39871, 266487, 70430, 80404, 1777, 35888, 291512, 150629, 115817, 158369,
    261051, 107330, 38306, 112704, 163148, 138741, 64803, 189321, 236417, 288075, 376055, 54758,
    29424, 81035, 228326, 200073, 196583, 67346, 163091, 52940, 13756, 67090, 346252, 95568,
    68677, 82166, 71401, 4039, 4095, 67016, 113099, 139099, 71447, 256054, 152166, 208285, 72164,
    49990, 303960, 148985, 217751, 209007, 2440, 142904, 12743, 29481, 69419, 35325, 123296,
    354403, 180481, 294420, 221134, 12828, 109506, 81214, 71234, 81294, 67123, 81940, 68592,
    103642, 35545, 268261, 404022, 237068, 255703, 186675, 13033, 2849, 187682, 200245, 95817,
    222052, 81432, 261239, 236614, 240971, 136471, 269666, 13203, 13244, 150071, 65331, 140608,
    116770, 228108, 31023, 136589, 292465, 244022, 81567, 14283, 73161, 105365, 107435, 404035,
    97973, 102164, 73776, 261644, 41104, 31707, 378137, 294670, 123830, 239904, 35792, 84211,
    325684, 80921, 330343, 54794, 272568, 196505, 54231, 81097, 252780, 206317, 43011, 81245,
    217940, 112685, 151440, 164021, 161859, 185851, 112433, 294462, 169706, 101390, 29711, 116727,
    82292, 167333, 96521, 73070, 13345, 142987, 131618, 44873, 261585, 131647, 302331, 167427,
    294543, 159223, 143240, 131777, 356842, 340925, 170805, 293678, 239708, 170011, 301902,
    300467, 84635, 128700, 236685, 140737, 312701, 300341, 198710, 255416, 243917, 185999, 117733,
    270220, 31297, 30030, 190409, 105597, 229542, 310501, 159368, 117819, 143400, 312207, 5491,
    190176, 55869, 55165, 31459, 171194, 178331, 206715, 305042, 178377, 281625, 55356, 199928,
    201405, 309234, 319372, 209383, 236988, 181628, 110343, 48576, 338183, 84198, 126404, 270856,
    54740, 30632, 355351, 248252, 206223, 117331, 98388, 165899, 128984, 5283, 242836, 210966,
    114928, 143054, 2685, 2079, 29668, 343397, 221401, 96671, 95593, 109783, 84445, 111389,
    123708, 170242, 247191, 130625, 72300, 72326, 117543, 159204, 178270, 165861, 31201, 131756,
    290917, 83270, 143262, 84577, 31263, 126133, 301910, 56329, 96827, 282693, 112786, 198611,
    340667, 180985, 262376, 118056, 126206, 311178, 15274, 166336, 36501, 360519, 282207, 151756,
    344146, 48929, 170969, 369572, 378152, 96935, 279927, 105125, 268693, 189881, 143511, 286232,
    344267, 83767, 301999, 181110, 229822, 162358, 144275, 362013, 83939, 171050, 304947]
private theorem eq6c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1)
  c6c0 = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [140946, 140975, 31749, 397865, 30384, 137572, 158834, 73975, 109608, 218490, 141056, 201548,
    153631, 112905, 255671, 72210, 143159, 243817, 116858, 290905, 190087, 151690, 270159, 117671,
    180949, 125882, 3100, 3165, 41037, 140815, 126224, 4370, 253922, 4454, 30039, 73752, 194254,
    55892, 267134, 162024, 348696, 110260, 55288, 55322, 152910, 143610, 144410, 261866, 205819,
    67322, 84116, 45595, 85875, 147920, 126459, 177513, 86004, 171357, 32053, 390746, 86051,
    404054, 86087, 383189, 380093, 198393, 194417, 392706, 390812, 212995, 230183, 391631, 221236,
    404074, 18601, 105849, 404089, 255014, 191037, 393743, 118508, 404103, 47241, 274149, 248293,
    248082, 293323, 145088, 404126, 404131, 270458, 344399, 6024, 243376, 247308, 372612, 404153,
    310621, 86626, 201894, 209794, 256313, 404164, 404190, 242960, 6256, 38589, 262916, 295671,
    404203, 171764, 404209, 145479, 369083, 263027, 315264, 182356, 57124, 305532, 344589, 404233,
    344635, 398296, 148214, 393852, 145829, 331020, 305691, 404245, 118651, 254091, 32348, 325340,
    404261, 254098, 142518, 63871, 202517, 312375, 356942, 127939, 260186, 224205, 296044, 354770,
    41554, 332189, 404276, 332234, 20398, 392167, 198965, 6839, 392215, 318076, 403243, 44423,
    368947, 263592, 219146, 176208, 159653, 330835, 153825, 166089, 364210, 248406, 74893, 224544,
    404301, 391486, 172326, 296392, 404304, 389485, 358253, 371666, 404322, 376479, 7031, 119176,
    172352, 274991, 102617, 404347, 75109, 119187, 341780, 253237, 338519, 404361, 404378, 88383,
    75399, 311364, 231212, 21082, 75435, 404394, 75463, 306334, 37065, 360623, 7418, 367703,
    88619, 172644, 88653, 289156, 404405, 58751, 110780, 89054, 404428, 404440, 119798, 183591,
    172974, 203012, 154707, 119843, 289238, 345314, 403322, 320957, 41821, 377367, 165130, 403337,
    110845, 386301, 386799, 275597, 154865, 356130, 59049, 260139, 371211, 404463, 22288, 186974,
    203267, 211281, 306739, 214967, 340223, 328336, 194861, 383160, 186846, 339043, 357049,
    192515, 404471, 155176, 404485, 275964, 348476, 237948, 370908, 128195, 231933, 404504,
    321003, 403469, 365312, 380745, 314066, 90030, 184072, 228767, 367857, 47549, 280923, 330226,
    90284, 90294, 348284, 159991, 276034, 347454, 51678, 342083, 76623, 314136, 343595, 184200,
    292918, 45012, 241693, 194915, 404521, 76754, 404542, 76822, 76855, 318568, 342209, 343265,
    359900, 370033, 174003, 318585, 278590, 241755, 59773, 269252, 240638, 370096, 194992, 207557,
    184374, 269283, 65993, 366304, 37264, 37292, 195072, 366362, 33560, 307381, 345532, 393585,
    360157, 68051, 68069, 339322, 403576, 91024, 276505, 264818, 342364, 247525, 312553, 33605,
    337291, 289641, 320530, 307510, 91259, 60391, 333179, 361157, 264915, 324461, 404549, 264958,
    265018, 24251, 404566, 310062, 184916, 404576, 216199, 121629, 404606, 102880, 259545, 404617,
    351006, 42085, 385010, 9861, 307866, 404625, 404653, 404662, 391052, 371782, 42210, 349982,
    404687, 404691, 404711, 404728, 258990, 122062, 150214, 324649, 129644, 278872, 386167,
    252354, 92468, 122153, 238862, 227637, 156934, 210498, 188077, 315492, 404742, 122261, 42371,
    345847, 277243, 345878, 324746, 33934, 298270, 232989, 246865, 111139, 359088, 52261, 282041,
    387465, 401782, 308330, 319974, 175235, 373312, 319086, 175267, 404755, 25749, 383172, 108227,
    366914, 404780, 135492, 271954, 370542, 374503, 404786, 62961, 330853, 146868, 122583, 176787,
    377202, 207921, 247650, 142651, 353639, 404805, 404828, 217268, 368282, 100442, 93539, 93572,
    253762, 404835, 386041, 135979, 387084, 324913, 169381, 239386]
private theorem eq6c450 : m6c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1,
  1) c6c450 = m6c450 := by decide +kernel
private noncomputable def c6c900 : List Nat :=
  [379397, 394199, 359543, 277732, 363815, 217386, 235622, 404862, 239409, 385053, 136124, 239495,
    354934, 279198, 26523, 404874, 329608, 337160, 93878]
private theorem eq6c900 : m6c450 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1,
  1) c6c900 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1)
  ((c6c0 ++ c6c450) ++ c6c900) = m6 := (fastChain (fastChain eq6c0 eq6c450) eq6c900)
private noncomputable def c7 : List Nat :=
  [267832, 69603, 34317, 26592, 66780, 78769, 9989, 26680, 268000, 48516, 66926, 192, 124430,
    42835, 48147, 196408, 69329, 208476, 100759, 108347, 220, 69931, 43785, 303751, 79183, 27032,
    43588, 10493, 277813, 44610, 205407, 34687, 126939, 100674, 644, 1004, 34970, 269878, 373919,
    94634, 357211, 79817, 123085, 150383, 217493, 303132, 108830, 124469, 179928, 109366, 157907,
    322435, 312115, 189250, 221084, 269965, 115420, 103191, 1745, 252756, 103269, 53547, 221353,
    27926, 28717, 44699, 112016, 27731, 285433, 125582, 248565, 61764, 112562, 124887, 312156,
    35974, 115882, 124926, 109995, 268479, 103281, 196012, 1291, 95122, 49627, 101606, 11078,
    198533, 195825, 80529, 1509, 28574, 12082, 116164, 194110, 14256, 130207, 103785, 282515,
    299565, 304797, 378444, 73712, 236876, 126262, 35021, 28494, 28079, 129955, 11135, 80098,
    136942, 196138, 286835, 136613, 1838, 68522, 63298, 39642, 169241, 220461, 29374, 272717,
    165855, 116180, 206346, 330275, 250254, 261335, 96368, 13994, 107951, 2996, 140136, 229352,
    82435, 217681, 290173, 261300, 229374, 302617, 73123, 287380, 131577, 222197, 320703, 386708,
    388292, 147733, 280129, 65432, 53099, 55016, 162232, 170367, 72499, 273145, 31325, 50186,
    15460, 200457, 3255, 243922, 367303, 85139, 175988, 262215, 179105, 16061, 161495, 12176,
    49887, 147419, 95265, 104621, 1342, 1237, 2307, 316102, 189960, 208215, 239614, 12343, 197464,
    189669, 67080, 2484, 248906, 201595, 136652, 130444, 139385, 151408, 226560, 2610, 67390,
    68653, 13878, 13902, 29643, 255896, 97558, 50512, 35588, 338081, 161919, 175822, 14080, 28969,
    40083, 43089, 331070, 153094, 116024, 110068, 242289, 404887, 137026, 14982, 46443, 14997,
    168440, 117488, 195851, 167140, 282450, 355324, 228258, 102061, 29971, 163467, 233745, 107447,
    83299, 96013, 244266, 340993, 109853, 212722, 65129, 73480, 82618, 4182, 126218, 113198,
    130829, 66564, 149966, 161595, 130958, 181042, 194231, 171012, 83876, 153469, 132595, 273585,
    256002, 111693, 136896, 381661, 404905, 153532, 126358, 62488, 210799, 379872, 396021, 365559,
    190652, 288372, 381508, 404916, 190669, 212901, 144775, 341254, 396744, 343487, 218662,
    311706, 129390, 282903, 223739, 404928, 5755, 126497, 362584, 227050, 351772, 367591, 364193,
    278298, 355841, 302773, 161083, 318219, 364568, 183126, 340419, 224784, 404955, 167842,
    154319, 254167, 397508, 254401, 7547, 306517, 382070, 404961, 356073, 37132, 349332, 285832,
    318472, 248756, 370957, 242271, 173867, 358643, 386837, 59626, 8928, 386567, 59817, 199333,
    59963, 257564, 23959, 404976, 326561, 393358, 384147, 278788, 174930, 134655, 257981, 241040,
    48781, 375933, 375209, 284393, 333379, 378614, 249394, 185315, 404992, 366706, 141679, 269498,
    337346, 325542, 221034, 210588, 122702, 377226]
private theorem eq7 : m6 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [9941]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [49211, 48454, 69725, 100811, 44735, 66886, 205411, 272007, 233544, 38915, 94403, 128490, 38864,
    142047, 205389, 35175, 186663, 109194, 277826, 282297, 38956, 11575, 11966, 288002, 161252,
    287354, 331587, 196083, 506, 150998, 303701, 115722, 150574, 270799, 222686, 269858, 240980,
    70809, 95222, 196109, 70593, 293877, 11919, 261323, 96343, 67178, 379775, 82493, 170820, 5445,
    65576, 337888, 70901, 112499, 11149, 35956, 35217, 1621, 101070, 196112, 96143, 180229,
    357331, 266723, 228080, 365082, 201612, 222633, 28849, 211819, 400382, 13046, 233690, 311131,
    2234, 359704, 55668, 198578, 167326, 158598, 280798, 63759, 67453, 161561, 304095, 262321,
    73220, 46891, 130654, 277980, 73375, 143290, 74409, 40879, 226679, 294596, 73623, 137275,
    73707, 16864, 201262, 229966, 212569, 201299, 15506, 144345, 171058, 227976, 47094, 177473,
    131343, 283318, 224391, 224625, 172525, 405017, 358397, 253321, 114376, 400474, 99106, 89092,
    358673, 367974, 174072, 307452, 358849, 321847, 52032, 336947, 298129, 258004, 134772, 238873,
    204488, 378642, 326611, 216906, 405033, 252660, 405051]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9941]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -1, -3) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [93903, 93978, 100625, 48454, 100650, 100811, 128490, 109194, 45350, 38915, 282297, 205411,
    142047, 49313, 61557, 27260, 128534, 94371, 186663, 236370, 169478, 11575, 35175, 284611,
    96108, 38836, 78905, 43739, 268042, 211451, 79470, 272288, 115722, 150574, 127277, 269858,
    70509, 196112, 1635, 70593, 1649, 130344, 103604, 3954, 67178, 379775, 212328, 190132, 140768,
    337888, 248853, 112499, 11980, 95222, 115767, 53917, 221097, 124548, 311449, 375251, 266698,
    29410, 125717, 228080, 114972, 222633, 28849, 211819, 359702, 199254, 371265, 96596, 67453,
    72152, 40810, 177081, 228273, 196185, 228397, 170016, 65414, 105480, 346051, 65464, 113443,
    218447, 171058, 244153, 131343, 47188, 389188, 171466, 244463, 224391, 405064, 224625, 400474,
    256995, 89098, 58954, 245861, 59576, 386871, 392380, 368052, 60369, 174976, 52032, 124291,
    232830, 277169, 319234, 26154]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -3, -1) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [49211, 37505, 315674, 160685, 66780, 9989, 69641, 78785, 233544, 48454, 242100, 10188, 66926,
    78905, 205407, 78850, 269858, 69725, 35175, 205411, 108347, 48147, 10493, 208476, 34605,
    272007, 66886, 142047, 169423, 42835, 125532, 128490, 268000, 34687, 205389, 38915, 109194,
    37577, 506, 123085, 269878, 34426, 38864, 270371, 100759, 303751, 179928, 644, 34567, 376,
    210930, 11575, 68294, 70398, 186663, 109366, 150308, 217493, 61717, 10402, 282297, 298997,
    94843, 277813, 42675, 253587, 70509, 196138, 11078, 49412, 39168, 272387, 198459, 221353,
    70668, 196083, 210959, 95403, 303701, 115720, 70328, 80214, 101109, 38956, 312156, 64773,
    35974, 252756, 208712, 11615, 79529, 96108, 233640, 124603, 268479, 70360, 42594, 750, 163799,
    95621, 79978, 222532, 150574, 11919, 331617, 43056, 107920, 16427, 340025, 11149, 27943,
    71069, 196109, 96143, 1635, 80607, 1649, 37978, 180229, 253912, 96343, 68653, 206464, 116323,
    13046, 178832, 198533, 169733, 82991, 2996, 178003, 170828, 46212, 15380, 65576, 84016, 70758,
    28494, 195827, 125643, 70809, 95222, 1621, 195358, 101070, 95021, 1189, 205694, 49980, 158956,
    101024, 261323, 116180, 303921, 169899, 186363, 82110, 159129, 82431, 153094, 163368, 82435,
    129492, 72239, 14997, 212207, 212328, 190372, 147733, 226679, 299565, 73623, 367358, 310472,
    236876, 294829, 67231, 212569, 31367, 85158, 405072, 227976, 262215, 304620, 337888, 29238,
    101509, 12176, 150726, 49883, 240980, 35918, 101212, 129983, 158037, 196112, 49625, 49647,
    150998, 293877, 112562, 70850, 260888, 64951, 200108, 357331, 54830, 36205, 280891, 116164,
    189293, 206405, 201612, 2691, 2234, 55668, 198578, 208936, 351053, 158598, 209564, 243769,
    43081, 109559, 49800, 371566, 272848, 13275, 110068, 217681, 181281, 63759, 147393, 67453,
    266781, 14982, 300634, 168440, 262321, 73220, 15021, 357161, 84481, 277980, 83167, 118042,
    348522, 319387, 116503, 351919, 221200, 102151, 162234, 16864, 140836, 161595, 72559, 50964,
    73796, 65557, 117025, 337622, 46991, 167172, 4663, 181042, 180751, 280518, 304892, 304515,
    193808, 190416, 65624, 335660, 132219, 235563, 309176, 36735, 190265, 181702, 171012, 109924,
    372498, 171058, 351022, 117184, 47094, 123848, 132595, 111683, 65729, 105171, 69431, 209726,
    53185, 68784, 159567, 363968, 85547, 5254, 282710, 84319, 405095, 383130, 74713, 351772,
    327854, 195934, 372804, 182989, 302773, 358280, 128082, 224707, 167807, 397483, 278352,
    358428, 253321, 114376, 360658, 89456, 302793, 231882, 221322, 275979, 167933, 99500, 242271,
    405113, 76659, 340729, 393202, 405133, 358673, 370005, 405147, 168110, 405161, 328894, 405178,
    187664, 307452, 404976, 260473, 60344, 249237, 9702, 405196, 276779, 405204, 349862, 60703,
    134525, 42225, 317204, 405229, 52032, 265460, 403894, 308112, 33813, 25409, 375209, 285922,
    378642, 405246, 405260, 388149, 175443, 252660, 319237, 175493, 234918]
private theorem eq12 : m6 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-4, -3, -3) (0, 1, 1) c12
  = m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [267832, 78769, 192, 512, 48516, 79183, 44735, 94403, 69329, 100811, 220, 157907, 331587, 27731,
    220138, 79114, 11482, 103191, 11966, 107350, 100674, 68251, 70593, 95265, 44699, 189125,
    165855, 206346, 365082, 233709, 82493, 386708, 85139, 27926, 196012, 68522, 28713, 1759,
    288021, 373830, 67390, 222633, 96368, 255888, 97558, 82180, 13123, 66452, 167326, 161561,
    302617, 46443, 103785, 46891, 130654, 29971, 95990, 83299, 280129, 65129, 53099, 201299,
    273496, 319419, 344181, 47126, 244153, 256002, 119555, 285832, 76378, 59817, 102788, 174212,
    377749, 232708, 354157, 287882, 284393, 378614, 387056]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -5, -5) (0, 1, 1)
  c13 = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [111287, 192, 93978, 512, 556, 100811, 79181, 94403, 69826, 52577, 157856, 11817, 199192, 27292,
    270741, 157907, 220138, 39341, 38835, 311020, 79114, 140000, 301763, 34882, 193493, 1672,
    11966, 365082, 199380, 285988, 11157, 70593, 95265, 147438, 189125, 166229, 373830, 293259,
    140160, 113156, 291617, 302657, 56232, 103172, 196012, 158001, 205846, 208177, 63202, 288021,
    96292, 67390, 255888, 82180, 13123, 217962, 66452, 167326, 40108, 163180, 279642, 392795,
    201299, 280487, 17058, 55200, 164706, 319419, 405277, 47126, 132622, 322247, 346812, 385424,
    346830, 348371, 166611, 259313, 374046, 391886, 339956, 264405, 9004, 102788, 211334, 184594,
    197199, 385818, 354157, 138274, 405286, 366634, 392546, 405303, 405314]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -7, -7) (0, 1, 1)
  c14 = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [111287, 192, 157735, 512, 243483, 94403, 129151, 69826, 220, 157856, 236371, 11817, 27292,
    157907, 38835, 161252, 147112, 331587, 63961, 11482, 269965, 103306, 222550, 150266, 79114,
    28713, 94823, 161808, 199380, 196012, 260869, 193493, 68522, 1672, 109384, 27455, 166229,
    11966, 50001, 220162, 82493, 343437, 250486, 85139, 56232, 64558, 64165, 158001, 205854,
    288021, 72825, 206346, 67390, 217962, 66452, 167326, 40108, 302617, 31167, 386708, 83299,
    113156, 53099, 392795, 15412, 201299, 113267, 68727, 17058, 273496, 319419, 256002, 322247,
    346812, 385424, 237016, 107558, 119555, 348371, 58917, 22403, 285832, 349440, 69556, 211334,
    174212, 385818, 384262, 232708, 42201, 42252, 284393, 366634, 265619, 392546]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -5, -7) (0, 1, 1)
  c15 = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [48129, 192, 93978, 512, 125518, 556, 94371, 100811, 79183, 27292, 44735, 69826, 11817, 311020,
    157856, 39341, 45350, 70165, 11486, 128520, 27729, 140000, 195794, 193493, 1672, 222550,
    11966, 71223, 365082, 100674, 287312, 112499, 11157, 70593, 189125, 165855, 373830, 222633,
    303138, 85139, 291617, 302657, 27926, 53963, 129955, 196012, 254343, 95265, 71079, 260896,
    165982, 177932, 259699, 185889, 103612, 277933, 338081, 82180, 13123, 247757, 284754, 212212,
    29971, 95990, 386704, 113156, 280129, 279642, 152502, 400141, 319419, 344181, 256002, 322247,
    266832, 351960, 405330, 364543, 259313, 303099, 374046, 405348, 339956, 120790, 264405, 9004,
    289490, 232708, 405363, 138274, 287882, 366634, 405378, 387056, 405314]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -7, -5) (0, 1, 1)
  c16 = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [49211, 0, 157735, 66782, 9989, 78769, 192, 78785, 69329, 205407, 108347, 243483, 150266,
    205411, 269858, 129151, 48147, 169423, 34687, 376, 506, 220, 512, 161252, 10400, 272007,
    128490, 37577, 43785, 38864, 48516, 644, 277826, 269878, 303751, 34695, 205389, 147112,
    287354, 180214, 112120, 179928, 331587, 11575, 312115, 38956, 103306, 79114, 42673, 269965,
    300267, 252756, 320049, 288021, 161808, 38915, 282297, 100759, 70328, 208712, 104403, 49412,
    101109, 198459, 35974, 196083, 63961, 79529, 64773, 196112, 68522, 42784, 126939, 312156,
    196012, 112562, 79978, 340025, 28494, 195358, 196109, 95629, 96143, 101606, 150998, 63298,
    61764, 261323, 116164, 13686, 95759, 233690, 2234, 82198, 71899, 16427, 194110, 64165, 195827,
    49883, 11149, 28084, 1405, 28237, 1509, 101070, 196138, 109995, 80607, 37978, 28717, 169241,
    158956, 109384, 200108, 54830, 206346, 81262, 405393, 400382, 2155, 82110, 338081, 2934,
    50553, 212328, 357798, 73712, 262088, 310472, 85139, 85158, 222686, 310901, 405072, 278214,
    123848, 337888, 294003, 80529, 95122, 35217, 1621, 1635, 205694, 70850, 28574, 11078, 64951,
    27962, 13588, 35328, 310182, 186363, 201612, 96343, 218210, 255896, 261170, 50055, 13046,
    359704, 161919, 54476, 180844, 46443, 272901, 168440, 262321, 73220, 103785, 14376, 320703,
    130654, 131704, 405414, 137183, 170828, 109853, 299565, 189843, 111923, 241257, 73623, 107472,
    73707, 66564, 72499, 367358, 161595, 126262, 50964, 65576, 243922, 67283, 83630, 316935,
    46991, 4685, 250486, 18023, 209264, 46506, 304839, 304892, 273496, 193808, 65624, 132219,
    179601, 30295, 181702, 46627, 147825, 175988, 47094, 262215, 132595, 179105, 256002, 111693,
    16061, 117243, 212695, 131343, 304977, 30450, 209726, 200659, 144548, 5099, 385424, 74115,
    282710, 84257, 84319, 405434, 364516, 302773, 251596, 255484, 161083, 318219, 106297, 183126,
    253321, 348371, 89092, 323946, 398941, 196962, 376591, 395360, 374047, 306809, 231882, 349332,
    285832, 248764, 90196, 349440, 370957, 114580, 358673, 199333, 395424, 168110, 381120, 59963,
    60036, 174212, 328894, 60254, 276779, 405204, 9798, 349862, 24457, 60703, 405445]
private theorem eq17 : m6 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-4, -1, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [9941]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -1, -5) (0, 1, 1)
  c18 = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [160685, 111287, 78905, 242100, 66926, 10493, 80214, 11817, 166229, 298997, 109194, 150308,
    272387, 268000, 64653, 142047, 94843, 142188, 27455, 198418, 125532, 123085, 66886, 302465,
    70809, 206405, 199380, 260869, 49980, 70360, 222532, 124536, 42594, 223181, 220162, 198533,
    169733, 343437, 56232, 208646, 103172, 64558, 70668, 101544, 125643, 70509, 1189, 1672,
    266597, 36205, 114973, 101155, 321990, 250254, 68653, 95824, 198578, 28971, 14404, 190372,
    72427, 140836, 15412, 132058, 68727, 181042, 280518, 62364, 62473, 68784, 237016, 167807,
    7318, 114376, 58917, 89456, 162624, 242271, 370005, 69556, 260473, 385818, 384262]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -3, -7) (0, 1, 1)
  c19 = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [9941]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -1, -7) (0, 1, 1)
  c20 = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [9941]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -3, -5) (0, 1, 1)
  c21 = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [267832, 34317, 66780, 48129, 69641, 78769, 93978, 9989, 48454, 79183, 27032, 61557, 268000,
    208476, 100811, 66926, 42845, 48147, 78905, 27260, 196408, 109194, 66886, 35175, 45350,
    128534, 205411, 94371, 205389, 100759, 125518, 38915, 26932, 282297, 10493, 34695, 78850, 506,
    142047, 128490, 44735, 303751, 94843, 123085, 68251, 100674, 139922, 189250, 644, 11575,
    312115, 311034, 186663, 217493, 94634, 161357, 285433, 277813, 269878, 43640, 109366, 103191,
    39872, 303132, 357211, 1004, 179928, 27926, 320578, 95403, 1649, 236317, 27729, 195794, 11486,
    70668, 79817, 222550, 288002, 205487, 284611, 34734, 96108, 124603, 35974, 95061, 236081,
    293734, 142107, 253587, 124887, 35217, 70509, 268479, 70593, 49980, 127407, 1759, 150574,
    94853, 312146, 70758, 95222, 101070, 95629, 1635, 1189, 28574, 115720, 222532, 189125, 405459,
    272717, 269858, 195825, 158037, 95265, 71079, 260896, 266698, 2484, 3954, 331617, 236532,
    198533, 153094, 212207, 167140, 386704, 118042, 379433, 46212, 161595, 229966, 125989, 4621,
    84024, 12176, 28079, 129955, 11135, 108756, 49887, 240980, 70714, 196112, 49625, 49931, 1838,
    112566, 79978, 260888, 12262, 1237, 2307, 124548, 239614, 29410, 222732, 136652, 12769, 97467,
    165855, 116180, 330275, 365082, 211819, 68653, 311131, 379775, 46378, 50110, 43081, 371566,
    130018, 290173, 67453, 140295, 137026, 14997, 84497, 212328, 319387, 280129, 190132, 162234,
    73623, 167478, 72499, 72559, 15460, 3255, 65576, 335628, 280487, 243922, 390700, 4663, 72643,
    280518, 193808, 85139, 113441, 85158, 405072, 372498, 304620, 337888, 111683, 248853, 196012,
    112499, 11149, 150866, 49647, 70850, 27962, 150932, 170644, 221097, 193947, 197464, 189669,
    67080, 54780, 197564, 198667, 71118, 280891, 128644, 303921, 103604, 222633, 2691, 177961,
    96343, 101777, 13046, 161876, 359979, 2204, 127544, 2234, 35588, 338081, 359702, 55668,
    199254, 13123, 198578, 194110, 208936, 351053, 243769, 140136, 13275, 110068, 63759, 404887,
    74338, 180844, 262312, 117488, 176079, 228240, 242445, 355324, 29971, 16613, 107447, 228397,
    340993, 3148, 65464, 126218, 278188, 16806, 374444, 212569, 400141, 127120, 147776, 181042,
    15506, 137461, 132118, 273496, 364441, 47005, 364401, 335660, 166393, 295067, 56057, 322355,
    15696, 320710, 218447, 181698, 364964, 109930, 344181, 171058, 351022, 227974, 47126, 244153,
    177473, 294709, 136896, 65729, 41332, 47188, 288372, 389188, 18323, 405477, 18442, 171466,
    320225, 405495, 394252, 311706, 125325, 144970, 5755, 383595, 244562, 188628, 133396, 376213,
    405512, 133486, 271039, 86800, 145390, 106140, 32174, 405526, 268997, 368415, 133613, 351772,
    224391, 195934, 405064, 405541, 372804, 88014, 182989, 358280, 224707, 364543, 183126, 340419,
    177648, 404955, 405566, 253363, 400474, 256995, 44979, 221322, 363295, 378359, 339956, 242271,
    405113, 59626, 307081, 284009, 203472, 360058, 405569, 23967, 60344, 60369, 346612, 405599,
    134525, 372127, 52032, 124291, 298129, 232826, 48781, 375209, 405378, 185315, 366706, 405246,
    216906, 61101, 381153, 279811, 405600, 405628, 285966, 100289, 106849, 329339, 308536, 217103,
    337346, 387056, 135616, 388149, 405632, 405659, 405314, 279114, 226205, 378107]
private theorem eq22 : m6 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-4, -3, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [69603, 26592, 34402, 45162, 52538, 100625, 26680, 198425, 69329, 43785, 48516, 44610, 111810,
    126939, 217514, 293184, 373919, 205407, 53963, 70171, 103269, 196083, 115882, 205710, 49393,
    127277, 124469, 69931, 115420, 211445, 157907, 322435, 311020, 268042, 35021, 63267, 12082,
    107287, 82435, 96596, 181354, 294609, 229588, 147419, 109995, 293877, 104621, 42879, 61824,
    312627, 125717, 71223, 56286, 220169, 67178, 116024, 163564, 371265, 163408, 29897, 103785,
    193706, 84481, 228273, 102061, 170016, 388292, 65129, 53099, 299565, 130829, 363927, 73712,
    5445, 206030, 338271, 200481, 109906, 83876, 175988, 194909, 102762, 120792, 386871, 392380,
    360030, 277169, 238873, 375933, 284393, 333379, 329454, 377226]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -5, -1) (0, 1, 1)
  c23 = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [49211, 37505, 160685, 34406, 100625, 198425, 242100, 69725, 311020, 161297, 39315, 221353,
    205407, 125532, 34687, 298997, 34605, 210930, 53963, 196083, 115918, 70328, 272007, 211445,
    70171, 103269, 100874, 101212, 70946, 63267, 115882, 147419, 42879, 39168, 116323, 169733,
    170828, 299565, 108347, 254343, 27943, 71069, 196138, 293877, 205694, 11078, 147430, 158956,
    54830, 125717, 71223, 206405, 270799, 299201, 247757, 109559, 49800, 163564, 163368, 82435,
    239657, 84481, 277980, 15067, 95990, 351919, 279642, 363927, 15380, 47094, 383130, 405330,
    327854, 405678, 253321, 264405, 393202, 405133, 9004, 404976, 197199, 277169, 333379, 405260,
    122555, 175443, 252660, 319237]
private theorem eq24 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -7, -3) (0, 1, 1)
  c24 = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [49211, 69603, 160685, 192, 26680, 69725, 233544, 69329, 43785, 48516, 125532, 221353, 205407,
    34687, 252756, 115420, 157907, 196083, 11966, 272007, 34605, 70328, 294609, 108347, 35021,
    115882, 196109, 303701, 44699, 125717, 82431, 116024, 170828, 147733, 262215, 28494, 80098,
    27943, 71069, 1621, 196138, 96143, 293877, 205694, 63298, 158956, 357331, 54830, 261323,
    206405, 67390, 270799, 67178, 49800, 163368, 82435, 168440, 103785, 84481, 277980, 74409,
    65129, 53099, 226679, 299565, 294596, 363927, 15380, 65557, 175988, 117184, 47094, 132595,
    256002, 74713, 405678, 119555, 253321, 358673, 404976, 232708, 403894, 277169, 238873, 375933,
    284393, 333379, 326611, 175443, 252660, 175493, 234918]
private theorem eq25 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -5, -3) (0, 1, 1)
  c25 = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [69603, 26592, 160685, 45162, 100625, 52538, 34406, 26680, 198425, 69329, 125532, 69703, 111810,
    217514, 161297, 293184, 373919, 39315, 311020, 428, 243124, 53963, 27216, 115420, 148646,
    34605, 100874, 196083, 291324, 211445, 70171, 79448, 322435, 270042, 163837, 127277, 136211,
    69931, 80098, 71069, 63697, 42879, 147430, 45310, 239569, 181354, 170828, 317739, 45228,
    95497, 80589, 27943, 63267, 147419, 136610, 293877, 107287, 61824, 54106, 314950, 206281,
    125717, 164054, 220169, 169941, 163408, 29897, 103785, 193706, 84481, 170016, 74409, 50776,
    50805, 363927, 291671, 15381, 65557, 206030, 338271, 200481, 405693, 332280, 102762, 120792,
    9004, 360030, 246653, 387973, 277169, 175443, 329454]
private theorem eq26 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -7, -1) (0, 1, 1)
  c26 = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9941]
private theorem eq27 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-2, 1, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [93903, 267832, 93916, 48129, 63074, 100625, 26680, 111810, 69329, 69703, 100674, 268014,
    285433, 61557, 42612, 27032, 248192, 45737, 78895, 34770, 68989, 66926, 128534, 69931, 69943,
    45350, 27260, 196408, 260699, 10275, 38818, 269858, 35175, 68251, 94472, 94843, 254332,
    217547, 217514, 268042, 42702, 189250, 79588, 109366, 79470, 150383, 211467, 253587, 100851,
    11004, 103191, 64581, 322435, 279261, 243124, 70126, 79448, 300186, 128600, 373919, 136241,
    52791, 53621, 303864, 11575, 316023, 94433, 112221, 176841, 94551, 161357, 161424, 378799,
    303717, 299045, 150433, 123133, 127277, 124887, 260937, 79900, 103237, 125213, 11184, 357211,
    79817, 1004, 1777, 43909, 11831, 95265, 35021, 29250, 11980, 261051, 70593, 39871, 169241,
    42879, 39872, 49990, 66471, 80098, 28537, 1595, 279569, 80404, 104759, 104621, 1738, 1745,
    112499, 163822, 70514, 39144, 71009, 70624, 63206, 108756, 49887, 44736, 94618, 123201, 49625,
    1838, 280391, 208830, 150917, 128746, 1345, 28079, 123182, 266625, 147419, 125770, 193873,
    136324, 68373, 1298, 49647, 70685, 195825, 124638, 151247, 116180, 81828, 250634, 114972,
    2691, 2713, 13818, 243714, 103642, 196167, 271553, 152155, 46378, 277891, 136758, 38361,
    290173, 163408, 36424, 405698, 243817, 212207, 29949, 170840, 31687, 405727, 164762, 309234,
    244166, 317739, 300561, 80921, 80938, 290810, 288081, 80716, 247114, 239624, 188240, 259699,
    72825, 255879, 364373, 282735, 292301, 228080, 179325, 175867, 217940, 226761, 330275, 250254,
    2685, 13839, 261165, 116285, 211819, 317647, 208884, 185783, 211536, 198237, 54871, 169706,
    291522, 220169, 158555, 199254, 178794, 71387, 95859, 322563, 113099, 240971, 170180, 95902,
    97604, 140136, 66518, 371265, 242289, 130016, 222256, 96596, 404887, 130207, 80850, 67483,
    143150, 142987, 130244, 304095, 239840, 127811, 131577, 212188, 95593, 46868, 280474, 103785,
    15036, 117488, 167140, 188449, 378843, 290905, 143273, 217856, 284860, 304747, 212315, 97838,
    126133, 102123, 291373, 270167, 127326, 143319, 340993, 153239, 162219, 212016, 102164,
    343410, 40286, 236850, 379433, 140795, 117711, 55356, 109906, 278212, 346302, 31749, 47126,
    144393, 331549, 250558, 381661, 212688, 199975, 36814, 149923, 138741, 380110, 189321, 85592,
    130344, 29424, 189669, 67080, 197564, 200073, 180557, 201581, 97466, 125717, 243711, 2565,
    212172, 343373, 331617, 107330, 101777, 2874, 255640, 338081, 198535, 196077, 175822, 188439,
    223250, 54925, 50110, 38036, 12497, 73098, 72210, 170765, 217978, 140372, 176088, 212264,
    300462, 29971, 196185, 239708, 170016, 83334, 304454, 218296, 73451, 338141, 237132, 112488,
    170323, 180985, 40919, 97973, 113198, 378444, 63434, 84986, 31512, 346559, 29044, 229735,
    284910, 105125, 268693, 261695, 17164, 261709, 17193, 403201, 167233, 69058, 301997, 56458,
    365473, 167263, 343881, 98221, 65669, 364964, 65686, 281625, 326700, 83847, 188375, 181539,
    344181, 273556, 261797, 294670, 51123, 144466, 46133, 243341, 221097, 116645, 239614, 30884,
    68677, 161876, 107212, 198578, 164154, 14166, 270082, 282450, 355324, 386704, 228397, 138788,
    301902, 5360, 16670, 74451, 5404, 212584, 280519, 304859, 178331, 102201, 364441, 3422,
    198169, 304589, 179589, 206692, 344073, 98162, 131190, 333770, 178377, 55322, 171012, 372498,
    327313, 132448, 327355, 210799, 212796, 405740, 132796, 396023, 41333, 244421, 367243, 362237,
    396691, 132802, 85964, 85970, 188580, 288372, 305127, 348804, 86004, 132853, 405753, 390725,
    405477, 144698, 230165]
private theorem eq28c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1, 1)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [405765, 196754, 341254, 405791, 396744, 405804, 111705, 325836, 394252, 256123, 322871, 86356,
    282903, 244499, 322920, 144970, 105849, 5755, 315823, 113857, 405822, 254037, 405837, 57237,
    57297, 126516, 398317, 331430, 303331, 145829, 331020, 274526, 145871, 274548, 381799, 57369,
    405841, 138083, 405870, 114231, 325340, 254118, 260114, 87420, 251382, 138118, 188114, 392215,
    153652, 405095, 87802, 227174, 250073, 283349, 332293, 361676, 368957, 291059, 367589, 320897,
    283387, 292986, 355841, 355866, 405886, 224509, 20910, 199003, 405900, 172312, 172326, 293152,
    405915, 57879, 388449, 176888, 352652, 57923, 384568, 405926, 75203, 166868, 405939, 275071,
    331401, 325976, 364570, 7160, 296497, 309811, 255177, 106290, 354079, 340419, 404361, 405961,
    37098, 405974, 263900, 383143, 259442, 275279, 332533, 405990, 355977, 395974, 168994, 58422,
    7684, 269214, 332617, 406011, 172744, 357010, 21819, 406026, 387828, 406034, 202897, 379981,
    356040, 253423, 404961, 390074, 382093, 89054, 360658, 33099, 112003, 332709, 58776, 406057,
    406078, 203012, 320439, 119829, 406086, 406109, 165130, 380688, 406121, 245653, 264144,
    183721, 173404, 406133, 368507, 22686, 339083, 44979, 406151, 187306, 406173, 221322, 360780,
    173519, 406184, 360816, 370908, 286397, 353002, 406193, 167948, 363300, 184054, 221790, 90126,
    228743, 287868, 406215, 307040, 393187, 120792, 276034, 405115, 59576, 264429, 90470, 23221,
    281801, 342154, 59611, 312101, 59626, 90531, 386871, 284009, 392380, 184598, 349665, 66014,
    312553, 406224, 215952, 121182, 349708, 290558, 23967, 276545, 339434, 406249, 318795, 297606,
    264894, 405599, 406266, 47769, 134072, 378605, 385849, 91817, 168162, 406273, 314424, 356491,
    219670, 100123, 128407, 356502, 293392, 219680, 185114, 406296, 390141, 228822, 225824,
    156905, 363482, 374083, 351395, 92232, 174930, 122029, 388083, 42265, 257880, 174976, 308035,
    329919, 78104, 134688, 277133, 303520, 363565, 122062, 403851, 286793, 325485, 285337, 406306,
    386953, 386167, 326849, 124291, 298096, 406328, 238824, 232830, 176682, 61101, 217001, 287416,
    406345, 406355, 52318, 281443, 290750, 265810, 359169, 239132, 62898, 405628, 383172, 406371,
    141774, 373358, 106849, 401827, 329346, 308536, 314737, 301576, 52389, 406391, 337346, 329374,
    406406, 330739, 388869, 141793, 42458, 142651, 204879, 62977, 406425, 228944, 334215, 239343,
    239355, 210624, 378107, 253762, 205085, 406436]
private theorem eq28c450 : m28c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1,
  1) c28c450 = m28 := by decide +kernel
private theorem eq28 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1, 1)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat := [9941]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-4, -1, 3) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [69603, 45162, 69620, 195206, 48454, 93956, 34377, 66780, 93978, 34402, 128490, 282297, 42845,
    277813, 148646, 114840, 26877, 34713, 69776, 208481, 198425, 100759, 26920, 94371, 311020,
    42543, 142047, 10493, 293734, 94340, 303751, 314899, 103097, 100811, 78905, 390, 69988,
    161794, 266347, 123085, 79370, 293184, 125194, 217493, 115850, 49393, 312115, 39315, 205455,
    142107, 272288, 236317, 150574, 150590, 79575, 103149, 208476, 94974, 94853, 284635, 11450,
    186663, 11486, 248853, 267678, 185750, 94634, 291324, 94866, 70509, 101629, 303132, 112196,
    11716, 222591, 284611, 163837, 70708, 3720, 260896, 35854, 268479, 115720, 28721, 129789,
    11135, 140309, 95222, 28364, 37910, 127407, 1237, 311449, 178270, 140737, 3148, 392843, 70758,
    70584, 260840, 28474, 129955, 196012, 35068, 240980, 112525, 80589, 129983, 320578, 115817,
    70850, 71079, 147438, 2307, 13481, 193947, 61824, 198648, 29410, 197464, 228326, 136652,
    38211, 222769, 165855, 12828, 50419, 103604, 117412, 3954, 95568, 185851, 189739, 236532,
    247155, 13033, 67178, 71360, 71401, 150069, 139049, 71445, 256054, 30981, 357225, 261392,
    130490, 13345, 123370, 72164, 14283, 73161, 105365, 304303, 372237, 262312, 29897, 83062,
    73220, 137072, 181354, 243825, 302329, 186708, 84577, 244243, 280129, 125882, 198710, 126206,
    82651, 16806, 72499, 218447, 123804, 362013, 175834, 152882, 56478, 171077, 140946, 36797,
    397865, 199942, 84024, 17535, 44600, 70920, 46125, 35217, 11994, 291512, 63267, 123191, 95143,
    112566, 70732, 12262, 303960, 64811, 105314, 13460, 189960, 29380, 286897, 54780, 81097,
    301886, 111367, 180481, 294420, 151408, 67346, 52940, 109506, 169899, 81245, 193552, 346242,
    125806, 222633, 177961, 151440, 96343, 325201, 220492, 13046, 359979, 322348, 311131, 2234,
    55668, 284706, 381627, 379775, 67016, 101832, 82282, 243769, 243780, 110068, 169941, 292465,
    67453, 266781, 137026, 310891, 397522, 108994, 164483, 44873, 291009, 193706, 116858, 140658,
    256093, 40810, 143187, 72300, 299506, 159221, 228240, 290074, 83270, 170805, 16613, 229907,
    212328, 180949, 55767, 96827, 40879, 236685, 242372, 198611, 3155, 300129, 389555, 262180,
    334201, 181698, 164407, 227974, 244153, 304620, 177473, 17475, 190669, 273828, 18323, 32053,
    365569, 171466, 405495, 311706, 404074, 268860, 5688, 405693, 383595, 138039, 65908, 309589,
    271712, 182541, 263165, 404245, 64285, 148225, 118651, 383740, 389423, 254091, 323231, 214150,
    274884, 405064, 406452, 87970, 376479, 406471, 404351, 154093, 318219, 296487, 183126, 406492,
    256995, 110796, 377367, 225155, 406511, 404485, 314111, 280923, 406516, 371230, 90284, 242271,
    155563, 259474, 307081, 406528, 331240, 322293, 33689, 406559, 380075, 134090, 219587, 165591,
    406562, 387934, 134260, 307985, 92011, 404691, 345727, 52032, 324649, 278872, 277169, 298517,
    327034, 406576, 319202, 329454, 405659, 405314, 279114, 61316, 383349]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-4, -3, 1) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [34362, 157765, 260642, 10441, 110, 48500, 43785, 125499, 193348, 38836, 94037, 103079, 27291,
    94334, 103040, 115603, 78933, 1026, 148, 169478, 10812, 109995, 53480, 53547, 205710, 27521,
    317546, 136416, 11615, 110106, 63098, 115582, 64759, 293950, 267648, 260948, 115767, 49589,
    266594, 270884, 40145, 123736, 53097, 327338, 28494, 95324, 377870, 48593, 35210, 1614,
    196084, 158126, 123249, 11514, 220463, 80996, 300378, 28837, 54394, 2831, 272475, 217782,
    351858, 112704, 14080, 152190, 14256, 286676, 131618, 279359, 194147, 65414, 126155, 40901,
    346051, 140768, 286728, 153811, 367630, 231084, 406593, 345311, 224961, 23039, 184096, 8751,
    276626, 210835, 232334, 225870, 238690, 293443, 406621, 319234, 377226]
private theorem eq31 : m30 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -5, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [34317, 100622, 9989, 43582, 157765, 69645, 125499, 293750, 109194, 104053, 10610, 160733, 506,
    63098, 373542, 100874, 78850, 179928, 136416, 267648, 1026, 150464, 110106, 308892, 186644,
    312146, 70668, 39515, 377870, 96108, 270040, 53879, 196112, 1635, 52671, 270884, 239569,
    294543, 73494, 50805, 327338, 54051, 95324, 158369, 261037, 1381, 35974, 150857, 27521, 61795,
    28574, 101635, 27962, 81671, 95704, 314950, 365082, 56286, 160934, 84445, 177058, 167427,
    242445, 194157, 74409, 126155, 50776, 65464, 65729, 85875, 153811, 358280, 404428, 406624,
    194909, 406655, 77724, 100143, 342825]
private theorem eq32 : m30 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -7, 1) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [34317, 26616, 9989, 43582, 157765, 260642, 44610, 110, 43785, 104053, 160733, 10968, 109194,
    37697, 38836, 115733, 150464, 63098, 373542, 115618, 96108, 115882, 205710, 27521, 266594,
    11615, 211445, 11230, 312146, 53547, 267648, 158369, 377870, 53879, 158126, 28574, 52671,
    270884, 14256, 53097, 73712, 205407, 95324, 28055, 39515, 261037, 48593, 95122, 35974, 115767,
    1635, 109995, 123249, 12082, 95817, 14080, 152190, 131618, 84445, 167427, 294543, 96013,
    105480, 40901, 65129, 65464, 130829, 140768, 16107, 85875, 404089, 153811, 306119, 358280,
    388467, 23039, 184096, 406655, 187378, 404687, 405632, 377226]
private theorem eq33 : m30 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -5, 1) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 24 30 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [34317, 100622, 66314, 69645, 157765, 48500, 125499, 252740, 293750, 94334, 506, 104053, 39228,
    10610, 80473, 94037, 78933, 280299, 103040, 136416, 312146, 115733, 1026, 52671, 110106,
    115582, 186644, 64759, 150751, 70961, 115767, 1635, 270884, 112704, 406666, 73494, 308892,
    70668, 54051, 35028, 48593, 11157, 1381, 27521, 61795, 11514, 49589, 64397, 220463, 130283,
    80996, 95704, 196059, 28837, 284697, 169251, 160934, 286676, 169980, 123736, 194157, 74409,
    126155, 40901, 335609, 4178, 55038, 244127, 327338, 286728, 153811, 367630, 231084, 389729,
    406593, 368733, 194909, 399109, 406655, 406678, 238690]
private theorem eq34 : m30 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -7, 3) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [69603, 26616, 260642, 93956, 127258, 110, 10441, 69776, 277813, 42835, 43785, 34636, 43588,
    10027, 27049, 10227, 150254, 282297, 193348, 34762, 44610, 38875, 10493, 49313, 94371, 388,
    123085, 27291, 79370, 125194, 125582, 78933, 11230, 63098, 124430, 94974, 205407, 208476,
    373542, 260802, 39011, 39473, 211451, 53547, 169478, 10968, 11716, 168421, 38836, 314899,
    239538, 78905, 284611, 303132, 94634, 353840, 319303, 330900, 161794, 115817, 94866, 104537,
    1580, 1291, 310434, 109995, 70509, 101629, 103281, 294031, 377870, 260948, 205710, 268479,
    63298, 150617, 115722, 266594, 290058, 129955, 35892, 115767, 48926, 53917, 272717, 286929,
    152141, 29538, 151408, 163091, 71401, 3148, 392843, 171050, 303202, 113465, 70584, 28494,
    161495, 12176, 267648, 35854, 196012, 11676, 112525, 150866, 158126, 61731, 70732, 124514,
    12082, 28429, 148985, 193947, 189960, 375251, 266698, 197464, 2484, 29481, 294420, 54257,
    28837, 13802, 151440, 71742, 96368, 16393, 13033, 67178, 236563, 343397, 112704, 201692,
    39614, 150069, 139049, 43089, 14256, 13345, 212459, 310741, 217833, 243825, 282515, 222880,
    177081, 159235, 278131, 130740, 84577, 176121, 96013, 65414, 280129, 125882, 40879, 40901,
    282693, 212722, 53097, 299555, 198710, 74464, 196197, 140768, 73712, 72499, 309220, 305042,
    83876, 403220, 378137, 397865, 199940, 299997, 98306, 288253, 200635, 320735, 317712, 11135,
    300281, 68522, 142801, 38126, 105249, 303960, 64811, 104582, 142904, 169867, 196505, 201595,
    136652, 312055, 165855, 67346, 222594, 206335, 109506, 81245, 193552, 81294, 221139, 177961,
    185851, 217782, 82077, 115038, 166322, 351858, 379775, 14080, 129473, 373556, 243780, 30981,
    261392, 152190, 110068, 136589, 292465, 272109, 14283, 73161, 14982, 304303, 222197, 44873,
    195851, 302329, 127076, 17877, 131764, 130715, 290074, 170805, 102061, 16613, 163467, 107447,
    175930, 243859, 159277, 109853, 65129, 346051, 3165, 164576, 105541, 262180, 280165, 178193,
    47068, 31707, 144359, 273585, 230029, 153532, 149337, 212800, 47188, 230102, 171362, 406694,
    391195, 36918, 244463, 404074, 118368, 404103, 404126, 398296, 271716, 393852, 404245, 64285,
    227994, 288788, 383740, 207077, 149631, 271789, 406713, 403243, 351772, 44423, 159635, 219146,
    224391, 74756, 153782, 274930, 198315, 227233, 291095, 376479, 406732, 318219, 275040, 129273,
    183058, 344968, 106286, 47516, 214659, 406743, 119798, 319770, 58823, 340828, 345311, 275567,
    406764, 120347, 378503, 227409, 406778, 241593, 90079, 66709, 302820, 280923, 59448, 23039,
    184096, 371230, 90284, 168879, 8751, 345554, 406528, 331240, 361865, 60254, 60277, 225386,
    322301, 207750, 353349, 382347, 388196, 406789, 278872, 277150, 406576, 405314, 319234,
    122698, 279114, 377226, 406806, 290799, 350812, 124306, 125117, 122717, 61316]
private theorem eq35 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-4, -1, 1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [49210, 126917, 111289, 43582, 100650, 26634, 66371, 34362, 34713, 69724, 69962, 26877, 26952,
    199193, 26975, 10382, 103040, 100799, 299147, 103079, 53480, 293643, 11450, 303683, 94334,
    42562, 103097, 69988, 10384, 148648, 103269, 10812, 236370, 327, 48500, 45210, 94111, 252742,
    49453, 35875, 271383, 150448, 35046, 104441, 168463, 28735, 70361, 125154, 163623, 116429,
    241250, 50935, 70893, 64759, 12300, 48593, 269896, 196084, 206230, 136613, 1210, 185750,
    220492, 185858, 189739, 350417, 96424, 222842, 82947, 50492, 279304, 151173, 40109, 201189,
    140240, 303647, 301824, 63748, 209176, 123370, 13376, 97648, 130663, 181654, 302366, 262009,
    128901, 46932, 166302, 140427, 62389, 31653, 123804, 175845, 97012, 56156, 132589, 164738,
    144426, 397960, 102655, 155145, 227426, 110928, 297075, 245870, 242271, 289601, 193057,
    177226, 235111, 359521, 308667]
private theorem eq36 : m35 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -1, 3) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [34317, 34377, 43582, 48454, 93978, 66780, 100650, 195206, 45162, 69620, 42543, 26920, 34402,
    198425, 109194, 303751, 192, 103097, 142047, 34713, 252742, 26877, 312115, 208481, 128490,
    160733, 199367, 293734, 100811, 217493, 34970, 150590, 266347, 142107, 186663, 236370, 78769,
    94853, 158369, 115882, 185750, 284635, 69988, 248853, 103269, 28055, 70843, 1342, 129789,
    280965, 52671, 11450, 220463, 311449, 288075, 103604, 55604, 82435, 236685, 126206, 337888,
    115618, 1557, 129983, 28365, 112566, 27962, 2307, 61824, 29410, 54780, 139385, 301886, 128644,
    12828, 52940, 222633, 270884, 35545, 13878, 186675, 2234, 284706, 95817, 101832, 71445,
    130490, 67453, 123370, 83062, 261589, 167437, 294543, 83270, 55767, 111637, 388292, 301910,
    218447, 123804, 140946, 252935, 404089, 293323, 406822, 119843, 58954, 242271, 307081, 264818,
    52032, 324649, 277169]
private theorem eq37 : m35 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -3, 1) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [49210, 111289, 43582, 100650, 69620, 26634, 208481, 66371, 42543, 26920, 293643, 327, 103105,
    252742, 192, 160733, 312115, 26877, 45210, 103097, 10384, 10812, 299145, 266347, 235270,
    217493, 78769, 11454, 48500, 303693, 11237, 103269, 11016, 115618, 271383, 150448, 280965,
    49453, 70893, 28055, 269896, 1405, 1342, 67123, 116429, 140427, 97080, 266858, 35046, 368552,
    35875, 39515, 136942, 70843, 95145, 180334, 124926, 136613, 112562, 66989, 112331, 11426,
    284635, 52940, 286944, 14825, 294214, 164021, 268261, 404022, 29655, 350417, 186675, 189339,
    279304, 284704, 229352, 96548, 209176, 81539, 31068, 316690, 29877, 130663, 393637, 181654,
    226898, 128901, 244266, 388292, 147733, 236685, 46932, 126206, 144288, 85210, 123804, 97012,
    186446, 82766, 117897, 31831, 397960, 102656, 349277, 404405, 119843, 341897, 51678, 242271,
    241693, 264818, 361088, 324649, 403870, 149833, 334450, 319250]
private theorem eq38 : m35 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -1, 1) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 24 30 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [126917, 34377, 26634, 66780, 45162, 34362, 48454, 69620, 42543, 26920, 94334, 199193, 34402,
    42562, 103097, 26877, 38958, 148648, 301594, 48500, 34713, 48881, 94111, 187501, 103040,
    293734, 100811, 142047, 208481, 103079, 53480, 10812, 142107, 94853, 217493, 115850, 222591,
    266347, 198425, 69988, 248853, 49453, 163837, 163789, 11450, 252742, 293911, 271383, 185750,
    136416, 64759, 320578, 220463, 39674, 29380, 247155, 116429, 286676, 152394, 46932, 140427,
    363923, 164271, 26824, 115582, 240980, 48593, 129983, 27521, 267678, 28721, 39895, 80996,
    223140, 286897, 54780, 272568, 200991, 104846, 284699, 35549, 185858, 189739, 186675, 55668,
    284706, 101832, 83019, 301838, 63748, 72102, 55707, 169967, 123370, 291009, 193706, 261589,
    137072, 181654, 31263, 194147, 55767, 111637, 16806, 85210, 62389, 123804, 152882, 171077,
    212425, 406836, 268860, 295359, 18844, 309589, 254091, 323482, 214150, 404351, 349277, 227426,
    297075, 245870, 51678, 242271, 307081, 238690, 225966, 293443, 405659, 319250]
private theorem eq39 : m35 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -3, 3) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [100622, 66314, 45162, 34377, 66780, 157765, 34402, 301594, 506, 282297, 78933, 139852, 260705,
    94334, 69776, 311020, 10173, 125499, 34713, 114840, 94371, 46037, 103079, 148, 293734, 94037,
    198425, 27291, 252740, 103040, 205455, 112106, 280299, 293750, 133, 38836, 100811, 277821,
    38958, 193348, 314899, 78905, 26928, 111539, 78850, 48500, 26824, 42845, 69988, 39228, 94853,
    95037, 248853, 228017, 208697, 53480, 115603, 115850, 293961, 187501, 142107, 317546, 49393,
    48484, 115582, 39205, 150574, 208476, 142047, 266404, 298967, 34734, 198467, 284611, 70509,
    3720, 303132, 11180, 1026, 291324, 280344, 53714, 222591, 45998, 293833, 136416, 266347,
    28494, 129983, 163837, 11486, 70584, 1291, 70809, 70961, 70708, 115873, 267678, 115720, 64759,
    45245, 28364, 44763, 11514, 71079, 220463, 228326, 152141, 12828, 169177, 270884, 159087,
    139049, 43114, 256054, 304303, 217725, 143197, 110106, 300106, 186708, 187162, 243859, 159277,
    241250, 4178, 70758, 104742, 129953, 1580, 48593, 150751, 293911, 290982, 35210, 1614, 1762,
    115767, 27521, 61735, 95515, 127407, 185750, 147438, 64397, 260092, 189642, 61824, 248877,
    103558, 200873, 165855, 39931, 13629, 271519, 52940, 200991, 104846, 28837, 222633, 222842,
    101832, 272666, 169941, 357161, 97686, 137072, 243825, 181654, 17877, 311611, 124726, 143924,
    194147, 244243, 280129, 126155, 65067, 40879, 40901, 335609, 143391, 300129, 171156, 48567,
    132274, 178182, 17350, 152882, 171050, 144426, 260840, 44600, 44679, 80589, 35217, 35235,
    95222, 63267, 150866, 161342, 160808, 38126, 70850, 79807, 37910, 49589, 158149, 1237, 130283,
    64811, 105314, 193947, 116611, 80996, 124548, 236417, 189952, 136949, 3800, 97367, 266698,
    286897, 130434, 293496, 81842, 166021, 222594, 113005, 50419, 405398, 29597, 177961, 249737,
    185851, 299415, 189236, 71336, 82117, 169251, 200220, 151173, 311131, 2234, 67178, 112704,
    163147, 14080, 167300, 14115, 82280, 217678, 43081, 150069, 243780, 71445, 30981, 357225,
    152190, 110068, 143101, 301838, 13328, 291587, 139436, 169967, 123370, 72164, 209607, 239657,
    97667, 397522, 286676, 291009, 193706, 177058, 140658, 40810, 181354, 102004, 163186, 97771,
    107392, 123736, 279359, 212328, 188344, 65414, 65430, 56340, 170075, 242372, 73480, 170345,
    300498, 193757, 166045, 166302, 105541, 40996, 82651, 82656, 131009, 62340, 278028, 30169,
    46523, 279925, 142418, 179561, 41174, 30226, 295067, 98136, 197509, 287464, 294900, 85113,
    393438, 262180, 218447, 123804, 83859, 29138, 175834, 137527, 36797, 244153, 199940, 17475,
    317716, 327338, 17535, 244412, 218603, 190669, 406856, 171466, 320745, 303326, 198833, 268860,
    118376, 171586, 65908, 309589, 390207, 271712, 404247, 64275, 288788, 389423, 149913, 242050,
    20675, 286728, 153811, 406452, 371994, 191644, 320292, 306151, 6982, 404322, 404351, 167782,
    293698, 367630, 231084, 395268, 214510, 220663, 162564, 183431, 283558, 390026, 7794, 172836,
    368733, 119775, 22009, 110796, 183618, 224961, 365265, 377621, 378503, 89827, 314050, 120458,
    128200, 342011, 248774, 402884, 297075, 173681, 245870, 406876, 324347, 324363, 23039, 23041,
    168871, 155541, 120781, 406655, 343261, 406893, 367901, 280868, 246005, 380075, 379680,
    134260, 406678, 406905, 134307, 265272, 307985, 92011, 146385, 238690, 228866, 234707, 406918,
    216987, 364342, 48017, 175310, 350877, 404780, 217081, 363702]
private theorem eq40 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-4, -3, 3) (0, 1, 1) c40
  = m40 := by decide +kernel
private noncomputable def c41 : List Nat := [9941]
private theorem eq41 : m40 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -5, 7) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [69620, 69645, 48454, 93978, 27140, 128490, 10493, 94915, 211439, 42543, 100759, 291498, 161794,
    186663, 80473, 94340, 303751, 115506, 70873, 158133, 79536, 208773, 11716, 12176, 236317,
    312115, 116429, 79060, 308852, 268479, 111859, 150590, 243306, 12560, 12585, 169987, 3148,
    392843, 261757, 390, 186644, 28474, 35854, 35028, 260948, 95497, 39526, 11157, 1381, 46125,
    270040, 11994, 291512, 136610, 112566, 63726, 95704, 376055, 29410, 236725, 222769, 111367,
    117412, 151302, 95568, 104899, 55668, 261392, 167348, 160934, 137026, 40145, 116858, 218240,
    72300, 406670, 45507, 83270, 16613, 125882, 3155, 315037, 335660, 368329, 218617, 32053,
    404074, 57442, 36987, 290450, 376479, 183126, 371230, 242271, 52032, 406937, 324649]
private theorem eq42 : m40 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -7, 5) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [69603, 298897, 126917, 260642, 34362, 100759, 27781, 26634, 110, 42562, 48454, 42543, 79370,
    161794, 53513, 11716, 357145, 63098, 10493, 390, 26877, 94111, 109995, 279284, 199193, 112566,
    163789, 79348, 308852, 268479, 129789, 311449, 73353, 53097, 392843, 38875, 129441, 35854,
    260948, 95497, 270040, 158133, 271383, 222043, 211588, 95568, 377883, 82077, 55668, 169203,
    167348, 63748, 72102, 40145, 116858, 130740, 84577, 44259, 346051, 3148, 140768, 131242,
    364131, 242271, 225765]
private theorem eq43 : m40 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -5, 5) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 24 30 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [9941]
private theorem eq44 : m40 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-8, -7, 7) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R03.flagTab = true := by decide +kernel

private theorem done2 : Certified 23 29 dirs23 dirs29 (1,2,4) (-4,3,3) (0,1,1) R03.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq2
    sp2
private theorem done3 : Certified 23 29 dirs23 dirs29 (1,2,4) (-4,1,1) (0,1,1) R03.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (1,2,4) (-4,3,1) (0,1,1) R03.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (1,2,4) (-4,1,3) (0,1,1) R03.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done1 : Certified 23 29 dirs23 dirs29 (1,2,4) (-2,1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-1,-1) (0,1,1) R03.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-3,-3) (0,1,1) R03.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-1,-3) (0,1,1) R03.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-3,-1) (0,1,1) R03.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (1,2,4) (-4,-1,-1) (0,1,1) R03.union m6 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-5,-5) (0,1,1) R03.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-7,-7) (0,1,1) R03.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-5,-7) (0,1,1) R03.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-7,-5) (0,1,1) R03.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (1,2,4) (-4,-3,-3) (0,1,1) R03.union m6 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-1,-5) (0,1,1) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-3,-7) (0,1,1) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-1,-7) (0,1,1) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-3,-5) (0,1,1) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (1,2,4) (-4,-1,-3) (0,1,1) R03.union m6 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-5,-1) (0,1,1) R03.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-7,-3) (0,1,1) R03.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-5,-3) (0,1,1) R03.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-7,-1) (0,1,1) R03.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done22 : Certified 23 29 dirs23 dirs29 (1,2,4) (-4,-3,-1) (0,1,1) R03.union m6 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 23 29 dirs23 dirs29 (1,2,4) (-2,-1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done27 : Certified 23 29 dirs23 dirs29 (1,2,4) (-2,1,-1) (0,1,1) R03.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done29 : Certified 23 29 dirs23 dirs29 (1,2,4) (-4,-1,3) (0,1,1) R03.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done31 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-5,3) (0,1,1) R03.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-7,1) (0,1,1) R03.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-5,1) (0,1,1) R03.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-7,3) (0,1,1) R03.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done30 : Certified 23 29 dirs23 dirs29 (1,2,4) (-4,-3,1) (0,1,1) R03.union m28 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-1,3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-3,1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-1,1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-3,3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done35 : Certified 23 29 dirs23 dirs29 (1,2,4) (-4,-1,1) (0,1,1) R03.union m28 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-5,7) (0,1,1) R03.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-7,5) (0,1,1) R03.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done43 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-5,5) (0,1,1) R03.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 23 29 dirs23 dirs29 (1,2,4) (-8,-7,7) (0,1,1) R03.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done40 : Certified 23 29 dirs23 dirs29 (1,2,4) (-4,-3,3) (0,1,1) R03.union m28 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done28 : Certified 23 29 dirs23 dirs29 (1,2,4) (-2,-1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done35 done40
private theorem done0 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,0,0) (0,1,1) R03.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6
    done27 done28

theorem complete : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,0,0) (0,1,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo8.R03.NegX
