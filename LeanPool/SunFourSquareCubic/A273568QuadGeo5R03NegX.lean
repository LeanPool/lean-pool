/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R03Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R03.NegX
/-- Packed bitset 0 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask0 : Nat := sunMask% [
  "bbfffbb9ff9dg13/bffbf99ff99f9ff9d99fff9ddffdf9bff9999ffbbb9ff9fdffffd99ffbf99ff9f99ff9",
  "fffff99g12/9dff9dfb3fb3f15f15g19/3ff11f13f539f9f11d15fff931f11991f13911f1fd55ff59f9ff9",
  "b73f3fffffffbf1f19b11f11ffffff911f11fb3f33g18/91df17933f53f13f11999f9991ff1ff31f15911f",
  "53911f1fffffff999fb9911f15d99f9f9f1f11f11f51f77f77911f11fb7f77f11f5g13/d99f51f33f73f1f",
  "ff1d99fd9d15f7fd31f51ffffffd11f5fd55ff5d99ffbdf9fd9f33f77df1f5fd11f51fffffffb3f73bbbf3",
  "3f91f15g12/919f1191ff1ff3ff59b39f11f55f5f931f11931f1fd91f3fff7f77999fb9911f11951f15bf7",
  "ff3935f19f77f7ff57f55bf3fb3b3ff37g12/d1ff51917f11f1ff13b3bf33915f1f931f11d55f57b33f3ff",
  "5df77bfbfbb91ff11911f95df5f55911f11f77ff7d5ff55ff7f77f55f57g13/5df55d57f55fddfdddfdf55",
  "f77f7fd75f75d55f57d55f5fd55f75dddffdd5df55f55f55df5f57d55f57f77f77ffffffbffffbff5ff5g1",
  "2/9fdff1bf7ff3ff5ff99fdff3dg11/9f5ff39f5fffdf7ff59ffff9bf5ff9ff5ff59f5ff1ff5ff1ff7ff7b",
  "ffff1bb7fbfb95f1g13/91df1f917f1ff15f3f91df1fb7ff3fffffff915f1f915f1fd55f7fb9dfbfff5f1f",
  "915f1f9f5f1f915f1ff77fffffffffbfff33bfff15g12/9fff9b9fff51ffff9fbfff119fff1ffffff3bfff",
  "339fffffdffff5bfffbb9fff119fff759fff119fff11ffff77g12/b9ff9dg13/19f15b13ff1f53f11b19f1",
  "fb15f3ff75f55b11f13b99fbg13/b11ff1g12/b11f13f77f77bf1f31bfbf33b9bf9g13/99bf99953f11fff",
  "ffff1bf11917f5ff33f5f953f53913fffd57ff5fffffff3bf33d57f559f3f11913f11ffffffd57f55fffff",
  "ff91ff5g12/b99ff19d3ff1fb3ff3b9dff19f5fff9b1ff1991ff3bb3fffdd5ff7fd9ff9991ff1993ff5fff",
  "fff991ff1ff7ff7bb3ff3bbff33b5ff17g12/91ff139fff13f1fff397ff139fff1f93ff13b3ff3399ff9fd",
  "5ff77ffffff9dff9bg10/17bfffbff7ff7799ff13bbbfbbb99f9dg12/999fbdddffddfddfdd999f99ffdf9",
  "fbbbfbfdddfdf999f9fffdffddf9fb999ff99f99f9dffffffbbbfbbffffff999f99bb3f33f11f15g12/939",
  "f19ffffffff1f91919f53915f1fd3ff1191ff93911f1fffffff9d9fb9ffffff911f159f1ff1b11f31fffff",
  "ff11f11bf3ffff55g15/b19fffb13ffff11fff919fff935fff971fff913fff959fffd55fff999fffb33fff",
  "91bfff9f1fff915ffff77fff911fffbb3ff7b13ff5g12/9f9fff913ff5f31ff5d19fffb15fffb33ff7911f",
  "f7f11fffd55ff59b9ffdd55ff5911ff59f1ff5931ff5f77ff791fff5fb3f7fff5f75g13/19f51d13f59f31",
  "f71d19f51d15f5fd71f71d1ff53d11f5fd55f7dd9fff9ffffffd91f55df9ff1fffffff7ff77d39f51fb3f7",
  "3bb3ff7g12/9b9fdbbb3f73fb1f57ffffff9bdfdfdf1f539b1f53ffffffdf5f779b9ffb9f1f53ffffff9f1",
  "fff9b1f53ff7f779b1ff3g24/999f31f3ff33f11f3f919f39d15f3fd31f31915f33f99fbfd55f7f999fb99",
  "11f3991ff35df5f759f1f31f77f77d1ff31ff7ff7f77f77g14/df57f5ff57f55f57f5df77f55f5ff75ff7d",
  "fdfdfd55f5fdf5ff7ffffffd55f57f77f77df5f5fd55fd7f7ff7fd5df57fb3f73b33f77g12/919ff1913ff",
  "1f11f53919f5fb37f7fb31f51b3ff73f93f5fd55f75d99ff9ffffffd55f55df5f55911ffff7ff77d91f51b",
  "b7f33bf3f3g13/91bf39f13f39f13f3195bf3191ff3f93bff1993f33f13f7ffdfffd99bff9913ff1913f35",
  "9f3f3191ff31f77f77fdfffd"]

/-- Packed bitset 1 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask1 : Nat := sunMask% [
  "bbfffbb9ff9dg12/bbffbf99ff99f9ff9d99fff9ddffdf9bff9999ffbbb9ff9fdffffd99ffbf99ff9f99ff",
  "9fffff99g12/9dff9dbb3f33f15f15g19/3ff11f13f539f9f11915fff931f11911f13911f1fd55f759f9ff",
  "9b73f3fffffffbf1f11b11f11ffffff911f11bb3f33g18/91df17933f53f13f11999f9991ff1ff31f15911",
  "f53911f1fffffff999fb9911f15999f9f9f1f11b11f51f77f77911f11fb7f77f11f5g13/d19f51f33f73f1",
  "fff1d99fd9d15f7fd31f51ffffffd11f5fd55ff5d99ffbdf9fd9f33f77df1f5fd11f51fffffff33f73bb3f",
  "33b11f15g12/919f1191ff1ff3ff51b39f11f55f5f931f11931f1f911f3fff7f77999fb9911f11951f15bf",
  "7ff3935f11f77f7ff57f55bf3f33b3ff37g12/91ff51917f11f1ff13b3bf33915f1f931f11d55f57b33f3f",
  "f55f77bfbfbb91ff11911f15df5f55911f11f77ff7d5ff55ff7f77f55f57g13/5df55d57f55fddfdddfdf5",
  "5f77f7fd75f75d55f57d55f5fd55f75dddffdd55f55f55f55df5f57d55f57f77f77ffffffbffffbbf5ff5g",
  "12/9fdff1bf7ff3ff5ff19fdff39g11/9f5ff39f5fffdf7ff59ffff9bf5ff1ff5ff59f5ff1ff5ff1ff7ff7",
  "bffff1bb7f3fb15f1g13/91df1f917f1ff15f3f91df1fb77f3fffffff915f1f915f1fd55f7fb9dfbfff5f1",
  "f915f1f9f5f1f915f1ff77fffffffffbfff33bfff15g12/9fff9b9fff51ffff9fbfff119fff1ffffff3bff",
  "f339fffffdffff5bfffbb9fff119fff759fff119fff11ffff77g12/b9ff9dg12/b19f15b13ff1f53f11b19",
  "f1fb15f3ff75f55b11f13b99fbg13/b11ff1g12/b11f13f77f77bf1f31bf3f33b9bf9g13/99bf99913f11f",
  "ffffff1bf11917f5ff33f5f953f53913fffd57ff5fffffff33f33d57f559f3f11913f11ffffffd57f55fff",
  "fffb91ff5g12/b99ff1993ff1fb3ff3b9dff19f5fff9b1ff1991ff3bb3fffdd5ff7fd9ff9991ff1993ff5f",
  "fffff991ff1ff7ff7bb3ff3bbff33b1ff17g12/91ff139fff13f1fff397ff139fff1f93ff13b3ff3399ff9",
  "fd5ff77ffffff9dff9bg10/17bfffbff7ff7791ff13bbbfbbb99f9dg12/999fbdddffddfddfdd999f99ffd",
  "f9fbbbfbfdddfdf999f9fffdffd9f9fb999ff99f99f9dffffffbbbfbbffffff999f99bb3f33f11f15g12/9",
  "39f11ffffffff1f11919f53915f1f93ff1191ff13911f1fffffff9d9fb9ffffff911f159f1ff1b11f31fff",
  "ffff11f11bb3ffff55g15/b19fffb13ffff11fff919fff935fff971fff913fff951fffd55fff999fffb33f",
  "ff913fff9f1fff915ffff77fff911fffbb3ff7b13ff5g12/9f9fff913ff5f31ff5919fffb15fffb33ff791",
  "1ff7f11fffd55ff59b9ffdd55ff5911ff59f1ff5931ff5f77ff791fff5fb3f7fff5f75g13/19f51d13f51f",
  "31f71d19f51d15f5fd71f71d1ff53d11f5fd55f75d9fff9ffffffd11f55df1ff1fffffff7ff77d31f51fb3",
  "f73bb3ff7g12/9b9fdbbb3f73fb1f57ffffff9bdfdf9f1f539b1f53ffffffdf5f779b9ffb9f1f53ffffff9",
  "f1fff9b1f53ff7f779b1ff3g24/919f31f3ff33f11f3f919f31915f3f931f31915f33f99fbfd55f7f999fb",
  "9911f3191ff35df5f759f1f31f77f7791ff31ff7f77f77f77g14/df57f5ff57f55f57f5df77f55f5ff75ff",
  "7dfdfdfd55f5fdf5f77ffffffd55f57f77f77df5f57d55f57f7ff7fd55f57fb3f73b33f77g12/919ff1913",
  "ff1f11f53919f5fb37f7fb31f51b3ff73f13f5fd55f75999ff9ffffffd55f55df5f55911ffff7ff77911f5",
  "1bb7f33bf3f3g13/91bf31f13f31f13f3195bf3191ff3f933ff1913f33f13f7ffdfffd99bff9913ff1913f",
  "359f3f3191ff31f77f77fdfffd"]

/-- Packed bitset 2 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask2 : Nat := sunMask% [
  "ffffffaffff9ffefafffafaacdffcd8faf89ffffffcdafc8fdef88g12/9daffccdafac9daf8ccdefee8daf",
  "8adfffddbfbfbb9fef88ffff99ffffffa8f9f9ffffffa8bb88f0f109affbc8f0f188e8b988f07508ffffff",
  "3035fe32330860312cff3308647f6fa8f9086f7f6ea2332a26310822310bg13/6666ebaaaafffffff9fa89",
  "810f08858e048f86808fffffff0f4f8ffffffd0202c36232a54f47effffff5f6c6cf22f6af66008122009f",
  "fffffeeeefff222aeaaaaaa22f32bafaaaa2af2af6a2a2af6766effffff3236fa33333b636f2e2e2baa7e6",
  "66ea22aaafffffff6f66ef6222a2af26bffffffc8f8fdf333ff88b8ff80f1fd8fbffc90f0fcea32fef4f0f",
  "cffffffb236fe90f0fcc030fc9f3ffddff5ff84b8fcef7efef272feffffff8230fdg126/a8eaf9f2226ea8",
  "b98864f54defecde20f088fffffff06008ffffff3026f838a008f0206effffff74f46effffff6f6e4ca222",
  "2aa62808g13/9eafbff222ef9aea8f1f339ffaaa8f5f6fcf92f2af96628fffffff566fcf1a228f122fcf52",
  "328f5666ef12a29ff6e6cff666ef7232ff32229g13/bf2af99f8ca11f10f9ff88a31f0caddfcfef1f08aff",
  "ffff11fcfa75fc4ef1f02e15f10a55f46e91f82adffcfeb3f22a17f10a13f10fffffff88edfdff73ff88fd",
  "c800f1f98fe9f898f9cf586fc8fa63eaffffff3267fa1065c84061ef8f61c94665ee9179d95f7dfda763ea",
  "4663ca2273ebg126/b9f9fbf2663ea8aaa840f1f9afafaa11f199c9aaf8f0600cffffff546ffd122f1840a",
  "42c042f8844656ec468084f6cece2322afe20f8022009fffffff8e8f9fa32aeffffff22ff2b9fb9b9fffff",
  "f4828a9ff6028ffffff10a4f8f2223b55313d04212844e47e9f28f84f6c6ca2222b466f6c46646fffffffa",
  "eeafbffaaae8cae888dfb8d9fbf888ffa9accaaa8fcea88fffffffeaefadcaa88eebaaeg12/cceecdcfeec",
  "caebaaa9fbbf98eaac9ffffff8ae8fffaaabeffffff02f919cfb89802fc984e7c5cg12/122cf8162818caa",
  "8bc06291a466c7ec66c5cef6e7ea2ff3aff6c5d062d19g13/6666edcecdc55f54dffffffd4f4cc7c64ecf6",
  "f44cffffff7565fc55664e546ffc54656c5f646ed46f4c7f6ffef66f6e56646c5664cfffffff8fecf9f226",
  "6e88accf00f5498fadd904fcc8fffffff0654fffffffb326fa142448c0246c04254c666e6ea26e7a4f6c4c",
  "a226fabeaeef8aaccdffffff8cf9f9ff63ae88af8f80f10d8fa88888f8884ff108f0f089ffffff5064f914",
  "2048cf202c14218f4c66eef02f484f6c4ce2222a16210ag132/98edfdfaabaec8a9888cf9998fb9c88ff98",
  "8c8a98cf9f98cffffff9fbff998f98fd8a9ac9cb988fcedee88e998ffffffaabbaa8faf888abda9fffffff",
  "fe9f9ffffffafad896ffd4dafa989ffffff6f3119ffe989ffffff3f27ff3f2129ffffffff21097ff56faf2",
  "d096f6d4daf632baf21496ff76fffffffaeeffbf6ff2efffffff4ff49ffffcc04ff8f4c2f08f46f0afffff",
  "f9cafff54aff8cfafacffffff54ef6ea6af3a4f6ffdffffff062f98272f2fffffffbbfbf9f33f3fbbbbbb1",
  "1f319bfbbbb17f399593319f577dfffffff373ffb113719ffffff553f1955777f91bbf9ff7f7dbbf33b173",
  "3fdf3b319ffffff88eff9f32ffef8aff811ff198faf8844ffcc682f08f0ff48ffffff99bfff112f08f02f2",
  "c26fffa446f6f802f284f6ffce22f2f062f08222f2b"]

/-- Packed bitset 3 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask3 : Nat := sunMask% [
  "ffffff8ffff9ffafafffafaacdffcd8faf89ffffffcdaf88fdef88g12/9daff8cdafac9daf88cdefee8daf",
  "88dfffddbfbfbb9faf88ffff99ffffffa8f9f9ffffffa8b988f0f109aff988f0f188e8b988f07108ffffff",
  "3035f830310860312cff3108647f6fa0f9086f7f6ea2332a263108223109g13/6666ebaaaafffffff9fa89",
  "810f088582008f06008fffffff0f4f8ffffff50202c36232a54f47effffff5f6c4cb22f2af62008122009f",
  "fffffeeeefff2222eaaaaaa22f32bafaaaa22f2af6a222af6766effffff3236fa33333b632f2e26232a766",
  "66ea22a2afffffff6f66ef6222a22f22bffffff88f8fdf333ff88b8ff80f1fd8fbffc80f0fcea32fef070f",
  "cffffffb236fe90f0fcc030fc9f3ffddff5ff8038fcef7efef232feffffff8230fdg126/a8e8f9f2222ea8",
  "b98864f54defecdc20f088fffffff06008ffffff3024f8302008f0202cffffff74f46effffff6f6c4ca222",
  "2a262008g13/9eaf9ff222ef9aaa8f1f339ffaaa8f5f6fcf92f28f16228fffffff566fcf12228f122fcf52",
  "328f5666ef12a29ff6e6cf7666ef7232ff32229g13/3f22f99f88a11f10f9ff88a11f08addfcfef1f00aff",
  "ffff11f4fa55f44ef1f02e15f10a55f46e91f80adffcfeb3f22a17f10a13f10bffffff88e9f9ff73ff88f9",
  "c800f1f98fe9f888f9cf486fc8f263eaffffff3267fa1061c84061ed0f61c94465ee9179d95f7dfda363ea",
  "0661c82273ebg126/99f9f9f2223e88a88800f1f9afafaa11f199c9a8f8f06008ffffff546ffd102f18402",
  "02c042f0844656e8028084f6c4ca2322af620f8022009fffffff8e8f9f2322effffff22ff2b9fb9b9fffff",
  "f482029ff6028ffffff1024f8f2223b51313d04212844647e9f28f84f6c6ca2222b466f6c46646fffffffa",
  "eeafbffaaae8caa888dfb898fbf888ffa98ccaa88fcea88fffffffeaefa9caa88eebaaeg12/cceecdcfeec",
  "caebaaa9fbbf98eaa89ffffff8ae8fffaaabeffffff02f9198fb89802f8984e7c5cg12/122cf8122818caa",
  "8bc062918466c7ec66c5c6f6e7ea2ff3aff6c5d022919g13/6666edcecdc55f54dffffff54f4cc5c644cf4",
  "f44cffffff5565fc55644c546ffc54654c5f646ed46f4c5f6ffcf66f6e56644c56644dffffff8fecf9f226",
  "6e88accf00f5498fadd900f4c8fffffff0654fffffff3326fa10244840246c04254866666ea22e7a4f6c4c",
  "a226fabeaeef8aacc9ffffff88f9f9ff232e88af8f00f1098fa88888f8884ff108f0f009ffffff1024f910",
  "20084f202c14210f44646ef02f084f6c4ca2222a162108g132/88e9f9faabae88a98888f9998fb9888ff98",
  "8c8a988f9f988ffffff9fbff998f98fd8a9ac9cb988fcedee88a998ffffffaabbaa8faf888ab989fffffff",
  "fe9f9ffffffafa9896ff54dafa989ffffff6f3119ffe989ffffff3f27ff3f2109ffffffff21097ff56faf2",
  "9096f6d4daf232b2f21096ff76fffffffaeeffbf6ff2efffffff4ff09ffffcc04ff8f4c2f08f46f08fffff",
  "f9cafff142ff8cfafacffffff546f6ea62f3a4f6ffdffffff062f18272f2fffffff99fbf9f33f3fbbbbbb1",
  "1f319bfbbbb11f399593319f5775fffffff333ffb113319ffffff153f1955777f913bf9ff7f5db3f33b173",
  "3f9f33319ffffff88eff9f32ffef8aff811ff198faf8844ffcc482f08f0ff08ffffff99bfff112f08f02f2",
  "c26fffa446f6f802f084f6ffca22f2f062f08222f2b"]

/-- Packed bitset 4 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask4 : Nat := sunMask% [
  "g25/dffcfffffcffffffffdffeg20/dfffefdffeffdffcefffffffdff8eg16/8effff9g10/9fdg16/09fff",
  "ffafff188fffdcg16/5fffff74efff56cfff3c8ffff6ffff9fcffff6g10/98ffff50bg34/bbf1ff99fdf55",
  "g14/5f5f9g13/7f3bbf7ff7g14/bfffffffbbbf3f71g35/aag10/eg14/7f7faf3f3bbfffffefffbaafffff",
  "ffbfbaeg15/bbg14/bfbg15/3g11/3fbfeg19/7fffefbfbfef7g41/3g158/deg25/7f7fffffd4effffeeff",
  "fffff7ff6eg10/4df7f7fffffdceg13/9g17/3f339ffffbaf5f7fcfdff7g14/df7fdf3f33af5f7fcf5f3b8",
  "f7ff7ff9fbb9ffff7dfff7fffffbbff3f7f9g25/1f30ffffffff5ffcffdg17/5fffff5ff4ff5f76ff5f3ff",
  "ffff6ffbfbag10/3fffffb8ff3f70ffffffffbfffdg13/3f3fbfffff8fbf9cfffffeg14/7f7fafbf5dffff",
  "5effff1c9f7ffeffbf9fbfffdfdf7f3fffffbcaf3f7fbg129/bg17/bg11/bbbg28/3ag10/aafffffffffba",
  "bffffeffffbg39/7ffffffffb9fffffffdfdeg14/5f5f8f7f3fbf5fffff5f5ecf7fffffff9f8fffdeg11/e",
  "cf7f5eg26/dffcdffffccffffdefdffeg18/effffdfffffeeg13/dffffffffcdg11/dffffddfffffffbf9g",
  "15/bf9fdfffffef3fdf8fffdg25/bfffdfcf7fffaf7fffefffffefffffff3g13/dfdg25/7ff4dfffffff5f",
  "5ccfdf5g15/5f5fcf7f76efffffffdfdfdffff6efdffecfffffff7fffffffdecf7ffdg10/dg15/dfdebfff",
  "fdbf5fdcag19/7f7fafdfdcaf7f57ff5fffeffffeefffffafffdcff7ffffffffeffffddffffffffdfffdg1",
  "3/dffcdffff8df9ff8cffffdg14/dfffffdffcfffffecfdff8fffffeef9ffccffffddg10/ceg133/9fffdg",
  "13/dfff9ffffcfffffc8fdffcg23/cffdfffdfdffcffffffef9fff8g19/bffe9fffffffff9fdg15/d5dfff",
  "fddfffffffff7g24/3bfffffffff199ffff7ffffdb9fffd5dfffffffff9d9fff77g26/dfffbfffffcfdg23",
  "/dfffffdfffbfffffcg23/dg25/bfbfdg13/1f7fffffffff7fffbfdf7g21/3fffbfffffff5fff9f7g17/bf",
  "3fffffbfdf7f7fdg25/9ff9fffff8afdffcefdffcg14/dfffff9ff8ffdfffefffffaffffeff9ffaaffffff",
  "fbfffffffffbffffef"]

/-- Packed bitset 5 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask5 : Nat := sunMask% [
  "g25/dffdg50/dffdg11/bg34/9g35/dg17/5g17/3ddffff7g11/7g16/71bg43/dg35/7f3bg100/7fff7g12",
  "1/bg297/9g17/bf33g17/7g14/df7fffbfbbffffffff5f3bff7ff7ffdffffffff7g14/3f7g63/dfffff5ff",
  "5ffffffff5g14/bg20/3f71ffffffffbg17/bf7g33/7fffbfbfddg10/5dff7g13/dg15/3fffbg129/bg60/",
  "3bg10/bg98/7f5fff7fbfbfffffff5fdfdf7fffffffdf9fffdg15/7f7g27/dffdg14/dg56/dg18/dffffff",
  "fbf9g15/bf9fdg55/7g33/dg28/5dg13/dg17/5f5fdffff7ffffffffdfffdffff7g26/7ffdg30/bg35/bff",
  "fffbg23/bg22/dg83/dg11/ddffffdg146/bg17/dfff9g49/dg11/dfff9g19/bfff9fffffffff9g19/dg51",
  "/1fdfffffffffdg23/7g27/dg35/dg65/bfbg15/bg17/df7g21/3fffbfffffff5fffdg31/7f7fdg25/9ffb",
  "g14/dg23/9g23/dffbbg24/"]

/-- Packed bitset 6 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask6 : Nat := sunMask% [
  "g28/cfffffcffffffffdffeg32/dffeg65/09fffffbg10/cg35/edffff6g11/eg17/0bg34/bbfffffffdff",
  "dg14/5g23/7g29/bffbg396/eg52/6eg10/eff7g41/bff3fffffbg11/7g14/dg17/5fffff7ff7g26/3g32/",
  "0g14/dg17/5g17/5g14/ag20/3ff0ffffffffbg17/bfffbfffffcg10/eg18/ag17/dffffeffffffbfffffd",
  "g283/7g17/dg17/7g17/5ffeff7fffffffff8ffffeg14/7ffeg29/efffffeffffffffdffeg18/eg34/cg17",
  "/dg146/7ff4g32/5fffdg13/dg14/ecfffffff7g11/7ffdg30/bffffdg30/ag17/effffeefffffag53/dff",
  "fffdg10/dg35/efffffeeffffccffffdg146/9g17/dfffdffffeffffffffdffeg32/dfffffffffefffffcg",
  "19/bfffdg29/dg53/dg11/9g49/dg35/dg65/bg17/bg17/dg35/dfffdg35/dg25/9ff9fffffcafffffffdf",
  "fcg48/ag22/ef"]

/-- Packed bitset 7 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask7 : Nat := sunMask% [
  "g44/bg23/bg43/bg13/bffbfbffffffbbbbfbf9f119g13/dfdfffff5dffffffffdf5g10/b3fffffffffdff",
  "7ffffd5fffff7g16/1fbg138/bbbbbbfff33g14/bfbbffff7ffffffffbff7ffbbbbbbg19/7g17/7bf3ffbf",
  "3g23/bg23/3g14/bff7ffbffbg47/3g140/bbbbbbg25/bfbbffffffffbfffbbbbbbbg36/bfbfbg14/bg11/",
  "bbfbffbf33g20/9g11/df7fff9bbbffffbfffffffff5ff7g11/7ffffffff7ff3ff7f7g20/bffbfbg25/dff",
  "9fffffff9ffffbfdffdffffbffffffffdfff7fd7g16/dffffff3f3ffffffffbg11/bffffffbf1g15/bffff",
  "fbfbffffffffb3ffffbbfddffff1ffffffffd7fffff7fffffffdfffffffff7fffff3f3g128/bffffbfffff",
  "fffbfbbfff5fdg22/5g13/bfff99dff5ffffffffdfff7g10/dg10/bffffffdf9g25/bg18/b9fffff1fffff",
  "fff93f5f9fbbbbg13/d5ffffdffdfdfffdffffffffd7fffffff5g27/dffdg14/dg23/dfffdg18/dfffffff",
  "ffdfffffffdg17/bbfbg36/7g27/b9fdfffffff7ff7fd7fd5dg21/dfdg126/bffffbffffffbfbffffffffb",
  "g22/7fffffffbffffbbffffbdfbg19/7g13/bfbg36/55g17/7fffffdg10/dg11/5fdg13/7ffdfffff5ffff",
  "ffff7ff7g133/bbg11/bbffbfffff9g13/9bffff9g15/9b9ffffdfbg15/dffffdg23/9g11/bffffffbffff",
  "bffff5dg15/3g14/bfffffbffbg18/7ffffd5ffffd5fffffffbfff7ffff7g27/dfffdg19/5g11/dfffffff",
  "ffdfffffdfffffff5fffff7g23/7g11/bfbfbffffffbbfbfbfbfbfbg36/b9fff9g12/ddg22/97fffff3f3f",
  "9fffffffbg12/bffbf9ffbg14/dffffffff5g14/9bg25/7g15/bf3fffffff"]

/-- Packed bitset 8 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask8 : Nat := sunMask% [
  "g44/bg84/bfbfffffffbbbfbg21/dfffff5g11/5g53/7g173/7g11/7g77/bg23/bg213/bbbbbg41/bg61/b",
  "g11/bbfbffbf33g20/dg11/df7g21/5ff7g11/7g14/7f7g23/bg27/dffdg35/7g26/3f7g27/bf5g15/bg17",
  "/3g23/7g13/dg15/3f7g133/bffffffffbfbbg28/7g35/7g82/5fffffffff7f5f9g19/5fffffffdfdg21/7",
  "g27/dffdg14/dg56/dg26/bfbg75/7fffffffdg25/dg131/bffffffffbffffffffbg64/7g71/7fffffdg41",
  "/dfffff5g146/bg11/bbffbfffff9g19/dg45/dg35/bg11/bfffffdg15/7g47/dg23/7g27/dfffdg19/5g1",
  "1/dg23/5g29/7g11/bfbfffffffffbfbfbfbg59/dg29/3f7f9fffffffbg12/bffbf9ffbg14/dffffffff5g",
  "41/7g25/"]

/-- Packed bitset 9 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask9 : Nat := sunMask% [
  "g44/bg23/bg57/bffbffffffffbbbbg21/dfffffff7g11/7g21/dg172/bbbbbbg19/bfbbffff7ffffffffb",
  "ff7ffbbbbbbg43/bf7g23/bg23/bg14/bfffffbffbg188/bbbbbbg41/bbbbbbbg68/bfbffffb3g20/dg11/",
  "dffffffbbbg14/5g14/7g14/7g22/bffbfbg25/dffdfffffff9ffffbfdffdg13/dfffffd7g23/3f7ffffff",
  "ffbg11/bffffffbf1g15/bg16/b3ffffbbfddg20/7g23/3f7g142/bfbbfff5g24/5g17/9bg16/7g56/bg25",
  "/5ffffffff93f5fbfbbbbg13/d5ffffdffdg23/7g27/dffdg14/dg46/dg35/bbfbg36/7g38/7ff7fd7fd5g",
  "151/bffffbffffffbg10/bg22/7fffffffbfffffbffffbg22/7g116/7g177/bg36/bg64/bffffffbffffbg",
  "21/7g14/bfffffbg26/dg23/7g27/dg23/5g11/dg23/5fffff7g23/7g11/bfbffffffffbbfbfbfbfbfbg36",
  "/bbg16/ddg33/bfffffffbg12/bffbf9ffbg14/dffffffff5g14/9bg25/7g25/"]

/-- Packed bitset 10 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask10 : Nat := sunMask% [
  "g44/bg23/bg57/bffbffffffffbbbbg23/dfffff5g11/5g29/dg23/7g140/bbbbbbfff33g14/bfbbffff7f",
  "fffffffbfffffbbbbbbg37/7bg30/bg23/bg14/bfffffbffbg47/bg140/bbbbbbg41/bbbbbbbg38/bg36/3",
  "3g32/df7ffffbbbg14/5ff7g20/7fffff7f7g20/bffbfbg25/dffdfffffffbffffbfdg16/dfffffd7g23/3",
  "f3ffffffffbg11/bffffffbf5g15/bg16/bbffffbbfdg45/bg130/bg13/bfbbfff5g24/5g13/bfffbbg12/",
  "dfff7g21/bg60/5ffffffff93f5fffbbbg14/d5ffffdffdg15/7fffffff7g27/dffdg14/dg23/dg22/dg35",
  "/bffbg80/dffdg152/bffffbffffffbfbffffffffbg30/bfffffbffffbg22/7g15/bg255/bg22/bg14/bg2",
  "0/bbg64/bffffffbffffbffff5g16/3g14/bfffffbg21/7ffffddg50/dg23/5g11/dg23/5fffff7g35/bfb",
  "fbffffffbbfffbg42/bbg47/bfbfbfffffffbg12/bffbf9ffbg14/dffffffff5g14/9bg25/7g15/bffffff",
  "fff"]

/-- Packed bitset 11 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask11 : Nat := sunMask% [
  "g126/bffffbffffffbbfffffbfff9g261/7g11/7g27/7g25/7g23/bg23/3g71/7g141/bfbbbg25/bfbffff",
  "fffffbfffbg61/bg11/bffbffbf33g20/9g11/df7g21/5ff7g11/7g14/7f7g20/bffbg38/9g23/dffffff7",
  "g23/3f7ffffffffbg11/bffffffbf1g15/bfffffbfbffffffffb3g23/7fffff7fffffffdg15/3f7g128/bg",
  "15/bbfffffdg22/5g31/dfff7g30/dg25/bg25/1ffffffffb3f5f9g19/5fffffffdfdfffdg17/5g27/dffd",
  "g14/dg46/dg35/bbfbg75/7ff7fd7fd5g22/dfdg126/bffffbffffffbg10/bg22/7fffffffbg33/7g71/7g",
  "44/7ffdfffff7g145/bbg21/dg13/dfffff9g45/dg35/bffffffbffffbfffffdg30/bg32/dg23/7g27/dff",
  "fdg19/5g11/dg23/5fffff7g23/7g11/bfbffffffffbbfbfbfbg58/ddg31/7fffffffffbg15/bf9ffbg14/",
  "dg50/7g25/"]

/-- Packed bitset 12 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask12 : Nat := sunMask% [
  "g16/bfffbfbffdffdg20/dffdg15/bffffffffdfdffdffffffffdffdffffffdg17/dffffffbff9fbffffff",
  "bfbbfbg21/dfffffdg11/dg17/bfdfffffffffdfdg21/bfbg18/bbbbbg19/ddffffffffdg19/dffffdfffb",
  "bg13/dffffdg33/bbfbbbbbbfffbbg36/bbbbbbbg38/bg24/bg44/bfffffbffbg47/bg128/bffffbfffbff",
  "bbbbbbg41/bbbbbbbg38/bg16/9fffffffbbffffffffbfbbg20/dg11/dfffff9bbbffffffffdfbbffdffff",
  "fdg23/bfbg18/bfbffbfbg25/dffdfffffff9ffffbfdffdg11/dfdfffffddffffdg17/dbfbffffffffb9fd",
  "ffffffffbbfffbf9fdg15/dg16/bbfffbb9fddbfffdfffffddg13/dffdg15/bfffbg126/bbfbfbffffffbb",
  "bfbbg42/bfffbbg38/bg18/9fbfffbbffffffffbg17/dfdfffffdffffffff9bfdfffbbbfbfffdfffdfffdd",
  "dffffdffdfdg18/dg30/dffdg13/ddg23/dg22/dg10/dg17/dffffff9ff9g32/dg32/dfdfff9ffffffffdf",
  "fdfdg18/dffffdg28/ddg13/dg17/dfffdg13/dfffddfffffddg22/dg11/bffffbffffffbbbffff9fffbg1",
  "9/dg10/bbfffbbfbffbdg42/bg250/9bg11/bbffffdfff9g12/dg22/9bdffffdffffffdfffffdffffdffff",
  "dg18/dffff9fffffffffbfbffffffbffffbffffddg15/dg14/bg20/dddfffffffffddffffddg44/dffddg3",
  "1/dg15/dfffffffdg15/dg25/bfbfbffffbfbbbffbfbfbg14/ddg22/bbbfbbfffffffdff9dg31/bfbf9fff",
  "ffff9fffbfffffffbbffbf9ff9bg13/dffffffffdffffffff9fffff9bg22/dg18/bfffffffff"]

/-- Packed bitset 13 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask13 : Nat := sunMask% [
  "g20/bfbffdffdg39/bg13/dg43/bff9ffffffffbfbbg23/dfffffdg11/dg194/bbbbbbfffbbg36/bbbbbbb",
  "g38/bg69/bfffffbffbg47/bg128/bg11/bbbbbbg41/bbbbbbbg38/bg16/dg19/bbg32/dffffffbbbfffff",
  "fffdg58/bffbfbg25/dg10/9ffffbg48/dbfbffffffffbffdffffffffbffffffbfdg32/bbffffbbfdg12/d",
  "g32/bg130/bffffbffffffffbfbbg42/bfffbbg38/bg60/dffffffff9ffdfffbbbg44/dg30/dffdg14/dg2",
  "3/dg58/9ff9g104/dg33/dg85/dg11/bffffbffffffbfbffffffffbg30/bfffffbfbffbg294/9g22/bg35/",
  "bbg47/dffffbg11/bffffffbffffbffffdg31/bg20/ddg98/dg67/bfbffffffbfbffbfffbg38/bfbg48/bf",
  "ffffffff9g12/bffbf9fffbg13/dffffffffdffffffffdfffff9bg41/bfffffffff"]

/-- Packed bitset 14 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask14 : Nat := sunMask% [
  "g20/efffffffefffefefffffffffefeg41/eeffffbg32/bfffbfffffffbff8ffbff09fffffag10/cfff7ff",
  "efffffffbg23/77f6fffffffff7feef37ffag10/0g20/bfbbg11/b9fffffff9fbdfff79b9g44/7dfff37ff",
  "bfffffffbffbg21/eeeg21/7eefff76eeffffffff76feg21/efeff6eeeg21/66g10/ag11/ag13/cfffffff",
  "f7bfffff2fcg41/cff7ffefffag10/7efdg128/eg10/bfbaaffffffffeffeg13/3722afffffffbfefag22/",
  "6effffffff7feff3622ag19/beafffffffff9eebffbf33fffefbfffffffff7f3ff9eebffffffffd66g21/5",
  "6e7fffeeffff6fffff667ffffffff366g21/9fbfffff30g14/dg17/1g32/ag10/7affffffff3f70fffffff",
  "fbg11/bfdccfbf3fffffffcfffffffbffcffbf3effffffff3fffeg19/7fdeefffddffffdg15/3f7eg130/b",
  "fbfffffffffbb9fffbfdffffbbg14/7b5dffffffff7ffdg20/7f7fff7f5dg10/7g11/99g28/3g14/d7feff",
  "f7069fffffff7f4f9g19/5fcffff7cf9fffdffff722bffffffff746g10/afbfffffffdeeccfdff8dfffff8",
  "fffffffdfbafffeef8ffffffffeefag26/eeefffffdefffeaag10/d9fffffffbeag15/bf999fffff8fffff",
  "fff7eg15/76cg21/76f7eff6c5fff6ffeg13/7edddg131/bffffffffefefffff6bg20/6f7fffffffff6ffa",
  "g20/efeeff6f7affffffff6ffaffffffffeg14/bg13/bffffffeff9g10/1ffbff99fffffff76ffdg20/6fe",
  "eff6f4aff6fcfff6f6eg139/beg10/9effcfdfdfdg13/dedfff9fffcg33/dfeffeffcg19/bfdfdffffffff",
  "fbfbg11/9fffffdfffffdg57/df9fffffffff3fbfffffffff7g10/eg16/dfffdg14/7ffff5fffefffffffd",
  "eg22/5ffffffefffff6g16/77g10/bfbfffffffffbfbfbfbf7g21/777g33/57g11/7ffffff3fbfffffff7f",
  "7fdfffffffbg11/9effaf9ff3fffefcafffffffd7f1ff9ff4ag31/defffff7f2aff7ffffbff2g11/2b"]

/-- Packed bitset 15 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask15 : Nat := sunMask% [
  "g28/efffffeg11/eg84/bg10/cfffff09g16/cg41/6g11/eg17/0g35/bbfffffff9fbdffffbbg50/7g11/b",
  "ffbg166/bfffffbfcg41/cg23/dg259/dfffffbf37fffffbg11/3ff9g13/7g41/7fffffffff3f7g21/dfff",
  "ffff30g14/dg17/7g32/ag10/7fffffffff3f70ffffffffbg14/ccfbf3fffffffcfffffffbffeffbf3efff",
  "fffff7fffeg19/7ffefffffdg20/3f7g131/bfbg15/bg24/7g65/bbg43/dfffffff36bfffffff7f7fbg19/",
  "7fffffffff9fffffffff3g11/76g23/defdffdffffffefffffffdg21/eg34/dg26/bfbg15/bfb99g55/7ff",
  "7eg25/7ffddg142/effffffbg22/7g12/bg22/eg77/1ffbff9g35/eeffffceffffcg146/bg11/dfffcfdff",
  "fdg13/dfffff9fffcg35/efffffcg19/bfffdfffffffffbfbg11/dfffffdfffffdg59/9g21/7g27/dg27/e",
  "g73/bfbg15/bg25/7g33/7g19/3g11/7fdfffffffbg17/bffbfffffeag17/ag41/ag22/ef"]

/-- Packed bitset 16 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask16 : Nat := sunMask% [
  "g131/bg13/bff19g16/dg14/bg26/7g29/1g286/bg243/bfbbffffffffbfffbg61/bg17/bf33g20/9ffbff",
  "ffffffdf7g21/5ff7g26/7f7g29/b1g14/dg71/7f71ffffffffbg17/bf3g15/bfffffbfbfffffffffbg23/",
  "7g13/dg15/3f7g131/bg19/dg22/5g12/dg22/7g29/9dg51/1fffffffff7f5f9g19/5fffffffffdfffdg17",
  "/5g27/dffdffffffdfffffffdg83/bfbg15/bf999fffff9g49/7ff7fffffdg22/dddg131/bg17/bg22/7g1",
  "2/bg100/1ffbg44/dg152/bg21/dg13/dfffff9g45/dg33/bfbg17/dfffffdg59/dg21/7g27/dg23/5g11/",
  "dg23/5g29/7g11/bg17/bg59/dg33/dfffffffbg17/9ff3fffffdbg82/7f"]

/-- Packed bitset 17 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask17 : Nat := sunMask% [
  "g142/bfffff19fffffbg10/dg41/7g29/1g172/7g11/7g53/77g22/bg23/bg213/bfbbbg37/bfffbg61/bg",
  "11/bffbffbf33g17/3ffdg11/df7g21/5ff7g26/7f7g21/bfffffff31g86/3f71ffffffffbg17/bf3g15/b",
  "fffffff7fffffffff3g23/7g13/dg15/3f7g131/bg12/bbg28/7g35/7g29/bbg51/5fffffffff7f5f9g19/",
  "5fffffffffdfffdg17/5g27/dffdffffffdfffffffdg56/dg26/bfbg15/bf999fffffdg49/7ff7fffffdg2",
  "2/dddg149/bg22/7g12/bg89/dg10/5fffffdg12/dg28/dfffffdg146/bg11/bfffffffffdg13/dfffffdg",
  "45/dg23/dfffffffffbg13/bfffffdfffffdg81/7g27/dfffdg19/5g11/dg23/5g29/7g11/bfbfffffffff",
  "bfbfbfbg25/7g33/dg29/7f7fdfffffffbg15/bf9ffbfffffdbfffffffdffdfffff5g67/"]

/-- Packed bitset 18 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask18 : Nat := sunMask% [
  "g28/efffffeg11/eg41/eg42/bg10/cffbff09g23/efffffffbg23/7ff6g12/efbfffag10/0g276/dfffff",
  "ffffbfffff3g43/cfffffffffbg263/bfffffffffdfffffbf37fffffbg11/7g16/7g42/7ffffffff3f7g21",
  "/dfffffffb0g32/7g32/ag10/7affffffff7ff0ffffffffbg14/effbf3g15/bfffffbfbeffffffffbg23/7",
  "ffefffffdg20/3f7eg130/bfbg40/7g35/7g29/bbg28/3g14/dfffffff3f9fffffff7f7fbg19/7ffffffff",
  "f9fffffffff32bfffffffff76g12/bg10/dcfdffdffffff8fffffffdfffffffff9g11/ag35/efffffag19/",
  "bfbg15/bfb99g59/eg28/ddg131/bg10/effffffbg35/bg22/eg18/bg23/bg13/bfffffffffbg10/1ffbff",
  "fbg34/eeffffcag10/6eg139/bg11/dfffdfdfffdg13/dfffff9fffcg41/cg19/bg13/bfbg11/dfffffdg6",
  "5/9g21/7g27/dg27/eg73/bg17/bg23/7g35/7g21/bg11/dfffffffbg15/efbffbfffffeag10/bffbfffag",
  "41/bfffffffbffag11/ab"]

/-- Packed bitset 19 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask19 : Nat := sunMask% [
  "f45fc6ffff82fffffff47f83ffdfc6f45f8af4ff8ff47f82f47f92f45f82f67ffff67fb6f45f82fc5faff6",
  "7fe2fcdf8ff55fd7f45fa2g19/85ff1fffffff45ff5f0df01f05ff9f0ff01f47f03f05ff1f8df89fa7ffff",
  "67ff7f05f01f85f21f67f6ffffffff67f67f05ff1fffffff15f01f35f39f95f55fffffff15f11fffffff15",
  "f99f1ff11f9ff9bf17f3ff15fd1f3fff3f77f77f15f11f95f31f77f7ff9df99fffffff55f75fffffff1df1",
  "1g121/47f44f8ff8cfffffff05f04f2ff26f05f8cf0ff04f27f26f4df04f4df25fffffffaffaef05f0cfff",
  "ffffeffeef8df8cg19/25f8cf15f11f95f11fffffffbg11/15f99f1ff1ff37ff3f55f11f9df99f37ff3f37",
  "f33f1df11fd7f35f7ff7ffbfffbff5f55f15f31fffffff15f51f05f00ff5f40g10/00f0df20f45fdcf0ff0",
  "0ffff8af27f22f07f00f37ff2f2ff62f25f00f85f20f67f62f8ff88f45f44f05f20g13/8dfd8feff76ffff",
  "fff8df98fadf50f8df98f4ff54f0ff12f8dff0f4df54f3fff3f2ff32f0dff0f8df30f7fffbf8df98f6ff77",
  "f4ff31fffffff0df18f05f0ff8ff8ffffffff05f0ff0df0ff05faff0ff0ff47f4ffffffff8ff8ff67ffff2",
  "7f6ff07f0ffc5f2ff67ffffadf8ff45f6fff5f2ffffffff0ff0ffadf40fa5f40fffffff25f40f2fff2f35f",
  "c8faff40f27f62f25f40f65ff0f27ff2f27f6ff2ff50fa5f60f67f62fbffd9f65ff4f35f79fffffff37f73",
  "g121/77f33fb7f33fffffff37f33f3ffb3fb7fbbf3ff33f3fff3f77f77f37f33fffffff37f33f37fb3fb7f",
  "33f77f73fffffff77f77f37ff3fffffff3ff33g19/4ff04f4ff04f4ff88fcff88f5ff13f6ff0ff4ff80f6f",
  "ffff6ff22f4ff00fcff6ff7ff62fcff88f4ff44f5ff20fffffff4ff0ff4dfc2fc5f42fffffff45f46fcdfc",
  "bf45fcaf4ff5affffffff5ff3f45f42f67ff2ff7f62f45f42fc5fe2f6ff62fcdfcaf65f46f45f62fffffff",
  "4ff43fadf9cfbdf9bfffffffadffcfbdf98ffffdffeffdcfafffafadf98fadf9ffbffffffffbafffffffaf",
  "fbafefffafadffafedfdcfadfb8fffffffedf98f9df88fc5f00fffffff05f08f0df00f15f9bf0ff82f07f0",
  "2f45ff6f0ff02f3fff3f27fa2f27f22f85f20f67f62f8df88f45f46f45f20fffffff15f14f9dfb9f95f21f",
  "ffffff9dfabf1dff1f55fb9f9ff21f1fff3ff5f27f9dfa9fb7ff3f37f23f17f61f95ff5f77fe3fbffaff55",
  "f65fbfffbg13/85f08f85f08g14/df09f85f89f8fff8f8ff0af8ff09fb7f2afa7ffafa7f2bff5f08f85f28",
  "fe7feef9df88fc5f4efa5f28ffffffff5f08f0ff80f8ff80fffffff0ff80f0ff90f0ff8ff4ffc5f8ff8af2",
  "ff80f5ff91f2fffaf2ffa2f0ffe0faffa3fffff3fafffcf4ffc4f0ffe0fffffff0ff80f87f0ff85f00ffff",
  "fff85f00f8df88f8ff8fffff00fc7f46f8df8cff5fc8g13/95f11f95f31ff7ff2f8df8cfc5f54ff5f75fff",
  "ffff85ff0f15f31f9dfb1fffffff35f31f1df31f15fb9f1ff39fffffff9dfb9f15f33f77ff3f37f33f5ff3",
  "1f95f31fffffff9dfb9f55f7dg13/15f35fc5ff4fe5ff4fffffffc5ff4fcdff6fc5ffcfcfffdfc7ffefeff",
  "f6fc5ff4fefffefffffffd5ff6ff5ff4fe7ff6fcfffefe5ffcfe7ff6fffffffd5ff5f15f5ffb7f62g13/1d",
  "f40f5ffccf3ff61f17f46f15f40f15f40f3fff2fb7ff2f15f40f9ff60f77f72fffffff55f44f17f60fffff",
  "fff5f54f67fa2fa7fa2fffffff27fa2f3ffbbf27faafffffff27fb2f27fa2ff7fa2f27ff3f77feffa7fa6f",
  "a7fa2f67fe3fefffafefffef67fe6fffffff2ffe2"]

/-- Packed bitset 20 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask20 : Nat := sunMask% [
  "f45fc6ffff82fffffff47f83ffdfc6f45f8af4ff8ff47f82f47f92f45f82f67ffff67fb6f45f82fc5faff6",
  "7fe2fcdf8ff55fd7f45fa2g19/85ff1fffffff45ff5f0df01f05ff9f0ff01f47f03f05ff1f8df89f27ffff",
  "67ff7f05f01f85f21f67f6ffffffff67f67f05ff1fffffff15f01f35f39f95f55fffffff15f11fffffff15",
  "f99f1ff11f9ff9bf17f3ff15f51f37ff3f77f77f15f11f95f31f77f7ff9df99fffffff55f75fffffff15f1",
  "1g121/47f44f8ff8cfffffff05f04f2ff26f05f8cf0ff04f27f26f45f04f45f25fffffffaffaef05f0cfff",
  "ffffeffeef8df8cg19/25f8cf15f11f95f11fffffffbg11/15f99f1ff1ff37ff3f55f11f9df99f37ff3f37",
  "f33f15f11fd7f35f77f7ffbfffbff5f55f15f31fffffff15f51f05f00ff5f40g10/00f0df20f45fdcf0ff0",
  "0ffff8af27f22f07f00f37ff2f2ff62f25f00f85f20f67f62f8ff88f45f44f05f20g13/8dfd8feff76ffff",
  "fff8df98f2df50f8df98f4ff54f0ff12f0dff0f4df54f3fff3f2ff32f0dff0f8df30f7fffbf8df98f6ff77",
  "f4ff31fffffff0df18f05f0ff8ff8ffffffff05f0ff0df0ff05faff0ff0ff47f4ffffffff8ff8ff67ffff2",
  "7f6ff07f0ffc5f2ff67ffffadf8ff45f6fff5f2ffffffff0ff0ff25f40fa5f40fffffff25f40f2fff2f35f",
  "c8f2ff40f27f62f25f40f65ff0f27ff2f27f6ff2ff50fa5f60f67f62fbffd9f65ff4f35f79fffffff37f73",
  "g121/77f33fb7f33fffffff37f33f3ff33f37fbbf3ff33f37ff3f77f77f37f33fffffff37f33f37fb3fb7f",
  "33f77f73fffffff77f77f37ff3fffffff37f33g19/4ff04f4ff04f4ff88fcff88f5ff13f6ff0ff4ff80f6f",
  "ffff6ff22f4ff00fcff6ff7ff62fcff88f4ff44f5ff20fffffff4ff0ff45f42fc5f42fffffff45f46fcdfc",
  "bf45fcaf4ff5affffffff5ff3f45f42f67ff2ff7f62f45f42fc5fe2f67f62fcdfcaf65f46f45f62fffffff",
  "4ff43fadf9cfbdf9bfffffffadffcfbdf98ffffdffeffdcfafffafadf98fadf9ffbffffffffbafffffffaf",
  "fbafefffafadffafedfdcfadfb8fffffffedf98f9df88fc5f00fffffff05f08f0df00f15f9bf0ff02f07f0",
  "2f45ff6f0ff02f3fff3f27fa2f27f22f85f20f67f62f8df88f45f46f45f20fffffff15f14f9dfb9f95f21f",
  "ffffff9dfabf1dff1f55fb9f1ff21f17ff3ff5f27f9dfa9f37ff3f37f23f17f61f95ff5f77fe3fbffaff55",
  "f65fbfffbg13/85f08f85f08g14/df09f85f89f8fff8f8ff0af8ff09fb7f2afa7ffafa7f2bff5f08f85f28",
  "fe7feef9df88fc5f4efa5f28ffffffff5f08f0ff80f8ff80fffffff0ff80f0ff90f0ff8ff4ffc5f8ff8af2",
  "ff80f5ff91f2fffaf2ffa2f0ffe0faffa3f7fff3fafffcf4ffc4f0ffe0fffffff0ff80f87f0ff85f00ffff",
  "fff85f00f8df08f8ff8fffff00fc7f46f8df8cff5fc8g13/95f11f95f31ff7ff2f8df8cfc5f54ff5f75fff",
  "ffff85ff0f15f31f95f31fffffff35f31f1df31f15fb9f1ff39fffffff9dfb9f15f33f77ff3f37f33f5ff3",
  "1f95f31fffffff9dfb9f55f7dg13/15f35fc5ff4fe5ff4fffffffc5ff4fcdff6fc5ffcfcfffdfc7ffefeff",
  "f6fc5ff4fefffefffffffd5ff6ff5ff4fe7ff6fcfffefe5ffcfe7ff6fffffffd5ff5f15f5ffb7f62g13/1d",
  "f40f5ffccf3ff61f17f46f15f40f15f40f37ff2f37ff2f15f40f9ff60f77f72fffffff55f44f17f60fffff",
  "fff5f54f67fa2fa7fa2fffffff27fa2f3ffbbf27faafffffff27fb2f27fa2ff7fa2f27ff3f77feff27fa6f",
  "a7fa2f67fe3fefffafefffef67fe6fffffff27fe2"]

/-- Packed bitset 21 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask21 : Nat := sunMask% [
  "g19/dffcfffffcffdffcffffffffcffcffdfffbg31/effeg38/afffbfffffff7ffffffff01fbfffffefffd",
  "feff4ffffff5fffffffag23/6ff6g12/7fefff3g10/0g20/7g11/9ff99fbfff9f9ffdfffffbffffffff3g2",
  "9/9ff99g11/7g10/9g140/5fffcfffff7f9fffdfefffcfafffff4fffcg35/ef8fffcg19/3g263/dffdffbf",
  "f5ffbffbffffffff9ff1g14/7g29/9g14/3ffffffff3g23/5fffff7ff0fffffeffbg23/7g32/ag11/2ffff",
  "ffff1ff0ffffffffafffefffffff7ff44f3ffffffffccfafffcfaff6ffaff67fffffffafff6g19/6ff66fb",
  "ffdffffff6g13/3ff77g130/bg11/7fffffbfffffbg17/7g35/7g29/3g26/7ff37fdffe9fffffffdff7ff6",
  "ff2ffffffff6g23/7fff7fffff9fffff7ffff23g10/6g12/afffffff7ffd6fdffdbfdfffag17/3fffffff6",
  "fff2g25/cfffffffffeffff72fffffff5ff53fffffffbffbg14/bff99g13/afffffafff8fffffffbg23/ef",
  "ffefafffafffffffaffbag10/ddg19/dffdcffffeffffffffefffffeffeffcfffeg31/effeefcffecfffff",
  "efeffeefffffffdffddg10/eg11/effffff1g22/3g12/bg22/e7ffffaffffff7fffffbg22/bg20/bfffffa",
  "fffffbff1ffbff3ffffffffbg23/effeffbffcffffffffaff2g140/affaefffffffdffecfdfffdf9ffafff",
  "fffcfcffeff9ffacg35/ef8ffbcg19/9fffdg19/7fff5fdfff5fdfffdfffff9fffffffdg15/bg25/9fff9g",
  "19/5fff5fffffffefffeg11/4fdfff7fffffffefffffdfffffffff6fffffffeg23/efff6fcfffeg19/dfff",
  "5fffffffbg17/1fffffdfffcfffffbf9fffff1fff0g11/bg19/7fff7g17/2g11/5fffffffaffaag10/eefb",
  "ffbffbffeag10/bffbfff2g31/effeffefffag19/bffe3"]

/-- Packed bitset 22 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask22 : Nat := sunMask% [
  "g31/dg11/eg41/eg45/bg16/07g16/6g41/6g18/bg10/0g32/dff9bg25/3g32/bbg22/9g150/7fdfffdg53",
  "/efefffcg19/3g269/bg17/bg17/7g53/7g32/0fffffeg26/7g32/ag11/6ffffffff3ff0g12/eg10/6ffbf",
  "fffffffccfffffffaff6g38/6ff66g11/6g13/3ff77g130/bg17/bfffffbg83/bg29/7ffdffedg10/7g14/",
  "eg27/7fffff9g10/6bg139/bffbg14/bffbbg13/ag45/efefffag11/bg10/dg24/effffeg59/eefeffecff",
  "fffeffffeffffffffdg14/eg11/effffffbg35/bg22/e7ffffaffffff7fffffbg22/bg32/bffbg14/bg23/",
  "effefffffcg152/affeg11/eefdfffffdffeffffffffeffeg44/eg23/9g119/7g11/efffeg11/6fdfff7g5",
  "9/6g29/7fffffffbg17/bfffffdfffdfffffffbg21/bg41/bg22/ag11/eeg10/eag10/bg38/efffffffffb",
  "g23/3"]

/-- Packed bitset 23 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask23 : Nat := sunMask% [
  "g131/bg16/0bfbg21/dfffffffbg26/6g18/bg10/0g32/9ff99g25/bg56/9g152/bfffdfffffffbg45/eff",
  "fffcg19/bg263/dfffffbff7ffbffbffffffffdff7g68/bg23/dffffffff0g65/ag11/2g11/0ffffffffbg",
  "14/cefbfffffffffcfffffffbff6ffbff67g34/66ffffdffffff7g13/bff77g172/7g35/7g29/bg29/3g14",
  "/dff7fffff2g36/7fffff9g10/23g10/6g12/bg10/defdffdbfdfffag17/bg11/ag35/efffffag10/dbfff",
  "ffffbg17/bff9bg59/efffffeg22/ddg142/effffff3g22/3g12/bg22/e7ffffag12/bg43/bg14/1g14/bg",
  "26/efffffcg11/6g140/bg11/dfffcfdfffff9g11/dfffff9fffcg41/cg19/bg27/dfffff7g19/dg45/9g2",
  "3/7g25/dg17/dg83/bg17/bg23/bfff1g35/7g17/3g11/5fffffffbg15/efbffbffbffeeg10/bffbfff6g6",
  "5/7"]

/-- Packed bitset 24 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask24 : Nat := sunMask% [
  "g22/efffffcffdffcffffffffdffcg41/eg42/bg16/09g16/cg41/6g29/0g32/dffbbfffffff9g17/3g56/",
  "9g152/dg11/bg45/efffffcg19/3g269/bff7fffffbffffffff9ff3g14/7g44/7ffffffff3g32/0g32/7g3",
  "2/ag11/6ffffffff3ff0ffffffffbg14/effbffffffffccfffffffbffeg14/bg23/7ffeeg11/eg13/3g242",
  "/bg26/7ff3g14/dff7g14/7g23/7fffffffff9g10/6g11/6g24/efffffffdfffeg29/eg35/eg16/dffffff",
  "ffbg17/bffb9g31/bg27/efffffeg22/ddg23/effffeg17/eg41/eeffffecfffffeffffeg11/dg23/effff",
  "ff9g35/bg22/efffffag71/1g14/bg26/efffffcg11/6g140/bg14/eefdfffdfdffeffffffffdffeg42/ef",
  "ffffcg19/bfffdg29/dg65/9g23/dg25/dg101/bg17/9g17/9g21/bg53/dg23/efbffbfffffeag10/bg41/",
  "effffffag22/ef"]

/-- Packed bitset 25 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask25 : Nat := sunMask% [
  "g49/dg98/0g24/dg34/6g18/bg10/0g35/ddg58/b9g22/9g150/7fffffdg53/efffffcg283/dffdfffff5f",
  "ffffbg11/3g92/dffffffff0g65/ag11/affffffffdff0g23/4g11/ccg10/6fffffeg35/66ffffdffffff6",
  "g16/77g130/bg41/7g35/7g29/bg29/3fffffedg10/7fffff2g36/7fffff9g10/eg11/eg23/d7fffffbfff",
  "ffag29/2g35/efffffafffffffdff53g89/efffffag22/ddg130/eg11/effffff3g22/3g12/bg22/e7ffff",
  "ag12/bg58/7g41/efffffcg164/dfffcfdg23/dfffcg41/cg19/dfffdg25/dg23/dg65/dg29/dg129/cg13",
  "/dfff2g11/bg23/7g17/ag11/5g10/aeg11/effffbfffffeeg10/bffffff6g65/7"]

/-- Packed bitset 26 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask26 : Nat := sunMask% [
  "fdffdg17/abffffcefcffcffffffffcffcg11/affffffffeg11/cffeffeffeffdff8g12/bg23/dg16/09ff",
  "fffbfffff9ffff4g11/ag23/e9ffff6g11/6ffffffbg10/09f7ffbbg13/bffbbfffffff5ff9bf1fff9f9ff",
  "9g14/7fffbf7g11/bffb9f7fffff9ff9bfffffff7g11/1ff9g122/4fffef8fffcfffffffafffef2fffefcf",
  "ffff2fffcf2g23/ag21/efcfffcg19/2fffdf5ffdffdffddg19/5ffddf5fffff7g17/7g17/dfffdf7ff7g1",
  "1/5dg13/5ff5dfeff4fffff4eg10/6efeffedf6ffdffefffcg16/7ffffffff7ff6g14/6ff6efeffcfffff4",
  "df6ff6g14/dfffafffffefffffffbffbafbff78ffffbbf5fffcf9ff3g14/7fffff3ff7ffffffff9ffb9fff",
  "ffbf9ffb9ffff7ff7ff7ffffffff1fff9f5ff4g14/bfffff1ff0fffffaff1fffff5g17/7fffff7ff6fffff",
  "fffdg11/bffag11/6ffffffff3ff0ffefffafaff4cfffffffaff6ffafffef7ffc8fafffff2ff6g14/6fffa",
  "f3g11/affe8f6ff6efbfff9fffffcf3ff7bfffffff3ff7bg124/3bffff3g17/bfffffbbfffffbg40/bbg23",
  "/bg31/effeef4ff7cf4ffe8fffffff5ff7g11/eff6fffff6g11/cffeff7ff6afffff8ffff6effff6bg13/c",
  "ffdefcfffefffffffeffeefeffefffffcffffffeg16/7ff7ffffffffeg14/effeeg10/4effffeffffffffd",
  "ff5fffff9ffbff9ffffffffafffefbffbdfffffffefffcfag14/bg11/bffffffffaffbafffffafafffafff",
  "ffffafffbg10/ddfdffeaffffecfffffffafffaf1ffcafffffff1fffbf4ffdg11/eff7fffbf3ffefffffff",
  "f9fffafffffff8ffc8fffffef6ffebfffffff1ffddfdffbffdff6dfffffffbffeffdfff9f5ffb9f9fff9g1",
  "6/affffffbffffaffffffff9fffff7ffebfbffafffff6dfbfffbg13/eff8af8ff9cg16/c9fcff89fafff8f",
  "fff8g11/bffefffffaffeffffffffcffaffeffeef9ffc8ffffcefaffebg10/abf7ffdfffffddg13/dffddf",
  "dffdff7fffdfdffdg14/7fffff7g27/dfffffdg13/7fffffeff6ff9fffdfffffffbff7bf8fff8fcffcffff",
  "ff8fcff4g11/eg20/9fff9fffffaf8g23/8fff9f7ff3bg13/bffbbfbffb9fffffff7g27/bf3g11/bffb9ff",
  "fffffbffb9ffff7dg13/7ff7dfcfffefefffefffffffefffffcfffefcfffefcg27/eg17/efefffefefffff",
  "ffffeg19/dfffffbg17/9fff9fdfffdfffffbf9g21/bfbg11/9fff9fffffbg11/dfbg15/df6ffaaffffaff",
  "ffffffaffeaf3ffbffeffaafffffff6ffbg11/affffffbf7ffeg14/6fffbfffffafffffff6ffeffffffffe",
  "ffef"]

/-- Packed bitset 27 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask27 : Nat := sunMask% [
  "g46/dg108/bfffffbffff7g11/bg24/bffff7g29/1bffffbbg31/7fffbfbff9g18/bg13/bffbff7fffffbf",
  "f9g23/9g146/7g89/7g35/7ffdff7fffff7g41/7g44/dg23/dg59/dg30/bg23/bfffffbg47/bfffffbg29/",
  "bg25/3ff1fffffbff3fffff7g47/bffbg11/7g23/5g14/bffffffffdbfbfffffbff7g18/bg13/bfffbg22/",
  "7bg142/bg17/bfffffbg174/bg17/bg257/bg35/bg41/bg23/bg49/bg41/bg47/bg29/bg53/bg65/7g86/7",
  "ffbg21/bg49/bfffbfffffbfbg23/bfffbg25/bffbg53/bffffffffbffbg20/7ff7g128/bg17/bfffbg11/",
  "bfbg21/bg17/bg40/bbffffbg23/bbfffffff7ffbg18/bg19/7fffbg30/"]

/-- Packed bitset 28 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask28 : Nat := sunMask% [
  "g28/cffdffcffffffffdffcg32/dffefffffeg42/dg16/09g11/9ffff4g35/edffff6g29/0bf7g29/dff9b",
  "f9fff9f9ffdg14/7fffbg19/7g17/7g11/bffbg122/5fffeg19/3fffffdfffffffffcfbg45/efdfffcg19/",
  "3g269/bff7fffffbffdfffff9ff3g14/7g17/dg11/9g23/5fffff5ff6g20/7ff0ffffffff9g23/7g17/dg1",
  "1/bffag20/3ff0ffffffefbfffdg13/bfffffffffcfbfffffbffeg18/eg22/eeg11/cg166/bg116/7ff7ff",
  "dfff9fffffffdff7g14/7g17/dffeff7fffffffff9g29/eg22/efffffeg66/eg13/dffdg122/dffeeg22/e",
  "ffffffffdg41/dg11/dffecfffffeg13/dffdg12/dg17/9ffffbg30/bg22/efffffbffffffdg22/eefffff",
  "dg17/dfffffdfbfffcffff9g35/efffffeefbffccg148/eff9fffdg13/dfffdfdffdffffffcfdffcg36/df",
  "ffffef9g23/9g33/9g65/9fffffdg19/dfffeg19/dg11/dg45/eg37/dfffffbg17/9fffdg11/bf9g21/bg1",
  "3/dfffdg17/dfbg20/eeg19/bffbfffffeag10/bg48/ag22/ef"]

/-- Packed bitset 29 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask29 : Nat := sunMask% [
  "fdffdg26/dffdffffffffdffdg32/dg14/9g53/1bfffffbfffffbffff7g41/7g11/7g17/1bf7g29/5ffdbf",
  "5fffbfdffdg14/7fffbg19/7fffffdff9bfffffff7g11/5ff9g122/5fffffdg17/7fffffdfffff7fffff7g",
  "47/dg23/7fffff5ffdg26/5ffdff5fffff7g56/5g14/5ff5fffff7g26/7ffdg35/7g14/7ff7fffffdfffff",
  "5ff7g17/dg23/bff7bffffbbf5fffffdg17/7fffff3ff7ffffffffdg35/1fffbf5g23/1ff1ffffffff1fff",
  "ff5g23/7ff7ffffffffdg11/bffbg20/7ff1g36/bg29/bg29/bg148/7g23/bg12/bg109/dg11/dg35/dg15",
  "/bg25/dffdffdg26/dg65/dg17/dg122/dg23/7g17/5g17/7fffff7g11/dg11/dg11/7g11/5g29/dfffff5",
  "fffff9g41/dg11/bg35/dg20/dffdffbffbffffffffdg32/dg11/9ffdfffffdffbg143/bg21/bg11/bg49/",
  "bg23/bfffbg25/bffbg38/3g23/bffbfffff7g14/7ff7ffdg23/dfffffdfffffdg83/dfffffbg17/9fffff",
  "dfffffffffbfdg21/bfbg35/bg111/bg24/"]

/-- Packed bitset 30 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask30 : Nat := sunMask% [
  "g85/effeg18/bg23/dg16/0g12/9ffff6g41/6g18/bg10/0bf7g32/9bfbfff9fbg17/7fffbg19/7fffffbf",
  "f9g23/9g122/7fffeg17/eg13/efffcg47/efefffdg19/7fffff7g59/7g183/efffffeg13/bfff9fffffbf",
  "ffffffbg17/7g29/bg23/7fffbf7ff6g20/3ff0fffffeffbg23/7g32/ag11/6ffffffff3ff0ffefffeffff",
  "ccg10/6ffbffffffffccfafffffaff6g18/eg19/6ff6efbfffffffffcffff7ffffffff3ff7g131/bg17/bf",
  "ffffbg113/7ffeffedg10/7g14/eg33/dg10/6bg139/bff9g12/efbffbdfffffffefffcfag47/afffeg11/",
  "bg10/dfffffeffffffdg11/effffeg66/dfffffeffffeg23/edg10/effffff9ffffb9fffff9g23/bg22/eg",
  "12/dfffffbg41/9fefffffafff8g19/eg23/efffefbfffcg11/bg133/effeffbg21/dfeffdffffffcfeffe",
  "g42/efag23/bfffff7g23/bg65/bg23/7fffffefffefefffeg19/efffffeg51/eg37/bg27/dfffffbfbg21",
  "/bg35/dg22/eeffffag11/eeg10/eafffffffeffbg38/efffffffffeg24/"]

/-- Packed bitset 31 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask31 : Nat := sunMask% [
  "g11/bg35/bfffffbg31/eg21/bg20/7ff7ffffffffdff5ffff17g14/7f77ffffffffdfddg38/7fffff5ffd",
  "ffffffff5f13g11/7fffffffd7ff5fffffffdff9bg16/bfff7ffdg31/dffbbg22/9bg139/ddffdfffff6fd",
  "fffdg13/efffffeg29/efffefddffcg20/7g14/bg22/bg12/3g47/bff7ff7fffffbg143/efffffffdfffff",
  "ffffefeg11/efffefffffffefffcg31/ddffdfeg17/dg23/d5f5fffff1fffffaffffffffeffeffffffffeg",
  "29/e7fffffffaffc5fffffff6ffffffffdff1g11/76g10/4g11/ccfffffffeff6ffeffeefffffcg25/effe",
  "effffddfefff4g16/77g148/bfffffbg21/7f7g27/7f7g15/7g13/bg20/dffcfffff3ffcffcdg10/73feff",
  "affeffcdg29/7fdff89fcfffdffff6dg10/bg21/5ff6fffffbfcfffag20/7ffeg32/dffefedffeffdffaff",
  "fffffdfff3g10/bbffffffffdffcffffbbg13/efffafefffffeffdg26/effffffdffeg11/affffffffdf9b",
  "fffffffefffafffffffddfecfffffeg16/bffefffefefffefffffbg19/effeefddffdfddffeffdfe8fffff",
  "ffddfbg11/67ffffffffdfeffffff3g17/3ffffbfffffeffffffbg22/e7ffffafff5ff5fffffbg20/7g22/",
  "cffdffffffffeffefffffefff7fffff7g22/e7feffdffcffc7g28/effbag10/efffffd6feffaffffffffef",
  "faafefffeg11/ag29/dfcfffcfffff8fffffffdff93fffffffeg11/dfffcfdfffefcg11/efffefefffefff",
  "ffcg31/dg15/dfffffffdg131/e7g11/dffffdfffffeg23/eg42/5g52/dffccg10/efffffeeg11/eg31/df",
  "ffcfffffcg19/effag11/eeg10/eag10/b3fefffeffffeeff7ffbg19/e7ff7fffffbg23/b"]

/-- Packed bitset 32 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask32 : Nat := sunMask% [
  "g47/bfffffbg86/dfffffff17g16/77g50/7fffff7ffdffffffff5f1g20/d7ff7g10/dg17/bg41/bbg22/9",
  "g140/ddg71/dg23/7g14/bg35/3g47/bfffff7g157/dg119/d5fffffff1g65/bffddfffffff7ffffffffdf",
  "f1g23/4g11/ccg10/6ffeffeg41/dffffff6g16/77g154/bg69/7g13/bg29/3fffffcdg10/73feffag41/8",
  "9fdffffffff6dg32/5ff7fffffbfffffag56/dffffffffeffdffefffffffdfff3g47/afeg45/eg22/9g131",
  "/efffffffffdfeffffff3g17/7ffffbg12/bg28/afff7ffffffffbg58/eg15/7g31/cg152/eg17/dg21/ef",
  "ffffeg53/dfffffffdg144/dffffdg72/5g56/cg17/eg53/cg22/ag12/eg10/eeg10/b7fffffeg66/"]

/-- Packed bitset 33 in the quad geo5r03neg x certificate. -/
noncomputable def certificateQuadGeo5R03NegXMask33 : Nat := sunMask% [
  "g85/eg57/7ffff17g16/7g71/13g23/7g10/bbg16/bg41/bg23/bbg149/6fffffdg13/eg39/efffffdg35/",
  "bg89/7g149/eg17/efeg116/1g65/bg11/7g11/1g12/eg10/7g11/dcg10/7ffefffeg31/efffeffffddfff",
  "ff4g16/77g154/bg83/bg29/3ffeffddg10/7ffeffbg36/7ffff9dg10/7g143/bg17/bbg19/eg45/eg11/b",
  "g10/dg24/efffffeg19/efffeg11/bg19/efffffffffdfffffefffffbg10/bg30/3g22/bg12/bg23/7ffff",
  "bffffff5fffffbg43/eg53/eg41/effbag19/effbg11/bffefffeg11/ag29/dfffffcfffffbg10/93g23/e",
  "fffffefeg21/eg193/eg23/eg123/dg94/bg12/eg11/ag10/bffffffeg35/7g29/b"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R03NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R03NegXMask1
private noncomputable def m2 : Nat := (sunMask% ["g2880/"])
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := (sunMask% ["g2880/"])
private noncomputable def m5 : Nat := (sunMask% ["g2880/"])
private noncomputable def m6 : Nat := certificateQuadGeo5R03NegXMask2
private noncomputable def m6c0 : Nat := certificateQuadGeo5R03NegXMask3
private noncomputable def m7 : Nat := certificateQuadGeo5R03NegXMask4
private noncomputable def m8 : Nat := (sunMask% ["g2880/"])
private noncomputable def m9 : Nat := certificateQuadGeo5R03NegXMask5
private noncomputable def m10 : Nat := (sunMask% ["g2880/"])
private noncomputable def m11 : Nat := certificateQuadGeo5R03NegXMask6
private noncomputable def m12 : Nat := certificateQuadGeo5R03NegXMask7
private noncomputable def m13 : Nat := certificateQuadGeo5R03NegXMask8
private noncomputable def m14 : Nat := certificateQuadGeo5R03NegXMask9
private noncomputable def m15 : Nat := certificateQuadGeo5R03NegXMask10
private noncomputable def m16 : Nat := certificateQuadGeo5R03NegXMask11
private noncomputable def m17 : Nat := certificateQuadGeo5R03NegXMask12
private noncomputable def m18 : Nat := (sunMask% ["g2880/"])
private noncomputable def m19 : Nat := certificateQuadGeo5R03NegXMask13
private noncomputable def m20 : Nat := (sunMask% ["g2880/"])
private noncomputable def m21 : Nat := (sunMask% ["g2880/"])
private noncomputable def m22 : Nat := certificateQuadGeo5R03NegXMask14
private noncomputable def m23 : Nat := certificateQuadGeo5R03NegXMask15
private noncomputable def m24 : Nat := certificateQuadGeo5R03NegXMask16
private noncomputable def m25 : Nat := certificateQuadGeo5R03NegXMask17
private noncomputable def m26 : Nat := certificateQuadGeo5R03NegXMask18
private noncomputable def m27 : Nat := (sunMask% ["g2880/"])
private noncomputable def m28 : Nat := certificateQuadGeo5R03NegXMask19
private noncomputable def m28c0 : Nat := certificateQuadGeo5R03NegXMask20
private noncomputable def m29 : Nat := (sunMask% ["g2880/"])
private noncomputable def m30 : Nat := certificateQuadGeo5R03NegXMask21
private noncomputable def m31 : Nat := certificateQuadGeo5R03NegXMask22
private noncomputable def m32 : Nat := certificateQuadGeo5R03NegXMask23
private noncomputable def m33 : Nat := certificateQuadGeo5R03NegXMask24
private noncomputable def m34 : Nat := certificateQuadGeo5R03NegXMask25
private noncomputable def m35 : Nat := certificateQuadGeo5R03NegXMask26
private noncomputable def m36 : Nat := certificateQuadGeo5R03NegXMask27
private noncomputable def m37 : Nat := certificateQuadGeo5R03NegXMask28
private noncomputable def m38 : Nat := certificateQuadGeo5R03NegXMask29
private noncomputable def m39 : Nat := certificateQuadGeo5R03NegXMask30
private noncomputable def m40 : Nat := certificateQuadGeo5R03NegXMask31
private noncomputable def m41 : Nat := (sunMask% ["g2880/"])
private noncomputable def m42 : Nat := certificateQuadGeo5R03NegXMask32
private noncomputable def m43 : Nat := certificateQuadGeo5R03NegXMask33
private noncomputable def m44 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [33850, 63807, 214875, 23890, 210830, 18411, 105885, 18467, 88325, 18437, 182402, 30260, 107686,
    181402, 176263, 47383, 214253, 134777, 31194, 7600, 70675, 64222, 18688, 70705, 18783, 206307,
    68914, 46484, 47526, 189485, 181489, 140025, 134974, 176453, 275023, 233599, 128525, 128682,
    218276, 121900, 169486, 24671, 47742, 36395, 64687, 8992, 36417, 188706, 45778, 109185, 8815,
    200329, 188333, 8572, 24993, 36209, 144939, 8933, 188703, 77092, 19071, 43200, 1386, 144923,
    106025, 54542, 1272, 8431, 36128, 7701, 70997, 1116, 109878, 64639, 41615, 64755, 64724,
    106216, 1366, 94351, 180455, 220035, 106201, 48326, 193986, 135230, 876, 182417, 84984, 69259,
    100979, 199833, 109121, 1211, 76589, 71882, 189516, 77337, 10717, 210585, 200540, 111131,
    176796, 211262, 212570, 119080, 111146, 214431, 187574, 131781, 133212, 71954, 156622, 192775,
    212378, 1687, 108230, 204650, 134369, 71036, 182455, 3097, 55560, 189528, 49843, 56618,
    171463, 206062, 176800, 135505, 212583, 175374, 216638, 101535, 89094, 200423, 96238, 9748,
    69417, 184114, 33032, 101275, 26736, 232954, 101306, 206848, 109167, 48943, 238634, 261037,
    65235, 145058, 44375, 161554, 66403, 27972, 149439, 46931, 231413, 168634, 171983, 165441,
    9816, 102007, 28459, 102691, 110008, 216158, 152013, 74120, 122496, 177028, 69871, 187708,
    159979, 152409, 66683, 156946, 49539, 118572, 58098, 172140, 231486, 93040, 37356, 126036,
    106949, 107931, 96924, 200878, 69972, 21953, 267506, 177351, 218318, 75258, 197704, 121571,
    90332, 83906, 118500, 133758, 184254, 101449, 20052, 69779, 206770, 88997, 169767, 237252,
    131937, 129136, 127115, 114249, 49416, 50643, 95037, 77384, 206300, 108625, 174949, 98947,
    184609, 86237, 12942, 152296, 71216, 80041, 169835, 225812, 69889, 37763, 136532, 42609,
    184426, 21900, 170037, 238600, 257130, 37427, 223485, 33329, 10453, 181533, 2926, 110155,
    37896, 96614, 96977, 120879, 30642, 70116, 66139, 3815, 58476, 80213, 12732, 37533, 41850,
    136707, 122575, 11697, 193442, 87756, 3860, 78531, 67139, 122704, 22249, 155585, 89782, 56231,
    199860, 162011, 57791, 66510, 149579, 76368, 102135, 44411, 184523, 129224, 237101, 37310,
    20879, 111435, 177176, 212506, 66913, 31963, 169876, 183425, 229869, 172169, 198508, 235630,
    73714, 58457, 93155, 36830, 24911, 121585, 65366, 33741, 113331, 12805, 57586, 75056, 25651,
    101925, 22268, 220884, 88237, 74264, 224113, 60224, 110230, 201905, 275038, 275047, 181960,
    128317, 87899, 87916, 237352, 115734, 119682, 271539, 14715, 220916, 60369, 225680, 275057,
    110266, 81602, 87373, 160756, 275073, 5308, 60551, 38976, 275098, 146866, 75762, 275113,
    227449, 250020, 270845, 178532, 178553, 5774, 275121, 171778, 249381, 270740, 275149, 196558,
    119543, 221142, 275159, 178661, 234262, 153216, 116345, 275173, 246150, 27055, 275196, 210775,
    208318, 231981, 103682, 224541, 15377, 138076, 156057, 275214, 167202, 116475, 248487, 6004,
    241523, 39536, 275218, 174074, 103888, 174099, 23107, 270429, 215344, 275233, 6137, 275260,
    275273, 275281, 202329, 67904, 165758, 120325, 155208, 226326, 124490, 275310, 250613, 226350,
    104192, 82311, 242930, 191932, 221485, 147636, 186276, 45137, 116819, 213533, 248574, 252434,
    234533, 191941, 82402, 182065, 275325, 130968, 256807, 16417, 104600, 275341, 104670, 138441,
    275356, 124846, 186509, 120363, 147984, 271140, 155237, 68207, 143687, 27084, 16640, 228772,
    16670, 23328, 188072, 218779, 158941, 275361, 62251, 275383, 155266]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [16760, 121779, 131247, 179244, 52621, 6940, 156137, 233147, 82857, 186689, 241830, 175833,
    239483, 40434, 275407, 253940, 47192, 138954, 275423, 159121, 216507, 143799, 270517, 68352,
    75998, 68383, 52913, 188682, 159160, 234694, 195190, 273980, 243922, 250860, 217908, 95655,
    264081, 148302, 182737, 164791, 151346, 148440, 35154, 97983, 91658, 275433, 253609, 275444,
    222987, 236732, 198402, 35250, 119024, 23561, 63285, 239594, 275465, 182268, 229229, 245721,
    246598, 275484, 267091, 256232, 275499, 179964, 219782, 242779, 244475, 163569, 187324,
    183599, 183732]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [7269]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 24 m2 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [7269]
private theorem eq3 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [7269]
private theorem eq4 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [7269]
private theorem eq5 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [7308, 23856, 47252, 42354, 132550, 63834, 18376, 158, 181050, 42410, 204268, 63896, 78710,
    83671, 45673, 142113, 27240, 96077, 176196, 180251, 107773, 214243, 74706, 24519, 134887,
    47488, 53979, 190413, 95976, 29636, 78795, 176263, 70641, 26237, 368, 69195, 64724, 92561,
    1972, 27700, 93823, 1036, 48340, 197452, 31353, 100590, 113537, 205655, 85208, 45640, 64343,
    233599, 7743, 24671, 200239, 195442, 33219, 27527, 54583, 200109, 180502, 121917, 169117,
    41374, 46827, 1209, 200275, 100812, 47972, 127017, 111636, 54151, 190423, 65406, 54063, 94641,
    107662, 19211, 54746, 85146, 226733, 71845, 209819, 222414, 230982, 30861, 151467, 54644,
    26386, 29980, 24342, 88861, 206346, 29808, 54476, 714, 204394, 79001, 78902, 69149, 188269,
    8652, 43781, 79234, 24547, 19361, 7701, 134985, 255494, 28082, 183912, 111650, 1453, 94313,
    132572, 601, 211860, 113496, 64830, 54756, 166309, 34027, 71808, 106315, 108243, 43200, 1401,
    140097, 55830, 244552, 161528, 141892, 215117, 55094, 206511, 129357, 25127, 9445, 9466,
    55295, 206702, 101205, 195680, 56028, 246622, 66396, 142546, 198234, 135830, 87617, 161403,
    135367, 142463, 77288, 175517, 76310, 56537, 121966, 220373, 247518, 192775, 189378, 101306,
    216551, 133758, 28367, 133120, 140554, 79725, 151893, 113806, 223495, 128805, 34470, 49092,
    65620, 161768, 56133, 132995, 30835, 9161, 163817, 36977, 20594, 36748, 266674, 206628, 34559,
    200809, 134243, 250182, 20988, 157018, 120875, 57519, 12805, 219033, 195564, 1594, 19877,
    114580, 168425, 30893, 160680, 180550, 222869, 156618, 55488, 26736, 87558, 134369, 206848,
    79707, 261037, 69729, 184272, 113764, 45473, 9748, 101592, 216575, 113781, 199860, 26797,
    69851, 79864, 211081, 198321, 205799, 199556, 122496, 11055, 95055, 66543, 88205, 80364,
    69871, 99833, 50716, 95096, 258114, 195525, 12984, 2599, 4014, 3345, 99044, 86354, 4094,
    129235, 34653, 110987, 101710, 25350, 210620, 215188, 161811, 99090, 170008, 4162, 136092,
    45886, 101819, 106998, 58362, 223526, 37896, 58396, 66044, 65342, 160083, 42923, 232919,
    127306, 102549, 42934, 11679, 67123, 36830, 80255, 140899, 93225, 50566, 203894, 128611,
    151980, 49328, 96257, 220501, 129153, 211435, 11108, 152020, 29899, 28588, 207000, 233331,
    200638, 222468, 3413, 197570, 95182, 119391, 156988, 228616, 215749, 215027, 122185, 119397,
    58098, 34679, 190860, 110071, 220139, 3632, 112339, 30486, 30505, 177176, 114837, 47063,
    42901, 170072, 12600, 96610, 28859, 210043, 67006, 94469, 215689, 12695, 85054, 140875, 46182,
    28269, 56497, 101906, 58530, 107092, 264272, 189243, 109967, 131937, 251023, 145157, 66526,
    205414, 89330, 20824, 20142, 180615, 212481, 212506, 33329, 26888, 28804, 98853, 266273,
    86153, 28931, 275511, 199074, 114945, 97075, 233809, 251147, 266455, 58917, 95450, 93264,
    76417, 157123, 22337, 184708, 67298, 214506, 59041, 273443, 268449, 242461, 233977, 173538,
    242324, 266710, 152534, 195972, 38230, 4526, 13433, 115326, 128239, 242136, 59228, 173614,
    254686, 99387, 59265, 4591, 229351, 212855, 136965, 192908, 165606, 227273, 205470, 201425,
    244811, 254913, 235906, 212935, 133386, 30086, 170520, 134084, 248182, 22430, 275526, 146292,
    123255, 22437, 275547, 223914, 250441, 259158, 160197, 265649, 59620, 230002, 207598, 152647,
    275558, 177991, 176097, 97692, 94538, 203907, 217165, 59859, 240324, 81189, 262885, 231334,
    22548, 185235, 239916, 5046, 32118, 216232, 269599, 231359]
private theorem eq6c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1)
  c6c0 = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [5183, 245866, 132222, 214535, 268158, 220870, 111024, 191441, 60125, 227363, 259231, 275582,
    248243, 275597, 103110, 81440, 75664, 181962, 113439, 185352, 271539, 260412, 199879, 275601,
    275626, 160729, 118681, 210177, 244931, 5263, 60503, 172271, 207946, 158073, 173289, 221022,
    171697, 115939, 120767, 178398, 275645, 275657, 169303, 227437, 103465, 275678, 237514,
    258723, 198375, 73188, 78628, 266445, 241515, 233524, 275692, 124269, 191747, 261580, 275708,
    126268, 143470, 178810, 275722, 215381, 120275, 52010, 208501, 164028, 147394, 70345, 213457,
    194568, 15884, 202450, 15915, 260505, 202489, 162728, 6269, 82311, 275730, 34898, 205286,
    178936, 6301, 252434, 162844, 214690, 238099, 275749, 82437, 71408, 6462, 196774, 193065,
    6606, 243739, 275769, 192037, 217600, 39921, 275780, 6692, 23174, 127152, 275803, 193503,
    165361, 16400, 199176, 275810, 16417, 259973, 247183, 6807, 202641, 205079, 275827, 131146,
    243781, 275850, 217748, 255625, 228079, 68207, 232617, 110551, 23328, 230500, 168120, 104896,
    251737, 260557, 275864, 275885, 121498, 138785, 192076, 150068, 156137, 6963, 82861, 32496,
    167566, 167570, 111609, 264452, 167625, 68352, 213831, 236588, 275890, 263207, 222310, 221768,
    17203, 275912, 62906, 275922, 160448, 275940, 189689, 205322, 150989, 94075, 253574, 235381,
    83263, 237039, 163234, 43013, 275956, 254320, 234994, 203276, 125368, 40670, 236807, 260665,
    228340, 275980, 161126, 198860, 244313, 163350, 261899, 148771, 179701, 98379, 256232, 156587,
    163472, 179837, 275984, 139314, 63450, 172625, 228491, 139437, 276008, 267914, 276020, 276045,
    276050, 76124, 276070, 125689, 276088, 85471, 276110, 262055, 276127, 73511, 276142]
private theorem eq6c450 : m6c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [181192, 47219, 26142, 23885, 18384, 23890, 210830, 203632, 107668, 88327, 63984, 47009, 30285,
    95966, 53999, 63945, 30361, 74411, 332, 47309, 7474, 181424, 7645, 139727, 30260, 68914,
    18744, 24959, 83741, 69301, 8047, 176338, 128682, 676, 84638, 139919, 193273, 235509, 132770,
    144391, 43996, 36442, 93880, 182502, 121544, 100735, 106035, 149205, 74902, 36395, 84984,
    70997, 255823, 151049, 183853, 1071, 71134, 92662, 168491, 64452, 28304, 220243, 182431,
    112146, 85774, 211884, 167941, 19478, 70893, 133212, 181636, 211898, 135244, 183290, 131646,
    70871, 181668, 200540, 28116, 9590, 20022, 182474, 113857, 30015, 12004, 129020, 125956,
    210656, 92757, 112276, 229521, 93970, 48111, 69612, 1014, 28324, 9868, 169094, 114162, 134532,
    57701, 27789, 76875, 134444, 36948, 36717, 1857, 48734, 56710, 219052, 11964, 249138, 89878,
    112012, 79914, 125861, 2509, 92953, 184523, 237101, 80425, 72455, 190294, 190841, 4038,
    120044, 135970, 211440, 140280, 72194, 145455, 226020, 90332, 183003, 8969, 19166, 79332,
    190499, 69246, 71866, 184012, 25089, 44349, 160023, 200921, 106576, 181576, 21289, 48494,
    101449, 45952, 140593, 49021, 176871, 122447, 20066, 171981, 96254, 56815, 150487, 129150,
    205779, 122240, 162038, 28200, 69462, 121561, 95018, 89281, 145655, 2485, 114778, 12132,
    174964, 131967, 223517, 120960, 12317, 120532, 212662, 177159, 58066, 12526, 162096, 267504,
    235494, 200977, 90229, 223624, 267353, 122812, 177530, 276150, 80819, 4319, 4325, 233997,
    219887, 4437, 74252, 243447, 87874, 30697, 240353, 128317, 81506, 237352, 32160, 207851,
    14715, 213052, 5240, 173040, 38976, 276173, 265278, 259247, 272891, 267315, 182904, 276186,
    15377, 217451, 61534, 251053, 15853, 124490, 251528, 252408, 221485, 211786, 195359, 179062,
    230722, 221778, 98147, 168863, 246252, 254358, 117779, 98483, 83431, 139358, 219782, 276206,
    240696]
private theorem eq7 : m6 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [7269]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [33851, 53, 78319, 43506, 47247, 31131, 30831, 88026, 69563, 190259, 183818, 27315, 47405,
    139773, 132950, 125828, 150396, 47553, 24244, 141832, 121855, 126855, 96015, 1386, 151623,
    94635, 139731, 111889, 182402, 410, 902, 215464, 19515, 77092, 54001, 227043, 9957, 135509,
    92686, 165441, 56273, 111355, 166111, 77601, 28711, 159832, 34405, 48179, 64771, 45690, 33534,
    19702, 194826, 187506, 2212, 159918, 48881, 1729, 48974, 24774, 128878, 44223, 95034, 231509,
    96326, 92969, 66640, 50315, 3459, 136021, 12385, 154816, 209955, 109819, 189987, 102939,
    195546, 134298, 81672, 264991, 5527, 218663, 81882, 264652, 210352, 276219, 238442, 162938,
    276226, 63039, 171829, 45360, 276249]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [7269]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -1, -3) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [63807, 53, 70604, 78319, 43506, 68769, 63867, 68826, 88026, 69563, 225904, 27315, 47553,
    141832, 96015, 275023, 161314, 41285, 27252, 21205, 54542, 126855, 139731, 24993, 199816,
    78861, 181514, 168501, 192611, 111355, 28218, 11605, 220035, 902, 144923, 183888, 149380,
    135505, 156707, 49430, 89926, 89951, 92969, 50315, 182402, 41585, 77092, 65412, 34431, 45690,
    85822, 214288, 30555, 133152, 89153, 149273, 3052, 233760, 101469, 71154, 250950, 108563,
    200591, 214436, 9308, 69425, 84773, 127119, 184392, 173487, 174949, 96326, 209844, 169219,
    26930, 195546, 216600, 243253, 90663, 75491, 269479, 81623, 264652, 61272, 191959, 118111]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -3, -1) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [33851, 35364, 53, 26145, 47247, 31131, 214874, 107645, 210830, 35406, 47273, 139881, 29630,
    71497, 41277, 139727, 159832, 53858, 204522, 111257, 74411, 95952, 92412, 139731, 43606,
    181402, 83686, 83741, 189700, 182402, 47405, 24959, 96015, 88026, 7645, 410, 27315, 27219,
    94635, 139773, 113487, 150396, 200208, 176338, 676, 181424, 64771, 225904, 36144, 105901,
    85612, 128734, 74100, 168491, 190259, 183793, 151623, 183939, 9590, 71805, 24384, 48268,
    71628, 126855, 151049, 149205, 232905, 24042, 24655, 182502, 121544, 171859, 134491, 144290,
    190695, 164614, 1919, 7618, 71120, 92662, 1014, 106131, 20278, 28304, 74902, 100852, 734,
    54793, 36654, 2212, 239808, 211440, 210031, 43852, 77056, 45690, 94857, 19565, 118429, 211884,
    79688, 49793, 48881, 48974, 111711, 163776, 9149, 9610, 206723, 94812, 46056, 212346, 56231,
    166111, 267939, 161687, 75356, 25369, 267504, 189987, 71292, 102939, 223564, 70730, 48097,
    34405, 34131, 19702, 85858, 69696, 66326, 27789, 45952, 109652, 128878, 176871, 41692, 34214,
    233615, 48734, 42881, 198462, 20066, 92584, 171981, 149562, 259884, 56273, 50060, 96254,
    205779, 122240, 89878, 209898, 88546, 121561, 89281, 95034, 145655, 12119, 77379, 254646,
    66638, 66640, 266144, 209840, 72455, 4054, 3459, 149519, 12385, 102340, 58066, 118479, 194453,
    238647, 94432, 46651, 21931, 140767, 235295, 209955, 136667, 86527, 98832, 199617, 11631,
    99228, 152376, 100281, 57624, 98875, 22679, 229020, 134298, 263369, 81664, 189746, 218663,
    264652, 190037, 217451, 189666, 276259, 134834, 127649, 213533, 276279, 168344, 252488,
    162938, 141449, 230435, 138404, 276288, 272265, 276316, 275370, 257914, 217838, 141533,
    276335, 91605, 53118, 203155, 255644, 221778, 83156, 53374, 276249, 276206, 163553]
private theorem eq12 : m6 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-4, -3, -3) (0, 1, 1) c12
  = m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [181192, 70604, 78319, 43506, 30831, 1386, 108084, 69563, 47009, 26379, 384, 235505, 332, 53999,
    111889, 8986, 106035, 68914, 26552, 36442, 70871, 3239, 75124, 50315, 136021, 183849, 1071,
    77092, 227043, 19478, 188735, 142530, 239824, 232685, 125861, 11095, 96810, 122675, 166438,
    21019, 30697, 210352, 179062]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [78319, 76167, 181459, 108084, 1386, 78337, 134900, 69563, 134776, 235505, 384, 182981, 41320,
    35425, 36442, 43822, 53997, 48209, 111889, 70836, 200342, 106035, 27251, 113723, 78972,
    183849, 42838, 26552, 205379, 181576, 142530, 3239, 9292, 75124, 232685, 11095, 112276,
    145756, 177461, 90229, 206847, 21019, 67105, 155477, 221191, 61383, 52059, 147571, 53132,
    204183]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [43504, 76167, 105815, 108084, 109444, 1386, 85640, 134900, 78337, 384, 161315, 332, 111889,
    43822, 27251, 43049, 1071, 48209, 160597, 8986, 70836, 106035, 113723, 194393, 227043, 183849,
    134817, 181576, 109406, 135494, 35658, 9292, 75124, 232685, 111355, 125861, 3322, 96810,
    112276, 177461, 149316, 206847, 21019, 97000, 151837, 67105, 61383, 52059, 147571, 230298,
    179062, 167338, 257897, 276338, 214765, 63039, 192431, 166266]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [70604, 78319, 43506, 30831, 85582, 32785, 384, 69563, 235505, 8990, 168501, 53999, 8737,
    132850, 88056, 68914, 85822, 33534, 36440, 68967, 134444, 195629, 50315, 136021, 42838, 26552,
    113723, 194768, 19478, 106576, 3247, 75124, 232685, 125860, 194285, 11095, 92969, 127609,
    28629, 122675, 145756, 67105, 30697, 61383, 224689, 147571, 202585, 179062, 228252]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [33851, 0, 53, 47247, 105815, 31131, 35406, 203632, 88325, 139881, 108084, 47009, 74411, 139727,
    139731, 92412, 43698, 204522, 109444, 85640, 43606, 111257, 88026, 24959, 30361, 95952, 88715,
    27219, 183818, 36179, 7509, 410, 36144, 676, 18525, 384, 69309, 109457, 74100, 181402, 332,
    47553, 182402, 139773, 113487, 7616, 151623, 121926, 187506, 27315, 168491, 232905, 132950,
    19515, 64771, 128734, 190259, 121544, 24774, 125828, 1386, 71628, 182502, 227043, 9590,
    183849, 1071, 92662, 194393, 111889, 194826, 211884, 188735, 48974, 128878, 43852, 34405,
    54009, 182431, 1014, 106131, 24653, 19565, 19702, 134491, 79688, 181576, 159918, 57701, 21306,
    32888, 28116, 10154, 111355, 166111, 210031, 207043, 223564, 43049, 71120, 71805, 142149,
    54793, 69696, 169582, 49793, 132645, 1729, 45952, 9149, 25206, 69425, 56273, 11970, 96254,
    12004, 127119, 205779, 125861, 145655, 21605, 152038, 92953, 156772, 154644, 66654, 96810,
    209840, 72455, 161667, 50769, 77601, 12385, 212662, 237998, 214366, 89519, 58066, 10376,
    37310, 118479, 46651, 270268, 35685, 154816, 149316, 140035, 209955, 90271, 21019, 71292,
    177204, 229251, 86527, 195546, 129464, 142730, 79558, 69525, 58466, 151837, 67105, 152376,
    100279, 98875, 243447, 229020, 134298, 201936, 276356, 5240, 29073, 218663, 266253, 210753,
    137905, 276383, 264652, 210352, 217451, 276219, 189666, 276259, 23107, 270429, 221347, 193034,
    52047, 238442, 186222, 61717, 211786, 230298, 276396, 167338, 162938, 141439, 23325, 251697,
    258607, 257914, 217838, 186722, 276331]
private theorem eq17 : m6 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-4, -1, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [7269]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [76167, 68793, 107645, 210830, 47309, 43837, 96015, 43504, 78337, 63861, 134900, 85612, 200208,
    74902, 43822, 142342, 28304, 70836, 7645, 83741, 8432, 34131, 48209, 36552, 48179, 134817,
    113723, 160597, 205745, 183939, 27789, 111711, 135494, 176828, 88546, 232685, 77379, 92757,
    248057, 21730, 102340, 66000, 25480, 206847, 97000, 98832, 199617, 81664, 219703, 52059,
    276408, 110603, 141533, 243003]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [7269]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [7269]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [181192, 70604, 43506, 78319, 35364, 53, 210830, 23885, 32785, 47273, 95966, 29630, 41285, 7474,
    69563, 18744, 30831, 88026, 53999, 83741, 181424, 410, 139731, 85582, 53858, 139773, 27315,
    7645, 96015, 18692, 68914, 94635, 150396, 176338, 8737, 77092, 26379, 132770, 211338, 193273,
    225904, 235509, 24244, 78861, 676, 64485, 125828, 7962, 141832, 168501, 211874, 100868, 8879,
    88377, 94690, 171859, 132850, 55016, 8990, 24538, 24384, 113611, 182502, 139807, 70871,
    192611, 24270, 182402, 34405, 85822, 24655, 126855, 19478, 149205, 156946, 50315, 54001, 1014,
    33534, 34071, 199816, 131646, 1309, 43996, 118429, 36440, 28304, 74902, 79332, 211010, 98900,
    3052, 49021, 101013, 1919, 214436, 9308, 56231, 28003, 194285, 11178, 154668, 28218, 131988,
    136021, 45690, 27610, 7903, 121544, 72326, 71866, 121937, 76875, 134444, 45952, 135505,
    168369, 9610, 164614, 10206, 41692, 65262, 34318, 233615, 48734, 12880, 189879, 129020,
    125860, 2509, 92969, 66638, 28629, 28225, 80425, 56947, 140305, 184426, 57088, 66840, 44699,
    145455, 267504, 229259, 195546, 11605, 902, 19524, 26552, 8969, 19788, 65109, 216130, 160023,
    169582, 140593, 212571, 3247, 36717, 255666, 43218, 20066, 46056, 9806, 219048, 239824, 10914,
    84773, 96254, 95018, 89281, 95034, 11095, 125972, 96326, 152294, 50223, 181214, 12317, 3459,
    149501, 44581, 12385, 72591, 102324, 10376, 12432, 11390, 58175, 41745, 136117, 37453, 177327,
    140767, 169219, 12526, 66921, 26930, 189987, 177351, 136667, 86527, 276421, 77816, 240890,
    225560, 276150, 242352, 271455, 80819, 261147, 162213, 195996, 276442, 276463, 157330, 157421,
    197782, 276472, 260876, 143052, 137182, 4909, 123219, 166841, 205490, 276482, 30674, 30697,
    240353, 169256, 32160, 263369, 269500, 276173, 81672, 264991, 218663, 253083, 276502, 264652,
    110392, 61272, 217451, 155230, 251528, 147545, 215013, 127649, 213533, 61792, 205687, 191959,
    252801, 32324, 165192, 233501, 179062, 271970, 62251, 230664, 225752, 203155, 171820, 276522,
    125421, 187073, 105420, 276535, 209565, 276206, 244467, 163553]
private theorem eq22 : m6 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-4, -3, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [47219, 18384, 31146, 35386, 105833, 107668, 68769, 30285, 47009, 139727, 76754, 30361, 35888,
    63945, 54542, 47309, 8047, 199536, 70997, 255823, 26358, 149194, 220243, 69612, 112146, 19166,
    139919, 181514, 47771, 200540, 200591, 141927, 85261, 89951, 209844, 72455, 70730, 181636,
    21205, 135244, 168491, 19565, 144917, 106035, 64982, 149273, 21306, 48494, 71154, 250950,
    101227, 239808, 27972, 254456, 94812, 102101, 162051, 50727, 131967, 195629, 110975, 145756,
    71292, 58377, 121571, 267353, 170121, 78059, 237352, 228947, 265786, 246219, 45360]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [33851, 26145, 31131, 105833, 107645, 139881, 181402, 35406, 139727, 63945, 68769, 47405,
    100509, 108193, 24959, 74411, 151049, 210031, 70730, 26341, 168491, 48268, 112156, 68967,
    71628, 47771, 70997, 55232, 200540, 195629, 127609, 75356, 71292, 85612, 106131, 144917,
    69322, 144290, 36654, 69696, 111711, 239808, 1857, 128878, 254456, 176871, 94812, 92584,
    102101, 251107, 133014, 209844, 72455, 161687, 58066, 145756, 102939, 11631, 276555, 134298,
    190037, 224689, 147571, 272265, 53374, 276574, 276249, 118019]
private theorem eq24 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [33851, 47219, 31131, 108084, 107645, 139881, 35406, 47009, 139727, 63945, 181402, 30361,
    128682, 47405, 100509, 24959, 74411, 159832, 43852, 151049, 210031, 70730, 168491, 112156,
    71628, 85612, 19702, 106035, 36654, 69696, 48494, 111711, 239808, 128878, 176871, 94812,
    92584, 113857, 56273, 133014, 72455, 237998, 58066, 71292, 58377, 102939, 98832, 199617,
    134298, 190037, 15849, 144680, 162938, 272265, 83156, 45360, 276249]
private theorem eq25 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47219, 18384, 31146, 107645, 35386, 105833, 68769, 47009, 76754, 85612, 108193, 255823, 35888,
    47383, 199536, 47309, 100494, 149194, 63945, 70730, 69612, 69289, 26358, 54920, 220243, 47460,
    1425, 112156, 47771, 69322, 141927, 108609, 102101, 89951, 127609, 190792, 251107, 209844,
    48322, 19688, 21205, 214289, 87191, 94610, 144917, 183684, 149273, 3014, 240221, 172050,
    21306, 101227, 3251, 128878, 122623, 50674, 50727, 195629, 112267, 145756, 44771, 11631,
    201105, 129512, 170121, 276580, 276555, 134298, 249292, 249937, 228947, 265786, 246219,
    251900, 53374, 276574, 118019]
private theorem eq26 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [7269]
private theorem eq27 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [63807, 181192, 63852, 32785, 78319, 210830, 42354, 68769, 47309, 105850, 35888, 63945, 47383,
    68914, 181438, 144, 27240, 76754, 47009, 193273, 41285, 29668, 18744, 190415, 182402, 176219,
    7571, 33888, 33884, 31370, 43732, 222393, 223088, 188951, 151610, 275023, 121900, 190167,
    149194, 181514, 206332, 149179, 29822, 132770, 69139, 8652, 70871, 43781, 88104, 54756, 74902,
    47742, 54920, 204394, 255823, 92625, 35607, 36309, 220243, 188333, 183684, 64726, 54542,
    100735, 101003, 144939, 171859, 181636, 223116, 88369, 41585, 902, 19688, 27307, 76589, 69612,
    8737, 100934, 92506, 54583, 28304, 77092, 69259, 211898, 92662, 26284, 33534, 36472, 26552,
    85822, 19524, 94857, 33617, 34445, 55496, 194849, 169584, 109167, 55560, 210913, 231031,
    56618, 101469, 89072, 113219, 165457, 48788, 55732, 55753, 101592, 46071, 165441, 33251,
    87450, 174931, 246541, 109967, 156707, 125909, 96311, 227033, 174949, 152056, 156946, 169653,
    95129, 84859, 145455, 26967, 64982, 19788, 9050, 77288, 55094, 72351, 133152, 9858, 55380,
    149273, 176589, 114582, 121966, 194239, 144423, 9451, 21306, 76875, 71154, 140593, 250950,
    135505, 140174, 31837, 9590, 161974, 101227, 3247, 200567, 212583, 132995, 214431, 198232,
    200591, 140644, 198246, 69779, 194413, 149440, 9832, 72059, 169767, 127119, 69462, 111355,
    49445, 76368, 85261, 102075, 107886, 129020, 31878, 11178, 205422, 200774, 156773, 195525,
    66683, 154668, 110975, 44511, 56941, 80425, 209844, 145756, 156840, 157018, 57398, 172169,
    231563, 177351, 30642, 66044, 121571, 216600, 142730, 87511, 184012, 89153, 44349, 134545,
    140488, 24748, 55939, 140546, 111276, 161768, 256404, 113764, 209881, 184085, 152219, 9748,
    188293, 20121, 149579, 102023, 173191, 131951, 89878, 28003, 95018, 29899, 50674, 89951,
    50727, 174964, 92969, 111376, 56385, 28629, 2599, 200638, 50321, 3613, 109746, 74555, 31715,
    46152, 106949, 114837, 3702, 30526, 57221, 26888, 72263, 96579, 200977, 90229, 98861, 142169,
    76862, 48494, 134444, 44375, 28116, 10198, 106245, 237041, 125887, 88205, 12157, 37163, 33314,
    142679, 90171, 126036, 66840, 101819, 31757, 76410, 57321, 66921, 90416, 22311, 114908,
    233809, 77839, 204729, 170168, 181773, 76417, 276580, 115068, 129570, 207174, 276150, 93304,
    261126, 271455, 67324, 4319, 76908, 170268, 170301, 59175, 271474, 166174, 195972, 4526,
    195059, 13480, 266839, 72983, 271491, 276603, 228943, 262858, 207598, 38590, 276613, 162460,
    262879, 59833, 276639, 14495, 227363, 261420, 30697, 166993, 256595, 266307, 155947, 130162,
    127834, 133079, 81506, 207843, 115765, 194114, 276655, 167039, 86774, 269500, 51299, 268620,
    204900, 118746, 276670, 247388, 103553, 137788, 22883, 116164, 224374, 108766, 143232, 276680,
    185731, 191688, 46885, 39316, 108768, 223231, 275159, 158468, 249924, 265187, 247565, 251474,
    147058, 224526, 167171, 78628, 217451, 67834, 219771, 116445, 132413, 232791, 31042, 208467,
    265786, 52014, 112610, 162592, 164028, 70345, 150655, 151283, 155230, 272449, 276698, 73269,
    217542, 182019, 276717, 214643, 276734, 211796, 61754, 202528, 61775, 116833, 246219, 272245,
    191988, 6446, 217748, 138556, 142079, 233198, 224914, 269707, 261657, 232400, 138702, 218779,
    144217, 124934, 256035, 104896, 23369, 186595, 105001, 246335, 16835, 251760, 276740, 68395,
    188682, 276762, 195190, 105200, 117532, 108868, 31088, 117567, 68443, 148302, 272536, 192264,
    256908, 276768, 222310, 253485, 263639, 266600, 261812, 148456, 192311]
private theorem eq28c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1, 1)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [86959, 91658, 256931, 276795, 160343, 276801, 76056, 174698, 63278, 23543, 251941, 239594,
    192457, 95771, 256134, 179701, 117920, 98339, 125646, 159609, 174785, 276820, 163512, 179964,
    253725, 244467, 276008, 203486, 139467, 42273, 118111, 230842]
private theorem eq28c450 : m28c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1,
  1) c28c450 = m28 := by decide +kernel
private theorem eq28 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1, 1)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat := [7269]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-4, -1, 3) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [47219, 43506, 7308, 23856, 35364, 70604, 47252, 31146, 132550, 53880, 95966, 105833, 176263,
    88026, 29630, 100494, 24377, 47488, 78360, 142113, 45673, 85514, 7645, 204268, 96015, 35460,
    83741, 214243, 161308, 135120, 18964, 78710, 222109, 64485, 69563, 197452, 181050, 180251,
    47972, 172736, 150396, 94610, 222414, 199536, 200109, 166289, 113611, 54746, 85146, 8990,
    149205, 21205, 106315, 183888, 64830, 192611, 69195, 69586, 45690, 35570, 126855, 168501,
    50315, 78902, 135310, 85208, 34071, 140097, 87191, 135367, 30893, 65561, 55295, 219048,
    239824, 125860, 2509, 207000, 28218, 56947, 260817, 229259, 136667, 24538, 106522, 69289,
    43200, 65109, 98900, 160023, 57675, 233760, 101449, 151893, 45952, 193425, 36717, 244740,
    255666, 9161, 27972, 46042, 20064, 96254, 49430, 21593, 200751, 75178, 189879, 102101, 96292,
    194285, 11095, 95096, 96326, 50223, 195629, 120960, 140767, 44699, 20988, 85311, 74224, 34027,
    48322, 54009, 108243, 113496, 26358, 72326, 121937, 216130, 3014, 111681, 172050, 106576,
    133120, 206702, 161528, 184272, 9610, 164614, 211602, 108563, 206595, 190739, 233615, 141927,
    194917, 114055, 198321, 205799, 199556, 107859, 94379, 89281, 75198, 211435, 108317, 11108,
    3367, 169219, 177334, 267504, 175917, 210043, 199610, 43177, 199072, 134041, 170121, 115006,
    225560, 268457, 162209, 195996, 242136, 22487, 268031, 254464, 176097, 137536, 240353, 128317,
    5242, 263369, 81623, 249937, 15322, 276841, 228947, 227749, 215013, 275730, 104295, 61792,
    205687, 6303, 252438, 191959, 191983, 272284, 40182, 168120, 276859, 62251, 251737, 104942,
    275864, 198059, 104988, 275885, 62666, 148356, 276869, 118019, 139437, 163569]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-4, -3, 1) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [26142, 23978, 53, 139880, 78669, 30361, 33188, 141832, 70679, 85595, 225904, 135059, 27252,
    43073, 187474, 64278, 118329, 27480, 164, 161272, 27443, 36395, 8572, 189137, 79223, 48038,
    79171, 114566, 156360, 160038, 10996, 50137, 77384, 33717, 90332, 10534, 42410, 135244, 1055,
    36232, 113638, 48965, 212570, 25196, 41692, 200711, 113857, 88997, 249138, 2470, 152294,
    65985, 10507, 58362, 229869, 44288, 11605, 129512, 240259, 30066, 168261, 59681, 157701,
    224113, 237352, 225680, 60447, 75762, 264631, 194737, 271970, 124848, 159160, 117606]
private theorem eq31 : m30 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -5, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [23885, 68766, 47277, 53, 200054, 410, 85595, 141832, 107773, 225904, 29636, 118329, 127021,
    126868, 83671, 53858, 100868, 1972, 200275, 199816, 31353, 8818, 42410, 1425, 255494, 209804,
    48113, 24384, 8969, 214289, 49021, 204600, 3251, 10996, 108609, 129153, 233331, 44288, 27354,
    34405, 1014, 48245, 112156, 131646, 118429, 211874, 69322, 142463, 114566, 222869, 48965,
    215107, 212571, 142546, 128878, 41692, 46056, 251023, 2470, 152294, 4014, 33717, 58396, 11631,
    129512, 276555, 231682, 123806, 110392, 147100, 271970, 273060, 117606]
private theorem eq32 : m30 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -7, 1) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [26142, 23885, 18376, 139880, 53, 30285, 83671, 29636, 225904, 141832, 135059, 127021, 139727,
    31353, 27480, 107773, 1972, 199816, 30361, 8969, 79234, 27252, 214288, 255494, 36395, 149380,
    200540, 100868, 135244, 183003, 112146, 131646, 88861, 144917, 8926, 26305, 71866, 49021,
    215107, 142546, 41692, 206628, 88997, 249138, 251023, 10996, 177028, 50137, 129153, 77384,
    134243, 4014, 58396, 11605, 90332, 220870, 237352, 225680, 123806, 276173, 75762]
private theorem eq33 : m30 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -5, 1) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 24 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [45434, 23885, 68766, 47277, 53, 78669, 200054, 33188, 410, 78795, 85595, 225904, 27443, 88805,
    126868, 128735, 27740, 100868, 118329, 8818, 145176, 50137, 1425, 19285, 209804, 149380,
    214329, 10814, 160656, 10996, 12087, 108609, 129153, 48113, 48245, 112156, 131646, 1055,
    20278, 211874, 114566, 80295, 48965, 25196, 128878, 41692, 200711, 258980, 2470, 152294, 4014,
    65985, 129512, 30066, 133878, 168261, 51025, 60447, 194737, 227803, 52352, 117606, 84488,
    275926]
private theorem eq34 : m30 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -7, 3) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [47219, 18376, 43506, 26142, 53880, 35958, 71515, 176263, 139880, 30361, 7531, 24364, 47488,
    30260, 18569, 7645, 95966, 204268, 107686, 83741, 119119, 175879, 128682, 93880, 54746, 85146,
    176514, 151671, 64278, 139727, 161272, 135059, 84638, 139919, 113638, 27763, 42410, 27252,
    214243, 8926, 200109, 36395, 192611, 189137, 65412, 144923, 255494, 85774, 1366, 24993, 85208,
    140097, 27480, 64830, 34027, 1209, 27700, 214288, 43214, 7701, 35570, 183853, 48326, 1055,
    64639, 240214, 129091, 55462, 55152, 79856, 122496, 207000, 56947, 89379, 66779, 58396, 80200,
    210043, 197704, 7659, 135244, 1294, 44103, 183003, 48340, 113496, 79332, 135367, 134532,
    128126, 131668, 76235, 101076, 101449, 149380, 10098, 200540, 206702, 45952, 27972, 149439,
    46929, 182474, 154747, 230929, 219048, 160038, 160060, 129136, 121561, 74120, 177028, 94379,
    50137, 2509, 69871, 99833, 114778, 92757, 145786, 223517, 159979, 65302, 69886, 120960, 37771,
    20988, 199610, 90332, 142233, 78902, 1272, 108243, 26366, 72326, 66209, 1594, 87534, 65483,
    132599, 180550, 200921, 192775, 106576, 194894, 56028, 20485, 66396, 184272, 164614, 175374,
    141927, 20052, 20066, 9308, 69417, 189229, 194930, 113857, 88997, 55799, 9841, 176647, 28459,
    249138, 21556, 79914, 89281, 159965, 163847, 95055, 77384, 86237, 95096, 12984, 78482, 177334,
    12524, 267506, 170072, 229869, 12686, 83906, 276421, 97075, 243253, 166546, 261115, 90529,
    276892, 99326, 90663, 166626, 4437, 195986, 242136, 261189, 242761, 231318, 270008, 207537,
    157701, 207579, 152647, 276902, 94538, 87874, 224113, 269479, 185352, 237352, 32160, 120166,
    14715, 225680, 75762, 248362, 158099, 264631, 118887, 210775, 208318, 231971, 15439, 15453,
    124490, 238436, 158689, 275730, 221485, 211786, 205286, 205028, 252434, 195359, 202622,
    239272, 32294, 224795, 68207, 236504, 23328, 62251, 212152, 251737, 104942, 276924, 213853,
    275890, 159294, 276930, 276871, 63023, 275444, 267091, 242779, 274982, 92160, 181391, 23747]
private theorem eq35 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-4, -1, 1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [33850, 87173, 76169, 23890, 70604, 68826, 134777, 100494, 43073, 24416, 128525, 47404, 70679,
    18783, 169486, 105885, 206307, 70997, 35460, 31194, 41615, 33917, 23978, 24377, 33188, 69183,
    7600, 220035, 214310, 1386, 36232, 8572, 42848, 48038, 161314, 18664, 21205, 180455, 100979,
    83784, 223463, 260825, 106201, 19071, 135230, 79223, 111650, 176275, 1338, 142496, 184254,
    171463, 151075, 211037, 25196, 135872, 66450, 184114, 102709, 155639, 71216, 65906, 89686,
    34244, 22007, 72738, 28846, 75258, 10534, 186090, 155208, 104826, 34996, 82737, 275864,
    216308, 253609]
private theorem eq36 : m35 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -1, 3) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [23885, 23890, 31146, 70604, 132550, 68826, 63867, 47252, 88026, 7308, 139750, 100494, 29636,
    96015, 107668, 142113, 30285, 197452, 85514, 31353, 187474, 222414, 181050, 1972, 70997,
    161314, 24377, 69563, 134887, 21205, 108992, 113611, 126855, 64485, 149205, 87191, 168501,
    79234, 28218, 78710, 180251, 107773, 35460, 69195, 106319, 131646, 3052, 233760, 79707, 65561,
    151893, 200751, 184392, 50223, 233331, 50315, 220035, 34431, 112146, 215731, 69246, 71866,
    28324, 160023, 25127, 118506, 128805, 69729, 49021, 211602, 1903, 214436, 246456, 56838,
    96257, 198325, 251023, 75178, 189879, 102101, 96326, 70052, 58426, 199074, 251147, 242461,
    75491, 132120, 240353, 5242, 81623, 249937, 15322, 276841, 61297, 116662, 6301, 191959,
    124848, 255625, 208907, 275864, 198059, 179837]
private theorem eq37 : m35 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -3, 1) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [33850, 76169, 23890, 63867, 68826, 70705, 139750, 47252, 29636, 142113, 203632, 7308, 30285,
    8933, 181050, 149205, 8572, 107668, 70997, 33917, 206317, 31194, 160566, 7600, 77067, 107773,
    33188, 8792, 79234, 180251, 112146, 48038, 100979, 125808, 75046, 75258, 220035, 180455,
    111650, 106532, 19075, 1687, 142496, 151893, 49843, 171463, 20478, 25196, 244740, 1903, 48734,
    44223, 96257, 125861, 3322, 37210, 233331, 41546, 22007, 249897, 190325, 160083, 241348,
    156512, 85073, 73950, 15377, 104238, 182065, 196943, 249983, 110551, 275864, 253609, 179837,
    228491]
private theorem eq38 : m35 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -1, 1) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 24 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [87173, 35364, 31146, 70604, 23978, 105833, 134777, 47252, 139750, 43073, 7308, 100494, 142113,
    187474, 197452, 128525, 181050, 85514, 205226, 161308, 222414, 70679, 78669, 78710, 33188,
    222109, 113611, 33917, 69563, 64485, 45673, 180251, 24377, 35460, 96015, 21205, 176275, 48038,
    87191, 172736, 108992, 36232, 168501, 8572, 176972, 42848, 198874, 1338, 221999, 149205,
    44051, 57675, 30893, 75046, 101681, 125860, 262755, 50223, 260825, 33717, 10534, 69195, 69586,
    79223, 47972, 156360, 3014, 151893, 55592, 10095, 25196, 244740, 246456, 84773, 65747, 156422,
    96257, 198321, 189879, 102101, 84054, 2470, 12652, 85311, 75276, 199074, 198258, 212777,
    132120, 276445, 59681, 201620, 178020, 276951, 240353, 115753, 194737, 6303, 191959, 124848,
    40182, 275864, 275885]
private theorem eq39 : m35 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -3, 3) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [45434, 68766, 43506, 23856, 35364, 53, 31146, 70604, 29630, 35911, 85488, 100494, 78699,
    120494, 134854, 47488, 78669, 24377, 200054, 105833, 27252, 78360, 410, 43073, 45445, 85595,
    164, 70679, 35460, 205226, 180251, 214243, 213, 18688, 161308, 140025, 181050, 95976, 33188,
    43722, 69563, 222109, 32936, 187474, 118329, 64485, 53858, 27443, 69012, 113611, 79086,
    155441, 27740, 76483, 36232, 79171, 71139, 19285, 54124, 27480, 27653, 203719, 200361, 192611,
    24270, 96015, 42848, 34027, 48322, 48205, 79223, 180356, 8990, 69586, 106315, 920, 34071,
    43214, 89010, 140097, 168501, 156360, 55269, 9841, 50137, 77384, 69195, 27354, 69289, 176275,
    48038, 1055, 87191, 72326, 176972, 121937, 3014, 1645, 57675, 71954, 189516, 106576, 55184,
    200508, 3083, 113357, 101449, 48965, 151893, 211037, 149415, 164622, 25196, 204609, 223463,
    164242, 190739, 135872, 194917, 216575, 114055, 55795, 160038, 10996, 49430, 145176, 25289,
    102101, 75198, 96284, 84054, 50223, 69886, 195629, 111419, 145363, 121030, 66808, 126904,
    199610, 36128, 54009, 73562, 26366, 114566, 151057, 218322, 259679, 98900, 216130, 44051,
    242263, 172050, 140500, 192771, 65561, 149380, 214329, 151085, 246618, 131926, 175374, 41692,
    214436, 149437, 200711, 75046, 44255, 84018, 156422, 12087, 108611, 216159, 106824, 56332,
    125860, 215490, 252834, 205979, 3303, 152296, 100137, 89371, 2621, 243195, 11373, 194071,
    3630, 90138, 42666, 133274, 93069, 106972, 89613, 37453, 37471, 65985, 260825, 209940, 10507,
    57414, 175917, 75235, 43177, 10534, 44771, 97074, 129512, 166546, 90529, 240259, 30066,
    276961, 168261, 171568, 276989, 162209, 199660, 212832, 256468, 91058, 217151, 178020, 224113,
    237352, 60447, 276993, 75762, 103472, 141220, 143223, 208183, 61179, 15322, 277014, 276841,
    228947, 239182, 71403, 134162, 277038, 194737, 147557, 104295, 205687, 6303, 191959, 16062,
    221675, 159160, 82985, 117606, 148356, 84488, 85095, 105420, 248836, 276535, 182268, 277043,
    209475, 215942, 95800, 159577]
private theorem eq40 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-4, -3, 3) (0, 1, 1) c40
  = m40 := by decide +kernel
private noncomputable def c41 : List Nat := [7269]
private theorem eq41 : m40 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -5, 7) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [47252, 47277, 7308, 27155, 78795, 45673, 126835, 18836, 70817, 225904, 126868, 88026, 7645,
    150396, 64643, 113723, 47972, 198442, 100868, 106522, 128735, 10814, 239824, 96292, 194285,
    56947, 119, 7659, 77056, 45690, 35570, 79106, 126855, 209828, 65109, 80295, 19893, 111681,
    184067, 244740, 128878, 264272, 219048, 20694, 258980, 96254, 11108, 28218, 4014, 58728,
    11390, 66816, 11446, 115006, 225560, 133878, 254464, 176097, 38696, 240353, 249016, 149972,
    261468, 277069, 61472, 277077, 52352]
private theorem eq42 : m40 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -7, 5) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [47219, 203617, 87173, 7308, 95966, 23978, 139880, 7347, 204268, 45673, 70817, 42410, 128525,
    194029, 161272, 54724, 134777, 36265, 30893, 45952, 7645, 189137, 7659, 106522, 135244, 45690,
    107733, 64912, 35570, 54746, 209828, 129091, 66403, 244740, 119151, 65747, 96292, 11108,
    56947, 198258, 277093, 157701, 22487, 176097, 87874, 227749]
private theorem eq43 : m40 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -5, 5) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 24 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [7269]
private theorem eq44 : m40 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-8, -7, 7) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 24 m44 maskTab R03.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 23 dirs19 dirs23 (1,2,4) (-4,3,3) (0,1,1) R03.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 23 dirs19 dirs23 (1,2,4) (-4,1,1) (0,1,1) R03.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (1,2,4) (-4,3,1) (0,1,1) R03.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (1,2,4) (-4,1,3) (0,1,1) R03.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done1 : Certified 19 23 dirs19 dirs23 (1,2,4) (-2,1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-1,-1) (0,1,1) R03.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-3,-3) (0,1,1) R03.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-1,-3) (0,1,1) R03.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-3,-1) (0,1,1) R03.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (1,2,4) (-4,-1,-1) (0,1,1) R03.union m6 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-5,-5) (0,1,1) R03.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-7,-7) (0,1,1) R03.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-5,-7) (0,1,1) R03.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-7,-5) (0,1,1) R03.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (1,2,4) (-4,-3,-3) (0,1,1) R03.union m6 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-1,-5) (0,1,1) R03.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-3,-7) (0,1,1) R03.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-1,-7) (0,1,1) R03.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-3,-5) (0,1,1) R03.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (1,2,4) (-4,-1,-3) (0,1,1) R03.union m6 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-5,-1) (0,1,1) R03.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-7,-3) (0,1,1) R03.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-5,-3) (0,1,1) R03.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-7,-1) (0,1,1) R03.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 23 dirs19 dirs23 (1,2,4) (-4,-3,-1) (0,1,1) R03.union m6 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 19 23 dirs19 dirs23 (1,2,4) (-2,-1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done27 : Certified 19 23 dirs19 dirs23 (1,2,4) (-2,1,-1) (0,1,1) R03.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done29 : Certified 19 23 dirs19 dirs23 (1,2,4) (-4,-1,3) (0,1,1) R03.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done31 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-5,3) (0,1,1) R03.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-7,1) (0,1,1) R03.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-5,1) (0,1,1) R03.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-7,3) (0,1,1) R03.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done30 : Certified 19 23 dirs19 dirs23 (1,2,4) (-4,-3,1) (0,1,1) R03.union m28 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-1,3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-3,1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-1,1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-3,3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done35 : Certified 19 23 dirs19 dirs23 (1,2,4) (-4,-1,1) (0,1,1) R03.union m28 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-5,7) (0,1,1) R03.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-7,5) (0,1,1) R03.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-5,5) (0,1,1) R03.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 23 dirs19 dirs23 (1,2,4) (-8,-7,7) (0,1,1) R03.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done40 : Certified 19 23 dirs19 dirs23 (1,2,4) (-4,-3,3) (0,1,1) R03.union m28 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done28 : Certified 19 23 dirs19 dirs23 (1,2,4) (-2,-1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done35 done40
private theorem done0 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,0,0) (0,1,1) R03.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done28

theorem complete : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,0,0) (0,1,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo5.R03.NegX
