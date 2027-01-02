/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R04Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R04.PosX
/-- Packed bitset 0 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask0 : Nat := sunMask% [
  "27fba227g10/05ff01affbfe8ffb889df98c8ffba8cdffc4f7ff22efff678dff8827fb2fffffff05ff201f",
  "ff0ffffffff5fd5499999923ef3fffffffe99f9c0f81f001f110f3b3f285fb38c5fdd4f3a3328981119185",
  "1423a332fffffff18f3855d556f98998f5f5fff3e3a7b3af3f81810181ff01b191f181f18995910f8dfba9",
  "d5ddc5f1f1018f81098faf21aba323ffffff818f2191990bb3e323f5f5550f81cf63af3f0181ff11ff1f11",
  "81ffffffff93911ff5f32fc5cdcff5d5ef0d81ffa3f72f23ef2fffffff118f2ff991fffffffff5f55g223/",
  "33af3f33a3ff33fff3f3a3f3ffffffbbbbaf7ff767f7efeff3f3237feff7b3a723bbababffffff33af63f3",
  "bf2b77e767ffffff4b81f023af3f0381202f9f00ffffff47f54493910087f320e7cdc4ff81004b8305ffff",
  "ff23a322ffffff838faf1f91021bc110f7f556818b80e7ef7f918320899f028183f081f300939340g14/83",
  "04f98b01f18f00e3a322ffffff91ffb1939302b3a322g12/23bf3f01f122ffffff7fd5f523f323b3b171f5",
  "f320c5dfe4f191680f912185d5f067f767ffffff23bff277f7661191aff5f57401c3ff23af3f23af22419f",
  "0401f3f011f38091930005f320c5cfc4ff8f000983f1818702ffa3b2ffffff058f30119302fffffffdf754",
  "45c5c4abefbf01f98005dff00181f001f18091918005f3a2f5cdc6f18180f981a1818580g13/19fa0fffff",
  "f518180fdf5d40f81f4afafff0f85ff0f9ff0ff81f04ffff49f91f3aff3f2dfddf5ffe7ffff81f3cf95f02",
  "fa3f2ffffff0f8ff23fb3f23fa3f2fffff4f1858a23afbf018580419f8401fff0f1f5a0d9958005f7a0cdc",
  "dccff85800985818185906bb7e6ffffff0f8fa8119592118f82f7f5d40181c0ffffff11911ff19f040181f",
  "f21f100b3b3221ff33fedcdc4f1a1225dc545a58500g12/018ff057d546119111f7f77681858ffffffff1f",
  "9c0839f008383f08ff30091b140f5f330c5cde4f1c1008d8f0191d5f1afa322ffffff898f20919302f1810",
  "0f5f55427a3bff7afbf67e7ef37bfe3ffffff37f3f3b7b3b7bffbfbe7efe7g12/a7a7af27a3a7ffffff27a",
  "ff337b3b3fffffff7f7f70ff1803fbf3f1f91118f9f980f81f20ff1009fbf001ff320cfcdc6ff8f208f898",
  "98f850fffa322ffffff0f8f201fb1f21f810ffff554f3a3cffffffff3934ff39f4ff381fffbf36ffbb95ff",
  "fffeff7cdfff7cf4ffb8f4ff7c54fffa36fffffffff8feff3f17ff3c14g14/bffbfc78128f19f24a981f0b",
  "1f120ffffffd5f764c5cde4f18120999131f98da8efffeeg12/d39122fffffff5f574"]

/-- Packed bitset 1 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask1 : Nat := sunMask% [
  "27fba227g10/05ff01affbfe8ffb889df98c8ffba8c5ffc4f7ff226fff678dff8827fb2fffffff05ff201f",
  "ff0ffffffff5fd5499999923af3fffffffa99f9c0f81f001f110f3b3f205f330c5fdd4f3a3320981119185",
  "1423a332fffffff18f3055d556f98998f5f5fff3a3a7b3af3f81810181ff01b191f181f10191910f8dfba9",
  "d5ddc5f1f1018f81018faf21a3a323ffffff818f21919103b3e323f5f5550f81cf23af3f0181ff11ff1f11",
  "81ffffffff93911ff5f32fc5cdcff5d56f0981ffa3f72f23ef2fffffff118f2ff191fffffffff5f55g223/",
  "33af3f33a3ff33bff3f3a3f3ffffffbbbbaf7ff767f7efeff3f3237fe7f7b3a723bbababffffff33af63f3",
  "bf2377e767ffffff0381f023af3f0381202f9f00ffffff47f54493910007f320e7cdc4ff81000b8305ffff",
  "ff23a322ffffff038f2f1f910213c110f7f556818380e7ef7f918320819f028183f081f300939340g14/83",
  "04f98301f18f00a3a322ffffff91ff31939302b3a322g12/23bf3f01f122ffffff7fd5f523f323b3b171f5",
  "f320c5dfe4f191600f912181d5f067f767ffffff23bff277f76611912ff5f5740183ff23af3f23af22019f",
  "0401f3f011f30091930005f320c5cfc4ff8f000983f1818702ffa332ffffff018f30119302fffffff5f754",
  "45c5c4abafbf01f180019ff00181f001f18091918005f3a2f5cdc6f18180f981a1818580g13/19fa0fffff",
  "f118180f5f5d40f81f42fafff0f85ff0f9ff0ff81f00ffff49f91f32ff3f2dfddf5ffe7ffff81f38f95f02",
  "fa3f2ffffff0f8ff23fb3f23fa3f2fffff4f1858223afbf018580019f8401fff0f1f5a091958005f7a0c5c",
  "dc4ff858009858181859023b7e6ffffff0f8fa0119592118f82f7f5d40181c0ffffff11911ff19f040181f",
  "f21f100b3b3221ff33fe5cdc4f1a1225dc545a18500g12/018ff057d546119111f7f77681858ffffffff1f",
  "140839f008383f08ff30091b140f5f330c5cde4f1c100898f0191d5f1afa322ffffff818f20919302b1810",
  "0f5f55427a3bff7afbf67e7ef37bfe3ffffff37f3f3b7b3b7bffbfbe7efe7g12/a7a7af27a3a7ffffff27a",
  "ff337b3b3fffffff7f7f70ff1803fbf3f1f91118f9f980f81f20ff1009fbf001ff320cfcdc6ff8f208f898",
  "98f850fffa322ffffff0f8f201fb1f21f810ffff554f3a3cfffff7ff3934ff39f4ff381fff3f36ff3b15ff",
  "fffeff7cdfff3cf4ffb8f4ff3c54fffa36fffffffff8feff3f17ff3c14g14/bffbf838120f19f24a181f0b",
  "1f120ffffffd5f764c5cde4f18120999131f98da8efffeeg12/939122fffffff5f574"]

/-- Packed bitset 2 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask2 : Nat := sunMask% [
  "g23/7ffffffeffffeg11/eeffffeg12/cffffeg18/9g16/5g20/dfff7fc5fffff5f6g11/efffdfcffe7f69",
  "fdfffdfedfcffe3g14/5fddf7ffcdfcfffffffff7f7g27/5fdg14/ddfdffffffcf83g10/a7f7ffffffefff",
  "ff9f9g12/df5efefffffffffafffffbfffffffeg21/eg11/bfbfffefffffffeg17/bg243/bg14/7g22/eff",
  "fffffff7fefffffeg15/7g26/7f7g11/93ffff7ffffffdff5f5fffffffff7fffffdfdfffff85ff3g11/7ff",
  "ffffffbfffff1ffbf3dff5fcfffdf6efeff7g11/effdff7efc7ffcff7fcg20/d3f4ffcbffffeffdffa3g16",
  "/dff7bfa7feg18/8g16/dg17/eefdffffffff9ffffffcg17/2g10/79f9ffffffff4g12/effffaffffff7ff",
  "7ffdff7fdg20/dff81f93g10/b3faffffff2g22/d6fefffffffff8ffff81fdffbg18/7ff7ffffddfeffd1f",
  "8ff93fffffdg28/c5fcg116/efffffffffcfffff5fffff6ffffffffdffffffff7fffffefcdfffffdg10/eg",
  "15/6fffffdffdffffeg117/efeg14/dg11/dcffffdg12/efefffffffff8fag11/efffffffffbfffffffbff",
  "fffeffdfffffdg108/6ff7f7g12/bfbffb6feffeeffffeffffff7ff7ffffefffffeffaffffffffeffffff7",
  "f7ffffff2g22/eg27/dfffff7g35/dfffff3g17/9fffff5g20/cffff8fffffffff7fcfff7fdfffffffff7f",
  "efffffffff3fcdff7fffffffcfffffeg12/dg16/d"]

/-- Packed bitset 3 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask3 : Nat := sunMask% [
  "g30/eg16/eeffffeg165/7f7g27/5g16/ddfdffffffcf8g12/7f7g56/eg21/eg11/bfbg11/eg17/bg258/7",
  "g22/efffffffff7feg75/dff5g25/c5g29/1ffbf7dff5g34/c7ffcff7g22/d3f4ffcg11/abg16/dff7ffa7",
  "g37/dg18/eg10/9g24/bg10/7dg67/dffa9f9g11/bbfaffffffbg80/3fag38/e7g140/7ffffffffdg23/dg",
  "32/dfffffffeg147/cg17/efefffffffffdfeg11/efffffffffbfffffffbfffffeg120/7f7g18/efeffeg2",
  "0/eg24/7f7ffffffbg50/dfffff7g41/7g17/dfffff5g35/7fcfff7g23/3fdg17/eg12/dg17/"]

/-- Packed bitset 4 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask4 : Nat := sunMask% [
  "g48/effffeg36/9g43/eg29/eg17/ebg35/7f7g27/5g16/dffdffffffcf8g11/a7f7g12/9f9g17/effffff",
  "fffag13/eg21/eg11/bfbg11/eg17/bg258/7g22/efffffffff7feg62/9g12/dff5g11/7g13/c5ff3g26/1",
  "ffbffdff5fdg23/effffffffc7ffcff7g23/7f6ffcbg10/abg16/dfffffb7feg18/8g16/dg18/eg10/dg24",
  "/bg35/eg43/dfff1f9bg20/bg35/effffeg27/7fffffffefff7fefff7g35/7feg116/efffffffffdg11/7f",
  "fffffffdffffffff7fffffefeg195/cg17/eg11/9fbg21/bfffffffbg126/7f7g20/effeg20/efffffeffe",
  "g15/7f7g63/7g41/7g23/5g20/effffbfffffffff7fffff7g11/7g11/7fffff7g44/"]

/-- Packed bitset 5 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask5 : Nat := sunMask% [
  "g48/effffeg53/dg26/eg47/ebg35/7f7g27/5g16/ddfdffffffcf8g11/a7f7g27/dfdg12/eg13/eg21/eg",
  "11/bg13/eg17/bg258/7g32/7feg62/dg12/dff5g11/7g13/c5ffbg26/1ffbffdff5fffffdg19/efffffff",
  "fc7ffcff7g23/7f4ffcbg10/a3g16/dfffbfb7g20/ag16/dg29/dg24/bg11/bfbffffffffdg12/effffag3",
  "8/dfffbf9bg20/ag35/affffag27/7fffffffefff7feg39/7g128/dg11/6ffffffffdffffffff7g41/eg16",
  "1/eg17/eg35/bfffffffbg126/7f7g20/effeg15/7ffffeg24/7f7g57/dfffff7g41/3g17/9fffff5g20/c",
  "ffffcfffffffff7fffff7g23/7fedg16/eg12/dg17/"]

/-- Packed bitset 6 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask6 : Nat := sunMask% [
  "g23/7ffffffeg17/effffeg12/cffffeg18/dg43/cffffffdg13/efffffcffeffeffffffdfedfcffeg15/d",
  "fdfffffcg12/7f7g27/5fdg14/ddfdg21/7f7g56/eg47/eg276/7g22/eg17/eg15/7g40/d7ffff7ffffffd",
  "ff5f5g23/cg15/7g14/5ffff7dff5g25/efffff7efc7ffeffffdg20/d7f6g14/eg17/dff7ffe7g20/cg16/",
  "dg18/eg10/dffffffcg28/7dg23/eg43/dg51/7g11/effffe7g34/efff7feg38/e7g128/cfffff5fffff7f",
  "fffffffdg14/efcdfffffdg10/eg15/7g13/eg134/dg11/dcffffdg12/efeg47/eg120/7f7g18/efeffeg2",
  "0/efffffeffeg15/7f7g63/7g41/7g23/5g20/cffffcfffffffff7fcfff7fdg11/efffffffff7fdg11/cg1",
  "8/dg17/"]

/-- Packed bitset 7 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask7 : Nat := sunMask% [
  "27fbf33g23/bffbfabffbffffffffcdfff6g11/78dffddfffbffffffff17ff701fff5g13/9999dd77g16/4",
  "fc7fc91f351ffbbfa8ffb7fd5fdf7ffffffcdff7f91b555fba3fffffffff1cf7f55d75ffb99fcfffffffbe",
  "3f7b3ffffaffffbfffffff7d7fdffffffbfbfff8ffbg14/8ff3f9fffffffba3f7g12/939g15/4f85cf7bff",
  "ff0bfdffffffff5fcg16/dffefcdcdefffffff0df7ffabf76fffefefffffff19cf6ff997g236/bbfffff7g",
  "11/7f7g21/7efefffffff7g12/babefffffff37ef63f3bf6g25/d7ffe5g12/d7f544fffffed7f76g13/5ff",
  "775g18/d7ffff5ff75fdff5f5fffffff1fbfff7ffff9ffff4g12/81f3f8fffffeg19/9fbf1fffffffba3ff",
  "fffffff1fff19393ffbbb3f2g12/bbffff99ffeg12/dffffffbfbffbfdff6fcddfe4g11/1edfff5g12/3bf",
  "ff2ffff6ff99fefffffff11dbffb3ffff23fff6g18/bfbbee05fb6fc5efefffffff0bfbf5g18/15cfff11b",
  "f4g121/2ffbffbfffff0ffdg13/dcffffdffffffaffbffdfddfdfffffffffbfbcffdfdffebffffffff5fff",
  "fb3ffbffbffbfbfffffff5f5fff7ffff5dfdf5ffffff5dfffcf5f5fcfffffe57f7ffffeffeffffff7ffff7",
  "d5e5f5fff7feffffff5fcffc75f7ffddfff6ffffff8999cfffffff9df9ffffffffefcfffabfbeaffbbea9f",
  "fbffedddeg13/efadcg13/9fdff8fffffff999f9ffffff81ffcffffffff1ffe1ffffffd7fffd8ffff1bfff",
  "ebffff7fc5fff7ffffffbdfff991fff5ffffe7ffffffd9ff7ff1ff4ff9ff61g117/7e7g20/e7fefff7ffff",
  "ffeeffffffffefe6g14/e77ffff7f7ffffffffef66g19/7afcffffffff7ffefffffffffd7fffff76fffbg1",
  "0/7cdg12/7ff7e55g15/cfeff7f77fffd5g20/e7g13/7ffb3f373fffffff7f76ffffff7ffffffbbf37ffba",
  "fefffffeg17/eg13/"]

/-- Packed bitset 8 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask8 : Nat := sunMask% [
  "eg34/eg12/effffeg12/eg22/edg41/7feffffff777ffffffeg21/7ffff777ffa3g14/7fff7fffbbg10/e7",
  "f7g20/d7fdg30/9g13/a7f7g12/9f9g15/efefefffffffag13/eg19/efefffefffffffbfffffefffefffeg",
  "11/efefffbg258/7g22/efefffffff7g23/bfefefffbf7g30/5g12/dff5f5fffffffff7eg13/5ff7g26/5f",
  "ffffdff5f5g23/6g12/eff7fcg27/bg10/a3g14/dfdfffffb3f2g18/bg16/dg18/eg17/eg17/bffffeg20/",
  "dfffffffff6g47/1g23/bfefff5fff7g232/dffffffff5g11/5ffffffffdffffffff7fffffffeg17/eg17/",
  "eg21/efdddfffffffdg21/eeg53/effffffffddfdffffffcfffeg12/5g11/dcffff5g10/7feg11/bg16/7g",
  "22/61g117/7e7g46/eg16/7fffff7f7g11/eg20/efcg22/7fffff76g29/7fffe77g15/efefffff7ffff5g2",
  "0/eg14/7fffff7f7fffffffff7g17/7ffffeg39/"]

/-- Packed bitset 9 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask9 : Nat := sunMask% [
  "bffbf3g42/cffffeg11/7effffffffbffffffff7ffff2g18/bfbg61/7fbg19/ef7g12/effffffffe7f7g21",
  "/7fdg35/9ffffffffa3f7g32/a7efffffff4g33/efffefffffffff9ff7ffaff76fffefffffffff3fef6g26",
  "2/7g22/efefffffff7g13/abffffffffbfffebg30/dffff5g28/eg13/5ff7f5g30/dff5f5fffffffffbfff",
  "fffffdffff4g45/bf9ffffffffa3g13/7fffffffff3f2g35/dg16/6fdfdff5g11/3eg17/3ffff2g18/9g11",
  "/6ffff6g24/efff6fcg11/1g155/bg28/dg12/efffffdffffdg11/bg18/7ffffbffffffbffffbfffffffff",
  "5ffffffff5ffff5g11/dg12/7fffffffefffffffff7ffff7ffe7f7fff7g10/efffffffffdffff7g10/dfff",
  "ffffdg37/dg50/dg35/dg16/7g18/9fffff7fffff7g23/1g117/7e7g21/7g41/77ffff7f7g10/66g20/efc",
  "g22/7g22/eg13/7fffe77g15/efeg10/5g35/7g35/3g44/"]

/-- Packed bitset 10 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask10 : Nat := sunMask% [
  "eg38/bffffffffeffffeg11/7fffffffffbg13/eg42/6g17/eg17/efff7fffffffffag11/efffffff7g15/",
  "e7f7g21/7fdg35/dffffffffa3f7g14/9g15/efefef7fffff0g11/5feg19/efeg11/9g13/eg11/efefff9g",
  "237/bg20/7g22/efefffffff7g23/bfffefffffeg30/5g23/effffeg13/5ff7f5g24/5fffffdff5f5g18/b",
  "ffff6g23/eg21/bg10/a3g14/9f9bffbff3f2g12/bg22/dffffffffbfffffff6fffdg14/dg18/bffffefff",
  "f6g19/bfffff6ffffeg21/bfeg18/0ffbfdg18/bfffff5fffcg232/5ffffffff5g11/5g17/7fffffffeg24",
  "/7g10/eg21/efffdfffffffdg27/eeffffffefdg50/dg35/dg10/ebffff7g30/7g22/61g117/7e7g21/7g1",
  "2/eeg11/eg21/7f7g10/eeg20/efcg22/7g36/7g21/efefffff7ffff5g20/eg14/7g32/bffbg44/"]

/-- Packed bitset 11 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask11 : Nat := sunMask% [
  "3g29/bffffag12/effff6g11/78ffffdg16/761g17/99bfddg18/dfffff9bfff9ffffff9g23/99ffdg14/9",
  "cffffddffffbfffcffffffffe7f7g19/7f7fdg33/3fbfffffffba7f7g32/afcfffffffebg32/eg13/bffff",
  "fabffefffefefffffffb9cfefff9g258/7g22/efffffffff7g14/befffffff3fff67g35/5g12/d7f5e4fff",
  "ffff7f7eg13/7ff7f7g24/5ff7ffdff5fdg18/dffff4g13/7fffeg29/7ffffffffe7fffffffff5fff7dfd7",
  "fffff7feg18/dg16/dg16/7feffffdg11/beffffdg12/3ffff6g18/39g10/63g28/1dff6g37/75efff51bg",
  "232/5g10/5dfff5ffffff5ffffdf5fffdffffff5fffffffefffffffff7ffff7ffeff7g14/cffd75ffffddg",
  "10/99bbdfffffffddg17/bfbfbffffff9ffbffffdg17/bg15/bfdffdfffffff9fbf9ffffff95g11/dfffdf",
  "fffffd7fffd9ffff1g10/7ff5g10/bffffbbffff7fffff7fffffffdfffff5fffffdfff9g117/7e7g46/eg1",
  "6/77ffff7f7g10/66g20/afcg22/7fffff76g14/7g14/7g21/efeffff7fffff5g20/e7g13/7ffb3f3fffff",
  "ffff7f7g17/7fffbag39/"]

/-- Packed bitset 12 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask12 : Nat := sunMask% [
  "g29/eg11/eefffffeffffeffff7feg14/bffffffffbfffffdg14/dfdg24/7fe7g14/efffffeffffffff777",
  "g14/e3g14/7fff7ffffbg11/7e7g20/d5fdg10/6g19/8fdf5dffffffffa3f7g12/9f996fbfff6ffff5fdff",
  "efffffffffag13/eg11/bfffffffffeg11/bg13/eg17/bg243/7ff7g11/7g10/bbefffffffffefeffff37f",
  "7g23/bfffefffff6g30/1g21/bfafff7efffffefffffdc5ff3fdg18/bfffef1ff9ffdff5f4fff5ffffcg12",
  "/7f6ffffffdfd7g11/7f6g15/3f6ff9bfdffffffffa3ffffffffbfffffdfdfffbff3f6g18/bg11/7fdffdf",
  "fffffffbf77ffff6fefffefff9f7dg17/7ffffffbfffffffff6fbfffeffffffdg12/6ffffeg21/b7g17/5d",
  "0ffbfdg18/bfffff5fff6g12/dffffe7ffffff2ffbf2ffffff7ff7g12/eafff7e7ffefeeffb3f6fff3fbg2",
  "2/eg10/3e2g117/5dfffffff5ff5ffffffff4g17/7fffefefeffffff7g17/7g16/dfffffffeffffdffffcd",
  "dfffffffdff5g23/776fff77fefcdfffff5ffdff75dg33/575g10/cg10/bffffffffdff7g11/77ffff7ffe",
  "fffeffffbdf9fbfdg19/bfffffffbffffff36ffff7g14/6ff7g22/bbffffffffefefeg21/afffffffffbff",
  "fff7fbbg11/7fffff7e7g20/e7g12/eafff7ffffefeeffbg18/7f7g10/efffbbffffffeffff7ffffe7dg10",
  "/3g10/d5g10/bbg16/df5fffdf7fffffffffa3g12/effff97ffff1eg19/eff7g11/7g17/7f7fffffffff3f",
  "7bfbbg44/"]

/-- Packed bitset 13 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask13 : Nat := sunMask% [
  "g41/eefffffeffffeg21/bg31/dg24/7ff7g14/efffffeg41/7g20/7f7g21/5fdg30/8g14/7f7g27/dfdg1",
  "2/eg35/eg11/bg275/7g14/7g32/7g64/1g23/efff7g14/5ffbg26/1ff9ffdff5f4fffdg19/6fffffffff7",
  "g11/7f6g15/3f6fffbg11/3g14/dfffffbff7f6g18/bg16/dg11/7g42/bg11/bg10/dg12/effffeg42/bff",
  "bg20/bg28/7ffffff2ffff2g23/afff7f7fffffefff3f6g39/7feg126/5g11/6g17/7g221/eg11/bg23/bg",
  "35/eg26/bffffffffeg35/bffffffffbg17/7f7g35/afff7fffffffeg21/7f7g57/dg11/bg35/3g17/9fff",
  "ff5g20/eg14/7g29/3ffbffbg44/"]

/-- Packed bitset 14 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask14 : Nat := sunMask% [
  "g41/effffffeffffeffff7feg23/bg20/dfdg24/7fe7g14/eg31/e3g18/7ffffbg11/7f7g20/d5fdg35/df",
  "fffffffa7f7g14/9g12/5fdffefffffffffag13/eg21/eg11/bg13/eg17/bg258/7g22/efeffff37f7g27/",
  "efffffeg30/1g27/7efffffefffffdf5ffbfdg18/bfffff1ff9ffdff5f5fff5g19/6ffffffdff7g13/eg15",
  "/3fffffbg11/3g14/dfdfffbff3f6g30/7ffffdffffffffbfffffff6g11/7g25/bfffffffff6g12/dg12/e",
  "ffffeg21/bg18/5faffbfdg18/bfffffffffeg12/dfffff7ffffff2ffff2ffffff7ff7g17/7ffffeffefff",
  "7fffffbfbg153/5ffffffff5g11/4g17/7fffffefeffffff7g17/7g29/dffffcfdfffffffdg28/effffffe",
  "fdfffffffffdffffdg35/dg33/7g24/effffbg41/b6ffff7g14/eg25/bbffffffffefefeg21/afffffffff",
  "bfffff7fbbg17/7e7g20/e7g12/eeffffffffeffeg21/7f7g10/eg11/effff7ffffffdg22/5g30/5fffff7",
  "g29/7ffff5eg19/eg14/7g17/7g14/bffbg44/"]

/-- Packed bitset 15 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask15 : Nat := sunMask% [
  "g29/eg12/efffffeffffeffffffeg46/dg24/7ff7g14/eg68/7f7g21/5g32/8g14/7f7g15/9g11/5fdg12/",
  "eg35/eg11/bg290/7g11/bg17/7g67/1g42/5ffbg26/9ff9ffdffdf5fff5g17/7f6ffffffdff7g11/7f6g1",
  "5/3fffffbg11/3ffffffffbfffffdfffffbffbf6g35/dg11/7g35/7ffffffbg22/dg12/effffeg21/bg20/",
  "bffbg20/bg28/7ffffff2ffbf2g29/7fffffefff7g161/dffffffff5ffdffffffff4g17/7g62/dg14/dg47",
  "/dg40/5g21/bg41/bg41/bg20/eff7g23/bffffffffeg35/bg20/7fffff7f7g35/ag11/eg21/7f7g27/7g1",
  "7/3g11/5g11/bg53/9fffff9g20/eff7g11/7g29/3ffbffbg44/"]

/-- Packed bitset 16 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask16 : Nat := sunMask% [
  "g48/effffeffff7g16/bg14/dg16/dg24/7fe7g14/efffffeffffffff77g15/e3g14/7fff7g16/7f7g20/d",
  "5fdg30/8fdg11/a7f7g12/9f9g12/dfdffefffffffffag13/eg21/eg11/bg13/eg17/bg243/7g14/7g22/e",
  "feffff77f7g27/efffff6g30/1g27/7efffffefffffff5ff3g20/bfffef1ffbffdff5f5fffdg19/6ffffff",
  "dff7g29/7ffffdbg10/a3g14/dfdfffbff7f6g18/bg16/dg18/eg35/bg22/dg12/6ffffeg40/5f1ffbg20/",
  "bg22/dfffff7ffffff2ffff2g27/7ffffeffefff7g41/7f6g117/dffffffff5g11/4g17/7fffffefeg169/",
  "cg19/dg23/efffffffffdf9fbg21/bfffffffbfffffff6g118/7e7g20/eg23/efeeg21/7f7g32/efdg22/7",
  "g36/7g10/7g12/efffff7ffff5eg19/eg14/7g17/7g11/7ffbffbg44/"]

/-- Packed bitset 17 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask17 : Nat := sunMask% [
  "2fffag17/47ffffffafffaag12/efffceffff66ffffff8fff8dffff2g11/6f1fff3g13/9fd999g16/9effc",
  "ffffffdfcfffffffffbbcfffffcffeffeffffff9ffd9dffebbfffffffffcfbfdfdfffffcd98ffffffffe7f",
  "7ffffffeg17/9ff1f9g14/dffdg20/a7f7ffffffff8fff9f9ffbg12/cfafcfffffffafffffffffdfbf8bg1",
  "7/befefffcfffddefffffffafffefffefefffffffffcfefff9bg242/bg10/3fff3g14/7ff77fffefffffff",
  "67ffffffffef67fffbbfffffff3faf6fffbf3bg29/dffffe6ffffffdff5e4ffffffaff3eeg11/cg15/3fff",
  "fffffbfffff1ff3f79ff5fdg23/cfffff6efc7feaff3f8g20/c7f6g14/abg16/93f3ffa7fag18/8ffffag1",
  "1/dg16/7deffffcfffffdffffffcffff5g12/3fffff7fff77dfffbfffffffafcfffffffffafffffffff6f2",
  "g17/4fff6fffffffffcf4fffffffafaf2fffafbfffffff3f8fff5fbf7g13/7fefefffffffeffffeffffff6",
  "fe7feg12/6ff7effffffefff7eeg28/efffffffffe7eeg116/c5g13/dffffff7ffffdfff5fdffffff4ffff",
  "fefcdffffcdfdffffffffedf5fffff7ffffff7fcfff7ff7f7dfcfffffffff9f99f9ffffff9fffffffff9ff",
  "f9bfffff9f9ffffff9ffbbg37/bf9fffdfffffffbd99ffffff8fffag12/cg11/dcffff8g12/efffffffffe",
  "g17/efffffffbfffff9ffffbffffe8g114/eff7e7g18/efeffeefffeg15/efefffefeeg10/7ffff777g10/",
  "6g21/afcg17/6fffe7fffff76g21/eg13/7g15/afeffff77ffff5g20/cffffcffffffeff7fcbff77dfffff",
  "fdff77cfffffffff7fdffffffffafadg18/dfb33bg12/"]

/-- Packed bitset 18 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask18 : Nat := sunMask% [
  "g22/d7g11/eg16/deffff7fffffffdfffdg19/5g39/dfffcffffffdfeg11/cfffffcffeffeffffffdffddd",
  "g18/dfdfffffcfdg10/7f7g27/7fdg14/dffdg21/7f7g56/eg47/eg276/7g22/efffffff7fffffffffeg15",
  "/7fff7g42/7ffffffdff5f5g23/eg15/7g14/5ff7f7dff5g31/7efc7ffeffffcg20/eff6g14/eg17/d7f7f",
  "fe7g37/dg17/deg17/cffffdg12/7fffff7ffff7dg33/7f7g31/ef7g15/efffffffff7g65/7g10/efffffe",
  "g38/e7g140/7g17/4fffffefcg17/eg15/7fffff7fffffdfcg146/dcffffdg12/eg170/7f7g18/efeffeeg",
  "19/efffffeffeg15/7f7g63/77g21/eg36/7fffff5g35/7fcfff77dffffffdfff7cg23/dg18/dff7g14/"]

/-- Packed bitset 19 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask19 : Nat := sunMask% [
  "ffffag17/77ffffffafffeag12/efffeeg12/8fffadffff3g11/6f1fffbg16/999g16/beffeffffffffdg1",
  "0/bffffffcg12/bffd9g15/efbfdffffffffd9fffffffffe7f7g44/dffdg20/e7f7ffffffffcfff9f9g17/",
  "afeg21/eg19/eg19/afffefffefefffffffffefefffbg258/7g22/eg24/bbfffffff3fff6fffbfbg35/e6f",
  "fffffdff5e4ffffffbfffeg28/7ffffffffbfffff1ff3ff9ff5g31/6ffffffeffffcg38/eg17/d7fffff7g",
  "37/dg16/7feffffcg12/cffff5g12/3fffff7fffffffffbfffffffffdg19/6f7g17/5fff6g19/afaf2fffa",
  "fbfffffff7fcfff5fbg233/cg21/7ffffdfffffdffffff5fffffffcg17/eff5g12/7fcfff7fffffdg13/9b",
  "f9g16/9fffdffffffbf9ffffff9fffbg37/bfdfffdfffffffbf9g11/bg24/ddffff9g54/9g128/7e7g18/e",
  "feffeeg21/eg17/7ffff777g10/eg21/efcg17/effff7fffff76g51/efeffff7fffff5g32/eff7ffbff77g",
  "11/7g21/afag21/bfbg13/"]

/-- Packed bitset 20 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask20 : Nat := sunMask% [
  "3fffeg29/eeg12/efffceg12/8fffcfffffeg11/6f1fff7g13/9fd9ddg20/cffffffdg19/cg12/dffdddff",
  "ebg14/dfdfffffddf8ffffffffe7f7g27/5fdg14/dffdg20/a7f7g12/9f9g15/efafefffffffag13/eg19/",
  "efefffeg13/afffefffefefffffffffefefffbg258/7g22/eg33/3faf6fffbf7g30/dg12/dff5e4fffffff",
  "ff7eg28/7ffffffffbfffff1ff3ffdff5fdg23/cg12/eff7fcg38/abg16/d7ffffb7fag18/8g16/dg18/eg",
  "17/cg17/3g23/bfdfffffffffag11/7g49/afffffffff3f8g239/cg21/7g17/4fffffefcg17/eg15/7feff",
  "f7fffffdfdg117/cfffeg12/dg11/dcffffdg12/eg27/efffffffbg15/e9g114/eff7e7g18/efeffeeg19/",
  "efeg22/7f7g32/afcg22/7fffff77g51/afeffff77ffff5g20/eg14/7fffff77g10/77g23/eg37/"]

/-- Packed bitset 21 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask21 : Nat := sunMask% [
  "g22/d7g11/eg16/deg12/dfffdfffff7g11/7f5g40/efffffffffdfcg17/cg15/dddg18/dfffffffffdg10",
  "/7f7g24/dff7fdg14/dffdg21/7f7ffffffffcfffdfdg41/eg47/eg11/eg264/7g22/eg33/7fff7g42/6ff",
  "ffffdff5f4g39/7g14/5ff7f7dff5g31/6g11/cg38/eg17/d7f7ffe7g37/dg18/effffeg12/cffffdg12/7",
  "fffff7ffff7dg35/7g17/dg23/efefffffefffffffff7fffff7g257/7g17/5fffffffcg17/effffffff7ff",
  "ffff7fdfff7ffff7dfcg31/dfffdffffffdfdffffffdg43/dfffdffffffffddg37/dffffdg54/dg128/7f7",
  "g18/effffeg40/7ffff777g57/7fffff77g51/effffff7fffff5g32/eff7fffff77g58/7g14/"]

/-- Packed bitset 22 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask22 : Nat := sunMask% [
  "ff1ff0ffffffff1bf61f31f9ffffffff99fb6f77ff2f3ff28f9df85f11f01f1ff3cff5fc5f9ff1ff15f40f",
  "11ffffffff4f75ff4f75f4ff1104ffffffdffbf25f391dff3f101f1113bfb3223f7f33ffffff1f11f01f11",
  "11df57c4ffffffff158f9f1510ffffff5fd5455ff564ff45f4ffffffdf0ff21f71f95f61f0fff1f33f2ff6",
  "3f3ff2ffffff9f01f01f13f9ff67f6ff0ff0ff27f21ff1f0ffffff5f45f45ff5f4ff2100ffffffff0ff2ff",
  "335fff3f33ff11f7fffbaaff6f22ff1511ff01f1ff9111ff456fffffffff0520ff0111ffffffff4544ffff",
  "ffff27f2ffffffef2ff2ff37fb2f27f2ffbffbfff7ff6f2ff22f67f27f27f2ff37ffef67f66f2ff2fffff2",
  "2f27faffffffefeffe6f67f6ff1bf1ffffffdf1ff31f39193f3b331f19937f3b33g12/1f1ff11f19f9df5d",
  "555f1f51ff5d11g12/dfdd555f5f5dg12/ef0bf33f71fdbfb9f9ff11f32f23ff2f2ff32f0ff17f45ff3f11",
  "f9ff5ff76f0ff1ff05f12f01ffffffff6f45f56f55f5fff74cffffffcfffff5ff55f4ff55fdffddf6ff766",
  "effffeffffff5ff5f65ff555dff555fffffffff5447ff55fffffff4ff5444ff5c4ff0108ffffffcf4bf21f",
  "311d0fa1f03f11132f3322ff3f2a0f05009fc9f81f1159ff55754f0f40ffad88ffcddcffffffcf45445f45",
  "45ff0f00ffffffcf8ffaffffff6f6ff45f1f132f2f222f2fa20f4f003f2ff2ffffffff6f666faf6fff0f0f",
  "0f6f12g12/4fcff7fff555ffffffcffff65ff55dffffff5ff5576ff7666fff66effdfc7ff5f55ff555cffd",
  "ccfffffffffdfcg12/4ff5464ff54ffff18fffffffef0bf31f311b2f231g10/3332f2f330f07019f01f51f",
  "91f1df454dff0fc1fff5010f0111ffffff5f55556f6f67fff120ffffffcf2bf21f713d0f61703f31373f3f",
  "33afaffa8fbde83f23ff1f3133df65644f2f60ffada80f3130ffffff6f65645f65f4ff11f0ffffffdf1bf3",
  "9fb9f90f21f01f39f32ff3f22f3ff22f27f29f8ff81fb3f1cff5f44f2ff0ff05f04f01f1ffffff4f45f44f",
  "45f4ff0b14ffffffcf0bff3f3f3bffffff3f3b33ff2b222f2f2f1f1f113f2bf2ffffffcf4f444f8f40ff0f",
  "f00f0b1fffffff4f6f444ffff4ff11f1ffffffdf9bff1f311f9fb9db1f59f37f3b333f3ff71f15111f91f1",
  "9f9f99ff7777df9fd9ff55115f1111ffffff5f55775f5555ff4f01ffffffcf0ff25f3f194faf107f3f33ef",
  "2f326f2ffa6f0f105f0ff05f1f19ff7f7f4f1f48ff1f114f0ff2ffffff4f4f4c5fdf55fff508ffffffff9f",
  "fe5f37194ff51c5f151f6f372a6f3f2a4f15f87f37fa5f1519cf554c4f3f49ff154a4f3558ffffff4f554c",
  "4f756cff4545ffffffff6ff7ff7d7dff65f5ff555fff7f67ffef67ff4745ff45f5ff5555ff4ff5ff6ff7ff",
  "4d45ffc555ffffffff45cfff5545ff2f00ffffffdf3ff39fbf998f6f149fbf13afbfa2ef7f668f6f08ff2f",
  "f09f3f11ffffcccf2f42ffffffaf2f10ffffffdfffc4cfff4f"]

/-- Packed bitset 23 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask23 : Nat := sunMask% [
  "ff1ff0ffffffff1bf61f31f9ffffffff99fb6f77ff2f3ff28f9df85f11f01f1ff3cff5fc5f1ff1ff15f40f",
  "11ffffffff4f75ff4f75f4ff1104ffffffdffbf25f391dff3f101f11133f33223f7f33ffffff1f11f01f11",
  "11df57c4ffffffff158f1f1510ffffff5f55455ff564ff45f4ffffffdf0ff21f71f95f61f0fff1f33f2ff6",
  "3f3ff2ffffff1f01f01f13f9ff67f6ff0ff0ff27f21ff1f0ffffff5f45f45ff5f4ff2100ffffffff0ff2ff",
  "335fff3f33ff11f7fffbaaff6f22ff1511ff01f1ff1111ff456fffffffff0520ff0111ffffffff4544ffff",
  "ffff27f2ffffffef2ff2ff37fb2f27f2ffbffbfff7ff6f2ff22f67f27f27f2ff37ffef67f66f2ff2fffff2",
  "2f27faffffffefeffe6f67f6ff1bf1ffffffdf1ff31f39193f3b331f19937f3b33g12/1f1ff11f19f9df5d",
  "555f1f51ff5d11g12/5f5d555f5f5dg12/ef0bf33f71fdbfb9f9ff11f32f23ff2f2ff32f0ff17f45ff3f11",
  "f9ff5ff76f0ff1ff05f12f01ffffffff6f45f56f55f5fff74cffffffcfffff5ff55f4ff55fdffddf6ff766",
  "effffeffffff5ff5f65ff555dff555fffffffff5447ff55fffffff4ff5444ff5c4ff0108ffffffcf4bf21f",
  "311d0f21f03f11132f3322ff3f2a0f05009fc9f81f1159ff55754f0f40ffad88ffcddcffffff4f45445f45",
  "45ff0f00ffffffcf8ffaffffff6f6ff45f1f132f2f222f2fa20f4f003f2ff2ffffffff6f666f2f6fff0f0f",
  "0f6f12g12/4f4ff7fff555ffffffcffff65ff55dffffff5ff5576ff7666fff66effdfc7ff5f55ff555cffd",
  "ccfffffffffdfcg12/4ff5464ff54ffff18fffffffef0bf31f311b2f231g10/3332f2f330f07011f01f51f",
  "11f1df454dff0fc1fff5010f0111ffffff5f55556f6f67fff120ffffffcf2bf21f713d0f61703f31373f3f",
  "33afaffa8fbde83f23ff1f3133df65644f2f60ffada80f3130ffffff6f65645f65f4ff11f0ffffffdf1bf3",
  "9fb9f90f21f01f39f32ff3f22f3ff22f27f29f8ff81f33f1cff5f44f2ff0ff05f04f01f1ffffff4f45f44f",
  "45f4ff0b14ffffffcf0bff3f3f3bffffff3f3b33ff2b222f2f2f1f1f113f2bf2ffffffcf4f444f0f40ff0f",
  "f00f0b1fffffff4f6f444ffff4ff11f1ffffffdf9bff1f311f9fb9db1f59f37f3b333f3ff71f15111f11f1",
  "9f9f99ff7777df9fd9ff55115f1111ffffff5f55775f5555ff4f01ffffffcf0ff25f3f194f2f107f3f336f",
  "2f326f2ffa6f0f105f0ff05f1f19ff7f7f4f1f48ff1f114f0ff2ffffff4f4f4c5fdf55fff508ffffffff1f",
  "fe5f37194ff51c5f151f6f372a6f3f2a4f15f87f37fa5f1519cf554c4f3f49ff154a4f3558ffffff4f554c",
  "4f756cff4545ffffffff6ff7ff7d7dff65f5ff555fff7f67ff6f67ff4745ff45f5ff5555ff4ff5ff6ff7ff",
  "4d45ff4555ffffffff45cfff5545ff2f00ffffffdf3ff39fbf998f6f149f3f13af3fa2ef7f668f6f08ff2f",
  "f09f3f11ffffcccf2f42ffffffaf2f10ffffffdfffc4cfff4f"]

/-- Packed bitset 24 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask24 : Nat := sunMask% [
  "fffff1fffffffffbf7g15/bfbfff7ffffffffcffdfdffffffbffff3cffffdg12/bff7ffffffffdff5g10/3",
  "f4dffffffdffff6ffffffff3f589fff53ffbfeabg17/dfff55dfffcg13/bf7f72ffffffdfff7g24/2fffff",
  "fff6ff8ffffffff6ff6ff3g18/bf9ffffffff2ffeff77f2fff7f2fffffffffdfcffffffff236g21/3f7fff",
  "f9fffffbefffffffff557g10/15fff456fffffffffafffffeg12/56g249/bbf9fff7f3bfa3ffef7fffef6f",
  "f5ffffffbff3f9ffffffefaffffff7f3eg11/eff7f5fffffffff7cdffffffdg15/dfdffddffff7f6g18/df",
  "f5d5dff5dg10/5c5g12/dff5f4ffffffff61fdfffffffffbf6g15/3f7bf73f6ff7fffef6ff6ffffff9ff1f",
  "dff55f5ef6fffffedfdffeffeffffffcff5f4ffffffff2f6g21/6ffcffffffbf2f62ef2fefcfcf64g14/6f",
  "f7efaf6fff0f6faf6ff2g22/77ffffffcffff6g15/d57ffff66efff6feffdfeffffffdffd5feffdcdfffff",
  "ffffdfcg12/cffd66g118/e1ffffffcffffag10/78bffff7ffff77afffffdffffdffffff9ffff3dfff65ef",
  "ffeeffffe9afff72ffffffefff64fffffffff1f9ffffffdffbf3ffffffff63f8fff9fffffbfabf7fffffef",
  "feffffffbff3f3dff5f5ff6ffeff67f2ffeffbg11/4ffffffff6b5fffffffcffbg14/bffffbff2b6abf3ff",
  "fdf5f7dg12/cf4f4defbf6eff3ff9af6f7fffffffdfff6dfffffffff3f9fffffffffbg11/bdbbff9f7fffb",
  "fbbffffffff575ffffffbfffd9fff777fffffffff551g15/df7ffffffff6f4fffffffeffff6ffffffffbf5",
  "bffff73ff2f76ff6fffff7f77g10/59ff7f7fefff6eff5f5fef7ff2ffffffcfff6g10/74dg21/7fffff7ff",
  "ff7f6eg21/75dff574dff7f6fff57ceff777efffffffff76dffffffff6f4g21/77fdfff55fff7f67ffffff",
  "ff4775fffffffff55dffcff5ffffffff5df5ffef77fffffffff5g25/7ffffffff7fffbg13/7fffeg11/bff",
  "ff3ffffffef3fffffffffaf6g14/7ffffff"]

/-- Packed bitset 25 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask25 : Nat := sunMask% [
  "fffff3g27/bfbg12/cffffdg11/7fffffdg12/bg25/bfeg21/7ffd9fff53g34/cg15/7f72ffffffdfff7g2",
  "4/2g11/dg14/bg20/9g11/efff7g17/dfcffffffff236g21/7g36/1fffff76fffffffffefffffeg12/76g2",
  "52/dfffffbffffffff7fffef6g12/7fdffffffeffffffff7g14/eff7f5g18/dg47/dff7f5fff7g11/7g14/",
  "dff7f5fffffffff1g11/bf7g15/3g10/7g18/1fdffffffefffffffedfffffffeffffffeff5f4ffffffffaf",
  "eg21/7ffdg14/2fefcfcfe5g14/6ff7ffffffffcfffbf6ff3g239/5ffffffcffffag11/dbffff7ffffffbf",
  "ffffdffffdffffff9ffff3fffff5effffeg11/2ffffffeffff6fffffffff5fdffffffdffff7g11/dfffdg1",
  "0/7fffffeg14/7fff5f7g14/eg14/5g10/dg45/dg17/dg42/3fdfffffffffbg17/bf7g15/d7g12/9fff7f7",
  "fffffffff5g17/df7ffffffffefcfffffffeffffeg46/ddffffffefffefffdffffffffbffffffcfffeg117",
  "/6f4g21/77fdfff57g15/4ff5fffffffff55fffcff5g14/ef7g10/5g25/7ffffffff7fffbg13/7fffeg23/",
  "eg11/bf6g21/"]

/-- Packed bitset 26 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask26 : Nat := sunMask% [
  "g71/dg12/bg25/bfffffffffdffffeg12/bfffdbffbffag28/dg54/ag11/dg11/effbg20/9ffffffffeffe",
  "fffffag27/bg29/dfffffbg59/dg253/dffffffffefffffffffefeffdg11/dg18/eg11/effffdg10/dffff",
  "fffdg15/dg31/dfffddg35/dffffffffe9g29/bfffffbffffffffefeffeffffff9ff9fdffffffffeffffff",
  "dfdffeffeffffffeffdfdffffffffeg35/affbffffffefcffdg32/eg348/bffffffffdffbg11/bg11/bg10",
  "/eg12/bg22/eg14/dffffffffebdfffffffeffbg22/abffbfbfffffdg26/effffffbg26/bg23/bfbfff9ff",
  "fffbfbg23/bg15/dfdg15/dg10/efdfffffffeffffeg10/dbffffffffaffeffeg19/ddg11/effffffeffff",
  "effffffeg148/dfffdg29/dfdffdffdfffffffffdfdg54/bg17/eg16/bg18/afeg21/"]

/-- Packed bitset 27 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask27 : Nat := sunMask% [
  "g48/dffffdg11/7fffffdg12/bg25/3f6fffffffdffffeg12/9fff7bffffeeg22/7dffffeg29/7g33/7g11",
  "/7ff6ff7g20/bffffffffeffeff7g20/eg32/7g23/5g17/5fefffffffffeg19/eg258/3ffbfffffffffef6",
  "g14/9ffffffeg23/effff5g18/dg52/5ffffdg11/dg18/5ffffffffeg14/7g17/7bffffeg32/efffffefff",
  "ffeffeffffffeffff4ffffffffaf6g21/6fffffffffbf3f63ffffffcfcf65g14/7ff7efef6fff4f6fff6ff",
  "7g30/cffff6g16/d7ffff66ffff6g17/5fffffcdg24/effff6g118/efffffffeffffag12/bffff7ffff77e",
  "fffffdffffdg11/3ffff65efffeeffffeffffff7g30/dg13/6g17/7fffffeg23/6fffff7fffffeg23/6f5g",
  "25/bfffffff3f7eff7fffff5g19/4deffffeff7fffbf7g13/edg41/7g17/7g17/7g29/7ffffffff6fcffff",
  "fffeffff6g20/3ff6ff7fffff7g14/9ff7fffefffefff5fdfff7ffeg10/eg141/7g26/5g14/dff5g17/7g3",
  "5/7g12/bg41/eg11/bg23/"]

/-- Packed bitset 28 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask28 : Nat := sunMask% [
  "g65/3g18/bg25/3f6g12/effffffff3f7bffff77ffffffbg41/bf7f76g35/ag26/bg18/bfbg17/efffff6g",
  "11/efffffffff3g24/7g321/bbfbg18/efefffffffffbffbfbg30/eg76/7g15/7eg16/7f7fffffffff7g29",
  "/7f7g12/efeff6fffffffff7ffffffffeg13/effeffffffeff7f6ffffffffef7g21/7g21/efeg31/7fff6g",
  "348/7g22/7g23/effefffffffff7f7g20/eg14/6ffffffffefffffffffeffbg26/bfbg39/bg26/3g23/bfb",
  "fffff7ffffffbg17/bffffbg15/7g19/7g10/efffffffeffffeg54/efffeg19/efffeg11/6g59/7g11/6ff",
  "f7feeff7f7eg10/6fffffffff7feg21/77fffff77g15/ef77fffffffff77g15/7fffffef7g10/7g34/7g21",
  "/eg23/eg11/bf6g21/"]

/-- Packed bitset 29 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask29 : Nat := sunMask% [
  "ffdg29/dfffffffffbg38/dffbg14/dg10/bbg11/bfag15/dffffbbfebffffbg15/9fbg18/bfbg38/ag20/",
  "effefffffbg14/dbfdffffffffeg36/bg13/bg14/dg11/efffffdff9g29/9ffeg11/cffdg174/bf99f9g16",
  "/bbg14/dffdg18/eg19/ddffffefffffefffefdffdffffffffdffdffffffffdffffffdffefefffffffffef",
  "edfdeg115/cfbg35/bfffffbfafffbeffffffffdffdffffffffcffeffffbcfffffeffffffefdffdg10/bg2",
  "7/dfffffbfbfffffffffdffdg28/bg42/eg15/dg49/eg12/effdffeg17/effffbg24/bfaffbaffffbfffff",
  "fbf9ff9g17/9efbg17/eg113/dg45/effffeg30/eg11/efeg21/effbg22/abbfbfefbfffdffdg20/dffdff",
  "fff9bfbbffffffffefeffdg116/efffffffffeffffeg20/effeffeg20/dg11/cffffffeffffeffffffffef",
  "fdg23/eg44/dffdg17/efffffeg11/dffffffffcdg28/dg11/eg17/ddfdffffffffeffffffdfdg26/eg11/",
  "bffbg30/afffb9ffffffbfffb9g18/afag14/dffffff"]

/-- Packed bitset 30 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask30 : Nat := sunMask% [
  "g84/bg25/bg14/eg20/bffeg23/bg59/ag23/efffffbg17/dffffffffeg36/bg28/dg265/bg18/dg38/dff",
  "fffefffffffffeffffdg11/dffffffffdfffffffffeg11/effffdg116/eg45/affffeg11/dffffffffcfff",
  "fffffcfffffeffffffeg15/bg27/dfffffbfbfffffffffdg31/bg145/eg35/eg16/dg17/dg185/eg66/eff",
  "bg22/abffbfffbg37/bfbbg140/effffeg23/eg23/dg11/cffffffeffffeg191/dffffffffeffffffdfdg2",
  "6/eg14/bg30/affffdg11/9g18/afag14/dffffff"]

/-- Packed bitset 31 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask31 : Nat := sunMask% [
  "ffdg107/bbg34/bbg23/bg20/bfbg38/ag23/efffffbg14/dffdffffffffeg50/bg14/dg50/9ffeg211/bg",
  "15/dffdg44/efffffefffeffffdg11/dg30/effffdeg115/cfbg35/bfffffffafffbeg11/dffffffffeffe",
  "fffffcfffffeffffffeg61/dg74/eg65/eg36/eg35/eg13/dffdg17/dg20/eg159/effffeg42/efeg21/ef",
  "fbg22/abffbg31/dfffffffffbfbbg140/effffeg20/effeffeg20/dg11/cg11/eg11/dg23/eg65/eg134/",
  "eg11/bffbg35/dg11/9g20/ag14/dffffff"]

/-- Packed bitset 32 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask32 : Nat := sunMask% [
  "g110/bbg29/dfffffbg23/9fbg80/eg35/eg36/bg28/dg17/dg225/bff9fdg35/dg39/dffffefffffefffe",
  "ffffdg11/dg30/effdfdg116/eg45/affffeg11/dffffffffcffefffffcfffffeffffffeg49/bg11/dg74/",
  "eg65/eg12/eg23/eg29/bfafffag11/bg203/effffeg42/eg23/effbg22/bbffbg40/dbfbbg13/dg126/ef",
  "fffeg20/effeffeg20/dg11/cg11/eg128/edg40/eg18/dfdffffffffeffffffdfdg26/eg11/bffbg30/af",
  "fffdffffffbffffdg18/bfag14/dffffff"]

/-- Packed bitset 33 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask33 : Nat := sunMask% [
  "g110/bg14/ag20/bffebg41/bfbg38/ag23/efffffbg15/bg10/eg36/bg82/eg249/eg25/efffffffffeg3",
  "5/eg11/efffffeg115/eg45/effffeg20/effffffffefffffeffffffeg15/bg223/eg35/eg55/eg159/eff",
  "ffeg42/eg23/effbg22/abbfbg41/bfbbg140/effffeg59/effffffeffffeg101/eg149/bg30/affffbg11",
  "/bg18/afag21/"]

/-- Packed bitset 34 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask34 : Nat := sunMask% [
  "fffff5g33/7ffffffffdffdfdg15/5fcg12/bff7g22/bffdg24/9f9ffbffbffeg18/9ffff9fffffcg50/3g",
  "11/79g10/6fffff3g23/7fffffefffff6g30/3g22/7fffff55g10/6fffff55dg10/1ffff55efffffffffef",
  "effff7g11/5eg178/9fdfffddfffffffffdfdg18/dg38/55f7ffe7ffffefffef6ff5fffffffff7fdffffff",
  "ff5ffffff5fdeg11/eff5f5g71/7fff7g11/7g28/e1f9fffffffffbfbffffffdff1ffbf33f7afbbffff7ff",
  "bcf55fcffffffdff5fdff55f5ff4ffcfffdf8ffeffeffffffeff5f4ffffffffafeg19/ef6fffdf9ffbaf3f",
  "e7ffffffcf4feg15/7fefffefefff5fefafeg33/effff6g12/dff5d7eff7efffffe7g15/7fffffdcdfffff",
  "ffffdfcg12/eg15/cfffffffef7ff3ffffffef6g14/7af2ff3efefe7ffffff9ffff1ffffddg10/d9af7ff7",
  "g21/be3ffffffff3ff3g14/3bf7ff3ff7ffaffbg17/7ff7fe6ffffeeffefebff7bf7g21/3f7ffffffff7bf",
  "7ffffffdf61ffdf7bfffffbfeff7ff7ff67f6ffffffdff3f5fff7ffff7fffff55fdfffbg11/5f4ffffffff",
  "fbdfffffffef7bg14/bf3ff7ff2bf7bf7fffff5fd5g16/c5ffdfccff6ffdbf7bg12/e5g116/efcfffffffe",
  "f7ff6ffffffefeg11/2ff6ef3ffbef6fdg12/dff7fffdfffccff5fdfeffffeg10/eg118/7f5ffffffff7ff",
  "7ffffffff75fffff5g13/7fffff5fffffffff5f5ff5ffdffffffff5dfdfffff7fffffffff7g10/ag11/3ff",
  "3ffffffcf6fff9fbfffafbfffff7ff7cffffdffffff9ffff5ffffffdg11/af7ff7g11/5ffffff"]

/-- Packed bitset 35 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask35 : Nat := sunMask% [
  "g48/dffffdg17/dg12/bg25/bg38/eg23/9fffffdg80/7g23/7fffffefffff7g53/7g41/5feg29/eg180/d",
  "g14/dfdg18/dg50/efffef6ff5g11/dffffffff7fffffffffeg11/effff5g71/7g44/eg71/eg11/effefff",
  "fffeffff4ffffffffafeg21/6g11/3fe7ffffffcf4feg15/7fffffefffff5fefbfeg33/effff6g22/effff",
  "feg23/cdg24/eg23/eg13/6g17/6fffefeg33/ef7g25/eg12/3g23/7g23/7g16/effffff7g32/7g11/6g17",
  "/7fffffeg23/7fffff7g31/dfffffffff7g23/7ff7ff7fffff7ff5g16/c5fffffeffefffbf7g13/e5g126/",
  "ef7ff6g20/3ff6ef7fffff7g14/dff7fffdfffffff5fffeffffeg140/7g11/7g26/5g11/5ffdffdfffffff",
  "fdffffffff7g35/7ffffffffeg11/bg50/7g18/"]

/-- Packed bitset 36 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask36 : Nat := sunMask% [
  "g110/bg29/9ffbg29/9fffffcg74/eg35/eg36/bg28/ddg16/ddg47/dg179/9fdfffdg31/dg39/dffffeff",
  "fffefffeffffdg11/dg18/eg11/effffdg116/eg47/dg23/cg11/efffffffffeffffdg38/bfffffbg11/dg",
  "74/eg51/dfdg24/eg53/efefffeg35/eg242/bffffffffeffbg23/bg10/dffdg17/dg12/bffbg13/dg126/",
  "effffeg20/effeeg22/dg11/cffffffeffffeg189/dfdfffffdg38/ag11/bffbg12/bfbg15/eg16/dg18/a",
  "g16/dffffff"]

/-- Packed bitset 37 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask37 : Nat := sunMask% [
  "g48/dffffdg56/bffdg35/eg23/9g86/7g29/eg77/7g236/dg16/dg18/dg50/effffffff5g11/dg30/efff",
  "f5g164/dffdg20/eg11/efffffffffeffff5g42/bfbff7ffffffdfdg69/effff6g18/efffffffffeg49/eg",
  "15/cg19/eg19/6g67/eg12/3g23/7ffeg37/eg39/7fffffffffdg19/7g67/dfffffffef7g23/7ff7ff7fff",
  "ffffd5g46/e5g126/ef7ff6ffffffeg13/7ff6ef7g20/dg23/eg131/dg59/5g56/bff3ffffffeg11/afbg2",
  "6/7g42/"]

/-- Packed bitset 38 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask38 : Nat := sunMask% [
  "g71/dg12/bg25/bg29/9ffbffbffeg18/bffff9fffffdg74/eg35/eg36/bg28/ddg16/ddg47/dg217/dg38",
  "/dfffffefffffefffeffffdg11/dg18/eg11/effffdg116/eg45/efdffeg11/dffffffffeffffffffcffff",
  "feffffffeffffdg38/9ffbffbg11/dg74/eg15/dg35/dfdg11/eg12/eg23/eg29/efefffeg16/dfffffdg1",
  "1/deg242/bffffffffeffbg22/abffbfffffffdffdg17/dg11/dbg16/dg116/efffffffffeffffeg20/aff",
  "eg23/dg11/cffffffeffffeg189/dfdffdffdfffffffffdfdg26/ag11/bffbg12/bfbg15/effffdffffffb",
  "ffffdg18/ag16/dffffff"]

/-- Packed bitset 39 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask39 : Nat := sunMask% [
  "ffbg15/bffffbg20/bg15/bg23/ag25/bfbg12/affffffffbffbffffffffbffabfffbg17/bg19/bffffeg3",
  "5/abffbfbg17/effbffaffffffffefffbfbbg13/efffffeg27/bg35/bg47/bg130/bbg22/bbbbffffffffb",
  "bbbg84/bffbffffbbfbffffffffebffffffffafeffbffffffbfbbfbg18/effbffffffffeg121/eg45/efef",
  "feg29/effeffeffffffeg13/efbfffffffeffffbg26/efffefeffbffeg29/eg17/eg123/eg37/eg53/eg15",
  "9/efeffeffeg29/efffffffffefffffffefffffefffffffffeffbffbfffbbg14/abbabfafbfbfffbbg30/a",
  "febg23/bg23/bfbfffffffffbffbfffffbg11/bffffbg21/bg32/effffeg23/eg35/effffffeg11/eg52/e",
  "g41/efffffeg68/efffffeg68/bg30/afeffbg11/bg18/afeg21/"]

/-- Packed bitset 40 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask40 : Nat := sunMask% [
  "g60/bg23/bg25/bfbg12/affffffffbffbffffffffbffabfffbg37/bffffeg35/ag23/effbg18/bg47/bg3",
  "5/bg310/bbfbffffffffebffffffffefeffbffffffbffbfbg18/eg11/eg167/efeffeg32/effeffffffeg1",
  "3/efffffffffeffffbg30/efeffbg32/eg395/effeg32/eg23/eg12/bg22/abbabfffbfbffffbg30/bfeg2",
  "4/bg35/bffbfffffbg11/bffffbg54/effffeg66/eg11/eg52/eg41/efffffeg174/affffbg30/ag23/"]

/-- Packed bitset 41 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask41 : Nat := sunMask% [
  "ffbg41/bg65/bg14/ag20/bffabg41/bg40/ag23/efffffag15/bg47/bg35/bg322/efffffffffeg35/eg1",
  "1/eg121/eg45/effffeg29/efffffeffffffeg28/bg35/bg174/eg91/eg221/eg12/bg22/abbfbfffffbff",
  "ffbg30/bffbg23/bg38/bfffffbg11/bffffbg21/bg32/effffeg66/eg11/eg94/efffffeg143/bg30/aff",
  "ffbg11/bg18/afeg21/"]

/-- Packed bitset 42 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask42 : Nat := sunMask% [
  "g84/bg25/bfbg12/ag20/bffabg82/ag23/efffffbg15/bg13/efffffeg27/bg35/bg214/bbbbg104/efff",
  "ffffffeg35/eg11/eg121/eg45/effffeg29/efffffeffffffeg15/bg12/bg467/eg56/efffffffffeffbg",
  "22/abbbbg41/bg26/bg35/bffbfffffbg11/bffffbg54/effffeg23/eg35/effffffeg11/eg244/bg30/af",
  "fffbg11/bg18/afeg21/"]

/-- Packed bitset 43 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask43 : Nat := sunMask% [
  "ffbg20/bg20/bg65/bg14/ag20/bffabg41/bffffeg35/ag23/effbffag12/bffbg47/bg35/bg47/bg284/",
  "efeg45/eg167/efeg38/effffffeg13/eg14/bg30/efeffbg488/eg12/bffffffbg15/bbbfbfffffbffffb",
  "g30/bfebg23/bg35/bffbfffffbg11/bffffbg21/bg32/effffeg66/eg11/eg244/bg30/affffbg30/ag23",
  "/"]

/-- Packed bitset 44 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask44 : Nat := sunMask% [
  "8f8951fffff00f19dfff5b511f49f2ff2bf21f19546f6f7fcfcfdc8f197f2f3bf2ff4f5dffffff1f0b503f",
  "6f72g14/09508f1b6dffffff0f5360ff13710f53f09f3371ff5766g12/0f136f0fb370ff57650f33f1g10/",
  "eb1f13624ff3640f13608f01470ff1f3ffffffff15531f51f3ffffff4f5f477f7f7fffffff8f114f8f7f53",
  "ff4567ff23f33f2363ffffff0f234b0ff1474ff5c7af2f630ffff20f1ff1ff1f530f4ff0ffffff8f1fc0ff",
  "6f6f4fff548f9fcf8fff50ff4f6dff6ff41f8f683f6f630f0f420fff401f1f51g108/9f81f71ff3f4fffff",
  "fff55573f41f4ffffff5fd5447f6f6f5fc5461f11cfff315cff676f1f23f41f814f3f6f6f1f0947fff1455",
  "f0344fff5452ff1f8ffffffff11512f4ff0af21412f91c06f6f6f6f65452f114f2f33d0ffdfcf2f23f03ff",
  "160bfffefffffff6ff564ffffff9f11511ff1f01f1141ff11d19fc9ff9f2148ffffff7f6f6f5f5f461f154",
  "f1f31f0ff5555ffffff3f1f403f6f6a1f01421ff1411f11519f41ff2ff1f02f33f2ff11f11ff1f1af23f24",
  "f55f46f6fff5f55f58fd9ffff31f8ffffff0f23f09f01ff3f6ff20f11f22ff3f22ff1f08f016f8ff1f0fff",
  "ffffff17f0f61f88ff1612f3362ff6f6f4f45640f916fff31f0ff4d67af23f09f41603f6f62ff0362fffff",
  "f0ff1609ff1f50ff1f40fff66fff15fffffff8ff1c48ff154ffff6f4ff5ff8fff4f0ff1f4fff5450ff3f43",
  "ff1443fff664ff5c60ff1f64ff1448ff147ffffff0ff142ffd5572f63f28f21f2ffffffff6f6f6f4f462f3",
  "36f0f3152ff45470ff3ff1f01427f7fe64fff42ffffff0f01628ffb610ff9f02f3fe2ff1bd18ff9f08f294",
  "00ff940efefef4f6d446f1d4f0f3950ff4d451f3bf19f1b593f6f620f09422ffb620f0d408ff15fffffff0",
  "f516fff5f5f0f43ff8f614f0f515f6f6f6f6f454f0f514f0f715fffc55f1f6bff1f435fffefffffd9df2ff",
  "36f8f414faf035ffff3f29f134fff3377ffffff8f2f40af3362ef6fffcf47c48f134f8fff50ff4745af27f",
  "09f0360bf6ff2ffffffdff3c18f0b40ff11f1fff1f1ff115fff1159ff51f1ff3b51ff1151ffffffff5555f",
  "f115fff7f5fff5575ff3ff1ff115fff7f73ff1357fff551ff75558f01410ff5f04f55c4ff115f2f63f2fff",
  "fff4f11406f7f6f4f65462f336f0f3ff0ff45450f23ff1f51513f6ff20f0f42ffffff0f8140fff363fff3f",
  "3ff3762ff3373ff63ffff6776ff7362ffffffffeffeff336fff3376ff6767ff33f3fff362ff6f66ff2f62f",
  "ff362ff236fff6f45fff7f4ff7766ff7777ff55f5ff6544ffdddcffefefff4f44ff5f4fff7554ff4545fff",
  "7f5ffd555ffef66ff5757fff5cg12/32fffff6fbff3ffbff36fefffafaffb2fbff3ffefffffeff72fbfff3",
  "fbfffffefff2ffffb3ffffb3feff33feff33g11/"]

/-- Packed bitset 45 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask45 : Nat := sunMask% [
  "8f0951fffff00f195fff5b511f49f2ff2bf21f19546f6f7fcfcfdc0f197f2f3b72ff4f5dffffff1f0b503f",
  "6f72g14/09508f136dffffff0f5360ff13710f53f09f3371ff5766g12/0f136f0f3370ff57650f33f1g10/",
  "eb1f13624ff3640f13608f01470ff1f3ffffffff15531f51f3ffffff4f5f477f7f7fffffff0f114f0f7f53",
  "ff4567ff23f33f2363ffffff0f234b0ff1474ff5c7af2f630ffff20f1ff1ff1f530f4ff0ffffff0f1f40ff",
  "6f6f4fff548f9fcf0fff50ff4f6dff6ff41f0f683f6f630f0f420fff401f1f51g108/9f01f71ff3f4fffff",
  "fff55573f41f4ffffff5f55447f6f6f5f45461f114fff315cff676f1f23f41f014f3f6f6f1f0147fff1455",
  "f0344fff5452ff1f8ffffffff11512f4ff0af21412f11406f6f6f6f65452f114f2f33d0ffdfcf2f23f03ff",
  "160bfffefffffff6ff564ffffff9f11511ff1f01f1141ff11519fc9ff9f2148ffffff7f6f6f5f5f461f154",
  "f1f31f0ff5555ffffff3f1f403f6f6a1f01421ff1411f11519f41ff2ff1f02f33f2ff11f11ff1f1af23f24",
  "f55f46f6fff5f55f58fd9ffff31f8ffffff0f23f01f01ff3f6ff20f11f22ff3f22ff1f08f016f0ff1f0fff",
  "ffffff17f0f61f88ff1612f3362ff6f6f4f45640f116fff31f0ff45672f23f01f41603f6f62ff0362fffff",
  "f0ff1609ff1f50ff1f40fff66fff15fffffff8ff1440ff154ffff6f4ff5ff0fff4f0ff1f4fff5450ff3f43",
  "ff1443fff664ff5c60ff1f64ff1448ff147ffffff0ff142ff55572f63f28f21f2ffffffff6f6f6f4f462f3",
  "36f0f3152ff45470ff3ff1f01427f7fe64fff42ffffff0f01628ffb610ff9f02f3f62ff1b510ff9f08f294",
  "00ff940efefef4f6d446f1d4f0f3950ff4d451f3bf11f1b593f6f620f09422ffb620f0d408ff15fffffff0",
  "f516fff5f5f0f43ff8f614f0f515f6f6f6f6f454f0f514f0f715fff455f1f63ff1f435fffefffffd9df2ff",
  "36f0f414faf035ffff3f29f134fff3377ffffff8f2f40af3362ef6f7fcf47448f134f8fff50ff4745af27f",
  "09f0360bf6ff2ffffffdff3c18f0340ff11f1fff1f1ff115fff1159ff51f1ff3351ff1151ffffffff5555f",
  "f115fff7f5fff5575ff3ff1ff115fff7f73ff1357fff551ff75558f01410ff5f04f5544ff115f2f63f2fff",
  "fff4f11406f7f6f4f65462f336f0f3ff0ff45450f23ff1f51513f6ff20f0f42ffffff0f0140fff363fff3f",
  "3ff3762ff3373ff63ffff6776ff7362ffffffffeffeff336fff3376ff6767ff33f3fff362ff6f66ff2f62f",
  "ff362ff236fff6f45fff7f4ff7766ff7777ff55f5ff6544ffdddcffefefff4f44ff5f4fff7554ff4545ff7",
  "7f5ff5555ff6f66ff5757fff5cg12/32fffff6fbff3ffbff36fefffafaffb2fbff3ffefffffeff72fbfff3",
  "fbfffffefff2ffffb3ffffb3feff33feff33g11/"]

/-- Packed bitset 46 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask46 : Nat := sunMask% [
  "g14/9fdg12/effffff3fbf777fff7fcfdffcffbf7f2fbff3g18/bg22/9ffffeg19/6g47/2g17/bfffeffff",
  "f676ffffbffff4f1g19/dfffffffff7fff6f7g17/afff5fffffffffag17/afcf0fff6f4fffffffefffefff",
  "ff4fdff1ffffff5fcffeffffffffbff6ffffffcffffcff9fffaffff3ffffffffeff7g12/dfcfffffffff5f",
  "fff9g114/bg22/eg10/66ffff7ffffffeffbfffffbf7fffffffbfbff6g10/efbfffefffff67g12/ag17/7f",
  "dg11/bfefffffffefefefff9f5f6ffffdg22/efffffff6fff65g22/71ffffffdg17/7fff6fdfffeeffff7f",
  "3ffff5g18/bfffff9fffdf1ffff15g11/6fffff7ffff6ffffff7g11/7ffff6g30/eg19/dfff6ffff6g12/8",
  "g17/4ffffcffffff2fbf73ffffefffffffff9f7g13/affff7ffffffbfffffffffefffffff4ffff9fffff5a",
  "fffffefff76g18/afff7fffff6g11/5faffff5g18/bfffefffffcfffffffeffffdfffff7ffffff2ffff2ff",
  "ffff6feffeg18/efeffeffffffbffffbg36/6ffffbg112/dfffffff5fdfffffffff4g17/6fffefefefffff",
  "dfdg13/7feg17/dfdf6fffefcfffffffcf5fffffffdfdf5g19/efff66ffffffcfcfffffffdfefff55fffff",
  "fffeff6g23/5dffffdg14/bg23/bg19/7g41/7g11/ef2fffff6ffff6g20/bffeffffffefefeeffbg15/3fb",
  "fffffffffbg64/bg14/bfffffff77g11/7g14/bfffffff7g12/5g10/77g35/dffff5fffff55g11/7g22/eg",
  "19/7ffff7ffffff7g25/efffffbfff3fbfffffffffeg19/efff7g11/"]

/-- Packed bitset 47 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask47 : Nat := sunMask% [
  "g29/eg11/7ffffffeffffeffffffaffffbg18/bg22/9g72/3g21/effffff7g10/eg55/afffdg29/eg25/6f",
  "fff5g11/eg11/7ffffffeffffcffffffbg16/7g29/9g137/eg23/eg18/bffff6g12/bfffeffffff7g131/5",
  "g42/7ffffdg18/bfffff9fffffdffff5g23/6g23/6g59/7g30/7ffffdg11/7g35/7ffffffbfffffffffeg1",
  "2/bg12/effffeg40/dfbffffdg18/bfffefffffeg25/3ffff7ffffff6ffffeg35/bg154/dfffffff5g11/4",
  "g17/7fffeg25/7g39/dfffffffdg28/6g22/ddg11/6g23/5g118/efffffff6g35/efffeg19/3g11/bg64/b",
  "g35/7g88/dg109/bg47/"]

/-- Packed bitset 48 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask48 : Nat := sunMask% [
  "g36/3fff7fffffffcffffcg11/3g18/bg27/eg67/bg21/efffff77g80/eg47/dff5g23/6ffffffdffffdff",
  "dffffffff7g24/dfdg152/eg23/eg10/7fffffffbffffeg12/bfffeffffff7g56/efffffdffffffffdg35/",
  "5g23/5ffffffdg17/7fff6fdfffeeffff7g31/dfffff5ffff5g23/6ffffff7g11/7g55/dg39/4ffffcffff",
  "ff2fff73g16/7g13/eg11/bfffffffffeg18/dg11/6g18/afff7fffff6g11/5ffffff5g18/bfffffffffcg",
  "30/7ffffff6feg193/dfffffffffdfffffffff4g17/6fffefefefffffdfdg13/7feg17/dfdg15/dfdfffff",
  "ffffdg25/77ffffffcg16/7ffffffffeffeg23/5g118/eg12/6g23/effffffefeffeg18/3g11/bg136/dg1",
  "1/7g35/dffff5fffff5g60/7g54/eg35/"]

/-- Packed bitset 49 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask49 : Nat := sunMask% [
  "g29/effffff3fffff7fffffcffffcg11/3g18/bg27/eg67/bg17/bfffeffffff7g102/9g28/5g23/6fffff",
  "fdffffdg11/3g11/7g12/dg154/eg23/eg18/bffff6g12/bfffeffffff7g71/dg59/5ffffffdg17/7fffff",
  "dfffeg12/dg18/bfffffdfffff1ffff5g23/6ffffff7g11/7ffff6g90/4ffffcffffff2ffff7g30/bffff7",
  "ffffffbg28/dg11/6g18/ag21/dffffff5g18/bfffffffffcg30/7ffffff6ffffeg190/dg19/4g17/7fffe",
  "g25/7g21/dg17/dg36/7ffffffcg16/7g11/6g23/5g118/eg12/6g23/effffffeffffeg18/3g11/bg189/d",
  "g66/7ffffff7g71/7g11/"]

/-- Packed bitset 50 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask50 : Nat := sunMask% [
  "g36/bg11/effffeffff7feg23/bg47/7g47/bg27/77g162/eg11/bg303/eg11/efffff7g66/5g28/efffff",
  "efffffff7ffffdg24/dfffffdffff5g23/6g23/6g59/6g12/bg17/7ffffdffffffbfff77g16/7g18/7ffff",
  "ffbfffffffffeg19/bg10/6g18/bfff7g17/5faffffdg18/bfffffffffcg18/7g11/2ffffff6ffffeg23/e",
  "g11/bg154/dg19/4g17/7fffefeg23/7g21/dfffffeg11/5g35/76ffffffefffffffffdfffffddg11/6g23",
  "/5g64/7g41/7g11/ef3g41/eg23/3g11/bg189/5fffff7g35/eg24/7g42/bg47/"]

/-- Packed bitset 51 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask51 : Nat := sunMask% [
  "g24/dg17/7fffffdffffdg11/7g18/3g25/dfedg35/eg23/1g26/1ff7dfffe4ffffffffeg23/7g17/7g29/",
  "efffff3g31/eg19/df7ff7g14/7fffdfffd5g10/d5g14/bfeffffff78f5fd6cfffe5g116/eg23/effcffff",
  "ffdffffeg23/dffffffffeffeff9fcfffffff9f8fdfffffedg30/7feffdffffffffbff2ffefff7f7ff5g11",
  "/9ffffff6f7ffeg18/6ffff4g48/7fffff7ffff7g36/7ffffe7ffff7g23/7ffffff7ffff5ffffffefffff6",
  "fffff7fdffdg26/dfffffefff7fdff76ffff7ffffffffcfeg19/4f6ffcffffff2f3ff3ffffff5f5ffdg18/",
  "ef6fffff5fefbfefffff4ffeg17/dffffffeffff6g18/affff7ffffeg18/7g24/7fffd7effff6g10/cffff",
  "fffdg11/6f6g17/6fef7fffdg27/7fdf7fffff4fffdg17/e9g11/3ffffffdffff6ffffff9ffff3ffefffdf",
  "ffdg27/1fdfbf6ff6dfffd2g24/df5fffffffff4f6g11/7fff6f7fff7f7g21/7f6fffff5g11/dfffeg13/d",
  "fdfffffffdf5g21/bf7ff7ff7fffdf7fd7g18/ef7ffeffffffbf7ff7ffffffdfffe5g116/dfffffffffef5",
  "ff6ffffff6feff6ffffffff3ff2efffffff7ff7g11/9ffffff6fffffff5fff7f7ffefffff6g125/dg11/6g",
  "11/5g11/eg11/dg11/5g23/6fffff7g26/bff3ffffffefefffffffffafbg33/eg17/bg17/"]

/-- Packed bitset 52 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask52 : Nat := sunMask% [
  "g24/dg23/dffffdg11/7g18/bg27/eg95/e7g50/7g29/efffff3g51/df7g17/7fffdffffdg11/7g24/cfdg",
  "149/effeg11/eg32/effeffbg11/afffffffeg31/7g13/bfffffeffffffffdg11/dg30/6ffff5g48/7g53/",
  "7ffff7g23/7ffffff7g11/efffff6g43/efffffdg39/4f6ffeffffff6f7ff7g30/ef6fffff7g11/dg20/dg",
  "11/6g18/effff7ffffeg47/dg125/eg12/7g11/eg11/7ffeg35/7fffffeg35/5fffffffff4g13/7fff6f7g",
  "27/7f6fffff7g11/dfffeg13/dfdfffffffff5g29/7fffdg23/ef7ffeg18/dffff5g116/dg11/5ff6fffff",
  "f6feffeffffffffbffeg23/9ffffff7g148/dg47/dg11/dg59/7g54/eg35/"]

/-- Packed bitset 53 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask53 : Nat := sunMask% [
  "g24/dg40/7g47/dg35/eg23/9g26/bffffffffeg50/7g29/efffff7g31/eg21/7g17/7g20/5g16/eg17/e7",
  "g150/dg28/dg16/dfffffffffbffffffffdg47/7ffeg20/dffffffff7g26/5g200/eg25/eg21/6g11/7ff7",
  "g38/7fefffefffffeg32/6g28/eg65/eg21/6g85/eg12/3g23/3ffeg35/bg14/eg26/7fffffffffdf7g17/",
  "7g29/7fffff7g31/dfffffffff7g21/bg37/7ffeg22/e5g128/7ff6ffffffffeg14/2g23/dg14/7fffffff",
  "feg131/dg59/dg56/bff3g18/bfbg69/"]

/-- Packed bitset 54 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask54 : Nat := sunMask% [
  "g24/dg40/7g134/bg59/7g29/efffff3g71/7g20/5g35/7g140/efffffffffdffffeg23/dffffffffeffef",
  "fbfefffffffffaffffffffdg44/bff2ffeg20/9g35/4g200/eg45/df6g11/7ff7g38/7fffffeg38/6g28/e",
  "g65/eg21/6g19/eg65/eg12/7g23/3ffeg35/bfffffeg35/5fffffffffdf7g17/7g29/7fffff7g31/dg31/",
  "bg37/7ffeg23/5g116/dg11/dff6ffffffffeg14/2g23/dg155/dg11/eg23/eg23/dg59/7g18/bfbg69/"]

/-- Packed bitset 55 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask55 : Nat := sunMask% [
  "g48/dffffdg11/7g47/dg86/3ffffffffdg50/7g29/efffff3g53/7g37/dg15/bfffffffffef7fffeg211/",
  "bg59/effffffffdg11/dffffffef7g21/effff5g150/eg49/efffffffffeffff7g10/eg19/ef6fffffffff",
  "af3ff3ffffffdfdffdg18/ef6fffff5fefffefffff6g20/dg11/6g18/efffffffffeg49/eg123/e9g11/3f",
  "fffffdg11/9ffff3ffefffdg73/5fffffffffdf6g17/7g29/6fffff7g31/dfffffffff5g29/7g27/ef7ffe",
  "g22/e5g128/5ff6ffffffefeg11/bff2g23/9ffffffefffffff5g140/dg47/dg11/dg59/7ffffffeg11/af",
  "bg33/eg35/"]

/-- Packed bitset 56 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask56 : Nat := sunMask% [
  "g22/dddg11/3fffff7fff7fdffffcg11/3g12/bfff7fbg27/eg85/bfffffffff77g32/5g17/7g11/5g17/e",
  "fffbf7fffffffff9fffffdg25/5ffffffff35f5fffffffffbf7ff2ff7fffdffffdffdffffffff3ffffffff",
  "7ffebg11/dfdfff3ffff3g116/dg19/dfffcffeg11/effefefdffffeffdfdfffffddffffffbfeffebfffef",
  "ffefff9fefdffffffdg30/7f5g14/a7fefffffeffdff5ffffffff1g30/7ffff5g29/7g18/7fffffffffeeg",
  "24/bfff6fbg11/3ffff7g23/6fffffd7g11/7fffff7feg32/effffffffefffffdg37/7f5f6ffeffffff7f7",
  "ff7ffeg13/7g15/6ffeff7f7fffffffffdg20/dg11/6g28/6g11/5ffffff7g28/dg37/7f6g17/6g27/7g39",
  "/eg12/6fffff5fffffeg11/6g14/dfdfffff5g15/7f7fffeg25/dfffffffff5fffffffff5f5g11/7fff7f7",
  "fefffffffffdfdfffffdfffffff7f7fffbf7g11/dfdfbg15/dfffffffff5ffffffff7g14/7ff7ff7fffdfe",
  "fffff7ffffffff7ffffffff6ffeffff6g13/dffff5g128/7ff4ffffff7feffeg11/affffffffeffeffff7f",
  "fffff1ffffff3fffffbfffffbfeg134/dg11/6fffff7g17/eg11/cg11/5g59/7ffffff7g11/3ffff3fffff",
  "fffeg39/bfefff3g11/"]

/-- Packed bitset 57 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask57 : Nat := sunMask% [
  "g36/3fffff7g22/3g18/bg27/eg85/bg10/7g155/2g23/3g11/eg12/dg154/eg11/eg30/bffffeg12/bg82",
  "/dg35/5g48/7g41/bg11/3ffff7g23/6ffffff7g107/5ffffeffffff7ffff7g35/eg35/dg11/6g28/eg11/",
  "dffffff7g28/dg233/dg19/5g17/7fffeg11/dg13/7g21/dg17/dg36/7g23/7g11/eg23/5g131/6ffffff7",
  "ffffeg11/eg30/3g11/bg148/7g47/7g59/7ffffff7g71/7g11/"]

/-- Packed bitset 58 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask58 : Nat := sunMask% [
  "g24/dg17/7g22/7g18/bg27/eg96/7g80/eg47/dg29/7g20/7g26/dffffffff7g116/dg23/eg14/eg22/dd",
  "ffffffffeffeg12/9fefdffffffdg30/7g16/effeg20/9g30/7ffff5g48/7g89/7g17/7feg41/eg45/5f6f",
  "ffffffff7f7ff7g50/dg20/dg11/6g28/eg47/dg39/6g45/7g39/eg12/7g23/7g22/dg21/eg25/dfffffff",
  "ff5fffffffff5f7g15/7f7g19/dfffffff7f7g17/dfdg17/dg96/5g131/4ffffff7feg14/ag23/9g155/dg",
  "11/eg23/eg23/dg78/bg53/bg17/"]

/-- Packed bitset 59 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask59 : Nat := sunMask% [
  "g42/7g22/3g18/bg27/eg85/bg10/7g179/3g35/3g143/eg11/effffeg30/eg12/bg58/eg23/5g35/5g48/",
  "7g41/bg11/bg35/7g107/5ffffeffffff7ffff7g71/dg11/6g28/eg47/dg85/7g39/eg24/eg11/6g22/dg4",
  "7/dg19/5g17/7fffeg25/7g21/dfbg15/dg96/5g131/6ffffff7ffffeg11/eg30/7g160/eg23/eg156/bff",
  "fffbg11/"]

/-- Packed bitset 60 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask60 : Nat := sunMask% [
  "g24/dg11/3fffff7fffffdffffdg11/7g18/bg27/eg96/7g80/eg47/dfffffffff5g11/bffffeffffffdff",
  "ffdg11/7g24/dfdfff3g148/eg11/eg35/eg12/bg41/7g17/7g10/dg11/dg30/7ffff5g48/7g53/7ffff7g",
  "23/6ffffff7g17/7g34/eg14/dg39/5ffffeffffff7ffff7g71/dg11/6g28/eg18/7g28/dg37/7feg45/7g",
  "39/eg24/eg11/7g22/dg47/dfffffffffdfffffffff5g17/7fffeg25/7g19/dfdfbg15/dfffffffffdg26/",
  "7ffffffdg25/effeg18/dffff5g131/6ffffff7feffeg11/eg30/7g148/dg47/dg11/dg59/7g72/bg17/"]

/-- Packed bitset 61 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask61 : Nat := sunMask% [
  "fffbf3ffffff5ffbffffffffdffdffffffff1ff9ffffffffcffffcffffff6ffff7fffffdg11/93ffff2g20",
  "/bfeg19/6g35/6fff7fffff67afbg13/efff3f6f6fff67ffffffff6bf7g20/75g10/5ff7ff7g20/bff77f7",
  "ffabffff37f3ffffffff23fffff1f7ffffffff2f6f4fffff4f5fffffffff5f7fffffffff8fffcfff6f7f4f",
  "ff7fffffff8fff5fffcf6fff6fffffbfff7f6f6f5f0f4f0fff6g117/abf77g19/effeffffff7fff66ff7f7",
  "g17/7fff6f6f3f2bf6ffff7fffffff3f2b6fffff67g12/6g17/7f7ffdffffff6f93ff6f6fff6f6ffffffff",
  "f6ff7fdffffffefabfdfff7f1g12/6ff7f5g18/dffff5ffffffdffdg14/7fff6g13/5ff5f5fff55g12/5ff",
  "ffff5fffff5ff565ffffffff63ff6fffff7f33f2ffffff5ff7fdffffff4f57f46f7g27/4f23ffffbfff7f7",
  "ff71f13ff2ff3f2ffffffff2fefcg17/4f6ffcffffff2f3f63ff6fef4fcf64g11/3ff4ff7af2fffff5f713",
  "f6ff2ff6f6g16/9f55fffff4ffff6g18/8ff954ffff6f4ffdffffffff0ff9f5g15/d55bfff66dffdcg124/",
  "bf14fffff6f7ff2ffffffcffdfcffffff1ff9f1efefff5f7df5ffffff0ff9f1ff4df59ffbfdff5ff97f6ff",
  "21f59ffaffff2fffffffff5ffffffff5f57ffffffff5ff7g10/ddff7f7fff7f6fffffffff7ffffffff5ff5",
  "f6fffff77ffffefffffdg17/6f5fffffffdf5g23/7f76ff7fffcf5feg15/4f45ef7ff6ff7f75ff7ff6ffff",
  "ffdfffe5g20/7bg11/dfdfffffffff9dbffffffff5d75g10/dfff55f5ff7ff5fff55fff7f73ff5f5ffff57",
  "1ffffffff6fcf4fffff6f5ff4ffffff6f6ffeffffff4f1fd4ffffff5f7ff7ffffff0ffff9ff7fff0ffffff",
  "fdfd93f6fff5fffcg123/6f45ffffffff77f6ffffffff75fdfffffffffddcffffffff4ff4g10/5fffc555f",
  "ffffffff7f7ffef66fff75ffff5eg19/effff7g26/effffffff7ffffffbfffffffefffeg10/bffeffbbfff",
  "ffbg11/"]

/-- Packed bitset 62 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask62 : Nat := sunMask% [
  "fffff7g30/bg11/cffffcffffffeffff7g18/bg47/7g35/6fff7fffffffbg21/7fffff77ffffffffeg71/a",
  "g17/bg17/ef6feg17/5g15/efffffffcg11/8g13/eg13/efff9fff1g265/bg11/efffffffff7g64/5fffff",
  "fdg17/7fff6g13/5ffff5g24/5fffff5ffff5g12/eg10/6g23/eg48/bf9fffbffff2g12/eg17/5ffffdfff",
  "fffbfbffbffffffdfdffdg30/bfffffffff6g18/5ffffffeffff6g18/affffeffff6feg11/affff5g18/bf",
  "ffffffffcg126/7g23/cg11/bg23/7g35/2g18/5g11/5g17/7fffffffeg21/7g13/eg23/ef5fffffffdg28",
  "/effffffefdg50/5g35/dg11/bffffffffdffdg10/dg12/7g22/71g10/ef6fffffeg23/efbffeg30/3g11/",
  "bfefff7fffeg125/4g59/7g29/7g30/7g42/bg47/"]

/-- Packed bitset 63 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask63 : Nat := sunMask% [
  "fffff7g30/9g11/cffffcg11/7g18/bg25/bfeg59/7g35/67g32/7g11/5fffff7g29/efffff7g29/7f7g21",
  "/7fffffffff8fffdg11/7g11/5g15/bg15/cfff7g252/dffffffef9fffefefffef6g14/dffffffeg23/eff",
  "ff5g18/dg11/dg40/5g30/dffff5ffffffffeg14/6g18/effffcg54/effff6ffffffffafeg19/cf6ffdfff",
  "fffaf3f63ffffffdfdf7dg18/ef6fffff5f7fbfeg26/5ffffffcffff6g18/8fff55ffff6feg16/7g155/9f",
  "fffffeffff2ffffffcffffeffffff9ffff1efffffdffffdg11/1g23/ag30/df5fffffffffdg19/7fffff6g",
  "23/6fffff7fffffeg23/6f5fffffffdf5g23/7f76ff7fffcf7feg19/ef7ffeff7g15/dfffe5g46/dg12/dg",
  "10/dg17/5g18/7ffffffff7fcfffffffefdg11/7g11/9fd4ffffffff7ff7g11/9ffffffefffffffdfdg138",
  "/5g11/7g11/dg23/dg71/7g54/eg35/"]

/-- Packed bitset 64 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask64 : Nat := sunMask% [
  "g24/dg11/3g11/cffffcg11/7g18/bg27/eg59/7g35/67g32/7g11/7fffff7g29/ag47/5fffffffff5f7ff",
  "fffffffafffffff7f7fdg15/5g25/dfdfff5g145/effeg10/76g22/7fffffffbfaffeg12/bfefffffff67g",
  "30/7ffffdffffffffbfff6fffffefeg14/dg30/6ffff5g30/dg17/7fff6g43/dfffff5ffff5g23/6ffffff",
  "7ffffdffffffefffff6g49/dfff6ffff6g30/4f6ffcffffff2f3f73g30/af6fffffffffbfffffffeg20/dg",
  "11/6g18/afff77ffff6g18/7g28/dg150/eg11/7ffeg20/5g35/6g20/5fffffffff5g17/7f7fffffeg21/7",
  "f6g17/dg19/dfffffffff5g23/7f76ff7fffcg25/7ffeg18/dffff5g118/efffffffff7ff6ffffff6f6ffe",
  "ffffffffbffeg30/7g148/dg11/7g11/dg23/dg71/7g54/eg17/bg17/"]

/-- Packed bitset 65 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask65 : Nat := sunMask% [
  "fffbf3g42/cffffcg11/7fffffdg12/3g25/bg57/7fff7fffffeg17/efffffffefff67ffffffffeff7g21/",
  "7g37/bffffffffaffffff7f3g26/af6f6fffff4g23/afffeg11/7fffffff9fffffffff6g13/7fef6ffffff",
  "fefff7g229/6g22/dffffffffbbff6f6fffef6fffffffff7ff7fdffffffefaffffff7f1g12/eff7f5g18/d",
  "ffff7g24/7fffeg13/5ff5f5g17/5g12/dff5f5fffffffffbff6ffffffffbf6g18/effffe6f7g27/6f2g21",
  "/eff7f6ffffffffafefeg19/7ffdffffffbfbffbff6fefdfdf75g11/3ff4ff7ffffffff5fff3f6ff2g21/b",
  "f5ffffff4ffff6g18/affbfeffff6fcg11/1ffbf5g155/56g22/cg12/efffffdffff5ffffff1ffff3fffff",
  "5g11/97ffff2ffffffeffff6fffffffff5ffffffff5g29/7f7fffff6fffffffff7ffffffff5ffff6fffff7",
  "7ffffeg23/efdfffffffdg28/effffffffdg17/cfcdg11/dfffffeffffffdffffdg57/d75g15/5f5ffffff",
  "fff5g17/df7ffffffffefcfefffffeg23/efbffeg30/efffffffdff9ffeg131/6f45g11/6ffffffff77fdg",
  "11/effffffff4ff4g10/7fffcff5g11/7ffef66fffffffff5g25/7g54/eg13/eg21/"]

/-- Packed bitset 66 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask66 : Nat := sunMask% [
  "3faea3ffffffeffe221ffd513ffe2f8fde40ffffff9f8ca80f0c20ffffff3fff338fac8d7f5d1fffcd640f",
  "4f421f1df18ffc00ffffff103081ffffff40f80201f020403a0000f040ffffff10323f3232f2g12/00f00f",
  "ccf444f4746f007f001131f188f800ffffff54e4f5ffffff41f8f080f0f000a2f0g12/1080f00080f0ffff",
  "ff33f3f3fffffff2a3f2fee6f600dff09ddff98ff0f0ffffff702fc5ffffff42ff4481f0441f02c4f4f8f4",
  "ffffff1ff064g12/33f377222267400f44f44464204f45ff11f5bbf26g115/912081ffffffc0f88080f000",
  "a2a322f05040ffffff9f0020900028fffffff7f7ff802005d19119ffc464f26f229915f18ff001fffffff2",
  "f2b3g13/3f222222222227262ffffff333333222222ffffff33f33b222227e6a222f666f6227f6fffffffe",
  "af226ffffff1af0f1ffffff4efcc466f4c402f2c002f0c0ffffff12f1ef3ff1f1ffffff7ff7f70ff0f543f",
  "0eff6f4e59bfff91bf3f18af0c1fffffff4f6fdffffff4cfef444f6f6fffffff456f4ffffff5557ff666ef",
  "fffffff77f7f76467f54446fff777fff44ff45557f5fff6f4ffffff7fecc5ffffffcff8000ffc0f4f0a54f",
  "f5af1ffffffff19314f08f0g12/0f28056f0800ffff7f2f6f221f1bf18ff88fffffff182f81ffffff48ff4",
  "0f9ff1108ff00g12/180f20080f22ffffff3fff330a2f0548ff18fc4f6c484fff591ff58fff00g114/1022",
  "8dffffff40fa0944f6cd000209205afdffffff32222f080a29ffffff33f33b44664d402309fddffd005f0b",
  "1513f9a8f389ffffff7464cdffffff54fcc454ffd45f46c55474ccffffff5444e4fcccfeffffff77f7f7f4",
  "64c5f4f4c4fcceec544fc555f5f5ddf4c4ffffff193399ffffff59fb9919f319ff13191bd359ffffff1913",
  "bf3b133bfffffffff77f19337dfffffffd7f7d1d5f1f59f3ff99f319ffffff19f1bdffffffd9f9f979ff31",
  "19f37119f9f1ffffff1ff1f119f53fffffff3bf3331bf137fbf131fdf57599ffbf19f1f199f9f1g114/1c2",
  "7a1ffffff4ffe2105f62006866004766g13/843620ffffff37f73b173735441621fc46640f4f60bd9ff9fc",
  "f620fffffff02483fffffff0ff20f0f480f466f4ff7440fffffff02f20f02f30fffffffbf733g13/46cf4f",
  "f6f08ff35f5f9f511ffffff76e6e7ffffff66fe77f3f3336676e7227263ffffff76666faaaaabffffff37f",
  "333a2322f632233f76677226fff3333f3g12/"]

/-- Packed bitset 67 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask67 : Nat := sunMask% [
  "3faea3ffffff6ffe221ffd513ffe2f0fde40ffffff9f8ca80f0c20ffffff3fff338fac8d7f5d1fffcd640f",
  "4f421f1df18ffc00ffffff103081ffffff40f80201f020403a0000f040ffffff10323f3232f2g12/00f00f",
  "4cf444f4746f007f001131f188f800ffffff54e4f5ffffff41f8f000f0f000a2f0g12/1080f00080f0ffff",
  "ff33f3f3fffffff2a3f2fee6f600dff09ddff98ff0f0ffffff702fc5ffffff42ff4401f0441f02c4f4f8f4",
  "ffffff1ff064g12/33f377222267400f44f44464204f45ff11f5bbf26g115/912081ffffffc0f88080f000",
  "a2a322f05040ffffff9f0020900028fffffff7f7ff802005d19119ffc464f26f229915f18ff001fffffff2",
  "f2b3g13/3f222222222227262ffffff333333222222ffffff33f33b22222766a222f666f6227f6fffffffe",
  "af226ffffff12f0f1ffffff46fcc466f4c402f2c002f0c0ffffff12f1ef3ff1f1ffffff7ff7f70ff0f543f",
  "0eff6f4e59bfff91bf3f18af0c1fffffff4f6fdffffff44fef444f6f6fffffff456f4ffffff5557ff666ef",
  "fffffff77f7f76467f54446fff777fff44ff45557f5fff6f4ffffff7fecc5ffffff4ff8000ffc0f4f0a54f",
  "f5af1ffffffff19314f08f0g12/0f28056f0800ffff7f2f6f221f1bf18ff88fffffff182f81ffffff48ff4",
  "0f9ff1108ff00g12/180f20080f22ffffff3fff330a2f0548ff18fc4f6c484fff591ff58fff00g114/1022",
  "8dffffff40fa0944f6cd000209205afdffffff32222f000a29ffffff33f33b44664d402309fddffd005f0b",
  "1513f9a8f389ffffff7464cdffffff54fcc454ffd45f46c55474ccffffff5444e4fcccfeffffff77f7f7f4",
  "64c5f4f4c4fcceec544fc555f5f5ddf4c4ffffff193399ffffff59fb9919f319ff13191bd359ffffff1913",
  "bf3b133bfffffffff77f19337dfffffffd7f7d1d5f1f59f3ff99f319ffffff19f1bdffffffd9f9f979ff31",
  "19f37119f9f1ffffff1ff1f119f53fffffff3bf3331bf137fbf131fdf57599ffbf19f1f199f9f1g114/142",
  "7a1ffffff4ffe2105f62006866004766g13/043620ffffff37f73b173735441621fc46640f4f60bd9ff9fc",
  "f620fffffff02483fffffff0ff20f0f480f466f4ff7440fffffff02f20f02f30fffffffbf733g13/46cf4f",
  "f6f08ff35f5f9f511ffffff76e6e7ffffff66fe77f3f3336676e7227263ffffff76666faaaaabffffff37f",
  "33322322f632233f76677226fff3333f3g12/"]

/-- Packed bitset 68 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask68 : Nat := sunMask% [
  "ffffabg16/77ffffffbfffeag12/efffeeg12/afffafffff7fffffff7fff6f3ffff7g13/efbbbg16/beg19",
  "/efbfffefffeg12/beffbffffffffeffffffffbag19/6e7f7g13/6fff733b3g15/efffag27/7f7feeffffb",
  "fffabffffbg14/afeg14/bffffffabfeg12/bffbfeg18/abbfefffffefffeffffbefefffbbg253/3ffa3fa",
  "bffbg14/efeg15/efefefffffffffefff7fff6g10/32g30/7fffffff7f7f7ffffffbffbg29/7g13/b3ff3f",
  "3bbf3g27/7fff6fffffff7fffeg39/7fff7ffffffeff6fff7f7fff7g55/beffffeg12/6g17/7ffffa7ffff",
  "fffffbffffffffaag19/7f2ag16/befffffeefeg14/aaf2fffff7fffefff7effff7bbg124/ef7eg14/6ffe",
  "f77fffff6g11/effffeeefeg13/6eff6ffff77fffffff7fff7f77f7fffff7effffffff6eg16/6fff67ffff",
  "ff6fffefffffffefffefeeg16/6eff7fffff7ffffff77efff77fff7g34/bfffbbffbbfbfbffffffbffbg66",
  "/bg17/bbffffffbffffbg54/bffffbg123/7e7g16/7f6fffffffffeg17/eg13/7fff7ffff777g10/eg20/e",
  "efeg14/6ffeff6f7fffff76ffffffffeg35/7ffffffef2fffb7fffbf7fffffffff6e7eg14/3ff3fe6f7ffb",
  "3f77ffffffffeg22/aabfaffffffff7g10/b3b3g14/"]

/-- Packed bitset 69 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask69 : Nat := sunMask% [
  "ffffeg17/77g10/eeg34/efffff7g11/6f7g40/eg19/eg23/eg41/ef7f7g13/6fffff7g49/7f7g34/eg65/",
  "efffffeg11/eg258/7ffe7g42/eg17/eg50/7fff7g54/7ffff7g35/6fffffff7fffeg57/7f7fff7g98/7g1",
  "8/eg22/6eg41/eefeg14/eg239/7g17/7fffefffffff7fffeg31/7effffffff7g13/7g343/7e7g16/7f6ff",
  "fffffffeg35/7ffff777g10/eg20/effeg14/6ffeff6f7fffff77ffffffffeg42/ef6g20/7ffeg14/7ff7f",
  "e7f7fff7f77g31/efffeg20/7f7g14/"]

/-- Packed bitset 70 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask70 : Nat := sunMask% [
  "ffffabg16/7g12/eg30/afffafffff7fffffff7fff6fbg40/eg42/bfffbg17/bag20/e7f7g18/bfbbg47/7",
  "f7ffeffffffffabffffbg14/bg39/bffbg20/bfffefffffeg11/efffbbg256/bbfbg50/eg18/bbg42/7g54",
  "/7ffff7g47/eg39/7g10/effefffffffff7g92/7ffffag10/bfffffffffag21/bg17/bg27/ag383/bg19/b",
  "ffbg66/bg17/bbg66/bffffbg123/7f7g60/7ffffffff7f7g34/eg17/eg10/76g51/ef2fffb7g17/7g29/7",
  "g32/ag23/bfbbg14/"]

/-- Packed bitset 71 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask71 : Nat := sunMask% [
  "ffffabg16/77ffffffbfffeag12/efffeeg12/afffafffff7g11/6f3g21/bbg17/eg42/beffbg17/bag20/",
  "e7f7g13/6fffff3b3g47/7f7fffffffbg24/afeg14/bg25/bg20/abffefffffeffffffffbefefffbbg253/",
  "3ffb3ffbg19/eg33/7fff6g10/76g30/7fffffff7f7f7g39/7g14/7ff7fffff7g31/6fffffff7fffeg39/7",
  "g13/6fff7fffff7g56/effffeg12/eg17/7ffffa7fffffffffbffffffffaeg21/bbg17/eg23/aafag19/7b",
  "bg126/7g62/effffffff7ffffffff7fffff7ff7fffff7fffffffff6g17/6fff7fffffff6g11/efffffeeg1",
  "6/6eg17/efff77g38/bfffffffbbfbfbffffffbffbg66/bg17/bg12/bg54/bg128/7e7g16/7g11/eg17/eg",
  "17/7ffff777g10/eg20/eefeg14/6ffeff7f7fffff76g51/ef6ffff7fffbf7g27/3fffff7f7ffb3f7g33/b",
  "bg22/bbg15/"]

/-- Packed bitset 72 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask72 : Nat := sunMask% [
  "g23/7g11/eg95/eg87/7f7g69/7f7ffeg417/eg76/7g54/7ffff7g47/eg57/7f7fff7g98/7g776/7f7g60/",
  "7ffffffff7f7g63/7g52/eg54/7g32/eg26/7g14/"]

/-- Packed bitset 73 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask73 : Nat := sunMask% [
  "ffbff3g17/bg11/7ffffffffbg15/bffff3ffffff7g11/bg25/3fa7ffffff7fff2affffeeffbfbbg12/bfb",
  "g37/6f2f7ff2g20/e7f7ffffff6ffffafff7g22/affaafeffaffffffbffbfbfffffffff7f7ffffffaffffa",
  "ffffffaffbg20/7fff6fffff6g19/bg17/bff37g280/bbfffbbbbg18/efeffbffffffbffbbbg10/efffeff",
  "feg11/effbbg12/7g29/7g17/7g11/7g54/6ffffefff7g11/7f7g14/eg12/7ffffffff6ff7g10/effeffff",
  "fffff7g10/eg12/bbaffffbfffbbffff7g11/bfffef6ffag28/7fff6ffaffffffaffbg455/bbfffffbg19/",
  "bfffffbffffbg30/bg26/3g19/bffffff7ffff7g12/bg11/bffbfbfffffffff77g19/bffbg118/27f3ffff",
  "ff6ffffffff7fbffffffff7g30/7fbffffff6ff7f7ff67g17/7g12/eg17/efffffffff7f7fffffffffeg41",
  "/6g24/7ffffffff6g17/7ff7g14/afeg21/6ff7ffffffff2f7g21/"]

/-- Packed bitset 74 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask74 : Nat := sunMask% [
  "fffff3g29/7g29/bffffff7g57/eeffbfbbg12/bfbg39/7f7ff2g21/7f7g15/7g22/bfffbffffaffffffbf",
  "fbfbfffffffff7f7ffffffbffffaffffffbffbg30/7g19/bg17/bff3g281/bffffbbbbg18/efefffffffff",
  "bffbbbg14/eg18/bbg42/7g29/7g63/7g11/7f7g14/eg21/7ff7g10/effefffffffff7g30/bg25/effffeg",
  "35/ag472/bg19/bfffffbffffbg30/bg46/bffffff7ffff7g12/bg11/bffffbg10/7g19/bg122/7f7g15/7",
  "g41/7g11/7f7fff7g48/eg11/7g76/7g29/7g14/ag23/eg11/bf7g21/"]

/-- Packed bitset 75 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask75 : Nat := sunMask% [
  "ffbg20/bg20/bg20/bg44/bg14/effffffffbffbg12/bfbg39/affffeg35/ag26/bffag12/bffbfbg18/bf",
  "fffeg363/bbfffbbbbg18/efeffbffffffbffbbbg30/eg169/eg38/eg20/eg14/bffffbg25/efeffbg501/",
  "bffffffbg19/bfffffbffffbg30/bg26/bg44/bg11/bffbfbg414/afeg33/ag23/"]

/-- Packed bitset 76 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask76 : Nat := sunMask% [
  "ffbg20/bg41/bg18/bg25/bfbg12/afffffeffbffbg12/bg41/affffag35/ag26/bg15/bffbfbg18/bffff",
  "ag363/bbfffbbbbg18/efeffbffffffbffbbbg14/efffeg11/eg169/eg21/eg13/effeg20/eg14/bffffbg",
  "21/bfffefeffbg32/effbg465/bffffffbg19/bfffffbffffbg30/bg71/bg11/bffffbg222/eg191/ag23/",
  "eg11/ag23/"]

/-- Packed bitset 77 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask77 : Nat := sunMask% [
  "g125/efffffeffbffbg12/bfbg39/effffag30/effffag26/afffbffffbffffffbffbfbg18/affffafffff",
  "faffbg50/bg302/bffffbbbbg18/efefffffffffbffbbbg30/effbbg127/effffeg32/eg38/eg33/bbbfff",
  "fbfffbg23/eg38/bfffffffffbg455/bbfffffbg19/bfffffbffffbg30/bg46/bg24/bg11/bffffbg30/bg",
  "347/eg35/ag35/ag23/"]

/-- Packed bitset 78 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask78 : Nat := sunMask% [
  "3ffff3g17/bffffffbffff3g12/effff6g11/7afffff7g11/3ffff23g17/ba3fa3ffffff6aff22ffffeefb",
  "bfbb3bff73ffffff3f7f3g19/2affaffffffffe7fffba7f22ff3g17/e7f7g11/2fefffaffb3fbg13/eb3ff",
  "fefffefffffffffbfbfffffffff3f7fee7fffefffafffffffffbfaffffff7f2fefffffff6bff6ffbff6fff",
  "bbfffffbffffffff3ffbeg13/3ff3ff2b376f6bff6fffefffbbefefff33ffbff3g243/bffaefbb3bbbg11/",
  "7f777fee6fe6ffffff3bf33bffffffeffbeffe67ff3a7f6fffffffeff766g18/eeffe6ffffeeffffff7ff7",
  "f7ffffff7ef7eg13/7ff7f7ffffff6ff7fffef7ffffffff7ff7ffeff7f7fffffffef7ffffffff7ffff6fef",
  "ffefffffffff7ffffffff7f77ffee6fffffffff7ffff7ffffff6ff7ffff77fffe6ffefffffffff7f6fffff",
  "fffefe7ffffffefffaaffffag21/3f3fefeff6g12/6f6ff7g12/3f6ff2ff7fffffffafffffff3a2fb3ffff",
  "ff6aff72fbff3bfbffbbg12/3eaf2ffeffe6ffffff3fffbf2a2f27ffff7ffeg11/b3fffefff66g114/3bff",
  "afffffff6bff2bffffefffffbb3bg10/bg17/bbfffb7fff6febffefffffff7fff2b3fffffabffabffffff7",
  "e77ffffffff7ffff7fefffefffffffff7ffffffff7f77fffeeffeffffff7ffff7fee7f7fff7fffffffffee",
  "fff7ff7fffffff6g19/bfbbffbffbfffffffbbfbfbffffffbfbbbg19/bfbg15/bfffbfffffffbbfbbbffff",
  "ff3bg11/bfffbfbff3ffbfffb3ffff7ffffff3g17/bbffbb3bfff7fbff77fffffffbffbffbfffffbfff3g1",
  "17/7e7g16/7ffff7fffff77g15/7fe6fffffffff7ffff777ffff777fee7ffff7f66g19/e6fe7g13/effeef",
  "ff7fffff77g11/7ffe6ff6g10/7g21/ef6efff7fffff7f7g18/eefff7fbfffffff7ffbbf3f3fffffffe77f",
  "feeg13/3ffaabfffeffbffffffffbb6fffbbbg15/"]

/-- Packed bitset 79 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask79 : Nat := sunMask% [
  "3ffff3g24/bffffbg12/effff6g11/7ag17/3fffff3g17/bfbffbg17/eg18/bg23/beg11/efffffffffag2",
  "0/e7f7g13/efffffff7g15/efffffeg13/bfbfffffffff7f7ffe7g28/afeg14/bg25/bg14/bffbffabffef",
  "ffffefffefffbbefefffbbg257/7ffbg11/7ff7ffffefffffffff7g14/bffffe7ff3fff6g10/76g40/7f7f",
  "ffffffff7g14/7ff7f7fffffffff7fffff7ffffffff7ff7fffff7g27/efffeg18/7g22/7fffffffff7ffff",
  "f7fffefffefffffffff7g56/effffeg12/6g17/3ffffag18/3aeg16/bff7g19/3efffffeffeg13/2aaf6ff",
  "fff7ffeg11/bbg123/3g41/bg17/bffffb7g17/7ffffb3fffffbg12/eg17/efffeg18/7ffffffeefffffff",
  "ff7ffff7feeff7g13/eefff7g47/bbfbfbffffffbffbg20/bfbg15/bg23/3g21/7fffffffbffff7g24/bff",
  "ffbg11/7g141/7e7g16/7g29/eg10/7fffff77ffff777fff7ffffffeeg19/eefeg14/effeffff7fffff77g",
  "29/7g21/ef6ffff7fffff7g35/7ffbbf7g11/7g17/7fffbbg22/bbg15/"]

/-- Packed bitset 80 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask80 : Nat := sunMask% [
  "fffff3g59/7g18/bg25/3fefffffff6ffffag24/bg37/7fffbf7f72g35/ag26/bg18/bfbg11/7fff7g28/2",
  "g60/3g16/efffffefeg283/efefffffffffbffbfbg14/efffffffefffffffeg46/7g24/7ffff7g75/7g16/",
  "6fffffffff7g11/6g13/effefffffffff7g10/eg41/bfffefeffeg32/6ffag344/77ffffffff7g37/effff",
  "fffff7ffff7g20/eg36/bg26/bg41/bg58/7ffffffbg17/bffffbg10/7g142/7eg22/7g35/7g12/7ffff7f",
  "fffffeeg20/6feg22/7fffff77g15/6ff7g10/7g21/ef6g10/7g35/7fffff7g14/eg23/eg11/bf7g21/"]

/-- Packed bitset 81 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask81 : Nat := sunMask% [
  "fffff3g29/bg12/eg16/7eg17/3g25/bg27/bfff73ffffffbg45/7g21/e7f7g11/2g26/bg18/bfbfffffff",
  "ff3f7fff7g28/afefffffff6bg46/3ff3ffeff76f6fff6fffefffbbefefffffffbff3g274/efeg22/befff",
  "efffffffeg11/eg24/7g15/7f7g24/7ff7f7g15/7g17/7f7fffffffff7ffffffff7ffff6g15/7ffffffff7",
  "g29/6ff7g13/efffffffff7f6g50/bfffefeff6g14/eff7g12/3feff2g20/eff7ffffff6ffff6g42/3ffff",
  "fefefeg157/6ffffbg24/bg17/bffffbffffffeg11/7ffffbffffffbffffbfffffffff7ffffffff7ffff7g",
  "24/7fffffffefffffffff7ffff7fff7f7fff7g10/eg14/7g19/bfbg14/bbfbfbffffffbfbg39/bg11/bbfb",
  "fbfffffffbg11/bg16/bffff7ffffff3g17/bbfffbfffff7g13/bg11/bfff3g117/7e7g21/7fffff7g29/7",
  "fffff77ffff777fff7ffffff66g20/efeg22/7fffff77g15/eff6g10/7g21/ef6efffffffff7g35/7ffbff",
  "3g29/3ffffffffeg35/"]

/-- Packed bitset 82 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask82 : Nat := sunMask% [
  "fffff3g29/7g29/7g18/3g25/bfbg18/effbffbg12/bg45/bag20/e7f7g38/bffffffffefffffffffbfbff",
  "fffffff7f7fff7fffffffag20/ag19/7g19/bffbg14/3ff3g12/6fffefffffefeg258/effbbfbg18/efeff",
  "eg26/efffffffeg54/7g24/7ffff7g117/7g10/effefffffffff7g30/bg25/effffeg30/7ffffag365/eg2",
  "6/efffffffff7ffff7g20/eg43/bg19/bffbg38/bg45/3fffffff7ffff7g24/bffffbg10/77g141/7e7g16",
  "/7g40/7g11/777fff7ffffffeg23/eg17/eg10/77g18/7g10/7g21/ef6g52/7g74/"]

/-- Packed bitset 83 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask83 : Nat := sunMask% [
  "fffffbg12/7fff7fffffbfffff76g30/efffafffff7fffffee7fff6fffbffbffff6g29/eeffbfbg13/bfbg",
  "25/bfffffefffffefffffeag21/7f7g12/eff7ffbfbbg16/affag15/3fbfffffffff7f7ffefffbffffabff",
  "ffbbffbg13/7g16/7g19/bffffeg12/bff77f3fff67ffff67g10/67ffbff7g231/bfbg15/bffbfbbbbg12/",
  "bfbbfbg12/bffbbbefffefeg11/bg14/bbg42/7ffffffbg29/7g11/bffffb3ffff3g30/6ff7g13/6g36/7f",
  "f7g13/efffffffff7g30/3ffffbg17/bfbg18/6fff7g11/7f3fff7a3ffbfbfffbbg460/bbfffbfbg13/bff",
  "bg38/bg41/7fff3bffffff7ffff7g24/bfff7bg10/77g12/bffff3bg122/7f7g12/7ff7g41/7ff7ffff7ff",
  "f7f7g21/7g29/7abfffffffff767ffffffffaffbg16/bg23/6bffb7f7g15/7g17/3ffffffff7ff7g32/aff",
  "fff6ff7g14/3ff3g14/"]

/-- Packed bitset 84 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask84 : Nat := sunMask% [
  "g35/7g95/eg87/7f7g41/eg27/7f7g77/eg342/eg76/7g54/7ffff7g47/eg39/7g23/7g98/7g592/7g41/7",
  "g17/7g123/7f7g60/7ffffffff7f7g63/7g77/7g29/7g32/eg26/7g14/"]

/-- Packed bitset 85 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask85 : Nat := sunMask% [
  "fffffbg29/7g56/bffbg35/effbg15/bfbg44/ag21/7f7g15/7g22/affag15/bfbfffffffff7f7ffffffbf",
  "fffafffffbbffbg13/7g16/7g19/bffffeg12/bff77g11/67g17/7g249/bffffbbbbg30/bffbbbg33/bbg4",
  "2/7g93/7g13/7g36/7ff7g13/efffffffff7g30/3g66/afffffbfffbg461/bbg19/bffbg38/bg46/bfffff",
  "f7ffff7g24/bffffbg10/77g17/3bg122/7f7g15/7g41/7g11/7f7g21/7g31/bg40/bg24/bg21/7g26/7ff",
  "7g38/6ff7g17/3g14/"]

/-- Packed bitset 86 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask86 : Nat := sunMask% [
  "fffffbg29/7g30/eg17/7fffffffbffbg35/eg18/bg46/ag21/7f7g15/7g53/7f7g11/abffffbg54/bg23/",
  "bg278/bffffbbfbg69/bg43/7g54/7g38/7g53/7g13/efffffffff7g92/7ffffafffffbg465/bg20/bffbg",
  "85/bg11/7g41/7g12/bffff3bg122/7f7g15/7g53/7f7g53/bg65/bffbg18/7g17/3g11/7g32/ag23/bff3",
  "g14/"]

/-- Packed bitset 87 in the quad geo1r04pos x certificate. -/
noncomputable def certificateQuadGeo1R04PosXMask87 : Nat := sunMask% [
  "g35/7g183/7f7g15/7g25/eg27/7f7g11/eg65/eg342/eg76/7g93/7g13/6g39/7g23/7g97/eg588/7ffff",
  "7g41/7g17/7g123/7f7g15/7g49/7fff7f7g21/7g43/7g75/7g17/7ffffffff7ff7g32/eg26/7g14/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R04PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R04PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R04PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R04PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R04PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R04PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R04PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R04PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R04PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R04PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R04PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R04PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R04PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R04PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R04PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R04PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R04PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R04PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R04PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R04PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R04PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R04PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R04PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo1R04PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo1R04PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo1R04PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo1R04PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo1R04PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo1R04PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo1R04PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo1R04PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo1R04PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo1R04PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo1R04PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo1R04PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo1R04PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo1R04PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo1R04PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo1R04PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo1R04PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo1R04PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo1R04PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo1R04PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo1R04PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo1R04PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo1R04PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo1R04PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo1R04PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo1R04PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo1R04PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo1R04PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo1R04PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo1R04PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo1R04PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo1R04PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo1R04PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo1R04PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo1R04PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo1R04PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo1R04PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo1R04PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo1R04PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo1R04PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo1R04PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo1R04PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo1R04PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo1R04PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo1R04PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo1R04PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo1R04PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo1R04PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo1R04PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo1R04PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo1R04PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo1R04PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo1R04PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo1R04PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo1R04PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo1R04PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo1R04PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo1R04PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo1R04PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo1R04PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo1R04PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo1R04PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo1R04PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo1R04PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo1R04PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [19396, 33672, 13544, 13609, 17192, 18686, 118837, 81616, 5599, 31459, 55416, 50334, 180210,
    110163, 65897, 153185, 59555, 61105, 213, 31254, 17306, 134839, 187366, 33820, 31267, 29770,
    134245, 240, 136070, 55794, 14226, 25889, 19923, 34752, 5963, 80528, 49696, 59843, 81639,
    134289, 39020, 59642, 130898, 62403, 55976, 131070, 154951, 92350, 25253, 136094, 46407,
    110475, 25863, 6772, 175511, 185978, 61127, 17496, 136983, 80275, 97553, 14149, 79173, 144193,
    17609, 62962, 6924, 67015, 62693, 87279, 113784, 6182, 39340, 6943, 56170, 90522, 39618,
    72382, 171062, 62892, 164675, 465, 111496, 175539, 23978, 111508, 60498, 51112, 19867, 14210,
    149287, 168448, 153218, 49318, 52515, 72323, 1099, 67768, 46652, 25961, 49278, 1595, 60901,
    2404, 87414, 8325, 40975, 79322, 52623, 31368, 128383, 50481, 104774, 40615, 2511, 77936,
    149868, 59899, 54393, 57309, 135293, 140735, 72479, 72488, 166724, 40670, 103796, 148664,
    76670, 191927, 92593, 177255, 128259, 1711, 131200, 51202, 192180, 32850, 147991, 92395,
    175754, 125069, 32893, 119643, 51619, 167963, 63187, 59751, 15127, 49832, 98184, 171980,
    72808, 40293, 40329, 35894, 77959, 41071, 115747, 140285, 109020, 71612, 186690, 20301, 87536,
    47081, 41130, 35445, 41136, 69226, 20039, 97846, 159571, 191980, 110520, 73913, 86268, 85203,
    171525, 55088, 14991, 95498, 148362, 22059, 135772, 136154, 29986, 169035, 32959, 15674,
    145631, 20259, 168532, 159592, 22972, 15791, 73294, 26701, 68001, 135706, 73743, 145926,
    155787, 36078, 20822, 66425, 66444, 41237, 119925, 119945, 85787, 105934, 186451, 101626,
    71026, 131529, 119231, 82458, 101911, 155846, 101924, 166155, 166670, 153330, 70898, 36235,
    111879, 110786, 181015, 162315, 47136, 32248, 51536, 71059, 93045, 101686, 63255, 143669,
    40048, 68741, 56575, 46811, 101514, 103836, 118854, 30177, 26460, 122226, 63373, 69133, 67463,
    47442, 91759, 63479, 150613, 59804, 66399, 1998, 183479, 31097, 73344, 36511, 155806, 42139,
    173552, 148759, 141180, 2170, 18226, 142018, 41921, 127825, 154409, 3214, 131287, 87618,
    131545, 102354, 166136, 121395, 47969, 27262, 56916, 59831, 103433, 41534, 47128, 82476,
    85257, 79574, 98945, 36292, 27338, 90827, 9470, 155488, 92650, 128123, 59973, 60723, 9103,
    51370, 9206, 53519, 54256, 64032, 115879, 158219, 135590, 25356, 157566, 69349, 50524, 35654,
    42297, 208298, 203898, 71644, 204855, 215468, 198053, 120165, 145497, 126261, 199098, 186199,
    183536, 128199, 42476, 215954, 19193, 151199, 136235, 3666, 116354, 64778, 93477, 214481,
    184780, 123271, 43231, 119322, 169464, 123285, 205606, 202069, 196027, 174504, 172342, 171292,
    123320, 142406, 153435, 186794, 95008, 190799, 191488, 146581, 43385, 106909, 116660, 36768,
    43468, 36895, 209294, 177607, 215978, 182152, 158287, 203199, 185180, 191039, 74155, 192639,
    116772, 33461, 179651, 158995, 83430, 186296, 10900, 74278, 138421, 210682, 110961, 10989,
    132921, 213554, 185256, 190123, 197441, 187196, 128893, 91474, 169793, 94002, 94022, 210005,
    133008, 168661, 83660, 209319, 100061, 156504, 91289, 215984, 179911, 80928, 53935, 207897,
    109739, 37142, 144332, 190983, 196112, 21310, 58414, 189551, 107376, 62300, 167334, 196988,
    156608, 37399, 83794, 160532, 196170, 123661, 186980, 44423, 149209, 92099, 170883, 75192,
    48737, 167407, 161647, 177808, 212731, 37862, 33495, 178976, 184244, 161439, 191245, 123776,
    5200, 48821, 107664, 44732]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [133456, 162127, 133499, 216008, 96523, 187060, 164224, 172940, 18530, 172974, 173020, 44880,
    216031, 195480, 159260, 211512, 113165, 30562, 160753, 140902, 113216, 29143, 216034, 113286,
    85442, 75890, 113314, 144317, 216049, 216076, 216092, 59059, 70194, 216096, 170362, 50214,
    70249, 127863, 120587, 138941, 216118, 216129, 193183, 45255, 121121, 121608, 210400, 84550,
    154240, 25041, 45355, 45401, 108331, 179224, 52384, 216146, 164485, 65525, 216168, 134026,
    185898, 124084, 215122, 216188, 134046, 30679, 110099, 84830, 139150, 141493, 67199, 214241,
    201183, 101026, 153541, 208692, 199666, 200501, 216203, 192085, 79083, 70693]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [13530, 39, 31497, 19361, 17083, 17149, 141061, 13555, 124, 153583, 154596, 76454, 121749,
    110609, 13913, 153156, 33807, 103370, 134171, 136949, 134158, 46080, 50835, 82, 101328, 25511,
    24162, 25199, 17278, 46385, 59544, 46156, 80676, 147812, 183057, 33716, 86117, 71989, 61297,
    34579, 140085, 22626, 39286, 19980, 39454, 80648, 38893, 80163, 144832, 39712, 130999, 728,
    34507, 38921, 25881, 6175, 168981, 17644, 144730, 92079, 39592, 150173, 21584, 30721, 130799,
    5988, 61143, 54561, 95643, 183312, 54371, 51129, 130839, 31684, 5828, 67785, 39000, 25226,
    150300, 53148, 61315, 25204, 47682, 24381, 60549, 54669, 154480, 110628, 40569, 32756, 35924,
    15740, 130600, 92716, 149915, 134532, 53634, 55788, 71924, 62039, 6078, 67596, 38964, 60484,
    108886, 124715, 141793, 149967, 47255, 79225, 96130, 1424, 102076, 162921, 121777, 177283,
    150352, 26593, 35762, 26225, 114749, 15709, 59958, 159500, 66293, 70973, 8420, 77340, 78211,
    118775, 30202, 42148, 26793, 140428, 134525, 2274, 144209, 23132, 68170, 150181, 55442, 34726,
    17543, 174828, 20093, 92473, 61194, 39874, 94829, 135672, 135218, 30142, 71719, 39965, 29959,
    40584, 56257, 50581, 102117, 35825, 67869, 134760, 121648, 27026, 15189, 161858, 111968,
    122697, 18162, 146084, 30268, 35614, 92730, 47524, 131475, 31123, 92252, 115894, 95697, 41398,
    40856, 77468, 112112, 154627, 189569, 18339, 35642, 87773, 186172, 2994, 8963, 69452, 159688,
    207652, 158565, 109464, 198907, 183895, 173645, 201460, 203979, 67373, 142388, 212944, 155018,
    109569, 128764, 90291, 207071, 60319, 100006, 74833, 37232, 197462, 167327, 167357, 37415,
    164047, 199385, 44694, 75725, 30578, 115170, 23872, 208950, 65114, 38282, 192943, 32432]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [140030, 38717, 60417, 17100, 52479, 78259, 5694, 76481, 76417, 18724, 97348, 59589, 19614,
    167700, 121217, 70913, 134404, 31522, 33271, 34736, 14497, 90530, 191056, 47336, 111797,
    99135, 130741, 46468, 56045, 29922, 136004, 119522, 135047, 141710, 115585, 92797, 122862,
    118865, 77038, 203768, 42023, 87053, 48069, 88371, 116570, 198707, 201575, 195785]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [52479, 60417, 17100, 21561, 78259, 76481, 17727, 104, 32604, 33406, 61001, 18724, 71390,
    150212, 121217, 55634, 38825, 167700, 22742, 91582, 34176, 130741, 31522, 33293, 34737,
    136004, 14501, 62808, 61087, 191056, 97971, 27484, 150055, 70772, 29922, 137020, 55811,
    127797, 103399, 118865, 64000, 2083, 126153, 3262, 42023, 87053, 109405, 88371, 145530,
    116570, 198707, 93561, 88641, 80927, 216210, 195785, 212910]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [52479, 60417, 21561, 78259, 76481, 17727, 104, 32600, 97348, 33742, 59589, 19614, 18724, 71390,
    38825, 70913, 33293, 134404, 62808, 60453, 150277, 121217, 187377, 91582, 33271, 46468, 55471,
    34736, 14497, 119522, 22742, 135047, 25279, 80293, 47336, 101531, 130929, 17399, 150055,
    56045, 136005, 90530, 97532, 47727, 178186, 127797, 104754, 114830, 111797, 27484, 104819,
    126153, 140847, 87053, 87885, 203101, 88371, 145530, 198707, 55263, 179589, 201575, 88641,
    58986, 212910]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [54010, 17117, 17100, 76480, 32604, 76417, 59589, 97348, 19614, 61001, 167700, 148342, 183421,
    61087, 141710, 17351, 31522, 46453, 34737, 136004, 14501, 55811, 140266, 891, 29922, 136562,
    6867, 61888, 115585, 92797, 189678, 118865, 99135, 155867, 151170, 199151, 116570, 85996,
    93561, 216239, 10784, 139507, 216210, 74814, 38432]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [50301, 60417, 5511, 55406, 17100, 17149, 124, 81775, 29700, 153583, 153183, 46156, 164, 23716,
    62767, 33931, 33406, 38825, 136949, 134158, 21603, 33914, 71985, 50835, 46287, 72188, 17727,
    25204, 29922, 130943, 54356, 39712, 46449, 50370, 34737, 14501, 6588, 127915, 54104, 95486,
    71390, 135078, 206495, 90764, 31684, 38964, 137020, 167700, 81223, 68609, 183056, 81497,
    194039, 46519, 33858, 130799, 33293, 23584, 62794, 61087, 191056, 157447, 62039, 17399, 33528,
    54561, 55811, 22626, 53200, 130130, 68628, 19672, 96710, 145755, 21659, 25633, 450, 54665,
    24273, 150212, 158148, 97971, 150093, 6048, 67596, 891, 62898, 76889, 6280, 168981, 130999,
    150203, 120850, 34176, 26553, 177266, 164736, 121830, 61553, 130839, 70772, 130549, 31358,
    183326, 141516, 124715, 54824, 161512, 102076, 2456, 150352, 14747, 103399, 26635, 137459,
    200942, 112191, 174654, 118775, 36458, 92879, 18247, 57413, 3015, 55442, 60484, 6087, 105258,
    135752, 128327, 29959, 114830, 121840, 15101, 115675, 35920, 130600, 80013, 78392, 15261,
    131705, 110853, 154694, 9288, 22894, 2218, 26519, 137381, 97809, 63740, 69387, 47648, 134525,
    112112, 148996, 70863, 39874, 1375, 47255, 66007, 127797, 119618, 92826, 47357, 131665,
    131695, 77087, 35438, 135722, 77387, 66375, 30202, 66249, 42148, 32786, 36563, 71752, 8665,
    92730, 98789, 69035, 68589, 24741, 64315, 90229, 102501, 137395, 35642, 137577, 175981,
    186172, 27359, 35694, 109405, 207652, 116090, 203523, 216244, 181857, 128518, 202500, 120192,
    169254, 142280, 116321, 93410, 18406, 70035, 88371, 145530, 203979, 198733, 155018, 139463,
    109569, 93752, 146753, 4437, 185237, 74383, 190150, 201599, 146903, 11279, 74585, 216210,
    156488, 11400, 172679, 197462, 37454, 83831, 216270, 188475, 216277, 117474, 133638, 113197,
    176582, 16765, 152464, 156920, 196303, 38282, 207573, 201272, 199919, 183683, 29337, 200703,
    16933, 180954, 175494, 32417, 188092, 216291, 13502, 38678]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [39, 31497, 17083, 21561, 76454, 121217, 38757, 153156, 33807, 38780, 101328, 141061, 134783,
    59544, 13555, 153731, 144087, 67785, 110609, 33716, 51129, 49288, 24162, 103370, 61315, 52892,
    5828, 162173, 165799, 6175, 96755, 111542, 30721, 139287, 31522, 92359, 34726, 67674, 61143,
    39286, 53148, 54206, 13913, 61001, 24203, 22742, 144730, 39965, 162921, 72717, 26593, 134760,
    159500, 27484, 134229, 71924, 34427, 6078, 38893, 17543, 34084, 72250, 96130, 104754, 67869,
    26673, 114749, 59958, 111968, 78424, 8006, 3065, 2540, 69180, 30268, 115894, 42023, 154627,
    134532, 103448, 21002, 8220, 68170, 216306, 166903, 74814, 48624, 58376, 156645, 164047,
    37954, 208950, 200442]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [39, 5529, 17172, 17083, 38780, 38757, 21561, 134783, 17318, 13555, 103370, 81178, 94623, 50314,
    5709, 135015, 17453, 355, 153731, 191279, 24162, 138, 23543, 127885, 24203, 6461, 51087,
    96981, 49288, 139286, 183766, 19538, 14372, 54533, 52592, 157495, 119592, 139378, 54206,
    134229, 29826, 97645, 29866, 55838, 96755, 111542, 27484, 13844, 25582, 78118, 47682, 47707,
    56189, 61143, 6230, 135046, 72250, 144730, 158501, 109168, 191299, 90497, 32062, 31382, 32083,
    24456, 14797, 26673, 112197, 47029, 95732, 174869, 122956, 22871, 42023, 23114, 48204, 42735,
    128593, 18428, 48624, 190671, 86683, 50754, 89511, 167532, 213601, 198432, 182918, 171854]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [39, 5529, 52479, 31497, 21561, 121217, 38757, 153156, 134783, 50314, 141061, 17453, 81178,
    67785, 33716, 5709, 55788, 153731, 19538, 33271, 139287, 183766, 61315, 127885, 39286, 165799,
    6175, 51087, 24162, 134196, 34726, 23932, 24203, 96755, 111542, 52592, 96981, 20281, 139378,
    3065, 54206, 5828, 67674, 56189, 136562, 22742, 154480, 21584, 162921, 78371, 27484, 115894,
    78491, 103370, 13844, 78118, 38893, 19644, 55838, 6230, 141793, 96130, 72717, 76945, 90958,
    67869, 72592, 26673, 159500, 78428, 8006, 27107, 143724, 36245, 154627, 68170, 193455, 161257,
    48204, 186574, 216306, 42735, 215313, 48624, 58376, 216327, 176493, 86683, 208950, 111058,
    200067, 199497, 182918]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [31497, 17083, 78099, 32604, 5792, 13555, 53199, 17318, 59544, 71970, 17453, 50314, 25521,
    94623, 138, 5709, 25552, 72104, 80163, 153731, 34445, 817, 5828, 103289, 127885, 6451, 51087,
    25549, 6230, 39286, 165799, 191279, 108886, 594, 71924, 29866, 96755, 111542, 1424, 85113,
    26593, 49288, 139287, 13913, 61001, 134229, 136004, 23812, 54533, 34084, 144730, 32062, 15154,
    111968, 147965, 8006, 40767, 109321, 200823, 47996, 134532, 31522, 63098, 47682, 47699, 17543,
    66087, 72250, 78856, 14385, 7017, 1453, 8276, 201386, 176694, 98669, 31382, 18987, 114749,
    15189, 112197, 47029, 78211, 63923, 95732, 122956, 105722, 30268, 99080, 22871, 49913, 41975,
    128165, 103350, 174058, 155077, 36245, 137414, 103448, 77489, 68170, 142099, 190552, 42735,
    151377, 213531, 174192, 126519, 202592, 83710, 58376, 37194, 156645, 164047, 197554, 95173,
    84234, 167532, 111058, 85483, 157337, 68473, 211614]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [39, 52479, 5529, 60417, 55406, 31497, 13555, 81775, 124, 154596, 121749, 130741, 153156,
    153583, 141061, 76481, 103370, 21561, 136955, 134158, 38825, 139287, 33406, 5709, 18724,
    54206, 101328, 50835, 121217, 33837, 33918, 19538, 25507, 17727, 59544, 39566, 134783, 24162,
    33716, 134196, 38893, 34507, 6175, 124988, 33982, 60453, 61143, 119520, 167700, 24256, 39712,
    38757, 46156, 187377, 62808, 21659, 153731, 150093, 150055, 38913, 67674, 53200, 34176, 5828,
    23584, 23932, 54561, 162173, 168981, 127913, 39656, 728, 111542, 67785, 67596, 137020, 25633,
    150212, 22742, 76653, 55788, 62039, 17399, 148996, 14501, 450, 39286, 91582, 130999, 162231,
    21584, 61315, 5988, 34726, 120850, 33417, 47266, 49774, 177283, 53148, 118775, 27484, 149915,
    36563, 68170, 130929, 33293, 17543, 154480, 150300, 124715, 54824, 178186, 97971, 162921,
    150352, 72717, 40569, 40584, 136130, 121830, 90958, 114830, 103399, 35172, 134760, 121648,
    181710, 66062, 102197, 188273, 35924, 36371, 92716, 15261, 159500, 125994, 36458, 3065, 57104,
    15804, 68060, 87583, 126153, 2218, 134525, 140847, 51524, 86117, 101531, 46442, 54647, 60549,
    87280, 39874, 141793, 1375, 47255, 66007, 127797, 96130, 104754, 50581, 35762, 7452, 167718,
    15101, 27026, 26673, 35876, 153901, 183132, 213384, 130600, 80013, 111797, 66293, 70969,
    90144, 78424, 77340, 110853, 41758, 77360, 77387, 27425, 24639, 9199, 18188, 15820, 134450,
    55572, 32786, 18209, 35614, 101847, 87669, 104819, 188297, 140428, 115894, 121361, 3262,
    40856, 69387, 154627, 8220, 87885, 159688, 207652, 60635, 183005, 64542, 69692, 186574,
    145182, 216344, 216306, 57715, 18406, 3731, 88371, 201460, 166903, 132504, 198733, 93561,
    109569, 43509, 201575, 144776, 88641, 88769, 80927, 197462, 216327, 165289, 188475, 176493,
    166052, 204043, 89436, 37954, 208950, 65114, 184320, 141020, 201274, 210384, 100818, 199497,
    193122, 117757, 32432, 188092]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [13530, 33663, 19361, 13913, 71989, 33807, 144832, 19980, 97348, 46344, 95643, 51129, 46468,
    31724, 56045, 147812, 25279, 56105, 174805, 30202, 53357, 26793, 73059, 134171, 33742, 130799,
    33271, 13942, 55442, 134404, 55471, 62898, 60484, 150277, 135047, 14402, 97532, 39592, 94829,
    121777, 164840, 15189, 146084, 30268, 112112, 87053, 35642, 186172, 193469, 10719, 164047,
    58986, 59034, 192943]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [29700, 13913, 155345, 21603, 23716, 144168, 19484, 50314, 33742, 62767, 78150, 13844, 164,
    51085, 72188, 81178, 964, 62898, 183467, 33931, 78118, 31086, 55471, 5911, 136005, 150277,
    25279, 145810, 150350, 30202, 131508, 92252, 81822, 33271, 6048, 55442, 77168, 47707, 70772,
    891, 60484, 56189, 34676, 136562, 76889, 97532, 7044, 72592, 63075, 20281, 163120, 112241,
    143724, 135183, 8665, 92730, 98789, 69296, 36245, 109405, 116321, 166230, 74383, 164047,
    48899, 200067, 216356]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [13530, 33663, 155345, 33807, 65905, 140697, 81178, 51085, 54252, 78150, 131029, 51129, 46080,
    154934, 964, 17319, 6048, 46468, 5911, 147812, 25279, 183467, 53357, 73059, 78118, 33271,
    77168, 31724, 134406, 55471, 47707, 56045, 56189, 34676, 150277, 56105, 94829, 87383, 72691,
    145810, 128421, 140771, 68034, 8665, 87053, 134532, 186172, 109405, 82747, 10719, 37741,
    164047, 37811, 113172, 58986, 152703]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [17083, 19361, 17149, 155345, 13913, 104, 144087, 21603, 33807, 19484, 71989, 80676, 144832,
    72188, 19980, 144730, 51129, 164, 33931, 46468, 147812, 191056, 51759, 30202, 131475, 18247,
    46399, 130839, 130799, 55442, 70772, 891, 60484, 76889, 94829, 121777, 15189, 2540, 121333,
    93058, 146084, 30268, 92730, 92252, 95697, 69296, 47648, 112112, 134532, 35642, 186172,
    109405, 10719, 166230, 90291, 10858, 164047, 44694, 75725]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 17117, 17083, 31497, 17100, 13555, 17149, 164, 104, 153583, 76480, 17278, 154596, 21611,
    46156, 46059, 61001, 33918, 29700, 55634, 46080, 17318, 136949, 32604, 46287, 134158, 13913,
    72188, 25511, 30721, 139287, 50835, 59544, 17351, 134229, 71989, 136004, 6451, 14501, 47682,
    891, 39000, 80163, 150173, 92359, 31684, 38964, 167700, 140085, 61087, 39286, 31522, 46453,
    34737, 95643, 111542, 141708, 62039, 130799, 17543, 29922, 6867, 162173, 53200, 141687, 39712,
    144730, 6946, 191056, 150300, 5828, 34579, 24381, 62794, 34084, 55811, 130130, 144923, 119497,
    594, 778, 33716, 71924, 130839, 38921, 70772, 22626, 120821, 144832, 168981, 54371, 39596,
    126953, 111943, 6078, 60484, 54561, 108886, 72250, 80648, 87188, 7182, 110628, 115585, 148683,
    110652, 159405, 114749, 168388, 51759, 52574, 68170, 61297, 55442, 34726, 124715, 111645,
    30142, 47255, 26171, 18961, 1453, 102076, 2456, 1526, 26225, 124682, 118865, 121648, 66135,
    27026, 161858, 47029, 78211, 122697, 8006, 109267, 35438, 121333, 92879, 99080, 131475,
    109321, 115895, 41398, 69387, 134532, 18339, 93039, 103823, 183312, 70863, 105258, 39936,
    92797, 155461, 135254, 131180, 49780, 47746, 92377, 102082, 1752, 176694, 40584, 92824,
    196648, 155055, 137284, 32756, 137173, 114830, 175460, 32062, 70871, 15189, 15709, 15740,
    111968, 141244, 63898, 131705, 63923, 77073, 49604, 93058, 95789, 165391, 126001, 30202,
    149915, 26793, 41266, 2083, 30268, 2818, 92730, 42023, 112112, 154627, 103448, 21002, 47665,
    186172, 8220, 109405, 159688, 207652, 42425, 153979, 194366, 9854, 190552, 132054, 178606,
    142280, 109464, 183895, 93410, 173645, 28038, 116570, 85996, 93561, 36697, 109569, 213897,
    48426, 213924, 78557, 139507, 178846, 4437, 93943, 216210, 60319, 74814, 74833, 58376, 183077,
    74949, 129023, 37415, 156645, 37463, 95134, 121090, 149035, 177788, 144887, 167423, 164047,
    138726, 194846, 102975, 195785, 95173, 175997, 30578, 216374, 160783, 152438, 16765, 196303,
    38282, 120604, 182815, 216384, 195033, 190477]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [54010, 153141, 38717, 134171, 121749, 110158, 19361, 25199, 59589, 18730, 71970, 22724, 118991,
    141061, 147812, 101328, 183761, 67785, 82, 127888, 137027, 86117, 80676, 25204, 67596, 68609,
    183421, 140266, 92716, 159500, 61859, 144087, 46385, 183057, 130999, 61330, 39965, 105473,
    70973, 77340, 2540, 174848, 105722, 63672, 140428, 141283, 134525, 2274, 110956, 203979,
    67373, 212944, 128764, 216239, 85492, 179214]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [5511, 38717, 50301, 18730, 59589, 78099, 38825, 124, 183761, 71970, 54356, 138, 33406, 101328,
    118991, 33931, 95486, 81223, 135956, 50370, 29866, 71390, 23812, 78856, 51087, 86117, 72104,
    67596, 59615, 34445, 50391, 19672, 96710, 59704, 128327, 7222, 161805, 29959, 56257, 98066,
    215537, 26635, 22356, 112197, 154694, 105722, 47648, 42735, 204207, 18407, 88598, 93752,
    146753, 83714, 33112, 133638, 84232, 152464, 85492]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [5511, 19361, 50301, 55406, 60417, 76454, 38825, 33406, 25199, 71970, 101328, 124, 33931,
    141061, 25204, 67785, 95486, 103370, 80676, 46385, 130943, 67596, 71390, 183056, 144087,
    34427, 68609, 150212, 40420, 29959, 53148, 26635, 159500, 118775, 2540, 134525, 61315, 61143,
    25633, 130999, 96710, 135246, 128327, 177283, 150352, 56257, 32047, 103399, 150525, 59958,
    154694, 141283, 47648, 2274, 145530, 203979, 67373, 28089, 212944, 128764, 123444, 83831,
    32432]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [54010, 153141, 5511, 38717, 134171, 50301, 76509, 59589, 33406, 18730, 71970, 118991, 101328,
    95486, 22724, 46129, 155379, 183761, 23812, 108901, 150101, 138, 59615, 14528, 183421, 137027,
    108851, 95577, 86117, 46385, 34445, 67596, 22640, 19672, 61330, 22356, 115241, 70973, 176114,
    105722, 72963, 99127, 141283, 118116, 99337, 180399, 204207, 67373, 212944, 216402, 88598,
    216239, 213082, 83714, 85492, 179214, 171845]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [41, 17172, 13553, 13611, 24162, 81774, 5599, 97283, 110609, 49288, 54188, 82, 46259, 139286,
    17436, 18730, 134217, 13844, 92138, 153183, 52493, 138, 31565, 72188, 38849, 21611, 25582,
    141652, 19538, 25511, 29785, 13824, 50833, 61105, 31728, 183766, 46584, 47707, 67674, 111474,
    55995, 17497, 101496, 135068, 6588, 29866, 97447, 55838, 127885, 191279, 87162, 33528, 13976,
    23584, 76615, 19696, 34579, 60484, 95281, 6392, 94673, 6479, 39340, 96755, 78118, 51018,
    34566, 34501, 148457, 694, 177210, 25825, 34147, 25961, 46288, 34737, 25237, 39203, 87188,
    131035, 197014, 97645, 137020, 39020, 79173, 120923, 51087, 33293, 17399, 94693, 14402, 97620,
    39370, 78865, 14945, 54372, 79225, 191946, 90497, 17817, 15101, 150372, 113952, 60880, 49524,
    53313, 162779, 155488, 40108, 7622, 130261, 137253, 1720, 97971, 125845, 56629, 32893, 194027,
    72486, 81938, 77012, 51329, 17849, 66135, 122904, 30005, 14797, 179368, 73161, 76823, 63061,
    72808, 103414, 137589, 141844, 40713, 7934, 140284, 32101, 143724, 51467, 17919, 3262, 145286,
    47195, 39905, 59713, 101565, 109168, 127805, 147876, 140737, 92377, 114075, 154676, 26553,
    201386, 129553, 32062, 135316, 63187, 191747, 63227, 40007, 41654, 111959, 86624, 41071,
    141969, 120957, 206267, 109020, 147936, 112011, 68905, 15791, 20705, 127012, 109259, 63475,
    53486, 145049, 145448, 51370, 92879, 47466, 128468, 36063, 125863, 63577, 73423, 207770,
    153840, 99089, 196826, 69022, 120979, 165451, 40798, 85892, 119231, 69035, 145075, 41584,
    137577, 137434, 2274, 55087, 59704, 40420, 158501, 66007, 97710, 29959, 103836, 141538, 15154,
    125976, 72852, 119425, 119813, 59973, 131695, 94860, 178149, 24613, 124246, 95748, 49604,
    174869, 9192, 24481, 25342, 187430, 53502, 141892, 66444, 125078, 137519, 51221, 8620, 32796,
    9242, 129825, 47508, 2100, 162190, 121361, 98789, 118116, 112120, 36280, 181015, 60124,
    134545, 96579, 86278, 168345, 82354, 118140, 3298, 105258, 125475, 69133, 131697, 139378,
    96562, 8025, 71756, 154711, 82597, 9660, 42268, 209515, 216429, 150965, 87885, 69474, 106147,
    216432, 9865, 216452, 183544, 216306, 216468, 52048, 27854, 211881, 128593, 158261, 186478,
    93374, 151219, 210603, 88192, 196469, 187649, 210986, 207979, 3753, 95594, 18428, 10361,
    203948, 146519, 85685, 182094, 184522, 165522, 151399, 62234, 106763, 153435, 171297, 112605,
    10637, 116608, 202837, 58007, 199981, 154440, 148512, 216495, 178751, 169615, 188378, 4242,
    216507, 157831, 127361, 176257, 10879, 33079, 216514, 88692, 179480, 211743, 104874, 178844,
    33618, 132840, 199826, 195272, 107084, 124836, 4523, 135487, 93943, 142735, 179973, 192730,
    4787, 112913, 4861, 151875, 185468, 74806, 48602, 53934, 74875, 91126, 121065, 44265, 163916,
    62300, 58475, 107402, 210061, 120423, 157893, 188674, 160532, 119395, 188190, 167372, 83831,
    160569, 162110, 24865, 37614, 177086, 147022, 62611, 174737, 16538, 84094, 121451, 206825,
    138753, 16575, 107715, 107740, 100352, 197965, 160737, 133448, 207079, 179034, 148891, 171393,
    147230, 162127, 157997, 5321, 79762, 133638, 86661, 94553, 136534, 138884, 170291, 104421,
    187967, 171418, 144317, 12445, 201728, 164273, 184294, 50199, 189352, 60349, 210144, 156922,
    198425, 50214, 84381, 160824, 52727, 75992, 196996, 205991, 216532, 185706, 201274, 206895,
    190418, 198432, 67149, 65287, 192897, 200478, 202920, 193980, 65460, 186354, 183705, 31013,
    29363, 78247]
private theorem eq22c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [81430, 200351, 89760, 65550, 194003, 197095, 190501, 78761, 198500, 189494, 185866, 216559,
    148317, 195111, 45597, 157249, 139887, 117796, 173488, 195372, 124458, 211631, 203697, 188077,
    70670]
private theorem eq22c450 : m22c0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [5511, 60417, 17100, 50301, 161534, 33672, 13544, 55406, 38757, 136949, 33931, 134839, 118837,
    62767, 31459, 5709, 153185, 355, 153731, 33914, 135015, 17453, 46287, 29826, 134245, 17727,
    33406, 164, 54561, 62794, 53200, 95486, 185978, 39425, 25633, 6230, 39712, 54521, 111542,
    50314, 97398, 81223, 76713, 134956, 450, 55811, 150212, 19672, 162224, 134856, 23543, 38964,
    54356, 80528, 96725, 90115, 17648, 34176, 31684, 34752, 56189, 34676, 79149, 51569, 71767,
    50370, 70772, 170719, 130999, 40445, 148362, 63255, 19059, 166441, 31382, 32083, 31764, 81962,
    180253, 94799, 47440, 110365, 66311, 6048, 891, 72323, 29949, 1375, 177240, 167922, 161512,
    96981, 164736, 119643, 14747, 9498, 119592, 26673, 7490, 153912, 41669, 7919, 179533, 105649,
    41696, 112197, 66203, 147965, 71595, 78428, 35380, 135706, 180312, 154694, 112048, 31097,
    8600, 71728, 8665, 131494, 22871, 41939, 98292, 86268, 8215, 66087, 70863, 101677, 92501,
    96774, 1634, 2377, 177255, 59899, 85113, 102076, 90958, 114830, 166724, 124513, 18987, 105367,
    29986, 68540, 201365, 137459, 35920, 110853, 95732, 77087, 26701, 67999, 105686, 165391,
    66375, 126001, 114192, 85140, 119945, 126065, 2218, 91721, 137453, 77489, 169109, 115996,
    95878, 196832, 216569, 214283, 189912, 42735, 106319, 209769, 67496, 94979, 93410, 95408,
    68253, 43296, 48410, 186807, 172398, 163668, 10943, 180174, 170867, 43840, 162528, 4770,
    104233, 115066, 189551, 114490, 149141, 215784, 189234, 16587, 75493, 75724, 182626, 113286,
    143222, 45201, 60366, 202695, 38321, 216129, 207354, 114595, 180886, 147556, 216356, 127311,
    31438, 157150, 171458, 206452, 147706, 199542]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [17083, 22417, 38735, 65879, 33774, 124, 32513, 29700, 17318, 46156, 59555, 94623, 134783,
    32491, 134736, 180220, 46449, 150048, 164675, 72104, 167700, 90574, 130943, 14501, 81178,
    59843, 51174, 55442, 5963, 23812, 6461, 72231, 6343, 53298, 40613, 142018, 62984, 62693,
    59642, 148470, 130898, 149951, 40086, 61438, 175754, 148664, 59763, 40329, 80013, 47029,
    128123, 41136, 18247, 47136, 213, 55794, 5856, 79036, 72248, 101686, 131200, 86181, 149868,
    135293, 46907, 213386, 122926, 36458, 68001, 59804, 66249, 27484, 148759, 18226, 131802,
    186451, 97848, 109405, 203505, 60216, 112584, 126519, 116730, 216591, 203199, 33461, 158995,
    104950, 109798, 196170, 113197, 89511, 171437, 38282, 45311, 196750]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [8, 153150, 31496, 38735, 22417, 49247, 267, 17704, 94623, 134736, 49334, 34054, 137006, 6461,
    90574, 5624, 54040, 49369, 6410, 165798, 72231, 46205, 81178, 6824, 150048, 155404, 22139,
    149951, 137045, 34290, 92565, 33961, 134195, 34427, 39128, 50429, 62984, 24520, 113742, 46758,
    6343, 86604, 34161, 150139, 2343, 60910, 149868, 73437, 40846, 87759, 59843, 130929, 944,
    55442, 72104, 5856, 964, 79036, 38956, 23812, 25767, 114039, 79244, 54836, 61438, 46901,
    175748, 119761, 7413, 111778, 164857, 115691, 27484, 140821, 77118, 51853, 8142, 145666,
    181407, 183876, 211055, 197872, 79605, 126519, 116730, 186088, 100072, 95115, 78659, 89511]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [45984, 22417, 65881, 17506, 141063, 17704, 49306, 79098, 56170, 134736, 103370, 180220, 34054,
    17973, 34427, 167700, 39529, 5624, 46205, 25863, 39497, 155404, 6410, 165798, 46758, 46612,
    140074, 25176, 46449, 61143, 148472, 149951, 39454, 19807, 54138, 40846, 19575, 130929, 5834,
    964, 79036, 62984, 14501, 131098, 6343, 34290, 86604, 90078, 35876, 80013, 128123, 145028,
    67074, 51853, 73437, 21981, 6824, 1134, 49369, 97533, 2343, 92772, 111918, 111935, 101686,
    56561, 40086, 54836, 168513, 30928, 47380, 115657, 122271, 213386, 122926, 131827, 67970,
    150750, 77360, 36078, 77118, 87759, 2242, 80060, 183512, 73620, 109405, 194154, 60216, 64540,
    177407, 31173, 183876, 213887, 114974, 197872, 114415, 113197, 140212, 216593, 199903, 155007,
    84550, 66933, 84737, 134014]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [23493, 17083, 52468, 31496, 38735, 33774, 32513, 76461, 46156, 29700, 61024, 5791, 94623,
    33897, 22556, 125402, 76417, 51174, 167700, 594, 78099, 6877, 165798, 130706, 17704, 33961,
    135031, 62403, 6824, 213, 46205, 97553, 55442, 150048, 14501, 23812, 39823, 149951, 34278,
    49452, 53298, 80013, 212981, 18247, 55794, 31905, 67915, 72104, 54040, 24520, 34161, 6720,
    2343, 55537, 40402, 92797, 54870, 7413, 77240, 34930, 47029, 27164, 184889, 148759, 140821,
    87759, 63803, 35642, 109405, 203505, 211055, 78659, 89511, 171437, 124051, 196750, 134014]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [8, 32687, 5571, 5511, 18712, 31496, 60417, 153150, 49175, 52468, 76461, 13544, 17704, 38763,
    267, 110455, 46157, 49247, 97312, 188, 160, 5624, 134195, 33688, 326, 22139, 62808, 23812,
    314, 54040, 145762, 86133, 55688, 76650, 187377, 14311, 49334, 19483, 21583, 33897, 6824,
    165798, 6644, 85767, 162224, 17648, 72169, 71977, 17723, 5834, 155404, 150212, 135956, 125626,
    790, 35781, 19575, 61055, 50314, 944, 14149, 23543, 134956, 189684, 60910, 101759, 96826,
    77242, 20062, 67913, 130929, 18827, 77168, 817, 34752, 24520, 170705, 86604, 34161, 2343,
    14560, 40435, 79244, 96131, 22500, 73109, 33453, 61996, 1551, 7425, 98985, 40700, 96647,
    14843, 79498, 46443, 34639, 39097, 996, 134856, 72297, 964, 1134, 18026, 158181, 14974, 92501,
    101995, 96774, 29949, 114039, 161512, 59893, 85113, 102110, 114089, 198130, 175748, 94799,
    105649, 130581, 20664, 131827, 146057, 114853, 90144, 179382, 63637, 2122, 3162, 169065,
    135590, 80349, 73437, 41349, 137213, 30359, 40846, 159658, 42239, 8207, 145666, 93239, 194414,
    203544, 181407, 99342, 19193, 42698, 183876, 118830, 213887, 43296, 145537, 186781, 187740,
    79605, 151426, 215555, 198296, 28325, 179656, 83432, 132778, 213936, 21320, 107594, 53978,
    12073, 152288, 75463, 80098, 161448]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [55634, 5709, 62767, 38735, 153185, 17453, 22417, 33914, 22439, 6230, 72231, 135031, 19672,
    79149, 17100, 153731, 34427, 5856, 136949, 134245, 31905, 59843, 72104, 34676, 153752, 34290,
    22329, 1375, 63255, 15599, 51294, 126953, 124513, 41669, 159495, 66418, 27484, 77118, 80830,
    98292, 8142, 134961, 20039, 87773, 69434, 42735, 94979, 211055, 154420, 74278, 43840, 11848,
    89511]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [25160, 55634, 144163, 22439, 141136, 167701, 72231, 53012, 153583, 62403, 72104, 5963, 31851,
    13762, 101210, 46143, 31905, 5856, 21950, 55787, 52891, 153752, 34290, 22329, 149516, 63255,
    179469, 111573, 147996, 199067, 35800, 78387, 159495, 41158, 27484, 69233, 26831, 72968,
    135194, 80830, 98292, 8142, 47964, 146096, 93255, 94964, 88347, 71503, 154420, 146971, 11848]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [55406, 62767, 5709, 77859, 153185, 22417, 71945, 167701, 6230, 126844, 5963, 53012, 101210,
    34427, 52891, 5856, 119554, 22329, 51294, 134245, 59843, 29929, 34676, 153752, 144721, 34290,
    63255, 103535, 179469, 15599, 147996, 41669, 159495, 2037, 162613, 27484, 2181, 72968, 86231,
    93255, 95408, 154420, 74995]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [23493, 55642, 22556, 78099, 5709, 38735, 17453, 22439, 144163, 135031, 153185, 153731, 26055,
    35800, 46143, 136949, 31905, 78387, 73247, 18162, 96374, 80830, 98292, 8142, 109124, 137414,
    20039, 146096, 69434, 42735, 94979, 107373, 89511]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [5511, 60417, 17100, 22417, 25395, 49175, 161534, 13544, 55406, 38757, 17506, 62767, 5709,
    71945, 31459, 153185, 49247, 55688, 33688, 5624, 314, 5666, 17453, 134245, 55701, 153731,
    33914, 130783, 79098, 21583, 134736, 34054, 145762, 86133, 24231, 155404, 54575, 6230, 148472,
    39425, 19807, 62936, 62808, 81223, 130716, 39454, 6720, 49334, 165798, 46758, 194037, 50314,
    6410, 25633, 150212, 19672, 137006, 61055, 18026, 46566, 149951, 18827, 5834, 891, 964, 79036,
    72323, 22329, 90115, 150139, 77215, 61996, 17973, 59843, 34427, 50370, 5856, 56189, 34676,
    155454, 86604, 34161, 63255, 198130, 32081, 115657, 150551, 131827, 63435, 47440, 110365,
    71767, 41899, 78150, 134856, 77168, 1134, 5963, 134956, 6343, 34290, 2343, 92772, 97868,
    148362, 111935, 49760, 167922, 15599, 40487, 85113, 211910, 96981, 150467, 96826, 119761,
    166724, 98985, 72574, 72639, 119592, 81962, 47380, 35878, 98193, 130562, 41669, 144485, 94799,
    159495, 90144, 147965, 67970, 110853, 23003, 2037, 63637, 169065, 77118, 135590, 131494,
    51853, 2832, 22871, 41939, 73437, 134961, 22894, 73022, 14843, 40846, 22179, 130929, 49369,
    62956, 96774, 111918, 56561, 125376, 79244, 60910, 1431, 59893, 102076, 25280, 102110, 114089,
    46901, 175748, 90958, 97786, 18987, 105367, 30928, 201365, 27080, 7905, 131662, 105649, 9014,
    161848, 78413, 73670, 71595, 145028, 180312, 85140, 8600, 184889, 27484, 122957, 126065,
    53418, 2242, 91721, 183512, 73620, 57429, 35650, 8215, 115996, 109405, 194154, 215301, 95878,
    9693, 198776, 145666, 96447, 60216, 116141, 142146, 64540, 177407, 31173, 99342, 19195, 42735,
    197871, 69916, 67496, 184760, 183876, 216608, 186121, 3710, 213887, 95408, 156195, 180477,
    201040, 106775, 36768, 85275, 146708, 215555, 198296, 28333, 86525, 74278, 186088, 180174,
    194610, 4491, 170867, 43840, 104233, 74995, 120405, 180097, 37862, 12071, 5240, 152292, 75463,
    216635, 140212, 133741, 167531, 155253, 213600, 216593, 60366, 31438, 205464, 30651, 199538,
    184359]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [45984, 5529, 77859, 141063, 103370, 65881, 17704, 49306, 29826, 134195, 355, 72011, 33406,
    19483, 54206, 46449, 25863, 140074, 33931, 34452, 125642, 39529, 51569, 78104, 61143, 62794,
    450, 119554, 40445, 54142, 114830, 213386, 35920, 115894, 109135, 96921, 21981, 52537, 68789,
    61268, 177240, 19059, 51292, 7661, 20156, 90078, 180253, 122271, 80013, 67999, 98292, 131529,
    80060, 51524, 106319, 3731, 203101, 114960, 33483, 140012, 66933, 111180, 206452, 197616,
    13065]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [8, 153150, 18712, 5571, 32687, 31496, 78104, 65881, 267, 71977, 103370, 97312, 326, 134195,
    141063, 17704, 77859, 14311, 17753, 49306, 1075, 144190, 96937, 6824, 54040, 38956, 53012,
    51292, 92565, 101210, 39097, 21981, 34752, 29929, 61143, 119554, 144721, 46674, 52537, 14560,
    40435, 54138, 103535, 128437, 179469, 147996, 41713, 86231, 79498, 8207, 93255, 186781, 79605,
    151426, 216647, 179656, 211435, 161448, 45129]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [45984, 5529, 52479, 150008, 267, 65881, 342, 118839, 103370, 97312, 141063, 187350, 77859,
    49306, 121219, 39823, 72011, 33406, 78104, 25863, 71877, 33931, 76650, 22735, 67418, 17753,
    54206, 61143, 60475, 140074, 164789, 141935, 33853, 144168, 21981, 14248, 119554, 52537,
    39529, 14560, 68789, 114039, 128437, 135292, 90078, 122271, 213386, 60707, 118162, 36458,
    2558, 115894, 131529, 109135, 79498, 51524, 79605, 33483, 211435, 197813, 140012, 211583,
    197616]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [8, 153150, 32687, 5571, 31496, 326, 94615, 55634, 267, 97312, 46157, 134195, 141063, 17704,
    14311, 22439, 55811, 125642, 79149, 162224, 6824, 54040, 38956, 17648, 790, 73109, 92565,
    149868, 35920, 33931, 34752, 22139, 97398, 170705, 14560, 40445, 96131, 19059, 51294, 7661,
    71728, 98292, 79498, 87759, 77489, 8207, 21814, 42698, 68253, 43296, 79605, 151426, 163668,
    179656, 16587, 45129]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [8, 23493, 153150, 31496, 13546, 76461, 104, 55642, 78099, 46157, 94623, 160, 22556, 52468,
    136949, 17704, 32513, 134195, 135031, 153185, 5791, 38735, 155345, 23812, 187366, 34278,
    46287, 22139, 49334, 5624, 267, 153731, 76650, 187377, 5709, 6694, 17347, 46205, 17453, 54040,
    59675, 165798, 81223, 150214, 355, 22439, 149951, 54870, 149894, 19575, 130929, 34676, 170705,
    34161, 119643, 77240, 23543, 34752, 30125, 24520, 158181, 130998, 40445, 7413, 8142, 109124,
    87759, 31905, 51174, 97553, 944, 6824, 964, 134956, 14974, 29949, 115585, 92530, 124725, 1375,
    54624, 114039, 102128, 20206, 7425, 111778, 78413, 47029, 57057, 141245, 70969, 87452, 18162,
    27164, 66392, 69214, 154399, 140821, 80349, 126153, 41929, 80830, 42006, 20431, 137414, 20039,
    42239, 36294, 87773, 203505, 69434, 9729, 93235, 181407, 19193, 42735, 94979, 211055, 168365,
    21320, 142893, 107373, 143954, 53978, 185660, 205658, 78659, 75724, 89511, 100733, 216669,
    38055]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [60417, 33676, 5511, 97398, 17100, 50301, 33931, 62767, 134245, 22640, 6877, 134264, 19672,
    96374, 60859, 144163, 50314, 153203, 150048, 96774, 40402, 92797, 114830, 149977, 96649,
    73247, 41939, 18247, 31182, 129276]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [49247, 18712, 60417, 97312, 25144, 14311, 96826, 21583, 5511, 6877, 134264, 790, 26055, 98985,
    155534, 96374, 46143, 50314, 22004, 2343, 101995, 96774, 114089, 96649, 114853, 73247, 18229,
    78605, 133283]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [49247, 18712, 60417, 97312, 14311, 5511, 22417, 97398, 35781, 17100, 46143, 134245, 34427,
    19672, 790, 2343, 98985, 50301, 50314, 150048, 62808, 96774, 63255, 175748, 101759, 145666,
    99342, 42698, 12071]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [49247, 33676, 25144, 18712, 5511, 50301, 46059, 21583, 119476, 6877, 134264, 26055, 183749,
    155534, 96374, 17100, 60859, 46143, 62767, 144163, 39097, 153203, 155404, 62898, 136004,
    96774, 40402, 149977, 96649, 73247, 41106, 18229, 93216, 31182, 210590, 102645, 183742,
    198735]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [39, 13544, 13609, 55406, 38757, 24162, 33406, 153583, 82, 110609, 31459, 103370, 155345, 5709,
    286, 61119, 81178, 141063, 19538, 54206, 180220, 33858, 17727, 55788, 134736, 46059, 138,
    13844, 33914, 33931, 213, 29785, 153731, 76670, 150093, 63098, 33271, 134856, 5911, 964,
    79032, 62928, 54356, 56189, 34676, 62956, 61143, 183766, 62794, 54575, 124988, 119520, 81223,
    46758, 21659, 167700, 61094, 125642, 149425, 24203, 194037, 140074, 62693, 25863, 196787,
    168448, 80275, 78150, 78118, 23584, 47707, 67674, 120850, 59843, 17399, 145762, 90522, 150212,
    51087, 61352, 33417, 77168, 85645, 130999, 687, 49426, 22329, 805, 183326, 127915, 131098,
    72323, 46612, 34147, 90115, 137020, 79125, 19644, 62962, 39203, 130943, 101531, 46449, 5856,
    168513, 70772, 104661, 131200, 147876, 7661, 59899, 53114, 56227, 2404, 56434, 102076, 211910,
    102082, 125483, 162921, 96981, 86547, 121830, 90958, 90078, 166724, 114136, 67869, 119592,
    17832, 115241, 77841, 14797, 35876, 201365, 82371, 213386, 15791, 67970, 197940, 161220, 8690,
    71775, 69035, 3262, 136107, 137395, 174105, 36280, 61553, 47136, 35694, 78491, 61253, 71832,
    141786, 1634, 47195, 22764, 68789, 54142, 59653, 128327, 49774, 96130, 77936, 85113, 25280,
    129553, 215218, 40967, 96826, 35818, 20563, 32083, 122904, 32922, 179368, 69115, 72852, 35917,
    131662, 9014, 78371, 174654, 78428, 68905, 36423, 56758, 139378, 110853, 110365, 36458,
    145028, 174869, 192105, 69226, 36078, 125863, 79386, 41810, 140364, 73378, 66444, 27484,
    173552, 53418, 30046, 141180, 90663, 99089, 8714, 41899, 115894, 164789, 86826, 22894, 171002,
    131529, 119231, 2218, 69050, 112099, 22179, 35650, 2318, 164816, 124715, 39905, 2377, 56561,
    56368, 72717, 20156, 119618, 110648, 149889, 169035, 178198, 122271, 141969, 15229, 80013,
    110805, 91728, 63475, 73294, 150750, 35445, 77360, 36063, 68035, 20861, 27198, 41237, 122957,
    102260, 134450, 32786, 126065, 125884, 8665, 31108, 135590, 101847, 104819, 69296, 109135,
    140847, 80060, 91721, 51524, 183512, 110520, 73913, 168345, 169002, 95498, 101512, 29959,
    35133, 161848, 47434, 41758, 135722, 143724, 114004, 141892, 54270, 97848, 77523, 115996,
    109405, 188950, 197066, 216419, 210217, 216686, 216702, 208298, 155959, 207652, 69524, 161890,
    126261, 48204, 132065, 186199, 69692, 186574, 112352, 216306, 57715, 27831, 19195, 42735,
    71215, 180398, 165978, 186121, 95594, 95408, 214467, 10310, 48328, 180477, 132504, 114960,
    10491, 182080, 128746, 106763, 48410, 16273, 144765, 166955, 142449, 216716, 148134, 157767,
    187295, 176177, 125517, 170609, 79616, 74080, 88514, 148516, 4008, 178749, 36895, 128239,
    127849, 148814, 166209, 188378, 166230, 192639, 160100, 10724, 205281, 28293, 176247, 28333,
    33461, 158995, 128840, 175862, 202550, 185206, 216727, 116900, 43705, 195184, 170867, 194644,
    43840, 74383, 190123, 143950, 160401, 11324, 109711, 176911, 215827, 162144, 170776, 133082,
    24862, 48624, 21273, 197462, 169934, 176630, 107376, 156608, 11765, 123661, 83831, 174040,
    204485, 176777, 190286, 121586, 216747, 194860, 37862, 135516, 100310, 215784, 77710, 156799,
    166052, 107715, 204043, 12147, 125554, 216635, 143136, 177027, 185682, 5351, 107924, 86661,
    29163, 75782, 216049, 70192, 193845, 38194, 84363, 182725, 154861, 180822, 210293, 189352,
    210144, 198425, 149094, 204060, 180841, 189418, 143277, 207354, 196305, 201274, 199903,
    200067, 191851, 126707]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [216760, 193207, 155007, 180886, 120655, 175695, 84550, 84587, 121303, 138990, 194266, 201807,
    216783, 65382, 216395, 162647, 186354, 190488, 78247, 65542, 66933, 208318, 70482, 205464,
    12982, 16871, 70511, 141462, 199542, 139121, 76260, 208231, 181630, 127699, 157371, 45833,
    49118, 32455, 182918, 108746, 203685, 203711, 118062, 70647, 162714, 13455, 38678]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [45984, 18686, 31497, 19396, 5529, 52479, 60417, 110163, 33820, 81775, 54252, 33837, 18724,
    33716, 154596, 136070, 124, 17291, 121217, 21561, 38825, 55416, 33742, 153156, 19484, 30770,
    78104, 76653, 134783, 25507, 46407, 60453, 25418, 118839, 17306, 39712, 30751, 187377, 61313,
    5963, 130741, 71945, 150055, 55471, 90469, 81785, 67015, 144168, 14226, 111508, 34752, 60549,
    120834, 175511, 450, 19880, 46156, 33293, 79175, 161107, 25279, 76481, 34717, 34507, 38921,
    67596, 23932, 49318, 148996, 49696, 14501, 25633, 53200, 56170, 183467, 162796, 36590, 3296,
    39692, 49278, 14149, 38893, 164673, 39075, 6087, 94675, 39340, 52523, 150300, 40613, 47483,
    60156, 68170, 134289, 136005, 22742, 694, 60475, 188913, 101686, 178186, 66007, 92395, 161818,
    114830, 118874, 66062, 102197, 35894, 15261, 90144, 59973, 77073, 161879, 186451, 40856,
    79574, 73059, 169080, 175971, 73638, 81822, 81639, 34427, 21981, 31724, 5828, 80528, 53052,
    14991, 20097, 1375, 114696, 137122, 127797, 108921, 32850, 97971, 8318, 141828, 150352, 86072,
    128383, 40569, 40584, 72440, 145810, 167963, 15101, 15127, 40284, 7490, 115675, 67875, 40329,
    35924, 130600, 128123, 82073, 77340, 47442, 63464, 163120, 26701, 112241, 150613, 59806,
    24639, 131433, 73721, 99119, 131508, 31123, 126153, 69387, 205547, 154627, 98508, 57429,
    42297, 215507, 131939, 82747, 116090, 60635, 183544, 91793, 3731, 3800, 203128, 205672,
    205606, 193658, 196027, 174504, 172342, 192605, 142444, 43410, 43468, 74155, 110961, 155301,
    21310, 189537, 37381, 160694, 75434, 125719, 208950, 58986, 216076, 65066, 156920, 65185,
    183119, 122531, 210384, 25041, 133846, 153059, 29669]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [33663, 25395, 187366, 13555, 23795, 134196, 65897, 24256, 168981, 38863, 154934, 49329, 162173,
    39286, 67002, 195211, 6182, 56147, 25961, 71877, 50334, 139287, 90054, 25621, 153218, 161833,
    68741, 128437, 177283, 46442, 54647, 150181, 62039, 87162, 134406, 67785, 17543, 21584, 94829,
    141793, 162778, 92650, 22059, 87383, 60901, 8325, 31368, 50481, 98184, 29912, 125994, 60723,
    87536, 27425, 191980, 82499, 135394, 184780, 201460, 166903, 146519, 109569, 43509, 215972,
    53935, 156538, 213587, 216327, 113172, 216034, 216118, 200501, 192085]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [17100, 23504, 13553, 49306, 111242, 23795, 21611, 139286, 38863, 39425, 153183, 50314, 22417,
    71877, 67002, 119554, 154934, 127885, 6479, 103535, 49175, 19575, 134245, 56024, 14248, 891,
    195211, 54372, 25961, 161833, 59713, 150434, 122926, 155536, 82499, 155404, 14945, 22735,
    53132, 62574, 97710, 50481, 17673, 29912, 131693, 111810, 27107, 57098, 135877, 80047, 40767,
    92252, 41939, 36245, 116321, 27972, 215972, 33483, 180864, 45281, 29574]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [33663, 25395, 17100, 13553, 49306, 111242, 23795, 65897, 21611, 38863, 49329, 22417, 154934,
    67002, 195211, 23979, 103535, 71877, 19575, 139286, 56024, 62039, 161833, 59727, 150434,
    82499, 134406, 53132, 90537, 97710, 18086, 128437, 164705, 17673, 29912, 125994, 131693,
    35392, 27107, 105672, 27425, 135877, 119860, 51377, 2635, 201460, 215972, 216327, 135549,
    29574]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [33663, 17100, 33672, 111242, 153185, 21611, 50314, 154934, 65897, 153183, 139287, 22417,
    206495, 62039, 49329, 39286, 24256, 168981, 185978, 23766, 136983, 6182, 39618, 50334, 19575,
    465, 25961, 153218, 68741, 175754, 32959, 87536, 82499, 81616, 67785, 891, 141793, 31368,
    50481, 17673, 27026, 125994, 111810, 60723, 27107, 27425, 135877, 51377, 36235, 191980, 36292,
    64540, 184780, 201460, 166903, 109569, 43509, 53935, 156538, 216327, 45281, 200501, 192085]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [45984, 25395, 17100, 5511, 5529, 13553, 52479, 60417, 49175, 22417, 49306, 150008, 65881,
    17436, 18724, 5624, 62767, 71877, 55688, 134245, 33853, 118839, 55701, 153183, 77859, 50314,
    78104, 49288, 139286, 144168, 101496, 19575, 25507, 1134, 49369, 71516, 39425, 79098, 5963,
    46566, 97283, 54582, 118972, 165798, 39529, 71945, 72188, 38849, 21611, 392, 22594, 191279,
    72011, 144923, 17753, 119554, 56065, 25961, 81509, 127885, 25279, 155415, 97645, 33528, 6327,
    60475, 62574, 197934, 127414, 169080, 25582, 17973, 33293, 29866, 34501, 155404, 25633,
    155454, 52537, 72631, 60707, 40767, 73022, 183815, 36245, 60156, 139978, 87162, 34566, 14945,
    136005, 55995, 144930, 86604, 1318, 2343, 63255, 103535, 97710, 52623, 17817, 150372, 15127,
    115657, 153916, 15674, 141844, 73670, 131693, 47440, 95748, 131494, 141935, 145075, 2242,
    73620, 57429, 27526, 3298, 21981, 14248, 5828, 79173, 54372, 34290, 78865, 97533, 7512,
    105258, 137122, 155488, 109168, 127805, 128437, 179469, 77215, 97971, 102110, 8321, 135292,
    72699, 114089, 30917, 18987, 105367, 30928, 200142, 41713, 111810, 24613, 60013, 63435, 32101,
    105686, 145049, 145440, 131431, 24481, 180312, 80047, 20385, 2187, 77118, 131508, 173852,
    96921, 8215, 177317, 197035, 42296, 142115, 131939, 82753, 131978, 116137, 31173, 189914,
    67496, 183876, 186478, 93374, 151219, 70036, 216797, 114414, 36710, 115349, 43408, 180174,
    43759, 33483, 174627, 74915, 91088, 117309, 119133, 213129, 64993, 120556, 59042, 140212,
    60349, 156920, 197813, 85483, 216593, 177980, 111180, 30651, 216814, 197616, 157249, 195582,
    29574, 173471, 60412, 201945]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [50301, 33716, 54252, 121217, 17291, 62534, 17224, 21561, 76653, 38825, 39712, 55656, 111242,
    130782, 61313, 14188, 154596, 14226, 56028, 55471, 34752, 22735, 500, 59973, 55675, 134783,
    150055, 164673, 450, 94673, 22742, 19681, 178186, 86178, 114830, 102197, 128420, 186451,
    92138, 25596, 891, 39340, 125626, 150300, 14991, 1628, 188913, 101686, 66007, 177266, 80765,
    40613, 85033, 162796, 27171, 191443, 83053, 192605, 189537, 213600, 13067]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [30710, 144125, 161534, 103678, 17506, 54252, 31565, 121219, 33688, 72114, 55656, 130783, 6230,
    49247, 34054, 500, 94673, 39340, 187350, 21583, 55449, 22735, 51006, 119075, 19681, 19807,
    128420, 144485, 118162, 80821, 92138, 56028, 34717, 18026, 96052, 149951, 189684, 177210,
    125626, 790, 66007, 86178, 201386, 46901, 72574, 77012, 35844, 153900, 130562, 125322, 90144,
    17919, 118191, 216829, 9865, 27854, 151364, 146708, 53934, 16575, 211435, 213600, 216836,
    13065]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [30710, 144125, 161534, 103678, 17506, 38825, 17224, 121219, 21561, 55656, 76653, 130782, 54252,
    154596, 111242, 141652, 22735, 185987, 187350, 21583, 55449, 61313, 150055, 17741, 195211,
    500, 22742, 51006, 19681, 128420, 144485, 118162, 80821, 92138, 56028, 18026, 34054, 119075,
    125626, 19807, 14991, 1628, 178186, 66007, 86178, 80765, 46901, 114830, 72574, 77012, 35844,
    153900, 155485, 90144, 27171, 17919, 14843, 146167, 163259, 211435, 213600, 108070, 13065]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [161534, 50301, 17506, 103678, 38825, 33716, 31565, 121217, 17291, 153185, 187350, 111242, 6230,
    49247, 154596, 450, 34054, 500, 39340, 166510, 19672, 78392, 21583, 164673, 22735, 94673,
    22742, 19681, 114830, 128420, 144485, 92138, 60484, 177210, 25825, 6343, 157447, 19807,
    101686, 66007, 19059, 201386, 72574, 77012, 90144, 59973, 98292, 120979, 118191, 23114, 41584,
    137577, 27854, 195272, 53934, 16575, 213600, 108070, 216836, 13067]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [45984, 17100, 5529, 144125, 52479, 23504, 13553, 49175, 22417, 54252, 33716, 17224, 121217,
    81775, 110163, 71877, 49306, 111242, 65881, 18724, 17351, 124, 55688, 55701, 154596, 139286,
    38825, 76653, 21611, 118839, 38863, 134245, 19484, 79098, 49288, 21561, 33853, 62534, 23795,
    144168, 78104, 39425, 39712, 6293, 25418, 62767, 134783, 77859, 25507, 54582, 55656, 71945,
    71516, 22735, 14188, 19575, 130782, 61313, 55471, 450, 67015, 153156, 92138, 34717, 51006,
    119554, 39529, 29866, 5963, 90537, 23979, 14226, 25596, 150055, 164673, 23932, 49369, 97533,
    148356, 15127, 102197, 170581, 60013, 76481, 17973, 56028, 33293, 34501, 31724, 25226, 25633,
    49490, 85760, 25277, 60475, 26124, 66007, 86178, 150434, 135292, 128383, 85033, 40284, 171980,
    40293, 30024, 60707, 15261, 90144, 155536, 131693, 2635, 131494, 173852, 169080, 24330, 51018,
    21981, 14248, 136005, 79175, 195211, 6327, 1628, 95671, 161833, 59713, 101686, 63255, 103535,
    178186, 97710, 179469, 77215, 97971, 177266, 80765, 8321, 46891, 164705, 161818, 98039, 86072,
    114091, 56253, 134369, 20206, 167963, 105367, 118874, 30928, 15674, 153931, 144474, 111810,
    24609, 47440, 77073, 57098, 135877, 24639, 131431, 51377, 51407, 123006, 56822, 27171, 40767,
    17918, 131508, 157551, 92252, 126153, 141935, 14843, 79574, 14926, 131937, 163259, 60635,
    31173, 191443, 186478, 192605, 36710, 215972, 198313, 110961, 33483, 207897, 37415, 37989,
    140229, 164335, 45281, 210384, 164362, 127660, 111180, 32581, 147678, 30632, 216814, 197616,
    157249, 29574]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [33663, 19396, 30710, 60417, 31497, 25395, 17285, 34752, 154934, 111508, 34054, 94675, 85088,
    162796, 59973, 36590, 73059, 82499, 55416, 76439, 46156, 14149, 38893, 134289, 14945, 141828,
    150352, 40613, 35924, 175971, 189537, 156920, 59462, 216861]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [19396, 30710, 5511, 60417, 141652, 80626, 127885, 25395, 97283, 17506, 1134, 111250, 50314,
    55449, 5624, 17940, 34566, 14945, 17753, 19681, 72574, 80821, 139978, 153183, 87162, 33528,
    155404, 17741, 34054, 62574, 86604, 78865, 185987, 115603, 155488, 72795, 128420, 153900,
    115657, 155485, 41694, 73670, 80047, 15324, 36245, 73620, 131978, 189914, 67496, 209576,
    60349, 213600, 156920, 108070, 195582, 152856, 216861]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [33663, 19396, 30710, 60417, 25395, 17285, 141652, 80626, 46259, 154934, 111508, 1134, 34752,
    14372, 34054, 76608, 17753, 85088, 19681, 72574, 73059, 139978, 55416, 76439, 55449, 34566,
    33528, 38893, 134289, 34279, 78865, 40613, 128420, 115657, 41694, 209576, 213600, 108070,
    216861]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [18686, 19396, 5511, 60417, 150008, 17291, 17298, 25395, 34752, 30751, 127885, 50314, 111508,
    161107, 62574, 5624, 153183, 14372, 94675, 52523, 19681, 25961, 59973, 55416, 34566, 33528,
    38893, 14945, 86604, 78865, 155488, 141828, 40613, 115657, 73153, 162796, 80047, 161879,
    36245, 42296, 189537, 156920]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [17100, 5511, 5529, 60417, 50301, 22417, 33820, 153185, 17436, 18724, 124, 17291, 240, 134245,
    38825, 25507, 59555, 55675, 134783, 50314, 72188, 50833, 21561, 62767, 21611, 13824, 153183,
    139286, 38849, 17453, 46156, 46407, 25582, 39712, 77906, 14226, 33293, 136562, 197014, 25961,
    164673, 53200, 95281, 131035, 25206, 34737, 5963, 19672, 56170, 87162, 33528, 13976, 14501,
    127885, 14210, 34176, 34752, 23932, 175511, 25633, 450, 6230, 191279, 79149, 101477, 21981,
    55838, 39340, 157447, 97533, 40445, 40086, 103796, 7490, 197934, 6048, 79175, 130898, 148362,
    7622, 175754, 105367, 30928, 17673, 153901, 73203, 120957, 35920, 15261, 59973, 131695, 47440,
    27107, 131494, 98789, 891, 6087, 80528, 22742, 191927, 105258, 1375, 101686, 63255, 114696,
    155488, 178186, 66007, 97710, 137253, 161512, 97971, 135293, 90497, 40613, 164736, 114830,
    18987, 85033, 51329, 15127, 113966, 137137, 40329, 41696, 122926, 128123, 26701, 135706,
    59806, 15820, 66425, 2170, 157535, 69022, 186451, 36245, 50370, 19991, 62108, 7238, 51202,
    19059, 167922, 191299, 8325, 131153, 52623, 114091, 128383, 1825, 30925, 81962, 15101, 68540,
    15674, 112191, 69133, 78392, 111810, 66311, 68001, 31097, 9217, 66249, 36563, 80047, 22871,
    41939, 96921, 57292, 137577, 169080, 90827, 131939, 203522, 112322, 123107, 183544, 64540,
    151167, 169254, 67496, 204315, 116321, 93374, 151219, 196027, 213039, 157733, 74102, 201575,
    90299, 180174, 195272, 10989, 213554, 210723, 115066, 189537, 16575, 125719, 79762, 187060,
    89436, 125597, 113197, 113216, 68285, 60349, 156920, 152541, 67149, 62661, 164447, 164493,
    38529, 206452, 170472, 147706, 16891, 29574, 209473, 198673, 65824, 216291]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [45984, 18686, 52479, 19396, 33672, 130782, 81775, 154596, 33716, 23716, 55416, 121217, 65897,
    49329, 52523, 153218, 51112, 118837, 153156, 25279, 17306, 136949, 144168, 111508, 49318,
    39618, 50334, 81822, 14372, 465, 183467, 52592, 41130, 27526, 81616, 62039, 97553, 61315,
    95486, 59642, 110475, 150300, 143669, 68741, 50481, 63075, 77073, 41136, 131508, 36235,
    175971, 55794, 130799, 25588, 81639, 38893, 155404, 134289, 67596, 60484, 49696, 136005,
    60475, 154480, 70863, 14991, 18086, 177266, 150352, 150472, 76945, 115675, 67875, 60723,
    20728, 163120, 24639, 92730, 9288, 69387, 79574, 27338, 68170, 203018, 120165, 169268, 151199,
    3731, 203128, 193658, 153435, 36710, 43468, 43509, 100061, 37454, 111058, 199852, 199919,
    200501]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [45984, 161534, 17172, 52479, 33672, 65881, 121217, 49306, 13553, 5624, 79098, 144168, 118839,
    97283, 29826, 39529, 71945, 46287, 94673, 166510, 119554, 52592, 78104, 17973, 97645, 155404,
    54372, 177240, 60723, 25176, 34501, 95486, 134956, 39425, 149951, 86604, 7486, 24613, 77087,
    95748, 73022, 23114, 57429, 27526, 19575, 34566, 60484, 60475, 78865, 2343, 96774, 109168,
    77198, 56421, 201386, 150372, 63227, 115657, 103414, 63075, 169052, 59763, 200142, 95732,
    32101, 180312, 131508, 98292, 120979, 2242, 41584, 3298, 142115, 216452, 31173, 189914,
    183876, 186478, 3731, 79063, 10637, 115351, 33483, 140526, 4861, 151875, 112991, 189242,
    216868, 84381, 197813, 85483, 216814, 216836]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [45984, 52479, 19396, 49175, 49306, 121217, 81775, 33716, 13553, 54252, 111242, 71877, 130782,
    154596, 55416, 22735, 78104, 79098, 55471, 30751, 153156, 71516, 118839, 62534, 144168,
    166510, 39529, 71945, 61313, 29866, 155404, 14372, 94675, 119554, 102197, 97283, 19575, 34501,
    14248, 5828, 14945, 49369, 25623, 39425, 60475, 78865, 19880, 115657, 24613, 77073, 40767,
    54987, 79574, 60156, 25588, 34566, 111508, 25279, 150300, 14991, 188913, 59713, 177266,
    118874, 155536, 24639, 27171, 131508, 8191, 57429, 142115, 186478, 83053, 3800, 27972, 79063,
    36710, 115349, 176201, 33483, 134984, 117309, 160694, 199852, 77762, 195582]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [17172, 33672, 81775, 23716, 355, 29700, 33774, 136949, 97283, 29826, 135015, 49288, 118837,
    32491, 46287, 136094, 81616, 97645, 55442, 14372, 55811, 168981, 174759, 53298, 25176, 52493,
    19923, 111508, 19867, 52592, 130799, 29866, 59642, 76889, 148470, 6588, 17817, 141844, 40713,
    97553, 31684, 49318, 95486, 55995, 76615, 111542, 162779, 143669, 68741, 14747, 194027, 31382,
    81728, 105649, 53486, 53502, 142018, 18247, 23114, 34566, 39425, 78865, 70863, 14991, 206241,
    109168, 22059, 86181, 97712, 32062, 72654, 72845, 59763, 179533, 112197, 60723, 95732, 77087,
    41136, 148767, 98292, 15967, 35642, 8215, 203018, 128593, 186478, 85685, 153435, 10637, 4861,
    100061, 37454, 196170, 89511, 198432, 199919, 216356, 193980, 216168, 195582]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [17100, 5511, 17083, 13555, 17149, 50301, 13546, 30721, 49288, 53199, 22556, 33406, 50334,
    46156, 78099, 138, 17318, 213, 5709, 17347, 136949, 21611, 25521, 25549, 61119, 134229, 5792,
    17436, 25511, 33914, 46287, 62767, 72104, 70772, 6048, 34445, 31684, 29922, 54356, 97553,
    6588, 168981, 95486, 54561, 60506, 6280, 34676, 54533, 81497, 55794, 62794, 23812, 113742,
    55811, 6230, 130130, 50391, 81223, 76615, 191279, 72368, 76713, 19044, 92319, 450, 113784,
    34161, 6963, 67011, 111542, 76593, 168448, 155330, 18059, 19880, 22626, 110206, 158017, 14210,
    62574, 6946, 14402, 63098, 150048, 158148, 54521, 51087, 778, 191056, 150214, 19672, 111557,
    72248, 39203, 135956, 53298, 34501, 144730, 104567, 32893, 110652, 178160, 72654, 59704, 7182,
    135218, 155461, 86181, 101721, 33453, 149868, 125845, 155587, 56280, 104772, 1825, 1864,
    149977, 32062, 47357, 180253, 70863, 105258, 22764, 55537, 40402, 92797, 54624, 131180, 21723,
    161805, 192180, 147876, 51569, 186412, 118854, 92395, 129583, 135293, 26340, 155055, 137173,
    114830, 98669, 101789, 77012, 29986, 98184, 77959, 200942, 15741, 70969, 176114, 131697,
    56758, 35438, 155806, 99080, 30316, 98292, 101626, 25356, 8832, 146016, 93122, 64315, 176871,
    158090, 98547, 175460, 31382, 18987, 15154, 141969, 7932, 35920, 159592, 47029, 111810,
    181361, 27164, 95785, 114192, 36018, 47466, 25342, 122956, 158219, 154399, 30044, 27230, 2818,
    15846, 163163, 69050, 80357, 8779, 102333, 49913, 200819, 186741, 101882, 56901, 155077, 8874,
    42006, 36235, 112112, 110520, 77489, 30446, 47665, 24055, 144208, 162796, 36359, 179533,
    137459, 137589, 40713, 112197, 78197, 109020, 8377, 95732, 66311, 143759, 9192, 20822, 30202,
    22871, 150875, 18247, 73535, 155058, 137381, 24741, 42023, 162300, 118223, 15967, 36280,
    18339, 51536, 3015, 77533, 34926, 82379, 53388, 145448, 92879, 63672, 98338, 2259, 109405,
    188950, 209515, 216419, 216569, 150965, 208296, 195881, 146129, 82804, 42425, 145497, 170862,
    214287, 60635, 57639, 137786, 186236, 202500, 216887, 132135, 137829, 31158, 195924, 209074,
    132184, 216901, 146327, 3523, 27854, 42735, 210571, 136061, 128593, 204207, 93410, 42924,
    166829, 185060, 167736, 134570, 118293, 53809, 156164, 216921, 128655, 216938, 83046, 57846,
    23146, 205606, 132504, 123320, 213531, 174192, 114415, 36697, 186807, 106909, 74022, 201063,
    3957, 138330, 126519, 116730, 88598, 176748, 160100, 90299, 205281, 176239, 163725, 129702,
    83430, 10896, 88717, 180174, 28426, 200419, 138482, 197919, 135487, 116992, 168104, 99876,
    176677, 167214, 177176, 114434, 192706, 74585, 142735, 182262, 77634, 176911, 182278, 4791,
    100063, 162144, 156504, 185468, 154803, 109743, 16473, 37175, 37194, 196089, 163877, 162549,
    58452, 62300, 144626, 109798, 196170, 160569, 186980, 149035, 11839, 141131, 177086, 157931,
    167419, 161647, 28831, 89170, 11964, 177853, 133370, 48794, 107801, 197554, 147342, 58844,
    173003, 29084, 189308, 117532, 95173, 84234, 100733, 184272, 160783, 38055, 16765, 171437,
    68261, 216949, 184314, 181152, 110025, 156922, 198427, 182741, 196303, 38321, 216129, 196996,
    187999, 180886, 203270, 108229, 85492, 84587, 170703, 211853, 216356, 16789, 193980, 157082,
    157102, 127311, 186354, 185822, 157150, 200442, 139065, 196750, 208318, 129420, 171458, 77763,
    157234, 184359, 193378, 25079, 148607, 29505, 134014, 181626, 45649, 208669, 117883, 103507,
    167778, 200672, 13278]
private theorem eq64c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [124603, 129491, 68473, 121703, 153541, 153026, 49138, 38612, 199698, 167687, 23474, 53986,
    188092, 216964]
private theorem eq64c450 : m64c0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [23493, 33672, 38717, 13609, 18678, 17117, 31459, 76417, 32604, 5624, 33716, 59544, 62534,
    59589, 25552, 46080, 5644, 46059, 180210, 164, 29700, 65897, 134158, 23756, 17306, 18730,
    46129, 31254, 61001, 65879, 31267, 32491, 167700, 17475, 59615, 31522, 130977, 134245, 55976,
    103289, 61205, 18886, 465, 49452, 13744, 32513, 72188, 71989, 71970, 46453, 6877, 31358,
    183312, 594, 39618, 50835, 81639, 14501, 79173, 155379, 17607, 158042, 119573, 77240, 31919,
    14226, 62403, 67915, 59843, 47682, 39712, 119472, 7213, 56575, 31368, 140735, 130839, 130799,
    92367, 19923, 891, 202050, 148683, 119643, 215537, 22356, 120883, 103796, 115241, 148664,
    141844, 145926, 158069, 27338, 51174, 6078, 164675, 62693, 22640, 60484, 39020, 136004, 54371,
    150300, 25961, 7017, 30142, 68741, 46811, 79322, 52623, 92824, 196648, 137284, 183749, 167957,
    63187, 114749, 72808, 15189, 113983, 78211, 168388, 26701, 15391, 55442, 38964, 127216,
    128506, 124715, 68789, 49780, 56983, 115747, 73216, 128123, 71612, 8457, 41116, 109267, 73294,
    135706, 64073, 105722, 30268, 95577, 8714, 118116, 186451, 69039, 41975, 102354, 90215, 18274,
    109151, 153330, 82476, 70908, 81534, 168561, 24813, 93035, 186172, 149683, 27588, 194366,
    190552, 128199, 207967, 178602, 165491, 136235, 69931, 18407, 32297, 202348, 30526, 122361,
    215252, 206694, 83132, 37252, 177757, 160532, 37415, 44583, 160668, 138726, 194846, 164224,
    100547, 50747, 113165, 195785, 188813, 216096, 38282, 68328, 152704, 176022, 120769]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [54010, 31497, 30705, 19396, 22724, 154596, 187357, 6628, 127765, 6995, 62039, 108851, 153185,
    62429, 17543, 119561, 31299, 31336, 80678, 148444, 108901, 17496, 39340, 51112, 183421,
    137027, 67606, 23978, 191927, 135246, 118865, 168532, 141244, 122697, 35475, 82458, 14898,
    99337, 180399, 75927, 120604, 202686, 29357, 29404, 101026, 32417]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [41, 31496, 25144, 30705, 76461, 153183, 94623, 50349, 153731, 77925, 61024, 13815, 33931,
    61152, 46584, 148444, 119561, 108851, 81192, 62429, 50370, 15621, 145881, 134761, 17453,
    97645, 183421, 72719, 20206, 26639, 110844, 79432, 212981, 35475, 109124, 63717, 137395,
    69568, 106193, 106294, 188674, 170337, 198673]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [94623, 29770, 19396, 153183, 59555, 38825, 153731, 33931, 19657, 80528, 50370, 5828, 17496,
    108851, 17453, 50314, 97645, 59869, 47707, 6451, 127765, 40975, 15621, 145881, 26635, 56946,
    181015, 17543, 144923, 108901, 62962, 51112, 6943, 1375, 158501, 22059, 1526, 20206, 94860,
    122697, 2170, 18226, 142018, 82458, 137414, 134532, 73913, 210986, 37278, 33112, 149141,
    96523, 160753, 216374, 152464, 101026]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [54010, 41, 13530, 25144, 31496, 30705, 38735, 94623, 50349, 154596, 19614, 61152, 61024,
    187357, 62429, 119561, 134761, 110844, 13815, 153185, 31336, 53096, 17543, 183421, 137027,
    191927, 118865, 122697, 35475, 202686, 29404]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [23493, 41, 52468, 33676, 31496, 13609, 38735, 17172, 25144, 50349, 76417, 61024, 94623, 76461,
    77925, 25582, 29700, 5624, 59589, 46059, 54188, 13844, 153183, 18730, 19575, 153185, 17453,
    32513, 153731, 5644, 59615, 33961, 54040, 5791, 46588, 125402, 200003, 61152, 23543, 47707,
    60859, 46129, 183766, 355, 55442, 130716, 94673, 62403, 67913, 29866, 158181, 136092, 14446,
    34566, 67674, 39340, 170719, 594, 690, 49452, 39522, 77240, 31905, 51018, 153203, 34726,
    61205, 79173, 119476, 119643, 7413, 22356, 115299, 15101, 87759, 154625, 22640, 30125, 66087,
    39370, 196648, 183749, 20206, 72763, 81962, 73146, 68540, 20814, 165424, 63717, 2923, 136004,
    6877, 183421, 1632, 56983, 9498, 17817, 154268, 78003, 125976, 141844, 96649, 70946, 41106,
    110844, 122697, 18162, 139378, 15791, 35380, 114866, 67999, 3097, 36063, 212981, 9242, 140821,
    47909, 96374, 26879, 118116, 109124, 20431, 143818, 63803, 36304, 87773, 155751, 3298, 69568,
    31182, 178602, 106319, 186478, 216984, 198735, 206117, 94154, 138626, 143954, 210061, 188674,
    188190, 83833, 16538, 208157, 133636, 75724, 129276, 216669, 48960, 210144, 126697, 75992,
    201274, 120660, 135654, 70380, 66932, 103239, 205534, 216291]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [38717, 19614, 31522, 71985, 144163, 167700, 164, 32491, 23739, 465, 25961, 33931, 50835, 26055,
    131135, 111887, 130839, 34737, 891, 14501, 70930, 46811, 101758, 56479, 139344, 167963, 41136,
    145926, 8714, 41939, 47648, 194366, 116354, 210603, 123271, 138845, 213619, 207348, 108331]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 153150, 97283, 23584, 160, 139286, 121758, 49334, 165798, 149951, 94693, 267, 21583, 50835,
    141652, 24520, 26055, 82, 17704, 144163, 78118, 6824, 155404, 134956, 109168, 72486, 124522,
    94860, 119231, 118140, 210603, 183742]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [8, 153150, 97283, 23584, 164, 139286, 149951, 94693, 33931, 71985, 50833, 144163, 141652,
    24520, 96755, 17704, 78118, 6824, 891, 148996, 134956, 109168, 72488, 94860, 69214, 41939,
    35642, 210603, 133448]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [8, 153150, 19614, 164, 121758, 21583, 71985, 49334, 149951, 7215, 33931, 267, 6824, 186157,
    26055, 17704, 144163, 155404, 891, 148996, 175754, 56479, 139344, 124522, 145926, 126090,
    41939, 47648, 183742, 44229, 138845]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [23493, 33672, 13609, 49206, 31459, 94623, 29700, 54188, 153183, 164, 25582, 13844, 46059,
    33931, 32513, 355, 71985, 38825, 135015, 17453, 65879, 153731, 29826, 50314, 50370, 31254,
    134245, 46584, 32491, 39712, 17727, 153185, 67915, 55442, 18886, 136092, 167700, 113798,
    25961, 134839, 72188, 50835, 46453, 79173, 19771, 68654, 49733, 130839, 53200, 25253, 77240,
    59843, 97645, 29866, 66087, 17609, 119573, 19923, 47707, 59642, 80528, 14501, 6877, 120923,
    130898, 119643, 15629, 148664, 81192, 51018, 148996, 92350, 1375, 20004, 40975, 92826, 20206,
    31764, 103796, 15101, 26701, 24481, 150093, 51174, 38964, 127216, 1632, 148362, 49780, 127797,
    52623, 175754, 9498, 26639, 167963, 105367, 63187, 68540, 125976, 80013, 66203, 3053, 68001,
    135706, 105686, 67305, 26848, 119223, 47648, 36245, 110786, 34737, 891, 55976, 124715, 158501,
    72488, 120883, 179368, 78003, 40293, 115747, 122926, 113983, 161175, 94860, 41116, 15791,
    77087, 73698, 41136, 31097, 66249, 148759, 71752, 8665, 2170, 131802, 41939, 149584, 15391,
    31899, 27262, 68589, 64249, 111592, 174058, 166670, 15427, 82476, 57413, 96103, 70908, 56946,
    137395, 137414, 35642, 86268, 40945, 153979, 120192, 207967, 178602, 69931, 116354, 186478,
    93374, 210603, 210986, 207458, 18428, 83132, 196027, 114490, 188674, 216997, 33112, 149141,
    133448, 147324, 156821, 113165, 152399, 133638, 113197, 89511, 216096, 170339, 152464, 126697,
    75992, 38282, 201272, 198432, 200095, 199919, 200900, 214677, 144704, 108331, 183683, 29337,
    65550, 23360, 157173, 70482, 12990, 147706, 216559, 70543, 206957, 198673, 124458, 217018,
    216291, 13519]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [38717, 18678, 55406, 124, 59589, 59544, 32604, 134158, 59555, 103289, 46129, 61001, 71970,
    25552, 5644, 17306, 65897, 29770, 31522, 39618, 130977, 49452, 31919, 14226, 81639, 130943,
    6078, 164675, 183312, 594, 127765, 40613, 141844, 59615, 62403, 817, 61205, 136004, 465,
    39340, 62962, 7017, 22356, 114749, 111968, 64073, 181015, 32248, 31267, 130799, 47682, 62693,
    51112, 54371, 46811, 22059, 31368, 128383, 119618, 26593, 183749, 72808, 73216, 128123,
    150613, 145926, 105722, 30268, 18226, 8714, 142018, 66522, 97848, 47136, 73913, 55088, 194366,
    190552, 122361, 37415, 164047, 138726, 96523, 188655, 50747, 160753, 85442, 133809, 179224,
    143466, 192085]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [41, 38735, 52468, 31496, 76417, 60417, 17172, 55406, 61024, 76461, 59589, 124, 141652, 52493,
    5644, 18724, 125402, 139286, 97283, 61152, 23543, 183766, 54040, 61205, 56189, 134956, 19696,
    49452, 141844, 130943, 34566, 153203, 24520, 183326, 94673, 594, 22356, 51329, 87759, 46129,
    62403, 17399, 23584, 136004, 22457, 39340, 96755, 109168, 17817, 115299, 72808, 70946, 73216,
    147965, 139378, 35380, 154694, 212981, 71728, 96374, 63803, 141763, 36304, 69568, 27617,
    194366, 31182, 106319, 83833, 75724, 210144, 207354, 70382, 183705]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [17192, 60417, 18678, 55406, 17172, 124, 110609, 61024, 18730, 139286, 183766, 46129, 59555,
    29770, 5963, 17497, 14226, 183326, 40613, 130799, 81639, 17399, 23543, 56189, 49696, 465,
    39618, 130977, 112191, 141844, 130943, 164675, 6461, 39340, 51112, 120850, 101376, 97533,
    1521, 191747, 174654, 147965, 73913, 78118, 33293, 47682, 23584, 62693, 170719, 96755, 130999,
    90046, 109168, 128383, 119618, 51329, 14797, 63227, 26673, 72808, 40329, 72852, 70946, 139378,
    35380, 174869, 154694, 71728, 18226, 69022, 105539, 97848, 141763, 181015, 47136, 168345,
    207652, 106319, 203948, 214481, 83831, 96523, 216277, 159200, 85442, 210144, 216118, 133809,
    183705, 171854]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [41, 38735, 38717, 52468, 31496, 18678, 76417, 17172, 76461, 59589, 61024, 134158, 18730, 32604,
    46129, 61152, 50349, 31522, 40615, 5624, 5644, 71970, 31919, 62403, 23543, 54040, 94673, 594,
    39618, 49452, 7413, 141844, 180210, 81639, 153203, 164675, 145881, 22356, 114749, 122697,
    145926, 60859, 59615, 130799, 47682, 22640, 136004, 465, 119476, 7017, 46811, 196648, 15189,
    73216, 110844, 114866, 73294, 212981, 64073, 105722, 8714, 96374, 63717, 154625, 47136, 69568,
    194366, 106319, 37415, 83833, 197497, 147006, 115448, 75724, 138845, 210144, 217029, 135654,
    45896]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [23493, 41, 30705, 33676, 31496, 13609, 38735, 38717, 18678, 25144, 50349, 76417, 94623, 164,
    32604, 61024, 76461, 5624, 29700, 59589, 77925, 61152, 5644, 18730, 153731, 71985, 19614,
    23739, 13815, 23756, 59615, 46129, 167700, 46584, 200003, 26055, 121758, 55442, 130716, 24256,
    17453, 96711, 32513, 6078, 465, 155379, 514, 6267, 52547, 94673, 49452, 62403, 891, 6877, 594,
    31522, 31905, 67913, 81192, 46453, 19923, 153203, 119476, 183421, 54371, 31370, 141844, 81639,
    53096, 62693, 61205, 22640, 55976, 14501, 56983, 46811, 92826, 148683, 175754, 196648, 145881,
    183749, 20206, 77240, 134761, 22356, 73146, 114749, 15189, 67999, 154625, 111887, 3284, 51018,
    92367, 136004, 119561, 690, 1632, 70930, 49780, 79322, 139344, 215537, 9498, 72763, 137119,
    96649, 122926, 113983, 140770, 78211, 41116, 110844, 122697, 79432, 77386, 149546, 145926,
    35475, 2684, 64073, 105722, 165424, 80047, 8714, 96374, 174110, 24813, 32261, 215489, 69568,
    194366, 209863, 106193, 186478, 75083, 188674, 83833, 206807, 196198, 147006, 184203, 195785,
    123896, 133636, 138845, 192860, 115170, 170337, 48960, 68328, 201272, 108331, 206957, 103239,
    89943, 45888]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [54008, 13530, 59544, 46059, 134158, 20489, 154596, 46046, 17117, 187357, 65897, 62429, 183312,
    65879, 130839, 31336, 137027, 25961, 92811, 167957, 65052, 38282]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [52468, 25582, 46079, 19575, 46059, 153183, 21583, 119643, 54188, 144163, 14446, 7413, 67674,
    30125, 79173, 20787, 20814, 87759, 65879, 32491, 355, 5791, 124166, 31764, 115299, 68540,
    59932, 182987, 114866, 3097, 162260, 126090, 143818, 63803, 106319, 138626, 75349, 75724,
    59042, 75992]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [13530, 17117, 59544, 33931, 17306, 46059, 153183, 134158, 50835, 17475, 14446, 7413, 54188,
    130799, 79173, 17497, 183312, 119643, 137395, 65879, 355, 5791, 130839, 50370, 67674, 150300,
    25961, 167957, 59932, 106319, 203948, 59042, 65052, 75992, 38282]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [54008, 13530, 17117, 46046, 59544, 46079, 187357, 134158, 31336, 62429, 154617, 17497, 72016,
    22743, 170705, 137027, 14446, 191927, 167957, 59042]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,7,7) (0,1,1) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,5,5) (0,1,1) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,7,5) (0,1,1) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,5,7) (0,1,1) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,3,3) (0,1,1) R04.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,3,3) (0,1,1) R04.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,1,1) (0,1,1) R04.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,3,1) (0,1,1) R04.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,1,3) (0,1,1) R04.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,1,1) (0,1,1) R04.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,7,3) (0,1,1) R04.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,5,1) (0,1,1) R04.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,7,1) (0,1,1) R04.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,5,3) (0,1,1) R04.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,3,1) (0,1,1) R04.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,3,7) (0,1,1) R04.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,1,5) (0,1,1) R04.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,3,5) (0,1,1) R04.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,1,7) (0,1,1) R04.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,1,3) (0,1,1) R04.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (2,1,4) (2,1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-1,-1) (0,1,1) R04.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-3,-3) (0,1,1) R04.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-1,-3) (0,1,1) R04.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-3,-1) (0,1,1) R04.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,-1,-1) (0,1,1) R04.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-5,-5) (0,1,1) R04.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-7,-7) (0,1,1) R04.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-5,-7) (0,1,1) R04.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-7,-5) (0,1,1) R04.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,-3,-3) (0,1,1) R04.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-1,-5) (0,1,1) R04.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-3,-7) (0,1,1) R04.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-1,-7) (0,1,1) R04.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-3,-5) (0,1,1) R04.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,-1,-3) (0,1,1) R04.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-5,-1) (0,1,1) R04.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-7,-3) (0,1,1) R04.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-5,-3) (0,1,1) R04.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-7,-1) (0,1,1) R04.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,-3,-1) (0,1,1) R04.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (2,1,4) (2,-1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,7,-1) (0,1,1) R04.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,5,-3) (0,1,1) R04.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,7,-3) (0,1,1) R04.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,5,-1) (0,1,1) R04.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,3,-1) (0,1,1) R04.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,3,-5) (0,1,1) R04.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,1,-7) (0,1,1) R04.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,3,-7) (0,1,1) R04.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,1,-5) (0,1,1) R04.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,1,-3) (0,1,1) R04.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,7,-5) (0,1,1) R04.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,5,-7) (0,1,1) R04.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,7,-7) (0,1,1) R04.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,5,-5) (0,1,1) R04.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,3,-3) (0,1,1) R04.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,3,-1) (0,1,1) R04.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,1,-3) (0,1,1) R04.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,3,-3) (0,1,1) R04.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,1,-1) (0,1,1) R04.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,1,-1) (0,1,1) R04.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (2,1,4) (2,1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-1,7) (0,1,1) R04.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-3,5) (0,1,1) R04.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-1,5) (0,1,1) R04.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-3,7) (0,1,1) R04.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,-1,3) (0,1,1) R04.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-5,3) (0,1,1) R04.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-7,1) (0,1,1) R04.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-5,1) (0,1,1) R04.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-7,3) (0,1,1) R04.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,-3,1) (0,1,1) R04.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-1,3) (0,1,1) R04.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-3,1) (0,1,1) R04.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-1,1) (0,1,1) R04.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-3,3) (0,1,1) R04.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,-1,1) (0,1,1) R04.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-5,7) (0,1,1) R04.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-7,5) (0,1,1) R04.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-5,5) (0,1,1) R04.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (2,1,4) (8,-7,7) (0,1,1) R04.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (2,1,4) (4,-3,3) (0,1,1) R04.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (2,1,4) (2,-1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,0,0) (0,1,1) R04.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (2,1,4) (1,0,0) (0,1,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo1.R04.PosX
