/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R03Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R03.NegZ
/-- Packed bitset 0 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask0 : Nat := sunMask% [
  "g18/8cfbfafffffffcfbfa8cf9fa88f9faa8fffaa8fffafcfcffddfdffa8fcfa89f8fbffffff98f9fffefa",
  "fabcf8fb88f8fec8fcfeg12/c88ffaf98afaffffff80fffa820cfa8000fa804ffa801ffaf444fefd55ffa0",
  "f0faf988fbffffff88f8ffff0ffa8000ffd4f6fec80g21/93131bffffffbbf31bd11dfb9111fb911f5b911",
  "ffbd5555fd1111bf1911b91111bfffffff1f19ff5111bb333ff91f91fd9113bg132/cf030af5575fffffff",
  "9ff31b80fc5a9400fa9f8f0a802f8efeeeee93511bffffff85002bfffffff4f44ff6f00aa222fec1f00ef8",
  "002ag132/c0f1feg12/a0f24e80fa1e80f0fe80ff0e92ff0ec6ff4e91f11fb1f91fa3f22fffffff80f00ff",
  "4f44e8ff0fe90f01efff02eg13/a2b2ac44e4effffff88fa8a888a9a8408fe8f1f0aaa6f3afffffff1991b",
  "e54f4eg12/80f80ff40afa8008fa8ff80ec98c3ag12/c0010bg12/c0f20ac008fee000fae22f2ac00f0ad5",
  "555fd1f11be0000ac1240bffffffc4f44ff4010ad113fbf1ff1fc888aag13/403faf4020ffffffff5f31bf",
  "4fe1afffffff40f0ff58f0af46e4ef5139bfc8a8af5022bfffffff6f20ff4020af402fbfcfa8eg19/e67ef",
  "cc47ceffffffccf6cfcc4cdecc54fecc4fcecdffcecd4ccefd55dfec6ccecd44cfffffffddf5dfffffffcf",
  "f4feccf4ceec64eeg12/d3f11fc0020fffffffc0f24fc0081fc082ffd40f0ff00f0fc4444fffffffe020ff",
  "c50f2fffffffc0f00ffcda8fc002ffc0f30fcf002g13/d5557fc4ff6effffffe6ff6ecfcc7ecf44fecccfe",
  "ec44f6eee667ef77f7ff4446ec5c46fffffffd5f47ff66f6ee66ffee4f46g21/01ffff032ffffffff4f74f",
  "f0091ff803fff04ffff00f0ff4654ffffffff0010ff3010ffffffff1f11ffff54ff001fff4f54fff112g13",
  "/cf01fag12/aff24a8f1c5a8f00faffffffcf4f4ecfdccf9f135baf004a8f104bffffff8ff84fff004a8f0",
  "0facff4feff446eg12/cf010ed0020effffffc0fa0ec008dee000fee26f2ec31f0ef5446effffffe0002ec",
  "9000ffffffff1f02fffffffc00fffc0f00ec808feg12/c00f0a80ff0afffffff0ff4f800f3b800ffa91ff1",
  "b800f2fc44f4e911f1fa20ffa810f0bffffff80ff8ff46f6ea01ffaa2ff2ec80f2ag13/1333bf5131bffff",
  "fff1ff9bf11b1ff3f3fff1ff3bf11f3bf55f5ffff31bfb333bf1131bfffffff1fb5ff5571bf1f3fbf1f31f",
  "f99bbbg14/050ae4020affffffa0f20aa0f81aaf00faa22f2aa00f0af5555fff777fffffffa1100bg13/40",
  "0feef44feffffffe8812ag13/035fb820f4bg12/800a5b8000fb800ffb800f4bd4444f93155baaf26f8540",
  "cbffffff90f0cff410cb8024fba2f27ff9117g15/7f7fb33f3fffffffbbffffb33f3ffffffff77f7fb3ff3",
  "ff77f7fb73f3fbfbfbff37f3fffffffb3ff3ff73ffff77fffb3ff3ffb3fbg13/cf21fac22f0bffffffc2f2",
  "0acaa8fac620fae26f0ac2af8af6644ef3333be2ff0ac3200bffffffc2f20fff220ac224faffffffcaf43a",
  "g13/ab9fffbff9ffffffffafffffaf89ffa88fffa8f8ffacf8ffecdcfffdddffa888ffb888ffffffffaf88",
  "fff888ffa88fffaf8cffb99bg133/d1959b91df1bffffff91f3ffdf991bf3b1ff9f9f1b919f1bddd55ff3f",
  "33bb1911b91d11bffffff91f19ff5df5f9191fbd1f11g19/d55f5fd5575g11/5fffffffd5f5ffd55f5fddd",
  "fdfd5555fd5555ff5757fd5f55fffffffd5f57fff777fd555ffddfddffd577g19/aefafaffffff95f3fbc4",
  "18fa9400fa840ffaae8ffae666fe9f11fbf402faf732fbffffff84fffff404fa8400fb96f0ffcc00fag132",
  "/c4410af4620affffff85f20a9dd99b9551fb944f0a844f0bc4644f9f511be4400a85f60bffffff84f0fff",
  "fffff8442fa84f0feee66aag12/e08b2b848b4bffffff80fb0b8289fb88f9fb908f0fa2af2bc4cd4f999f1",
  "ba0892b89f98bffffff90ff0ff489fb848dfb80f90fca892b"]

/-- Packed bitset 1 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask1 : Nat := sunMask% [
  "g18/88fbfafffffff8fbfa88f9fa88f9fa88fffa88fffafcfcffddfdffa8f8fa89f8fbffffff98f9fffefa",
  "fa98f8fb88f8fec8f8fag12/c88ffaf98afaffffff80fffa8008fa8000fa800ffa801ffaf444fef555ffa0",
  "f0faf988fbffffff88f8ffff0ffa8000ffd4f4fec80g21/91131bffffff91f31b9119fb9111fb911f1b911",
  "ffbd5555f91111bf1111b91111bfffffff1f11ff5111bb333fb91f11fd9113bg132/cf010af5575fffffff",
  "9ff31b80f81a9000fa9f0f0a800f0afeeeee91111bffffff81000bfffffff4f44ff4f00aa222fa81f00ef8",
  "002ag132/c0f1feg12/80f20e80f81e80f0fe80ff0e90ff0ec4ff4e91f11fb1f11fa3f22fffffff80f00ff",
  "4f44e8ff0fe90f01efff02eg13/22b2ac44e4effffff88fa8a88889a8008fa8f1f0aa22f3afffffff1191b",
  "e54f4eg12/80f80ff408fa8008fa8ff80ec9083ag12/c0010bg12/c0f20ac008fac000fae22f2ac00f0ad5",
  "555fd1f11be0000ac1000bffffffc4f44ff4010ad111fbd1ff1fc888aag13/403faf4020ffffffff5f31bf",
  "4fa1afffffff40f0ff50f0af4464ef5131bfc8a8af5020bfffffff4f20ff4020af402fbfcfa8eg19/e67ef",
  "cc47ceffffffccf6cfcc4cdecc54fecc4fcecdffcecd44cedd55dfec44cecd44cfffffffddf5dfffffffcf",
  "f4feccf4cecc44eeg12/d1f11fc0020fffffffc0f20fc0081fc000ffd00f0ff00f0fc4444fffffffe000ff",
  "c10f0fffffffc0f00ffc988fc000ffc0f10fcf002g13/d5557fc4ff6effffffe6ff6ecf4c7ecf44fecccfe",
  "ec44f6ee6667ef77f7ff4446ec5446fffffffd5f47ff66f6ee66ffec4f46g21/01ffff030ffffffff4f74f",
  "f0091ff001fff00ffff00f0ff4454ffffffff0010ff1010ffffffff1f11ffff54ff001fff4f54fff112g13",
  "/cf01fag12/8ff24a8f185a8f00faffffffcf4f4ecfdccf9f115baf004a8f104bffffff8ff04fff004a8f0",
  "0facff4feff446eg12/cf010ed0020effffffc0f20ec0081ec000fee22f2ec11f0ef5444effffffe0000ec",
  "1000ffffffff1f00fffffffc00fffc0f00ec800feg12/c00f0a80ff0afffffff0ff0f800f1b800ffa91ff1",
  "b800f0fc44f4e911f1fa00ffa810f0bffffff80ff0ff44f6e801ffaa2ff2ec80f2ag13/1131bf1131bffff",
  "fff1ff1bf11b1bf1f3fff1ff1bf11f1bf55f5ffff31bf3333bf1131bfffffff1f31ff5131bf1f3fbf1f31f",
  "f99bbbg14/010aa0020affffffa0f20aa0f81aaf00faa22f2aa00f0af5555fff777fffffffa1100bg13/40",
  "0faef44feffffffe8012ag13/011fb800f4bg12/80085b8000fb800ffb800f4bd4444f91115ba2f26b8100",
  "4bffffff90f04ff4104b8000fba2f27ff9117bg14/7f7fb33f3fffffffbbffbfb33f3ffffffff77f7fb3ff",
  "3ff77f7fb33f3fbfbfbfb33f3fffffffb3ff3ff73ffff77fffb3ff3ffb3f3g13/cf21fac22f0bffffffc2f",
  "20acaa8fac220fac22f0ac22f0af6644ef3333be2ff0ac3200bffffffc2f00fff200ac220faffffffcaf03",
  "ag13/a99fffbff9ffffffffafffffaf89ffa88fffa8f8ffa8f8ffecdcfffdddffa888ffb888ffffffffaf8",
  "8fff888ffa88fffaf88ffb99bg133/d1911b919f1bffffff91f3ff9f991bf191ff9f9f1b919f1bd5d55ff3",
  "b33bb1911b91911bffffff91f11ff5df5f9191fb91f11g19/d55f5fd5575g11/5fffffffd5f5ffd55f5fdd",
  "dfdfd5555fd5555ff5555fd5555fffffffd5f55fff777fd555ffddfddffd557g19/aefafaffffff95f3fb8",
  "418fa9400fa840ffa8c8ffae666fe9f11fbf400faf732fbffffff84fffff400fa8400fb94f0ffcc00fag13",
  "2/c4410af4420affffff85f20a9dd99b9551fb944f0a844f0bc4444f9f511ba4400a85f00bffffff84f0ff",
  "ffffff8440fa84f0feee622ag12/c0890b808b0bffffff80fb0b8089fb80f9fb908f0fa2af2bc4cd4f919f",
  "1ba0890b89f98bffffff90ff0ff489fb8089fb80f90fc8892b"]

/-- Packed bitset 2 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask2 : Nat := sunMask% [
  "g137/bg17/effffffffeffeffffffff7ffeg17/bg20/6g58/77ffff777fffffffff77ffff777fffffffffb",
  "ffffff7g17/7g13/bg147/77g15/6fffffefeg10/7ffefefefeg31/ef7eg11/eeff66eeg154/eefcfffffc",
  "fffefdfffffffffefeg11/dg23/cffeg12/eg163/8cffefccffffeffbffccffffddffffdfffff9ffbfffff",
  "bg14/ccg16/cefbeg14/dffbf7f7g11/7g15/efffff7effaf6feeeffdg11/dg17/d7bffffffffefeaeg26/",
  "7g12/eeffccffeff5cfffcfffffffffefdcceeffffffff7g34/cfceffe6efeg19/77fbffffffff6f6efff6",
  "fbff4fffff4ffbff66ffff575g10/7dffff7fbg16/eag15/eeag32/efffeffcffeffcefefcffffffcffefe",
  "fffefffffffdg23/eg11/dg145/dg17/6efffffffff66g17/dg17/dg16/74eg10/cg27/7f7fffffffff6ff",
  "effffffff6f6fffeg13/6effffffff5g35/cfeeffcfeg165/7f7fff5ffffffdffff75g76/777fffffffffe",
  "ffeef6fffafffffefffffbfcdffaf55dg16/5dg15/d55g18/eag13/bfffbfbg17/afffbfefefff8fffffef",
  "ffffcf4effffffffbfffffffdg15/cf4fffffffffafefffdf7g21/3g35/7g20/bfffffbg52/dg21/afffff",
  "6f4fff3g11/674g16/7dg33/efebg375/dfffff77g21/7fdg15/755fffdddfffdfdg22/77g11/dfffdg35/",
  "7fffffcfffbfefffff4fffffffffbf6g11/5fffbg19/dg21/bg139/7g17/ddfffff5g16/7g12/7g41/7g12",
  "3/"]

/-- Packed bitset 3 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask3 : Nat := sunMask% [
  "g176/7ffeg38/7g58/77g16/77ffff77g10/bg24/7g197/7ffeg37/eg18/76eeg157/eg11/dfffffffffef",
  "eg11/dg23/dg179/acffefffffffefffffccffffddg10/9g23/ccg17/efbg57/effeg39/7g58/cffefffff",
  "ffefffffffffefddfefffffffff7g41/6ffeg38/6fbffffffff4fffffe7ffff775g18/bg16/ebg15/eeag3",
  "9/cffefffffffcffffffcffeg13/dg23/eg157/dg47/dg17/dg16/74g84/eg237/7g94/7fffbg11/bffdff",
  "ff55dg17/dg15/d55g19/bg13/bg23/eg11/8fffffefffffcf4eg16/dg17/4g17/7g159/ag11/3g11/efcg",
  "17/dg35/ebg375/dg46/755g34/77g57/cfffbfffffff4fffffffffbf6g35/dg21/bg157/ddg22/7g12/7g",
  "41/7g123/"]

/-- Packed bitset 4 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask4 : Nat := sunMask% [
  "g155/eg23/eg38/6g58/77ffff777fffffffff77ffff777g34/7g13/bg170/efeg10/7ffefffefeg31/eg1",
  "5/eff76eeg154/effcfffffcfffefdfffffffffefeg11/dg203/acffefffffffefffffccffffddg10/9fff",
  "fffffbg14/ccg20/eg14/dffbg15/7g15/eg11/7feeeg87/eefffcffeff5cfffefffffffffefdceeefffff",
  "fff7g34/cfcffff7g36/7ffffffbg22/5g18/bg16/ebg16/eeg32/efffefffffefffffeg11/eg13/dg35/d",
  "g145/dg17/6efffffffff66g17/dg17/dg16/74g11/cg42/eg28/7eg46/efffffeg184/5g94/7fffbg11/b",
  "fdfffff5fdg17/dg15/df5g33/bg23/efffffefffff8fffffefffffcf4fffffffffbfffffffdg15/cf4fff",
  "ffffffefefffff7g57/7g79/dg21/afffffefcfffbg11/efeg17/dg35/eg513/7fffffcfffbfefffff4fff",
  "ffffffbf6g35/dg179/ddfffff5g16/7g12/7g41/7g123/"]

/-- Packed bitset 5 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask5 : Nat := sunMask% [
  "g137/bg38/7g101/7g16/77ffff7f7fffffffffbg24/7g162/7g34/7g40/eg18/e6eeg169/dg11/eg11/dg",
  "23/cg179/dg11/efffffccffffdfffffdfffff9ffbg20/ccg16/ceg24/7g33/7eg100/dg11/cg11/dffeg5",
  "0/e6g22/7g29/4fffff6fffffff5g11/dg23/eg69/cg11/eg11/dg23/eg157/dg47/dg17/dg16/74g39/7g",
  "44/effffffff5g41/dg173/5g11/7g78/77g19/bg11/bfcdffffdfdg17/dg15/d55g19/ag13/bfffbfbg21",
  "/bfffffff8fffffefffffcf4eg16/dg15/cf4g15/df7g21/bg56/bg92/3g11/efcg17/dg33/efebg375/df",
  "ffff7g40/7f5fffdddfffdfdg22/77g57/dfffbfffffffcfffffffffbfeg11/dg23/dg179/dg23/7g12/7g",
  "41/7g123/"]

/-- Packed bitset 6 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask6 : Nat := sunMask% [
  "g167/eg11/eg97/77g16/77ffff777fffffffffbg24/7g418/efffffcfffefdfffffffffefeg11/dg23/cf",
  "feg176/8effefcfffffefffffccffffddg10/9ffffffffbg14/ccg17/eg17/dffbfff7g27/effffffeffag",
  "38/dfbg56/dfffefffcfffefffffffffefdfeeg52/eg45/efffffefffffefffffff5g11/dg23/eg17/eg51",
  "/cfffffffffefeg11/dg23/eg157/dg28/eg18/dg17/dg16/74eg38/7g23/7g20/eg231/dfffff5g76/7f7",
  "g15/7fffbg11/bfdfffff5fdg17/dg15/df5g33/bg23/efffffefffff8fffffefffffcf4fffffffffbffff",
  "fffdg15/cf4g17/7g21/7g35/7g26/bg74/afffff6fefff3g11/674g17/dg35/eg519/cfffbfffffffcfff",
  "ffffffbfeg35/dg382/"]

/-- Packed bitset 7 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask7 : Nat := sunMask% [
  "g155/effeffeffe7fefffffefffffeg38/eg14/eg37/bfffff7fffff7f7fffffffff7fffff7f7fffffffff",
  "7fffffffbbg14/7fbg11/bbg141/dg18/7fff4fffff4d4ffffffeefffffefefeeeg13/5f7g15/6f5eg12/e",
  "fff4eg155/eef8ffbffcfffef9ffffffffbefefffefffffff9fffffbffbg17/effffffffeffbg38/9fffaf",
  "dcffaffcffefffffag43/5cffbg49/8ffaff8effefffffffeffeefccffefdddfffffffff9fffff9fdbg14/",
  "cc9ag11/bffffceg14/7d3fbg13/7f3bg14/effeffffffff7feeeg11/bf7d7g27/efabeg37/effeffdcffe",
  "ffdcfefcffeefffffefdceeeg43/cfcfffff5g35/6efffdffffff6ffffffefffdfbfffd5g16/dfbg15/dea",
  "g16/4eg32/efffefffffefffffefcfffefefffefefefffffffffdg35/cfeg142/d1g17/6efffdfffffc4g1",
  "6/ddg17/1g16/d0eg10/cffffffeg16/7g15/effeg14/effeff7fffff7f7g45/efffffffeg33/5g11/6eff",
  "efdfffff4cffff6effefffffff7fffff7g17/6eg10/efffeffcg18/7g46/dg35/d7g35/5bbg13/dfbbbf7f",
  "ffbfff7fffffffbf5ffbff5fdg15/5f1bbg13/5f1g33/3f5g21/6fffff4fffff8fffff4fffff4f4fffffff",
  "ffbfffffff1g15/4f0fffffffffafafffff5g33/bffffffffbg14/7ffbff7g17/3ffbg52/9g21/aeffffee",
  "cfffbffffffeffffeecg17/dg17/ag17/cg273/1f3fffffffff7f7fffffffbf7ffbbfdf7fffffffff1fffb",
  "f1f1bbg25/9f9bg158/5f3fffcdffaf6e7fefcffffffcffaf6e7feg13/7f3fbg13/5d5fbfffffffeffffff",
  "e7g362/"]

/-- Packed bitset 8 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask8 : Nat := sunMask% [
  "g155/eg23/eg38/eg58/7fffff7f7fffffffff7g26/bg29/bg164/6fffffefeffffffeffffffeg37/effeg",
  "12/efff6eg155/eff8ffbffcfffef9fffffffffeg13/9ffffffffbg17/effffffffeffbg42/effeffeffef",
  "fefffffbg103/aeffefffffffeffeffccg16/9g23/ccg18/eg16/dffbg15/7g15/effeg24/bffd7g76/dff",
  "fffddg63/dfdfffff7g54/eg29/bg17/ag17/eg32/efffefffffefffffeg11/eg13/dg35/dg145/dg17/6e",
  "fffffffffe6g35/5g17/cg11/cffffffeg35/eg17/eg64/eg58/dg41/eg17/eg138/dg21/7fffbg11/bf5g",
  "25/5g15/dg35/bfdg21/efffff6fffff8fffff6g17/bfffffff5g15/cfcg17/5g57/7g26/bg52/dg21/aef",
  "fffefcfffbffffffeg24/dg35/cg295/bf7fffbg13/1fffbffffbg26/9ffbg158/7fffffcfffbfefffffcf",
  "ffffffffbg37/dg382/"]

/-- Packed bitset 9 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask9 : Nat := sunMask% [
  "g155/effeffefff7fffffffefffffeg53/eg43/7fffff7f7g36/bg29/bg141/dg22/4fffff4f4ffffffeef",
  "ffffeg19/7f7g17/deg12/efff4eg155/eef8ffbffdfffef9ffffffffbg14/dfffffbffbg17/effffffffe",
  "ffbg42/affcffaffeffefffffag44/dg52/9fffffbfffefffffffeffeefcg17/9fffffbg20/eg16/ceg14/",
  "7d7fbg15/7bg17/eg24/bf7d7g196/dg13/efffdg23/dg17/dfeg17/eg32/efffefffffeg11/efefffeg13",
  "/dg35/dg144/d5g17/6ffffdfffffe6g35/7g16/dcg11/cg125/eg33/7g11/6eg10/7cg16/7g24/eg10/ef",
  "fffffeg18/7g121/bg19/7fffbg11/bf7ffbg20/7f7g51/3f5g21/efffff6fffff9fffff4g17/bfffffff7",
  "g17/cg17/dg42/bg14/7ffbg20/3ffbg52/dg21/aeffffeecfffbffffffeg24/dg17/eg17/cg273/1f7fff",
  "ffffff7f7fffffffff7ffbbg13/1fffbf3f5bg26/9fdg159/5f7fffcfffaf6f7fefefffffffffag19/7f7f",
  "bg15/dfbfffffffefffffff7g362/"]

/-- Packed bitset 10 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask10 : Nat := sunMask% [
  "g167/eg11/eg38/eg58/7g44/bg29/bg404/affbffcfffef9fffffffffeg13/9ffffffffbg17/eg11/bg44",
  "/deffeffeffefffffbg43/deg58/8effefffffffeffeffccffffddg10/9ffffffffbg14/ccg18/eg16/dg3",
  "7/effffffff7feeeg14/d7g27/efebeg43/dcffeffdcfefeffeffffffefdceeeg43/cfcg60/eg10/5g18/b",
  "g16/eag16/6eg48/efcfffffffffefefefffffffffdg35/dg145/dg28/e4g17/dg17/5g17/4eg10/cg57/e",
  "ffeffffffff7f7g45/efffffffeg58/dg41/eg17/cg65/dg72/dg21/7fffbg11/bfffffff5fdg17/5bg14/",
  "df5g33/bfdg21/6fffff6fffff8fffffefffff4f4fffffffffbfffffff5g15/cf4fffffffffafefffff7g8",
  "4/bg52/dg21/aeffffefcfffbffffffeffffeecg17/dg35/eg519/cfffbfffffffcfffffffffbfeg35/dfd",
  "g380/"]

/-- Packed bitset 11 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask11 : Nat := sunMask% [
  "g155/effeffefff7fffffffefffffeg38/eg14/eg37/bfffff7g35/7fffffffbbg28/bbg401/eef8ffbffd",
  "fffef9ffffffffbeg13/dffffffffbg17/effffffffeffbg42/affcffaffeffefffffag44/cffbg49/8ffa",
  "ff9fffefffffffeffeefffffeg13/9fffffffdbg16/9g12/bffffceg14/7d7g18/bg17/eg24/bf7d7g27/e",
  "febeg160/efffdg13/efffdg23/dg17/dfeg17/eg32/efffeg13/cfffefffffeg13/dg35/dfeg143/1g17/",
  "eg10/e6g35/3g17/cg11/cg57/effeg56/efffffffeg33/5g11/7fffffdffffffcg16/7g24/eg10/efffef",
  "feg18/7g82/dg37/bbg19/7fffbfff7fffffffbg25/7f7g17/bg33/3f5g21/6fffff6fffffbg23/bffffff",
  "f3g17/8fffffffffafafffff5g33/bg26/bg20/7ffbg52/9g21/aeffffffdfffbffffffeg24/dg17/ag17/",
  "cg273/1g11/7f7fffffffbffffbbg13/1fffbf7f1bg26/9f9bg158/5fbfffcdffbf6e7fffeffffffcffbg1",
  "9/7f3g16/ddfffffffffeffffffe7g362/"]

/-- Packed bitset 12 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask12 : Nat := sunMask% [
  "g19/cfffeg13/dfffffdfffffcfffffefffffdfdfffdfdg11/eg15/efeg40/eefeg19/efefef6fffffe7ff",
  "ff6fefeff77fff7f7ffffeeg60/dg14/77g10/7fffffd5ffffffddff5fffffdddfffff5g16/75dg14/d5g3",
  "80/eg19/7fffff4fcfef4ffdffffffff6ffdefff5fff5fddg20/4f5cg16/7feg14/6ffeg19/dfffff56ffe",
  "ff7fffff6g10/5fffff57g23/6g16/dg41/dfffffccffefeefeffccffffdfffffdfffffddg22/ccg17/cg1",
  "6/ecffeffefdg26/ccfcffdeg10/ddg11/eeeg15/dfdg38/ef7g16/7ffffd7dfffe6feffdfffffdfecg10/",
  "ddfffe4cg32/e66eg20/4feg15/7g11/4fffffcfffffff5fffffffffdf5g23/eg67/eg13/efffefffffffd",
  "fdg21/eg37/5fffff7g15/5ffdffffffff4fffffcfffffcf5cg16/7g35/7eg15/75g24/dffffdg17/ccfff",
  "77ffffffdffff5dg15/64cg35/efffffdg14/7fffff4fffffeffeg11/effffffff5ffffffffeg32/cg143/",
  "577dg20/7fffffdffffff7ffff7g19/7dg14/df7g15/ddg22/4f7g15/7fffffffdfef7ffeffffffff5f5ff",
  "fff7g11/5eg14/5f5g18/eeg43/efefffcfffffefffffcf4cffff5fffff7fffff4cg14/cf4g15/df7g16/7",
  "ffff7g30/7g112/67efff77fdffefffff6f4dffffffff7fffffff4cg32/efeg375/7dfdffd77dg20/7fdff",
  "ff5fdffddffff5f5fffdd5fff5f5ffffffdg15/77g17/7g261/dg17/dffffff5g16/7ffffff5fffff5g41/",
  "7g123/"]

/-- Packed bitset 13 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask13 : Nat := sunMask% [
  "g19/dg49/dg27/efeg40/eeg27/efffffe7ffff6feffff77g10/eeg76/7g16/d5ffffffddff5fffffdfdg2",
  "2/75dg14/d7g400/7fffff5fdfff5ffdffffffff6fffffff5fff5fddg20/4f5cg56/dfffff5g12/7g16/57",
  "g23/6g58/dfffffddg10/ccffffdfffffdfffffdg23/ccg17/eg17/dfffffefdg33/eg11/dg11/eeeg15/d",
  "fdg38/eg18/7fffff7g16/dffcg11/dg38/e6g22/6feg27/4fffffefffffff5g11/dg23/eg81/eg11/dg23",
  "/eg182/dffffdg17/ccg17/dg15/74cg41/dg20/5fffffeg14/effffffff5ffffffffeg32/cg143/dffdg2",
  "0/7fffffdffffff7ffff7g20/dg56/cf7g39/dfdfffff7g27/df5g19/eg49/dfffffefffffcffcffff5g11",
  "/ecg14/cf4g15/dg167/7fffff7g11/7f4dffffffff7fffffffecg34/eg376/dfdffd77dg20/7fdffffffd",
  "ffffffff7f5fffdddfffdfdffffffdg15/77g17/7g261/dg17/dffffff5g16/7g54/7g123/"]

/-- Packed bitset 14 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask14 : Nat := sunMask% [
  "g37/dfffffdg11/efffffdfdfffdfdg27/efeg63/efffefefffffefffff7fffffff7g87/77g17/5g10/7g3",
  "0/77g16/5g406/cfffefdg23/dg23/cffeg56/dffffff6ffeffffffff7g10/7fffff57g23/6g58/dfffffc",
  "cffffeffeffccffffdfffffdfffffdg23/ccg17/cg23/eg28/effefffeg11/dg29/dg40/ef7g23/dfffeff",
  "effffffffdfeeg50/ef6g21/efeg27/cfffffefffffff5g11/dg23/eg81/efffefffffffdg23/eg157/dg2",
  "9/dg17/cefff77g11/dg16/74eg62/6fffffeffeg11/effffffff7ffffffffeg32/eg143/7f7g27/dfffff",
  "f7ffff7g77/6f7g15/7fffffffdfeffffeffffffff5fdfffff7g11/deg14/5f5g18/eg44/efffffcfffffe",
  "fffffcf4fffff5g11/cg15/cf4g17/7g21/7g143/7fefff7g11/7f4g17/ceg34/eg962/"]

/-- Packed bitset 15 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask15 : Nat := sunMask% [
  "g19/dg17/dg29/dfdg11/eg15/efeg41/efeg31/efffffefffffff7g11/eg60/dg26/7g14/dff7g32/dg53",
  "6/dfffff5g12/7g16/77g23/7g58/dfffffddg10/ccffffdfffffdffffffdg22/ccg43/dg44/dg12/eeeg1",
  "5/dfdg38/ef7g23/dfffffffffdfffffdfecg10/ddfffffcg32/ef6eg20/6g29/5fffffcfffffffdg11/dg",
  "23/eg81/eg35/eg59/7g11/7g13/7g101/dg17/ccg11/dfffffdg15/ecg42/dg14/7fffff5g20/efffffff",
  "f7ffffffffeg32/cg167/7g12/7g82/cg41/dg107/dfffffefffffcffcffff5g11/ecg14/cfcg15/dg23/7",
  "g143/7fffff7g11/7f4fffffffff7fffffffeeg34/eg378/dffff7dg20/7fdffffffdffffffff5f7g11/df",
  "fffffdg34/7g482/"]

/-- Packed bitset 16 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask16 : Nat := sunMask% [
  "g19/efffeg13/dg29/dfdg11/eg15/efeg43/eg37/efffefff7g11/eg76/7g10/7ffffff5fffffffdff7g3",
  "0/77dg15/5g520/dffffff7ffeff7fffff7g10/5fffff77g23/7g58/dfffffccffeffeffffccffffdfffff",
  "dg29/ccg17/cg16/eeffeffeg28/dffdffdeg10/ddg29/dfdg38/ef7g21/dfdfffffffffdfffffdfecg11/",
  "dffffecg32/ef6g21/eg29/dfffffcfffffffdg11/dg23/eg67/eg13/efffeg31/eg43/7g15/7g11/7g13/",
  "7eg16/7g35/7eg41/dffffdg17/dcg11/dfffffdg15/7ddg56/7fffff4g20/effffffff7ffffffffeg32/e",
  "g143/777g34/7ffff7g19/7dg14/df7g16/dg22/6g17/7g11/7g11/5g20/eg14/5g20/eg46/eg18/cffff5",
  "g11/6cg16/4g39/7g30/7g112/77efff77fdffffffff7f4dffffffff7fffffff6eg34/eg962/"]

/-- Packed bitset 17 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask17 : Nat := sunMask% [
  "g37/df9fbddfdffeffffefcfffafcfcfffdfdfff9fdfbcdf8ffffffffdaf9fffefafbfdf9ffeefafefffdg",
  "15/bfffbfbfffag13/3fdfbf0f4fef4fffefefffaf5f5fffdfdfff1fffbfdfcffffffffb9fffffffffbf0f",
  "0fffcf6feg43/3g10/d7df7fff9fffdfdfffdbffbff7bb7f9ff33ffffffffbfbbff7d77ffff3ffd7ffffdf",
  "dg375/cafffeg19/bfffff8fffeddfffffeffaeffffff9fffbfb9ffbfefffafffffffafffbffcffeffffff",
  "f9affbeg43/dbbfb8fadfecffffefeeffafffffffdfdfff5g16/c6fcfff4aafbg12/cffcg39/9b9ffe88cf",
  "efeefeefccfeeddddfff9f9bff9bbbbcdacafffffffccfcfffc89fbf9fbfff9ffbfcfcceg14/6c3feffa2a",
  "g14/5ff3ffffffff5ef6ffd8f2af4ee6efd9fbbfffffffdd77ffffffff6f23ffe8babf4f2fffcfbaeg19/e",
  "f7fffef7g20/ddfdffeeffefffffefcdfeeg13/cdfceg10/dg11/4ffccf4efeef6eg20/afa2g17/7fcbf6f",
  "ffeff6ffeff2ffef46g10/9ffcfff2fffffffdbf9bffefaaffff2fffeff6fdff57g13/dff57g25/cff5fec",
  "cffeefcfffeg13/5fdffcff57fffffffd5f67ff6ff6ff6ffffe5f46g21/cdffffabeg14/db9fff8fffffcd",
  "ffffcefeffffdeffffffff9b9ffffbbfffffffff9f9ffffffeff8f9fffeffefffddeg13/cfe9g23/d7f8fe",
  "4g10/ef6fcffcef9ffbffbff97f8ff06fffffff8fff7ffff06fffffffcff4g29/2ag14/3fbffe2f7ffe6ff",
  "efffff2ff7f66ffffffff7ff7fcff32ffffffff3f23g13/e2ff2fcefeg21/6ff7g14/7ff7fc4cffeddffff",
  "fcdfffe6ef7edddfffffffffcdg10/ccfffff6ef7fffffffe6fffecfcf7g14/7f77ff7f77g14/5ff7fffff",
  "fffdff7ffddf7ff5df7g14/dff7ffffffff7ff7ffdd77ffff7fff5f77fffdg18/53ff6f66eg13/7fb7bfff",
  "5ffe6ff6ffffffff5fd7g13/adf02g14/4f0fffff4ffffffffeeff6g14/2f5fbbafffbg13/7fffb82ffffc",
  "6fffffefffbd6f4ff9bfdfbbbfbff8ff0ffffffffb2f2fff6f0fbf6ffffa2f2fffff5g20/b3bg28/7fffff",
  "fff3g23/3fffffffb3ffbfffbffff7ffffb3ff7g19/cff5fff2eg16/bf9ffc6a6fff7fffffeafaff6e47ff",
  "bbbbff3ff3fcfe02ffffffff2f23ffffffff2g10/cef47g14/af9ffffffbg14/bf9bffabefffeffeffffff",
  "ffeddefffddfffbbfbfffd8affffffffaf8bfffd9bffefefffaffeg385/befbfbg13/dbbfbffefffcccfff",
  "feaffbeeefffffbbfbfffffbg12/acfffffd9dfbffffff9ef9ffefeg256/6fbfff6g17/3f9ff88fdffd4ff",
  "fffeffffecfdff99ffffb7fbffcdfdffffffff90fffff4f9fffcfdffa8fdffceffff"]

/-- Packed bitset 18 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask18 : Nat := sunMask% [
  "g133/bfffbfbfffag13/3fffff6fffefefffffefffef7g11/bfffbg27/bg51/7g37/bfffffbbg16/7fffff",
  "bg411/bfffffcfffefdfffffffffeg13/9g23/cffeg56/dffffffeffeg25/5g24/eg58/9fffffceffffeff",
  "effccffffdfffffdfffff9fffbffffbg14/ccffff9g12/cg23/e6bg29/efffeffaffffffffdg11/d7g16/d",
  "g40/ef7g23/dfffeffeffffffffdfeeg52/6g23/ebg29/eg10/5g11/dffffffbg16/eag16/7g49/efcffff",
  "fffffeg13/dg181/9g28/edg17/ceg16/1g17/0eg62/6fffffeffeffffffff7ffeg274/7g39/6f7g15/7ff",
  "fbfffdffffffeffffffff5fdg17/1bg14/5f1fffffdg12/eg14/bfffffag23/efffffefffffefffffef4ff",
  "fffdfffbfbfffff1g15/ef0g17/7g21/7g62/bg52/dg21/bfffff6feg15/6f4g17/5g35/eg15/bf9ffffff",
  "bg20/efeg15/efffffffdfffbfffffff9bg16/9bg402/bg13/dfffbfffffffcfffffffffbfeg35/dfdg380",
  "/"]

/-- Packed bitset 19 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask19 : Nat := sunMask% [
  "g143/eg19/efffeg11/eg43/efffffeg77/bffbg422/bg23/bfffffffffeg10/aeg10/bg26/cffefffffff",
  "feffbg44/dfffbffeffeg49/deffbg55/9g21/efdfdfff9f9bffffffffdg18/e9fbfdfffffdffbfffeceg1",
  "6/bffffeeg36/bbffffeefffffbg37/efbbeg147/eg23/eg17/dg35/eeffffeg11/dg61/eg43/efffffdfe",
  "g143/9g28/edg17/dg35/dg11/dg29/eg15/bg20/ag50/affbffffeg21/eg23/dg17/eeffefdg11/dg17/e",
  "eg10/efffeffeg139/bg24/bg57/bg33/bfdfffeg23/eg17/efdfffffdg11/dg15/ef8fffefffffafaffff",
  "fdg60/bg76/dfffeeg16/bg18/efeffeedg17/dg21/eg13/cg501/eg17/dfffbffeg11/effbfeeffffffbf",
  "bg25/dfdfffffffffef9ffffeg280/bg25/dfff9g11/dfdg17/bfffdfdfff9fdffffffff"]

/-- Packed bitset 20 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask20 : Nat := sunMask% [
  "g37/dg23/dfdfffdfdffffffffddfdg214/dfffffffffdg11/dg35/dfdg520/dffffdg24/dg46/dg42/dff",
  "fffddg10/ddffffdfffffdg30/dg15/dfdg58/dg11/ddg10/ddg17/dg63/ddfdg15/dg16/dffdg101/dg11",
  "/dffdg35/dg17/dffdg26/dg32/dffdg200/dffdffdg17/dg14/dffdg17/dg98/dg35/dg186/dg17/dg17/",
  "dg18/dg165/dg20/dffdffdffffffffdffdg17/dg155/dg47/dg14/dffdg32/dg20/dg23/dg23/dfffffdg",
  "10/ddg16/ddg779/dffddfdg15/dfdg33/dfdg14/dfffff"]

/-- Packed bitset 21 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask21 : Nat := sunMask% [
  "g37/df9g19/bfdfdfffdfdffffffffddfdg23/bfffffbg47/dfbfdfdg13/bfdfdfffdfdg11/dg19/bfffff",
  "ffdg647/dfbffdffdg21/dfdg27/dfbg14/dg42/dfffffdg17/dfffffdg10/ddg21/bfffffff9ffffdg25/",
  "bbg15/dffbg17/bbfffffffdbffbfffffffdg25/bfffdffbg149/bg40/dg14/dg21/bg13/dg47/dg35/dff",
  "dg27/dfdg29/bg17/bg23/dg39/bfbg26/dffbg23/dff9ffdg17/dffbffbg29/dg11/dg30/bg35/bg19/dg",
  "30/bffbfdg261/bg24/bg57/bg38/bg23/9g20/dff9ffdffffffffdffdg17/bffffffffbffbg26/bg39/bg",
  "39/bg40/bg19/9g16/bffffffdg14/dffdg32/dg20/dg23/dg29/dg29/dg755/bg23/dg23/dg14/ddfdg17",
  "/bffffffffb9ffffdfffff"]

/-- Packed bitset 22 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask22 : Nat := sunMask% [
  "g120/1f89ffb7a3e21f8350f5bf42ffffff15815f1581401585449dfbe8bfaffa35915fbd89d8ffffff158",
  "140ffffff159f51fd8bc8f5f54f55e566fffffffff8f8518f00539ff071a0f2fffffffbaabe5180f055d55",
  "5d9fbd9ffffff718112f98f9affffffd9f89855fff4fd8889f190f0fff44f55802f55c4f45ffcf455f4667",
  "7fc5f55f446ffffff55ff4c55f44457fc44dffecc7fff6f75f545ddfcdcffffffddfecc55ff7455f445fdf",
  "fccf5f44f55f46455fc641f88f01580001f801815a122ffffff158000158008f58404fdfae81faf083fa32",
  "29db999ffffff158000d5fff5fffffff5808ff5f44f9588a455e46c9f8af89988889b8fdcg18/9988c8998",
  "c8c9bfbc89f8f8cbb898899ff98ffffff99a8aaddffecbf89c9ffafabfdfccfddccecddccec1f8ff4118fa",
  "49bcffc9fef86ffffff55efe4118f84998fced9ffcd1f8f8effffff998f9cffffff518f84f7ffe615af95f",
  "5cfc4ffffdf138fbff5cfe41f88f033a2b2fb809f1ff282ffffff33a2e211808055e4c499fac81f8fa2318",
  "1f0fdccdcffffff11a080d5fff4fffffff18088fff5cfffffff55c4e4df98fff18800d38850g12/d18800d",
  "1af00d18c04fffaeedfff44f18900f988bffffffff1ac00ddff64d58a05f18900f5fd5fd18925ddccecbfa",
  "afe11800c1b91fd11a00fffffff15800e11800c11840c9ffacc1f8f0f31c50c998adcffffff11800c55ff6",
  "c55800df380fcf5f55f31913dg126/1f8cf11f84511f9c511fa643ffffff1f84415fc44dff8445ffffcd1f",
  "8f497f85419f8cf9ffffff1f84415ffff5ffffffff86c1fff44fffe5675fd4651ff8ff55f444ffffff11f0",
  "0fffffff13f04033f23211f51599ffc81fff8073f322bbfabaffffff11f1f0ffffff15f131f1f8f2f5ff5f",
  "31f0a4g126/1fc8ff51c01f13c09f19ea1fffffff15c01ff1c11f13c41fbbfaff3fef3f31c11f9dc89ffff",
  "fff33e23fddffff15c09ff3d41ff5f45f11c0ff55c47f3fbef21398009b9af8f7b826g12/1398801f9f04b",
  "bfac83f9f003399f09b9f98ffffff13988057fff4179919f39840f7fcff139f25d7dcf4ffffff1181009b8",
  "f9811a00fffffff158001ffffff1184f4d9fac81f8f203181229988dcffffff99f8c8ffffff158005f1841",
  "0fffddf33a22655e4e49f88f05f801f9f80181ff002ffffff3f81081f90011ff4f5bffac83faf223fa1029",
  "fc8bcffffff3f8f005fff6f1f8f01ff8000fff44f5fc4745fc4641f98fa9d988a17941a15b00affffff159",
  "40a55911b55951fddfacaffffff35910a9db89affffff35900addfffe15900ff5908af5f44f1790fef5d46",
  "e3feaf71180f53380f511aff7ffffff1588fd55c4f5118ff79bfafd1f8ff531f1f59998fdffffff11c0f55",
  "5fffd15c0fdf190fdf7f4ff1380f755c4f53f8cf41188043388f41fa90effffff318804118804158c0499f",
  "afc9fff1575fdc499889fffffff73fa275fff64178805ff8824f5fd4fffffffddfcecdf88fcdf8888db889",
  "8d9acaaffffffd99999d98888d98cfefdfefcffafaaf98988d9899affffffd9a888ddffecdda8c9fd9888f",
  "dfdcfd988eeddcceeg122/9ffff5ff5ff39f9ff1bf1ffffffff19f1ff59f1ff5bf1ff9ffdfff9f1ff19f3f",
  "fbg11/19f1ff7ff7ff5df1ff99f9ff5ff5ff19f3ff5ff7fff88f0f1840ffb8898f3a802fffffff18200f5a",
  "f80f3a727f9fac8ff8f20f9c300f98898fffffff18040f5ff7ff58081ffc444f5f44ff180a4f5ff645fccf",
  "6ffcfcf5fc4565fe4f6ffffff5fc4465fd557dfd557dffecedfcfce7fc746dffcdeffffff5fe446ffffff5",
  "fc467ffe666fff44f5fc466ffe6661f89f413850057cfd511f102ffffff11a100518f0055c5f69bfbca1f8",
  "f00318500f9e9d8fffffff1810255ff64159513f18124f5ff4f11812f77e7661f9ff51582211b823f11a20",
  "2ffffff1186f0b3a22211860499fac89f8f0075c744998af8ffffff118200dfffecf78281f18208f5ff4f1",
  "18af4f5c6e6g120/5fcef411881833aa3255ec46ffffff118c20138840ffffff99fac81f8f803f8900999b",
  "d9ffffff51f91855ff65fffffff3aa2ffdfcff1988a455dc64"]

/-- Packed bitset 23 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask23 : Nat := sunMask% [
  "g120/1f89ff37a362178150f5bf42ffffff15815f1581401585449dfbc8bfaffa35915f9d89d8ffffff158",
  "140ffffff159f51fd89c8f5f54f55c566ffffffdff8f8518f00539ff051a0f2fffffffbaaba5180f055d55",
  "5d9fbd9ffffff718112d98f9affffffd9f89855fff4fd8889f190f0fff44f51802f55c4f45ffcf455f4465",
  "7f45f55f446ffffff55ff4455f44455f444ddfecc7fff6f75f545ddfcdcffffffddfccc55ff7455f445fdf",
  "fccf5f44f55f46455f4641f88f01580001f801015a102ffffff158000158000f58404fdfac81f8f0037a32",
  "29d9999ffffff15800055ff75fffffff5800ff5f44f15802455c4649f88f89988889b8f98g18/998888998",
  "c8c99fbc89f8f88b9898899ff98ffffff99888addffec9d8989fbafabfdfccfddccecddccec1f8ff4118f8",
  "49b8ffc1faf86ffffff55cfc4118f84998f8e99ffcd1f8f86ffffff998f9cffffff118f84f7ffe6158f95f",
  "5cfc4ffffdf118fbff5cfe41f88f033a2b2f3809f1ff082ffffff33a2a211808055c4c499fac81f8f82318",
  "1f0fdccdcffffff11808055fff4fffffff18080fff5cfffffff55c4e4df98ffd18800d38810g12/d18800d",
  "18f00d18c04fbfaeadfff44f18900f9889ffffffff18800d5ff64d58801f18900f5fd5fd18925ddccec3fa",
  "afe11800c1391fd11a00fffffff11800e11800c11840c9ffacc1f8f0f31810c99889cffffff11800c55ff6",
  "c15800df180fcf5f55f11913dg126/1f8cf11f84511f94511fa443ffffff1f84415fc445ff8445ffffc91f",
  "8f413f85419f8cf9ffffff1f84415ffff5ffffffff8441fff44fff85675fd4651ff8ff55f444ffffff11f0",
  "0fffffff11f00033f23211f51599ffc81fff0033f322bbfabaffffff11f1f0ffffff15f111f1f0f2f5ff5f",
  "11f024g126/1fc8ff11c01f13c01f11e01fffffff11c01ff1c11f11c41fbbfaff3fef3f31c11f99c89ffff",
  "fff33e23fddffff15c01ff1d01ff5f45f11c0ff55c47f3fbaf21398009b98f8f3b802g12/1398001f9f049",
  "bfac81f9f003399f09b9f98ffffff13980057fff4179911f39800f7fcff139f2557dcf4ffffff1181009b8",
  "f9811a00fffffff118001ffffff1184f499fac81f8f00318102998898ffffff99f888ffffff158001f1801",
  "0fffddf33a22655c4641f88f01f801f1f80101ff002ffffff1f81001f90011ff4f59ffac83faf223f81029",
  "f8898ffffff1f8f005fff6f1f8f01ff8000fff44f5fc4745fc4641f98fa9d988a17901a15b00affffff159",
  "00a15911b15951f9dfacaffffff35910a9d989affffff15900addfffe15900bf5900af5f44f1590fef5d46",
  "e3faaf71180f51380f511aff7ffffff1180f555c4f5118ff799fafd1f8ff531f1f59998fdffffff1180f55",
  "5fff51580f5f190f5f5f4ff1180f755c4f51f88f41188041388f41fa906ffffff118804118804118c0499f",
  "afc1fff1575fd4499889fffffff33fa275fff64158805ff8804f5fd4fffffffddfcecdf88f8df8888db889",
  "8d9a88affffffd99999d98888d98cfeddfefcffafaaf98988d9899affffffd98888ddffecdd8889f99888f",
  "dfdcfd988aeddcceeg122/9ffff5df5ff39f1ff1bf1ffffffff19f1ff19f1ff19f1ff9ffdfff9f1ff19f1f",
  "fbg11/19f1ff5ff7ff59f1ff99f9ff5ff5ff19f3ff5df7fff88f0f1800ffb8898f1a002fffffff18000f18",
  "f00f3a727f9fac8ff8f00f18100f98898fffffff18000f5ff7ff58001ffc444f5f44ff18024f5ff645fccf",
  "6dfcfcf5fc4565fe4f6ffffff5fc4465fd5575fd557dffecedfcfce7fc546dffcdeffffff5fc446ffffff5",
  "fc447ffe666fff44f5fc466ffe6661f89f011810057cf5511f102ffffff118100118f0055c5f699fbca1f8",
  "f00318100f98998fffffff1810255ff64159113f18120f5ff4f11812f77e7661f9bf111820113821f11a20",
  "2ffffff1182f033a22211860499fac81f8f0075c744998af8ffffff118200dfffecf58201f18200f5ff4f1",
  "182f4f5c666g120/5fccf411881033aa3255ec46ffffff118800118800ffffff99fac81f8f003f89009999",
  "99ffffff11f91055ff65fffffff3aa2ffdfcff11882455dc64"]

/-- Packed bitset 24 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask24 : Nat := sunMask% [
  "g134/dffdg16/7fffcff4fff5f7g11/eg32/df75g15/7feg138/7ffd7g14/5ff6cddfffdf7fff4fffeecg2",
  "4/ddg10/ddfcedg12/55f77d5fff6g13/5fdd7dg16/75d5ff7ff5f4f5fffeeedfffecg19/7f777g15/ceff",
  "fffffdffffc5ff46g133/9bdffdg16/e6bbcff4ffeffedbfffdbfafeeg18/7bfff7ffffff7faff7ffcfedf",
  "fffff1g42/bfffa9dcff8ffeff49ffff8bfeg41/cffdg12/5g18/bfffbg13/9ffeff9fffcfffffffffaeef",
  "ffffeg19/9fdfffffffffdfeedfff9e9fffffffdfbfdfffceg15/d3fdg13/7fb3fffff7fffecfdfffeecg2",
  "5/7d57fffffffff8cedg13/7f13dg138/9fff73g16/73ffdf7g11/efff9f6dg18/1f9f73g14/dfe9g12/5f",
  "ff6g32/3ff64ffff36f5f5f5d9ffecffffa6g18/73f3f7fffffff7f777g12/71f0bg139/93d1g15/7fe7ff",
  "1cf3ff7e6g32/77f33fffffff55cfffffdcbfffffff55f4ff5fff7g13/9bdbg20/93ffbfffffffbbfaefbf",
  "ff2g20/7bfbffffffff79f7g13/13ff3fdffcg33/5fb79fffffff5edfed9fbf99f8g21/bbfbfbffffff558",
  "dffffedfdffffff77fbbeffedg14/dff77g21/df77g40/77g14/dfffffffff5ff77g19/bfffbbg19/7ff7b",
  "f7f7fffffbfbg45/bffffffff37fffffff77g14/3f1g20/ddcffff5ffff9bffff9f9g21/bff3ffffffffd5",
  "c4ffffdcffffffffb3f2ffffddg38/bbffbffffffffbffffbfff3g19/73ff3fffffff77afffffag33/dff9",
  "g20/dbefbfffecfffffeffffefag19/dbf9bfffffffdfeceffffaaffffffffbf8ffdffcg273/1g11/7f7f7",
  "fffbffffff33g19/1f1f3fffffffdfdf9fffffdfffffff1f1bdg157/5fbffd5dff0f7e7f6dffbffff8ff0g",
  "19/5b1f3ffffff559ff3ff9dfdffffff57f9ff7fe7g254/37fbf3g13/5fffc93fff1ffffff9dfaf8bffff3",
  "g18/59fbfbg13/bfaffffffff19fcfd5ffeff"]

/-- Packed bitset 25 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask25 : Nat := sunMask% [
  "g158/effefff5g13/eg337/5fffff5f4fffffeeefffffeg19/7f7g17/deg16/4eg134/bg20/eefbefffffe",
  "ffefbffffffeg22/bg12/efffffefeg54/bfffffbg11/bg97/9fffff9g13/aeg26/9fdfffffffffdfeefff",
  "ffeffffffffdfffffffceg16/3g17/bbg17/eg28/5g175/bg17/bg16/eg30/bg16/eg17/eg32/bfffeffff",
  "fefffffff9fffefffffeg19/bfbg27/9fbg143/1g17/effffefffffe6g35/3g17/eg11/dg21/bfbg24/bff",
  "ffffffbfbffffffbg23/bffffffff7g17/bffbffffeg33/7fbfffffffff7edfefbfbfbffeg22/bfbfbffff",
  "fff7edffffeg17/edg17/7g120/bbg19/7fffbfff7fffffbfbg45/bg33/3f1g27/5fffffbg31/3ffffffff",
  "f5f4fffffcg17/dg42/bg17/bg20/3ffbffffffff7g43/9g21/befffffecg10/eg22/bf9bfffffffffeeef",
  "fffafffffffffbfffffffcg273/1g11/7f7g12/bbg19/1f1fbfffffffdfdg15/9f9g159/5fbfffdfffaf7e",
  "7fefffbffffeffag19/7f3fbfffffff5fffffffdg17/7g362/"]

/-- Packed bitset 26 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask26 : Nat := sunMask% [
  "g161/dfffdg49/dg159/dg15/dfffeddfffdfffffcfffefcg39/dg14/ddfffddg258/bfffdg16/eefbfffc",
  "fffffefbg50/eg54/b9ffff9fffffdfffff9bg59/dg140/bfdg27/cfdfffeg205/bg34/effffffdg58/eg3",
  "2/bfffeffffbefffffffbfffcfffffeg49/9fbbg142/9g21/9g71/dfdg21/bfbg20/9bffbffffffffbfbff",
  "bfffbg49/9bffbg42/bg11/efbfffbbg57/bg143/bg24/bfffffffffbg47/bg33/bf9g21/dg11/bg43/cff",
  "fffeg17/dg56/bfffbg76/9g20/dbfffffffdfffffeffffffbg31/dffceffffafffffffffbfffffffeg273",
  "/9g19/bg57/9f9fdg167/8fffffefffbfffffff8g51/9g368/"]

/-- Packed bitset 27 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask27 : Nat := sunMask% [
  "g161/efffdg13/eg53/eg520/eefffffeffeffeffffffffag41/efeg54/afffffaffeffefffffag44/eg52",
  "/9ffeff9fffefffffffffaeefffffeg19/9fdg17/9effffffffdfffffffceg16/bg18/bg17/eg28/dg210/",
  "efffbg23/bg19/eg17/eg32/bffeeffffbefffffffbffeeffffbeg19/bfbg27/dfeg143/9g28/eg36/bg17",
  "/dg11/dg45/bffbffffffffbfaefffffbg23/bg26/bffbffffcg33/dg11/deffefbfffbffag22/bfffbg14",
  "/eg13/beffeg139/bbg23/bfffffffffbg47/bg33/bf9g33/bg31/bg17/efffffffffbfafffffdg39/bffb",
  "g17/bg20/bffbg52/9g21/bffbffffdg10/eg22/bf9bg16/afffffffffbf8fffffcg273/9g26/bg20/9f9f",
  "bg25/9f9g159/dfbfffdfffaffeffefffbffffaffag20/bbfbg14/bdg11/9ffffeg363/"]

/-- Packed bitset 28 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask28 : Nat := sunMask% [
  "g165/dg209/dg15/dffffdg10/efffefeg36/dffdg14/ddffffdg257/9g23/bffffeffeffeffffffbffffe",
  "g32/afffffefffffffff9g42/bffffbffffaffeffefffffebfeg41/eg34/bfffbg13/bg69/bg270/9ffffb",
  "g38/bg44/bg12/dg36/bffffffffbefffdfffbfffefffffeg49/9f8bg139/bff9g95/dg20/bbfbg20/9fff",
  "bffffffffbfbffbfffbg33/bg15/9bffbg38/dg12/effefbffff9fag33/dfafffffeg13/beffeg15/dg95/",
  "dg23/bfffbg24/bfffffffffbg47/bffffffffbg24/bf9g20/dg12/bffffdfbg33/dfecfffffefffffffff",
  "bfafffffdg38/bfffbg13/bfffbg76/9g20/dfffbffffdg10/efbg33/ecfffffabffffffffbffffdffcg27",
  "3/9g77/9f9g169/affeffefffbffffaffag32/bffbffbg12/9g260/bffbfbg18/9ffffbfffffffffbffbff",
  "ffbg37/bfaffffffff99feffffffff"]

/-- Packed bitset 29 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask29 : Nat := sunMask% [
  "g153/dfffffffdfffdg23/dfdg23/dg147/efefffffffffdfffffeefffffffddfffedfffedffffecfffeec",
  "g13/dfcfeg18/dffdedg12/ddfffddfffeeg240/9ffffcffffffbbfffdbfefeeffffffdfffee9fefecffef",
  "eefbffefbfeffefffffffbbg23/afffffffefffffff9fffffffefeefffdfcfffffffbg17/bfbfabfeff8fd",
  "effcfbfbfcbfeffafffffffdfdfcg47/eg360/dg11/9g33/efffffeg13/bg47/dfffefdffeg17/eeg12/ef",
  "ffffefffdfdffffecfffffefffffffffefeg39/dg140/bff9fffbfbg27/bfbg56/b9f9ffffefffbg11/bbf",
  "bfffffeeg13/9fffafffffeffbffffbfffbg31/dfbg15/9bffbg25/bbafffffffffddffbbffffffffeffcf",
  "bffff9fffb9fffffffdfffcg18/dfag19/bfffefff9ffffbffffff9fffbbg16/bbbfffbbg24/bg41/dffff",
  "fdfffff9ff8faffffffbffdbg23/bbfdfdfffffaeg16/cfeg18/dffceffffaffffffff9ffffffffceefffe",
  "fffffffffbf9ffffag15/dfeg10/bffffdg14/8g22/ecfffffefffffffffbfbffffecfffffffeg14/effeg",
  "10/bffffffeffeffefbfffebfffbg33/efffffffbg18/eg13/bf9bbfbfebaffffffdffdffdfefbffffdfff",
  "ffefcffefbag30/dfecfdfffabfffffffdbffffdffcg245/bg11/9bdffffbffffffff9fbbffffffdffffff",
  "fbfbg15/bg24/bg16/9f9fdg129/bfeg17/ag14/eff8fdedfeffffffffeff8fffffffdf9fcg21/dfffffbf",
  "ffffffffdfbfffffffeg240/dffefcffffffbffffbfffffeg11/e9ffff8g12/9ffff9fffffffdfff9g27/e",
  "ffffffffbffffffffcfe"]

/-- Packed bitset 30 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask30 : Nat := sunMask% [
  "g153/dfffffffdfffdg49/dg159/dg15/dfffeg11/cfffefcg39/dg14/ddfffddg262/dg23/cffffeefbff",
  "eg47/eg511/9g33/efffffeg61/dfffeg36/efffffeg11/cfffffeg51/dg140/bff9g33/bfbg57/dfdg20/",
  "bffbg20/9fffbfffffeg61/9bg45/bg11/efbg202/bfffbg24/bfffffffffbg47/bffffffffbg26/9g20/d",
  "g12/bg43/cfffffeg17/dg51/bg50/bg34/dg20/dffffffffdfffffeg38/dffcfffffabfffffffdbffffff",
  "feg273/9g19/bg57/9fdfdg167/8fffffeg11/cg49/dfbg368/"]

/-- Packed bitset 31 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask31 : Nat := sunMask% [
  "g153/dfffffffdfffdg209/dg15/dg15/cfffefcg36/dffdfdg12/ddfffddg257/bffffdg18/bffffcffef",
  "feffffffbfeffeg32/ag15/9fffffffeg34/bfbffbffff8ffeffcfbfbfdbfeg435/9g101/dg46/efffdfdf",
  "ffffcfffffeg51/dg140/bff9g35/bg56/bff9g20/bbfbg20/9fffbffffffffbffffbfffbg33/bg15/9bff",
  "bg38/dg12/effcfbffff9g35/dfag19/bfffeg15/dg95/dfffffdg17/bfffbg34/bg47/bffffffffbg24/b",
  "f9g20/dg12/bffffdg37/ecfffffefffffffffbfbffffecg43/efffffffbfffebfffbg33/eg42/9g17/dff",
  "dfffbg15/efbg31/dfecfffffabfffffffdfffffdffcg273/9ffbg16/bg57/9fdfdg167/8ffeffefffffff",
  "feff8g33/dg15/dfbg260/bffffbg18/9ffff8g12/9ffff9g39/effffffffbg11/"]

/-- Packed bitset 32 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask32 : Nat := sunMask% [
  "g153/dfffffffdfffdg23/dfdg199/dg21/dg13/dg22/dffdg14/ddfffdg246/9g17/bg17/9ffffdg50/bg",
  "15/9g491/dg65/bg47/dfffffdg52/dg205/bfbg29/bg57/9f9g44/dg53/dg17/dg42/dg22/dffffdfffff",
  "ffdfffdg18/dg29/dg35/bg29/bg47/dfffffbffbfbg45/bg47/bffffffffbg31/bg15/dg17/dg14/9g23/",
  "dg15/bfbfffffdg102/bg41/bbfffffffffdg59/dfdfffbbg262/bg27/9fbfffffffdfffffffffbg40/bg1",
  "6/9fdfdg167/9fdg15/dg11/dg37/dg250/dffffdg30/9ffff9g12/dffffdg11/9g36/bg11/"]

/-- Packed bitset 33 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask33 : Nat := sunMask% [
  "g123/9g29/9fffdfdfafdfdfefffbfafffffafdf9fffdf9fbfffffffdfffefffffffdfffbfffffbfffffff",
  "dfffeg126/dg14/dfffffefffffffffdffffddfdffdffffffffefffffffffdfdffddfdffffffffddfeffff",
  "ffffdffdfffffffffdffffddffffdg247/affeffffff9fefffbfefbeg12/bffffe9faffedfffffffffbeff",
  "ffff9fbfbg12/effffff9fbg15/9fafbfffefffdfecfeg25/bfaffbdfbbadfedfe9bfafaffafbafffffffd",
  "fdg27/baafbfffdffffffffdffcffdfb9ffffffffdbe9fbg13/bfabfffffbefffffffffafefffffefbbdff",
  "fffdg10/ecfeffffffdfaaffffebbbfffdfffba9bfdfecffffaafffffffffbf9ffffaebffffffffdffbffd",
  "f9bg10/afeffafbff9edbef9bg10/dfdg15/baafffdfdfff9bdbg127/dffcffffffffdffdffffbeg11/eff",
  "dffdfffffeg10/bfffffbdffdfbdffffffffdffdg17/efffffcffffffffdffcff9ff8g27/bf8ffbffbbe9f",
  "fdbf9bfffeffffbefbfbbefbffbfffffffddfdfefffffffffbfffbfffffdffffb9f8bg127/9febffffffff",
  "dfebffbfebg11/bfffffdff9fedffbffbffffefffbfe9ff9ff9g10/efffffffff9feg15/9fe9ffdfffffbf",
  "bg17/babg13/9ff9bf9fbfbfbbfaffffbfbffffdg28/b9g11/cff9bbfbfdffcg20/bbffbffffffffdg10/9",
  "9affedbffffffaffebbafbe99bfffffffffddfffeffffff9dafffffefffffffffbfafbedfefffdfeffffff",
  "fffdg40/effeffefffffedg13/efffffffffdfefffffefffffffffdfeffedfeg15/bfffbbfffefeg10/bff",
  "ffffbffffbffffbfbfffffffffbbag15/effffffffbffafffffbfbfffeg11/effbfeaffffffffbbe9ffbba",
  "g15/ddfdff99afff9bfbfffffffffdfdff9bb9g10/eeffffffff9de8fffbbafffffeffbbaaffffecffbfbd",
  "g14/bfbbbffffffffdffbf9df9bfffffffdfffffffffbffdfdffddg22/dffdffffbbfffdfdg11/dffdfa8g",
  "11/9bffbaebffffffffbf9bfdff9bg15/afbffbe9bfffbbffffffffdfecg10/a8ffffbabfffffffdba8ffd",
  "fecg135/bffbffbffbffffffff9ffbfffffbfffffbffbg11/bffbg26/dg17/9ffbfffffffffbbfbfffffff",
  "feffffbffbafffffff9fabffdffbffbafbffffefaffafbef9ebbeg13/dfdfffffffffda8fbffeefffdfdff",
  "f9a8beg128/abfeffffffdfefffbffbfafffffffdf9bfddffbaffeffebffffaffafbabdbdbbfffbfbfffff",
  "ffffdfeffffff9dbffbffbfbffdffff9fa9ffffeg243/dffefeffffffbffbfbfffffefffffff9ffff9ffdf",
  "affffff9bfafafffffbbffffe99fffbffffffddfdfeg13/bfafffdfcff99fcffdfffff"]

/-- Packed bitset 34 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask34 : Nat := sunMask% [
  "g161/efffdfeg11/efffffffffdg43/eg498/dg28/effeffeg10/beffffff9fbfbg37/9fffbg38/bffffff",
  "fffaffeffeffffffffeg10/dg29/baffbg12/dg36/bffbffffffeg17/efffffffffdg11/dg11/efffffbbb",
  "fffffffff9bffffcg17/bffffaebg11/bg33/bg12/dg29/dbg139/dffdffffbeg11/eg11/eg10/bg21/dg2",
  "0/efffffeffffffffdg36/bg13/dg12/befffffffbffbfffffffdffdg21/dfffffdfcg140/dffbffbffbg2",
  "2/eg45/dg17/dffdffdg26/eg18/bg17/bg49/dbffbfdffcg20/bbg11/dg11/deg11/afffffffffddg10/d",
  "dg10/ddffffffeg13/beffeg15/dg53/dg41/dg27/bbg16/bffffffbg57/bg33/bf9ffbbg49/dg23/efffb",
  "faffffffffbbfafffffdg20/bfffbg35/bg39/bg36/9fffbeg10/bfbbfffffbg15/efbg10/bffffffffdff",
  "dg11/efffffabffffffffbf8ffdffcg261/bffbbfffffff9g24/bfbg20/dfdfffffffffdfdg15/9f9bg150",
  "/afffffffdfbfffffffaffeffeffffffffaffafffffffffbfbg19/dffffffbfffffffffdff9ffffeg258/b",
  "fbg13/dfffffffffbg17/bffffff99fffbffffffddfdg15/bfbfffdfdff99fdffdfffff"]

/-- Packed bitset 35 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask35 : Nat := sunMask% [
  "g153/dg35/dg185/dfffffefffffffffdffffdg14/eg15/dfdg20/dffdg14/ddffffdg257/9g23/bffffef",
  "feffedg10/effffffffbg23/bg15/9g42/bfbffbffffaffedfebbfbfefffffafffffffdg29/babfbg15/dg",
  "15/bfffbg13/bffbfffffbeg11/efffffeg40/bbg10/bg22/9ffffaebffffffffdffbg16/afeg13/dbg40/",
  "dfdbg139/dffdffffbeg11/eg11/eg10/bg42/eg14/dg36/bffffffffbefffdffdbfffefffffeg49/9f8bg",
  "142/bfffffbg26/bffbg14/bff9g38/bff9g29/eg14/9fffbfffffffbbfbffffffbg33/bg15/9bffbfdffc",
  "g20/bbg11/dg12/effedbffffffbg10/dg22/ddafffffeg13/beffeg15/dg95/dfffffdg17/bfffbg17/bf",
  "fffffbfffffffffbg47/bg33/bf9ffffag15/dg11/dbg18/bdg20/ddecfffffefffffffffbfaffffecg20/",
  "bfbfbg35/bg39/bg40/bg13/dffdfffbg17/bg33/ecfffffabfffffffdbffffdffcg261/bffbbfffffff9f",
  "bg61/bg13/9f9bg150/bfffffffff9bfffffbbg14/bfbbfffffffffbg21/dbfffffbg12/9g260/bffbfbff",
  "fffefffffffdffff9ffffaffffff9ffbfffffffbffffffb9fffbg25/bfaffffffffbbfeffffffff"]

/-- Packed bitset 36 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask36 : Nat := sunMask% [
  "g157/dfdfbfdg15/bfdfdfffdfdg31/bfffffffdg167/dfdffdg20/dffddfdffffffffddg28/ddffffdg40",
  "2/dfbfbfffdg13/bfffffffdg29/bfbfbg15/dg14/dbf9fbg22/bg22/dfffffdg11/dg17/bfbfffffffbf9",
  "g28/bg16/dffbg15/bfbffdfffffdbg10/dg29/dffbg190/dg14/dg35/dffdg44/dffdg32/dffdg27/dfdg",
  "140/dffbffbffbg17/dff9ffdg17/dff9ff9g41/dffdg25/bbbg16/9ffffbg13/bg49/dbffbfdffdg20/bf",
  "ffbg20/bbg11/bfffffffffbbbg39/bfffbg19/dg53/dg41/dfffffdg21/bg24/bg57/bfbg33/9ffbg23/d",
  "g20/dff9ffdg29/bffffffffbffbfffffdg20/bfbg37/bfffffffdg31/bg40/bbg18/9bg15/bfbffffdfff",
  "fbbffffffffdffdg26/dff9ffdffdg500/bffbg15/dg18/bffffdfdfffffbg28/bfffffffff9ff9g260/bf",
  "fbg23/dg26/99g10/ddfdg15/bfbffffffff99fdffdfffff"]

/-- Packed bitset 37 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask37 : Nat := sunMask% [
  "g159/dg21/dfffffdfdg201/dffffdffdffdg23/ddfdg20/dffdg14/ddg252/ag15/bfeg15/bfffffdfeg1",
  "4/effffffdfbg21/dg17/9fefffffeffffffffeg25/bfbffbffbfbfffdg12/bafffffffdg29/bfbfbg15/d",
  "g33/bfebfffffbg18/eg33/eg15/bfbfffffcffffag17/aefffffffffdffbffff9g16/bfbff9effef9g41/",
  "9fdbg148/eg11/efffffdfffffeg20/dffdg29/eg14/dffdg33/bf9g11/dg12/beg48/b9f8bg129/eg15/b",
  "febg17/dffdfedg16/efff9ff9g20/dg17/9fe9ffdfffffffbg17/bebg13/9ff9bg15/bfbg49/9bffbfdff",
  "cg20/bfffbg21/eg11/bffefbaffebbbg23/efffffeg11/efbeffefffffeg56/efffffedg31/efffffffff",
  "dfefffdfeg68/ag33/bg22/eg17/ag15/dfffffdfeg21/dfb9g20/dffdffffbag10/eeffffecffffbg15/b",
  "fbg13/bf9ffbbg17/bfffffffdg23/dffdffffbg18/dg21/beebg10/dffdff9bg17/bffbg30/ecfffffabf",
  "ffffffdfe8ffdfecg153/bffbg26/bg29/dg17/9ffbg12/bg13/bffbafffffff9fabfffffffffeg11/bfbe",
  "fdeffeg26/efffffeefffffffff9e8beg128/bg15/bffbg11/9bfdfffbg15/bfbg32/dffffffbfffffffff",
  "9ff9g253/eg30/9ffdg25/e9g32/affffffff9ffcffdfffff"]

/-- Packed bitset 38 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask38 : Nat := sunMask% [
  "g123/dg27/dfddffffdg21/dffdffdfdg175/eg16/dfffffffddffdfdffdffffffdeffffdefffffffdffff",
  "fdfdfeg13/dfffedffdg14/ddg130/bfbag32/9ff8faffecffffffffdfff9effeffab9fffeg20/effbg12/",
  "ddfdfedfeeff9fag15/9feffeg12/9ffffeffefffdfffffbffffeffffffffbffeg17/edfaffffffffeffff",
  "ff9fffffffeffeffedfeg25/bfbffbff9faffedfefbfbfebfffbafffffffdfffeg25/babbag15/dfeg31/b",
  "ff9fffffbag11/efffffeffffdag23/eg10/bbfffffffbffbffffffeffaag15/9ae9ffffffffdff9ffff9f",
  "ffdfddffffadefffffff9ffdff9fffeg13/dg23/9fdbg127/dffdg14/9faeffffffffdffcfffffcfffffeg",
  "20/bfbcg14/dg13/aeg14/dfffff9ff8g26/dbf8ffbffabafdfdff9bfffefffffafffffbfffefeg23/bg12",
  "/b9f8bg127/dfeg15/9febdg16/dfffffddfbffbg10/efdfbff9g38/9ff9ffdfefffbg20/eg14/9ff8bfff",
  "ffdfbbffffffff9ffbg22/dfffffdg17/9bffbfdffdg20/ddefffffffffddg12/effedffffedffffffdeff",
  "ffdg22/dfefffffeg14/effefffdfeffeg12/9ffadag10/dfbffffffffdffbffffebffffeffafffbffffeg",
  "12/dg13/affbffffffdffcffdfeffebffbfbg28/bg16/bfeg11/afffbbag27/bbeffffffbffbfffffffeff",
  "eg15/ddag15/dffcffffffffdbffffdffffffdfffff9b9g15/dffffdffdfffbbafffffffffbfeffffecffb",
  "faffeg12/9fafdg11/9f9fffbeffefde9bfffeg10/debbbg15/dffffedfefffffbfbg13/dffffefffafeg1",
  "2/dfaebfffffffdffddfdff8bg10/efeffffbafbffdg19/dffffedfacfbffbabfffffffdff9fedfecg245/",
  "bfbg13/bfbbbfffffff9fbbfffffffffeffffbffdffffffffdefdg20/dffffffafffffeg10/9f9bg129/b9",
  "g17/bbbfffffffff99fffffbbfdg14/9bg25/dfffffffdffffbbfffffffffdfbg248/dg17/dfeffeffffff",
  "fffcff9ffcfag12/9fffdbffafdabfbbfbg12/dg13/beffffffffbffafedffffe"]

/-- Packed bitset 39 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask39 : Nat := sunMask% [
  "g123/dg29/dg35/dg201/dffffdg30/dfdg15/dffffdffdg14/ddg250/9fag15/bfeffeg12/bffffeffeg1",
  "4/effffffffbg23/bg15/9fffffffefffffedfeg25/bfbfffffffaffedfefbfbfefffffafffffffdg30/eg",
  "18/dg33/bffbfffffbeg11/efffffeg29/eg10/bbfffffffbffbg247/dffdg16/aeg23/eg20/bfbdg14/dg",
  "13/eeg14/dfffffdffcg29/dfffffffefffdfffffffefffffeg51/cg130/eg18/bg29/bg14/bff9g38/bff",
  "9ffffffffbg20/eg14/9fffbffffffffbffffffffbg25/dfffffdg17/9bffbg27/eg10/dg12/effeg19/dg",
  "22/dfeg20/effefffdfeg50/efffffeg24/dg13/efffffffffdfffffdfefffbffbfbg28/bg16/bg47/bfff",
  "fffffbg13/eg17/ag15/dg12/bg17/bb9g15/dffffdffdfffffefffffffffbfeffffecffbfeffeg12/bfeg",
  "13/bfbfffbefffffffbfffeg35/effefffffffbg40/ebg10/dffdfffbg10/effffffbg25/dfffffffecfff",
  "ffabfffffffdfffffdffcg245/bg15/bg11/9fbg10/eg40/dffffffafffffeg10/9f9g130/bbg30/bfffff",
  "bg17/bg26/dfffffffdffffbg10/dfbg248/dg22/eg12/9ffffag17/bg11/bg27/effffffffbffefffffff",
  "f"]

/-- Packed bitset 40 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask40 : Nat := sunMask% [
  "g153/dg35/dg192/dffffffffdg14/dfffffdg14/dg17/dffffdffdg14/ddg166/dg30/dg40/ddfdg10/bg",
  "15/9g17/9g17/bg13/bg21/dg17/9g509/dfbg45/bfbdg14/dg29/dg266/bdg28/bg14/bff9g41/9g44/df",
  "ffffffffdg11/dg31/dg17/dg30/dg11/dg22/dg12/dg22/dg65/bg29/bg17/dg23/dg16/bg28/bg16/bg4",
  "7/bffffffffbg29/ddbg15/dg12/bffffdg12/9b9g15/dffffdffdg15/bfffffffdg20/9fffdg11/bfdg29",
  "/bg23/dfffffffffbg13/dg27/bg10/dfffffbbg18/bg33/dfffffbbg16/dg273/9fbg15/bg35/dg23/9g1",
  "32/bg38/bfdg41/dg23/dg268/dg17/9ffffbg12/9ffffbg11/bg36/bg11/"]

/-- Packed bitset 41 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask41 : Nat := sunMask% [
  "g159/dg21/dfffffdfdg201/dffffdffdg27/dg17/dffffdffdg14/ddg132/bg33/9ff9fbffecg12/beffe",
  "fffb9fffeg36/ddfdfeffeeffffag15/9feg15/bfffffffeg23/bg21/dg17/9fffffffeffffffffeg25/bf",
  "bfffffbfafffdg12/bafffffffdfffeg25/bbbbbg15/dg33/bffbfffffbag17/efffffbg43/bg12/ag16/d",
  "eg10/dffbffff9g21/9fffffbfffeg13/dg23/9fdbg145/bfag12/efffffdfffffeg20/bfbdg28/aeg51/b",
  "ffffbfffbag17/afffffbfffffeg37/9ffbg129/eg15/9febg17/dfffffdg16/efffbff9g38/9ff9ffdg41",
  "/9ff9bg17/bffbg28/dg17/9bffbg27/eg23/eg17/eg29/efffffeg14/effefffffeg56/eg11/eg12/dg13",
  "/efffffffffdfffffdfeg37/bg30/afffbbag27/bffffffffbffbg10/eg15/dfag15/dffdg28/b9g20/dff",
  "dffffbag11/effffecffffag15/9fbg13/bf9fffbfffeg21/bbbg15/dfffffdfefffffbfbg13/dg23/dfef",
  "bg10/dffdff9bg17/bffbg22/dfffffffecfffffabfffffffdff9ffdfecg247/bg13/bfffbfffffff9fbg1",
  "0/eg16/deg29/efffffeg10/9fbg130/bg18/bbg10/9bfffffbg44/dfffffffdffffbg10/dg286/9ffdfeg",
  "20/bffebfbbg14/dg14/effffffffbffaffdfffff"]

/-- Packed bitset 42 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask42 : Nat := sunMask% [
  "g189/dg192/dfffffffddffffdfffffffffdg20/dg17/dffffdffdg14/ddg132/bg33/9ffbfbfffdg12/bf",
  "fffffbb9g40/ddfdg10/bg15/9g17/9g17/bg13/bg21/dg17/9g42/bfbfffffffbg16/bbg37/bfbbbg396/",
  "bfbg12/dg32/bfbdg80/dg227/dffbdg23/dg19/bff9g86/dfffffffffdg11/dg31/dg17/dg30/dg10/ddg",
  "29/dfffffdg22/dg47/9fffdg13/bffffffffdffffffffbfffffffbfffbg17/dg23/dffdg42/bg34/bbbg2",
  "7/bbfffffffbffbg26/dfbg15/dg17/dg13/b9g20/dffdg23/dg20/9fffdg11/bfffffbfffffdg17/dfbbg",
  "16/dfffffdfffffffffbg37/dfffbfffffffdffdffdffbbg18/bffffdg19/dfffffdffdfffffbbfffffffd",
  "ff9fffffdg247/bg13/bfbfbfffffff9fbg27/dg23/dg23/9g132/bg19/bg10/dbfffffbffdg41/dffffff",
  "fdg15/dg283/dfffffffbg17/bffbffbfffbfbg48/"]

/-- Packed bitset 43 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask43 : Nat := sunMask% [
  "99b999c8aaafffffff99b99bccedfdaefbbefca888g13/ce98ca8f8c8fcfdfd8faf88ccecccg12/88b899g",
  "13/aaa8faffc98aff888fff99ffffdceaff9f9efffeefffdf9bff999fffffffff99baff8c8fff89aafffa8",
  "effccg13/efff89g12/effadf99f8c8b8f8c8d9f9d998a8ca9899cd9acfccfc88c8g13/d8fc8beffc8dcdc",
  "dc9f8ac8dcfcccg12/9f88c9g12/da8fcff88f8f9d999fffffffd9bf9f98898f9a888ffc8a8f9cc89fffff",
  "fffccf8fb8f8cf9a989f9a898fdccecg13/9f888g13/da8a8g121/af988fcfcccfffcccf9fa88f8f898f8f",
  "8c8fff88ff8fc9afffffffffabafafffcf8f989f8fc88fcfcccg13/8f888g13/cf8a8g121/8cb8f8a8b8f8",
  "efbffa98b8fa88b9f998b8fcfdb9f98cf9fcfffffffebbfaa8f8ff88f8f88bbaf8ccfdfcg12/88f8fdg12/",
  "cabaff888f888fcf88d99f99b8af8b88af8998cfccfc8ff8fccf88fffffffc8f88b9ffddfffffffb9fb9cc",
  "cfccg12/888ff9g12/cf8f8f8c8aca8c8f8accae8a9eabcacccfcd8c8a8cfd9f99g13/dcb88bdfbd9fc9a9",
  "cffffffcceeccg12/8eaa89g12/ee8a8fa8f88f88f8cfffffffdefccf88f98f98f88ffffaaf9df99ffffff",
  "ffcf98fa8f8cf99f99f8af88fccfccg13/8af88g13/eafaafa8ffa898ffaaf8ffa898ffaa98ffa988ffbdf",
  "cffa8afffaafffffffcffafa8ffe888ffbf8affa8ccffecg12/89ffa9g13/affafccecccfcecccccecccdc",
  "fccecdedcfeeeeeffdecfcceecccfffffffcedccecfcccecfcdcceecfcceecccg12/ececcg13/dfffdfeaf",
  "aaaeefeeeffffffbafaaafffffffbffbffefaabaefaaafffffffeffaaaffeeabafabaaafabaeefeeeg12/a",
  "afaag14/afabf88e98a88e98ec8e98adcedcebffbbb98e98efce9ca8ee98afffffffce98eaaf9caffffff8",
  "aeb8addfddg13/88e99bg18/889f88da8888ebafaa9fa88f889f8f88f98cfc88888cc898fffffffddbd9e9",
  "fac8a898d88ac8c8cefcccg12/888989g12/ca8fffaeaebaaaabbafbbbfbbeaabaaaabfbaaaabefeeabafe",
  "efbafffffffffbbaaafafaaabafaaaaafbeeeefeg30/eeaabffd8c8afc898ffd9999fca98afc898bfc88fc",
  "fc88f8fcc888fffffffeabaefcf8d8fc98b8fe88fafccccg14/c9889g13/e8a8fe8c888e8c88ce8c888f9f",
  "99fe8c989f8c88cfcc8c8fddb9g14/9f9d9f8f898efcaa8efcccg14/9d9f9g12/efcf8faff8888ff8c8dff",
  "ff9ffffff9ff9898ff88cfffaf88ff988fffffffff9c8fff8c88ff8988ff888cffcccg12/8ff8f9g15/a8f",
  "ff8888aa88c8ca8f889aacfa8f89898a8fccfffeccffd9f9fffffffeafbaaafaea8f98f88a8888ceccdcg1",
  "2/ca888g13/ca8f8f8bf8ff8b98ffffffff9bf8ff9b99ff8b99ffff98ffaffag10/9fffabf8ff8f98ffabb",
  "affcffcg32/cbfaff888988cccfcfe88888ffffff9db99998888ffca88c8fca8ag12/e8f9c8a9989ffb8f8",
  "8eeeeeeg12/998889g12/ca8a8fce8f88c8af88c88f88d8bf8bc88f89c88f8cfeefeeccff88fffffffcbf8",
  "ae8ffc8ffffffca8f99g18/cccfeg13/ca8f9g123/d999ffa8c8ff888cffa88aff8989ff8a8cff8889fff9",
  "99ffffffff8988fff8c8ff9af8ff8988ffccdcg14/baabg14/8a8g121/ceccec9ff999ce88a8fea88b8f89",
  "89aeaaafff99999ec8eaffffffffcdccfaf8c9ca9fbc8ac888ceccfcg12/aaaaabg19/8caf8faeafaf8c9f",
  "8fee9faf8c9fff8c8fcfcc9f9fdc8f8fffffffcf9f8f8f8f8f9d9f9fac8fffcccfcg13/aeag15/acaff888",
  "998888988d99bf9dffddf8a998998899cfefdcc8cd98dfffffffeafaaa8f9c8ffffffaaabaacccdccg12/c",
  "889a9g12/ca9b8f"]

/-- Packed bitset 44 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask44 : Nat := sunMask% [
  "99b99988a88fffffff99b99bccedfdaafbbefca888g13/ca988a8f8c8fcfdfd8faf88ccecccg12/88b899g",
  "13/aaa8faff898aff888fff99ffffdceaff9f9efffeefff9f9bff999fffffffff99baff8c8fff89aafffa8",
  "effccg13/afff89g12/effa9f99f8c898f8c8d9f9d998a8ca9899c9988fccfc88c8g13/d8fc8b8ffc8dcdc",
  "dc9f88c8dcfcccg12/9f88c9g12/da8fcf988f8f99999fffffff99bf9f98898f98888ffc888f9cc89fffff",
  "fffc8f8fb8f8cf98989f9a898fdccccg13/9f888g13/da8a8g121/8f988fcfcccfffcccf9fa88f8f898f8f",
  "888fff88ff8fc98fffffffffabafafffcf8f989f8f888fcfcccg13/8f888g13/cf8a8g121/88b8f888b8f8",
  "efbffa98b8fa88b9f998b8fcfdb9f98cf9f8fffffffebbfaa8f8ff88f8f88bb8f8ccfdfcg12/88b8f9g12/",
  "cabaff888f888f8f88d99f9998af8b888f89988f8cfc8ff8fccf88fffffffc8f88b9ffd9fffffffb9fb9cc",
  "cfccg12/888ff9g12/cf8f8f8c8a8a8c8f8acc8a8a9cab8acccfcd8c8a8cfd9b99g13/d8b88bdfbd9fc9a9",
  "8ffffffccceccg12/8c8a89g12/ce8a8f88f88f88f88fffffffdcfccf88f98f98f88ffffaaf9df99ffffff",
  "ffcf98fa8f8cf99f99f8af88fccfccg13/88f88g13/eafaaf88ffa898ffaaf8ffa898ffaa98ffa988ffbdf",
  "cffa88fffaafffffffcffafa8ffe888ffbf8affa8ccffecg12/89ffa9g13/affafccecccfcecccccecccdc",
  "fccecdedcfeeeeeffdecfcccecccfffffffcedccecfcccccfcdcceecfcccecccg12/cceccg13/dfffdfaaf",
  "aaaeefeeeffffffbafaaaffffffbbfbbffefaabaefaaafffffffeffaaaffaeabafabaaafabaeefeeeg12/a",
  "afaag14/afabf88e98a88e98ac8e98adcedcebffbbb98e98efce98a8ce98afffffffce98aa8f9caffffff8",
  "ae98addfddg13/88e99bg18/889f88988888ebafaa9fa88f889f8f88f98cfc88888cc898fffffffd9999a9",
  "f8c88898988a8888ccfcccg12/888989g12/ca8fffaaaabaaaabbafbbbbbbaaabaaaabfbaaaabefeaabafe",
  "efbafffffffffbbaaafafaaabafaaaaafbeeeefeg30/eaaabffd888afc898ffd9999fca98afc898bfc88fc",
  "fc88f8fcc888fffffffeabaafcf8d8fc98b8fe88fafccccg14/c9889g13/e8a8fe8c888e8c888e8c888f9f",
  "99fe8c989f8c88cfcc888fdd99g14/9f9d9f8d898efc8a8efcccg14/9d9f9g12/efcf8f8ff8888ff888dff",
  "ff9ffffff9ff9898ff88cfff8f88ff988fffffffff988fff8c88ff8988ff888cffcccg12/8ff8f9g15/a8f",
  "ff88888a8888ca8f889aa8fa8f89898a8f8cfffcccffd9f9fffffffeafbaaafaea8f98f88a8888ceccdcg1",
  "2/8a888g13/ca8f8f8bf8ff8b98ffffffff9bb8ff9b99ff8b99ffff98ffaffag10/9fffabf8ff8f98ffabb",
  "affcffcg32/cbfaff888988cccfcfc88888ffffff99999998888ffc88888fc88ag12/a8f9c889989ffb8f8",
  "8eeeeeeg12/998889g12/ca8a8fc88f88c88f88c88f88d8bf8bc88f89c88f8cfeefeeccff88fffffffc9f8",
  "ae8ffc8ffffffca8f99g18/cccfeg13/ca8f9g123/9999ff8888ff8888ffa88aff8989ff888cff8889fff9",
  "99ffffffff8988fff8c8ff98f8ff8988ffccdcg14/baabg14/8a8g121/cecccc9bf999ca8888faa88b8f89",
  "89aaaaafff99999ec88affffffffcdccfaf8c98a9fb88a8888ceccfcg12/aaaaabg19/8c8f8faeafaf8c9f",
  "8f8e9faf8c9fff8c8fcfcc9f9fdc8f8fffffffcf9f8f8f8f8f9d9f9fac8fffcccfcg13/aeag15/acaff888",
  "998888988d999f9ddfddf88998998899cfcfdcc8cd989fffffffeabaaa8f9c8ffffffaaabaacccdccg12/8",
  "889a9g12/ca9b8f"]

/-- Packed bitset 45 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask45 : Nat := sunMask% [
  "g18/ddfddfcceg10/dffdg15/edfffffffffcfdffffffffcceecg14/efeg18/dg24/eeg40/efffeffeffff",
  "efffeg59/ddg16/dg15/dcffffeffcfdcddffffcffffcffcg16/dcg15/cfcg498/effffffedg16/edfdfeg",
  "27/efeeg53/dfffdfffffffccefeffffffffdg17/ccffffdffdfffffffffdg22/ccg33/ceeffeffffdg14/",
  "dffdg14/dg11/cdfffffffffcceeeg17/cg17/dg19/defddg19/ddfdfffffffffcffffecfccffdfdffcefc",
  "dfccfecg14/efccg14/effeg20/effffdcg16/eg12/cg16/deffffccg52/eeffeeffffffcg17/cefffefff",
  "ffffcfdffeefffefefffffefdfeg19/effeg13/dg48/eg11/efffffffeeg97/cffdfeffffffffedffeffdc",
  "effffffcfffcedfffdg16/dg36/efdfffdfccdfeffffffffdffffeccg11/dfffffffcffffffffeffcfcfff",
  "dg14/ccfcg13/dedg142/efffffeeg10/dg17/eeffffcg11/eeefffcefeg14/cfeg15/edeg26/eeffeg49/",
  "efefeg33/efeg13/dg15/eg13/cg21/cfdffdffcffdcfcffecg16/cg17/edg15/efdffeffffffcg28/eeg1",
  "7/cfdffeefdg14/ecg17/cfdg19/dffcffdg17/effeg17/cffffffffefffffcffeg32/dffeg15/efcfefff",
  "ffffdg11/dfddffffefeg13/cfddefffcffffffcefefeeg16/ccg14/efeg258/effffcdfffffeg16/dg10/",
  "ddffffffdfffdeffffddfffffedg16/eeg15/dfdg133/eeeceefefcdfefeg12/dffffddg10/effffefccfe",
  "edfffeeccceg20/efeg38/efdfeffcg12/dfffffdfffffffffdfdfffcfcffffddfffecdg39/eeeg20/dffd",
  "ffdedg12/dffecddfffffffffeeffffcfdg14/ccg17/ccdg14/dedfff"]

/-- Packed bitset 46 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask46 : Nat := sunMask% [
  "g143/eg41/eg15/eg60/dg41/dfffffffffdg25/dg15/dg508/dg17/dg101/ceg10/dg17/ccffffdffdfff",
  "ffffffdg22/ccg34/eeffeffffdg32/dg11/cg12/eeeg17/cg38/eg23/dfdfffffffffdfffffdfecffdfdf",
  "ffffcdfffffcg32/effeg20/efffffcg29/cg17/eg93/eg13/efffefefffffefdfeg19/eg65/eg19/eg101",
  "/dg17/ddg11/cfffffdg16/dg36/efffffdg14/dfffffccg11/dfffffffeffffffffeffcfffffdg14/eefe",
  "g14/eg161/dg78/dg28/effeg53/eg35/eg65/cffffdffffffeffffecg16/cg36/dg57/dfdfffffdg15/dg",
  "66/eg17/cg17/eg35/eg378/effffedfffffeg16/dg10/dg12/efffffdfffffedg16/eeg282/effcg12/dg",
  "23/efffffdffffcdg40/eeg122/"]

/-- Packed bitset 47 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask47 : Nat := sunMask% [
  "g144/eg40/effffffeffffffffeg94/dfffffffdfdfffffffdg25/dg15/dg507/edg16/edfdg31/eeg65/c",
  "cefeffffffffdg17/ccffffdffdfffffffffdg22/ccg34/eeffeg37/dg11/ddg31/cg38/eg22/ddfdfffff",
  "ffffdffffedffcffdfdffeffcdfeffecg14/effdg38/effffdeg29/eg17/effffcg53/eefffeffffffcg17",
  "/dg30/efdfeg19/eg16/dg48/eg20/eg97/cffdg14/effdcfffffffefffcfdfffdg16/dg44/ccdfeffffff",
  "ffdffffeccg11/dfffffffeffffffffeffcfcfffdg14/eefeg13/dg162/dg59/dg18/dg28/effeg53/eg49",
  "/dg29/cg21/cfdffdffefffefcffecg16/cg46/dg47/dg23/dg17/dg27/dg38/dffffffffefffffcffeg32",
  "/dg18/efdg23/dfffffeg15/efdfffffdg11/eg17/dg276/effffeffffffeg16/dg10/dg11/dffffffdfff",
  "ffedg16/eeg278/efffeffcg12/dfffffdg15/effffffddfffecdg164/"]

/-- Packed bitset 48 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask48 : Nat := sunMask% [
  "g192/effffffffeg77/dg16/effffeffcfdcfdffffcg24/dcg15/dg508/dg16/edfdg29/eg176/deeffeg4",
  "9/cg10/dfeeeg17/cg38/efdg20/ddfdg14/ecfdcffdfdffeffcdffffecg16/ddg43/dg53/dg53/eg11/dg",
  "17/dg14/dfffffffffefffffefdfeg19/eg16/dg48/eg118/cffdg11/dffeffddfffffffefffcfdfffdg16",
  "/dg44/ddg11/dfffffddg11/dg40/dcg15/dfdg220/dg18/dg83/efeg49/dg29/cg21/cfdfffffeffdcfdf",
  "fecg16/cg39/eg36/eg17/cfffffeg16/ecg63/effeg17/dffffffffefffffdffeg32/dg381/effffcg35/",
  "dg11/effffddfffffedg16/eeg154/dfffffdg17/dffffddg17/ddg74/efdfeg15/dg17/dfffcfdfffffdf",
  "ffeedg164/"]

/-- Packed bitset 49 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask49 : Nat := sunMask% [
  "g192/effffffffeg94/cffffeffcfffffffffcffffeffcg17/cg15/dg508/dg16/edfdg31/eg175/eeffeg",
  "19/dffdg26/dg11/ceeeg17/cg38/eg22/ddfdg15/cffcffdfdffcefcfffdfecg17/dg38/eg53/efffffeg",
  "52/eeffeeg24/dg14/dg15/efdfeg19/effeg13/dg48/eg118/cffdg10/edfffffddeffffffefffcedfffd",
  "g16/dg45/dg11/dfffffddg11/dg16/eg23/dcg17/dg160/dg18/effffcg11/eeffffceg16/cg18/dg85/e",
  "g49/dg29/cg21/cfdffdffcfffcfdffecg16/cg94/dg23/dg42/eg41/dffffffffefffffdffeg32/dg18/e",
  "fcfefffffffdg11/dfffffffeg15/cfdfefffdfffffffffefeeg16/ceg275/effffeg35/dffffffdffffff",
  "fffddfffffedg16/eeg151/eeeeeefefeg34/effffeffefffffffeeeeeeg20/eg40/efffeg15/dfffffdg1",
  "1/dfffcfdfffffdfffefdg87/ddg11/effffcg16/dcg17/ccg15/dfdfff"]

/-- Packed bitset 50 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask50 : Nat := sunMask% [
  "g25/dfdfffffffffdf99bg13/df9bff9f9dffdfdffffffffddfdg14/ddb99bg13/bbb9g16/99g10/9fbfff",
  "ffffffdfbfff9g12/9bfffddbfffdg11/ddg17/9bg39/bfbfbfbg11/bfbg14/9ffbffffdbg12/dfffdg13/",
  "dfdfdg14/bdfdg21/bfbffdf9fffffffffdfb9ffdd9g17/9fffffdfffffffffddfdg15/999g14/b9bg387/",
  "9f9fffffffffdf9ff9df9g10/bbffffffffddfdg26/9dg16/dbfbg14/dbdf9bfffffff9g11/dfffffddg11",
  "/dffff9ffdg36/bg12/dfff9g19/bfbbfbfddg10/dff9bg13/ddf9bfffffffd9fbffffffffdg16/bfbb9bg",
  "15/b9g26/dfdg14/ddfdfffffffffdffdffdffdffdfdfffffffffdfddg13/dg42/bffbffbg14/bg20/bg16",
  "/dg17/dfffbg14/bffbg13/dffdg11/dg14/dg12/dfdfffffffffdfdffffffffdffdg15/dfdg14/dg24/bf",
  "bbbg15/bbbfffbg12/bffffffbg34/bg14/bfbbg28/bfbfffffffffddb9ff9g11/9dfbff9dbg33/ddbg38/",
  "bffff9dg10/dfffffddg10/ddffffdg35/d9g16/b9g21/bfffbffbfffbg10/bbg17/bffffffbbbg47/bg17",
  "/ddfffffffffddg10/dg23/dfffffdddfffffffffddfdg14/ddfdg15/dfdg14/bffbbfffffffbfbfbg11/b",
  "fffbg15/bfbfbfbfbbbg27/bfbg16/bg13/dffffbfffffffffdfbfffffffffbfb9ffbg11/bdbfffddf9ffd",
  "bbffffffdffddg13/9ff9fbg15/b9g14/bdf9fbbbfffffdg17/dg11/bfbfbfffff9f9g27/df9g15/dbbf9g",
  "19/bbfbg34/bffffbf9ffbfbbffffffffdffdg32/dffbg16/dddffffffffdfdfffffffffdfddg20/dfddff",
  "dddg28/dddg514/bbbfffbbbfffbfbfffffffffbfbbffbg21/bbfbg25/bfbbbbg33/dfffffffffdfdg11/d",
  "fffdfdfffffffffdfdfffdfdfffffdfffffffffdfdg53/bfffffffffbd9g11/dff9dd9g10/bfffb9fdg14/",
  "ddfdg14/dd9bg14/dbdbff"]

/-- Packed bitset 51 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask51 : Nat := sunMask% [
  "g37/dg29/dfdffffffffddg216/dfffffffdg13/dfffdg17/dg15/dg525/dffdg21/dg46/dg17/dfffdg20",
  "/dfffffddg11/dffffdffdg49/dg42/dffdg14/dg11/ddg10/dg20/dg61/ddfdfffffffffdfffffdffdffd",
  "fdfffffffffdffdg115/dg53/dffdg26/dg12/dg22/dg35/dg164/ddfdffdg17/ddg34/ddg45/dg10/dfff",
  "ffddg11/dffffdg215/dg23/dg17/dg17/dg18/dg135/dg29/dg21/dfdffdffffffffdfffdg16/dg46/dg3",
  "9/dfdg29/dg84/dg14/dg35/dg20/dg23/ddg22/ddffffdg29/ddg765/dg12/dfffdddg15/dfdg14/ddg17",
  "/ddg15/dfdfff"]

/-- Packed bitset 52 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask52 : Nat := sunMask% [
  "g27/dfffffffffdf9g15/dfffffdfdg15/dfdg17/bfbg45/bg11/dfbg17/bfffdfffffdg11/dg19/bg158/",
  "bffffff9fffffffffdfbdfffdg18/dfffffdfffffffffddfdg15/bbg16/dg388/bf9fffffffffdf9ffdffd",
  "g21/dg46/dg17/dbdfdbg26/dg11/dfffffffdg36/bg38/bg16/dff9g14/ddf9ffffffffd9fbffffffffdg",
  "18/bbbg161/bg17/bg37/dg21/bg46/dg14/dg12/dg11/dg10/dffdg185/bg11/ddf9ffdg12/dffffddg75",
  "/bffffbdg10/dffffffdg11/dffffdg54/dg149/dg10/dg23/dfffffdg11/ddg35/dg16/bffbbg23/bg25/",
  "bfbbbg27/bfbg30/dg28/b9g20/dff9ffdfbffffffdffdg14/bffbfbg32/dfdfffbfffffdg31/bfffffffd",
  "fdg29/bg39/bbfbg34/bffffffdg14/dffdg32/dg20/ddg22/ddg22/ddffffdg785/bfffffffffbfbg11/d",
  "ffbdfdg10/bffffdfdg14/ddfdg16/bbg14/dfffff"]

/-- Packed bitset 53 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask53 : Nat := sunMask% [
  "g135/bg11/bfbg29/bg41/bg39/bfffbfbg11/bg16/9g25/dg17/dg14/bdg23/bffffdg11/dffdffdg38/d",
  "g15/9fdg15/dg388/dg17/dfdg21/dg192/bffbg13/dff9g18/bfffffffddg10/dg16/bfff9bg43/dfdg14",
  "/ddfdg15/dfffffdfdfffffffffdffdg13/dg42/bffbffbg14/bg59/bg31/dffdg11/dg14/dg14/dg20/dg",
  "18/dfdg14/dg24/bfbbg124/bg14/dffdg11/dg41/ddg44/9g11/dfffffddg11/dffffdg35/d9g16/bdg16",
  "0/dg23/dg17/dg17/dg18/dg135/dg14/dg11/bffdg14/bg11/dffffffffdfffdg13/9ff9g17/bg100/dg1",
  "5/dg83/dg35/dffbg17/dfffffffffdfdfffffffffdffdg20/dfdfffffdg29/ddg514/bbffffbbbfffbfbf",
  "ffffffffbg56/bfbbbbg43/dfdg17/dg11/dfffdfdfffffdg65/bg23/dfffdddg10/bffffdfdg14/ddg16/",
  "dd9bg14/dfdfff"]

/-- Packed bitset 54 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask54 : Nat := sunMask% [
  "g25/dfdfffffffffdf99g16/9bg20/dfdg16/bbbbg45/bfbg29/bfffffbg35/bg39/bfbfbfbg11/bg16/9f",
  "fbfffffbg50/dg23/bffffdg11/dffdg41/dg33/dg390/dg14/dffdg11/bfffffffffdg28/bg17/dbfbg14",
  "0/bfbffffdg11/dff9g26/d9g10/dg16/bffbbg16/bg141/bffbffbg14/bg59/bg14/bg31/dg14/dg14/df",
  "ffffffffdg10/dffdg185/bg11/ddf9ff9g11/bffbg84/9g11/dfffffddg11/dffffdg36/bg16/bdg21/bf",
  "ffbffbg40/bbg67/dfffffffffdg11/dg23/dg54/dg135/dg14/dg14/9ffbg11/bdffffdffbffdffffffff",
  "dffddg13/bffbg17/bg70/dg45/dg23/bbfbg34/bffffbfbffbfbbffffffffdffdg32/dffbg17/dg24/dg2",
  "2/dfffffdg552/bg19/bg24/bbg27/bfbfbg44/dfdg17/dg11/dfffdfdg17/dg53/bg23/dfffdf9g10/bff",
  "ff9fdg15/dfdg16/bbg20/"]

/-- Packed bitset 55 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask55 : Nat := sunMask% [
  "g135/bffffffffbffbfbg29/bfffffbffffffeg28/bg15/bfffffffffefffbdff9dbfffffffff9fffeffef",
  "fff9dg15/cffbfefffbffffffffcffffcffcg16/dcg15/dg10/ddg10/9fffffdfffffeffeffdfffffdg12/",
  "cg10/efffffecfeffeefeg15/9feg15/dg369/edfcfcg13/dfffffdfefeffffffedfdg15/dfdg11/efcfdg",
  "166/bddffbddbf9ffffffbfffffffdfffffdbf9dg17/9fffffffdg10/ddffdg17/99g14/dg22/efceffffd",
  "fffcfecfffffffddfdg26/cefcfffdffcg16/ddg25/bafffbfffffffaffefbbfffbg37/bfffffeffedfeff",
  "eg17/e9g13/bg16/cffdcffffffffdfdffffffefffffffdg14/dfffdfdffeeffffcefdg21/cfdeg13/dg11",
  "/eefffefffffffafbfag19/eg15/bfffffag60/a8fbfffffffffdfdeebffbbbg12/cffdg10/edffbffffaf",
  "fffffeeefeeg19/cf9fbg25/bdff9g12/b9fffffcfffffdbffffddg11/dffdfdfffbfffffbg25/d8ff9g13",
  "/bdg136/dffddfffffffdfffffcfffefdfffdg14/effffcfffefffffffecefefcefeg14/cfefdg14/dffff",
  "fffffeeg23/efffeg31/effffefefefffefeg43/affeffdg11/bffdb9fffecffffffdcg23/dffebbcffdcd",
  "dfffcg16/cg27/ecdfdfffffdfefffeg11/eg20/effffffffeffffffffcdfffeeg16/ecdg16/dfffffffff",
  "abdg12/cg20/effeg10/dffffff9ffcfffffefffffdg35/dffbg15/9ffbdffffffbdffbdfffffffdffbddf",
  "feg19/efffebg28/eag25/e9ffffc9bf8ff9ffeff9ffbg13/ddg17/dg10/dfdg39/dbg132/edfefffaaeff",
  "f8aefffdg11/bg17/9fffffbfffffaffffcdfeffffdg16/aag16/bg131/dfdceeceefefceffffffffefeef",
  "fffdffdfddg10/cdfffefdffeeffffeeeeeeg20/eg28/afafffffffffef9fff9f9fffefefffff9g17/9fff",
  "cf9fffff9fffefdg39/bfbfffffffffcebfffbbbg15/cg24/ag16/eeffffcg17/c8bg16/dfff"]

/-- Packed bitset 56 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask56 : Nat := sunMask% [
  "g192/eg54/eg31/dg16/effffeg12/eg24/dcg506/dfcg15/dg16/edfdg29/efffdg168/dfffddg53/dg10",
  "/ddffdg17/dg38/efcg20/ddfdg26/cefcfffdffcg16/ddg151/cfffeg25/dg14/dfffdfdfffeffffdffdg",
  "21/effeg13/dg11/eefffeg31/eg21/eg60/eg35/cffdg11/dfffffffeffffffefffeeg50/dg16/dg11/df",
  "ffffddg11/dg41/cg17/dg179/effffcfffefffffffecefefcefeg14/cfeg16/dg70/effffefefefffefeg",
  "43/effeffdg29/dg23/dfffffcffdcfdfffcg16/cg27/ecg47/eg17/cffffeeg16/ecg27/eg14/cg20/eff",
  "eg17/dffffffffefffffdg35/dg18/dg11/dg11/dfffffffeg19/efffeg29/eeg268/dfffffeeffffcg35/",
  "dg11/effffddffffffdg16/eeg148/dfffffdfffefcg17/dffffddg10/effffefdfffeg30/eg28/eg11/ef",
  "dg17/dg17/dfffcfdfffffdfffefdg164/"]

/-- Packed bitset 57 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask57 : Nat := sunMask% [
  "g267/dg11/dg16/dg17/dffffdffdg16/ddg15/dg10/ddg10/dfffffdg11/dfffffdg12/dg17/dg23/dg17",
  "/dg370/dfdfdg13/dg17/dfdg31/dg169/dfffffdg23/dffddg17/dfffffffdg10/ddg20/ddg39/dfffffd",
  "g14/ddfdg26/dffdfffdffdg16/ddg96/dg23/dg300/dffdg11/dg70/dffdg13/dg17/ddg11/dffdfdg35/",
  "ddffdg14/dg160/dg23/dg12/dffffdg17/dg18/dg150/dfdg11/ddg23/dfffffdfffdfdfffdg16/dg28/d",
  "ffdfffffdg56/dg23/dg84/dg14/dg35/dg18/dfffdfffffffdg11/dfffdg327/dg11/dfffffdg29/dg16/",
  "ddffffffdg298/dfffffdg11/dg17/dfffdfdfffffdfffffdg51/dg71/dg17/ddg17/dfff"]

/-- Packed bitset 58 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask58 : Nat := sunMask% [
  "g135/bbg10/bfbg29/bbffffbfffbfbg28/bbg15/bfffffffffbfdf9fff9d9fffffff9f9fdfffffffff9fd",
  "g14/dfd9fffff9ffffffffdfddfdfdddg14/99d9g14/dg10/d9g10/bbffffdg11/dffdffddg11/dfdfffff",
  "ffffdfffffdfdfffffdg15/9fdg15/dg129/dfddfffffddfbfbbg17/bffdfddg11/bbfbfffffff99bfffdd",
  "dg19/bfbfbg13/dg132/dfdfdg13/dfdfdg12/ddfdg15/dfdg32/dg17/dg131/9dfffbfdff9fbffffbfdff",
  "fdfffffffdff9dg16/9bfffff9fd9fffffffffddffddg12/9fff99g14/dfffffffffddg17/dfdg14/ddfdg",
  "11/ddffdg10/dffdfffdfddg13/dffddg26/bfffffbffb9fbffbffffffdg10/bdg25/bffbffffffdg22/bd",
  "g13/bg11/dfffdfdfdfdfffffffdfdg13/ddffdg11/dfffffffffdfdffdffdfddffdfdg13/dfdg14/dg64/",
  "bfffffbfbfbbbg54/99fbg17/bbg10/9dfdffdg12/9fbbg34/99fd9g26/b9ffbffffffbffffff9g11/dfff",
  "ffddg11/dffff9fffbbf9ffbg25/99ffbg13/bdfffffffffbbbbfbfbfbfbbfffbffbfbfbg27/bbbffffffb",
  "bfbfbg45/bfffffffffddffffdfdfdfffffffdfdfffffffffdfffdg19/dg35/dfffdg144/bg20/dfdg11/d",
  "dffdg12/ddffffffbffdbfdfffdfdffdddg12/9ffdfdg26/dffdfffffdg54/dfddffdffdfdg12/dfdg15/d",
  "fdfffffffff9b9fffffffffbffbg17/9g16/9ffffbfbffbf99ffffffffdffdg32/dffbg15/dfddffffffff",
  "dfdfffffffffdffddg19/dfdfdfdfdg29/dddg267/dfdfffbbffffbbbfffdfdfffffffffbbg16/999fffbf",
  "9fffbfbfffffffffddg16/bbbg15/bg128/dffdfffff9bbffbbbbffffbbfffffffff9g16/dddffbf9fbfb9",
  "fffdfdddg19/bbbbbbg43/dfdg11/dfffffdg11/dfdfdfdfdfdfdfffffdfffffdfdg43/9bffdf9fbfdffff",
  "fffffdfdfffffffffdfdg14/bfbff9f9g15/dfdfdg13/99bbg15/dbff"]

/-- Packed bitset 59 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask59 : Nat := sunMask% [
  "g135/bg11/bfbg29/bfffffbg35/bg15/bg13/9g15/bg11/bfdg14/dff9fffffbg16/dg15/dfddg14/dg10",
  "/ddg10/bfffffdg11/dffdffdg12/dfdg23/dg15/9fdg15/dg370/dfdfdg13/dg17/dfdg200/bdfffbfdff",
  "9ffffffbg13/dff9dg16/9bfffffffdg11/dg20/99g43/dfdg14/ddfdg12/dg20/dffdg56/bffbg17/bg26",
  "/bffbg29/bg14/bg17/dfdg11/dg14/dg14/dg20/dg18/dfdg14/dg64/bfffffbg60/bdfbg17/bbg13/dff",
  "dg12/dfbg36/dfdg27/bdffbg13/9g11/dfffffddg11/dffffdfffffffffbg25/d9g16/bdg136/dfdfffff",
  "ffffdfdfffffffffdg23/dg35/dg148/bg20/dfdg11/ddg15/dg11/bfffffffdfffdg16/dg28/dg89/dg15",
  "/dg11/bbg53/bfbg14/dg35/dffbg15/dg11/dg11/dfffdg59/dg513/bbffffbbbffffbbfffffffffbg21/",
  "bfbfbfbg30/bbbbg43/dfdg11/dfffffdg11/dfdfdfdfffffdg57/dfffffbfbg40/bg22/dg17/d9bg16/df",
  "ff"]

/-- Packed bitset 60 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask60 : Nat := sunMask% [
  "g135/bbg42/bfffffbg34/bbg15/bg13/bfffbfbfffffffffbg11/bg16/dffbfffffbg32/dg17/dg11/bg1",
  "1/bffffdg11/dffdffdg38/dg33/dg129/dfddfffffddfbfbbg17/bffdffdg11/bbfbfffffff99g44/dg37",
  "1/9dffffffffbfbffffffdg14/9g26/dg10/ddg16/9fff9g146/bg11/bffbg17/bg26/bffbg29/bg14/bg1",
  "1/dg19/dg14/dg14/dfffffffffdfdffffffffdffdg15/dfdg14/dg131/9dfbg17/bg11/ddfdg15/bfbbg3",
  "4/99fd9g26/b9fffffffffbffffff9g11/dfffffddg11/dffffdffffbf9g28/99g16/bdfffffffffbbbfff",
  "ffffffbfffbffbg41/bg67/dfffffffffdfdfffffffffdg23/dg35/dg169/dg14/dg15/dfffffffbffdfff",
  "fffffdffddg13/9ffdg28/dg89/dg15/dg11/dfdfffffffffbffbg17/dg16/bffffbfbffbfbbffffffffdf",
  "fdg32/dffbg17/dfffffffffdfdfffffffffdffdg22/dfffdfdg29/ddg505/dfffffffffbfffffbg33/dfd",
  "ffffffffb9g27/bbbfbg44/dfdg17/dg11/dfffdfdfffdg13/dg45/9bffffffbg23/dg16/bfbff9fdg15/d",
  "fdg15/9bbbg16/bff"]

/-- Packed bitset 61 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask61 : Nat := sunMask% [
  "g135/bbg43/bffffffffbg47/bg13/bfffbfbg47/bg32/dg17/dg10/d9g10/bbffffdg11/dffdffddg23/d",
  "g13/dg15/dfdg15/dg129/dfdffffffddg22/bffdfddg14/bfffffff99bg43/dg371/9dfffffdff9ffffff",
  "ffdg14/9g26/dg11/dffdg17/dg146/bffffffffbg50/bffbg44/bg17/dg13/dg14/dg24/dg10/dffdg15/",
  "dfdg14/dg131/9dfbg17/bg14/dg17/bg36/dg29/b9ffbffffffbffffffdg11/dfffffddg16/9fffbbf9ff",
  "bg43/bdfffffffffbbbfffffffffbfffbg44/bg65/dfdfffffffffdfdfffffffffdg23/dg35/dg169/dg14",
  "/dffdg20/bg11/dffddg16/dg28/dg69/dffdg16/dg15/dg11/dfdg30/dg28/ddffffffffdffdg32/dg18/",
  "dffdffffffffdg11/dffdg704/dg13/dfffffdg15/dfdfffdg13/dg53/bg65/dg16/dg17/dfff"]

/-- Packed bitset 62 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask62 : Nat := sunMask% [
  "dddfffd9919bd9d15bfffffff9d59bfff77fddf91fffffffdff11bddd55fd9f99bf9993bfffffffdd5fff9",
  "9ffbdddfdffbb33bffffffd9917ffb91fb95b91b95919bd5d11bbfbf3bffb3bbf7ff7ff7f91bffffffd5f1",
  "1b9599fb95b59bf5993bffffffddd55ff5ff1bd5f55fbfbbbbffffff95953fd5b1fb91d1fb9199fb95d1fb",
  "bbb3fbf9f9fbd5f5ff95f9fb999fff91f1ff9391fb95b1fbf5fdffffffffddd5ff919ffbd5d5ffb3b3fbff",
  "ffffd5d5ffd1d1fb91955f9191ffb9d9dfbfb3fff9b9dfd7d55f95f95f99917fb1f95fffffffdfb9dfb19d",
  "7fffffffdddddff1df5fdfd55g13/9999ffd191fff5d5fff5d5fff5d5g11/7fff5d5fff5fdfffdd5fff5f5",
  "fff5d5fffdfdfffffdfffffffffdd5fff5dffff5f5g15/dddfff5d5ff99999f99b99bdddddfbfbbfbfdddf",
  "fdddddf9df99b9f99bf99f99b99999f9bb99bb999bfffffffdddddf999f9bffffffffbbbbffffffddddffd",
  "999g122/95f19b91f19b91ff9bfff7fffff19bd5f7df95f99bddf5ff91f19b99f19bf3f3bbf5g10/ddf5ff",
  "95ffffd5ffdfb3f3bfffffffdff5ffd1f1ff93b11f9f959b93df1bbbbf3fffd5dfd7d55f97ff1b9b913f93",
  "f11f93f17b93b11bg12/dfdddf939f1bd7d75g13/9b937ff391fbbbbbbf99f99f99d9bfbbbbbffddddfddd",
  "fdf9df99f9999bfdff99f99999f99b99fb999ffffffffdddddf999f9fffffffbbbbbfffffffb99dbfd9b9g",
  "122/b3bf7fbbbfffbbffffbfbf7ffbbffff7ff7fb7ff7fffff7fb3ff7fb3bf7ff3bf7fbbbg15/b3bf7ff7f",
  "fffbbbg10/3bffff3bfffbbbbbfd5d7g16/95bbd5d57f95f93b9f913fb9f33bf1913b9fb13bb19d3ffffff",
  "fdfd5ffd5df7ffff77fb3bb7bffffff91913ff191fbg120/9f911f9ff19f9fd39fbfbb3fff91ffdfd55fff",
  "fd1f9f913f9ff11f9f933f9fb11g16/77f9f9f1fdfd5dfbfb33fffffff9f913fffb3ff91999f99999fb3fb",
  "3fbfbf3ff9999fd5fd5f95f91f999f3f91fdff91991f91b91fb19f3fffffffdddd5f919f1fd5dd5ff3bb3f",
  "ffffff91993fd199ffb3b7ffb3b7bfb3f77fbfb73ffbb7bff7f77ff7ffffbbb73fb3f73fb3bfffbbbfbfb3",
  "bf3g10/77ffffffff7f77fb3bf3fffffffb3b73ffbbfffd5d55fd5dfffddddfffffffffdd5dfd5d55ff5fd",
  "5fddd5fffffffff7f77fd5ff5ff5ddg10/d5ffd5df5fd5d55g13/d5d57fd5d5fff7f77fffffffb3f33bfff",
  "f7fffffbbf7ff7ff7ff7fbbf33fb3f33fffffffb3f3fffbfb3bg10/7fbbff3bf7ff7fb3f33fffffffb3f33",
  "ff3f3fbffd93fdfdddfdfd99fffffffff999fdfdf5f9ff91f9f993f9ff91f9ff95fdffd5fbff97fffffffd",
  "fdd5f9f9f1fdfdd5fbfbbffffffffbfbb3fff99ff9b911f939fff93d31fffb7fffb9f9ff7df5f97f91f9b9",
  "13f93f19f939f1f93f19fb39bffffffffdfd57f9fbf1fd7d5ffb3b73fffffffbfb37fdbfdff91919bd5d5d",
  "fffffffbbb3bfffffffd5d5df95f99fffffff91f19bb3b3bb99bb9bb799fbffffffdfd5df919fdbd5d5dfb",
  "bbbbbffffff9191bfd191fbf7f55fffffffd7f55g10/5dfffffffd7ff5fdfff7fd7f57fd7f55ffff55ff7f",
  "d7g13/d7ff5fdff55ff7f77fffffffd7f57fd7fdg123/3bbbbf1999bf1df5bfbfbbbf9999bf7ff7ff5f91b",
  "f9993ff1fd1bf5991bf1b91g14/ddd5ffffffff5dd5fffff7ffffffff1d93ff19ffbg120/9191ff93959f9",
  "1df5fbfb33ff9919fd5d55fd5ff1fbf937fb3f7fff3b33f91b51fb59fffffffffdfd55f919f1fd5d55fbfb",
  "73fffffff91917ff1b1ffd5df5f91bf9f91df1fbbbfbfffbf9fd7ff5f97ff3f999f3f91ffff919f1f95bf1",
  "fb99fffffffffdfdfff959f9fd5df5fb3bf3fffffff919f3ffffffffdffdffdfddff5f5dffff7fffdf5dff",
  "5f55ff5fd5ffdf57ffffffff5f57ff5f55ff5ff7g10/55ff5ff5ff5f7dff7f77g10/57ffff5ff91b11f91b",
  "1df95f11fbfb33ff9b39fd5f5ff95f91f99b13f99f99f91b11f91b11fb1b93fffffffddf55f91bf1fddfdd",
  "fb3b33fffffff91b1ffd1ffff"]

/-- Packed bitset 63 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask63 : Nat := sunMask% [
  "dddfffd9919bd9d15bfffffff9959bfff77fddf91fffffffdff11bddd55fd9f99bf9993bfffffffdd57ff9",
  "9ffbdddfdffbb33bffffffd9917ffb91fb95b11b95919b95d11bbfbf3bffb3bbf7f77ff7f91bffffff95f1",
  "1b9591fb95b51bf5993bffffffddd55ff5ff1bd5f55fbfbbbbffffff95953fd5b1fb9191fb9191fb91d1fb",
  "bbb3fbf9f1fbd5f5ff95f9fb999fff91f1ff9391fb91b1fbf5fdffffffffddd5ff919ffbd5d5ffb3b3fbff",
  "ffffd5d5ffd1d1fb91955f9191ffb9d9dfbfb37ff9b9dfd7d55f95f95f99917fb1f15fffffff9fb9dfb19d",
  "7fffffffdddddff1df5fdfd55g13/9999ffd191fff5d5fff5d5fff5d5fffff7fffff7fff5d5fff5fdfffdd",
  "5fff5f5fff5d5fffdfdfffffdfffffffffdd5fff5dffff5f5g15/dddfff5d5ff99999f99b99bdddddfbfbb",
  "fbfdddffdddddf9df99b9f99bf99f99b99999f9bb99bb999bfffffffdddddf999f9bffffffffbbbbffffff",
  "ddddffd999g122/91f19b91f19b91ff9bfff7fffff19bd5f7df95f99bddf5ff91f19b91f19bf3f3bbf5g10",
  "/ddf5ff91ffffd5ffdfb3f3bfffffffdff5ffd1f1ff93b11f9f959b93df1bbbbf3fffd5dfd7d55f97ff1b9",
  "b913f93f11f93f17b93b11bg12/dfdddf939f1bd7d75g13/93937ff391fbbbbbbf99f99f99d9bfbbbbbffd",
  "dddfdddfdf9df99f9999bf9ff99f99999f99b99fb999ffffffffdddddf999f9fffffffbbbbbfffffffb99d",
  "bfd9b9g122/b3bf7fb3bfffbbffffbfbf7ffbbffff7ff7fb7ff7fffff7fb3ff7fb3bf7ff3bf7fbbbg15/b3",
  "bf7ff7ffffbbbfffffffffb3bffff3bfffbbbbbfd5d7g16/95bbd5d57f95f93b9f913fb1f33bf1913b9fb1",
  "3bb19d3fffffffdfd5ffd5df7ffff77fb3b37bffffff91913ff191fbg120/9f911f9ff19f9fd31fbfb33ff",
  "f91ffdfd55ffffd1f9f913f9ff11f9f933f9fb11g16/77f9f9f1fdfd55fbfb33fffffff9f913fffb3ff919",
  "91f91999fb3fb3fbfbf3ff9999fd5fd5f95f91f999f3f91fdff91991f91b91fb19f3fffffffdddd5f919f1",
  "fd5dd5fb3bb3fffffff91993fd199ffb3b7ffb3b7bfb3f77fbbb73ffbb7bff7f77ff7ffffbbb73fb3f73fb",
  "3b7ffbbbfbfb3bf3g10/77ffffffff7f77fb3bf3fffffffb3b73ffbbfffd5d55fd5dfffddddfffffffffdd",
  "5dfd5d55ff5fd5fddd5fffffffff7f77fd5ff5ff5ddg10/d5ffd5df5fd5d55g13/d5d57fd5d5fff7f77fff",
  "ffffb3f33bfff77fffffbbf7ff7ff7ff7fbbf33fb3f33fffffffb3f3ffb3fb3bfffffffff77fb3ff3bf7f7",
  "7fb3f33fffffffb3f33ff3f3fbff993fdfdddf9fd91fffffffff999fdfdf5f9ff91f9f993f9ff91f9ff95f",
  "dffd5fbff97fffffffdfdd5f9f9f1fdfdd5fbfbbffffffffbfbb3fff99ff93911f939fff93d31ffbb7fffb",
  "9f9ff7df5f97f91f9b913f93f11f939f1f93f11fb39bffffffffdfd57f9fbf1fd7d5ffb3b73fffffffbfb3",
  "7fdbfdff91919bd5d5dfffffffbbb3bfffffffd5d5df95f99fffffff91f19bb3b3bb99bb9bb399fbffffff",
  "dfd5df919fdbd5d5dfbbbbbbffffff9191bfd191fbf7f55fffffffd7f55g10/5dfffffffd7ff5fdfff7fd7",
  "f57fd7f55ffff55ff7fd7g13/d7ff5fdff55ff7f77fffffffd7f57fd7f5g123/3bb3bf1999bf1df5bfbfb3",
  "bf9999bf7ff7ff5f91bf9993ff1fd1bf1991bf1b91g14/ddd5ffffffff5dd5fffff7ffffffff1d93ff19ff",
  "bg120/9191ff93959f91df5fbfb33ff9919fd5d55f95ff1fbf937fb3f7ffb3b33f91b51fb19fffffffffdf",
  "d55f919f1fd5d55fbfb73fffffff91917ff1b1ffd5df5f91bf9f91df1fbbbfbfffbf9fd7ff5f97ff3f999f",
  "3f91ffff919f1f91bf1fb19fffffffffdfdfff919f1fd5df5fb3bf3fffffff919f3ffffffffdffdffdfddf",
  "f5f55ffff77ffdf5dff5f55ff5fd5ffdf57ffffffff5f57ff5f55ff5ff7g10/55ff5ff5ff5f75ff7f77g10",
  "/57ffff5ff91b11f91b1df91f11fbbb33ff9b39fd5f5ff95f91f99b13f99f99f91b11f91b11fb1b93fffff",
  "ffddf55f91bf1fddfddfb3b33fffffff91b1ffd1ffff"]

/-- Packed bitset 64 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask64 : Nat := sunMask% [
  "dddffff9d99g14/dddfffffffffdf99g13/dfddfff9fd9bg13/dddffffffffdfdfdffbbbbbg13/b99ff9ff",
  "ddf9ff9fbdff9dg10/bfbfffffffff9dbg12/dff9fbbdfddbfdf9fbfffffffffddg16/bfbffffff9dffffd",
  "g125/999fdfbffbffbbd9dfffbbfffffbffffffff9df9df9b9g17/b9fffdddffffffffdddfdfffffffdfdd",
  "dg13/999bffdb99g122/bf9ddfdffddffffddfbfbbg14/bffbff9f99bfffffffff999fbfbbbfbf99g40/dd",
  "ffdf99g122/ddffffbbfbbbg15/9fbffffffbdf9bbdffdg11/bbbfffffffdg22/ddfffffbfbg14/dbf9fff",
  "fffffbfffbb9bdfdbbbffbfffdfffffffff9fffbbfb9bbfffffffdfffffbbfbdg13/dfffdfffffffdfdfdg",
  "13/bbfbffff9ffffbbfbffff99ffbd9fffbbffffdddfffffffffdf99g15/9d9ff9bd9ff99g10/ddddg14/b",
  "bbbffffffff99dbffbf9g242/bbbfbfdddg17/9dfbg12/9f99bg10/9bbfffffff9bdbfffffffdfddg15/bb",
  "ffbffffff9999bfff9dg122/9fdfdf9ffbffdfdbdfbffbffffd9g11/ddf9fd9ffffffffdfdbffbff9dg25/",
  "dfdddg13/bfd9ffffffff999d9f99d99fffffffbfbfbff999ffffffff9df99fb99fbfffffffff999ffdffd",
  "g13/ddffdfffffffddfdfffbbbffffffffddffffdb99ffbfbfffbbffbfffffffbfffbffbbg15/bbbfbffff",
  "fffffbfffbbbfbfbbbg28/bbfbfffffffbbbfbffbbfffdddddfdddfffdfddfffffffffddg10/dfddg20/df",
  "ffffdddg10/dg27/ddddffdfdg15/bbffbbg11/bg13/bfbbg14/bfbfffbfbbbg25/bfbbfffffffbffbg10/",
  "ddbfdfdddfffd9g10/9dffffffff9ffb9f9f9fbfffffffdffbdffffddfbff9ffffffffdfdddfffffffdfdd",
  "dfffbbffffffffbfbfbfff99ffff9dff9bdfffbbdbffffbfffff9fffffffffdff9ffff99g10/bfffbbf9ff",
  "bb9bg20/dfddfffbbfffffffffbfbbffdbfdffbbbfffdfdddfffffffbbbbbg13/9df99g15/bfbfb9bb9fbf",
  "bbffffffffdfdddffffffffddddg13/9b99ffdb99fffffddg10/ddg19/dfffdg22/ddffffdg38/dffdg129",
  "/bffbbfbfbbffbdfdbfbfbbbg13/dff9ffbbbg12/9g20/dfddffffffffddddg14/9d9bg128/d9dffbfffbf",
  "ffffffbfbbbfffbbffffffffddff9g15/bbbfbdbd9g13/dfdddfffffffdddddfffbfbfffffff9fd9ffffb9",
  "g242/ddfdff99ffffbffbfffffffff9bbffffffff9ffdfff9b9g10/bbffb9bdffb9bfffffffffddfdfffff",
  "fffddfffffbbbffffffff99b9ffdbffff"]

/-- Packed bitset 65 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask65 : Nat := sunMask% [
  "g37/df99g20/9fddbg13/dfdg15/bbbbbg15/dg18/dg22/dfbg17/bbffddbfffdg11/ddg18/bg159/bg17/",
  "9df9g20/9fffdfdffffffffddffdg25/99fbffdg402/df9fbdffdg13/bfffffffdg29/bfbg14/dffdg14/d",
  "fffdbg28/bg14/bffdg17/dg26/bg25/bffffbg16/dff9g15/bf9ffffffff9bg10/dg17/bbbfffffffff9g",
  "292/dffdg21/dg10/dffdg26/ddfdfffffdg134/dffbffbffbg17/ddf9ffdg14/bff9dg43/bff9g28/bfbg",
  "14/df9ffffffbg11/dffdffdg13/dfffdg25/ddffffdg23/bfffbg37/bbffffbbbg28/bbfbfffffffbg177",
  "/bg14/bfbfffbfbbbg25/bfbg35/9g26/9g20/dffbffdffffffffdffdg17/bffffffffbffffffffdg14/bf",
  "fbffffbg24/dg20/bbbg28/bbfffffffffbffbffdffdg20/bbg19/9g16/bffffbfbffbfbbffffffffdffdg",
  "26/9ff9ffdffdg17/ddg23/dg28/dg428/bfbbg15/dg18/bfffbdfdg34/bfffffffff9ff9g260/bffbg23/",
  "dfffdfdg10/bfffb9fdffb9bfffffffffddfdg15/bbbffffffff99ffffdfffff"]

/-- Packed bitset 66 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask66 : Nat := sunMask% [
  "g37/df99g20/9fdfbg51/dg41/dg21/dfdfffdfdg182/bffffffffbg14/9ff9ff9g20/dg44/9ffbffdg127",
  "/bg33/bffbff9fbdg10/bf9fbfbbffbg44/dffdffdg158/bdf9fbfffdg13/bfffffffdg29/bfbg17/dg14/",
  "dffffbg22/bbfbbfbg62/bfbg10/bg12/9g23/99g15/bf9ff9fdfff9g29/bbbfffffffff9fdbg292/dbg11",
  "/bbfffffffdg29/bfffbffffffb9f9bffffdg137/bffbffbg17/ddf9ffdg14/bff9g44/bff9g30/bg13/9d",
  "f99fbfffbg11/9ffdg46/ddffffdffdg134/dg95/dfffffdg51/bg14/bfffffbfbbbg25/bfbffffffffbff",
  "bg23/9g20/dfffffdfbg18/dfffff9g28/bbg17/dffffbfffffffffbffbg20/dff9ffffbdg17/dffbbbbg2",
  "7/bbg15/dffdg22/bg15/9ff9g16/bfffbbbbg44/9ff9ffdffdg38/dfffdg28/dg38/dffdg133/bg11/bfb",
  "fbbbg16/bfffbg13/bg50/bfbbg129/bg15/bfbbbg17/bg19/bdbdg34/bfbfffffff9ff9g263/bg23/dg16",
  "/bfffffbdffffbg29/bbg11/dffffffff"]

/-- Packed bitset 67 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask67 : Nat := sunMask% [
  "fffffffddbbg14/dddfffffffffdf99g15/ddfffdfdfbg13/dfdg16/bbbbg14/9bffffffffbffbfbg15/bf",
  "bg29/bbffffbg35/bg144/bffbg10/bbfffffbg11/bdf9fdg18/9ffffdfffffffffdfffdg26/b9fffdb9g1",
  "29/dffddffffddfbfbbg17/bff9fd9g10/bbbfbfffffbf99g40/ddffdf9bg128/bbfbfbg27/bffdffdg11/",
  "bfbfffffffdg29/bfbg14/dbfbg132/9ffffbfffffffffddg13/9g26/d9g10/dg18/bbbffffffffd9fffff",
  "fbg249/dg19/dg14/dffdg11/dfffffffffdfdffffffffdffdg27/dfdg134/9ffbffdffbg11/bg11/ddf9f",
  "d9g10/dfffbff9g46/d9g15/bd9ffffffffbfbffff999fffffffffdf9ffbddg11/dffffdg35/bbg10/dfff",
  "ffb9fffffffffbbffbfffffffbfffbg37/bbffffbbbg28/bbg11/bfffffbg10/dfffffffdfffffffffddg1",
  "0/dg23/dfffffdddg39/dddffffdg32/bg15/bbg14/bfffffbfbbbg25/bfbg26/dffddffff9g26/9fffbg1",
  "0/bdffffdffbff9ffffffffdffddg16/bg17/bffffffffbfdfffbg31/d9g10/bfffbffbffbf9bg28/bg15/",
  "dg11/dffdffffffffbffbg17/9g16/bfffbbfbffbfbbffffffffdffdg28/b9ffdffbg17/ddg23/dg22/dff",
  "fffdg179/bbffffffffbfbbbg34/bg50/bfbg503/bg11/bg11/dfffff9g10/bbfffffdg17/dg16/bbg10/b",
  "fffffffff"]

/-- Packed bitset 68 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask68 : Nat := sunMask% [
  "fffffffffbbg14/dfdfffffffffdf99g16/dfffdfdfbg13/dfdg16/bbbbg14/bbg17/dg23/ddg28/dg44/d",
  "g131/bffbffbffffffffbfffffbffffffff9ff9ff9g20/dg18/dg31/dg161/bffbff9ffdg10/b99fbfffff",
  "bg47/dfbbg128/bbfbfbg24/bffbg19/bg37/bfbg15/bfbg12/bbfffffbg28/bg14/bfbg45/bg20/bffffb",
  "fffffffffdg14/9g26/9g11/dffdg14/bbbfffffffff9bffffbfbg269/dfbg12/dffdbg10/bbffffffffdf",
  "dg11/dg15/bfffbfffffff9g139/bfffffbffbffffffff9g11/dff9ffdg14/bff9g62/bffbbg11/bffdf9f",
  "ffffffffdf99fbdffbg11/dffdg35/bg11/dfffffbg273/bg16/bg14/bfffffbfbbbg25/bfbbg34/9g10/b",
  "fffffffffdffbffdg20/dfffff9g11/dg16/bbg10/bfffffbbffffffffbbffffbffbg20/dff9fffffdg10/",
  "bffffffdffbbbbg27/bbg15/dbg24/bg15/9df9g16/bfffb9fbg17/ddg27/bfffdfbbg17/dg24/dg22/dff",
  "fffdg179/bbffffffbfbfbbbg34/bg50/bg136/bfffbfffffffbfbbbfffbbg33/dfdg17/ddg15/bfbg16/b",
  "g257/bg11/bg11/dfffffdg10/bbfffffdffffbg12/dg17/bg10/bfffffffff"]

/-- Packed bitset 69 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask69 : Nat := sunMask% [
  "fffffffbfbbffffdfffffffff9fdfbffffffdff99g13/dffdfff9fdfbg24/dfffdffbbbbbg14/b9fbfdg10",
  "/dg26/ddg20/dffdffdfdg15/dg28/ddg130/bffbfffffdfffffbfffffbffdfffdf9ff9g23/dg26/dffddg",
  "13/9g132/dbfffbbfbbbg13/dfdffddffdf9ff99bffb9g10/b99fbbbbfbb9g40/ddffffd9b9g123/dg25/9",
  "fbffffffbff9fbfffdg12/bbfffffffdg29/bfbbg14/9f9g12/bbg15/dfffffddfdfff9bfbb9bg10/bfbfb",
  "fbdbg28/dg13/dbfffffbb9fbffbfbg10/dfffffffffdfdfffdffdffff99ff9bdbfffffffffb99ff9fddff",
  "9g17/dg11/bbbfffffffff9ffbff9f9g124/bfffbg11/bfbfffffbfffffffffbg29/bfbg15/bg13/bg17/b",
  "fffffffbg24/bdffdff9ff9bbfff9bg10/bfbfff9fbfdfdg14/ddg11/bfffbfffffff9ffbffbfffbg129/b",
  "ffffffffbffbfffff9g11/dfffff9ffffffffbffbffbff9dg25/dffddffffbffffffffdg12/dffbfbffbbg",
  "11/bffdf9ffddfddfdffddff9ffbg11/9fb9ffdg19/bfffffdffffffbfbffffffff99ffbfd9f9g134/dg14",
  "/dffdffddffffddffffdg38/dg23/dfffffdg34/bg13/bfbbg13/bbfffffbfbbbg17/bfffffffbfbbfffff",
  "ffbbfffffbg19/dg10/bbffffffffdffdffffb9ffffffffdffffffffdfffff9g20/dffdffffbbg16/b9fff",
  "fbfffbg19/bfffffffffbffbffffb9ffffffffbfbffffffdffbbbbg14/9ffffffffdfffbbg15/dbfdfffff",
  "fbg15/bfbfffffffddfddf9ff9bg13/bfbbbbb9fbdg19/9fffffdffddffbbbbbffffff9fffffdfb9fbg12/",
  "dg27/dg13/dffddffffddffffdg38/dfffffdffdg127/bfbfbbffffffffbfbbbg16/9fffbbbfffffffffbf",
  "bffdffdg28/ddg14/bffbg128/dbfffbbg10/bfbbbfffbbg12/bg20/9bddg19/9dffffdffddfffbfffffff",
  "ffb9fffffbbbg257/dg10/bbfffffdfffffdffffb9g10/b9ffffb9ffffbbg29/bg20/"]

/-- Packed bitset 70 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask70 : Nat := sunMask% [
  "fffffffbfbbg28/bbg20/bfffbg50/bbg41/dg27/dfdg15/dg160/bffbg11/bg12/df9ff9g50/dffddg13/",
  "9g133/bfffbbfbbbg19/dffdf9ff9fbffbdg12/9ffbbffbb9g41/dfffffbbbg158/bff9fbfffdg12/bbfff",
  "ffffdg29/bfbbg14/9f9g12/bbg22/dfffffbbfbffbg18/bg28/dg14/bfffffbbfffffbg28/dffdffff9g1",
  "8/9ff9fffffbg17/dg11/bg11/9ffbg283/bfffbbffffbg12/bfffffffdg29/bfffbfffffff9ffbffbg133",
  "/bffffffffbffbg17/dfffffdffffffffbg35/dffddg13/dg21/bg11/bffffffffdfddfdffdffffffbg11/",
  "9ff9g22/bfffffdg17/ddffffdff9g156/dg49/dg23/dfffffdg48/bffbg20/bfbbbg25/bfbbfffffffbff",
  "ffffbg40/dffdffffbfffffffffdg14/9g20/dffdffffbbg16/b9ffffbfffbg29/bffbffffbdg20/bbbbg1",
  "4/9ffffffffdffffbg15/dffdg22/bg10/dfddf9ff9g14/bffffff9g22/9ffffffffddfffbbffffffff9ff",
  "fffdfb9g249/bffbffffffffbfbbbg16/bfffbg13/bffdg47/bffbg129/bfffbg11/bfbbbg17/bg43/9dff",
  "ffdffddfffbfffffffffbdffffffbbg275/dfffffdg22/bfffffbg30/bg20/"]

/-- Packed bitset 71 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask71 : Nat := sunMask% [
  "g159/dg29/dg176/bffbg11/bffffffffdfffdf9ff9g50/dffdg148/bfffbbfbg26/9ffffbffbdg12/bfff",
  "fffbb9g47/bbbg161/dfffffdg21/dg49/dg35/ddfdfffbbfbffbg12/bffffdbg49/bbffbffbg36/9fff9b",
  "dbg11/bff9g23/dg11/bg148/bg11/bfbg15/bg29/bfbg29/bg17/bg33/dfffffdfffffffffbg12/bfffff",
  "ffdg47/bfffbg138/bffbg17/dfffffdffffffffbg87/bfffffffdffddfdffdffffffbg11/bffbg22/bfff",
  "ffdg26/9g156/dg10/dg38/dg81/bg22/bbbg28/bg63/bdffffffffdg14/9g20/dffdffffbbg16/b9fffff",
  "fffbg29/bffbfffffdg20/bbfbg14/9ffffffffdg23/dg22/bfbfffffffdffddf9ff9bg18/bf9ffdg19/9f",
  "ffffdffdfffbbbbg15/b9fbg54/dfffdg58/dg129/bg11/bfbfbg20/bg197/bffffbg12/bfbg62/dffffff",
  "fdffffbg16/bbg276/dfffffdg28/bbg50/"]

/-- Packed bitset 72 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask72 : Nat := sunMask% [
  "fffffffffbbg16/dg26/dffdfffbfdfbg24/dfffdg21/b9fbg69/dg15/dg160/bffbg11/bfffffbg35/dg2",
  "6/dffddg13/9g175/b9g11/d9fbfffffbg49/b9g180/bbg55/bfbg12/bbg31/bfbbg14/bfffbg43/bg35/d",
  "fdg29/d9ff9fdfff9g17/dg23/9fffffbf9g271/bg15/9bg20/dfdg39/9ffbffbfffbg129/bffffffffbff",
  "ffffff9g26/bfffffbffdg26/dffddg13/dg17/bfffbg11/bffdf9g15/9ffbg11/9fb9g22/bfffffdg17/d",
  "dfffffbf9g167/dg38/dg23/dg40/bg13/bfbbg14/bfffffbfbbbg36/bffffffbg30/bg17/bbg23/bg46/b",
  "bffffffffbg37/b9g17/dffbbbbg14/9ffffffffdg21/bfdg22/bg33/bfffffb9g22/9fffffdfffdg13/9f",
  "ffffffb9g59/ddffffdfffffdg179/bbffffffffbfbbbg20/bbg47/ddg14/bffbg133/bg11/bfbbbfffbbg",
  "33/dfdg20/9dffffdffddg13/bdffffffbbg268/bbg16/b9g11/dfffffdffffbg51/"]

/-- Packed bitset 73 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask73 : Nat := sunMask% [
  "fffffffffbbg50/bfffbg50/bbfbg69/dg15/dg160/bffbg11/bffffffffdfffdg28/dg26/dfffdg151/bb",
  "fbg35/bg12/9fbbffffbbg47/bfbg285/bffbg18/bg49/bbffbg25/dfdg15/9bdbg10/dbff9fdg21/dg304",
  "/dg15/bg12/bfffffffdg16/ddg29/bfffbg129/bffffffffbffffffffdg26/bfffffbg29/dffddg47/bg2",
  "0/bffbg11/bfbbg22/bg32/bg149/dffdg14/dg38/dg78/bfbbg13/bbfffffbffbbg17/bg156/bg37/b9g1",
  "7/dfffbbbg14/9ffffffffdg21/bfdg22/bfbfffffffdfffdg25/b9g22/9fffffdffddg21/b9fbg57/ddff",
  "ffdfffffdg179/bfffffffffbfbfbg20/bbg15/dg31/dg152/bbg10/bfbfbg38/9g22/9dffffdffddg20/b",
  "bg276/dg10/b9g11/dfffffdffffbbg50/"]

/-- Packed bitset 74 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask74 : Nat := sunMask% [
  "ffffffffd9bffffbfbffffffffddg11/99g15/ddfffff9fbg15/dg17/bbbg14/dbfbg129/dfbfff9fbg21/",
  "dg16/9ffbfffdfbg15/dg16/bbfbffffffffddffffdffbffffffdf99ffffffdfffbffffffbdfffffffdff9",
  "dfdfd9g17/9ffffdg13/dg26/b9fffdfdg129/dffdffffffffbfbbg17/bffdfd9g10/999fbfffffbf99bg2",
  "7/bfbfffffffffddffdffbg128/bbfbbbg24/bffbbg17/bbfbfbfbg30/bffbbg14/bfbg128/9ffbbfbffbb",
  "ffffffffdg10/9fff9g22/bffb99bfffffffffdffdg13/bbbbbffffffff99fffdbfbg129/bg17/bg41/bg2",
  "9/bg17/bg11/dg19/dbbffffffddffffdffdbg10/dbffffffffdfdg11/dg14/bbfffbfffffff9fdg134/9f",
  "fbbfbffb9fbfbfbfff9bg11/d9fdfdfbfffffffff9fbfbffbg32/bfbfbfffffffffd9g14/bbd9ffffffffb",
  "ffffffdd9fffffffffdf9fffddg15/b9ffffbfdg12/dg15/bg11/dfdfffbdg148/dddfffffffffdffffffd",
  "dg15/dfffffdddg39/dddg20/bffbbbg27/bbg14/bfffffbffbbg24/bbfbbg10/bg14/dfddfffff9g10/dd",
  "dfffffff9ffbbfdfd9bg10/bdffffdffbff9g11/ddg13/bfbbg10/bfffffdbffffffff9f9fffbffbg20/df",
  "f9ffffd9g10/bfffbff9ffbf9bg11/dg16/bg15/dg11/dfddg26/ddfdg21/dffffffddg11/dg28/ddffdfd",
  "g18/ddg10/ddg11/dg22/dfffffdg41/dg137/bbfffffdbfbfbbbfbff9bfffffffdfdfffdfdg11/99g20/d",
  "fddg26/bfbfffffffbg126/bg11/bfbbfff999ffffffffddfffffffbg10/bbffb9fdffbddg12/dg14/bfbg",
  "11/d9g14/bbffbfffff9fbfbfbfffffdfffffff9fffbg15/9f9ffdfffff99g27/bbbfbg154/bg11/bg11/d",
  "g16/bbfffff9ffffb9g11/dg16/bbg10/b9ffffffff"]

/-- Packed bitset 75 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask75 : Nat := sunMask% [
  "ffffffffdbg17/dg11/99g15/ddfffff9fbg15/dg17/bbbg14/dbg133/bfffbfbg38/9ffbfffffbg32/bbf",
  "bffffffffdfffffdg11/bbg10/bg18/bdfdfdg18/9ffffdg13/dg26/b9fffdfdg129/dffdffffffffbfbbg",
  "17/bffdfd9g11/bbfbfffffff99g40/ddffdg131/bbfbfbg27/bg59/bg15/bfbg128/9fffffffffbffffff",
  "ffdg14/9g22/bfffdg11/dffdg13/bffbbffffffffdfffffffbg249/dg19/dfffffffffdffffdffdg11/df",
  "ffffffffdfdg11/dg27/dfdg134/9ffbfffffb9g10/bg11/ddfdfdfbfffffffffdfbfbg35/bfffbfffffff",
  "ffd9g14/bbd9ffffffffbffffffdg11/df9fffddg16/dffffbfdg12/dg15/bg11/dfdfffbdg148/dfdffff",
  "fffffdg23/dfffffdddg39/dddg134/dffdfffffdg11/dg12/bfdffdbg11/dffffdffbffdg11/ddg13/bg3",
  "1/dg35/ddg17/dg50/dg11/dfddg29/dg41/dg28/ddffdg20/ddg10/dg12/dg22/dfffffdg179/bffffffd",
  "bfbfbbbfbfffbfffffffdg20/9g20/dfddg26/bfbg264/9fffbfbg33/dfdffdfffff99g27/bbbfbg154/bg",
  "23/dg16/bffffffdg17/dg16/bbg10/bbffffffff"]

/-- Packed bitset 76 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask76 : Nat := sunMask% [
  "fffffffffbbg16/dg11/99g22/9fbg15/dg35/bfbg131/bfffbfbg38/bffbfffffbg53/bfffffffffbg10/",
  "bffffffbffffffffdff9dfdg20/dg18/dg27/bfffdg143/bfbbg17/bfffff9g10/bbbfbfffffbfbg45/dff",
  "bg128/bbfbfbg24/bffbg19/bg55/bfbg134/bffbfffffffffdg10/9fff9g25/b9g11/dffdg26/9ffffdff",
  "bg269/dffffffffddffffdffdg21/dfdg11/dg27/dg136/bffbffbffbdfbffffffffbg11/dffdg17/bffbg",
  "62/bffbffffffffbffffffffbg32/bbffffbg48/bg149/dfdfffffffffdg23/dfffffdfdg95/bbg14/bfff",
  "ffbffbbg63/bg24/bffffbbg10/bg11/bg40/bffffffbffffffffbfffffbg26/bfffff9g10/bfffbff9ffb",
  "fbbg44/dg41/ddfdg21/dg19/dg32/dg45/dg22/dfffffdg179/bbfffffdbfbfbbbg13/dg20/bg20/dfddg",
  "26/bg136/bg11/bfbfffffbbg33/dfdfffdg13/dg44/bfffbfffffdfbfbfbg13/bg19/bfbffdfffff9bg18",
  "6/bg11/bg11/dg16/bbfffffdffffb9g11/dg28/bfffffffff"]

/-- Packed bitset 77 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask77 : Nat := sunMask% [
  "ffffffffddg17/dg11/9bg22/9g17/dg34/dg132/dfbfff9fbg47/bg15/dg44/df99g10/bg18/bdfdfddg1",
  "7/9ffffdg41/9fffdfdg129/dffdffffffffbfbbg17/bffffddg14/bfffffff99bg39/dfffdg134/bfbg51",
  "/bg53/bg128/9fffffffffbffffffffdg14/9g26/dg11/dffdg31/dg132/bg59/bg47/bg11/dg19/dg14/d",
  "g24/dg13/dg164/9ffbg17/bg11/ddfdfdg15/bg49/dg15/bbd9ffffffffbffffffdg11/df9fffddg16/df",
  "fffbfdg46/bdg148/dfdfffffffffdg23/dg184/dfddfffffdg11/dg12/bfdfddg17/dffbffdg11/ddg33/",
  "dg11/dg54/dg50/dg11/dfddg29/dg28/ddg11/dg28/dfffdg45/dg28/dg186/dbfbffbbg13/dfdfffffdg",
  "73/bg256/9fbfbfbg38/dfffff9bg186/bg65/dg28/bfffffffff"]

/-- Packed bitset 78 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask78 : Nat := sunMask% [
  "fffffffff9g17/dg35/dg17/dg35/bg133/bg53/bg53/bffffffdff9g10/bg21/dg20/dg46/bfffdg131/d",
  "ffdffffffffbfbbg23/9g14/bfffffffbfbg43/dg134/bfbg105/bg147/dg40/bdg11/dffdg31/dffbg249",
  "/dg19/dbbg12/dfffbg20/dg13/dg164/9ffbffffffdg10/bg14/dfffbg13/bg77/bg42/bffffbg48/bg14",
  "9/dfdg17/dg21/dfdg176/dffdg17/ddg13/dff9bg16/dg17/ddg27/bffffffbffffffffdg38/dg17/dg17",
  "/dg32/dg11/dffdg51/dfffffffdg11/dg32/dg74/dg179/bffffffdffbfbfbfbffbbg15/dg73/bg126/bg",
  "54/9ffffbdg68/dfbfbfbfffffdg32/dfffff9bg198/bg53/dg28/bfffffffff"]

/-- Packed bitset 79 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask79 : Nat := sunMask% [
  "fffffffffbbbg15/5dg22/13ffff77ffbfdfbg28/dfffff7g14/bb1fbfffffff7g47/7g59/7g15/bg45/3f",
  "ffffffbg53/bffffffbffbffffffffbfbfffffbbg16/bffffffdffffffffdffdffbfbg21/dffd5g13/9fbg",
  "135/bbfbffffffffbfbbg22/b9fffbf99ffbbbbfbbffffbbbfbg44/bb9g167/7fffbf3ffbbffbbg31/7g23",
  "/bf3g12/bbfffffffbffbffff7g15/bb33ffff73ff7f77ff3f7fbg25/7ff7g14/bbf7ff7f7g27/dfdg23/d",
  "ffffffffb9fdffb9g17/dg22/b9bffffbb9g174/7fffff7g88/7fbg15/13ff9ff3fffff3ffffffffdfdg14",
  "/ddffffffff7fffff7fffffffddff7ffbf7g128/bffbbfffffffbfbfbfffb1g16/bfbffff51fbfbf7f9ff7",
  "g26/dffdffffff7fffffffdfffffffbfffffffffbffbbfffffffbfffbffffbg15/bff3ffbg10/bbffffbg1",
  "8/7g29/bfbg29/7g21/7g97/5g17/5fffffffff7f77fd7fffffffdg14/d7g22/dfff7ffffdg45/bf33ff3f",
  "b3fffffffbbf7fffbffbbg19/7ff7g13/bfff3ff3f7g28/bbg16/bb3fffff3fffff7g10/bg24/7g15/bf3f",
  "ffbbffffffffb3g36/b1fff3f3ffbbbfff93f5ffbfbbg14/dffffffffdg21/bfdg63/dfffffffdg14/dfff",
  "ffdfffdg13/dffffffffdg29/7g18/7ffff57g16/dg24/7g152/7fbbbfffffffbfbbbg21/dffffffbffffb",
  "fbg31/7fddg14/3g136/bg11/bfbfbfffbbg21/bg10/d9fdffbdbg15/ddffffdffddg14/dfffffbf9g20/b",
  "fbfbfffffdg14/bbf3fffffffbbbf3f9dfffff9bg16/dffffdfff5g13/9fbf3g147/bbfffff3g16/b1ffff",
  "f9ffffbb7ffffdffffb9g23/dffffff7fffffffffbfffffffff"]

/-- Packed bitset 80 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask80 : Nat := sunMask% [
  "fffffffffbbg16/dg35/dfbg50/bbfbg246/bffbg10/bffffffbg16/bg18/dg26/dffddg13/9fbg173/b9g",
  "10/bbbfbbffffbbg47/bbbg180/bbg55/bfbg12/bbg31/bbbbg14/bg47/bg35/dfdg32/bffdffb9g17/dg2",
  "2/b9bffffbbbg271/bg15/9bg11/bffffffffdfdg14/ddg22/ddfffffbg130/bffbffffffffbfbfffffbbg",
  "16/bfffffffffbfbfffbg29/dffdg32/bffbbfffffffbfffbffffbg15/bffbg13/bbffffbg48/bg151/dg1",
  "7/dg117/bfbbg14/bfffffbffbbg36/bffffffbg48/bbg23/bg40/bfffffbbffffffffbbg36/b9ffffffff",
  "bfbfffbbfdffbfbbg14/dffffffffdg21/bg65/dg22/dfffffdfffdg13/dg80/dg179/bbffffffffbfbbbg",
  "33/bg35/ddg14/bg136/bg11/bfbfbg38/dfdffbg23/dffdg23/bg20/bfbfbg20/bbfffffffffbfbfbffdf",
  "ffff9bg16/dffffdfffdg13/9fffbg154/bg16/b9g10/bbfffffdffffb9g23/dg16/bfffffffff"]

/-- Packed bitset 81 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask81 : Nat := sunMask% [
  "fffffffffbbbg49/bfffbg50/bbfbg246/bffbffffffffbg41/dffdg26/dfffdg152/bfbg35/bg12/bffbf",
  "ffffbg47/bfbg285/bbfbg14/bg83/dfdg33/9fdfff9g17/dg29/bb9g287/9bg20/dg16/ddg29/bg133/bg",
  "10/bffffffdg16/bg45/dffdg22/bg46/bg16/bbffffbg50/bg149/dg17/dg14/dg23/dg78/bfbbg13/bbf",
  "ffffbffbbg174/bg37/b9g14/dffdffffbbg14/dffffffffdg21/bfdg63/dg22/dfffffdfffdg22/dg251/",
  "bg83/dg152/bg53/d9ffffbfbg15/ddffffdffddg20/bfdg262/bbg22/b9g17/dffffb9g23/dg26/"]

/-- Packed bitset 82 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask82 : Nat := sunMask% [
  "fffffffffbg17/5dg34/dfbg34/7g16/3fbg131/bg53/bg53/bfffffffffbg10/bffffffbg16/bg18/dg26",
  "/dffd5g15/bg147/bffbg23/9g14/bbffffffffbg44/bfbg167/7g45/7g25/bg147/dg40/b9g17/dg31/bg",
  "269/7fbg15/53g20/dg16/ddffffffff7fffff7g16/7g131/bg10/bfbfffbbg16/bfbg43/dffdffffff7g3",
  "7/bg24/bg16/bbffffbg48/bg31/7g119/5g17/dg15/7fffffffdg15/7g79/77g16/7g27/7ff7g20/7f7g4",
  "6/bb3g47/7g15/bffffffbffffffffbg37/b1g14/b7f5ffffbbg14/dffffffffdg87/dfffffffdg14/dfff",
  "ffdfffdg52/7g18/7g22/dg24/7g154/bfbg33/dg45/7fdg15/7g136/bg54/dffffbdbg21/dffdg44/bfbf",
  "bfffffdg14/bbg16/dfffff9bg16/dffffdfffdg172/3g35/dffffb9g23/dg16/bfffffffff"]

/-- Packed bitset 83 in the quad geo6r03neg z certificate. -/
noncomputable def certificateQuadGeo6R03NegZMask83 : Nat := sunMask% [
  "fffffffffbbbg15/7g23/77g12/bg34/7g15/b7fbg249/bg17/bg16/bffffffdffffffffdffdffffbg21/d",
  "ffd5g190/bg15/bffffffffbg44/bg169/7g45/7g89/bg83/dfdg23/dfffffffff9fdffb9g17/dg29/bg27",
  "3/bg15/13ffdff7g14/dg16/ddffffffff7g20/bf7g131/bbfffffffffbfbfffbbg16/bfbg13/dg29/dffd",
  "ffffff7g15/bg21/bg24/bg16/bbffffbg18/7g61/7g119/5g17/5g14/dffffffffdg14/dg78/bf33ff7ff",
  "7fffffffbbf7fffbffbbg22/7g22/7g128/bg37/b1fff7f7ffffffff97f5ffffbbg14/dffffffffdg87/df",
  "ffffffdg14/dfffffdfffdg52/7g18/7g47/7g154/bg35/dg45/7fdg152/bg53/d9ffffbdbg21/dffdg54/",
  "dg14/bg16/9dfffff9bg16/dffffdfff5g165/bbfffff3g35/dffffb9g23/dg26/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R03NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R03NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R03NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R03NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R03NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R03NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R03NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R03NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R03NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R03NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R03NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R03NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R03NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R03NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R03NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R03NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R03NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R03NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R03NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R03NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R03NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R03NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R03NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R03NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R03NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R03NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R03NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R03NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R03NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R03NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R03NegZMask30
private noncomputable def m30 : Nat := (sunMask% ["g3600/"])
private noncomputable def m31 : Nat := certificateQuadGeo6R03NegZMask31
private noncomputable def m32 : Nat := certificateQuadGeo6R03NegZMask32
private noncomputable def m33 : Nat := certificateQuadGeo6R03NegZMask33
private noncomputable def m34 : Nat := certificateQuadGeo6R03NegZMask34
private noncomputable def m35 : Nat := certificateQuadGeo6R03NegZMask35
private noncomputable def m36 : Nat := certificateQuadGeo6R03NegZMask36
private noncomputable def m37 : Nat := certificateQuadGeo6R03NegZMask37
private noncomputable def m38 : Nat := certificateQuadGeo6R03NegZMask38
private noncomputable def m39 : Nat := certificateQuadGeo6R03NegZMask39
private noncomputable def m40 : Nat := certificateQuadGeo6R03NegZMask40
private noncomputable def m41 : Nat := certificateQuadGeo6R03NegZMask41
private noncomputable def m42 : Nat := certificateQuadGeo6R03NegZMask42
private noncomputable def m43 : Nat := certificateQuadGeo6R03NegZMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo6R03NegZMask44
private noncomputable def m44 : Nat := certificateQuadGeo6R03NegZMask45
private noncomputable def m45 : Nat := certificateQuadGeo6R03NegZMask46
private noncomputable def m46 : Nat := certificateQuadGeo6R03NegZMask47
private noncomputable def m47 : Nat := certificateQuadGeo6R03NegZMask48
private noncomputable def m48 : Nat := certificateQuadGeo6R03NegZMask49
private noncomputable def m49 : Nat := certificateQuadGeo6R03NegZMask50
private noncomputable def m50 : Nat := certificateQuadGeo6R03NegZMask51
private noncomputable def m51 : Nat := certificateQuadGeo6R03NegZMask52
private noncomputable def m52 : Nat := certificateQuadGeo6R03NegZMask53
private noncomputable def m53 : Nat := certificateQuadGeo6R03NegZMask54
private noncomputable def m54 : Nat := certificateQuadGeo6R03NegZMask55
private noncomputable def m55 : Nat := certificateQuadGeo6R03NegZMask56
private noncomputable def m56 : Nat := certificateQuadGeo6R03NegZMask57
private noncomputable def m57 : Nat := (sunMask% ["g3600/"])
private noncomputable def m58 : Nat := (sunMask% ["g3600/"])
private noncomputable def m59 : Nat := certificateQuadGeo6R03NegZMask58
private noncomputable def m60 : Nat := certificateQuadGeo6R03NegZMask59
private noncomputable def m61 : Nat := certificateQuadGeo6R03NegZMask60
private noncomputable def m62 : Nat := (sunMask% ["g3600/"])
private noncomputable def m63 : Nat := certificateQuadGeo6R03NegZMask61
private noncomputable def m64 : Nat := certificateQuadGeo6R03NegZMask62
private noncomputable def m64c0 : Nat := certificateQuadGeo6R03NegZMask63
private noncomputable def m65 : Nat := certificateQuadGeo6R03NegZMask64
private noncomputable def m66 : Nat := certificateQuadGeo6R03NegZMask65
private noncomputable def m67 : Nat := certificateQuadGeo6R03NegZMask66
private noncomputable def m68 : Nat := certificateQuadGeo6R03NegZMask67
private noncomputable def m69 : Nat := certificateQuadGeo6R03NegZMask68
private noncomputable def m70 : Nat := certificateQuadGeo6R03NegZMask69
private noncomputable def m71 : Nat := certificateQuadGeo6R03NegZMask70
private noncomputable def m72 : Nat := certificateQuadGeo6R03NegZMask71
private noncomputable def m73 : Nat := certificateQuadGeo6R03NegZMask72
private noncomputable def m74 : Nat := certificateQuadGeo6R03NegZMask73
private noncomputable def m75 : Nat := certificateQuadGeo6R03NegZMask74
private noncomputable def m76 : Nat := certificateQuadGeo6R03NegZMask75
private noncomputable def m77 : Nat := certificateQuadGeo6R03NegZMask76
private noncomputable def m78 : Nat := certificateQuadGeo6R03NegZMask77
private noncomputable def m79 : Nat := certificateQuadGeo6R03NegZMask78
private noncomputable def m80 : Nat := certificateQuadGeo6R03NegZMask79
private noncomputable def m81 : Nat := certificateQuadGeo6R03NegZMask80
private noncomputable def m82 : Nat := certificateQuadGeo6R03NegZMask81
private noncomputable def m83 : Nat := certificateQuadGeo6R03NegZMask82
private noncomputable def m84 : Nat := certificateQuadGeo6R03NegZMask83

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [30936, 22286, 230809, 27425, 88375, 22294, 261386, 63110, 63121, 22381, 54813, 50690, 155138,
    129396, 151916, 83119, 195, 235660, 75796, 145397, 137148, 242775, 99561, 99538, 235642,
    127163, 35296, 129872, 75665, 127037, 225687, 31581, 31015, 85436, 63335, 33598, 37248,
    214833, 712, 360, 55035, 37651, 127187, 48315, 31124, 27757, 34885, 129417, 146735, 9854,
    170187, 75928, 275242, 184142, 91564, 39148, 63424, 236160, 127681, 127426, 63809, 9959,
    40993, 257830, 317395, 9783, 265801, 38706, 1005, 234867, 40400, 91847, 30205, 117885, 23743,
    10550, 155270, 28428, 170381, 134085, 119534, 1411, 38737, 23925, 64653, 31523, 235956, 64002,
    41189, 251659, 55464, 127384, 279044, 10814, 129962, 195254, 37612, 181365, 48323, 49875,
    34521, 173096, 305257, 203616, 302537, 164754, 127567, 76300, 10735, 86945, 252613, 89136,
    80501, 183510, 55539, 86966, 81057, 56001, 1762, 287342, 3303, 314508, 39246, 56946, 30249,
    100966, 65019, 35862, 190076, 238287, 28465, 325872, 112258, 117934, 147061, 28205, 303236,
    225775, 176492, 261853, 13054, 64758, 236802, 138013, 118019, 117944, 11538, 152738, 236567,
    242015, 56707, 127715, 295077, 41455, 288948, 131167, 192089, 220016, 56742, 236219, 100380,
    120912, 166711, 83783, 80478, 28958, 266066, 262318, 120863, 252340, 278833, 121546, 77565,
    101701, 211030, 118206, 176564, 31783, 94178, 3651, 185757, 185773, 110151, 114556, 87078,
    238122, 266947, 52002, 105469, 307489, 130381, 130008, 290700, 110271, 278623, 297660, 118130,
    127915, 211945, 34023, 185406, 134672, 24879, 257392, 156497, 86477, 154413, 238308, 78043,
    313369, 131806, 3374, 147465, 2005, 190115, 67621, 134961, 303295, 48407, 322985, 191666,
    53370, 318239, 56537, 185280, 200207, 105046, 131510, 250803, 56621, 270288, 303845, 176426,
    112169, 35974, 56630, 231502, 14392, 222457, 195453, 235128, 235802, 43817, 190289, 13428,
    67766, 103619, 3714, 253037, 28317, 93955, 335489, 53172, 253227, 129656, 110228, 210224,
    144728, 287288, 121774, 38896, 83964, 128548, 4116, 258865, 243708, 13708, 78549, 122481,
    13733, 51601, 186289, 156600, 201473, 80980, 207301, 39093, 84352, 146051, 253361, 248792,
    175826, 122772, 12893, 300270, 4814, 52630, 93459, 137950, 171113, 271123, 267366, 65812,
    56852, 266305, 134998, 57893, 184204, 109808, 293965, 341803, 284183, 340910, 185959, 67655,
    144997, 200226, 197009, 177314, 13462, 132043, 90240, 166317, 177508, 235817, 166369, 147641,
    215901, 122365, 106317, 68638, 42630, 66990, 166416, 112881, 13777, 253096, 42897, 339796,
    331896, 132565, 272932, 165895, 68887, 198101, 186111, 251099, 294740, 290417, 24971, 12902,
    50042, 3172, 181840, 59093, 77118, 200335, 12559, 306170, 144710, 13245, 118184, 93020,
    231481, 302600, 198201, 86342, 67925, 29160, 138637, 152196, 115396, 175621, 270306, 24809,
    192378, 85510, 43721, 103007, 174012, 154420, 49967, 173645, 4774, 165125, 293217, 84038,
    128656, 227048, 278873, 326568, 159782, 162791, 223762, 253546, 348603, 222672, 267671, 87696,
    309419, 110446, 181963, 311989, 99130, 276554, 69604, 171773, 184304, 167115, 69852, 154597,
    348622, 332670, 348629, 244330, 167206, 227414, 16349, 256967, 262384, 263722, 348651, 183993,
    5492, 5538, 297955, 294054, 263823, 90646, 222837, 295328, 337826, 348666, 220514, 348681,
    300434, 44472, 273324, 216847, 332000, 348701, 342862, 301973, 162874, 280210, 70532, 193187,
    116895, 139871, 184428, 279079, 160091, 251254, 214635, 17085, 293730, 336904, 259344, 5920,
    263030]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [270501, 348714, 300953, 59569, 309944, 208353, 132704, 327215, 267126, 345113, 294234, 302677,
    254313, 238989, 249821, 270628, 348733, 337888, 284687, 228206, 270663, 272328, 123725,
    266870, 220627, 149712, 149745, 287859, 306570, 17707, 344456, 287880, 162996, 309115, 311440,
    45467, 193633, 298235, 71730, 337551, 348746, 210505, 298286, 208627, 322411, 287958, 348766,
    307967, 261597, 341572, 223037, 323694, 71953, 272557, 275485, 124151, 270722, 45832, 348777,
    132870, 268504, 239197, 157938, 217633, 124193, 280641, 72211, 278993, 256694, 168214, 285982,
    341855, 72328, 235293, 45982, 228626, 7413, 295705, 7576, 214178, 303533, 145776, 7707,
    275523, 168447, 344827, 30695, 135610, 36808, 292089, 202900, 335281, 283627, 336435, 304461,
    198876, 245430, 348786, 135702, 144376, 60743, 18902, 274683, 348810, 348820, 296871, 269178,
    18920, 248309, 61157, 217966, 298615, 61169, 19085, 288219, 295924, 224616, 19172, 348835,
    200595, 348861, 348871, 254886, 125237, 264470, 46633, 330704, 179748, 278295, 300011, 73096,
    150746, 125423, 53724, 326289, 46863, 222106, 230357, 239566, 348880, 348903, 205055, 347039,
    310271, 189664, 316879, 218267, 187652, 264635, 347111, 319701, 303095, 183739, 325143,
    281568, 150973, 205168, 324561, 206141, 205196, 61559, 281025, 281076, 303187, 292571, 246018,
    262110, 141821, 348924, 201129, 260365, 282317, 239811, 348941, 117270, 20645, 97640, 188242,
    188264, 234520, 274709, 348944, 231007, 250167, 237593, 35241, 315996, 30805, 194756, 201451,
    265697, 327055, 246530, 74657, 219095, 323330, 288840, 264959, 136009, 108885, 21572, 142492,
    348964, 316966, 281607, 348976, 205582, 30859, 242096, 277891, 321949, 34130, 29702, 221282,
    109251]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [221763, 35269, 40781, 9119, 34145, 37194, 80201, 49468, 75454, 29845, 126983, 37838, 37266,
    214789, 158859, 9183, 83080, 242672, 119894, 22573, 27778, 100698, 102346, 119834, 9380,
    29872, 136891, 75607, 91365, 235473, 35502, 48272, 53969, 50745, 22813, 85371, 170073, 261607,
    34239, 246897, 80543, 160455, 30962, 75641, 203531, 22578, 38278, 402, 54916, 49587, 83211,
    27537, 63322, 137243, 207011, 28347, 100930, 219550, 314619, 63389, 134863, 242837, 134079,
    104340, 219602, 29984, 226090, 151942, 57635, 83405, 10939, 170210, 83297, 76437, 38759, 1618,
    164005, 91745, 91864, 38552, 40973, 103784, 101077, 75898, 81045, 88917, 86840, 1514, 112112,
    237276, 183842, 86354, 76874, 104813, 40953, 134927, 82319, 55972, 24290, 76332, 266030,
    31598, 104560, 250430, 52564, 231203, 236771, 166539, 243735, 78672, 55587, 131727, 104923,
    1021, 159010, 100926, 75836, 91052, 134153, 23250, 28433, 104785, 93537, 36142, 173712,
    337680, 121282, 152731, 247121, 201461, 236006, 171284, 101231, 314804, 200862, 43303, 207160,
    215880, 135282, 314580, 221498, 175814, 156411, 220310, 226688, 242053, 253135, 316398, 77696,
    101380, 106620, 27846, 236702, 89340, 23354, 221784, 1613, 63825, 23549, 77220, 80818, 307454,
    118927, 215439, 89755, 166024, 76701, 131892, 155728, 266349, 53325, 232772, 137503, 51448,
    238058, 231739, 284863, 155762, 65484, 336660, 104680, 28270, 136941, 11923, 258572, 185348,
    318892, 177240, 222396, 114433, 250953, 115097, 128240, 186226, 232729, 191367, 58279, 39488,
    58402, 258787, 135262, 123002, 132457, 216060, 148066, 271212, 176986, 211914, 66187, 200387,
    123048, 249384, 52048, 238136, 144414, 131215, 138307, 66257, 232947, 12765, 122616, 24781,
    317307, 89077, 166503, 67286, 123259, 113073, 341029, 94369, 261964, 342755, 69331, 198396,
    111230, 113146, 337815, 302245, 157060, 223892, 167297, 198663, 337795, 337886, 349002,
    268016, 216884, 26382, 349012, 222948, 214603, 45730, 217612, 30679, 332480, 157966, 195821,
    220904, 283500, 320976, 150413, 294322, 342772, 234150, 141472, 145308, 47518, 278337, 342631,
    172495, 342785, 21507, 196564, 260596, 221249, 286795, 169729, 169749]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [75400, 90910, 54799, 27445, 48176, 158888, 82039, 109718, 226005, 133627, 40324, 91518, 31117,
    111938, 9814, 155470, 303367, 104690, 54884, 202228, 111885, 256884, 55831, 700, 127581,
    147202, 25802, 197254, 261787, 37888, 103988, 170998, 55638, 120419, 127463, 83386, 41285,
    131908, 42211, 25343, 206355, 251759, 101254, 216203, 13898, 159695, 309779, 256478, 337713,
    275973, 81694, 241844, 337913, 335739, 288115, 286817, 60809, 334195, 342810]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27445, 27489, 27773, 158888, 63291, 48176, 54946, 27603, 219484, 50722, 11055, 111938, 226005,
    120408, 35831, 83386, 31193, 120538, 155470, 160601, 82039, 98390, 54884, 202228, 111885,
    55831, 41285, 100983, 260798, 14676, 12793, 238244, 222115, 31320, 261787, 133627, 112226,
    222231, 131130, 161555, 127581, 65795, 28228, 42211, 25343, 206355, 87445, 242300, 90119,
    112435, 101254, 121729, 13898, 42915, 320500, 346791, 337703, 302105, 216824, 336870, 81694,
    59856, 276821, 335739, 288115, 286817]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [75400, 90910, 54799, 40796, 30995, 35351, 63291, 242688, 109718, 91518, 86298, 303367, 40324,
    172811, 31117, 9814, 226005, 275229, 133627, 50328, 22858, 219484, 83386, 302229, 147202,
    104690, 171631, 104141, 261787, 184577, 63767, 37888, 170998, 120419, 127463, 11060, 252462,
    232645, 65751, 87030, 131908, 232045, 132241, 184228, 25341, 173832, 191745, 123246, 186085,
    159695, 256478, 198934, 246498, 142398, 349036, 305188, 199883]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [90910, 54799, 34190, 27489, 27640, 63291, 9125, 35351, 27603, 48176, 158888, 91518, 219484,
    109718, 237922, 50722, 111938, 9576, 172811, 38518, 82039, 126994, 98428, 98390, 202228,
    111885, 9814, 133627, 155470, 83386, 112272, 138735, 31320, 261787, 86298, 76009, 173190,
    127463, 41285, 98838, 127747, 131908, 132241, 184228, 206355, 251759, 87445, 138854, 220206,
    186085, 337703, 285619, 256478, 227446, 346859, 81694, 276821, 349054, 349036, 21614]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [221763, 27445, 35269, 40781, 9119, 29809, 80201, 37194, 82039, 75454, 9125, 126983, 37266,
    214789, 158859, 50722, 136895, 22573, 102346, 246897, 222115, 27773, 242672, 27489, 111938,
    158888, 9380, 75607, 119894, 30960, 34239, 119834, 22511, 38278, 48176, 35502, 75641, 54946,
    63322, 22749, 53969, 500, 120538, 203531, 48272, 219484, 22578, 29984, 202228, 134079, 219550,
    100619, 98428, 9775, 31193, 76009, 98390, 63389, 117791, 27603, 35831, 104560, 104340, 41285,
    111885, 40973, 120408, 38759, 83401, 91864, 242837, 243010, 76437, 799, 31809, 225905, 326493,
    164192, 161555, 91745, 10600, 23549, 40953, 155470, 52564, 160601, 118927, 23771, 53325,
    51448, 238058, 134983, 266828, 295176, 316398, 31320, 80551, 91052, 219645, 134623, 889,
    80818, 93537, 104813, 36142, 155831, 307454, 215439, 2379, 128000, 281773, 35783, 200862,
    136949, 250953, 93726, 138217, 258787, 14676, 138920, 271213, 225143, 48615, 121729, 177627,
    171573, 12793, 123172, 183677, 42915, 106620, 165869, 192059, 243735, 131727, 104923, 1021,
    80406, 112226, 24290, 222231, 23250, 131130, 88917, 76133, 173712, 81160, 247080, 188899,
    307376, 12279, 121282, 232772, 195410, 260857, 165013, 42211, 251735, 155762, 230041, 28539,
    336660, 206355, 240353, 242300, 318892, 90119, 112435, 101254, 110011, 159132, 115097, 128240,
    105196, 128276, 43303, 270950, 138553, 105438, 90206, 114565, 101784, 166332, 84254, 216060,
    314580, 66187, 200387, 238136, 131215, 253113, 317307, 242053, 89077, 166503, 115478, 261964,
    198396, 111230, 113146, 346791, 302105, 319340, 319346, 337815, 216824, 81694, 336482, 216884,
    325764, 345681, 276821, 143658, 167862, 329513, 140486, 280601, 172083, 333101, 273754,
    320976, 349062, 337769, 319644, 304548, 269165, 336734, 254962, 141472, 229164, 269303,
    145308, 311348, 224289, 47518, 278337, 241519, 201222, 286795]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [63095, 34145, 100698, 54860, 82089, 28019, 29872, 27778, 52913, 80543, 85363, 27537, 235473,
    261607, 28347, 11055, 207011, 219602, 226090, 38572, 164005, 83386, 263184, 175563, 10948,
    22813, 9398, 63361, 230883, 86840, 32178, 266030, 211770, 104785, 100983, 231203, 238244,
    57635, 101077, 219596, 81045, 297411, 260798, 89755, 337680, 183058, 121394, 302590, 28270,
    136941, 258572, 101231, 314804, 177240, 114433, 106051, 207160, 262697, 148066, 144414,
    253135, 251823, 123259, 320500, 69331, 251894, 233351, 337795, 123743, 123853, 332480, 335739,
    286817, 269218, 324112, 246751]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [63095, 34145, 52750, 54860, 52913, 163378, 85363, 35507, 63361, 82198, 11055, 10948, 232374,
    170059, 263177, 38572, 35374, 83386, 89366, 10751, 9398, 1483, 104785, 100983, 226513, 121394,
    238244, 101077, 56135, 109699, 170307, 38602, 297411, 76883, 114361, 64909, 260798, 231429,
    173380, 337680, 183058, 82622, 2074, 151971, 206389, 136941, 101231, 232697, 114433, 32297,
    81420, 83910, 148066, 30521, 315168, 123259, 110298, 294032, 116783, 111423, 281517, 217197,
    123853, 336562, 286817, 248152, 269218, 214564, 246751]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [54799, 34190, 37838, 34145, 28019, 100698, 27778, 172811, 85363, 63291, 28347, 134863, 88414,
    207011, 235473, 100930, 164005, 9398, 263184, 175563, 22813, 226090, 101077, 171017, 1462,
    86840, 104785, 28302, 207160, 215880, 83297, 82319, 57635, 159010, 249237, 219596, 81045,
    173190, 183842, 98838, 337680, 131908, 302590, 28270, 101231, 314804, 177240, 114433, 106051,
    154375, 144414, 284869, 253135, 69331, 233351, 227446, 337795, 337886, 330502, 346859, 332480,
    245466, 269218]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [63095, 34190, 52750, 40871, 54860, 52913, 163378, 35507, 63361, 63903, 318942, 207011, 82198,
    170059, 226090, 1483, 164005, 35374, 10751, 130386, 226265, 232671, 263177, 1462, 170307,
    265745, 100983, 121394, 207160, 232374, 249237, 81045, 173190, 38602, 76883, 64909, 231429,
    173380, 183058, 137503, 2074, 206389, 232697, 315168, 123259, 342339, 111423, 281517, 123853,
    336562, 330003, 245466, 168571, 279347]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [88363, 221763, 40781, 35275, 80201, 90910, 54799, 34190, 49468, 22337, 75454, 158859, 40796,
    37266, 37838, 30995, 100698, 235473, 50745, 203531, 35502, 48272, 9455, 53969, 27603, 63291,
    224035, 91518, 219484, 402, 9576, 88414, 35351, 49587, 242688, 196709, 134863, 22813, 28347,
    23681, 136891, 22578, 207011, 267316, 242837, 170220, 112112, 89347, 175563, 133619, 83297,
    109718, 33688, 214898, 22749, 57635, 31304, 1462, 88917, 31598, 76133, 104560, 104340, 153539,
    185209, 76332, 134153, 1506, 127463, 11060, 250430, 225905, 209124, 103966, 76874, 40953,
    261787, 86298, 1021, 104970, 159010, 51134, 75898, 30062, 88934, 28433, 137251, 80636, 36158,
    90045, 325566, 42928, 114872, 27846, 37902, 236702, 249237, 91054, 127993, 81045, 76437,
    86840, 23499, 83638, 82512, 104813, 155645, 307454, 215394, 226275, 65751, 12215, 87030,
    98838, 337680, 144887, 131908, 166123, 104680, 28270, 28302, 314804, 173832, 214033, 186226,
    123002, 24620, 220206, 176984, 13595, 38883, 14828, 213816, 115378, 191745, 122616, 83981,
    175814, 185391, 13822, 156415, 24828, 226688, 253135, 77696, 101380, 35013, 186085, 115478,
    55587, 27887, 232645, 137614, 77260, 175587, 78003, 266042, 89755, 155728, 127747, 232772,
    163124, 2465, 1932, 176794, 65484, 336660, 247121, 128170, 11923, 257871, 122198, 3610,
    207160, 232729, 15375, 191367, 122284, 243592, 90206, 128433, 215880, 52841, 156325, 123048,
    106431, 222330, 138307, 232947, 237993, 24781, 170861, 156651, 284869, 166503, 67286, 159695,
    69331, 198396, 111230, 342839, 321474, 259066, 265514, 285619, 278781, 256478, 227446, 202843,
    267087, 157392, 6298, 26382, 6629, 276821, 220790, 7131, 81830, 99300, 30679, 241844, 337671,
    332480, 349082, 220904, 320976, 124244, 72240, 242591, 278337, 342785, 126405, 349036, 305188,
    255607, 85207, 27278, 308559, 199984, 286735, 109132, 169729]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [126983, 9163, 119894, 31117, 102346, 83211, 27778, 137237, 63562, 50328, 314619, 9814, 146666,
    40973, 55972, 120419, 64308, 236771, 105473, 104141, 104923, 101077, 89340, 28400, 230679,
    99708, 219550, 114239, 120911, 147761, 131727, 34263, 76359, 23250, 1618, 221481, 91745,
    302229, 155831, 76884, 311024, 118927, 232960, 146953, 122869, 201461, 43208, 121209, 39488,
    29182, 144414, 129538, 243720, 220310, 13887, 89077, 85972, 106620, 243735, 123246, 122732,
    294898, 342755, 337815, 307853, 217612, 195821, 26579, 214575, 47518, 21808, 231368]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [9119, 27489, 126983, 9125, 50811, 119894, 102346, 83211, 34239, 27640, 153113, 170073, 27778,
    63308, 52564, 64308, 137303, 314619, 55972, 219550, 303602, 237922, 275342, 98428, 31320,
    40973, 101077, 236610, 41285, 164858, 36142, 67297, 165869, 131727, 34263, 24290, 23250,
    131130, 91745, 155831, 118927, 138854, 295176, 144414, 220310, 89077, 166539, 106620, 243735,
    94369, 294898, 342755, 337815, 349012, 259711, 225475, 195821, 47518, 349088, 21808, 231368]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [75460, 9163, 9125, 119896, 109579, 256857, 130262, 89240, 131585, 83211, 102346, 27786, 27640,
    137237, 63562, 129430, 170367, 50328, 63308, 64308, 249211, 137303, 303602, 342884, 105473,
    9306, 104141, 9814, 236766, 127260, 131727, 224974, 76546, 28400, 230679, 120419, 86885,
    129513, 114239, 120911, 201461, 147761, 231763, 98428, 101077, 170998, 23385, 99708, 221481,
    861, 91745, 215637, 266349, 146953, 43208, 101209, 121209, 36305, 84252, 177533, 184271,
    112772, 343895, 144414, 129538, 243720, 38137, 84337, 85972, 106620, 123246, 42980, 334029,
    295568, 157511, 270741, 26579, 214575, 21295, 278372, 126517]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [75460, 27489, 9125, 109579, 63415, 170073, 130262, 256857, 27640, 131585, 137237, 63562, 63308,
    153113, 86885, 64308, 55518, 314619, 30175, 137303, 237922, 342884, 275342, 105473, 40973,
    230679, 221481, 134623, 83455, 303602, 138965, 165869, 98428, 127260, 9585, 64703, 23385,
    131130, 202555, 88702, 38602, 91745, 129513, 224070, 99983, 236849, 147761, 101645, 184271,
    112772, 38137, 85972, 123246, 342755, 251894, 331974, 337815, 140155, 349012, 214575, 296284]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [54799, 29809, 9119, 9125, 34190, 37838, 158863, 40796, 27489, 50722, 129940, 22511, 119834,
    31043, 170073, 83081, 27651, 127131, 34239, 54973, 35502, 251506, 235924, 63308, 258508,
    48272, 53969, 50811, 63291, 27607, 214898, 172811, 75641, 34205, 546, 134079, 63322, 31320,
    219484, 88414, 104574, 27640, 153113, 63903, 297192, 38518, 303602, 237922, 9775, 219645,
    137303, 207011, 265745, 98428, 33640, 158965, 35537, 1618, 38602, 40973, 226090, 314619,
    57635, 1462, 799, 83405, 41285, 86302, 80406, 127351, 249237, 28433, 134623, 164192, 243115,
    246949, 23208, 242837, 152859, 83297, 113803, 144455, 184881, 232551, 10793, 63389, 159010,
    171017, 81045, 30054, 23681, 164005, 175563, 612, 2137, 91888, 236610, 307454, 118927, 53325,
    155192, 3489, 1548, 91667, 232645, 80636, 65631, 190081, 275342, 36142, 215394, 226275, 36158,
    215439, 54075, 128000, 137503, 257596, 238058, 173774, 85937, 165013, 251735, 243483, 184228,
    28288, 312673, 122345, 114565, 223689, 32040, 106195, 295176, 121808, 173225, 33806, 165869,
    114872, 14114, 512, 77165, 1021, 48399, 76332, 131130, 173190, 1698, 65051, 77260, 65281,
    41556, 28007, 12215, 328359, 98838, 120939, 232772, 144887, 25230, 28503, 219801, 260810,
    127777, 24042, 205664, 106051, 207160, 93730, 289272, 262576, 122990, 106221, 284596, 177533,
    253057, 131447, 223730, 14828, 67189, 123082, 215598, 24828, 38137, 67297, 186085, 106767,
    39648, 174016, 122840, 14104, 271241, 23821, 88702, 23549, 144138, 176447, 89755, 35920,
    247080, 24369, 221960, 137428, 78100, 153300, 297623, 163124, 131908, 285154, 130457, 29032,
    131117, 3565, 104680, 121945, 109807, 275356, 53401, 132381, 40500, 247539, 77535, 122198,
    2778, 31986, 143356, 39488, 134271, 183306, 51986, 93800, 90206, 43842, 68575, 101784, 191965,
    156229, 24620, 177627, 66238, 177418, 220310, 24781, 284869, 89077, 78714, 222065, 133815,
    29375, 94084, 104040, 30559, 216129, 130133, 100000, 263514, 297226, 198396, 244199, 69666,
    69759, 204119, 53563, 328386, 302107, 343908, 320301, 337815, 349108, 233351, 349121, 220471,
    252480, 349146, 52248, 342339, 113208, 330502, 346859, 331443, 202857, 26336, 349012, 261059,
    214052, 276821, 71604, 233704, 149899, 45594, 213930, 316226, 280601, 99306, 152379, 284930,
    179052, 72097, 349154, 99382, 140766, 349176, 245466, 179434, 236034, 241426, 269165, 19011,
    61326, 287077, 306856, 229020, 144203, 8558, 349197, 264560, 292403, 125616, 205148, 269303,
    349054, 191006, 290110, 130817, 270859, 321221, 231103, 329674, 20667, 349210, 142153, 304812,
    199534, 349229, 296274, 47518, 301497, 342785, 40183, 229796, 205560, 27278, 181136]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [221763, 80201, 90910, 40781, 126983, 75454, 214789, 37194, 49468, 22573, 91365, 235473, 203531,
    49587, 27778, 91518, 102346, 111938, 100619, 136895, 246897, 30995, 230827, 219550, 22813,
    22749, 85363, 27773, 50989, 225674, 9576, 111833, 109718, 98390, 48176, 9380, 111885, 28347,
    267316, 1506, 91745, 10600, 130386, 170210, 100698, 38278, 22578, 134863, 76874, 155831,
    185391, 119894, 40953, 24290, 23869, 89567, 76437, 31598, 250430, 112112, 76170, 104813,
    51448, 123002, 253135, 232374, 131727, 1402, 55972, 104970, 155470, 91052, 31618, 52564,
    137614, 159060, 11607, 87030, 266349, 65841, 103840, 231739, 155762, 65484, 35783, 206355,
    28270, 114433, 257863, 215880, 176984, 38883, 78511, 66294, 13822, 317307, 242053, 166503,
    106620, 243735, 173979, 115478, 94369, 342755, 69331, 285619, 202843, 302295, 45610, 259711,
    225475, 60486, 267145, 275609, 278337, 108736, 21808]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [0, 221763, 80201, 126983, 37266, 214789, 29838, 50672, 75434, 52750, 37194, 40871, 22573,
    126994, 75541, 136895, 203531, 158888, 163378, 202228, 102338, 164312, 35831, 138, 22749,
    146710, 120538, 219550, 246897, 111885, 111938, 27773, 31193, 91745, 267316, 51134, 35374,
    83455, 52564, 80647, 226265, 232671, 48176, 80488, 112226, 175464, 10751, 155831, 12130,
    68266, 243833, 80551, 91052, 76437, 225905, 10600, 104813, 336158, 64909, 173380, 50444,
    155762, 90117, 177240, 110011, 270950, 85690, 238136, 317281, 42915, 330939, 182071, 216824,
    225475, 330003, 130682, 319644, 168571, 349245, 336734, 254962, 133102]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [38267, 88363, 0, 80201, 29838, 90910, 130262, 49468, 203531, 163378, 35275, 49587, 75460,
    134849, 40307, 22337, 30995, 131585, 98514, 202555, 22749, 37902, 23247, 221481, 87030,
    109718, 51018, 56678, 88917, 76437, 240311, 221826, 123002, 128433, 220206, 176984, 38881,
    68266, 185391, 305907, 253135, 40572, 256647, 220790, 45610, 7131, 259711, 349074, 46201]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [38267, 0, 80203, 50672, 75434, 75541, 22337, 75460, 29838, 52750, 248680, 33631, 49587, 75482,
    163378, 82153, 170122, 40871, 134863, 214372, 111938, 275229, 63415, 23247, 51134, 175464,
    103840, 232525, 40307, 129907, 202555, 76170, 10600, 37982, 91518, 80551, 10185, 127463,
    63854, 12130, 173380, 256282, 37905, 119972, 27671, 27773, 55716, 109718, 51018, 103458,
    55890, 137326, 323036, 11588, 240311, 11607, 250297, 326460, 65951, 92308, 77551, 118298,
    220206, 176984, 114655, 232947, 68266, 317281, 156663, 233735, 228538, 277040, 46201, 349249,
    130682, 349267, 234150, 200586, 168571, 349286, 292244, 323921, 162373, 232313]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [50672, 22286, 27517, 235617, 29809, 9125, 37266, 126983, 52750, 214789, 50722, 138, 221451,
    83081, 100619, 40898, 83119, 127163, 63272, 54946, 75763, 34205, 119863, 119894, 40871, 40882,
    127037, 22634, 63322, 31320, 34239, 31043, 27522, 27651, 103387, 55051, 219484, 33843, 103402,
    111938, 27773, 22729, 9486, 75928, 226079, 76310, 296682, 158980, 516, 146710, 127338, 22758,
    153539, 40307, 242839, 76009, 236174, 152859, 546, 172712, 271062, 243010, 170307, 80551,
    80406, 170983, 23657, 1675, 175464, 63809, 112242, 171017, 152022, 63854, 181365, 23718,
    297608, 120278, 35374, 799, 52570, 237276, 100891, 31383, 64457, 109699, 164749, 91080, 41285,
    243115, 252613, 202243, 995, 1021, 170396, 206311, 214372, 181339, 226142, 183510, 164514,
    137295, 50920, 64002, 305257, 10751, 10600, 23549, 237908, 37982, 64614, 314624, 41121,
    249237, 10814, 104947, 56151, 1143, 136975, 56278, 165337, 42096, 209251, 103532, 3489, 2655,
    260810, 56455, 215439, 78043, 12130, 185226, 173380, 220016, 303236, 12279, 247096, 137443,
    1894, 287105, 80478, 226531, 56519, 24042, 206389, 87237, 35783, 143300, 35986, 86980, 51211,
    112367, 211300, 11522, 236223, 144943, 87030, 78100, 83783, 144243, 120802, 207135, 76707,
    219801, 326460, 42211, 28539, 272351, 87051, 222273, 173486, 252840, 136949, 85626, 121256,
    130057, 135133, 105162, 105263, 36267, 222427, 29135, 12638, 185657, 207431, 57310, 66801,
    196233, 68510, 105326, 270950, 51517, 93758, 43819, 215820, 287318, 250540, 101784, 252951,
    53172, 15478, 119260, 196193, 37356, 137995, 119106, 313000, 64909, 247275, 242245, 165285,
    65751, 295077, 207197, 134166, 82603, 98567, 224855, 67621, 266305, 165013, 181437, 40370,
    251735, 92216, 56537, 64956, 78223, 247155, 56613, 87445, 24537, 220171, 200335, 90117,
    237308, 190142, 25510, 119147, 132381, 77535, 13308, 112612, 110043, 3588, 290592, 267387,
    235098, 43425, 119134, 58830, 78356, 110151, 226607, 3752, 114565, 13462, 106221, 67916,
    83951, 24620, 295176, 265403, 106292, 261513, 253057, 3946, 258857, 210224, 131447, 223730,
    14814, 253431, 13708, 209211, 253113, 317281, 156663, 172910, 106690, 106767, 114958, 251099,
    251182, 198130, 210906, 115003, 93457, 128656, 64833, 181485, 190076, 332921, 261461, 270157,
    190081, 48504, 36142, 135103, 112302, 109994, 138455, 266082, 231502, 192290, 14392, 66843,
    115203, 210759, 251688, 39488, 134271, 122317, 114546, 161709, 43850, 324463, 253405, 166344,
    14676, 43570, 87302, 43862, 223447, 211914, 91135, 42730, 66990, 67012, 118130, 340121,
    293998, 13793, 34023, 215598, 171573, 84311, 315168, 42915, 200447, 48925, 235716, 272938,
    174016, 216129, 285044, 276266, 240828, 200224, 138097, 36350, 43387, 176904, 38075, 173225,
    183652, 238308, 85510, 186111, 226965, 82694, 104040, 290417, 333389, 349305, 329340, 237752,
    303912, 207589, 207616, 69212, 110387, 349318, 139139, 349340, 227168, 300665, 110446, 349348,
    4939, 195557, 115900, 271356, 115922, 159912, 186373, 186416, 15842, 323448, 312694, 263586,
    15957, 349372, 107189, 209803, 69604, 349384, 312074, 320690, 259052, 171773, 285575, 330418,
    204119, 197084, 16205, 333328, 44146, 320391, 107247, 276629, 279369, 175911, 349404, 304078,
    319346, 227414, 337815, 119381, 263735, 349418, 299618, 304175, 322152, 87881, 298114, 134338,
    254091, 157316, 17194, 254100, 264039, 186809, 140039, 349439, 345661, 59314, 162613, 268086,
    329166, 289342, 189410, 160178, 251271, 268104, 182308, 32903, 346288, 271548, 259370]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [254248, 270501, 143545, 59607, 71314, 123547, 178843, 6314, 44966, 294234, 349451, 160865,
    208409, 349458, 6367, 284269, 344882, 344410, 204506, 193361, 322330, 210400, 266870, 349484,
    334057, 323640, 71580, 71587, 157511, 345681, 193538, 299837, 268431, 283357, 311202, 95546,
    349491, 211667, 329490, 123853, 329513, 228340, 307252, 174407, 34640, 337551, 217416, 348746,
    167908, 211250, 45594, 30646, 228385, 287944, 307967, 298327, 183419, 167973, 140486, 208682,
    7222, 300348, 349517, 302829, 280601, 18026, 295644, 99306, 349523, 349547, 327799, 265921,
    256990, 336562, 228551, 84830, 145178, 217674, 285938, 279007, 298477, 239255, 283521, 45982,
    88805, 349554, 336692, 289786, 349583, 18293, 314105, 145790, 217774, 39871, 150313, 95960,
    304391, 7814, 268747, 190866, 187353, 96010, 295754, 217865, 330003, 304443, 271874, 349597,
    293355, 86199, 135669, 153961, 316817, 202316, 276172, 349604, 349623, 212873, 286090, 349635,
    79607, 158365, 283742, 72845, 349663, 249113, 345221, 249947, 130682, 125102, 329579, 198968,
    349666, 331690, 311290, 330817, 19191, 168571, 349691, 200595, 49177, 289932, 218061, 204988,
    160363, 289988, 300011, 223120, 254920, 141275, 283848, 264516, 349708, 317830, 163052,
    326289, 344907, 303040, 318389, 283904, 344917, 330346, 79712, 141472, 331703, 73405, 258366,
    145308, 97026, 152673, 248394, 331721, 134517, 146396, 125811, 19947, 150976, 342585, 169188,
    20150, 281076, 130817, 349722, 191042, 20199, 33224, 256834, 314283, 246028, 255185, 61922,
    213246, 218644, 20307, 276037, 107861, 189749, 296592, 330089, 349731, 73959, 199331, 130875,
    79972, 246195, 36937, 335994, 151256, 74060, 74103, 333199, 194516, 301435, 318027, 304721,
    325448, 20543, 180412, 260381, 248514, 288521, 260390, 239811, 281186, 234455, 324850, 349210,
    344664, 345362, 336613, 274717, 20952, 349749, 99903, 188315, 319770, 296822, 286589, 129103,
    175124, 108682, 263056, 151446, 97907, 52381, 40183, 74944, 242110, 265136, 296374, 300595,
    75127, 109251, 100572, 272772, 269845, 221337, 129306, 311012, 184992, 50185, 117733, 173056,
    126962, 75367, 337490, 175406]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [230811, 63095, 27445, 82039, 27425, 9119, 63110, 75482, 22381, 35269, 30936, 27489, 22573,
    63125, 136895, 224845, 145397, 54860, 246897, 102346, 98428, 235660, 119834, 75665, 163378,
    30960, 100677, 246945, 242775, 202228, 48176, 35502, 151916, 99538, 85436, 75641, 22751,
    235920, 55035, 158888, 52913, 35507, 111885, 242672, 55243, 242908, 102395, 235956, 129417,
    146735, 214899, 232374, 612, 22552, 317395, 170059, 454, 27716, 164340, 318942, 9775, 31193,
    9935, 31213, 39148, 258508, 117791, 120538, 222265, 38714, 219645, 800, 134093, 206090,
    111551, 131727, 120408, 170381, 219550, 30087, 279044, 159332, 35831, 164192, 161555, 10948,
    31494, 29984, 41139, 121394, 112154, 112226, 56135, 91052, 41189, 91847, 1483, 88702, 76401,
    31809, 34521, 127384, 131138, 134110, 302537, 83752, 55489, 31542, 231429, 161607, 303295,
    134983, 183631, 302068, 232697, 105196, 104923, 38759, 305893, 118019, 117934, 2379, 188899,
    65812, 229987, 82622, 238058, 41723, 215545, 105046, 235777, 56630, 185961, 110011, 159132,
    302604, 128276, 266828, 106205, 161854, 27603, 127979, 222231, 86865, 100966, 131130, 134623,
    65019, 170405, 100983, 236565, 24369, 288948, 14194, 100380, 120912, 211349, 53325, 41656,
    261644, 151971, 230041, 243176, 121189, 112169, 109808, 293965, 12559, 250955, 32297, 297707,
    143327, 247539, 128240, 143356, 190289, 276501, 54663, 258787, 52002, 166332, 175783, 215901,
    138920, 48615, 177627, 118112, 278623, 123172, 84352, 185406, 165869, 253361, 248792, 175826,
    137023, 68887, 181840, 80818, 221550, 76883, 28465, 118927, 171045, 260798, 134219, 307376,
    183058, 41629, 12309, 260857, 215517, 11807, 315124, 336472, 122104, 138494, 163467, 43303,
    14407, 211038, 159477, 4424, 189148, 43484, 3715, 132043, 13490, 119218, 253227, 272873,
    130008, 314580, 191988, 133776, 297660, 81458, 256352, 13733, 78614, 134672, 106628, 122772,
    43721, 68837, 58591, 36490, 66419, 54687, 77118, 26012, 94364, 261964, 285328, 243994, 267671,
    330939, 222827, 5492, 294054, 349771, 335659, 340526, 304944, 129771, 183400, 17424, 71113,
    6440, 349776, 328608, 123725, 26361, 143658, 318317, 167862, 71730, 157728, 273628, 275485,
    172083, 214178, 152808, 46214, 46226, 336435, 184457, 135702, 230294, 304548, 269165, 234140,
    296871, 270846, 19011, 224616, 231583, 335813, 279347, 203035, 150750, 239566, 79734, 336734,
    254962, 152663, 245815, 310315, 125728, 311348, 290110, 61578, 73598, 301852, 293697, 321221,
    218857, 234520, 348944, 214564, 169402, 201222, 349802, 213639, 248639, 49450, 176284]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [221763, 88375, 40781, 75434, 22294, 75446, 54813, 37194, 75607, 225687, 164330, 75498, 22578,
    40953, 500, 38912, 89366, 11041, 38737, 11101, 10735, 40300, 99561, 48272, 38345, 63361,
    38572, 10452, 104574, 114361, 41455, 82425, 93726, 138217, 2884, 83910, 243735, 83401, 91745,
    91864, 307454, 226513, 247080, 120863, 336660, 181673, 67655, 115097, 144997, 81420, 177314,
    253037, 159262, 176631, 211825, 24871, 192059, 294032, 113146, 209466, 217183, 149712, 45465,
    320976, 319644, 158459, 286795]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [0, 54776, 40256, 75446, 85, 34186, 82158, 90929, 114060, 75498, 55099, 500, 275248, 164330,
    99632, 257830, 11041, 38912, 64268, 33599, 82048, 99946, 38572, 10452, 83455, 235752, 40300,
    22816, 34283, 63361, 181307, 100955, 315091, 38771, 114361, 80869, 256240, 67655, 93726, 2884,
    34744, 164357, 131355, 91745, 86711, 226267, 76701, 101547, 1924, 171184, 181673, 40506,
    67669, 115111, 106052, 81420, 4405, 93733, 177314, 260926, 94210, 67286, 138767, 106770,
    40572, 294032, 296501, 69705, 293649, 288098, 336429, 254552, 323750, 323152, 349823]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [0, 221763, 80201, 88375, 75434, 75446, 34186, 54813, 33598, 232525, 500, 34885, 225687, 63406,
    83455, 11055, 38737, 10735, 224871, 63361, 164357, 38602, 104574, 91745, 265745, 226265,
    41455, 93726, 99561, 48272, 53969, 91864, 155831, 307454, 323036, 215472, 120863, 40500,
    67655, 144997, 81420, 253037, 94210, 146051, 294032, 209466, 305836, 319644, 158459]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [0, 88375, 40256, 75434, 246880, 34186, 22387, 40920, 114060, 230856, 49592, 33599, 275248,
    232525, 262246, 83455, 64268, 90929, 22816, 82048, 164357, 99946, 11101, 2884, 99561, 225687,
    63406, 100955, 164629, 89103, 10735, 86711, 28829, 226265, 211366, 153564, 307454, 114359,
    101468, 256240, 1924, 241664, 120863, 106052, 81420, 93733, 93800, 260926, 159262, 176631,
    94035, 146051, 138767, 39648, 40572, 69705, 297431, 288098, 242737, 99372, 158459, 125355]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [0, 230811, 40260, 63093, 9119, 75434, 34186, 63110, 22387, 85, 22381, 75482, 27489, 35269,
    30936, 242775, 35307, 99538, 90929, 170073, 202228, 75498, 63125, 75665, 102346, 136895,
    246897, 246945, 219443, 222145, 33599, 40920, 114060, 22816, 34885, 129417, 85436, 52913,
    82048, 214899, 100677, 235920, 63292, 275248, 85844, 48176, 258508, 181307, 1483, 9775,
    164357, 241983, 164340, 612, 83455, 222265, 153564, 235661, 454, 313803, 9935, 584, 76380,
    243028, 111884, 502, 50248, 260700, 76401, 34521, 10735, 22552, 229961, 262246, 27716, 219645,
    145522, 64268, 10769, 279044, 86711, 91847, 64371, 164192, 131138, 197425, 144182, 39246,
    242672, 38714, 155270, 120579, 170360, 23681, 134093, 89103, 12111, 85937, 232784, 99946,
    159332, 222231, 1223, 30087, 226267, 31542, 28201, 145917, 252318, 303295, 82620, 152061,
    76970, 24458, 247527, 100955, 91052, 173181, 134110, 260738, 105005, 114359, 236565, 256240,
    24369, 41629, 234989, 144342, 229997, 65901, 235752, 54437, 13173, 105196, 211038, 276501,
    2884, 54663, 175783, 119218, 260926, 215891, 181840, 27603, 112226, 127979, 170381, 54015,
    221550, 65139, 76883, 28465, 171045, 101468, 260798, 226313, 134219, 2354, 3374, 211349,
    166107, 183058, 12309, 1924, 176492, 171184, 90079, 261644, 230041, 2117, 12559, 336472,
    250955, 32297, 40506, 67669, 297707, 210174, 106052, 81420, 4407, 39480, 289279, 203799,
    266828, 243878, 13490, 181783, 93880, 225129, 132063, 147641, 122355, 101812, 159262, 253227,
    177627, 176631, 289163, 84299, 153281, 263474, 78614, 24809, 94035, 138767, 122743, 105753,
    192378, 43721, 137023, 106770, 66400, 66419, 59115, 340030, 40572, 121905, 106856, 106879,
    160705, 326576, 243994, 139126, 275899, 116018, 160976, 349839, 69705, 339245, 349771, 263823,
    280151, 344365, 335659, 152367, 349848, 328608, 143643, 87971, 217331, 132870, 288098, 242737,
    99372, 152808, 46214, 217785, 290334, 60205, 190849, 152944, 336435, 18545, 349869, 304548,
    282070, 231583, 204972, 267145, 174705, 125272, 141292, 79734, 254962, 133102, 248434, 333467,
    349823, 61578, 90887, 262124, 187856]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [54776, 82039, 27425, 27445, 29845, 75446, 91387, 158888, 119834, 163378, 82158, 55099, 75641,
    99632, 98428, 127237, 80369, 23602, 235956, 65812, 224845, 317395, 38572, 10452, 241176,
    257842, 80869, 131110, 131727, 104923, 38759, 104537, 315091, 65019, 76701, 53325, 101547,
    82425, 159132, 248962, 177314, 177347, 84352, 284892, 68887, 294032, 293649, 254552, 323750,
    269165, 150603, 279347]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [9070]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [82039, 27425, 27445, 246880, 230856, 98428, 163378, 119834, 75641, 232525, 224845, 250431,
    225687, 63406, 100966, 241176, 53325, 31720, 77404, 134983, 185961, 110011, 93800, 117791,
    1594, 51016, 134623, 307454, 237939, 151971, 159132, 143356, 48615, 342085, 84352, 165869,
    122772, 68887, 46226, 230294, 296871, 270846, 150603, 224616, 279347]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [38267, 257014, 29845, 91387, 163378, 22504, 38285, 55328, 63867, 127237, 224845, 231177,
    257842, 225984, 38313, 136924, 241176, 166198, 230856, 249199, 33837, 22701, 63406, 136205,
    1594, 51016, 144748, 76701, 77383, 78279, 112655, 177314, 93800, 138210, 177347, 216047,
    48607, 339796, 202264, 293649, 256604, 193407, 208524, 96202, 150603]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [0, 230811, 88375, 9119, 246880, 75434, 34190, 63110, 75482, 22381, 75541, 27489, 119834, 50690,
    170073, 30936, 163378, 145397, 99561, 232525, 224845, 33598, 127131, 90929, 230856, 75641,
    246949, 63308, 225687, 55035, 22552, 63406, 258508, 9775, 63424, 454, 612, 83455, 134093,
    98428, 282394, 34521, 164629, 275229, 28428, 10735, 27607, 104221, 153113, 164357, 38751,
    35831, 83428, 31809, 34885, 86778, 91765, 206090, 279729, 279046, 235920, 38912, 39148, 51018,
    100966, 23681, 219645, 155270, 134623, 23138, 85937, 40400, 38706, 91847, 88702, 38602,
    247026, 80501, 39246, 37905, 137697, 243483, 147001, 134983, 24458, 275342, 276277, 231429,
    53325, 303295, 241664, 304943, 120863, 94210, 91658, 103458, 248753, 287328, 93565, 236565,
    15159, 3374, 159132, 93800, 276501, 101774, 90240, 106195, 166332, 175783, 119218, 313358,
    122355, 266974, 78516, 211366, 153281, 127915, 146051, 68887, 58591, 48995, 113066, 131130,
    170360, 170413, 181470, 238174, 221550, 307454, 76883, 28465, 154247, 210054, 41573, 24364,
    288948, 128000, 166068, 131101, 120654, 41629, 12309, 144340, 50670, 2117, 263269, 77543,
    176552, 114504, 197009, 211038, 118206, 143356, 183306, 266828, 122990, 66898, 223689, 39514,
    266947, 52002, 67879, 235817, 67925, 156229, 114601, 106317, 249513, 42630, 68058, 48615,
    177627, 68780, 130556, 191988, 131215, 68266, 240442, 14911, 114805, 42887, 339796, 165869,
    186085, 122772, 43723, 39648, 161854, 237339, 26002, 240460, 348544, 349887, 167005, 349895,
    349906, 343908, 339245, 320301, 334418, 256967, 329391, 220471, 5637, 328622, 26336, 214052,
    209659, 324249, 344456, 162996, 320924, 233735, 220734, 87971, 275485, 132870, 295674, 286837,
    306063, 228626, 334898, 152810, 233853, 95937, 46226, 144058, 337229, 340641, 295837, 305836,
    135702, 79583, 349932, 282015, 60955, 269165, 296871, 308156, 19011, 200586, 224616, 8278,
    168650, 46542, 158459, 172226, 349286, 254886, 330704, 282219, 150746, 292244, 168907, 79734,
    134480, 125759, 337351, 290110, 90868, 237547]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [63095, 27425, 29838, 54813, 246897, 235660, 22573, 136895, 75796, 251506, 63125, 242775, 75665,
    22749, 100677, 202228, 48272, 27716, 40920, 9935, 104574, 164312, 158888, 99538, 242672,
    120538, 219550, 85436, 146735, 257830, 120579, 117885, 134110, 224871, 102338, 1411, 120408,
    302537, 28007, 152061, 76970, 214847, 214899, 129417, 35507, 111551, 173190, 305893, 101020,
    65812, 110011, 83720, 238122, 215901, 138920, 159285, 53969, 131727, 104923, 80488, 112226,
    159332, 48399, 91052, 81045, 170381, 265745, 89136, 65019, 41556, 24369, 183058, 261644,
    230041, 185959, 235802, 190289, 312673, 185757, 32040, 13490, 105469, 335489, 253227, 232947,
    263474, 137023, 68837, 203956, 270663, 272328, 149712, 318317, 72096, 140766, 336435, 304548,
    234140, 348820, 282070, 348871, 279347, 267145, 239566, 336734, 133102, 61578]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [63095, 27425, 40260, 35269, 246897, 235661, 136895, 242775, 49592, 63125, 40932, 75665, 202228,
    100677, 82048, 85844, 40920, 99538, 27716, 86711, 22816, 35507, 89264, 262246, 120538, 134110,
    89230, 242672, 9935, 243028, 64268, 102346, 111551, 117885, 127463, 250431, 302537, 31494,
    12111, 229987, 152061, 232784, 76970, 2884, 215901, 214899, 129417, 117791, 1411, 120408,
    81045, 89103, 28829, 256240, 173434, 83720, 104923, 112226, 159332, 100955, 76380, 114359,
    171045, 101468, 24369, 183058, 144182, 261644, 230041, 185959, 106052, 186016, 93733, 190289,
    312673, 13490, 335489, 253227, 118112, 263474, 94035, 138767, 137023, 250589, 280151, 90797,
    339411, 288098, 99372, 46214, 336435, 158170, 18545, 304548, 234140, 348820, 282070, 348871,
    231583, 267145, 239566, 336734, 133102, 125728, 333467, 61578, 90887, 262124]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [38267, 80203, 27425, 29838, 54799, 155138, 37838, 75460, 248680, 251506, 35296, 63121, 63415,
    235660, 82153, 129417, 86966, 48272, 10324, 181354, 302537, 85436, 63291, 57635, 127463,
    134197, 151916, 214898, 27671, 1411, 28433, 89103, 89136, 65812, 103840, 13054, 48399, 81045,
    170381, 23913, 163124, 207160, 243592, 312673, 289272, 195464, 105469, 114655, 118112, 342084,
    24853, 4278, 77118, 293217, 90797, 6689, 339411, 287880, 72097, 228538, 291934, 277040,
    275523, 254715, 349249, 234150, 348871, 125237, 269366, 187828]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [29838, 40260, 257014, 40302, 119875, 35269, 246897, 219423, 258483, 40932, 215015, 40920,
    82153, 145372, 22701, 63415, 89264, 40796, 202228, 35507, 27671, 120538, 181354, 134110,
    113774, 153142, 89230, 63291, 77177, 173190, 250431, 243028, 134197, 10324, 86711, 232784,
    22816, 111551, 159334, 49576, 113803, 30175, 23902, 89103, 89940, 256240, 173434, 136205,
    112226, 1594, 55751, 117870, 76380, 206000, 232645, 77952, 349947, 134219, 25171, 144182,
    146987, 77404, 230041, 152933, 112655, 186016, 133754, 289272, 260887, 13490, 216047, 340225,
    314767, 122522, 173965, 24853, 138767, 113018, 148360, 271383, 278766, 349776, 90797, 312729,
    287880, 168203, 140766, 275523, 46214, 336435, 349249, 304548, 234140, 274059, 234150, 96585,
    96806, 340132, 306802, 172297, 213146, 269366, 61578, 90887]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [0, 230811, 40260, 257014, 246880, 88375, 75434, 34186, 63110, 75482, 35269, 27497, 246897,
    63125, 163378, 22504, 90929, 202228, 219423, 232525, 145397, 40920, 129417, 235661, 230856,
    49592, 246949, 40932, 82048, 55035, 134137, 33599, 100677, 120110, 196709, 22816, 225687,
    22701, 89264, 85844, 241983, 35507, 275248, 454, 145372, 50248, 153117, 34473, 83455, 89230,
    9854, 27716, 9935, 584, 250431, 243028, 206000, 153142, 111551, 164357, 262246, 30062, 164605,
    23681, 134085, 279046, 34885, 63406, 22552, 120538, 28428, 1223, 248910, 76380, 89127, 164629,
    89103, 144748, 10735, 120377, 86711, 112226, 290769, 77383, 144182, 173434, 136681, 159334,
    38912, 49576, 51016, 55464, 134197, 231717, 166198, 24458, 136205, 38714, 155270, 30175,
    64335, 188867, 309693, 54087, 41629, 77404, 232784, 93872, 84264, 94210, 56229, 55751, 100955,
    120408, 35831, 103458, 86907, 89940, 137966, 154247, 188763, 12111, 236567, 134219, 2354,
    31542, 98673, 28201, 102611, 267366, 267423, 145907, 65901, 146987, 226550, 76970, 54433,
    2117, 238077, 92951, 163571, 247527, 58773, 105295, 93800, 232747, 83720, 131439, 216047,
    156229, 132063, 138640, 147641, 101812, 340225, 153281, 314767, 122522, 66419, 181840, 127979,
    85583, 170413, 77952, 111165, 159087, 92065, 154168, 104812, 221550, 105005, 76883, 114359,
    171045, 101468, 226313, 256240, 241540, 3374, 166068, 57720, 144340, 241664, 304943, 230041,
    80951, 12559, 58000, 81380, 135039, 176530, 159132, 78279, 289263, 114504, 112655, 57327,
    186016, 134246, 93100, 190278, 93733, 14544, 251620, 133754, 36353, 266828, 122990, 13490,
    225129, 175783, 68780, 131215, 342085, 68266, 339796, 13901, 173965, 94035, 165869, 138767,
    122743, 41976, 114887, 43723, 137023, 128599, 39675, 67429, 297564, 118439, 314883, 57599,
    106879, 160705, 243922, 148360, 154449, 159727, 68973, 253474, 326576, 262755, 311127, 243994,
    275899, 207685, 301707, 87769, 183956, 339245, 236143, 280016, 349957, 211182, 167364, 6298,
    103214, 289126, 149695, 211657, 349848, 328622, 90797, 271691, 344456, 87971, 288098, 228568,
    289807, 334898, 152808, 46214, 217785, 30695, 18403, 299481, 336433, 18545, 60395, 179325,
    234106, 304548, 234140, 342783, 96585, 200586, 277224, 158459, 231583, 204972, 172226, 254886,
    282219, 141292, 318836, 172297, 8619, 172319, 134511, 333467, 90887, 325162]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [63095, 22387, 22381, 9119, 136895, 35307, 170073, 114060, 50690, 119834, 98428, 75641, 127131,
    224845, 82620, 75665, 86778, 260738, 33837, 258508, 9775, 64268, 181354, 134110, 229997,
    39246, 242672, 99946, 100966, 170360, 145522, 34521, 173181, 153564, 197425, 85937, 2884,
    119218, 260926, 214899, 56223, 83428, 28465, 260798, 24369, 53325, 183058, 12309, 234989,
    40506, 176552, 211038, 54663, 122355, 253227, 48615, 78425, 263474, 39648, 66400, 77101,
    26012, 238368, 278752, 334418, 280151, 132870, 99372, 46226, 135702, 308156, 224616, 267145,
    150750, 125759, 262124, 187856]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [38267, 22387, 63093, 29845, 35307, 258483, 85, 119875, 114060, 131637, 38285, 242808, 222145,
    55328, 120134, 170360, 40302, 224841, 33837, 272802, 935, 225984, 64268, 260738, 39246,
    203536, 242672, 99946, 234866, 63789, 257842, 34521, 173181, 153564, 197425, 183058, 229997,
    235752, 235920, 258508, 56223, 222227, 100966, 241176, 134110, 56259, 247326, 12309, 252318,
    211030, 51969, 54663, 4631, 119218, 122355, 202264, 66400, 173664, 58670, 273544, 349969,
    208524, 99372, 82954, 46047, 96200, 150603, 248434, 262124, 187856]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [29838, 9119, 119875, 258483, 225984, 119834, 82153, 98428, 63415, 40302, 127131, 282394, 11076,
    75641, 235956, 41069, 224845, 86778, 10324, 33837, 86893, 38772, 181354, 93640, 113760, 9761,
    99946, 77177, 38751, 170360, 34521, 134110, 349947, 25171, 200917, 119218, 38490, 234844,
    63789, 23138, 83428, 52828, 287328, 56259, 247326, 211794, 53325, 12309, 176552, 211038,
    138210, 122355, 48615, 289280, 24853, 146051, 132603, 39648, 77101, 26002, 340451, 314536,
    334418, 192882, 329391, 281839, 349969, 208524, 162996, 46226, 251640, 349249, 224616]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [38267, 22387, 29838, 35307, 85, 258483, 119875, 131637, 29865, 222145, 38285, 232086, 63415,
    120134, 40302, 33837, 935, 83093, 225984, 63789, 23411, 38772, 260738, 80263, 55432, 173181,
    181354, 65811, 38313, 99946, 100830, 151953, 134110, 247326, 243421, 25171, 229997, 128101,
    13350, 51969, 203344, 39533, 66952, 224219, 24853, 202264, 132204, 173664, 77101, 58670,
    349993, 273544, 349969, 339872, 19011, 150603, 169259, 79929, 262124]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [0, 90910, 35275, 80203, 30936, 29838, 22337, 37838, 75460, 34190, 75541, 82153, 130262, 35296,
    98428, 30995, 127131, 251506, 158927, 119972, 214898, 55051, 52918, 49587, 9486, 63415, 9531,
    242683, 75641, 23208, 88427, 86778, 48272, 63291, 27640, 63308, 164295, 86263, 48315, 9455,
    158980, 176289, 164441, 297192, 9761, 240172, 145373, 40995, 257828, 50248, 134849, 40307,
    34813, 134079, 170122, 275229, 127338, 153539, 153113, 131585, 129907, 159010, 81057, 23247,
    120580, 38737, 1462, 202555, 153573, 64308, 89127, 23913, 164206, 243068, 55751, 91888,
    249237, 112112, 86885, 23307, 175563, 11016, 134085, 134197, 200882, 83297, 48323, 146821,
    86968, 173096, 184881, 35701, 86949, 76133, 83455, 100787, 89280, 207011, 10918, 290769,
    80576, 104445, 28144, 11107, 243115, 302537, 129498, 57635, 55890, 10964, 85898, 127463,
    92080, 313000, 206216, 76901, 11588, 1932, 262318, 137380, 260810, 247412, 24029, 213718,
    137614, 82512, 202471, 1762, 137957, 164895, 154247, 28837, 92656, 114239, 184897, 81142,
    4365, 238203, 67605, 101488, 328359, 100382, 87030, 188921, 271123, 226352, 29013, 183041,
    103857, 2731, 287342, 64867, 51211, 215394, 100988, 77991, 165993, 349947, 42076, 78003,
    36158, 161729, 65221, 271110, 295077, 102611, 120654, 99998, 176492, 272908, 165369, 121019,
    65951, 235759, 36205, 236301, 78189, 154108, 159397, 87387, 156072, 93626, 184176, 120916,
    82279, 127747, 144885, 25171, 159107, 293854, 166176, 121627, 203872, 232814, 234926, 122896,
    12638, 152068, 231502, 186224, 207160, 2778, 122284, 185723, 235802, 105381, 36021, 185733,
    289272, 266947, 284596, 177533, 128433, 106245, 3856, 121694, 313344, 271212, 68649, 68050,
    266974, 41902, 224180, 209211, 192022, 13822, 114872, 181830, 57540, 155991, 303338, 106863,
    99983, 89755, 128197, 263269, 132352, 226804, 101645, 12597, 198222, 147860, 274496, 77551,
    132385, 211038, 52582, 31986, 3647, 134246, 184210, 243797, 43484, 102464, 311085, 103619,
    93195, 262576, 83877, 90206, 115309, 243630, 41838, 4614, 152190, 175801, 176984, 122393,
    132489, 165668, 253080, 253227, 66160, 223730, 215906, 253327, 238159, 111331, 66255, 41905,
    266129, 144575, 122522, 122616, 83981, 36456, 29299, 30526, 170861, 156651, 38137, 14963,
    42928, 51633, 231217, 115464, 263470, 43721, 67364, 133815, 284635, 49963, 30559, 34423,
    105831, 68476, 4278, 52153, 14128, 219904, 159654, 77498, 58709, 191706, 147536, 147391,
    257863, 31783, 37707, 243615, 209330, 121699, 93955, 66147, 122463, 166416, 309404, 192059,
    86460, 132580, 297564, 350014, 203932, 341016, 258958, 106955, 106977, 110431, 319296, 160799,
    274768, 311940, 118504, 94427, 52175, 181949, 251894, 286932, 4982, 186410, 222693, 241776,
    36568, 213832, 350029, 350035, 116041, 32676, 148593, 118528, 328778, 267854, 192715, 280009,
    314844, 16156, 167115, 337702, 343908, 343095, 346824, 178147, 350050, 348622, 297890, 350070,
    278781, 331974, 198529, 335564, 175911, 211148, 349404, 315301, 148858, 253809, 110568,
    110606, 318775, 113185, 119422, 350081, 116599, 16586, 167364, 350109, 273257, 339282, 348681,
    216801, 300434, 227759, 116783, 332000, 350117, 116791, 330542, 81694, 244537, 212302, 94725,
    272393, 208212, 26205, 259337, 350138, 302211, 278181, 339354, 26231, 36699, 197093, 323472,
    233442, 139981, 227989, 99264, 264039, 244721, 340042, 143474, 182303, 149593, 17281, 336551,
    333977, 17352, 315522, 17469, 309904, 350158, 140139, 350166, 143491, 44902, 343763, 267104,
    350183, 71314, 259435]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [228120, 248008, 204506, 71460, 95442, 323640, 220685, 249884, 95503, 272427, 295568, 6689,
    328869, 309101, 146400, 312729, 287880, 348411, 280372, 311440, 6963, 210447, 305414, 140388,
    30646, 146213, 140453, 225423, 178993, 259711, 228416, 300348, 281970, 99300, 285896, 72097,
    153051, 174539, 337671, 217674, 298444, 278993, 45880, 168214, 99323, 245044, 328901, 145427,
    79354, 300511, 275514, 290261, 176059, 95845, 343012, 230259, 46201, 168495, 350201, 214268,
    88021, 311676, 336581, 18454, 236643, 299481, 140843, 135642, 264321, 201870, 295837, 179325,
    286047, 135680, 350211, 245430, 72745, 306745, 82992, 271931, 35157, 273948, 350232, 350247,
    338878, 308139, 131295, 269165, 294379, 348820, 344324, 234150, 8051, 96525, 61147, 154909,
    81906, 8104, 310808, 199134, 125237, 330704, 350260, 161520, 340132, 96828, 303024, 313127,
    96889, 218113, 158614, 168877, 8562, 350286, 323921, 135792, 303551, 308287, 125505, 224679,
    264560, 288310, 350292, 182633, 305702, 350311, 150963, 245932, 334321, 47093, 269366, 150993,
    342585, 277515, 229207, 79836, 303112, 151015, 311508, 133194, 61733, 160417, 350329, 350344,
    350363, 9035, 61936, 277597, 187904]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [88363, 27425, 230809, 54799, 88375, 40796, 22381, 54813, 63121, 163378, 49468, 127039, 235473,
    151916, 232011, 203531, 242688, 63562, 143029, 53944, 225687, 9802, 267316, 55151, 91518,
    22602, 235924, 129417, 9306, 160472, 86298, 242839, 225905, 712, 37888, 230679, 219529, 34521,
    35351, 219484, 196709, 127260, 56037, 221481, 89092, 261787, 226162, 131130, 30062, 31598,
    76403, 83370, 120161, 34885, 76546, 27844, 127681, 51134, 35836, 89574, 91056, 27757, 63333,
    360, 77184, 101432, 197346, 27887, 155270, 1411, 28400, 28428, 30205, 23681, 63830, 99962,
    100250, 104340, 55464, 80615, 80636, 51399, 63389, 265801, 185209, 23045, 63809, 23925,
    181365, 160515, 77260, 325872, 171113, 109579, 224974, 31304, 37612, 109718, 56001, 173190,
    242220, 127384, 41416, 92065, 261617, 185883, 313369, 220016, 236219, 128044, 3418, 65365,
    1907, 176794, 89016, 3610, 237193, 191365, 67766, 110151, 91103, 105473, 53199, 343895, 85972,
    92451, 81011, 165878, 41991, 103007, 164081, 33640, 1021, 100966, 56678, 81045, 88934, 28433,
    232645, 83638, 156063, 152738, 279799, 131806, 163124, 145386, 1881, 1894, 197009, 231763,
    43447, 243592, 43463, 43817, 3684, 110129, 14611, 101784, 156229, 29160, 184271, 252938,
    220206, 93218, 68638, 114655, 210892, 38881, 253258, 276405, 210224, 123048, 106431, 115378,
    308876, 165799, 175621, 175814, 270306, 42897, 186079, 24809, 284869, 226688, 101380, 123246,
    93368, 186085, 192378, 203458, 185812, 174012, 14059, 84024, 3156, 24969, 12902, 50036,
    113053, 186122, 170970, 135385, 128656, 159778, 115844, 296693, 336829, 204010, 156957,
    148539, 311989, 116068, 321459, 154562, 69666, 295284, 116132, 343062, 332670, 44243, 294924,
    119377, 139765, 350378, 203472, 118617, 100474, 5790, 342396, 17102, 330584, 59583, 6298,
    157511, 193513, 6801, 6845, 256647, 220790, 350392, 167999, 302835, 212708, 217633, 342864,
    26579, 174582, 262449, 275523]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [221763, 63110, 37266, 75454, 214786, 99538, 99561, 235642, 100698, 75928, 9854, 127567, 83119,
    249192, 64202, 64303, 63845, 23499, 104354, 137303, 220006, 22749, 76437, 237278, 303602,
    131167, 155728, 253135, 40953, 55587, 101077, 64703, 75898, 257066, 1506, 104560, 65019,
    102784, 65751, 121930, 2453, 166123, 13413, 84252, 58503, 272865, 156325, 131464, 24781,
    84337, 146051, 237346, 222727, 190434, 44472, 216847, 267126, 276821, 350402, 30679]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [63110, 75454, 214786, 164231, 99538, 170073, 100698, 99561, 235642, 50690, 75928, 113774,
    83119, 55035, 146710, 91564, 241053, 31124, 390, 113803, 31618, 137303, 23743, 275342, 220006,
    51018, 76437, 104574, 23499, 315091, 37292, 38518, 303602, 64899, 131167, 155728, 165593,
    253135, 27607, 63424, 160584, 64703, 75898, 257066, 1506, 103458, 38602, 134623, 65051,
    224070, 177508, 14828, 131464, 24781, 251173, 237346, 86486, 44472, 216847, 157392, 267126,
    276821, 176014, 210505, 30679, 245153]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [37266, 75454, 214786, 214691, 94, 118, 164231, 40870, 100698, 99538, 252535, 31239, 249178,
    127265, 249192, 146710, 91564, 113774, 113754, 232481, 390, 27766, 184875, 164018, 154168,
    64892, 225856, 64703, 76437, 1506, 23499, 104354, 315091, 64899, 55587, 88917, 219927, 1621,
    226120, 98780, 102784, 53081, 121930, 102746, 13413, 58503, 122474, 131464, 24781, 222070,
    161845, 251173, 222727, 178322, 70771, 230172, 281857, 167846, 350402, 30679, 245153]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [214786, 118, 164231, 170073, 94, 40870, 129856, 31239, 50690, 99561, 252535, 249178, 146710,
    9905, 113760, 249192, 113754, 241053, 276316, 390, 52760, 155283, 184875, 164018, 64892,
    76083, 100859, 113803, 51018, 83428, 137303, 38518, 83459, 38772, 185149, 261400, 64899,
    27607, 160584, 170367, 134623, 196353, 303602, 232998, 13413, 165593, 177508, 42560, 122474,
    251173, 265461, 222727, 178322, 91222, 70771, 337116, 276821, 281857, 350424, 245153, 230255]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [38267, 27425, 230809, 54799, 50672, 88375, 170073, 27489, 22381, 63121, 33631, 119834, 50776,
    163378, 50856, 151916, 160463, 129872, 129856, 232525, 91518, 275242, 113774, 252535, 129417,
    242837, 257331, 113819, 33598, 196709, 612, 235924, 221481, 38518, 235956, 246949, 34885,
    76083, 23925, 55464, 76170, 2718, 33640, 225687, 360, 155270, 109718, 28428, 63809, 137303,
    303602, 80501, 37902, 37612, 86865, 219927, 23681, 83459, 137503, 31892, 712, 1411, 111953,
    131130, 185149, 89136, 207382, 56278, 173380, 12233, 3374, 3489, 13054, 2655, 165013, 243483,
    77165, 1021, 155283, 113803, 51018, 56678, 173190, 219645, 28433, 10735, 183510, 10793, 1894,
    105301, 197009, 110151, 91103, 177574, 210892, 121738, 24853, 323070, 81045, 38602, 127384,
    120939, 137697, 133719, 144710, 279305, 13245, 291000, 66717, 77535, 159457, 223657, 209283,
    143356, 43447, 43817, 66141, 131425, 68575, 165593, 101784, 156229, 29160, 220206, 84259,
    263388, 177627, 210224, 43600, 68180, 52081, 128590, 127915, 166479, 175621, 42897, 284869,
    93368, 114887, 165878, 84024, 24971, 50042, 271241, 170970, 59583, 6298, 345509, 103214,
    283225, 45011, 340195, 276821, 193513, 6801, 6845, 350424, 72146, 342864, 174582, 245153,
    7814, 135702, 245466, 168571, 348871, 8278, 96661, 46517, 308200, 349286, 254886, 278266,
    300011, 228968, 350445, 292244, 150832, 172413, 290110, 333155]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [88363, 54813, 9125, 203531, 127037, 170101, 143029, 75928, 63562, 235473, 127260, 83119, 37651,
    27887, 23743, 22602, 230679, 242220, 220006, 313369, 171113, 220016, 390, 261779, 100966,
    102534, 56037, 34521, 3610, 67766, 105473, 38881, 343895, 85972, 165869, 290417, 330584,
    90797, 256647, 176014, 220790, 302835, 217633, 306063, 262449]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [90929, 50722, 63110, 155138, 52750, 75482, 9125, 49468, 126983, 170101, 83119, 63335, 546,
    249178, 37651, 91417, 31320, 181339, 51134, 173141, 23743, 164629, 237877, 63322, 22602,
    27773, 55035, 49660, 63854, 34521, 85937, 53370, 42630, 27671, 127187, 38706, 100966, 147093,
    1879, 66548, 101547, 326460, 163541, 222392, 92308, 317384, 36310, 67925, 175783, 260938,
    38896, 66990, 291035, 42915, 165869, 172746, 207324, 290417, 340025, 90797, 339411, 225305,
    217633, 285938, 306063, 150235, 291934, 46092, 262448, 311290, 287077, 282219, 275609]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [214786, 91365, 94, 155138, 246896, 203531, 249178, 103775, 272, 119959, 49468, 28096, 235473,
    242939, 63562, 30984, 113754, 40870, 89092, 214372, 22602, 27887, 237877, 130384, 92810,
    63322, 63389, 63333, 376, 261787, 127260, 85844, 41024, 224974, 242220, 38772, 220016, 92192,
    102910, 27757, 390, 48291, 185209, 100966, 102534, 56037, 63830, 3382, 101547, 322985, 3610,
    36310, 43463, 67766, 105473, 119200, 42560, 93218, 38881, 276405, 343895, 13718, 198048,
    186289, 93270, 186079, 101380, 90797, 59857, 212562, 225305, 210417, 220790, 302835, 350449,
    245094, 262449, 330196, 330700, 168929, 73276, 286994]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [90929, 94, 272, 126983, 52750, 103775, 203531, 249178, 119959, 242939, 127280, 30984, 113754,
    40870, 29865, 214372, 23100, 41024, 230679, 120415, 23743, 63322, 63333, 127260, 85844, 27887,
    242220, 237877, 261787, 49660, 63854, 173141, 247026, 181339, 230907, 326460, 102910, 215718,
    119200, 390, 31072, 22602, 27671, 376, 127979, 23045, 100966, 30175, 63830, 91782, 120449,
    38772, 147093, 65964, 251688, 93800, 67925, 42568, 276405, 13718, 198048, 93270, 99006,
    101380, 165869, 105714, 350477, 334037, 217207, 90797, 59857, 350484, 212562, 225305, 350449,
    285938, 150235, 46092, 344629, 130682, 287077, 282219, 168732, 218155, 73276, 286994, 283986]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [27425, 94, 22381, 214786, 49468, 103797, 29872, 40796, 164231, 246896, 163378, 118, 33556,
    127039, 235473, 9319, 103775, 28096, 119834, 30984, 200146, 272, 232011, 145397, 203531,
    224841, 129872, 91518, 113760, 40870, 151916, 119959, 249178, 113752, 232481, 54983, 252535,
    33640, 22602, 103387, 249192, 9905, 9306, 103430, 111641, 31239, 52760, 55151, 63562, 221481,
    76083, 146710, 231709, 9802, 530, 34521, 390, 338662, 38518, 53944, 113823, 242688, 242939,
    170047, 1621, 297608, 235924, 63333, 146735, 86298, 219529, 296416, 225905, 953, 219484,
    80461, 222161, 181299, 196709, 41024, 242861, 275242, 37612, 28433, 276316, 10345, 222201,
    261787, 127260, 31598, 38602, 226040, 155297, 130384, 49540, 185209, 28400, 155283, 175459,
    131130, 2155, 48369, 63830, 37957, 114091, 120468, 10740, 237877, 28850, 225856, 109579,
    91658, 27844, 100859, 31304, 10023, 23045, 160540, 219927, 170367, 30062, 23685, 23130,
    181365, 104340, 34903, 184875, 83459, 89092, 120213, 134901, 246987, 265801, 101432, 32173,
    27887, 76331, 249220, 109718, 56678, 242220, 28748, 127698, 89415, 23718, 49875, 91056,
    241053, 303596, 38772, 164514, 164018, 98780, 51399, 64892, 53081, 137503, 102910, 67889,
    14751, 263453, 77165, 224974, 100966, 173190, 134623, 27898, 76056, 251113, 77260, 35716,
    206345, 64899, 93572, 87150, 39158, 41611, 220016, 145386, 2453, 91001, 1907, 121324, 13054,
    92192, 153181, 92810, 102960, 58017, 222392, 317384, 3610, 231763, 237193, 232998, 191365,
    256325, 91103, 119200, 58503, 93218, 119256, 122474, 93270, 42897, 186079, 266764, 24853,
    222070, 81045, 10497, 12048, 102784, 261617, 154168, 3382, 163124, 42096, 1894, 31892, 261864,
    322985, 65991, 136249, 159431, 226990, 279305, 222371, 306193, 147583, 226413, 155926, 122188,
    243571, 43447, 43463, 226925, 105473, 184271, 177574, 220206, 147641, 121720, 38881, 253258,
    276405, 210224, 53199, 198031, 343895, 115378, 13718, 52101, 68198, 33785, 198048, 166479,
    165799, 270306, 284869, 101380, 66344, 123246, 122736, 215940, 81011, 13948, 112932, 203458,
    185812, 174012, 84407, 24969, 50036, 202650, 251173, 128676, 184737, 265461, 154562, 295284,
    116132, 343062, 52653, 340324, 119377, 350497, 5619, 227458, 178322, 91222, 204304, 36627,
    320828, 342396, 162905, 333061, 146098, 17369, 204435, 257759, 330584, 249793, 132726, 95360,
    230172, 157511, 193513, 6801, 281857, 6845, 276863, 210417, 223467, 167846, 329500, 220790,
    254440, 302835, 350449, 342864, 327216, 324542, 266521, 174582, 245153, 150285, 153056,
    245466, 282017, 350520, 330700, 168929, 350543, 125499, 349197, 286994, 172413, 290568]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [88363, 54799, 88377, 54813, 63121, 164312, 143029, 225687, 55738, 215293, 127265, 33546, 80243,
    27766, 64703, 35351, 129417, 23925, 173083, 51134, 28428, 30201, 88934, 100250, 104354, 83370,
    127384, 120161, 35736, 185883, 50338, 313369, 128044, 288937, 712, 55587, 88917, 117813,
    55464, 92065, 171044, 166050, 3418, 43817, 110151, 148104, 210892, 123048, 131464, 265432,
    226688, 92451, 93366, 156656, 118414, 14059, 343106, 319227]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [38267, 88363, 89203, 63121, 129856, 54799, 82097, 80263, 129417, 225687, 28428, 88934, 23925,
    127384, 712, 51134, 30201, 166050, 12233, 171168, 3418, 94153, 43817, 110151, 210892, 87613,
    92451, 162934, 59583, 337116, 344480, 350424]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [9061]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [9061]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [38267, 27424, 54799, 103797, 94, 214786, 63121, 246896, 170073, 163378, 103775, 28096, 119834,
    33631, 50774, 272, 33556, 203531, 160463, 129872, 113754, 249178, 232525, 30984, 91518,
    119959, 55151, 252535, 113819, 80461, 242939, 376, 113760, 40870, 185079, 29865, 196709,
    261787, 127260, 85844, 41024, 221481, 35670, 38518, 953, 85914, 214372, 22602, 612, 83459,
    10324, 237877, 130384, 82097, 390, 134901, 80501, 102914, 76083, 185209, 32173, 111957, 1621,
    55464, 10705, 38772, 185226, 12233, 63322, 80783, 27887, 155283, 113803, 23045, 175459,
    131130, 242220, 219927, 55674, 63830, 226040, 120449, 225078, 207231, 127760, 1907, 121324,
    102910, 153181, 271142, 137779, 224974, 101432, 100859, 76331, 28400, 100966, 64172, 38602,
    127698, 55432, 10497, 131806, 41611, 3382, 31892, 65964, 92192, 65999, 43447, 119200, 66925,
    14725, 14751, 87613, 263453, 24853, 112932, 77165, 81045, 120939, 80900, 145386, 197917,
    261864, 133719, 65982, 190142, 136249, 190150, 58017, 94153, 222353, 279305, 102986, 77508,
    77535, 317384, 32318, 232998, 251688, 176904, 43817, 260885, 131425, 91103, 101784, 105473,
    29160, 115278, 184271, 177574, 42568, 211868, 110214, 58553, 38881, 276405, 53199, 343895,
    127915, 198048, 166479, 175814, 93270, 99006, 106604, 101380, 248792, 123246, 185812, 77067,
    24969, 305269, 315512, 189395, 162610, 59362, 162934, 153908, 340195, 337116, 157511, 59857,
    193513, 281857, 320035, 223467, 30617, 311758, 316477, 217348, 254440, 18044, 302835, 350449,
    342864, 327216, 266521, 168361, 245153, 299440, 187392, 153056, 245466, 130682, 256724,
    125054, 200567, 168571, 350545, 303012, 264482, 125320, 218155, 84978, 350543, 73276, 325612,
    286994, 283986, 172413, 280980, 194419]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [27489, 22381, 50672, 49468, 127039, 249192, 129856, 63562, 232011, 34885, 23925, 155297, 33640,
    222161, 231709, 242861, 275242, 37612, 10023, 137303, 80263, 103430, 49540, 48291, 241053,
    137503, 9306, 235956, 235924, 63333, 28428, 56678, 56037, 28433, 23130, 276316, 127384,
    303602, 89092, 35322, 246987, 220016, 13054, 137697, 231763, 93218, 249220, 109718, 89415,
    37957, 185149, 3374, 1894, 144177, 65434, 322985, 92810, 173455, 102960, 222392, 147583,
    137845, 223657, 43463, 165593, 220206, 210892, 13718, 42897, 186079, 266764, 50036, 59583,
    283225, 230172, 6801, 6845, 210417, 350424, 72270, 350571, 350587, 330196, 330700, 290568]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [88375, 27497, 50672, 52750, 83093, 127280, 126983, 33598, 137303, 23100, 242837, 247026,
    181339, 246949, 31072, 9518, 80374, 136681, 127979, 137503, 51831, 50856, 120415, 86865,
    28433, 173141, 303606, 246987, 56278, 3374, 209196, 152755, 13054, 165410, 63854, 144943,
    137697, 83701, 143356, 39533, 220204, 223445, 43600, 13718, 128590, 266764, 106639, 114887,
    50036, 59583, 350477, 334037, 123661, 217207, 6845, 212562, 225305, 140442, 72270, 245094,
    344629, 234106, 8278, 264447, 254886, 303554, 35202, 33184]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [9061]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [88375, 9100, 158, 63105, 50672, 27497, 52750, 9267, 83093, 22701, 137303, 126983, 33598,
    155297, 127039, 247026, 38322, 31072, 9518, 164742, 258179, 80374, 10023, 23130, 303606,
    35322, 246985, 56941, 93218, 181323, 39158, 221976, 155763, 235693, 165410, 93640, 83701,
    231763, 43463, 226432, 93800, 224094, 67934, 39533, 220204, 210211, 176970, 13570, 148099,
    223445, 265432, 186077, 266764, 106639, 217207, 230172, 225305, 295612, 183708, 72270, 342148,
    344629, 61018, 33132, 292505, 33184]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [38267, 88375, 22294, 29809, 261386, 35275, 50672, 27489, 63121, 126983, 52750, 75460, 40302,
    75541, 29872, 90929, 170073, 160455, 33631, 119834, 30960, 163378, 82153, 249178, 119863,
    224035, 75763, 63415, 225687, 31072, 127280, 52918, 119894, 232525, 50774, 75748, 33843,
    27671, 22967, 85844, 113760, 226065, 196709, 185079, 236160, 109626, 9567, 146751, 184142,
    35537, 271102, 111867, 75944, 612, 40995, 275229, 23743, 134197, 38518, 164629, 113828,
    137295, 55486, 83626, 314638, 34796, 86865, 214017, 38772, 10751, 38206, 37982, 206333, 23100,
    232505, 235956, 246949, 63322, 76083, 22602, 63854, 173141, 219605, 10324, 214372, 247026,
    181323, 181339, 237877, 10793, 86778, 27607, 127463, 89127, 55464, 91765, 55751, 51016, 30175,
    202555, 219925, 77177, 234844, 249245, 30062, 127979, 120580, 23385, 236614, 76633, 200882,
    104947, 134157, 2155, 51831, 56519, 38912, 11107, 127698, 241540, 137428, 144943, 87030,
    25171, 226352, 1932, 207135, 287105, 80478, 188772, 3489, 29013, 51778, 163541, 316220,
    243483, 56946, 166190, 121074, 87435, 31542, 173380, 92111, 166068, 92732, 66548, 144340,
    24009, 131948, 155192, 304943, 326460, 77404, 183041, 83701, 24029, 166699, 146920, 236565,
    11588, 308629, 236236, 232029, 173486, 28549, 315185, 220125, 340144, 166781, 87257, 92837,
    211822, 13383, 176904, 250839, 14544, 2858, 93800, 209330, 36384, 102262, 43570, 48794,
    132489, 110214, 13901, 153573, 65964, 87051, 42245, 11803, 104656, 252340, 25341, 326512,
    243514, 165474, 87237, 80934, 104691, 121546, 129616, 236776, 57921, 243213, 33967, 186224,
    159477, 78308, 52590, 36310, 251688, 78327, 134246, 4524, 143356, 261488, 240402, 226432,
    289272, 156200, 118287, 138195, 3752, 249495, 216047, 67916, 29160, 58982, 14676, 265403,
    106292, 313358, 260938, 243822, 253057, 58553, 2974, 223445, 322993, 84288, 78516, 67012,
    52081, 33787, 87613, 77617, 132132, 93240, 211945, 278012, 14911, 84319, 165045, 24853,
    315168, 67297, 13912, 146051, 287345, 51633, 93368, 105714, 181830, 67429, 15126, 66419,
    210906, 99055, 68900, 185318, 173809, 307432, 77471, 80951, 92882, 136249, 185647, 135170,
    58773, 156142, 185657, 207431, 105295, 43308, 42442, 105326, 39480, 51517, 214097, 98974,
    66141, 113872, 93207, 13509, 42568, 138640, 114601, 94210, 161316, 132109, 129681, 14828,
    42728, 49728, 41902, 220296, 153281, 171575, 85499, 226675, 240442, 161723, 114805, 170823,
    99006, 51625, 266764, 42928, 172746, 173979, 114872, 138790, 77054, 114887, 43723, 133815,
    185795, 165090, 49963, 122840, 94116, 251182, 340025, 350603, 268214, 327408, 6329, 350477,
    103214, 342476, 208446, 310561, 123661, 210400, 291913, 349776, 312342, 334057, 217207,
    209659, 90797, 59857, 350484, 340210, 271691, 324355, 225305, 143658, 149866, 233735, 30617,
    210447, 350617, 220738, 350634, 134707, 128890, 140509, 150011, 350655, 299941, 157815, 54720,
    81830, 140623, 217572, 256990, 72162, 193890, 256694, 45871, 45880, 283521, 86169, 150235,
    291934, 88805, 289786, 46094, 197328, 18324, 334898, 46188, 152808, 150313, 190866, 124522,
    18576, 60395, 340641, 135669, 18658, 316817, 268865, 336716, 124836, 79582, 179434, 349249,
    60671, 228836, 79627, 349932, 344629, 130682, 338878, 154870, 252074, 283779, 179608, 8051,
    61104, 8077, 223093, 200586, 242526, 224616, 350664, 168624, 282186, 49177, 46517, 46528,
    158459, 204972, 254886, 19300, 8375, 340132, 306802, 179748, 223120, 265595, 141304, 228968,
    350445, 73066, 168858, 130792]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [86226, 79712, 334141, 350685, 322621, 340086, 134480, 303554, 305702, 332219, 205168, 275609,
    269366, 290110, 347387, 303116, 306881, 194419, 20191, 97306, 350691, 310672, 73670, 246028,
    8970, 294783, 143863, 281186, 350715, 142081, 349210, 37033, 213365, 246339, 237052, 288604,
    188288, 350725, 99903, 229579, 21063, 269660, 129101, 313777, 37061, 175117, 333651, 202089,
    321325, 277740, 172546, 151446, 30829, 206780, 350744, 47794, 194977, 225645, 169645, 321945,
    286737, 47960, 313210, 337454]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [0, 29838, 30936, 75482, 63110, 54799, 34190, 9125, 50856, 40871, 55035, 63308, 9531, 40307,
    55152, 127037, 388, 90948, 153113, 242863, 10735, 63291, 27773, 242837, 231717, 226142,
    243115, 49660, 55432, 263184, 98428, 85858, 104383, 38751, 173190, 10989, 81057, 279046,
    155270, 113803, 134623, 88675, 80501, 75641, 88427, 159334, 86907, 267423, 171208, 137697,
    57635, 1594, 28428, 131130, 170381, 38602, 83663, 215670, 152755, 164754, 136681, 91888,
    11571, 56278, 12233, 12279, 80900, 90979, 147293, 209251, 31892, 219801, 260810, 78189,
    272349, 24458, 77165, 80406, 55674, 103458, 219645, 81160, 3374, 56333, 100380, 102611,
    120916, 144490, 1894, 165013, 137380, 103619, 87078, 235817, 156229, 177548, 295176, 175783,
    252951, 14725, 275126, 253335, 118409, 350757, 68476, 303338, 48995, 106863, 53325, 120939,
    147093, 159132, 77551, 152068, 57310, 3588, 89780, 118206, 98930, 37707, 190278, 110151,
    14659, 143233, 262576, 232747, 266828, 114565, 90240, 166317, 101784, 231509, 115309, 263388,
    266974, 210882, 68110, 278040, 130556, 66160, 68180, 127915, 314767, 83981, 38084, 111367,
    339796, 270172, 165869, 231217, 263470, 226715, 39648, 174016, 14059, 237339, 14104, 59137,
    219904, 272963, 348714, 6298, 45009, 140224, 204515, 328608, 284687, 220661, 323640, 6697,
    193513, 287880, 223467, 87971, 265572, 302286, 348746, 211250, 45594, 157759, 217479, 275485,
    212695, 179052, 285938, 278993, 265860, 95791, 277040, 145764, 60086, 284733, 314105, 85777,
    275523, 95937, 350201, 7814, 268747, 299481, 295837, 305836, 334937, 349635, 234106, 282015,
    249974, 198968, 234150, 311290, 18994, 310650, 46418, 96585, 168571, 8278, 289932, 96682,
    308200, 172226, 278266, 282219, 300011, 326396, 344907, 168916, 168952, 96903, 150884, 172413,
    277515, 79836, 79934, 350363, 237547]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [75434, 230809, 27425, 22286, 80203, 22381, 50722, 37838, 35296, 251506, 83119, 85436, 235660,
    119972, 31320, 129907, 30995, 170122, 86968, 9237, 127131, 546, 111938, 109718, 23913, 34521,
    183510, 242683, 48315, 38706, 184881, 226531, 56470, 131572, 214898, 49587, 145373, 40400,
    48399, 63809, 134093, 89136, 101163, 11607, 13054, 243592, 118298, 42630, 48272, 22729,
    215439, 184176, 67621, 235759, 211038, 196233, 93758, 185723, 235802, 43484, 3714, 83877,
    276501, 266947, 67925, 66990, 253327, 342084, 316413, 42915, 186085, 82694, 24971, 4278,
    59583, 312729, 285896, 95693, 135702, 308139, 141228, 348871, 287077, 125237, 330704, 289988,
    350286, 264560]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [75434, 230809, 22286, 80203, 40260, 50722, 22504, 83119, 258483, 40882, 40898, 202228, 261762,
    119875, 22701, 29865, 546, 346202, 215015, 9237, 127131, 63213, 31320, 145372, 10187, 120377,
    183510, 219484, 22729, 111938, 34521, 86711, 164749, 31593, 11037, 184881, 144009, 235993,
    144182, 226531, 214898, 80551, 38706, 63789, 175464, 63809, 134093, 89103, 172822, 173434,
    93640, 83951, 106324, 42915, 113018, 995, 215439, 134219, 11607, 42211, 211038, 196233,
    251620, 185723, 135237, 43484, 276501, 67925, 203344, 258857, 14814, 66990, 122522, 342085,
    173965, 93324, 24879, 106639, 41976, 115003, 283270, 17737, 95546, 45982, 233853, 350782,
    19011, 150635, 168650, 53705, 289988, 172297, 283904, 340071, 151081]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [27424, 80203, 22337, 94, 35296, 203531, 100776, 22701, 251506, 30984, 63213, 48272, 134849,
    252535, 86968, 29865, 129907, 302537, 104123, 30995, 119972, 23913, 76178, 170122, 23307,
    131572, 22489, 120415, 11037, 82188, 56470, 127131, 214898, 48315, 64501, 127384, 83459,
    82279, 242939, 80551, 64172, 134085, 234902, 99998, 13054, 235693, 103857, 134983, 122284,
    118298, 177559, 40400, 23247, 120449, 101163, 184176, 1879, 56398, 235759, 93640, 211038,
    15330, 147961, 3714, 83877, 276501, 266947, 203344, 3856, 66925, 177574, 68649, 253080,
    253227, 253327, 232933, 166479, 342084, 316413, 106604, 106639, 41976, 4278, 159654, 59583,
    71460, 312729, 320035, 348411, 6963, 288001, 285896, 300511, 214268, 179564, 338890, 39942,
    154918, 150635, 287077, 125237, 330704, 168732, 350286, 264560, 340071, 182633, 255109, 9035]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [75434, 27424, 80203, 33534, 22504, 134121, 100776, 202228, 30984, 22701, 134849, 129907, 50898,
    63213, 27954, 546, 83093, 29865, 30995, 31320, 346202, 86968, 9237, 127123, 219484, 111938,
    120377, 183506, 83250, 170122, 82188, 131572, 214898, 22729, 242683, 63789, 120415, 164749,
    31593, 144009, 86711, 235993, 144182, 226531, 9373, 242939, 64501, 63809, 83459, 14194,
    173434, 93640, 83951, 177559, 106324, 106604, 80551, 64172, 120449, 226096, 99672, 78100,
    1879, 232045, 102986, 196233, 251620, 110101, 147961, 235802, 135237, 83883, 276507, 203344,
    184271, 51522, 66925, 3885, 253080, 159253, 289280, 14814, 232933, 166479, 342085, 106639,
    41976, 249144, 115003, 267076, 283270, 334022, 344447, 350797, 320035, 29529, 17753, 285896,
    308139, 154918, 150635, 183114, 53705, 125237, 289988, 205006, 172297, 340071, 292505, 255109,
    317888, 169289, 285029, 151081, 213246]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [0, 75434, 29838, 75482, 63110, 33534, 40260, 85305, 202228, 22504, 134121, 119875, 9125,
    258483, 100677, 160, 22701, 50856, 34186, 40871, 29865, 27954, 55035, 235661, 346202, 40307,
    145372, 27522, 111938, 131070, 242863, 185095, 40920, 127037, 388, 31320, 38396, 120377,
    219484, 89103, 10735, 243115, 9237, 22729, 27773, 275248, 49660, 231717, 183506, 10989, 23270,
    86711, 164754, 136681, 155270, 164749, 55432, 86907, 12299, 144182, 93640, 136205, 85858,
    159334, 1594, 28428, 63789, 63809, 11571, 41629, 173434, 146987, 226531, 267437, 272988,
    82332, 28385, 56229, 22884, 88675, 215439, 166003, 247326, 98673, 56333, 78084, 78100, 12279,
    235993, 243421, 90979, 219801, 260810, 24458, 156229, 83951, 43526, 177548, 51522, 177559,
    3885, 175783, 252951, 166479, 342085, 132603, 118439, 173664, 80551, 170983, 236605, 12124,
    12178, 3374, 102611, 82603, 54087, 165329, 147093, 1879, 144490, 166140, 267423, 65811, 31892,
    42211, 272351, 81380, 92951, 159132, 29133, 3588, 186016, 89780, 196233, 190278, 226591,
    251620, 135237, 232747, 266828, 87078, 90244, 13490, 93872, 203344, 184271, 196837, 261513,
    243893, 14725, 210882, 289280, 14814, 340225, 130108, 314767, 122522, 171566, 123104, 339796,
    93324, 270172, 165869, 195395, 231217, 41976, 249144, 198080, 128599, 174016, 181840, 115003,
    77917, 348714, 6298, 44966, 45009, 283270, 334022, 71580, 345681, 217263, 350797, 17737,
    29529, 17753, 95546, 298469, 72413, 7462, 46054, 134021, 124457, 7814, 268747, 350782, 346057,
    7849, 202882, 256705, 202935, 305836, 350814, 286090, 349635, 234106, 60970, 317769, 326846,
    282106, 18994, 125161, 310650, 150635, 289932, 53705, 96682, 284542, 172226, 289988, 344907,
    172297, 8619, 283904, 168916, 340071, 292505, 180055, 169217, 305156, 317888, 349722, 169259,
    151081, 350363, 213246]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [22286, 219423, 83119, 37266, 257564, 546, 261762, 134137, 257014, 224841, 241983, 40882,
    153140, 225984, 63291, 10187, 38751, 144009, 80501, 98428, 995, 279046, 40898, 34521, 263184,
    56259, 171208, 75641, 111551, 38714, 56151, 49576, 175464, 82562, 256240, 42843, 42915,
    113803, 100830, 134654, 211794, 137443, 226550, 165013, 177271, 235817, 295176, 105488,
    276402, 38084, 253113, 173965, 39648, 145764, 312441, 249974, 234140, 198968, 168571, 224638,
    254920, 350828, 286267, 331703, 337331, 9036]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [214789, 90911, 22286, 219409, 83119, 28103, 546, 33837, 257014, 232086, 134137, 241969, 40882,
    153140, 225984, 82048, 120110, 153117, 23539, 40898, 91483, 49576, 260738, 995, 185172, 23411,
    159419, 191860, 38714, 112226, 56151, 76212, 175464, 84074, 152022, 41285, 935, 2354, 132284,
    84272, 103915, 113803, 100830, 134654, 207082, 56259, 256240, 195282, 11607, 154257, 243303,
    120781, 226550, 2117, 238077, 177271, 270950, 51969, 110101, 66889, 234951, 128415, 84264,
    147641, 165686, 276402, 42843, 253113, 173965, 42915, 156004, 273544, 162200, 95960, 72794,
    312441, 234140, 198968, 168571, 224638, 254920, 334708, 172319, 350828, 286267, 134511]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [53, 144, 54799, 27424, 261762, 257022, 9531, 232086, 63221, 236145, 134596, 241969, 9373,
    83093, 38751, 63291, 279046, 80501, 232045, 78189, 153117, 35564, 171208, 75641, 56151,
    113803, 64501, 29978, 226096, 144009, 137380, 39533, 77165, 104383, 100830, 64172, 55674,
    10295, 226550, 165013, 177271, 102986, 114529, 235817, 263388, 105488, 38084, 156434, 237337,
    149712, 145764, 96289, 249974, 278266, 205006, 350828, 255109, 189733]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [53, 144, 90911, 40845, 27424, 52942, 37558, 257564, 261762, 225984, 257022, 232086, 9373,
    236145, 241969, 83093, 33837, 134596, 28103, 995, 155061, 120366, 80501, 63291, 75995, 191860,
    91483, 35564, 76212, 152022, 185172, 10295, 935, 134654, 132284, 39533, 707, 153117, 113803,
    100830, 120463, 279799, 154257, 226550, 165013, 51969, 66889, 147641, 122611, 42843, 156434,
    173965, 156004, 149738, 235275, 329112, 185019, 311773, 205006, 350828, 255117, 189733,
    262636]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [0, 27424, 29838, 30936, 94, 80203, 54799, 202228, 9267, 22504, 203531, 83093, 30984, 80541,
    100776, 9125, 127123, 9237, 40870, 22701, 219480, 252535, 31100, 29865, 117784, 37315, 376,
    134849, 40307, 104123, 22493, 85436, 9531, 129907, 63655, 30995, 50898, 388, 83250, 86968,
    76109, 41024, 153117, 231717, 131572, 63291, 170122, 11037, 223613, 120377, 49660, 76178,
    80501, 88427, 120415, 38751, 55432, 35342, 93640, 242939, 85858, 104383, 83459, 78189, 113803,
    104420, 64501, 1621, 134623, 226096, 99672, 207231, 80900, 83663, 173434, 65982, 119972,
    184577, 80551, 91888, 175459, 64172, 55660, 55674, 38602, 120449, 12124, 185237, 144287,
    28483, 101552, 215670, 209196, 171208, 31892, 56398, 145818, 137380, 260810, 147961, 103619,
    43526, 41838, 39533, 207477, 13570, 106324, 14725, 224180, 42862, 200431, 263453, 106604,
    118409, 83297, 155283, 170381, 56333, 100382, 102611, 53325, 196609, 65951, 155763, 102689,
    102986, 152068, 243797, 102464, 262576, 83883, 276507, 90206, 324463, 101784, 203344, 66925,
    3885, 211868, 175801, 78385, 78454, 232933, 68180, 144575, 12778, 81498, 308882, 342084,
    38084, 185384, 171620, 106639, 237337, 305269, 68476, 59137, 323266, 159654, 272963, 45009,
    274630, 84738, 328608, 323640, 149782, 193513, 287880, 320035, 336685, 344476, 311440, 29529,
    223467, 316477, 217348, 123866, 289647, 285896, 72221, 339451, 265860, 300511, 202882, 305836,
    306745, 334937, 131295, 338890, 198968, 96585, 39942, 154918, 168571, 311773, 150635, 183114,
    33069, 279326, 125237, 205006, 125320, 239396, 326398, 350839, 344907, 340071, 33132, 91342,
    96903, 150884, 292403, 292505, 172413, 47093, 172982, 255109, 277515, 311508, 61733, 350849,
    79934, 285029, 158797, 83068]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [22337, 272, 103775, 251506, 35296, 953, 50856, 33556, 113754, 137303, 48272, 9518, 27773,
    302537, 98428, 214898, 23247, 28428, 243115, 82279, 152755, 82097, 136681, 131130, 81057,
    134085, 3374, 12279, 137697, 121023, 103857, 137779, 177548, 175783, 152190, 23913, 12100,
    101163, 56278, 3382, 197917, 102910, 43447, 156229, 119200, 252951, 42585, 253080, 253227,
    166635, 207324, 155991, 77067, 52153, 312729, 348411, 6963, 214268, 350867, 234106, 294379,
    8278, 199134, 96828, 84988]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [75434, 158, 33534, 134121, 63221, 52942, 144239, 50856, 10735, 9388, 35296, 27773, 31593,
    214898, 28428, 243115, 272988, 9518, 242863, 63789, 10989, 109737, 81057, 279046, 86711,
    12279, 235993, 243421, 90979, 83951, 175783, 27954, 164754, 131130, 23913, 56278, 3374,
    247096, 147093, 219801, 267437, 43447, 110151, 156229, 177548, 252951, 257906, 68649, 303644,
    249144, 174016, 334022, 268675, 234106, 252109, 8278, 289932, 53705, 287083, 274134, 342585,
    317888]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [158, 9100, 22337, 134121, 251506, 103775, 272, 246896, 33556, 113752, 55151, 130384, 9518,
    10143, 237858, 221481, 953, 129924, 23247, 27887, 144141, 12204, 323045, 103857, 35296, 89240,
    10023, 100966, 131130, 242220, 109737, 134085, 127589, 302537, 137697, 137779, 152190, 82097,
    1341, 30140, 81045, 23913, 81057, 76487, 41305, 131085, 56278, 3382, 147093, 197917, 230907,
    102910, 271142, 138033, 234926, 43447, 67934, 53154, 119200, 121694, 220204, 210211, 177595,
    42585, 253227, 93324, 248792, 155991, 77067, 220661, 348411, 299874, 268675, 214268, 294379,
    335864]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [75434, 53, 144, 9100, 85305, 134121, 103775, 52942, 33556, 272, 134596, 164721, 9388, 27773,
    237858, 10143, 23247, 23345, 1494, 10059, 76826, 144141, 12204, 103857, 129924, 9518, 109737,
    10040, 302537, 147093, 83951, 175783, 113754, 242863, 48399, 30140, 10023, 28428, 23913, 935,
    131085, 173757, 144490, 131840, 3777, 67934, 156229, 53154, 220204, 42585, 93324, 77067,
    12902, 235275, 30678, 268675, 309346, 305617, 317888]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [27424, 257022, 53, 75434, 54799, 40260, 144, 33534, 221450, 144239, 30984, 134121, 9125, 9267,
    22504, 202228, 114061, 160, 100677, 34186, 22701, 31100, 83081, 52942, 203531, 27954, 98407,
    83093, 27773, 134596, 30995, 63221, 9373, 54946, 242863, 9388, 29865, 146439, 252554, 55199,
    388, 129438, 214823, 120350, 87114, 232086, 49660, 104420, 10989, 10639, 219480, 63291,
    153117, 63789, 38751, 23268, 120377, 98620, 222138, 275248, 85858, 159332, 113803, 120415,
    120366, 231717, 183506, 234859, 111594, 10654, 31393, 93640, 376, 164754, 136205, 104383,
    28428, 80501, 98493, 231041, 232045, 56398, 272988, 707, 64501, 1621, 10040, 55432, 29978,
    10295, 86711, 166094, 241254, 90979, 290433, 171208, 65811, 224864, 173434, 165013, 39533,
    175783, 80551, 82332, 1594, 23248, 64172, 185172, 64422, 53958, 11571, 56333, 147093, 144490,
    284856, 219801, 137380, 318239, 147323, 129613, 258549, 53376, 32030, 266828, 90206, 156229,
    83951, 53154, 66925, 278717, 3885, 166344, 42862, 38084, 93308, 84352, 166553, 131665, 320518,
    28377, 28385, 56229, 100830, 76045, 55660, 55674, 23130, 80805, 120449, 279799, 166003, 12124,
    98673, 207231, 24428, 145818, 247459, 185303, 172884, 121955, 109807, 184916, 28302, 252725,
    220133, 102689, 102986, 115164, 89780, 15355, 114531, 136742, 40533, 176621, 251620, 66889,
    203344, 51522, 243633, 93906, 13570, 257906, 154362, 175801, 14725, 159253, 275126, 232933,
    171530, 342085, 303644, 123104, 156651, 263453, 253128, 93324, 270173, 195395, 15497, 249144,
    248812, 15090, 173664, 271607, 149712, 149782, 262447, 340058, 72409, 145764, 259746, 95886,
    306701, 202882, 350884, 306745, 286113, 96289, 350247, 350902, 326846, 125161, 310650, 311773,
    286236, 46563, 125320, 172297, 340071, 292505, 172982, 255117, 189733, 61733, 317888, 350919,
    208884, 199638, 344679, 322740, 109060, 143966, 142664, 327100, 293815, 191228, 225657]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [0, 29838, 134849, 40307, 75482, 40871, 164749, 10735, 78189, 50856, 31320, 37315, 63809, 99672,
    279046, 236094, 31892, 80693, 65982, 260810, 106604, 83297, 63938, 3374, 12279, 152068,
    260771, 191912, 83883, 93872, 68110, 14814, 68180, 200431, 339796, 237337, 181860, 336685,
    277040, 295837, 305836, 334937, 79598, 234106, 239396, 344907, 350849, 350363]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [0, 29838, 90911, 63110, 40845, 37558, 28103, 257564, 75995, 75482, 444, 103941, 33698, 252535,
    22729, 236145, 241969, 1494, 10735, 40871, 75732, 33837, 55035, 63809, 10059, 155061, 226531,
    164749, 935, 134654, 195282, 3374, 154257, 12279, 31892, 226550, 132284, 29133, 232747, 93872,
    122611, 42843, 171566, 339796, 115003, 149738, 217233, 235275, 305836, 234106, 60970, 180055,
    262636]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [29838, 9100, 94, 272, 100776, 131572, 134849, 40307, 41024, 33556, 175459, 103941, 52713,
    252535, 75995, 10143, 1494, 76178, 33698, 35342, 78189, 37315, 237858, 184577, 164721, 10059,
    86968, 104266, 55518, 236094, 65982, 260810, 106604, 33827, 9518, 242683, 103446, 63938,
    23345, 99672, 223613, 279046, 144141, 31892, 247426, 65494, 25375, 152068, 260771, 191912,
    83883, 67934, 77067, 305269, 235275, 336685, 305617, 239396, 196508, 150884, 274134, 325103,
    262636, 350849]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [9100, 90911, 129940, 37558, 35497, 134849, 287217, 257564, 252535, 75995, 444, 41186, 175459,
    35836, 103941, 75482, 52713, 23869, 55866, 1494, 76178, 33698, 35342, 75732, 33837, 111936,
    37315, 248910, 164721, 63809, 10059, 55518, 236094, 78189, 191912, 122611, 28103, 9518,
    242683, 103446, 1223, 164749, 155061, 10526, 195282, 322018, 132284, 247426, 38687, 88472,
    29133, 66801, 260771, 67934, 243893, 201716, 42843, 106590, 235275, 336685, 305617, 196508,
    340098, 325103, 262636, 299006]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 2, 4) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R03.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,7,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,5,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,7,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,5,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,3,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,3,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,1,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,3,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,1,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,1,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,7,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,5,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,7,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,5,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,3,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,3,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,1,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,3,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,1,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,1,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,-1,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,-3,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,-1,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,-3,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,-1,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,-5,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (1,2,4) (7,-7,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,-5,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (1,2,4) (5,-7,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,-3,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,-1,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,-3,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-1,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-3,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-1,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,-5,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (1,2,4) (3,-7,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-5,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-7,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-3,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (1,2,4) (1,-1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,7,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,5,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,7,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,5,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,3,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,3,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,1,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,3,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,1,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,1,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (1,2,4) (-5,7,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (1,2,4) (-5,5,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (1,2,4) (-7,7,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (1,2,4) (-7,5,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,3,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (1,2,4) (-5,3,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (1,2,4) (-5,1,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (1,2,4) (-7,3,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (1,2,4) (-7,1,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,1,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-1,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-3,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,-1,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,-3,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-1,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-5,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-7,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,-5,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,-7,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-3,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (1,2,4) (-5,-1,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (1,2,4) (-5,-3,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (1,2,4) (-7,-1,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (1,2,4) (-7,-3,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,-1,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (1,2,4) (-5,-5,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (1,2,4) (-5,-7,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (1,2,4) (-7,-5,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (1,2,4) (-7,-7,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (1,2,4) (-3,-3,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (1,2,4) (-1,-1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (1,2,4) (0,0,-1) (1,1,0) R03.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (1,2,4) (0,0,-1) (1,1,0) R03.union 0 :=
  done0

end Sun273568.Quad.Geo6.R03.NegZ
