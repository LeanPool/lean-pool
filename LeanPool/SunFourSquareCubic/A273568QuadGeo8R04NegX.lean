/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R04Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R04.NegX
/-- Packed bitset 0 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask0 : Nat := sunMask% [
  "3b3ff1abfff9233af3f1fef02138f0013cf1ffffff333bf30938f0457df5f3f8f09138f48db8f8abbffa81",
  "79f1ffffff233fff01f8f0f7bbfb0139f027faf2b9b8fc8939f50338f23f39f1fffcfcafbaffcffaf01f3a",
  "f20f79ff0ff9f22f3bf20f3cf01f7ff11ff9f58fb8f9afbaffafbafa0f78f1ffffff2f3ff60ffcf03f3afa",
  "4f38f02f3ef2bfbafecff8f58f3cf33339f5aafcff2f3af7f1fbf4a038f42038f53139f7ffffffa8b8fca0",
  "3cf522faf6a23cf4667cf4affafe2078f5767eff333ff7ffffff323afe71f9f52f3af6fcfcfcacfcf5ffff",
  "fffffdffcefcfceefeffeefefeddfdffccfcfdccfdfeeefefecffcfcccfcfccffcfdccfcfeccfcfceffeff",
  "ccfcffdcfefceefffeccfcfcffffffccfcfceffefefffffffdfdfdeffcfe333ff1fafff823faf3e0faf071",
  "38f0223aff21b9f3223af22838f02038f0ffffffa038f0263af3abbefa2478f1767ffc323ff622f8f0323a",
  "fa2078f4233af2b8bafcaa3aff2638f2773ff3cbfff8623ef3c0fef1553df1403cf1ffffff62bef2483cf0",
  "547cf4fafef8c03cf0447cf4efbefa407df5547ffc623ff65ffdf972fefac83cf0633ff2dafcfcc83cf5ea",
  "bcfbg12/327ff3d0faf198f8f9f47cf5117ff3f27af3dc7cfd1078f132faf39079f1f57cf5fffafb107cf5",
  "54fefd3b7fff98f8f9727afb1478f1337bf3ffffffbf7bf713f9f3bfb9ffffffff2bbaf3f8fef200b8fac0",
  "b9f300b9f222baf22abaf200b8f302f8f28ff8f20fb8f2effefeffffff54feff2ffff610f8f232bafa22ba",
  "f22bbaf2b9b8ff88b8f706b8f23f7bf7affff82f7af3effbf02f78f02ff8f12f79f22f7af2ffffff2ffff1",
  "ffffffef7cf42f7af3bffbfbffffff7f7efcffffff2ff8f0ff7ffb2f78f22f7af2bff9fcaf78fd2ff8f2ff",
  "fdffdefcfcf67ef7f4fef4ffffff577df5767ff7767ef65cfff65c7cf476fcfcd47cf4547cf4fffefe557f",
  "f5547efc767ff654fcf4777efe547cf47ffef6dffefcffffff76fff6337ffbaafff8233fffe0fff8243ffc",
  "f03fff203ffaf2fffaf93ff8203ff832fff8aa3ffa3f3ff9ffffff647ffd747ffe263ffe64fffc323ffa28",
  "3ffcf33fffffffffaa3ffd2a3ffbg145/77ff5fbfff8fffffff0faf2f23af2f03afff83bf3f2faf2f83af0",
  "f03af0fafaf0f47ef4f63af2fffffff27af1ff7efef23ffef1fff1f23afaf83af1fffffff9bbfdffbaf5f6",
  "7ef6ff3dfffafcfffa3bfff8fafffffffff878fff839fffa3afffa78fff838fffaf9fffe7cfffe38ffffff",
  "fff879fffc7efffabffffdf9fffffffff8b8ffff7efff8b8fff838fffa38ff333fffcffdfcffffffe2fff2",
  "00bdf2883df1c8bdfaee7ff60f3df2913ff12afdf0cf7df4ff3df0abbffaffffff547ffd623ff6ffffff32",
  "3ffa203df0ffffff9cbdfc883df5833df2bbb9f98afcfcaabafbccfaf888b8f8cab8fb8fb9faafbbfb88b8",
  "f88cf8facaf8fc88b8f8ffffffabbbfa88f8fbdcfffcaabffeccfffcbfbafa8ff8f8abfafa9fb8fcccfcfd",
  "ffffff3ffdff8afdfc22fff7c0fff400fdf400fdf500fdfe22fffffffdf4f0fdf412fdf4a2fff484fdf5ff",
  "ffff00fdf554fffc22fffff4fdf432fffe01fdffffffff98fdfc88fdf50ffffffffdf5affdf873bff3e1fa",
  "f025bfff65fcf521bdf223faf269b8f023baf2f3f8f8a3bff035b8f0abbafe21fcff75fefcffffff29f8f9",
  "33bafb21baf023baf2bbb8fcffffff23baf23b7dff8afcfe2a3af7eafbf608f8f40af8f51839ffafbafe2f",
  "38f40839f40af8f4a8f8f40c3cfcfbfafe4f7cf7dc7efc3a3ff6ffffff3a3afe4c7cf4fb3af698b8ffffff",
  "fffa78f6b73bf1dffdf9263ffff4faf20438f00438f127fbfa263af31e38f00f38f006f8f2ffffff44fcfd",
  "ffffff4478f1547ffc263fff04f8f2363afa4438f0g12/8c3fff9739f33339f9aafff8223bffe0fbf221f9",
  "f02039f1ffffff223bff283df03139f122f9f0a039f02439f0abfbfaf07bf1747ffca2fff631f9f1323bff",
  "6039f0273bfab8b9fce8b9f53f3ff3b739f9aafdf8ffffffd9fbf99139f9803bffc47dfeb33bfb8839fc88",
  "b9f882fdf884bbf89fb9f9fbbbfa90f9f9dcfffea23ffe80f9f8ff7ffe88bbf8a33bfa98b9fcfffffff239",
  "fabbbbfb8afcf8aabafbc8fff8ffffff9bbff9c8b9fafbbbfb9fb8f998b8f88afaf888b8f8cefffcabfefa",
  "88f8fbffffffbabffeaafafabafaff88b8ffafbafab8b8ffe8b8fd8fbfff7339fdffffff633affc1fbf0c9",
  "b8f8413cf1c9b9fa633af249f8f04939f043fff0c178f04f38f0fbbafa4978f1557efe633ff641f8f0fbba",
  "ffc13cf0fffffff9bffcc9b8ff4339f23379f1fbfffb333bf3d1fbf195f9f1777ff7d57dff333bffff39f1",
  "3979f11bf9f99139f11539f1ffffff1f79f3ffffff333ff711f9f1333bfb3139f1333bf3ffffff9f39f59f",
  "b9fb33b9f38afcf8a2faf3c0faf000b8f000b8f100b9ff23baf288b8f80fb8f013f9f18fbcf004b8f0abba",
  "fe00f8f154feff26bff6fcfcfcffffff00b8f02fbaf398f8fc88b8fd02b8ff3f3bf5bffefb3ffafbdffaf0",
  "1f7af0ff3ef11f7bf33f3af29fbaf81f3ef29ffaf09fbaf11f7af0bfbbfa1f7af15f7efc3f3ff61ffaf8ff",
  "ffff1f3af1bf3af2dffefc9f3af7ff3bf2fffdfdcefffceeffffc4fef4ffffff4f7cf5447df6667efefc7c",
  "f4447cf44efcf4c47cf4ffffffeffefeffffff547efc6f7ff6fffcf4767efeccfcfc6ffeffdcfcfccf7cf5",
  "46fcf63f39f1affefa3f3bf3dffff10f38f14f7cf50f3bf6ffffffafbffa8f38f08ff8f88f38f00f3ff0af",
  "bafa0f78f15f7efcffffff0ff8f23fbffa5f7cf4fffffffff8fc8f78f5g150/"]

/-- Packed bitset 1 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask1 : Nat := sunMask% [
  "333ff18bfff8233af3c1faf00138f00138f1ffffff333bf30938f0457cf4f3f8f08138f08db8f8abbffa01",
  "78f1ffffff233fff01f8f0f33bfb0138f023faf299b8fc8938f50338f23f39f1fffcf8afbafbcffaf00f38",
  "f00f38ff0ff9f22f3af20f38f01f3ff11ff9f18fb8f8afbaffafbafa0f78f1ffffff2f3ff60ff8f03f3afa",
  "0f38f02f3af2bfbafe8f38f50f38f23339f5aafcff2f3af7e0faf42038f42038f53139f7ffffffa8b8fc20",
  "38f422faf6a038f4647cf4abbafe2078f5767efe333ff7ffffff323afe31f9f52f3af6fcfcfca8f8f5ffff",
  "fffffdfdcefcfceefeffeefefeddfdfdccfcfdccfdfeeefefecffcfcccfcfccefcfcccfcfcccfcfceffefe",
  "ccfcfddcfefceefffeccfcfcffffffccfcfceffefeffffffddfdfdcefcfe333ff1aafff822faf3e0faf020",
  "38f0223aff2039f2223af22838f02038f0ffffffa038f0263af2abbafa2078f1747efc223ff620f8f0323a",
  "fa2038f0233af2b8b8fcaa3af72238f2733ff3cafff8623ef3c0fef0513df1403cf1ffffff623ef2483cf0",
  "447cf4cafcf8c03cf0447cf4ebbefa407cf1547efc623ff65ffdf1723efa403cf0633ef2d8bcfcc83cf5ca",
  "bcfag12/327ff3d0faf198f8f9547cf5107ff3327af35c7cf51078f132faf39078f1547cf5bbfafb1078f1",
  "547efd327ff798f8f9327afb1078f1337af3ffffffbb7bf71379f3bbb9fbffffff22baf3c0faf200b8f200",
  "b8f300b9f222baf22abaf200b8f202f8f28fb8f20fb8f2effefeffffff54fefe2fbff600f8f232bafa22ba",
  "f223baf298b8fe88b8f702b8f23f7bf3affff82f7af3effaf02f78f02f78f12f79f22f7af2ffffff2f7ff0",
  "ffffffef7cf42f7af2bffbfbffffff7f7efcffffff2ff8f0ff7bfb2f78f02f7af2bff8fcaf78f52f78f2ff",
  "fdfddefcfc767ef7d4fef4ffffff557df5767ff6767ef65c7ff4547cf456fcf4d47cf4547cf4fffefe547f",
  "f5547efc767ff654fcf4767efe547cf4777ef6dffcfcffffff567ff6333ff9aafff8223ffbe0fff8203ff8",
  "f03fff203ffaf2fffaf83ff8203ff822fff8a23ffa3f3ff9ffffff647ffd747ffc223ffe64fffc323ffa20",
  "3ff8f33fffffffffa83ffd223ffag145/77ff5fafef8fffffff0faf0f23af2f03afff03bf2f2faf2f83af0",
  "f03af0f2faf0f47ef4f63af2fffffff07af1ff7efcf23ff6f1fbf1f23afaf03af0fffffff9bbfdff3af5f6",
  "7ef6fb39fffafcfffa3afff8fafffffffff838fff839fffa3afff838fff838fffaf8fffc7cfffc38ffffff",
  "fff878fffc7efffa3ffff9f9fffffffff838ffff7efff8b8fff838fffa38ff333dffcefdfcffffffe2fff2",
  "003df0003df188bdfa667ff60f3df0113df102fdf0cf7df4ff3df0abbffaffffff547ffc223ff6ffffff32",
  "3ffa003df0ffffff98bdfc883df5023df2bbb9f98afcf8aabafbc8faf888b8f888b8f98fb9faafbafa88b8",
  "f888b8f88af8f888b8f8ffffffabbafa88f8f9dcfefcaabffeccfffcbfbafa8fb8f8abbafa9fb8fcccfcfd",
  "ffffff3ffdff8afdfc22fff7c0fff400fdf400fdf500fdf622fffffffdf4f0fdf402fdf480fdf404fdf4ff",
  "ffff00fdf554fffc22fffff0fdf432fffe00fdffffffff98fdfc88fdf50ffdff77fdf5abfcf833bbf3e1fa",
  "f021bfff65fcf521b9f223baf229b8f023baf2f3f8f0a1bff025b8f0abbafa21f8ff75fefcffffff21f8f0",
  "33bafa21b8f023baf2b9b8fcffffff23b8f23b39ff8afcfc2a3af7eafaf608f8f408f8f50839ffaabafe0f",
  "38f40838f40af8f488f8f40c38f4abbafe4f7cf55c7efc2a3ff6ffffff3a3afe4c7cf4fb3af698b8ffffff",
  "fffa38f63739f19ffdf9263fffc4faf00438f00438f126fbf2263af20c38f00f38f006f8f0ffffff447cf4",
  "ffffff0478f1547efc263fff04f8f0363afa0438f0g12/8c3fff1739f33339f1aafdf8223bffe0fbf020f9",
  "f02039f1ffffff223bff2839f03139f122f9f0a039f02439f0abbbfaf079f1747ffc22fff631f9f1323bfa",
  "2039f0233bf2b8b9fca839f53f3ff3b339f98afdf8ffffffd1fbf99139f98039ffc47dfeb33bfb8839f888",
  "b9f882f9f88039f89f39f9fbbbfa8079f9d47ffca23ffe80f9f8ff7ffe88b9f8a33bfa98b9fcfffffff239",
  "fabbbbfb8afcf8aabafbc8fff8ffffff99bff988b9fabbbbfb8fb8f888b8f88af8f888b8f8ccfffcabbafa",
  "88f8f9ffffffaabffeaafafababaff88b8ffabbafa98b8ff88b8fd8fbfff7339f1ffffff633affc1faf0c9",
  "b8f84138f1c9b9fa633af24938f04138f043fff0c138f04f38f0ebbafa4178f1557efc633ff641f8f0fbba",
  "ff4138f0ffffffd9bffcc9b8fd4338f23339f1bbfffb333bf3d1fbf111f9f1777ff7557df7333bffff39f1",
  "1139f113f9f19139f11539f1ffffff1f79f1ffffff333ff711f9f1333bfb1139f1333bf3ffffff9f39f59b",
  "b9fb33b9f18afcf822baf3c0faf000b8f000b8f100b9ff22baf288b8f80fb8f013f9f18fb8f004b8f0abba",
  "fa00f8f154feff22bff6fcfcfcffffff00b8f02fbaf298b8fc88b8f502b8ff3f3bf1bffefa3ffaf3dffaf0",
  "1f3af0ff3af11f3bf23f3af29fbaf81f3af01ffaf09f3af01f3af0bfbafa1f7af15f7efc3f3ff61ffaf0ff",
  "ffff1f3af03f3af2dffefc9f3af5ff3af2fffdfdcefffceefeffc4fef4ffffff4f7cf5447df6667ef6fc7c",
  "f4447cf446fcf4c47cf4ffffffeffefeffffff547efc6f7ff6fffcf4767efeccfcfc677effdcfcfccf7cf5",
  "467cf63f39f1affefa3f3bf3dffbf10f38f04f7cf50f39f2ffffffafbffa0f38f08ff8f88f38f00f3ff0af",
  "bafa0f78f15f7efcffffff0ff8f03f3afa4f7cf4ffffffffb8fc8f38f5g150/"]

/-- Packed bitset 2 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask2 : Nat := sunMask% [
  "3b3ff1abfff9233af3f1fef02138f0013cf1ffffff333bf30938f0457df5f3f8f09138f48db8f8abbffa81",
  "79f1ffffff233fff01f8f0f7bbfb0139f027faf2b9b8fc8939f50338f23f39f1fffcfcafbaffcffaf01f3a",
  "f20f79ff0ff9f22f3bf20f3cf01f7ff11ff9f58fb8f9afbaffafbafa0f78f1ffffff2f3ff60ffcf03f3afa",
  "4f38f02f3ef2bfbafecff8f58f3cf33339f5aafcff2f3af7f1fbf4a038f42038f53139f7ffffffa8b8fca0",
  "3cf522faf6a23cf4667cf4affafe2078f5767eff333ff7ffffff323afe71f9f52f3af6fcfcfcacfcf5ffff",
  "fffffdffcefcfceefeffeefefeddfdffccfcfdccfdfeeefefecffcfcccfcfccffcfdccfcfeccfcfceffeff",
  "ccfcffdcfefceefffeccfcfcffffffccfcfceffefefffffffdfdfdeffcfe333ff1fafff823faf3e0faf071",
  "38f0223aff21b9f3223af22838f02038f0ffffffa038f0263af3abbefa2478f1767ffc323ff622f8f0323a",
  "fa2078f4233af2b8bafcaa3aff2638f2773ff3cbfff8623ef3c0fef1553df1403cf1ffffff62bef2483cf0",
  "547cf4fafef8c03cf0447cf4efbefa407df5547ffc623ff65ffdf972fefac83cf0633ff2dafcfcc83cf5ea",
  "bcfbg12/327ff3d0faf198f8f9f47cf5117ff3f27af3dc7cfd1078f132faf39079f1f57cf5fffafb107cf5",
  "54fefd3b7fff98f8f9727afb1478f1337bf3ffffffbf7bf713f9f3bfb9ffffffff2bbaf3f8fef200b8fac0",
  "b9f300b9f222baf22abaf200b8f302f8f28ff8f20fb8f2effefeffffff54feff2ffff610f8f232bafa22ba",
  "f22bbaf2b9b8ff88b8f706b8f23f7bf7affff82f7af3effbf02f78f02ff8f12f79f22f7af2ffffff2ffff1",
  "ffffffef7cf42f7af3bffbfbffffff7f7efcffffff2ff8f0ff7ffb2f78f22f7af2bff9fcaf78fd2ff8f2ff",
  "fdffdefcfc767ef7f4fef4ffffff577df5767ff7767ef65cfff65c7cf476fcfcd47cf4547cf4fffefe557f",
  "f5547efc767ff654fcf4777efe547cf47ffef6dffefcffffff76fff6337ffbaafff8233fffe0fff8243ffc",
  "f03fff203ffaf2fffaf93ff8203ff832fff8aa3ffa3f3ff9ffffff647ffd747ffe263ffe64fffc323ffa28",
  "3ffcf33fffffffffaa3ffd2a3ffbg145/77ff5fbfff8fffffff0faf2f23af2f03afff83bf3f2faf2f83af0",
  "f03af0fafaf0f47ef4f63af2fffffff27af1ff7efef23ffef1fff1f23afaf83af1fffffff9bbfdffbaf5f6",
  "7ef6ff3dfffafcfffa3bfff8fafffffffff878fff839fffa3afffa78fff838fffaf9fffe7cfffe38ffffff",
  "fff879fffc7efffabffffdf9fffffffff8b8ffff7efff8b8fff838fffa38ff333fffcffdfcffffffe2fff2",
  "00bdf2883df1c8bdfaee7ff60f3df2913ff12afdf0cf7df4ff3df0abbffaffffff547ffd623ff6ffffff32",
  "3ffa203df0ffffff9cbdfc883df5833df2bbb9f98afcfcaabafbccfaf888b8f8cab8fb8fb9faafbbfb88b8",
  "f88cf8facaf8fc88b8f8ffffffabbbfa88f8fbdcfffcaabffeccfffcbfbafa8ff8f8abfafa9fb8fcccfcfd",
  "ffffff3ffdff8afdfc22fff7c0fff400fdf400fdf500fdfe22fffffffdf4f0fdf412fdf4a2fff484fdf5ff",
  "ffff00fdf554fffc22fffff4fdf432fffe01fdffffffff98fdfc88fdf50ffffffffdf5affdf873bff3e1fa",
  "f025bfff65fcf521bdf223faf269b8f023baf2f3f8f8a3bff035b8f0abbafe21fcff75fefcffffff29f8f9",
  "33bafb21baf023baf2bbb8fcffffff23baf23b7dff8afcfe2a3af7eafbf608f8f40af8f51839ffafbafe2f",
  "38f40839f40af8f4a8f8f40c3cfcfbfafe4f7cf7dc7efc3a3ff6ffffff3a3afe4c7cf4fb3af698b8ffffff",
  "fffa78f6373bf1dffdf9263ffff4faf20438f00438f127fbfa263af31e38f00f38f006f8f2ffffff44fcfd",
  "ffffff4478f1547ffc263fff04f8f2363afa4438f0g12/8c3fff9739f33339f9aafff8223bffe0fbf221f9",
  "f02039f1ffffff223bff283df03139f122f9f0a039f02439f0abfbfaf07bf1747ffca2fff631f9f1323bff",
  "6039f0273bfab8b9fce8b9f53f3ff3b739f9aafdf8ffffffd9fbf99139f9803bffc47dfeb33bfb8839fc88",
  "b9f882fdf884bbf89fb9f9fbbbfa90f9f9dcfffea23ffe80f9f8ff7ffe88bbf8a33bfa98b9fcfffffff239",
  "fabbbbfb8afcf8aabafbc8fff8ffffff9bbff9c8b9fafbbbfb9fb8f998b8f88afaf888b8f8cefffcabfefa",
  "88f8fbffffffbabffeaafafabafaff88b8ffafbafab8b8ffe8b8fd8fbfff7339fdffffff633affc1fbf0c9",
  "b8f8413cf1c9b9fa633af249f8f04939f043fff0c178f04f38f0fbbafa4978f1557efe633ff641f8f0fbba",
  "ffc13cf0fffffff9bffcc9b8ff4339f23379f1fbfffb333bf3d1fbf195f9f1777ff7d57dff333bffff39f1",
  "3979f11bf9f99139f11539f1ffffff1f79f3ffffff333ff711f9f1333bfb3139f1333bf3ffffff9f39f59f",
  "b9fb33b9f38afcf822faf3c0faf000b8f000b8f100b9ff23baf288b8f80fb8f013f9f18fbcf004b8f0abba",
  "fe00f8f154feff26bff6fcfcfcffffff00b8f02fbaf398f8fc88b8fd02b8ff3f3bf5bffefb3ffafbdffaf0",
  "1f7af0ff3ef11f7bf33f3af29fbaf81f3ef29ffaf09fbaf11f7af0bfbbfa1f7af15f7efc3f3ff61ffaf8ff",
  "ffff1f3af1bf3af2dffefc9f3af7ff3bf2fffdfdcefffceeffffc4fef4ffffff4f7cf5447df6667efefc7c",
  "f4447cf44efcf4c47cf4ffffffeffefeffffff547efc6f7ff6fffcf4767efeccfcfc6ffeffdcfcfccf7cf5",
  "46fcf63f39f1affefa3f3bf3dffff10f38f14f7cf50f3bf6ffffffafbffa8f38f08ff8f88f38f00f3ff0af",
  "bafa0f78f15f7efcffffff0ff8f23fbffa5f7cf4fffffffff8fc8f78f5g150/"]

/-- Packed bitset 3 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask3 : Nat := sunMask% [
  "g144/bffbfbfffcffffffffdfffff9ffffbbfffff5ffdf67ffff7g11/31ff9ff9ffffbbffeffbffafabffb",
  "g17/dfe3ffffadffffeffffffbffafefffffffffcfbf3fffffag29/5g17/4g11/afffff6g17/efffffbg17",
  "/dg11/cfffffcg16/cefffdffffffeeffffdffdffecfffddffdfeeefefffffffffcfcfecffcfdcefcfeccf",
  "cfcffffffeefeffddfefceefffeecfdfcffffffccfcfceffefffffffffdfffffffcfebbfffbfbfffbbbfff",
  "bebfffefbf9f9abffffbdf9fbbbg11/9fcf8ffffffedfcfeaffafbffffffeffcfffffffcbffffefffdffbf",
  "fffbedfcfefffefbb9faffeffffffff8fe77fff7cbffff73fff7cffff7dffdffe8g10/6afef6fffffff7fc",
  "f6fffefef8fcfefffffffffefee2fdff5cfffef2fff6ffffff76fffecffefe63fff7dffcfeddfffffafeg1",
  "4/33fff3fcfff59bf9f9f4fff51ffff3f2fef3fffffff8fcf1bffafb9ff9fff5fdf5fffeffb2fcff7efeff",
  "7bfffffdfdfdf6fffbg25/3fbf3bg11/7bfffff9fffffbfffff1ffff55ffff33g16/9fffff9fffff5g17/5",
  "5ffff3fffff75fffff7ffffbfffff3bffffb9ffffddfffff7ffff3ffbf7bffff93ffbf3fffff7bff9fd2ff",
  "ff12ff9f26ffef6g11/3ffffffeffffeaffff3bffbfbffffff7ffefeffffff7ffdf5ffffffeff8fa2ffef3",
  "fffffceg10/affffffdffcfffffff7fdfff6g12/77ffff77fff6g12/7ffcfeddfcffddfffefffefeffffff",
  "77fefe7ffff6f7fff677ffffddfffe7ffef7dffffeg11/63bfffbaafff93bffffe8fffcbffffdfeffff2cf",
  "ffefafffag12/bffff9aafffe3ffff9ffffffeeffff7cfffe2effff6cfffc3fffffecfffcfbg10/eefffff",
  "afffbg163/8fffffbfbfff8fffffcfbfffefefffffffff8fefffffefffcfefffefafffffffffafffffffef",
  "ffafffffdfffffefffffcg13/bfffffffffefeg11/efffffbfff8g17/cf9fffefefffffffffafeg11/dfff",
  "ef8g15/cfefffag17/df9fffffefff8f8g20/effdffffffffeaffffbbfdffa8ffffecfdffeeg11/1ffff2f",
  "fdffeffffffffdg14/7ffffff6g10/beffffacfdffffffffbdfdffecfffff7g11/afcfdbffbfbccfffd9bf",
  "ff9eaffff8ff9faaffffbfffffffffcfacff8fc8cf9g15/afaffdcffffaafffeeefffcbffffeffffffeffe",
  "ffbffefeccg160/affdfbffffffe9g10/65ffff25fdf223fff2fffffff3fef2fff8faebfffe35f8f2fffff",
  "fe7ffff75fefeffffffedfdffb7fffbadfafa23fef3fbf8fefffffff7fef6ffffff8bfdffbbfbffeafffe9",
  "bfffdaafffd9cfbffaffffefffffff9fdfd8ff9fcfff9fe8cfdfcffffffeffdffdffffcbafffeffffffbef",
  "fffccfdfcfbffff99f9fffffffffaf9febffbf3fffdfbg12/bffffbfffff33ffbfa2ffef3g11/2g27/aff5",
  "ffffe6fffff6ffdfe3ffffaeffafag12/effffffff9f333fbfbaafff933fbffeefffeffffff20fff9fffff",
  "f23g11/3fdf93ff9f9a8f9faffffffbbfbfaf6ffff74fffca2fffeffffff7ffffffcf9f827fffffbffffee",
  "fffffffffbffffffebg10/d9ffffdbffffeaffffccfffffbg11/affffcfffffecffffdg17/dcffffeaffff",
  "ecg10/ccffffefffffd8g11/affffbffffbaffff9fffffbedfffdffffffbffff9edfffffffffbfffffffdf",
  "cf8bffff9adfffaeffffcbffefeag11/bffffeeffffebfffffadfcfffffefbbdfeffeg11/7ffbffffffff7",
  "ffbffdffffddff9fb6ffff9cffdfe6ffffafffffffffdfa4ffff8fff9fb4ffdfcfffbfafff9ffdffffe6ff",
  "ffeg12/cffdf8g11/dcffffffffdfa3ffbf7fffffb3ffbf3dffff5fff9f9ffffffdffdff3g14/df91ff9f9",
  "bff9fb1ff9f1fffffffff9g14/7ffdffffffffbff9f97g11/dffffffff9fbf3fff3fffffbf3fff3fbfff7f",
  "ffffbf3fff7fffffff7fff7g11/3fffff3fffffbfffffffbfffffbfffff7fffff7fff7g17/bfffff3fbg16",
  "/7g17/dg17/5g29/dfffff7g17/dfffff7fffff7g23/dfffffdg18/efffdffffffccfff4ffffff6g11/66f",
  "efefffffff4fcf45ffdf4g12/effefeffffffd5fefd6ffffefffff4f6fffeccfcfceffffffcfcfdcffffff",
  "6fcf6bffbfbaffefb3ffbf3dffff7bff9ff6ffff70ffbg17/cf29ff9ffeffefe0ffff6bffbffffffff5ffe",
  "feffffff6ffdf63ffffadffcfefffffffffdfecg155/"]

/-- Packed bitset 4 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask4 : Nat := sunMask% [
  "g144/bffffbg24/bfffff7ffff7g24/bg11/bffefbbg23/3ffffbg12/bffeg11/eg69/bg23/eg35/efffff",
  "eg154/bffffbfffffbfffffbg24/bg32/bfbffffffeg11/bg11/bfffffeg11/bffbffeffffffffbfffffff",
  "7eg24/bg10/6bfeg38/eeffff7ffffffafff7ffffff7efffffffeff7ffffffffefffffffffafeg15/3fff3",
  "g13/7g11/3fffbg17/bfffffff7fff7g31/7fffbg30/bg11/7bg17/3ffff77ffff33g22/bfffff7g17/77g",
  "10/7g11/bfffff3fffffbg12/7ffff3ffbf7fffffbbffff3g12/7ffff32ffff76ffeg20/eg10/3bffbffff",
  "ffff7ffeffffffff7ffff7ffffffeffafb7ffff7ffffffeg20/eg26/77ffff77g46/77feff7ffffff7ffff",
  "77g34/3ffffbeffffbffffffeg17/2eg27/bbefffffffffbffffffeeg10/2effff6effff7fffffeg24/eg1",
  "79/bg43/bg21/bg89/eg31/bg41/bfffffffffafbg167/efffffbfbg29/bg19/eg17/afbfffefffffaffff",
  "feg29/eg165/bg18/77ffff77fff7f3fffbg17/bfbffff7ffff3g30/b7fffbbffbfb33fff3g13/7g10/eg2",
  "3/bfffffbeffffag41/eg11/bbg10/beg11/bfffffffbfffffffffafbffbffbfffffffbg23/bbfffffbfff",
  "fbg60/bffffbeffbfbg12/eg11/33fbfbefffff33fbffeg11/bbfffbffffff23g22/abg10/bbfffbf6ffff",
  "77ffffe6g10/7ffffffffbff77fffffbffffeeg16/eg29/eefffffbg16/efffffeeg28/eaffffeg11/eg12",
  "/eg22/effffbfffffbg12/bffffbg11/bg18/eg11/bg17/bfffffefffffbfffffeg10/bffffffeg14/bg31",
  "/bffffffeffffbg12/effffbg15/bfbg30/effffbg12/eg11/7ffff7fffffb3g29/3g22/bg36/7g11/bfff",
  "fb7g28/7fffffbg19/3fff7fffffff7g21/7g13/bfffffbfffff7fffff7fff7g17/bfffff3fbg16/7g35/7",
  "g35/7g23/7fffff7g59/eg23/6ffeg19/7g15/eg25/7ffffffeffeg11/eg11/effbffbfbfffffbfffff3g1",
  "2/7ffff73g40/7bffbffffffff7g11/7ffff73ffffbg174/"]

/-- Packed bitset 5 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask5 : Nat := sunMask% [
  "g144/bffbfbfffdffffffffdfffffdg14/df6g17/7fff9ffffffffbffffffffafabffbg20/3ffffag12/bf",
  "fafefffffffffcfbfbfffffbg29/5g17/6g17/eg41/dg11/cg22/dffffdfffffffeffffdffdg11/dfeg13/",
  "dfdffdffdfdffffffdefffcfffffffeffffdffefcfffffffefffcfffffffdfdfffffeg17/cfffbfffbffff",
  "ffbbfffbfbfffffffff9fbfffffdfdg15/dfcfcg12/bffefbg17/cfffffffffdffbffffffffdfffffeffbb",
  "g13/cffffffffdfffff7ffff7dfffffdffdfffdg25/df7g27/dg20/7g11/7ffff7dffdg45/5g23/dfdffff",
  "fafffffffffdfdfffffefff7fdg17/dg38/bg12/bfffffbg11/3fffff7g52/7g23/bfffff3fffffbg12/7f",
  "ffffffbf7fffffbfffbf3g17/9fff9f2g35/bg27/df5fffffffff9fffffef7fffffcg11/ag17/7fdfff6g3",
  "6/7ffcfeffffffdffffffffefeffffff7ffffeg11/6fffffffdffff7ffef7dffffeg12/3ffffbfffff97ff",
  "ffffdfffdfffffdfffffffefffeg23/9g11/9g12/7ffffeg12/3ffffffdg23/efffbg163/9fffffbfbfff9",
  "fffffffbg35/bg39/dg13/bg33/eg19/9g35/bg39/df9fffffffff8f9g165/afcffbffffbfefffddbfff9f",
  "afffffff9fag15/cfedff8fcg19/afbffdg16/cbffffefffffffffeg183/dg10/75fffffdg17/7fff7fffd",
  "fffffffffdfdfffffffff7g19/dg14/77fff7fffdfffffffff7fff7g144/bffbf7fffdfbg12/bffffbffff",
  "fbfffbfbg45/bff7g11/7fffff7ffffffffbg23/9f777fffffafff97bfbfffeg10/76g23/7fffdfff9f9g1",
  "2/bbfffbf6ffff7g24/dfdfff7fffffbg35/dg11/eg23/eg16/dg17/dg48/eg21/bfdfffdg11/9fdg19/ef",
  "efffff9g11/cbffefeg23/ebfffffbdfdfffffffbbdfeg17/bg11/bffdffffddff9fbfffff9fffffeg18/d",
  "ffff8ffffffdffffcfffbfafff9fffffffeg21/dg13/dg11/ag450/dcfffcg31/4fcf4fffdf5g17/efffff",
  "fdg16/4g19/cfcfdfffffff6fef6fffbg13/7fffff7g15/bg23/dg17/bg23/df7fffffffffdg11/dg158/"]

/-- Packed bitset 6 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask6 : Nat := sunMask% [
  "g144/bffffbg24/bfffff7g35/bfffffbffefbbg23/3ffffbg12/bffeg11/efffffffffbg29/7g125/eg65",
  "/efefffffefffefffffeg13/efffffeg17/efffffffbffffffbffffbg54/bffbfbg30/bg14/efbbffbg14/",
  "77fff7fbg77/3g11/7g10/7g11/77g35/3fff3fefffffbfffbf7fff7g29/bg15/efffffeg21/efffbg29/7",
  "bg12/bfffffbg11/3ffff77g52/7g23/bfffff3fffffbg12/7ffff3ffbf7bffffb3ffbf3g12/7ffff33g35",
  "/bffffbg29/7fffffffffafb7ffef7g35/7g72/7g16/7g12/7ffef7g18/3ffffbbffffbg24/3eg27/bg11/",
  "bg18/7efffffeffff7ffffffeg23/eg167/bfffffbfffffbg43/bg53/bg33/ag55/bg41/bfffffffffafbg",
  "165/afeffbffbfffeg16/bg48/afbg20/bg14/effbg191/77g88/77fff7g13/7fff7ffffffbbffffbbfbff",
  "fbg10/bfffffbeg70/befffffefffffbffffbbfbfffffffffeffffbffbf7g18/bffffbfffff3bg50/bff7f",
  "ffff7g11/7ffffffffbfbg24/77fffffaffff33fbfffeg11/eg33/bg12/bbfbfbf6ffff7ffffff6g17/eff",
  "fff7fffffbg23/bg11/bfffffbfffffafffffeg59/eg17/eg11/ag16/bffffbbffffbg23/bg29/bg12/bff",
  "eg26/bfffffbg10/bbg17/7g28/b7ffffbg29/bg15/bfbg12/7g22/bg36/3g16/bg35/bg54/7g330/eg45/",
  "7g15/eg14/7g10/7fffffffefefffffffffefefffffffffefef7bffbffbffefffffff7g12/7ffff73g35/b",
  "fffffbffbffffffff7ffeg13/73g179/"]

/-- Packed bitset 7 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask7 : Nat := sunMask% [
  "g149/bfffcg19/bfffffffffdf7g21/dg17/efag29/ag15/efefffffffffcfffffffffbg29/5g17/6g35/e",
  "g35/cfffffcg155/bfffbfbfffffbfffbfffffffbfbf9fbfffffdfdg17/efefffffffdffffbffafbffffff",
  "effdfffffffcfffffffffdffbffffbfffffffffeffb9ffffeffffffffdfffffff7efffff7ffff7cfffffdf",
  "fdg29/ef6fffefffcg15/efefdff5g17/7efffeffffff6ffff7dffcfedffffffefeg14/3ffff3g13/5fffd",
  "fffff3g17/7bffffbfffffff5fdf5ffffffbffdg15/dfdfff7fffbg30/bg12/bg11/bfffff3fffff7g22/b",
  "g11/7g17/7g12/7g16/3fffffbbg11/7ffff3ffbf7fffffbfffff7ffffffbffdfd6ffff9fffdf3g17/7g12",
  "/affff3g12/7ffefeffffff7ffdg14/2ffef3g17/eg144/bffffbeffff9bg11/bg35/bffff9fefffffffff",
  "bffffffeefffffdfffeg12/bg30/eg175/bfffbfffffefbg15/efefffffefffefffffefag33/eg19/bffff",
  "fffffefeg11/eg29/9g33/ef8g15/dg35/8f8g20/eg23/e9fffffcfdg23/dg11/dg33/eg17/dfdfffcg17/",
  "afefdbffffbffffff9bfff9ebg25/efffffefcfcg17/afbffdcg11/efffffffffeffffffeffeffffffffcc",
  "g165/bg18/75fffff5fff3g13/7fff7fffdfffbffff3df9f3g13/7g11/dfdffb7fffbffffff33fff3fff9f",
  "ffffffff7g148/bffbfffffdfbg12/bg10/bfffbfbg102/bffbfbeffff9fffbffeg11/eg47/bffffag11/c",
  "g24/eg11/eg17/ebg17/bg29/effffcffffffdffffdg17/ddg10/eeg16/efffffdeg11/ag21/beg16/dfdg",
  "21/eg12/effffcbffffeg18/efffffbg16/bfdffffeg14/bg11/bffffffffdff9fbfffff9g23/ecffff8ff",
  "ffffcffdfcfffbfafff9fffffffeg35/deg299/7g71/7g17/dg11/7g29/dg22/dffffffcg38/ef6fffdf4g",
  "12/effffeg11/dg17/eg15/cfdfffffffffefebffbfbfffffb3ffbf3dg11/7ffffffffbg20/9ffdg13/7g1",
  "2/5g11/7ffdff7ffffbg15/dffdg155/"]

/-- Packed bitset 8 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask8 : Nat := sunMask% [
  "ffffffefffffeffeg10/7dg20/dffcfffffdfffffcg14/efffffdffdg14/effcg11/dfffffefffffefffff",
  "fffef7effbfb9fffffdffffffffdfffffdf7g12/dffffffffdf7dg11/9g10/bffffffbffbffbg14/bg25/b",
  "bffffffffbf3fffffb9fffbfdffeg11/bb3g10/139ffffffffedfcfff5fcffeffafff3ffffeffcffbffbff",
  "effefffffeg21/1f9fffffefffdg19/dfffffcffeefeffefffffdffdg27/dfdffcffdfffeffffceg13/eff",
  "dffeffffffffedg11/dfdffeg17/effeffff3fffffffffaffeg10/7g12/dg10/7ffffffeg14/efbeffafbf",
  "ffeffeg14/bffcffbfffffff7dffafbeffffbfffffffffaffeg20/dfffffdf7dfff5g17/dfffff5fdg14/d",
  "ffdfffffffffdfdg27/dfdfff7fffffffdg45/5fffff17g10/dfffffffdfffffafffffffffdg11/9fcg15/",
  "9f8ffff7ffff57dg21/3fbffbfbfffffffffebbg16/1g23/dffffeg11/efbfffeg24/1g11/3bfffbfbffff",
  "fbfffffffffb7bffffffbg11/bg23/9g65/dg11/9fffffefffff9g17/dffdffffffffeg32/dffffffffeff",
  "fffcfffdffffdffcffffffffdg18/dfeffff7ffffdfffffffeffdg18/3g35/abg16/dg18/bg28/5ffffff7",
  "ffff9bg22/bbg172/bbbfffbfffffeg11/efefffffefffffafffefffffebag17/eg16/bg16/bbbffffffff",
  "fefeffff7dfffafdfffeg25/9g23/9g10/bbfffffffffbg29/9b9fffffffff8b9g15/bffffeg11/effffff",
  "bbffffafffffabg35/bfffebbg29/bfffffbg11/bfffffffffebg155/eg10/dfffffdffdfff4fffffffdg1",
  "5/5fdfffffffff6ffffdcfdfffffffffdfdg15/5fdfffffffff5g31/dg27/5fffffdg11/dfdfff7fffffff",
  "dfff7g17/dg17/dfdfffffffff5fffff7fffffffdg17/dff8afdffaabbg15/afffffc3bffffffffef7ffff",
  "fffffdff9fffcffffccbdg11/dffdg17/bf3ffffd7dfffffffff9b9g10/7bffbf3bfffffdffbfbg12/bg11",
  "/bg10/7dg35/bg17/9ffff7fffff3bg22/7g10/effffffbbg11/9fff6g17/cfdfff5fffffff9fff4g13/bf",
  "ffdg17/5f9ffff3ffff5bdfff7fffffebbg16/bdffaefdg21/cg16/ccfffffdfdfffffdfffcffffdfbdfff",
  "fbfffbfffffdg11/edfdg14/afbg16/ebg15/aabaffdg12/bfffffbbfffffffffdg11/effaffffffffeeff",
  "ffafffffa9f8g14/ebfaffbffffff9f9ffbfbffff8fag15/339ffffffffefbbffdfffffdbb9fff5fffffdg",
  "13/dffffffffcffffff5ffffdffffffbfbffd9f9g15/bfbfffffffff13dg10/bg10/3g316/dg23/dg35/dg",
  "71/eeffffcg30/cfcfff5fdffcffeg14/eg11/dg32/efffcfcfffffffff6ffffffb9g22/3g11/3bg34/bff",
  "fffbbfffff9g17/9ffffbffffffdg11/9g158/"]

/-- Packed bitset 9 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask9 : Nat := sunMask% [
  "g144/bffbfffffdffffffffdfffffdg14/dffffffffdg32/bffbffbg41/bg21/bg17/bg11/5g11/dfffff7",
  "g59/1g11/dg40/dg30/dfdffdffdffffffffdeg13/effdffeg21/dfdg23/eg14/bg26/dg17/eg17/effbff",
  "ffffffeg17/cffbffffffffdg23/eg20/dg12/dg17/dfffffffdg29/dg29/dg11/dg45/5fffff5g19/dfff",
  "ffafffffffffdg13/cg17/cfffffffff7fdg21/bfbffbg119/bg26/bg35/9g65/dg11/9g74/dg14/cfffff",
  "fffdffeg29/efffffffffdg10/dg54/eg77/dg197/bfbfffbfffffeg11/efffffffefffffafffffffffefa",
  "g51/bfbfffffffffefeg11/dg29/9g23/9g11/bg39/9f9fffffffff8f9g333/dfffffffdg15/dfdg15/dfd",
  "g29/dfffffffffdg59/5fffffdg11/dfffff7fffffffdg41/dfffffffff5fffff7fffffffdg158/bffbfff",
  "ffdg17/bg11/bg47/bg29/bg33/efffffffbg15/6g17/cfffff7fffffffbg17/bg33/5fffff7fffffffbg2",
  "1/eg23/cg17/cfffffdg34/dg29/bg18/eg22/dg29/dg14/eg14/bg26/effbffffffdfdfffffffffdfeg15",
  "/bfbg11/bffdfffffdffffffdfffffdg22/dg11/dffffffbfbfffbf9g27/bg478/dg30/cfffff5ffffdffe",
  "g26/dg36/cfcfffffffffeg43/bg41/bfffff9g17/dg11/dg11/dg158/"]

/-- Packed bitset 10 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask10 : Nat := sunMask% [
  "g26/7g51/eg23/effeg32/ef7eg83/bffbg53/bfbg10/bg18/7g88/bg184/bg13/7g23/7ffffffeg17/eff",
  "afbfffeg20/effbg11/afbeg14/effeg184/7g24/ag21/bg19/effff7fffff7g22/bfbg16/bg45/eg11/eg",
  "43/bfffbfbg15/bfbg42/bg77/bfffffeg130/7g70/ebg100/bbg178/bfffffeg11/eg13/afffefffffefa",
  "g51/bg55/bg75/bbbfffffffffag34/eg12/affffffbg40/bbg35/bg202/eg35/efffffeg370/bfbg24/bg",
  "10/7g36/bg22/7ffffffbg22/7g154/eg40/eeg17/eg34/eg54/bbbg22/bg21/effaffffffffeeffffafff",
  "ffabg16/effeffbffffffbfbffffbffffag30/bbg44/eg18/bfbfffbfbg27/bbg477/eg30/eg10/effeg14",
  "/eg60/eg91/bg200/"]

/-- Packed bitset 11 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask11 : Nat := sunMask% [
  "ffffffefffff7g10/efffdfd4ffdg14/6ffffffffdfdfffffcfffefceffefceffffefffdfdg12/effcg23/",
  "cfccfffff5ffcfebff9fbfffdffffffffdffffb9ffffbdff9fffffdf7ffffff1ffff7g17/bbffffffffbfb",
  "bffbfbg18/3ffffbg12/bffbffffffff9ffdfbfbfffdfbg23/2g17/cfffcf6fffffffffefffffcfefffcff",
  "fffefffffffeg17/7fffeg13/cfffcfdg155/3fff1feffff3bfbf3fbfff3fffbf9f2fffff7fdf7ffffff2f",
  "fff6f7fef7g11/d36faf3abfffaaff9f5f6fffcffffffeefcffbffffbffffff23fef3bbfffdeeffff76fcf",
  "effffffcfffff7ffff7ceffffddfdfd4cfdfdg13/dfff4fffcf4fffefdfcfffc4efcfcfffffefefdf55dff",
  "fdg12/7efffeffffff6ffff7defcfdcffff5fefeg14/3g18/5fdfff1g10/dffffff5fdffbffafffffbfff5",
  "fcfffffeffb3fdff5dfefffffffffdfcfff7g34/bg12/bfffffaffffbbffffe2fffff6g17/6ffffag11/eg",
  "17/7eg11/6fffffeg10/3fffffbbfffffeffff36fffffffbfffffffbg11/8fffffdfff9fffff9fbg17/dg1",
  "1/dfffffbg27/cfffffffbfffffffffefbfffffcfffffdfffffafffdffdffffdfffff7fdfff5ffffff57fd",
  "fdf7fff7g25/dfffdddg15/5ddfffdfffffff5ffff77g10/7ffff7dg11/77ffffbbfffbeffff9bbfffff9f",
  "ff9bffffdfffffffag15/eg11/cfafffabffff9ffffffeefffdfcfffeg12/bffffbg18/eefffdbafffbg14",
  "9/dg13/afffffbfbfbfbfbfffafbfbfffffffefffffefefcfffafafefefcfefafafffffffffbfbg19/efff",
  "ag13/bfbfdfffffffffefefffdfffffcfffffffffeg11/bfbfffff9g23/9g11/8g15/dfefffffffffdg23/",
  "8f8g15/bffffeg11/eafffadffdfbc8fdf9f8fdfbffffffeffffffdfffdfffdfefffffcfffdfffbfffbfff",
  "fffdg18/efffag12/dcfdfcdcfffddffdffffffffcafefdbffffbfcfff899fff9eafbg14/acfffcfcfefef",
  "ffafcfffag15/afbfbdcfffcffffffeeffffbffffaffffffeffeg23/dfffefdfdfffffff8fff4f9fdfdf0f",
  "dfdfffdg13/4f4fdf4fffdf4fafffcf4fdfffffffffafffdf6fffefffffff4fdfff6fffeg13/efffefcfff",
  "dg17/b7bfffff9fffbbfffff75fdfff1fffbfffffffdfff7fffff7fffdfffbffff75fff7bffbfff7fffff5",
  "g11/dfdff3ffffbffffff33fff3fff9g158/bffbf5fffdf9bg10/3bffbfb7ff9f9fffbfbffffff3g38/bf7",
  "7ffffdffffff7fffff7g29/bff9fbbbfbfbeafff9fbfbffe8fffaffffffeefdg14/acfffffdfffdfffdfdf",
  "ffbf8ffffffbbfbfafefffdfefffefffffffdfdffbeg19/bfeeefffdg11/9eefffdfffffff9fff9bbffffc",
  "9g16/ccfffcfefffecffffcfcffffbg17/dcg10/ecfffffffffeffffffabfffbg13/afffag13/bfffbc9ff",
  "f9ffffffdffffdfag10/9ffffdfffffe8ffff8ffffffcefffcaffffeabfffbg12/eeffffbeg15/bb8ffffe",
  "ffffdfffffffbf9fdfffffffffbffd9fff9d9f9f9cdfff9fdg11/dfffffdfdfecffff8f9fbf8dffffcfbfb",
  "faebf9f9fffffeg31/dfffdcdffffdffdfbg149/3fefffbfffffffefff2fffffff6fffff6g11/efffeffff",
  "f6fffffbg11/6fffffefffff3g13/eg21/3feg11/effff7g23/dg23/dg11/dg11/7g17/7g11/7g29/dg14/",
  "dfffeg10/cdg29/cfffff4fcfffffcg14/eg11/d4g13/efff6g10/effffffcfcffffffff76feff3ff9f3ff",
  "fffb3ffbf3dffff39ffffb5ffdfffffbffffffffbg11/9g11/1ffff3g11/75g11/7ffdff3ffffbg15/9ffd",
  "g155/"]

/-- Packed bitset 12 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask12 : Nat := sunMask% [
  "ffffffefffff7g10/efffdfd4ffdg14/6ffffffffdfdfffffcfffefceffefceffffefffdfdg12/effcg23/",
  "cfccfffff5ffcfebff9fbfffdffffffffdffff39ffffbdff9fffffdf7ffffff1ffff7g17/bbffffffffbfb",
  "bffbf3g18/3ffffbg12/bffbffffffff9ffdfbfbfffdfbg23/2g17/cfffcf6fffffffffefffffcf6fffcff",
  "fffefffffff6g17/7fffeg13/cfffcfdg155/3fff1feffff3bfbf3fbfff3fffbf9f2fffff7fdf7ffffff2f",
  "fff6f7fef7g11/d36faf3abfffaaff9f5f6fffcffffffeefcffbffffbffffff23fef3bbfffdeeffff76fcf",
  "effffffcfffff7ffff7ceffffddfdfd4cfdfdg13/dfff4fffcf4fffefdfcfffc4efcf4fffffefefdf55dff",
  "fdg12/7efffeffffff6ffff7defcfdcffff5fefeg14/3g18/5fdfff1g10/dffffff5fdffbffafffffbfff5",
  "fcfffffeffb3fdff55fefffffffffdfcfff7g34/bg11/bbfffffaffffbbffffe2fffff6g17/6ffffag11/2",
  "g17/76g11/6fffffeg10/3fffffbbfffffeffff36fffffffbfffffffbg11/8fffffdfff9fffff9fbg17/dg",
  "11/dfffffbg27/cfffffffbfffffffffefbfffffcfffffdfffffafffdffdffffdfffff7fdfff5ffffff57f",
  "dfdf7fff7g25/dfffdddg15/5ddfffdfffffff5ffff77g10/7ffff7dg11/77ffffbbfffbeffff9bbfffff9",
  "fff9bffffdfffffffag15/eg11/cfafffabffff9ffffffeefffdfcfffeg12/bffffbg18/eefffdbafffbg1",
  "49/dg13/afffffbfbfbfbfbfffafbfbfffffffefffffefefcfffafafefefcfefafafffffffffbfbg19/eff",
  "fag13/bfbfdfffffffffefefffdfffffcfffffffffeg11/bfbfffff9g23/9g11/8g15/dfefffffffffdg23",
  "/8f8g15/bffffeg11/eafffadffdfbc8fdf9f8fdfbffffffeffffffdfffdfffdfefffffcfffdfffbfffbff",
  "ffffdg18/efffag12/dcfdfcdcfffddffdffffffffcafefdbffffbfcfff899fff9eafbg14/acfffcfcfefe",
  "fffafcfffag15/afbfbdcfffcffffffeeffffbffffaffffffeffeg23/dfffefdfdfffffff8fff4f9fdfdf0",
  "fdfdfffdg13/4f4fdf4fffdf4fafffcf4fdfffffffffafffdf6fffefffffff4fdfff6fffeg13/efffefcff",
  "fdg17/b7bfffff9fffbbfffff75fdfff1fff3ffffff7dfff7f7fff7fffdfffbffff75fff7bffbfff7ffff7",
  "5g11/dfdff37fffbffffff33fff3fff9g158/bffbf5fffdf93g10/3bffbfb7ff9f9fffbfbffffff3ffff7g",
  "33/bf77ffffdffffff7fffff7g29/bff9fbbbfbfbeafff9bbfbffe8fffaffffffeefdg14/acfffffdfffdf",
  "ffdfdfffbf8ffffffbbfbfafefffdfefffefffffffdfdffbeg19/bfeeefffdg11/9eefffdfffffff9fff9b",
  "bffffc9g16/ccfffcfefffecffffcfcffffbg17/dcg10/ecfffffffffeffffffabfffbg13/afffag12/bbf",
  "ffbc9fff9ffffffdffffdfag10/9ffffdfffffe8ffff8ffffffcefffcaffffeabfffbg12/eeffffbeg15/b",
  "b8ffffeffffdfffffffbf9fdfffffffffbffd9fff9d9f9f9cdfff9fdg11/dfffffdfdfecffff8f9fbf8dff",
  "ffcfbfbfaebf9f9fffffeg31/dfffdcdffffdffdfbg145/7fff3fefffbfffffffefff2fffffff6fffff6g1",
  "1/efffefffff6fffffbg11/6fffffef7fff3g13/eg21/3feg11/6ffff7g23/dg23/dg11/dg11/7g17/7g11",
  "/7g29/dg14/dfffeg10/cdg29/cfffff4fcfffffcg14/eg11/54g13/eff76g10/6ffffffcfcffffffff76f",
  "eff3ff9f3fffffb3ffbf3dffff39ffffb5ffdfffffbffffffffbg10/79g11/1ffff3g11/75g11/7ffdff3f",
  "fffbg15/9ffdg155/"]

/-- Packed bitset 13 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask13 : Nat := sunMask% [
  "ffffffefffff7g17/6g26/dg14/efffffeg23/eg26/dffcffffffffdfffffffbfffdg29/dg43/bg29/bg27",
  "/dfffbfffffbg47/6g35/eg35/cfffffdg159/bfeffffbbfffbfbfffffffffdfffffffffdg17/eg14/befa",
  "fbaffffaeffdg14/eefdffbffffbffffffbfffffbfffffeefffffffdg14/7g11/dffdg29/df7fffffffdg1",
  "9/dff5g29/7ffff7dffdffdg23/3g18/5fffff1g17/5fdg15/7g10/bbffff7g12/dfdfff7g34/bg12/bfff",
  "ffag10/e2fffff6g17/effffag11/eg17/7eg11/6fffffeg10/3fffffbffffffefffff6fffffffbfffffff",
  "bg11/dg15/dfbg35/bg27/dg19/bfffffcg11/affffffdg10/7fdfff7g13/7fff7g25/dg22/ddg11/7ffff",
  "77g16/dg324/ag11/bfffffafbfbg13/efefefffefefefefffefag33/efffag15/bfdg21/cg29/9g51/dg1",
  "1/dg23/cf9g20/eg11/ebg10/e8fff9f8fdfbg17/dfffdg11/dg14/dg18/efffag12/dcfdfcdeg163/dfff",
  "ffffffbfffffffdfff5fffffffdg15/7fdfffffdfffbfffff5fdfffffffffbfffff7g11/5fdfff7g23/dg2",
  "1/b7bfffffbg10/75fffff1fffbg17/7fffdfffbffff75fff7g13/7g11/dfdff3ffffbffffff33fff3fff9",
  "g158/bffbf7fffdf9bg22/9fffbfbg53/dg45/9fbg150/eefffdfffffffbg35/efffecffffcfdffffbg17/",
  "dcg10/eefffffffffeffffffbffffbg13/afffag17/bedfffdg11/dg23/eg12/effffcbffffeag17/effff",
  "fbg16/bbdffffeg14/bg11/bfffffffddffdfffffff9g21/dfecffff8fffbffdffffcfffbfaeff9fffffff",
  "eg35/dcg10/bg149/3fefffbfffffffefff7fffffff6fffff6g21/6g17/6fffffeg19/eg21/3feg11/efff",
  "f7g59/dg29/7g11/7g29/dg155/7ffbf3fffffb7ffbf3dffff7ffffff7g29/dg16/7g12/5g11/7ffdff7ff",
  "ffbg15/9ffdg155/"]

/-- Packed bitset 14 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask14 : Nat := sunMask% [
  "g69/effffffffeg23/effeg26/effffffffeg73/bfffffffffbfbbg66/bg41/eg77/eg172/bbfff7fbg17/",
  "7fff7g11/7g19/7fff3abfffbag17/efffffbffffbffffffa7fef3ffffffeefffffefeg19/7g35/7g71/7g",
  "55/3g35/7g10/bbg77/eg11/6g28/eg42/7g29/effffb6g43/bfbg35/bg45/efbg59/7g83/7g325/ag11/b",
  "fffffafffbfffffffeg13/afbfefefffffbfbg35/bg39/efffffffffeg19/bg87/eg34/ebg11/afffbfag4",
  "1/bg47/eg179/eg11/6g21/7g11/7fefffff7g29/7g29/eg41/7fffff7g15/7g19/7fff7g43/7fff7g173/",
  "bbg22/bfffbfbg45/bg207/eg40/eeg52/eg17/affffbg13/efffbg13/bfffbebg17/bg22/effffbg12/af",
  "ffffabg16/efffffbg18/effffeg26/bg19/bg24/effffbfffbfbfffffffffbfbfffbg44/eg10/bg155/bg",
  "53/bg11/7g47/3g180/eg30/eg28/eg60/6feg17/bf7g59/7g210/"]

/-- Packed bitset 15 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask15 : Nat := sunMask% [
  "g144/bffbfbfffdffffffffdfffffdg14/df7g39/bfbbffbg20/3ffffbg15/bg11/dfbfbfffffbg41/cfff",
  "cf6fffffffffefffffffefffcg35/eg13/cfffcg157/bfffbffffffbbfffffbfffffffff9fffffffffdg13",
  "/efffeg17/efbaffffaeffdfffffffcffffffeffdffbffffbffffffaffefffbffffeffffffffcffffffffd",
  "fffff7ffff7dfffffdffdfffdfffdg13/dfff5fffdf5fffffdg21/dff5ffffdg12/7g11/7ffff7dffdfddg",
  "42/5fffff5g17/dfdfffffafffffffff5fdfffffffff3fdfffffeg11/dg38/bg12/bfffffag11/2g23/eff",
  "ffeg11/eg17/7g12/6g16/3ffffffbfffffefffff6fffffffbg19/cg15/9fbg35/bg27/dg17/efbfffffcg",
  "11/affffffdg10/7fdfff7g48/dg35/7g11/7ffff7dg324/afffffbfbfbfbfffffefbfbfffffffefffffff",
  "efefffafafffffffefafag35/ag13/bfbfdfffffffffefefffffffffdfffffffffeg19/9g35/bg51/8f9g2",
  "0/eg11/eafffefffffffafffbfeg27/eg47/ag19/eg173/cfff4fbfdfdfcfffdfffdg13/4fcfdfcfffdf6f",
  "ffffffcfdfffffffffbfffffffffefffffffefdg27/eg29/dg11/5fffffdg11/dfff7fffff7fffdfffffff",
  "f75fff7fffffff7g19/dff7g11/77fff7fffdg158/bffbf7fffdfbbg14/bfbfffffbfffbfbffffff7g38/b",
  "ff7g11/7fffff7g32/9g151/beefffdfffffffdfffdbffffffdg16/ccfffcfefffefffffcg24/dg11/eg17",
  "/affffbg13/efffag17/bcdfffdg11/dg12/dffffdfffffecffff8ffffffeffffcaffffeag17/efffffbg1",
  "6/bfdffffeg12/bfbg11/bffd9ffffdbf9fbfdfff9fdg21/ecffff8ffffffdffffcfffbfafbf9fffffffeg",
  "31/dfffdcdfffffffffbg288/7g47/dg41/7g11/7g29/dg29/cdg29/cfffff4fcfffffdg14/eg11/dg48/6",
  "fefffffbg11/bf7fffff7g53/7g27/dg23/9g158/"]

/-- Packed bitset 16 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask16 : Nat := sunMask% [
  "ffffffefffff7g17/7g47/eg59/7fffffbffbfbg75/bfbbffbfbg18/3ffffbg12/bg24/bg23/3g59/eg35/",
  "eg165/3ffffff3ffff7g23/7g30/bffffbaffffbag23/bffffbffffff3ffff3bfffffefffff7ffeg158/3g",
  "24/3g35/7g10/bbffff7g18/7g34/bg18/eg11/6g58/7g12/7fffffeg16/bffffffeffff36fffffffbg37/",
  "bg35/bg35/bg11/bg17/bg37/7fff7g61/7ffff77g28/7g312/ag11/bfffffafffbg21/afbfefefffffbfb",
  "g31/efffbg39/eg21/bfffffffbg87/eg22/eg11/ebg11/bfffbfafffbg67/eg209/7g41/7g17/7g11/7ff",
  "fff7g45/b7bfffffbg10/77fffffbfffbg30/77fff7fffbfffffffff7g16/3ffffbffffff33fff3g162/bf",
  "fbf7fffffbbg22/bfffbfbg252/eeg11/bg40/eg11/bg18/eg28/bffffbg13/afffbg17/bebg40/ag17/bf",
  "ffffabfffbg18/beg15/bbeffffeg14/bg11/bg19/bg29/bfffbg11/bfbfffbfbg53/bg151/efffbffffff",
  "feg11/6fffff6g27/bg11/7g11/bg35/3feg11/effff7g71/7g29/7g188/bf3fffffb7ffbf3g59/3g24/7f",
  "ffff7ffffbg174/"]

/-- Packed bitset 17 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask17 : Nat := sunMask% [
  "g144/bb33f37ef7f6aabafa2a72ff7f7ff73a32f32a7fff6a3ffbea32ffffffff7b3ff32a32fabfbbffaab",
  "afaaebbfb2af2f2aa32f2ff3ff62a36f2aabbff2a32f22f3af2aebffafffffffbb3f3fb33fffa33f2fa73f",
  "2fa3bf2fffffffabffffefffefa33f2fffffffa3ff2fa33f2ff73fffab3f6fb33f3faf3f3fb33f3fffffff",
  "f33f2fa33f3ff33f6fa3ff2fefffeg12/327ff72272f322f2f32bfbf3bffffb237fffffffff2b72f3fffff",
  "f6a7ff32272f3ffffffaaf2f3227aff22f2f322f2f3f2fff73373f32372f7227af32f7ff32f7ffbffffffb",
  "fbbfbafbafaaffffaaffafaafbafabfbaffafbfffaffffaefbafaffffffefbfffffffffbfbbffffffffafb",
  "ffbaffafaafbafaffffffafbaffafbafeffbafaafbafaafbffaffffff3333f3abbafa22f3f2ffffffbb3bf",
  "3babafba23fff22fffb2232f2ffffff6a3ff22236f2fffffff2b6f22232f322f6f26236f2ff3fffffffffa",
  "abafe22f2f22f3af2273ffaffffffbbfbfbffffff2272f326faf2aafafa3276f32f7fff227ffaa673f2fff",
  "fff63fffaf272f63773ffeff6f76f76f7ffffff2f72f2f27ff62276f26676ff3373f32b7af2267ff6fffff",
  "f3f37g14/bbffffff3bffb333ff333fff333fff3733ffffffff733fff37f3ff3733ffffffff3333ff33f3f",
  "ffffffff77fff7733ff3333ff33f3ff3b3fff373fffffffff7773f72276fa3373f3f6f2f22e7afe7272ff2",
  "27fff667ffe2af2faffffff627ff22272f23773ffb2f3f7a276f322f2f2aafafaf37ff7f676f2627af2fe7",
  "6f62a7af3aefffbffffffffbbfbf232f22f72f2f676f62abaf232b6f3223fff223ffa2232f2ffffff623ff",
  "22232f2b733ffa2baf22232fb22f2f23232f2f23fff223ff2aabafaabbafa2e3af2263g11/7bf3f37afaff",
  "fffffafafaff7ef6f2fff3f27ffff27ffaf272f2fffffff37ff3f272f2f773fffffffff272f3f2f2f2f272",
  "fff27ff6f272f6f27ff2f272f2fb7bf3f67ff2ffffff7f77f76676ff6776f66676ffffffff7676f7f6ffff",
  "66ffff6f7ef6ffffff667ff6e6f6f67777ffe6f6f6e67ff766f6fffffffff67ffe7777f766ffff6676fe7f",
  "7fff667ff6ffffff3333f3f333f3223fff3372f22a3af2f23af3223fff227ffe2232ffffffff6a3ff22232",
  "f63733ffa2b2f2ffffff2ff2f22372f2ffffffe23ff22232f2263ff22f3af2263ff2ffffff33b3ffffffff",
  "a2bfff22f3g14/2ffffff2bfff22b3ffffffffeabfff22f7ffffbbffa2b3ff33bbff22f3fffffffff2bfff",
  "33b3ff33b3ff22f3ffaabbff26bfffffffffb333f72233f6ff32f62276f62a3bf63232f7623fff22fffe22",
  "f2f6ffffff633ff62272f63f33ffe6f6f6ffffff22f2f72e32f6f33ff62f32f62232ff6676f6bb3bf7263f",
  "f6ffffffb333f3f232f2b232f2f672f2fe7ef6b236f3a33fffb33fffa232f2ffffffef3ff2a633f2bf7fff",
  "afbffaa233ffffffffa232f2f33ff6bafafeffffffa272ffae3ff2e67ff6g156/2332f2ffffff227af2fff",
  "fff3632fb32bffff2fffae23af2ffffff623ff22232f2373fffffffff2632f322f2f2aafafff23ff7a232f",
  "2abbafa2232f22a3bf2f63fffffffff7f77f72232f22232f23373f3afbffa3f3ff3223fff26bffa2232f3f",
  "fffff6f3ff2233af23737fff2f2f222b2f3a2f2f22336f2f23ff62232f2aabafa6232f2aa3af22f3ff2fff",
  "fff3f33f32f33f2g12/2f3bf63f33f3bf3fff2f3ffa2f33f2ffffff6f3fff2ff7f63f3fffffffff6f33f32",
  "ffff26f77f6ff3ff62ff3f23ff3f3ffffff2f3g15/33f3f32a72f62272ff22faf22a7af23272f32f7fff22",
  "7ffa227af2ffffff727ff2a2f2f2fffffff2f3f2f272f366f6f6e676fff37ff7ffffff2272f22272f22a7f",
  "f2667ff2ffffff3b33ff2a32ff2a72ffaa72ff2a7aff3a32ff6a3fff2a3fff2a32ffffffff6a3fff6ef6ff",
  "3f33ffaab2ffffffff2bf6ff2a3ffffa3fffffffff2a32ff7e32ff2a3affaebfffffffffbbbbfbabbafafb",
  "baffabfafaabbaffbbbffbabbfffabbffaabbafaffffffebbffaabbafabfbbffabfefaffffffabfaffabba",
  "fafbbffeabbafbabbafaafbafaabbffaafbffaffffff7f7ff72f72f6ffffff2f72f23f3ff23f32f33f3fff",
  "2f3ffabfbafaffffff6f3ff22ff2f23f33fffff2f23f37f3aff2f22f32f2ff3ffffffaf22f36fa2f32f23f",
  "3bf72f3ffaffffff7333f33337f33333ff3373f33ffbf33333f3333fff33bffb37b3f7ffffff773ff33f73",
  "f33733fff3bff33333f33ffbf3bfbbfbf33fffbf33f3b373f37777f7ff3ff37f3ff3fffffff777f7f333f3",
  "fffffff373f3ff3bf3f333f3fffffff3bffbf373f3fffffff33ff3f337f3fffffff3b3f3fb33f3f7f3f3f3",
  "33f3f33ff7f373f3f333f3f333f3fbfbf3ffbffbffffff3b7ff3223af22232f2227af62e3bf23236ff233f",
  "ff223ffaaabafaffffffe23fff22b2f23733fff2b2faaabafba2f2f22232f2f23ff6fffffffa32f32232f2",
  "6a3af22f3ff2ffffff7333f76333f66fbfff6272f67a3af6723bf7e33fff66bffe6232f6ffffff667ff662",
  "32f67f3fffe2b2f66232f7f2f2f76232fef33ff66f32ff6232f66632ffeabafe6e3ff6ffffffbfbbff2632",
  "fa2633f33773f36f7efff676f7263fff263ffa2632f2ffffffeebffe2632f23733ffb6f2f22632f326faf2",
  "6676fef6fff62636f26677f62632f22e3af2263ff2ffffff3ff3ff22b2f6ffffff227af26e7ef67232f333",
  "3fff223ffa2272f2ffffff623ff26677fe3733ffa2bff2f23ff322f2f2aa32f2f63ff62232f22232f26a32",
  "f22abaf2febffaffffff"]

/-- Packed bitset 18 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask18 : Nat := sunMask% [
  "g144/3b33f36e77f6aabafa2a72ff7f7ff73a32f32a3fff2a3ffb2a32ffffffff7b3ff32a32f2bfbbffaab",
  "afaaabbfb2af2f22a32f2ff3ff62a32f2aabbff2a32f22f3af2aebffafffffffb33f3fb33fffa33f2fa73f",
  "2fa3bf2fffffffa3ffffe7ffefa33f2fffffffa3ff2fa33f2ff33fffab3f2fb33f3faf3f3fb33f3fffffff",
  "f33f2fa33f3ff33f2fa3ff2fefffeg12/227ff32272f32272f32afbf3bffffb227fffffffff2272f3fffff",
  "f627ff32272f3ffffffa2f2f32272ff22f2f32272f3f2fff73373f32372f32272f32f7ff32f7ff3ffffffb",
  "fbbfbafbafaaffffaaffafaafbafabfbafbafbfffafbffaafbafaffffffefbfffffffffbfbbffffffffafb",
  "ffbaffafaafbafaffffffafbaffafbafaffbafaafbafaafbffaffffff3333f3aabafa22f3f2ffffff3b3bf",
  "3babafb223fff22fffb2232f2ffffff623ff22232f2fffffff2b2f22232f322f2f22232f2ff3fffffffffa",
  "abafa22f2f22f3af2273ff2ffffffbbfbfbffffff2272f322f2f2aafafa3272f32f7fff227ffa2273f2fff",
  "fff627ff2f272f23773ffeff6f76f76f7ffffff2f72f2f27ff62272f26676ff3373f32b7af2267ff2fffff",
  "f3f33g14/bbffffff3bff3333ff333fff333fff3333ffffffff733fff33f3ff3733ffffffff3333ff33f3f",
  "ffffffff77fff3333ff3333ff33f3ff3b3bff373fffffffff3373f32272f23373f3f272f22a7af23272ff2",
  "27fff667ffe22f2f2ffffff627ff22272f23773ffa2f3f32272f322f2f2aafafaf37ff7f272f22272f2f67",
  "6f62a7af3aefffbffffffbfbbfbf232f22f32f2f676f62a3af23232f3223fff223ffa2232f2ffffff623ff",
  "22232f23733ffa2b2f22232f322f2f22232f2f23fff223ff2aabafaabbafa2a3af2263g11/73f3f272f2ff",
  "fffffafafaff7ef6f27ff3f27ffff27ffaf272f2fffffff37ff3f272f2f773fffffffff272f3f2f2f2f272",
  "fff27ff6f272f2f27ff2f272f2fb7bf3f67ff2ffffff7f77f76676ff6676f66676ffffffff7676f7f67fff",
  "66ffff6f76f6ffffff667ff66676f67777ffe6f6f6667ff766f6fffffffff67ff67777f766ffff6676f67f",
  "7ff7667ff6ffffff3333f3f333f3223fff2272f22a3af2f232f3223fff223ffa2232ffffffff623ff22232",
  "f23733ffa2b2f2ffffff2ff2f22232f2ffffff223ff22232f2223ff22f3af2263ff2ffffff33b3ffffffff",
  "22bfff22f3g14/2fbffff2bfff22b3ffffffffeabfff22b3ffffbbffa2b3ff33b3ff22f3fffffffff2bfff",
  "33b3ff33b3ff22f3ffaabbff26bfffffffff3333f72233f6ff32f62272f62a3bf63232f7223fff22fffe22",
  "f2f6ffffff623ff62232f63f33ffe6f6f6ffffff22f2f72232f6f23ff62f32f62232ff6676f63b3bf7263f",
  "f6ffffffb333f3a232f2a232f2f272f2ee7ef6b232f3a23fffb33ffba232f2ffffffef3ff2a233f2bf3fff",
  "afbffaa233ffffffffa232f2f33ff6aafafaffffffa232ffaa3ff2e67ff6g156/2232f2ffffff2272f2fff",
  "fff3232f3223ffff2fffa2232f2ffffff623ff22232f2373fffffffff2232f322f2f2aafafff23ff72232f",
  "2abbafa2232f22a3bf2f63fffffffff7777f72232f22232f23373f3afbffa3f3ff3223fff223ffa2232f3f",
  "fffff6f3ff22232f23733fff2b2f22232f322f2f22232f2f23ff62232f2aabafa2232f22a3af22f3ff2fff",
  "fff3f33f32f33f2g12/2f3bf23f33f32f3fff2f3ffa2f33f2ffffff6f3fff2ff3f23f3fffffffff2f33f32",
  "ffff26f77f6ff3ff62ff3f23ff3f3ffffff2f3bg14/33f3f32272f22272ff22f2f22a7af23272f32f7fff2",
  "27ffa2272f2ffffff627ff222f2f2fffffff2f3f2f272f366f6f66676fff37ff7ffffff2272f22272f22a7",
  "ff2267ff2ffffff3b33ff2a32ff2a32ff2a72ff2a3aff3a32ff2a3fff2a3fff2a32ffffffff6a3fff6e76f",
  "f3f33ffaab2ffffffff2af2ff2a3ffffa3fffffffff2a32ff2a32ff2a3affaebfffffffffbbbbfbabbafaf",
  "bbaffabfafaabbaffbbbffbabbfffabbffaabbafaffffffebbffaabbafabfbbffabfafaffffffabfaffabb",
  "afafbbffeabbafbabbafaafbafaabbffaafbffaffffff7f77f72f32f2ffffff2f72f22f3ff23f32f33f3ff",
  "f2f3ffaafbafaffffff6f3ff22ff2f23f33fffff2f23f33f32ff2f22f32f2ff3ffffff2f22f32f22f32f23",
  "f3bf32f3ff2ffffff3333f33333f33333ff3373f33bfbf33333f3333fff333ffb3333f3ffffff733ff33f3",
  "3f33733fff3bff33333f33ff3f3bbbbfbf33fff3f33f33333f37777f7ff3ff33f3ff3fffffff777f7f333f",
  "3fffffff373f3ff3bf3f333f3fffffff33ffbf333f3fffffff33ff3f333f3fffffff3b3f3f333f3f3f3f3f",
  "333f3f33ff7f333f3f333f3f333f3fbfbf3ffbffbffffff333ff32232f22232f22272f22a3bf23232ff223",
  "fff223ffaaabafaffffff623fff2232f23733fff2b2f2aabafb22f2f22232f2f23ff6fffffff232f32232f",
  "22a3af22f3ff2ffffff7333f76233f66f3fff6272f66a3af67233f7623fff623ffe6232f6ffffff667ff66",
  "232f67f3fffe2b2f66232f7f2f2f76232f6f33ff66f32ff6232f66232ffeabafe663ff6ffffffbfbbff263",
  "2f22633f33773f36f7efff676f7263fff263ffa2632f2ffffffeebffa2632f23733ffa6b2f22632f326f2f",
  "26676f6f6fff62632f26677f62632f22e3af2263ff2ffffff3ff3ff2232f2ffffff2272f26e7ef63232f33",
  "33fff223ffa2232f2ffffff623ff26677f63733ffa2bff2f23ff322f2f22232f2f23ff62232f22232f2223",
  "2f22a3af2febffaffffff"]

/-- Packed bitset 19 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask19 : Nat := sunMask% [
  "327ff2eabfaa575577f11100889988557f44195191111100ffffff021110911f08f013ffa4b10000110022",
  "ff22041900231910aabbeb359ff9ffffff4211200091f0c4d54633336aaabbbadcdccc13f1f311d13f999b",
  "9901bf0244d4c4f09002ffffff02901081940491931fa6b0000090002af14a049802219800a09f21049ff8",
  "g12/0f9240ccdfce11f008aabafaa89898f9b9fbf115f1a89898213f10203091201110ffffff229011a236",
  "32a89a9f24301020101023f11ff41810211812201110267f3affffff6754d4645454e45556313018g144/a",
  "fb232a89998711173201010e89898f37f30609090201018ffffff2f1010a014ffe4d65f36327230101822f",
  "114f6193f273a32221114bd9fb9ffffffaa989cb11131e6777631f818aa32b2a89a8b1d1173aa322299999",
  "b8bbf8a191993091086ffffff0f501688de8b88120f0e300a0a11026ef5461f9933b91802ffffff0cff2af",
  "fffff2a1102081002cc5556bbb26a3337739ffd993fb7733f1511999d99557f55111f9111151fffffff331",
  "511b1171395571ff5351111151133f511151d11311d1131f599151fb9ffffff131511111531d55577fffff",
  "f22bf7f88d8ef33b37ff89ccf8f98cf01bf4f4090cf00924fffffff22905f80944f84924f44b04ff0d4ff2",
  "2ff5f46dc5fa998cf20914ffc9fefffffff0f906f00904fd4dd4f37b26f2ff2729ffffa9ff17b0ff0008ff",
  "c888fff880ff0804ff444ffffff0ff9908ff400cfff4f0fff081ff100fff98f2ffa222ff8812ff3238fff2",
  "8ffffff0ff080ffffffcff5471ff108ef3272c8f8c85111f344f444ccfecc453f405032c0401444ffffff4",
  "ff05ff337fbc0124fccbfc86054486ff1404418406f3840701150663f6affffffeabaea401f42f455467f1",
  "14aaabafa88988899b9ff8998c8889f9889bf8f8f9988f999bdffffff9b9999899c88babaaffcb8c8fffff",
  "faaf9888c98c8ad9888a899889d9fbbffffff8a9989cf9888ddddff99988922b6328f98885555ff1395118",
  "89a88813f1098d89800108fffffff0210f4f016008f120f8430080f30f12af1118f1810311a10a899882e3",
  "f2affffff2f5004401102c455465f556caafaba9fd99b11d17b00f00afefaaa01ff0f02d0c8g12/12d0188",
  "1d40880d2ff04f00800d00866f54e84dd0821f80f20d10804dff8ffffff4fdf4e01d048cfd54e11d008ea7",
  "2ffcd988f5d117f4d5fcfff988f6b3f2f4810af7a362fffffffca98bfd81f8fc8560fccb8ff48100ffffff",
  "ffd591f69980f68510f4c3f3fffffff4f5c4f49100fffffff5d100fffffff8f98c81f91fb0090c88898cf0",
  "1bfe888f8c80090c8ffffff0391d8f094cf9193df04b0c8fffffff2ffc80f99c82198c8af99cc14bfe8fff",
  "fff8690d844d4ccc4d5ce55d4cc2236f3889a9811137311131188faf801bf1f081f9f001210ffffff0212f",
  "18f561080121f263232005212f2f3328c9f9c299e102213104c5f7cffffff46565fffffffc45756g12/bab",
  "aaf33337f22722faabaaf273f2f2f32bf22322fffffff26327fa2362ff2f22fa6362f22362f22ff2f263a2",
  "fabbaaf2233af363f2fffffff2233ff22322fe6776f33332fffb3b399d9d911917399df9999999955ff551",
  "1959131f111ffffff1393f3f9951191931f1db111559f11b3f11137fb33319919b99999359ff9ffffff13d",
  "b11ff911fffffff11911babbaba88988affffff88988888f88989bf88989f98899888ffffff9bf99988ff8",
  "8fcdfcfaefaaaac988caff9c88f9898b99d99a89988ac9fa9ffffffaa9888cf988fdcdfceb99888f23236f",
  "898e8ff337ffffffffafbaef93f2ff050a0f51131fffffffa99faf4f464fffffff53131fffffff3f533ff1",
  "c20f11828f23322f51f28ffffffff1f2ff1113ff45d66f1102aaafaba8898889999fb889888ffffff89bf8",
  "fffffff899888ffffff8e9898ffffff8a9affccbc8898bcf8fefdcc8c988cad9888f899f88e9fa9ffffffc",
  "a9888989988ccddceffffffafbbbf889988999ffb001100bbbbbbffffff001180001120ffffff021932801",
  "520f4330f153101ffffff72ff0004190f211d00aa9988041ff8ffffff0f110244554cd5555f951108fffff",
  "f89bf8899dffb899f89abbfaacdffccc99f8fc99ff8ffffff8f9f9889ff88cddfff8fbf889f9f8eabfff8a",
  "fbfaaa99fc8a99fa88d9fa8ffffffab9f8889ff89cddfde999f99afbafaffffff9f9bffff98989f988afff",
  "f88ffffff8f9c88ffffff8f98988f9c98ff9b8fcffccc8f9888aff9fa8f9888aff888g10/ag13/8f9899cf",
  "ddcebfbfbbg144/363272bc9feab11bf3305a82b89b8f713f023092c2301202ffffff3af212b01612b0120",
  "f363202b01286ffffff341a0f755e46f01302bf9ffaffffff331202301202f4574e311f8a32333abbbbbb5",
  "5f57f323f2a9899f8f1ff08111198909348ffffff12f1f89015f8901b0f1431081051f932f1089f1f08757",
  "d4e321108f4ff28ffffff1b9119101108d4554e111588f632328c9f881511f30410308c98882d3f0004908",
  "f041000ffffff16301084140084160fffffff169100affd88f4fc002518002433f0c41f28ffffffeedfcd0",
  "41000ffffff77f66e3333b39999fb1351f313519399999b593f9311f39g13/3333bb911593917b9ff53f93",
  "1111933bfff31539933119933111935f1ffbffffff339193151193d55dd799999b233b328e9898777f7702",
  "1f80fa9f88ab3f220258c04218f0ffffff131911821e00c21b8f06b82002980022fd10861f1fabf888aa99",
  "c80e1f2bffffff02180ff23800c6dd563b9f08"]

/-- Packed bitset 20 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask20 : Nat := sunMask% [
  "223332aabbaa555577f01100889988457f44111191001100ffffff021110801500f013ff04310000110022",
  "f322041900211900aabbaa151ff9ffffff0211000011f0c4554633332aaababaccdccc11917311911f9999",
  "9901bf0044d4c4f09000ffffff02901080940091931f04b00000900022f100049800219800209f00049ff8",
  "g12/0f9000ccddce119008aababaa89898b999fb3111f1a89898213f10201090201010ffffff221010a236",
  "32a89a9f24301020101022f11ff41810211810201110263f3affffff665454645454e45556311018g144/2",
  "f3232a89898311173201010a89898f13f10201090201010ffffff2f1010a014ffe4565f26323220101022f",
  "110f4181f233a32201110bd9fb9ffffffaa9898311111e6777631f0182a323288988a1911732a322299999",
  "b89bf8a191193081002ffffff0a1012889c8a88120f0c30020810026ef5461d1913291802ffffff0cff2af",
  "fffff0a1002081002cc55463b322a333733999d993337731f1511999d99557f5511159111151fffffff131",
  "51191151191171ff5351111151133f511151d11311d1131f511151f39ffffff131511111511d55557fffff",
  "f22bf7f8898cf33b37ff898cf8f98cf01bf4f0090cf00904fffffff02905f80944f80924f04b04ff090ff2",
  "2ff4f44dc4fa998cf20914ffc9fefffffff0f904f00904fc4d54f33b26f2ff2328ffff81ff1730ff0008ff",
  "8888fff880ff0804ff444ffffff0ff0108ff400cff64f0fff000ff000aff98f2ffa222ff8002ff3220fff2",
  "8ffffff0ff000ffffffcff5461ff0086f3272c898c8511173445444ccdccc413f404010c0401040ffffff4",
  "ff05ff33773c0124fccbfc84010406ff1404418406f1840601140663f6affffffeabaea401f40c455465f1",
  "048aababa8898889999fb889888889f8889bf8f8f9888999999ffffff9b9999889c88aabaaffcb888fffff",
  "faaf9888c9888a99888a899889d9fb9ffffff8a98888f9888dddddf9998882232328f98885555771111118",
  "89888013f0088988800100fffffff0210f0f014008f120f0430000f10f022f1000f1800211800a89988263",
  "f2affffff0f1000001000c4554655544caafaba99d99911d17b00d008aafaaa01ff0f00d088g12/02d0188",
  "0d40880d2ff04f00800d00866f54c04d80821d80f20d10804dff8ffffff46df4c00d008cfd54e11d0086a3",
  "23fc8988f59117f4c5f4fcf988f6b3f2f48108f6a322fffffffca989fc81f0fc8120fccb8ff48100ffffff",
  "f5d191f69180f68110f4c1f2fffffff4e544f48100fffffff59100fffffff8f98c81f91fb0090c88898cf0",
  "1bfc88898c80090c8ffffff0290d8f094cf9193df04b0c8fffffff2ffc80f98c82198c8af99c8049fe8fff",
  "fff0290c844d4ccc4d5ce55d4cc223232889a98111373111311889a98013f1f001f9f001210ffffff0212f",
  "08f161080121f263232001210f2f3328c9a98211a10201310445f7cffffff46565fffffffc45756g12/aab",
  "aaf33337f22322faabaaf233f2f2f32af22322fffffff22323fa2362fa2322f26322f22322f22f32f263a2",
  "fabbaaf22332f263f2fffffff2232ff22322fe6776f33322f33b33399999911917399999999999955ff551",
  "19191119111ffffff1391f191951191931f15b111119f1133f11137bb33319911b99999159ff9ffffff139",
  "111ff911fffffff119119aababa889888ffffff88988888988889bf88889f88889888ffffff9b9999889c8",
  "8ccdecfaebaaa889888aaf9888c9888b99999a899888c9fa8ffffff8a98888f988fccddce999888f23232f",
  "898a8f3337ffffffffabaaaf13f2ff010a0f11131fffffffa98b8f45464fffffff53131fffffff3f131ff1",
  "820f11820f23322f41f28ffffffff1f2ff1113ff45566f11028aababa8898889999fb889888ffffff89bf8",
  "fffffff889888ffffff8a9898ffffff889aff8cb8888898f8eefdcc8c9888a99888a899f88c9fa8ffffff8",
  "a9888889888ccddceffffffaabbbf8899889999fb001100bbbbbbffffff001180001100ffffff021110801",
  "500f0130f043100ffffff22ff0004190f211900a89988041ff8ffffff0f1100445544d55557111108fffff",
  "f899f88999ffb899f88abbfaacdffcc899f8f899ff8ffffff8b9f98899f88cddfff8dbf88899f88abfff8a",
  "fbfaaa99f88a99f888d9fa8ffffff8b9f88899f88cddfce999f99afbabaffffff9f99fbff98888f9888ffb",
  "f88ffffff8f9888ffffff8f98988f9c88ff9a8fcffccc8f9888aff9f88f9888af9888ffffffff9fag13/8f",
  "9888cfddcebfbbbbg144/323232b89a8a311373301202b89a8f313f02301282301202ffffff32f212b0160",
  "2b0120f343202301202ffffff341a0f755e46301302bc9ffaffffff321202301202f45746311f0a32333ab",
  "bbbbb55557f32332a9899f8f13f08101188101108ffffff12f1f89015f890130f1431081011f832f1081f1",
  "908755d4c301108f4ff28ffffff131119101108d4554e111108f632328c9f881511730410008c9888053f0",
  "004108f041000ffffff06101084140084120fffffff041000aef988f4f8002518002411f0041f28ffffffc",
  "edccc041000ffffff77766e3333b399999b1111f311119399999b113f9311f19g13/3333b391159391139f",
  "f53f9311119333fff3151993311993311193151fbbffffff131193111193d555d799999b223a328a988877",
  "7f77021f00fa9f88233f220218800218f0ffffff131911821c00821a0f06380002180022f900061f0fab98",
  "88aa9988061f28ffffff02180ff21800c65d46131f08"]

/-- Packed bitset 21 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask21 : Nat := sunMask% [
  "323ff2aabfaa575577f11100889988557f44111191111100ffffff021110911f00f013ff24310000110022",
  "ff22041900231910aabbeb351ff9ffffff0211200011f0c4554633336aaabbbadcdccc13f17311913f999b",
  "9901bf0244d4c4f09002ffffff02901081940491931f26b00000900022f142049802219800209f21049ff8",
  "g12/0f9240ccdfce11f008aabafaa89898b9b9fbf115f1a89898213f10203091201110ffffff221011a236",
  "32a89a9f24301020101023f11ff41810211812201110267f3affffff675454645454e45556313018g144/2",
  "f3232a89998311173201010a89898f33f30201090201010ffffff2f1010a014ffe4565f36327230101022f",
  "114f6193f233a32221114bd9fb9ffffffaa989c311131e6777631f0182a3232a89a8b1911732a322299999",
  "b8bbf8a191193091006ffffff0f501688de8b88120f0e30020a11026ef5461f1933391802ffffff0cff2af",
  "fffff2a1102081002cc55563b326a3337739ffd993f37733f1511999d99557f55111f9111151fffffff331",
  "511b1171391571ff5351111151133f511151d11311d1131f511151f39ffffff131511111531d55577fffff",
  "f22bf7f8898ef33b37ff89ccf8f98cf01bf4f0090cf00924fffffff22905f80944f80924f04b04ff0d4ff2",
  "2ff5f46dc5fa998cf20914ffc9fefffffff0f906f00904fd4d54f33b26f2ff2729ffffa1ff1730ff0008ff",
  "c888fff880ff0804ff444ffffff0ff1108ff400cfff4f0fff001ff100fff98f2ffa222ff8012ff3230fff2",
  "8ffffff0ff000ffffffcff5471ff1086f3272c8f8c85111f344f444ccfecc413f405032c0401444ffffff4",
  "ff05ff337f3c0124fccbfc86054406ff1404418406f3840701150663f6affffffeabaea401f42f455467f1",
  "14aaabafa88988899b9ff8998c8889f9889bf8f8f9988f999bdffffff9b9999899c88babaaffcb8c8fffff",
  "faaf9888c98c8a99888a899889d9fbbffffff8a99898f9888ddddff9998892236328f98885555ff1315118",
  "89a88013f1098989800100fffffff0210f4f016008f120f0430000f30f122f1110f1810311a10a89988263",
  "f2affffff2f5004001102c455465f556caafaba9fd99b11d17b00f00afafaaa01ff0f02d0c8g12/12d0188",
  "1d40880d2ff04f00800d00866f54e04dd0821f80f20d10804dff8ffffff4fdf4e01d048cfd54e11d0086a3",
  "2ffc9988f59117f4d5f4fff988f6b3f2f4810af7a362fffffffca98bfd81f0fc8560fccb8ff48100ffffff",
  "ffd591f69180f68510f4c3f3fffffff4f544f49100fffffff59100fffffff8f98c81f91fb0090c88898cf0",
  "1bfe888f8c80090c8ffffff0391d8f094cf9193df04b0c8fffffff2ffc80f99c82198c8af99cc14bfe8fff",
  "fff0290d844d4ccc4d5ce55d4cc223673889a9811137311131188faf8013f1f001f9f001210ffffff0212f",
  "18f561080121f263232005212f2f3328c9f9c211e10221310445f7cffffff46565fffffffc45756g12/bab",
  "aaf33337f22322faabaaf233f2f2f32bf22322fffffff22327fa2362ff2f22f26362f22362f22ff2f263a2",
  "fabbaaf22332f363f2fffffff2233ff22322fe6776f33332fffb3339999d9119173999f9999999955ff551",
  "1959131f111ffffff1393f3f1951191931f15b111119f1133f11137fb33319911b99999359ff9ffffff13d",
  "311ff911fffffff11911babbaba88988affffff88988888f88989bf88989f98899888ffffff9bf99988ff8",
  "8fcdfcfaefaaaa8988caff9c88f9898b99d99a89988ac9fa9ffffffaa98888f988fdcdfceb99888f23236f",
  "898e8ff337ffffffffafbaef13f2ff010a0f11131fffffffa99faf4f464fffffff53131fffffff3f533ff1",
  "c20f11820f23322f51f28ffffffff1f2ff1113ff45566f1102aaababa8898889999fb889888ffffff89bf8",
  "fffffff899888ffffff8a9898ffffff8a9aff8cbc8898bcf8fefdcc8c988ca99888f899f88e9fa9ffffff8",
  "a9888989988ccddceffffffabbbbf889988999ffb001100bbbbbbffffff001180001120ffffff021132801",
  "520f0330f153101ffffff32ff0004190f211d00aa9988041ff8ffffff0f1102445544d55557111108fffff",
  "f89bf88999ffb899f89abbfaacdffcc899f8f899ff8ffffff8b9f9889ff88cddfff8fbf889f9f8eabfff8a",
  "fbfaaa99fc8a99fa88d9fa8ffffffab9f8889ff89cddfde999f99afbafaffffff9f9bffff98989f988afff",
  "f88ffffff8f9c88ffffff8f98988f9c98ff9b8fcffccc8f9888aff9fa8f9888aff888g10/ag13/8f9899cf",
  "ddcebfbfbbg144/323272b89fea3113f3301202b89b8f313f023012c2301202ffffff32f212b01612b0120",
  "f363202301206ffffff341a0f755e46f01302bf9ffaffffff331202301202f45746311f0a32333abbbbbb5",
  "5f57f323f2a9899f8f1ff08111198101348ffffff12f1f89015f890130f1431081051f932f1081f1f08757",
  "d4e321108f4ff28ffffff131119101108d4554e111508f632328c9f881511f30410308c9888253f0004108",
  "f041000ffffff16301084140084160fffffff161100affd88f4fc002518002433f0041f28ffffffeedfcd0",
  "41000ffffff77766e3333b39999fb1311f313119399999b113f9311f39g13/3333b391159391739ff53f93",
  "11119333fff31539933119933111931f1ffbffffff331193111193d555d799999b233b328a9898777f7702",
  "1f00fa9f88233f220258c00218f0ffffff131911821e00821b0f06382002180022fd10061f1fabf888aa99",
  "c8061f2bffffff02180ff23800c65d56331f08"]

/-- Packed bitset 22 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask22 : Nat := sunMask% [
  "feg11/7f5ffff5dffffddfff5ffffff55ffff77fffffffffeddffff7g16/675fffffffffcddfffffdfffef",
  "ffff7g11/777g15/77ffffeffffffdcddfffdffffdd7fffdffdf5fffff6d4f6fdf55ffffffff7df7ffff66",
  "ffddg16/effeef6fef7ffddfdffdf6ff6g29/5ff4fffffffffdffffdfdg15/57ff7f67ff7g13/6df77ff7f",
  "77feg20/7ff6ddf7fdddfff4fd7g15/7ff7g166/76fffffdffdf77g11/eg11/4g14/df74ff7fffffdg11/5",
  "f7fffff7g17/7g30/effff7ffffefffffecffff5g23/dffffffeg10/45ffffecffffeg11/5fffff76ffffd",
  "fffffdg12/6g22/75fffff6ffffff7fffddffff777fffffffffdddf57ffff7ffffff77fffffffff775f5ff",
  "775ffdg12/7fd5ffff77fffffffdffdffdg17/7f777fffffffffd7ffffffffeffffffdceff7f77fffddeff",
  "fdccff5fffff6d4fffff77ffffffff7d45ffff55ffcg11/6d4fff6ff7ff7dffffddffff6f7fffeffeg22/d",
  "5g10/6g11/5fffffdeffffffcfffffcfff5f4g39/5dg12/7fffdddfff7ffffffeeg21/5cfffffcg153/dfd",
  "dfffdffffddeffedffcffffffffddfcg25/effeg20/cdcfdg43/ddfdfffffffffdecdffdfffffdfdffffff",
  "ffdfffcffdffdfcfeeffffffffefefcfffffdfffeeg14/effffffdefdfddffffedfcffeffeg27/dfffffff",
  "feffdfdfffff7fffff5g15/dg17/dfdcg22/7effffffffdffdffffffffdfcffffffeg22/4fffdfcffff6g1",
  "0/d57fff5fefffdcefff7fffff75ffff777g10/effffffefffdeefffffffff757g16/dg12/7g27/5f6g10/",
  "ccdffddg15/dfffcfffcfcfffeeeg11/dffffcffddg23/ddg42/cefddfcffffeffffdedfffffffff5f5fff",
  "fffff5g11/c765ffffffffedeffff765ffcfefffffffff6f65ff7ff7ffcdffffdg14/7ffffffff777g12/d",
  "g17/eg11/eg41/efffffeg35/efffffeg184/dg10/ddcffffdddfdfffdfedffdfdfdcg10/dddg19/efffff",
  "fffeffffdfdfdddddffdfcffeffeg29/eg11/eg20/dg13/dg17/deeg27/dfffffffffeffefffffeeg21/de",
  "efddfeg155/eg32/effeeg11/efffffeg19/effeg14/effeffffffeg28/eg11/eg11/cffffffffdfffdffd",
  "ffffdfffcffffffffdfdcg20/dfdeg16/ddfddfefffffeg23/deffffdffffeg18/dffffccefffffcffffff",
  "fffdddfffffffffcdcfffcdeffffeg10/cdcfffffefffffffffdddg34/eeg154/76ffffeffffff7ff7feff",
  "fffeffffff6fff6f6ffff6efffffffff67g33/7g12/76g15/77f7g10/6eff7feg27/dg11/d7fffff74g10/",
  "7fffff7ffffdfefffffffff57g10/5fffffffdfffdfffffff6g10/77g10/75fff5feg148/7fffffdfffff7",
  "f7ffdddfffddfffffff7f7g17/7f7fffff5d7fdg11/7dff7g11/7fffdffffd5dg28/ddffddfdg145/"]

/-- Packed bitset 23 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask23 : Nat := sunMask% [
  "g13/7f7g15/7g13/7g35/7g57/7g13/dfdg17/dfdg13/55fffffffffdffffff77ffddg29/ddffffdg34/df",
  "f5fffffffffdg22/57ffff6g17/6dg34/6ffffffddg192/77fffffdffff77g11/eg26/dffdff7fffffdg68",
  "/effff7ffffeg59/ecffffeg18/eg23/eg23/dfffffeffffff7fffdfffff77g12/df57ffff7fffffff7fff",
  "ffffff77ff5ff775g17/d7g19/dg31/d7g15/dcfff7ff7g10/ccffffffff6feffffff7ffffffff7dffffff",
  "d5ffdg11/7fdfffefffff7dffffddffff6fffffeffeg22/d5g10/6g11/7g13/cfffffcfff7f7g39/5dg16/",
  "dddg10/eeg21/5dfffffcg153/dffdffffffffdffffefffcg37/eg24/ddg45/ddg155/dg50/eg32/dg20/e",
  "g22/efffdfeffff6g11/77fff5ffffffcefffffffff77fffff77g17/efffdeg11/5g17/dg12/7g27/5f6g1",
  "0/cg21/dg13/eeg17/cffddg23/ddg42/cffddfcffffefffffeg10/7g34/edffffff75ffefeg11/6dfffff",
  "fffcfffffdg14/7g23/dg113/efffffeg195/dffffffffdfdfffdfeg41/eg24/dffffeg65/dg13/dg47/df",
  "ffffffffeffefffffeeg465/eg23/ecffffffcg10/ddg11/cg23/cfffffeg10/ddg34/eeg167/7g17/7fff",
  "6f7ffff6g45/7g13/6g33/7feg40/7fffff74g16/7g17/7g18/dg11/6g29/eg148/7fffffdfffff7g11/df",
  "ffffffff7g17/7fffffff5fffdg11/7g55/dfffddg147/"]

/-- Packed bitset 24 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask24 : Nat := sunMask% [
  "ffffffefffff77ff7fff5f4effffff557fcdfd5dfd5ffffcg14/7ffcfcdffffdfffdef7f6eg18/eeffeff7",
  "g10/dfdfffdfddfcccdffe777ffefffffffffdfdffffffffdg10/dffdff5ddfdfffdg17/ddffddfdg16/dg",
  "15/dfffff7g18/dfddfffffff5fdfdfeffffffdg22/57g29/7f7fffdfdg20/eff7g27/dfdffcfffffdff5g",
  "155/76feddff77ff77ef7f76g13/5ddf5g18/ef7cfffcde5fffffff777e7eeefdddg12/eefddg15/dfdffd",
  "fffdee7f7f75fcfcg156/7fff77ff7f55fffffff57fddf57ff5g20/7f57ff7fdff5fdf5f77ff7ffffdd55f",
  "dfdffffff75fdffff7fffffffff57ff57ffffffdffd77ffffffeg21/efffffff67ffeff6ffff7g17/efffe",
  "fffff7f77fffff7g10/77ff7fffffff66ffeffeg23/eff7f77ffff6ffe7edfffffffff7fcfff4cg15/dfdc",
  "ffcfcg22/5ffffffdg12/7ffe6eg16/7fffffff5fffdfffffffcffdffdffdfeg144/eefffedfdffdffffff",
  "cfdffcffffffcdffffffdffdfffffdg19/eg16/eeffffdefffeg24/dfdfffdfdffdffffffdddffdg145/ef",
  "efeffdg13/ceg10/dffedffdg21/efcfedeg36/dffefffeg14/dffcffffffffdefcff7fffcfdeffffffffc",
  "f5fcfffffff6fffeffd7dff7ffeg14/df7fcffe5edfffffff7f7f7ffffffffdfd5ffffffffdff5fffff7g1",
  "3/ddddcg19/eg11/effffeffffffcdffedfcfdfdcffdfcg16/cfffdfdffdfffdg12/dffdcefffffffffdcf",
  "feffeeg12/dcddffdfddcfddddfff6feffdefefd7fff77ff5f5dffffff55ffdfffffff5ffef4g15/e5cff7",
  "eff77fff7fffffffefffedcffdcfffffff6ffffff7f7effffff57df5g31/77ffffeg11/777fffff7fff6g1",
  "7/ef7g10/7g14/eff7ffefffffff67ffeff7ffefffffff77g10/ef7fff777fffffffffdfdfff77ff7fdfdf",
  "dfffffff75ffdffdfff77ffdg17/d57ffdf5f7dfff777ff77fffffff7ff7ffffffffdfdg14/57df57ffddd",
  "g159/7e76fffdfdffff7g15/7g12/dfdg39/dfffffd7dg10/6fffff6eg14/ddffff5d66ff5cfeeffffecff",
  "ffdffffffdfffccffffffdfffcfffffffeg32/dfdfffffeffffcddffddcfffffffffdffffffeg13/dffdcc",
  "cffdfeg12/eefffdffffffefffeeg23/dg12/cffffcfdffdg14/effccdcffcfffffffeeffcffffffeg12/d",
  "edffcdfdfdfdddffcg18/cfdfcdffffffdfffddfddfffdg17/cfffcg12/dffffeeeffffcffffeeffffffef",
  "ffeg15/dfdfddffcdcfffdeg26/dfddg10/edfffffffffdfdg12/dffffcffffdffffffdfffffefffdfefff",
  "feeg30/dfdfdddfddceg157/efffffffff7ffffe6ffffff7ffffffeffff7ffff6g16/77ffffff7ffff7fff",
  "feeffffff7fff6ffffffffeg16/7fff77feffefffffee7ffffff7ff7g17/7ffffffff5ffdff5g22/dfffff",
  "fdff5f75ffff77ffffffffdfdfffdfffffff7fff5g13/dg12/dff5f75g148/7ffff7ffddff77fff7dfffd7",
  "ffffff5fffdff5g22/dffdd7fdffdff5fff7g24/75fddg20/dfddfdddfdg151/"]

/-- Packed bitset 25 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask25 : Nat := sunMask% [
  "g39/dg63/effeff7g23/cfffff7g13/dfdg25/7fdfffffdg21/dg19/dg21/7g29/5fffdg64/7g26/eff7g3",
  "2/eg165/eg35/dg41/efffffdg53/dg160/77fffffdg13/7fff5g22/7g18/7fffffdg13/dfdg15/7ff77ff",
  "fffffffd7g44/6g41/7g11/7ff7ffffffff6ffeffeg23/eff7g10/e7eg10/7ffffffcg15/dfdfffcfdg46/",
  "6g17/7g22/dfffffffeg155/dg11/cg17/dg25/eg23/eg47/dfffdg147/efeg17/eg39/efffffeg43/eg29",
  "/dg39/dg24/eg17/7g10/d7g17/7g17/eg48/dfefdfdg51/dg33/eg11/dfffffffefffffefdffff7ffffff",
  "dg39/e7cfffeg15/efffefcg20/7efffffff7ff7g110/7ffeg11/efffffeffffffff7g38/7g28/dg17/d77",
  "g13/7ff77fffffff7ff7ffffffffdg17/7ff77g207/dg41/dfffffdg12/efffffeeg21/deffffefefffffe",
  "g17/eg59/effffedfffdg18/eg17/eefffdg19/dg53/cfdg17/effecfdg11/effeffffffeg13/efffeg11/",
  "eg23/dg11/dg47/efffffcg77/dg11/dfffffffffdfdg17/cg17/efffdfeg46/eg168/7fffffeg70/7g30/",
  "7ffffeg149/7g160/dfffffff7g45/df7g39/dg182/"]

/-- Packed bitset 26 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask26 : Nat := sunMask% [
  "ffffffefffff7fff7g13/7g34/eg12/effffeg47/effffff7ffffeg37/7g71/7g29/7fffffeg89/eff7g32",
  "/effffffff7g155/76ffffff7fff7ffffff7g17/7g39/efeeg47/efff7f7g161/7fff77fffff7g13/7fff7",
  "g22/77fffffff7g16/77g28/77ff77g10/77ffffffeg69/7g19/77ff7ffffffff7fffffeg23/eff7g10/e7",
  "eg64/7g41/7g30/eg433/efefeg31/eg25/efefefeg39/efffeg39/eg84/7g11/7g43/eg11/eg18/eg171/",
  "eg19/efffefeg21/eg103/7g17/7g11/7fffff7g46/7fff7g13/7g33/7fffffff7ffff7g13/7ff7g25/77f",
  "f77g167/7g10/7g77/7g11/7g29/7g157/eeg52/effffeg19/efffefeg21/eg29/eg18/eg41/eg22/eefff",
  "feg42/eg76/eg17/efffffeg205/efffffffff7fffff7ffffff7ffffffeg34/7ffff7g12/7g29/7fff77fe",
  "g88/7g29/7g190/7ffffff7ffff7fffff7g41/7g11/7g210/"]

/-- Packed bitset 27 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask27 : Nat := sunMask% [
  "ffffffefffff7fff7g13/5g47/eg50/dffcg20/dg29/dg101/dfffeg89/eff7g32/cfffffdg159/eg31/df",
  "dg27/cfeg11/efeeffdfdg15/dg21/dfffdeefffffffdg158/7fff77fffff5fffffff5fffdf5fff7g22/7f",
  "fffffff5fdf5g11/d77g11/dfdg30/7fffffffeg29/e7fffff6g34/7g17/77ff7ffffffff7fffffeg23/ef",
  "f7ff7fffffffe7eg17/dg15/dg53/e7eg16/7g22/dfffffffeg144/eefffedffffdffffffdffffdfffffff",
  "dg35/eg16/eeffffdefffeg193/efefeg31/eg25/efffefeg39/efffeg17/dg21/eg29/dg51/dff7g34/dg",
  "20/eg23/ddfffdfcfdg37/dg12/dffffeg30/dcfdffdffdfffffdfffffefffffefdg11/dffffffdg32/efc",
  "fffeg15/efffedcfffcg17/effffffdg54/7g41/7g17/7g11/7fffff7g11/7g34/77g16/75fffffdfff7g2",
  "1/d7fffffff7dfff7g13/7ff7ffffffffdg16/77ff77fffdg163/7fffdfdffff7g70/dffffff7dg10/7fff",
  "ff7g22/d7ffffdffeffffecg11/dg11/dg44/dfdfffffefffffdfffffefffffffffdg23/dfccffdg14/eff",
  "ffdg48/cffffcfdg17/efffcdcg21/eg29/eg18/effffdg11/dfdg39/dfffffeeg42/dffffeg34/dg11/dg",
  "24/dffffcg11/dfffffefffdfefffffeg35/ddffdg175/7ffffff7ffffffeg34/7ffff7fffffeffffff7ff",
  "f7g25/7fff77feg20/7g55/dg11/7g17/dg11/7g17/dg15/7g156/7fffdff7ffff7dffff7ffffff5g29/df",
  "fdf7g11/7g24/7ffdg23/dffdg155/"]

/-- Packed bitset 28 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask28 : Nat := sunMask% [
  "g253/7g29/7fffffeg30/7g29/7f7g26/eff7g32/eg164/7g11/7g45/7g17/7f7g221/7g15/7ffff7g24/7",
  "f7g15/7g10/7g18/7g10/7ff7g11/7g44/6g26/eg14/7g11/7ff7ffffffff7fffffeg23/eff7g10/e7g11/",
  "7g77/6g17/7g466/eg59/efffffeg76/7g59/7g17/7f7g11/7g86/eg26/eg29/eg41/eg16/effffff7g46/",
  "e7ffffeg15/efffffeg11/7ffffff7f7ffffffff7ff7g51/7fffff7g23/7g25/eff7ffeg14/7ffeg47/7g4",
  "7/7g14/7ff7ffffffff7ff7g26/7ff7g165/7f7g27/7g61/7g11/7g29/7fff7g232/effeffeg182/eg107/",
  "eg41/eg275/7fffffeg50/7g41/7g26/7g29/7ff7g161/7g274/"]

/-- Packed bitset 29 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask29 : Nat := sunMask% [
  "ffffffeffffff7ff7fffff6feefdefd5ffffdff5ffdff7ffffffffd7f57fdfff6ffcffffe4f56feffdffe6",
  "ff6fffffffe7fd7feeffeff7g11/7f77fddfdffc6fffff7f77g10/cfdg13/dfffdfdfffff7f4f5fff5feff",
  "fffff7fff4fff4effdfffff7g13/dfefffffff5fce4fdffedf7fffeg15/eeefffffffdfceg38/6g17/6ff7",
  "fffff7ffefffffeff7g14/4ff7ff5ff7g20/7fffffefffffdfffff5ff7g145/effffeeffdg14/effcfcfff",
  "ffffffdfdfffffdffffffeffcfcffffffeffffffffefefffcffeffdfcfffdffeffefeeffdfcg23/defffff",
  "fffdffeefef7effffffff7ffefff6fdffdffdfffffdffdf7cff4ffffffffdff4f6fffeeffcffffcef46fff",
  "fdfeeef766dfff77fdfc66fffffffeff6efffffffff777dcfcfeccf77ffff66g17/77ffff7fddfdfdf5fff",
  "dd7fffffff7fffffffff7f575fff777dffffff5f577fffdfdfff575fffffffdff7ffdfdfdf7g11/7f777dd",
  "fdfdd5fd7fffffffeg12/7f77fffffefcffcefc5ffffc6f4fffff7fffffffff7f57fdffdffccffefccfc6f",
  "fdfcffe6ff7fd7fc7ffdfcefe6f76ffeffeg10/7ffdcffeffdfd7ff7f6ffeffe76fffffffff77fefff6fef",
  "fceceffffdeff4f5eff6fefffffffffdf5ffffffefffefffff6efffdg11/e66fffff5eff767ffff7g10/7f",
  "7ffffffeff5efffffeffffe7fdffcfff7f7ffffff6fffffffdfffffd6f6ffdg20/7ffdcffefdcffeffdg11",
  "/6fe6ffffc6ff7f77ff6ff6g13/dcffeff4f56ffff57feefffecffffdffffffcfffefecfffefdffffcffdf",
  "dfffdffffffffdffdfdcfffecfeffeg13/eefdfcdcfdecefffefecfffcg21/dffdffdfffdfdg147/efefeg",
  "16/6ffefeeef5fffff6f6fdg13/6f6fcfff6fffefffff4f6effdfffcf6f76ef6ff7ef5fe6ff5fffdf6fffe",
  "g10/7ffffffdfff76ff5f66fffffffdffdfffff77fcffffffffcffefffffcef4fffff6ffffffffcefcffdf",
  "fffffdffffecfcg15/dff7fedfcg12/7g11/7fdffcfffffffffdfdffffffffeffeg20/cffffdcefcfdeef6",
  "feffffffc7f7fcfff4ffdfffffd4f4feg12/dffdfcfdfcfcg11/efffffffff7ffddfcfcc4fffffdfcfffff",
  "efffffefdg13/cfffcfdg11/efefcfffffffefefdfffefcfcg11/dfefefefffefcfffcfdfefcfefffcffff",
  "feg19/cg28/efff7fffffffe7ffffeff7ffeef7fffffffff6f77ffff7fffeffeff6f77fefffffe6ff6ff6f",
  "f6fefffefe6f7efffff6ffffffff7fffffeffefeef76g13/dffdfffff7ffdfffffdffdfff5ffffd7f5f7ff",
  "f5ffffffffd7f7f7fff577dfffffddf577ddg11/7ff77fffffffdfdfff7g11/7ff77fffdfffffffff5f57f",
  "effffecffdffffffffcfffefddfdfdedfffddeffffcffdffffffffdffdfddfffecffffffeeffeefdfdfcef",
  "fdecdffdfcfdfdfdfffdfdfeffeg13/dffdfffffffffdfdeffffefeg22/eefffffffffefffffdg11/dfeg2",
  "7/dffffffeefffcefffffeeffffeeg21/deffffcffeffffecg15/efffffffcg11/cg11/cffdfcffffffcff",
  "fffcffdeedffdfefffdecffffffefffeefffffdg18/dffffdcffdeg13/effffdffffffcfff6g13/cefffdd",
  "efffdffffffcefffecffffcfcffefdfff67fffffff6ff64ddff6fe5ff6feeffeefffffeg11/7defffcd5ff",
  "7fffff6fffffffeg11/efffefefffeffdfffdefffffeffffcffffffeffffcffffffefffffefffeefffffeg",
  "10/eefdffecedffecffffeg14/dffededg10/effeg20/dffceefffffdfffffffffdfdffffffeffcfecffcf",
  "cffffefcffceefffcfcfffdfedffceceffcecg29/defffeg155/76fffffff7fff7ffffeffdffeff5fff7f7",
  "fff7fffffeg10/76ffff77ffffefffff66fffffefffffffdff6ff5ff66f5ff66g16/77fdffeef5ff6ff5ff",
  "efffff7g17/7ffffffdfffffddff7fddff7fdffffffdff7fddff7ffdffffffff77fdffffdfffffddfff7df",
  "fff7ffff7fdffff7g10/77fdffffddff77g156/7dffdfffff7f7dffffffffdfffffff7dff7g17/7ffdff5f",
  "7dg10/7dffdffffffffdffdf7fffff7fff5g23/dffdffdfffffdg146/"]

/-- Packed bitset 30 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask30 : Nat := sunMask% [
  "ffffffeffffff7g10/effffff5g10/dg12/7g11/dffffedffffeg18/7ffffeffffff7g11/7g10/cffffff7",
  "g13/cg29/cf7fffdg17/dg49/eg27/cg57/6g35/efffff7g35/dg183/dfffffffffdfdg12/effffeg15/ef",
  "effffffeffdg14/effdg26/effffffffdg163/7g13/5fffdf7g17/7fff7ffffffdffffff5fdf7g25/dfdff",
  "f7g11/7fff7g49/7fffff7g17/7g35/7g11/7g35/7fffffffff7g18/effffefffffdfffcf5effefeg45/ef",
  "effffffeg22/7ffffffeg161/dffffdffffffcffffffcfffefdfffffffffdg25/eg16/eeffffdefffeg217",
  "/efefefffffffeg17/efffefffefffefffffefeg33/efffeg27/eg20/cg20/dfffffefffffffffeffffdg1",
  "2/efcg15/dg58/eg23/effffdfefdfdeffffeg15/dg11/dfeg17/cg17/eg19/eg19/efdg13/cfffcg15/ef",
  "cg15/efcfcg17/efffffcg11/efffffffffeg19/cg28/eg11/e7g10/eg12/7g17/7g17/7g11/7g17/7g10/",
  "eg42/5fffffffdf7fffdfffffffff7fff7fffdf7fffffffdfff7g13/7g11/dfdfff7g11/7fff7g13/7g177",
  "/eg15/dg41/dg25/eg36/cg23/eg11/cg23/dg16/eg48/cg17/effffdg30/dffffdffffffeefffecffffcf",
  "dffffdg17/ddg10/eefffffffffeg48/eg16/dg11/dg11/eg12/effffefffffeg18/eg29/eg35/dg10/dff",
  "fffffffdfdg11/edffffcffffffdffffefffffefffdfffffffeg197/7g11/7g29/eg11/6fffff7g11/6fff",
  "ffeg17/7g23/7g78/dg29/dg202/7dffdfffffff7dffffffffdg32/dffdg13/7g27/dg26/dg155/"]

/-- Packed bitset 31 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask31 : Nat := sunMask% [
  "g13/7g13/dfff5fffffffdg63/efffff7g11/7g11/efffff7g13/cfdg17/dfdfffff7fcfffffdg17/eeffd",
  "g21/eg11/dffffeff7g29/dfeeg38/6g17/effffffff7g26/6fffffdg35/dg159/eg35/dg17/cg244/77g1",
  "3/5fffff7g21/dffff7g32/dfffffdg17/7ff77fffffffdfd7g29/effffeeff7fffff6feg27/eg13/effff",
  "fffff7g11/6ffffffffeg23/7ffffefffffef6g16/efffffecfffffdfffcf5fffefeg87/dffffffeg156/d",
  "g13/efffefffffffffdfdfffdg13/dfffffffeg23/efdfdg43/dg153/eg16/7ffffffeg29/cg53/eg22/6f",
  "ffff6g17/7g10/cg11/dfffffeg66/7g40/eg25/dfffcfdfffefeg11/dfffdg29/dfdfdfffdg37/dfeffff",
  "fefffffefdg17/dfdg13/efdg15/efdfcg23/cfffdfdg35/cg101/7g14/efffff6ffffffff7g14/7g38/5g",
  "13/dg17/d77g25/7g11/dfdfff7g11/7ff77g13/7ff7g173/eeg15/dg60/efffffeeg21/deg12/eg16/eg6",
  "0/eg51/dg63/efffefffffeg19/effeg14/effeffffffeg28/eg36/dg11/cg11/eg23/eg13/dfffdg31/dg",
  "13/eg23/ceffffffdfffffffffdfdg11/efffefcg17/efffffeg11/dg34/eg156/6g11/7ffffefffffefff",
  "fff7g11/eg11/eg46/6g18/7g40/7g113/7g160/dfffffff7fffffffffdfffffff7g27/df7g39/dg29/dg1",
  "52/"]

/-- Packed bitset 32 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask32 : Nat := sunMask% [
  "f6fffeg40/eg14/7g17/efffeg19/effeff7g21/ef6ffeef7fffeg11/dffffffffdg25/5g14/7ff7ffddg1",
  "9/dfffffffffdffdffdffff7g20/7ffffffff5fffdfeffffffdg23/7ffffcffffffff7g15/7f7fffdg10/c",
  "g11/67f7fffdg10/7ff7fffffffffdg16/dg152/76fffffdf7ff7g20/5dff5g19/77ffffcdg10/47fdcfff",
  "fdcg13/edfdg20/7ff77f6fffefffffcg145/7ff77g10/77g14/7ffff5fff5g19/77f5g15/7fd5ffffddfd",
  "ffdffdffdff5g17/7ff57g10/7g16/efff7g23/6ffffffff7g14/eff6ffefefffffffff6fefffffffff7ff",
  "7g14/effeg20/6ff6ffffefffffe76g10/7ffffff4g17/5g52/6fffffddg10/6eg10/d7g17/dg152/dffdf",
  "fffffffdffcg14/dffdg49/edeg28/dffffffefefffffffddffdg149/effdg29/dg29/dg23/dfcg18/eg17",
  "/effffcfffdffcfffeg10/7f7fff5g17/7fffffff7g15/7fefffdeg10/7g11/5f7g33/7f6fffffffff5eg1",
  "1/eg27/cfffffffeg18/cffddg16/effcfffffcffdffdg21/dffffefeffffffcffddefffffefffffefdfff",
  "fffff5ffdg39/e5dfcfeg11/edffffffffcffdffddfdg11/7ffffffff7ff5g11/5g45/7fffffffeg32/77g",
  "10/7ffefffffffff7fefffffeg20/7g18/dfffffff7fffdg14/7g10/7g17/57ffdg10/5ffd7fffffff7ff7",
  "fffdfdffdg17/7ff57ffff7ffffffff5dg148/7ff77fffeg22/7g14/dg44/7f7ffddffff6ff6ff7ff6eg13",
  "/77f7ff4ff6ef77efefffefefffeg13/eg22/eg34/efcffffcdfffecfffffddg10/eg11/dg186/dg11/dfd",
  "dg43/defffffcffffefffdffdfdg18/dfdfffffeffdffdefffffffffeg16/dffcg11/cg10/ddg15/efcffd",
  "g14/cfffffeg10/ddg10/eg23/eeg164/7ff7fffff6g11/6fffff7ffff6g45/7f7fffffffff7f6g18/7ff7",
  "f6fffffffff7ffeg37/5g23/7fffffdg11/5g14/dffdffdfffff5ff7ff7g26/5g165/7fffff7g11/7f5g26",
  "/d7fdg11/7g23/ddfdg20/7fff7fdffdffddg147/"]

/-- Packed bitset 33 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask33 : Nat := sunMask% [
  "f7g81/eg55/7fffeg11/dffffffffdg25/5g17/7ffdg30/dfffffdg34/dg12/dg23/7ffffeg24/7f7fffdg",
  "10/eg11/effffffdg40/dg152/77fffffdf7g48/7ffffddg10/67ffcg19/eg29/6fffefffffcg145/7fff7",
  "g26/7ffff7g24/7f5g15/7fd7g19/5g17/7ff57g10/7g16/efff7g23/6ffffffff7g17/7g14/6feg27/eff",
  "eg23/7g10/eg19/eg17/5g59/dg22/d7g17/dg152/dffdffffffffdffdg14/dffdg49/edeg45/ddg155/dg",
  "29/dg29/dg23/dg20/eg22/cfffdffcfffeg16/5g17/7fffffff7g17/efffdeg22/5g47/5g67/cffddg67/",
  "cffddffffffefffffeg10/5g42/e5g16/edffffffffcfffffdg23/7ffdg11/dg113/efffffeg422/effeff",
  "fffeeg19/dfffffffffeg311/dg11/dffdg43/dffffffeffffffffdffdfdg20/dffffffffdffdeffffffff",
  "feg19/cg11/cg10/ddg35/cfffffeg10/ddg34/eeg164/7ffffffff6g11/7fffff7ffff6g45/7g13/6g33/",
  "7ffeg37/7g29/dg11/7g17/dffdffffffff7ff7g26/7g185/7g29/dg11/7g23/ddg28/dfffffddg147/"]

/-- Packed bitset 34 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask34 : Nat := sunMask% [
  "g79/eg53/efffff7g180/7g29/7f7g14/eg11/eff7g197/7g11/7g45/7g17/7g208/7g14/7g15/7ffff7g2",
  "4/7f7g15/7g22/7g17/7ff7g11/7g44/6g26/eg14/6g11/7ff7g14/eg23/eff6g10/e7g11/7g77/6g17/7g",
  "266/eg360/7g17/7g23/7feffffeg24/7g86/eg26/eg29/eg41/eg16/eg53/e7g26/eg20/7ffffffff7ff7",
  "g110/7ffefffffffff7fffffffeg47/7g47/7g14/7g11/7ff7g26/7ff7g14/7g157/eg137/eg77/effffff",
  "effffeg18/eg269/eg35/eg149/eg281/eg50/7g41/7g26/7g32/7g436/"]

/-- Packed bitset 35 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask35 : Nat := sunMask% [
  "g79/eg23/efffff7g23/efffff7g24/dg46/dg36/dg34/dg12/dg23/7ffffeg24/7f7g14/eg11/6g234/dg",
  "29/dg220/7g14/7g15/7ffff7g24/7f5g15/7fdg20/dg17/7ff5g11/7g44/6g41/6fefffffffff7g17/eff",
  "eg23/7g10/e7g11/7g95/7g11/dg171/dg11/dg17/dg52/edeg45/ddg155/dg29/dg29/dg23/dg43/cfffd",
  "g19/7fff5g17/7g23/7fefffdg11/7g11/5g60/eg27/efffffffeg18/cfffdg67/cffddffffffefffffeg1",
  "0/5g42/e5ffcfeg11/edffffffffcg20/7ffffffff7ffdg11/dg45/7g52/7g14/efffffeg39/dfffffff7f",
  "ffdg43/5fffdg10/7ffdffffffff7g29/7ff5g14/5g157/eg96/efffffeg23/eg119/eg213/dg43/dg41/d",
  "g11/dg10/eg132/eg257/6g149/7g212/7g29/dg11/7g23/ddg28/dfffffddg147/"]

/-- Packed bitset 36 in the quad geo8r04neg x certificate. -/
noncomputable def certificateQuadGeo8R04NegXMask36 : Nat := sunMask% [
  "g46/eg59/eg32/7g50/7g17/7g111/7ffffeg24/7f7g14/eg11/eg17/7ff7g179/7g57/7g17/7g239/7fff",
  "f7g24/7f7g15/7g22/7g17/7ff7g11/7g20/7g23/6ffffffff7g17/6g14/6g29/effeg20/eff6g10/e7g10",
  "7/7g266/efeg35/eg305/eg16/7g25/7g15/7feffffeg22/7g35/7g79/eg88/eg53/e7g16/efffffffffeg",
  "20/7ffffffff7ff7g11/7g86/77g23/7fefffffeg77/7g17/7g14/7g41/7ff7g14/7g251/effeg26/eg19/",
  "eg36/eg34/eg11/eg18/eg322/eg132/eg197/6g59/6g74/7g41/7g29/7ff7g26/7g275/7g160/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g4320/"])
private noncomputable def m2 : Nat := certificateQuadGeo8R04NegXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo8R04NegXMask1
private noncomputable def m2c450 : Nat := certificateQuadGeo8R04NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R04NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R04NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R04NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R04NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R04NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R04NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R04NegXMask9
private noncomputable def m10 : Nat := (sunMask% ["g4320/"])
private noncomputable def m11 : Nat := (sunMask% ["g4320/"])
private noncomputable def m12 : Nat := certificateQuadGeo8R04NegXMask10
private noncomputable def m13 : Nat := (sunMask% ["g4320/"])
private noncomputable def m14 : Nat := certificateQuadGeo8R04NegXMask11
private noncomputable def m14c0 : Nat := certificateQuadGeo8R04NegXMask12
private noncomputable def m15 : Nat := certificateQuadGeo8R04NegXMask13
private noncomputable def m16 : Nat := certificateQuadGeo8R04NegXMask14
private noncomputable def m17 : Nat := certificateQuadGeo8R04NegXMask15
private noncomputable def m18 : Nat := certificateQuadGeo8R04NegXMask16
private noncomputable def m19 : Nat := certificateQuadGeo8R04NegXMask17
private noncomputable def m19c0 : Nat := certificateQuadGeo8R04NegXMask18
private noncomputable def m20 : Nat := (sunMask% ["g4320/"])
private noncomputable def m21 : Nat := (sunMask% ["g4320/"])
private noncomputable def m22 : Nat := (sunMask% ["g4320/"])
private noncomputable def m23 : Nat := (sunMask% ["g4320/"])
private noncomputable def m24 : Nat := certificateQuadGeo8R04NegXMask19
private noncomputable def m24c0 : Nat := certificateQuadGeo8R04NegXMask20
private noncomputable def m24c450 : Nat := certificateQuadGeo8R04NegXMask21
private noncomputable def m25 : Nat := certificateQuadGeo8R04NegXMask22
private noncomputable def m26 : Nat := (sunMask% ["g4320/"])
private noncomputable def m27 : Nat := (sunMask% ["g4320/"])
private noncomputable def m28 : Nat := (sunMask% ["g4320/"])
private noncomputable def m29 : Nat := certificateQuadGeo8R04NegXMask23
private noncomputable def m30 : Nat := certificateQuadGeo8R04NegXMask24
private noncomputable def m31 : Nat := certificateQuadGeo8R04NegXMask25
private noncomputable def m32 : Nat := certificateQuadGeo8R04NegXMask26
private noncomputable def m33 : Nat := certificateQuadGeo8R04NegXMask27
private noncomputable def m34 : Nat := certificateQuadGeo8R04NegXMask28
private noncomputable def m35 : Nat := certificateQuadGeo8R04NegXMask29
private noncomputable def m36 : Nat := (sunMask% ["g4320/"])
private noncomputable def m37 : Nat := certificateQuadGeo8R04NegXMask30
private noncomputable def m38 : Nat := (sunMask% ["g4320/"])
private noncomputable def m39 : Nat := certificateQuadGeo8R04NegXMask31
private noncomputable def m40 : Nat := certificateQuadGeo8R04NegXMask32
private noncomputable def m41 : Nat := certificateQuadGeo8R04NegXMask33
private noncomputable def m42 : Nat := certificateQuadGeo8R04NegXMask34
private noncomputable def m43 : Nat := certificateQuadGeo8R04NegXMask35
private noncomputable def m44 : Nat := certificateQuadGeo8R04NegXMask36

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9949]
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-2, 1, 1) (0, 1, 1) c1 =
  m1 := by decide +kernel
private theorem sp1 : fastSparse 24 30 m1 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [26587, 93910, 93940, 266309, 93929, 48166, 208489, 239544, 52689, 78923, 63974, 158, 301754,
    127363, 45725, 78842, 34513, 78873, 160729, 27071, 293740, 34754, 66349, 94105, 66324, 293641,
    358, 43667, 39076, 66936, 298915, 38882, 205379, 10256, 64519, 94281, 472, 269886, 198494,
    180208, 43659, 220331, 330322, 95177, 282310, 379751, 70100, 100971, 79248, 79266, 258487,
    27718, 11484, 125549, 298960, 100925, 115567, 266443, 10906, 157987, 45831, 280307, 310133,
    147121, 293815, 161277, 70196, 53594, 115644, 11942, 49549, 49381, 53562, 11117, 142761, 859,
    104219, 353848, 139363, 243528, 49120, 180243, 205649, 103199, 794, 271407, 11331, 79743,
    299100, 361411, 11194, 187740, 46053, 64105, 129769, 107149, 236155, 100958, 52918, 378785,
    28144, 80324, 124528, 104476, 108892, 198333, 282349, 286024, 311569, 115892, 71088, 66977,
    151028, 1355, 294001, 48592, 103519, 293907, 320576, 96124, 101103, 1676, 5309, 79682, 39403,
    101086, 49727, 267664, 68478, 68494, 70907, 35896, 1611, 61797, 95679, 95314, 266862, 1539,
    39133, 53788, 11998, 46701, 112296, 44811, 187051, 35188, 28506, 208837, 311097, 286163,
    260915, 12193, 61708, 1587, 1130, 71036, 127401, 71050, 42727, 11121, 11672, 290988, 1519,
    35947, 46121, 279590, 168458, 28341, 63265, 299113, 95230, 197477, 163125, 36306, 399623,
    101423, 187612, 303155, 4103, 1774, 291514, 136624, 39897, 81006, 112599, 308908, 3837,
    196507, 12374, 158974, 45460, 151086, 270789, 280408, 28959, 3991, 209114, 350419, 281491,
    52836, 101369, 294470, 311121, 229460, 177397, 72988, 302594, 208942, 211719, 221175, 38326,
    17822, 299494, 316688, 159163, 315615, 200341, 36388, 304096, 277970, 187158, 190296, 206758,
    152912, 123890, 62005, 47181, 170601, 179963, 285461, 300361, 170633, 221449, 46265, 198343,
    189313, 236427, 127053, 221469, 200056, 392629, 111572, 304164, 199833, 198499, 101279, 12720,
    253739, 170157, 303671, 3869, 325660, 82862, 14742, 81899, 255376, 169614, 222614, 71686,
    127424, 50461, 200161, 300601, 81987, 30879, 107319, 71764, 104700, 39995, 350446, 116325,
    158553, 200222, 279302, 223586, 151197, 240422, 44218, 158185, 136722, 272843, 50597, 101885,
    103727, 261310, 292469, 14300, 31094, 360503, 405706, 217835, 40816, 116888, 278111, 340897,
    193739, 163465, 205972, 144016, 67038, 125966, 211007, 181017, 209232, 188515, 55305, 46608,
    181704, 310897, 180007, 105787, 381391, 131253, 181575, 31717, 29172, 164734, 178396, 132597,
    152938, 17467, 181157, 111687, 331418, 209391, 335669, 149980, 223462, 40488, 267187, 158366,
    273264, 5624, 143721, 273645, 30614, 193844, 31954, 62076, 1871, 82815, 260094, 116046,
    267850, 80734, 127713, 66411, 200976, 223183, 303936, 320618, 1984, 67112, 71722, 96349,
    36259, 178096, 50477, 107208, 163167, 201184, 242299, 116772, 211556, 50133, 348613, 127813,
    72216, 211925, 84414, 168446, 116828, 95585, 236753, 116836, 300437, 177062, 256089, 152268,
    50676, 302367, 83155, 50702, 239865, 82561, 130735, 137173, 303270, 31249, 317676, 153186,
    259397, 118075, 140438, 151736, 151769, 72545, 3253, 261416, 291604, 309088, 72629, 280503,
    110200, 159434, 151844, 151859, 280419, 50200, 4709, 151882, 36605, 236911, 229739, 161006,
    143477, 65644, 179597, 101483, 96977, 167587, 287468, 166404, 85076, 15698, 83817, 261736,
    229969, 83829, 132367, 222680, 110303, 153416, 399640, 17301, 178201, 55384, 118136, 281696,
    17412, 378141, 262217, 205799, 125429, 186062, 124771, 178806, 30506, 63798, 153003]
private theorem eq2c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [82773, 233982, 201512, 31933, 5223, 267216, 354834, 206209, 348705, 193528, 195280, 3909,
    39949, 402525, 4027, 312895, 28976, 43113, 286673, 105378, 322601, 320697, 243835, 196623,
    101454, 189776, 152356, 205985, 337879, 15340, 4433, 201252, 357830, 84903, 171186, 67048,
    126290, 98058, 365466, 178341, 272952, 67519, 250694, 261711, 331669, 55977, 144185, 320081,
    108084, 273517, 309051, 85143, 123780, 41211, 279406, 153481, 152906, 317735, 278234, 62494,
    261880, 139544, 116571, 97213, 247217, 97294, 421506, 368584, 273711, 421530, 421542, 381588,
    118207, 348799, 147934, 310541, 379461, 421554, 400668, 288403, 362324, 421573, 190706,
    247244, 262515, 352073, 331751, 32061, 368920, 310325, 392157, 362393, 390393, 149476, 262561,
    357721, 124822, 392716, 312281, 421595, 110433, 320487, 220881, 421600, 249015, 105998,
    305351, 409973, 295555, 295575, 390363, 305371, 322987, 206905, 255346, 421619, 86602, 365718,
    355524, 317936, 6182, 249066, 274308, 356900, 234103, 213413, 295655, 290426, 133438, 247382,
    382707, 148212, 309606, 288760, 400176, 335973, 373639, 402053, 202367, 202399, 207055,
    202452, 242869, 421645, 207106, 321477, 244995, 224171, 367525, 209988, 332131, 305857,
    350293, 139699, 352422, 355702, 138158, 182695, 365884, 404286, 332218, 416392, 32484, 102496,
    87613, 309654, 207254, 358199, 6861, 421650, 381899, 306017, 370814, 287072, 408589, 172201,
    421677, 219130, 219144, 263623, 172235, 321197, 421681, 87888, 235049, 392191, 74838, 292669,
    214285, 236196, 411828, 397949, 230976, 391478, 227268, 381956, 372022, 275118, 75339, 332384,
    359884, 332471, 316409, 21233, 253315, 340435, 306369, 7532, 398900, 115312, 214614, 125013,
    368749, 421696, 224908, 421712, 421741, 224957, 418349, 119889, 345334, 296738, 318397,
    275515, 318445, 402416, 192273, 264097, 348212, 396170, 235330, 166130, 264216, 51498, 354711,
    418446, 360749, 421746, 38656, 411504, 279452, 313904, 264283, 421761, 194857, 385261, 120253,
    106485, 173465, 317378, 421781, 411082, 89786, 314040, 22786, 155290, 364082, 324235, 339183,
    248097, 228753, 413270, 376745, 414389, 366185, 120671, 284025, 192702, 402922, 246040,
    376773, 281809, 37206, 414449, 410383, 155711, 336540, 197127, 339816, 366248, 243285, 284088,
    269248, 59832, 410385, 222158, 243063, 161712, 199335, 346236, 77070, 421799, 347615, 349493,
    409165, 259661, 360067, 350317, 9120, 90759, 9227, 69172, 199149, 366413, 421815, 234471,
    349572, 349603, 9398, 9445, 321106, 421828, 310042, 321822, 351589, 401563, 386604, 421842,
    381501, 393321, 278656, 349696, 248784, 401568, 318748, 276555, 370226, 361135, 418318,
    320538, 343649, 99816, 321579, 264890, 184841, 403584, 399946, 289695, 276671, 99878, 276677,
    166707, 9595, 24243, 60590, 216168, 404568, 69305, 179899, 9744, 99994, 297773, 386383,
    404621, 184938, 336842, 77376, 347836, 311966, 395477, 249268, 106693, 125397, 400009, 411657,
    284214, 232615, 156739, 156758, 77696, 350704, 292001, 331466, 141484, 47870, 278782, 375120,
    315487, 421869, 397342, 188020, 421886, 413401, 383378, 111170, 216974, 25621, 100196, 92908,
    258179, 92927, 359127, 265803, 279021, 404765, 405606, 260046, 175306, 269543, 185517, 34078,
    387987, 346023, 175353, 374558, 111212, 389526, 122540, 93238, 377509, 122549, 234894, 395526,
    325548, 401899, 267592, 330779, 34201, 61277, 175465, 52457, 93334, 380982, 350794, 319260,
    242802, 227702, 149845, 34223, 135947, 266094, 122785, 391279, 334569, 210658, 122855, 308759,
    327017, 78577, 93745, 421902, 127241, 185658, 325610, 68203, 122982, 279200, 373476, 129126,
    399610]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1,
  1) c2c450 = m2c450 := by decide +kernel
private noncomputable def c2c900 : List Nat := [396376,421912,353824]
private theorem eq2c900 : m2c450 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1,
  1) c2c900 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1)
  ((c2c0 ++ c2c450) ++ c2c900) = m2 := (fastChain (fastChain eq2c0 eq2c450) eq2c900)
private noncomputable def c3 : List Nat :=
  [69607, 34330, 260652, 63134, 45177, 169437, 199453, 282289, 69734, 233536, 205443, 107034,
    79110, 128542, 37669, 169409, 266337, 161299, 78806, 93989, 247943, 27024, 10084, 382, 27012,
    79123, 61583, 10439, 79162, 107012, 232, 69933, 108273, 267992, 78862, 27170, 27118, 279243,
    10039, 78970, 180191, 188229, 49430, 338053, 235447, 37782, 268034, 27374, 376003, 331591,
    254642, 79598, 308890, 169440, 95035, 147136, 11573, 303898, 149893, 129719, 79776, 70497,
    301785, 94814, 53392, 26769, 45909, 178765, 79932, 160694, 107965, 35109, 128548, 221997,
    303815, 53569, 95484, 80497, 188390, 80477, 268158, 49491, 28013, 268053, 158255, 220358,
    235280, 272408, 80207, 357149, 1366, 46240, 140026, 29278, 43945, 104613, 279285, 64670,
    240978, 115921, 95498, 150835, 310438, 49933, 70628, 11977, 35231, 208820, 260904, 2904,
    272628, 70811, 150858, 1425, 70821, 48957, 198644, 294150, 112609, 97400, 125721, 123567,
    42906, 95570, 243985, 116349, 29730, 73064, 330799, 169955, 143991, 84809, 65555, 241011,
    51131, 15976, 250708, 222701, 284788, 124571, 38089, 80570, 80608, 96100, 294037, 79953,
    95546, 28715, 11525, 29306, 270057, 193519, 69399, 255649, 81673, 149134, 170684, 266713,
    314951, 229403, 286830, 310178, 320073, 71255, 72919, 209083, 316684, 4015, 268171, 317596,
    160840, 13084, 375673, 292885, 101393, 71399, 290145, 82993, 247690, 233705, 147624, 250407,
    72197, 272502, 162081, 73239, 14378, 14385, 85616, 46926, 294330, 312747, 131986, 14452,
    402433, 117794, 125904, 161585, 201281, 105047, 304829, 150100, 170435, 175963, 151804, 4671,
    69050, 85718, 103798, 187143, 212400, 171020, 54676, 271568, 200617, 334359, 211178, 39828,
    363957, 304366, 382981, 17607, 235509, 302568, 124798, 141051, 273658, 322826, 116592, 129965,
    1625, 80444, 158927, 64932, 147432, 42985, 312866, 294278, 254894, 96184, 116109, 81712,
    30806, 104814, 81796, 71129, 377324, 2618, 81200, 364390, 71217, 250640, 74290, 44158, 158516,
    2061, 109694, 241222, 96453, 81365, 112357, 95838, 222054, 272810, 282119, 304040, 82419,
    181279, 130026, 67458, 82466, 96651, 168591, 322743, 73261, 340966, 221389, 280106, 311615,
    303249, 50705, 278120, 67211, 252878, 186012, 250684, 73845, 31452, 221219, 35729, 230048,
    374451, 236937, 171003, 190276, 290056, 126354, 304965, 48681, 85401, 36822, 193642, 316190,
    17595, 85447, 147873, 41302, 158872, 159563, 262303, 309260, 84303, 18202, 309279, 353874,
    196705, 86033, 190754, 273941, 190813, 190818, 378878, 44914, 213286, 391229, 145253, 19045,
    372452, 133382, 369177, 259808, 415787, 110580, 401133, 230680, 319735, 260124, 138918,
    251491, 245090, 421924, 332242, 421950, 287578, 274843, 43395, 288909, 371986, 312421, 293158,
    187887, 418403, 164969, 296519, 390341, 251854, 88536, 380619, 334739, 281743, 421958, 173059,
    360363, 173076, 291914, 369301, 275697, 33200, 215006, 215008, 257196, 8228, 403412, 412770,
    99293, 410309, 398330, 197067, 324187, 421976, 237960, 366127, 99346, 406207, 89878, 314070,
    421992, 347362, 306998, 276128, 23330, 76876, 418303, 378012, 219537, 47745, 174446, 178733,
    312592, 225549, 401607, 156465, 91412, 197427, 174540, 297674, 372379, 314331, 370308, 411640,
    307850, 168843, 51841, 318879, 259138, 146876, 42473, 401865, 135681, 384466, 414714, 401908,
    363769, 100474, 217362, 354925, 26341, 217378, 124349, 357126, 375686, 302950]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [48110, 102993, 37526, 266330, 69658, 157774, 124465, 26818, 107813, 38929, 169404, 43787,
    100819, 129704, 285439, 64454, 27237, 260680, 115391, 34921, 70010, 69753, 26910, 27709,
    249496, 10772, 63179, 70157, 293837, 69990, 104327, 199514, 104253, 163720, 260966, 10330,
    37769, 199391, 49274, 54020, 63625, 189506, 157882, 79184, 272035, 196082, 39880, 271381,
    27766, 44594, 11152, 37875, 10931, 70957, 158118, 52902, 163770, 61626, 13437, 169671, 294452,
    235311, 54580, 107420, 319416, 171031, 334925, 80485, 293948, 80094, 377862, 266639, 147218,
    62105, 36014, 48918, 104765, 39646, 1799, 158423, 3749, 96153, 269971, 117360, 12628, 130346,
    189999, 142906, 65295, 252807, 285489, 169186, 112435, 54159, 159097, 44167, 209500, 151181,
    96466, 54169, 104935, 29801, 73051, 36435, 168593, 16535, 180908, 339711, 313119, 304510,
    380026, 144300, 29110, 368899, 405725, 309246, 250724, 14646, 210793, 261484, 109604, 248618,
    46230, 131448, 153571, 340099, 159572, 5242, 86504, 310354, 65860, 133691, 305685, 333883,
    410976, 98876, 422001, 245084, 372287, 146212, 409087, 331214, 377974, 332954, 120650, 422031,
    280628, 418998, 59872, 59928, 33587, 292870, 276572, 91397, 236254, 400761, 265041, 259537,
    9819, 340393, 225638, 77468, 385864, 408209, 397429, 374514, 205083, 78734, 26562, 239520]
private theorem eq4 : m3 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [285613, 38766, 34396, 43554, 48801, 52558, 157774, 68222, 107787, 34383, 208654, 150264, 27787,
    199413, 166768, 100705, 10128, 124473, 139305, 26818, 49509, 64454, 107002, 104055, 49245,
    70010, 303804, 34641, 293771, 186671, 63625, 94544, 163720, 103035, 10772, 45944, 260966,
    63179, 79184, 717, 28322, 293963, 287372, 226821, 70157, 280765, 272035, 268222, 80094, 36028,
    103391, 208243, 125209, 236747, 408405, 210882, 100980, 70938, 140313, 101577, 72795, 63210,
    3724, 205874, 163770, 11461, 325017, 325027, 294318, 167101, 116387, 12558, 71498, 118089,
    105660, 309232, 84111, 218480, 138861, 338209, 70582, 52809, 12236, 44053, 44078, 28549, 1204,
    260860, 150702, 96155, 200771, 80651, 2450, 199808, 112935, 46281, 142872, 103579, 178241,
    261137, 151267, 54846, 340633, 29608, 250250, 236099, 113053, 169667, 116306, 82139, 54445,
    239819, 223605, 4064, 143109, 81512, 270915, 52754, 237099, 131579, 143182, 36435, 178962,
    112725, 294565, 16615, 130855, 36555, 65527, 339711, 201270, 180715, 125987, 139488, 51038,
    168635, 113343, 364965, 29110, 29131, 368899, 85276, 273572, 31745, 16047, 30422, 16074,
    50290, 105817, 131365, 46230, 17707, 252976, 350942, 340683, 85985, 368379, 242946, 124039,
    162446, 128042, 291788, 275152, 379951, 172579, 275204, 369312, 368725, 395330, 173039,
    397044, 257160, 422034, 390102, 22584, 219387, 409087, 120650, 334043, 418998, 215616, 59872,
    307590, 219567, 24422, 359486, 187026, 124275, 174861, 399374, 397429, 234981]
private theorem eq5 : m3 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [48110, 285613, 102993, 34396, 37526, 38766, 34383, 157774, 150264, 66901, 48820, 49509, 129704,
    208654, 26818, 100819, 10128, 27127, 70010, 26910, 10772, 69753, 115403, 34427, 10330, 109202,
    37769, 124465, 104327, 163720, 166768, 271381, 63625, 287372, 189506, 226821, 103035, 101577,
    80452, 161360, 167101, 171031, 140313, 196082, 198627, 158423, 52902, 61626, 11461, 169671,
    285509, 294318, 116387, 125819, 12558, 54580, 107420, 250724, 14646, 210793, 84111, 194365,
    80485, 100980, 69451, 12236, 125696, 37875, 136928, 10931, 44053, 70957, 266639, 147218,
    28369, 28549, 1204, 103391, 63210, 266485, 205874, 11610, 3749, 96153, 148981, 200771, 304184,
    38007, 325017, 142873, 103579, 159097, 54445, 117444, 201128, 239819, 268551, 130067, 36435,
    170231, 97788, 15150, 228272, 17924, 187168, 383535, 339711, 201270, 313119, 380026, 319408,
    364965, 368899, 273572, 309232, 16020, 16074, 50290, 109604, 218480, 46230, 5242, 74164,
    127686, 340683, 105926, 18922, 86504, 368379, 372620, 258696, 126522, 124039, 422056, 331214,
    324311, 332954, 120650, 334043, 422031, 59872, 411607, 307590, 400761, 314406, 340393, 385864,
    204715, 397429, 302997]
private theorem eq6 : m3 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [48114, 34396, 43554, 69662, 52558, 48801, 26684, 107787, 38929, 34383, 243503, 124473, 94249,
    52581, 100705, 64454, 69753, 114846, 115391, 26711, 34921, 27237, 104055, 69990, 34641,
    293771, 94023, 260680, 186643, 208243, 63167, 199514, 189113, 70157, 163720, 260966, 63179,
    45814, 717, 136217, 157882, 272035, 111843, 208703, 189506, 42598, 280765, 80094, 28322,
    101577, 36014, 53749, 3724, 14935, 248618, 79184, 103360, 80485, 293948, 43902, 70969, 44074,
    72795, 28549, 104765, 101631, 163770, 104572, 3749, 12628, 130346, 294318, 54445, 201128,
    170755, 112745, 113202, 85276, 171031, 279419, 309232, 288243, 30422, 210793, 159541, 138861,
    295087, 350943, 64160, 71513, 44053, 266639, 49614, 48918, 1799, 150702, 220449, 375263,
    140219, 220794, 325017, 178241, 261516, 116689, 151267, 54846, 280905, 49175, 236099, 340943,
    54343, 199850, 169186, 54159, 299452, 186926, 151228, 360434, 29801, 270915, 229694, 65525,
    339711, 180715, 125987, 139488, 105660, 51038, 218439, 111669, 29110, 16074, 131365, 260626,
    17634, 46230, 105247, 159595, 5242, 348739, 17746, 340683, 190720, 18327, 310354, 133691,
    422072, 251390, 383769, 219037, 202617, 230782, 224239, 134019, 230970, 291788, 369312,
    380601, 381077, 257069, 368762, 398946, 22584, 231858, 409087, 409106, 168046, 120650, 280628,
    418998, 234411, 373138, 384166, 91397, 99918, 187026, 77468, 124275, 333566, 374514, 204837,
    234981, 26562, 239520]
private theorem eq7 : m3 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [21, 315678, 34383, 166768, 34396, 26637, 48805, 52558, 38934, 100705, 187, 68222, 280293,
    10324, 150264, 115389, 107038, 52581, 208654, 64035, 37669, 107787, 49245, 78806, 27118,
    107012, 161223, 45177, 69705, 10128, 199413, 111821, 49509, 232, 34444, 94166, 267992, 79123,
    68305, 124473, 27220, 10157, 26922, 48155, 26940, 139305, 293771, 34472, 69834, 26769, 64153,
    70010, 45875, 28167, 308884, 34641, 34730, 842, 301785, 94878, 136217, 205614, 169440, 291477,
    45944, 94548, 311050, 10832, 10772, 210882, 63625, 208703, 271373, 208133, 3724, 94814,
    150702, 303815, 220356, 79904, 68320, 11461, 106960, 45788, 249491, 64670, 268222, 70501,
    188390, 199769, 198627, 42598, 35414, 70531, 268465, 1204, 293963, 112033, 71927, 95467,
    294027, 30716, 80608, 158255, 49614, 72795, 208820, 208243, 29306, 63210, 272187, 52953,
    364390, 249729, 209130, 35352, 290145, 228206, 210988, 116387, 360434, 83615, 15976, 288348,
    309232, 14670, 70582, 53972, 39513, 1366, 240978, 70938, 52809, 150858, 35109, 44078, 36028,
    103391, 255580, 200771, 142872, 125721, 193670, 175865, 200121, 71217, 354747, 29608, 408405,
    344109, 236099, 159082, 38019, 294318, 294255, 189238, 375673, 261369, 4064, 226821, 82993,
    123660, 71498, 52754, 161576, 309086, 36555, 161585, 105047, 118089, 132045, 206020, 200469,
    151776, 288320, 105660, 17024, 243182, 113343, 170463, 3472, 30279, 85100, 319511, 364965,
    255979, 176969, 211176, 16074, 161619, 30542, 17707, 149383, 223523, 103488, 64160, 68371,
    96100, 140313, 44053, 101577, 80360, 310438, 49623, 11839, 123527, 167012, 44110, 176009,
    3742, 1239, 220451, 66431, 312866, 294278, 96155, 61829, 81673, 177385, 116109, 375425, 80651,
    270770, 209035, 112935, 236747, 208868, 140074, 229403, 38007, 46281, 46792, 354413, 286830,
    54846, 112978, 310178, 2618, 198362, 211801, 253904, 2662, 67131, 261540, 72919, 288175,
    161871, 54159, 68436, 268171, 160840, 13084, 272770, 54445, 29730, 28963, 383511, 272831,
    136709, 38344, 164199, 96594, 12528, 12558, 130067, 72197, 272502, 130855, 252878, 65525,
    339711, 125904, 304508, 125987, 15458, 139488, 55857, 168635, 408416, 338167, 55247, 209283,
    83674, 4873, 200560, 140942, 331715, 313026, 261432, 18048, 312912, 36731, 333772, 29106,
    85276, 273572, 190276, 83930, 175990, 181591, 144444, 254664, 50290, 85846, 73998, 194325,
    131365, 218480, 5057, 17634, 17656, 143688, 201500, 105247, 338209, 200761, 261488, 149400,
    340683, 237029, 209731, 213286, 322953, 244627, 368379, 413035, 145253, 242946, 422095,
    141375, 202617, 375653, 198957, 146172, 219063, 253754, 103917, 38623, 187885, 346351, 88358,
    278338, 296519, 275160, 379951, 335291, 119609, 172579, 32798, 321203, 395223, 75529, 275204,
    88536, 369312, 32907, 119649, 347074, 395330, 275475, 173039, 320955, 306629, 415767, 192249,
    257160, 422034, 33200, 214895, 275739, 165233, 407292, 178515, 275883, 334043, 76834, 68013,
    59872, 289522, 264608, 174163, 174178, 195137, 301224, 328928, 176545, 203983, 342417, 24088,
    342479, 387473, 380941, 399264, 179857, 24422, 385292, 307850, 156643, 403665, 409589, 168853,
    176697, 157156, 185390, 34045, 383482, 330851, 204946, 405326, 61332]
private theorem eq8 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [69607, 285613, 43554, 61583, 26880, 260652, 38766, 157774, 27024, 78862, 233536, 139068, 79031,
    79598, 37782, 27170, 43636, 268053, 63179, 180193, 163720, 169409, 103035, 317547, 189527,
    35311, 11952, 260966, 382, 27374, 79932, 217497, 107965, 163881, 95035, 115957, 39751, 131986,
    117794, 85718, 1283, 294037, 35223, 43945, 49933, 104613, 11525, 266485, 149893, 193519,
    375263, 293662, 71639, 250250, 109694, 116306, 82139, 14935, 164130, 115988, 240500, 171020,
    397869, 164764, 39828, 363957, 72763, 260124, 21163, 75517, 58760, 173076, 340232, 156465,
    347822]
private theorem eq9 : m8 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9949]
private theorem eq10 : m8 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -7, -7) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9949]
private theorem eq11 : m8 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -5, -7) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [48101, 100610, 43554, 38771, 27024, 10002, 266331, 69662, 233536, 61583, 34671, 10273, 266383,
    10121, 382, 79932, 139068, 459, 79031, 79184, 199570, 229267, 124525, 351557, 158200, 70969,
    299013, 180386, 311496, 15598, 63179, 94847, 70157, 53943, 44017, 161418, 294037, 35223,
    35985, 163881, 280362, 375263, 293218, 81682, 294167, 2053, 199850, 201099, 151228, 14935,
    147384, 117794, 229964, 170434, 51041, 240500, 240436, 241077, 39828, 369631, 213360, 146027,
    260124, 224239, 156465, 347822, 377163]
private theorem eq12 : m8 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -7, -5) (0, 1, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [9949]
private theorem eq13 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, -1, -3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [69607, 48114, 34396, 43554, 48805, 52558, 69662, 114846, 100705, 107787, 280295, 78806, 69730,
    282289, 139068, 52581, 37669, 45177, 161299, 10084, 27024, 94010, 27118, 124473, 10121, 69929,
    233536, 94023, 61583, 27290, 108277, 27787, 64454, 34641, 382, 27220, 63179, 139305, 129719,
    293771, 157882, 107012, 27170, 26769, 48155, 136217, 63167, 232, 79123, 10039, 104055, 267992,
    195800, 79598, 310708, 268034, 27374, 178765, 100868, 80469, 136363, 180303, 53392, 169440,
    100943, 260966, 314920, 268158, 80059, 45909, 68364, 160694, 70501, 293963, 279285, 104572,
    150702, 42598, 69834, 45814, 53569, 208703, 70157, 94981, 280765, 10820, 103488, 272035,
    268222, 104613, 189230, 303815, 717, 210882, 37769, 80094, 140026, 49614, 208243, 3724,
    220356, 64670, 267656, 294037, 35109, 163881, 79184, 103360, 1366, 240978, 35231, 70811,
    44074, 43945, 49933, 169598, 123527, 188390, 28549, 28715, 288348, 161418, 115921, 28322,
    140313, 70969, 1625, 310438, 158255, 11839, 299013, 1204, 158927, 163774, 96155, 180533,
    325017, 46281, 125721, 160890, 236099, 54343, 199850, 243985, 82069, 268171, 178060, 2904,
    96466, 290145, 54445, 167101, 73064, 188461, 189748, 14385, 143991, 140969, 98266, 309232,
    200761, 95467, 70582, 293938, 38089, 129965, 96100, 101577, 94610, 49623, 72795, 53749,
    167012, 29306, 147432, 1239, 255649, 96184, 375263, 130346, 293218, 81043, 266713, 229403,
    178241, 54846, 368886, 112978, 2618, 71639, 320644, 408405, 2650, 2662, 250250, 112662,
    170161, 113025, 72919, 161871, 2061, 54159, 294318, 317596, 375673, 116349, 371538, 186926,
    180375, 29730, 151228, 97593, 360434, 14935, 164130, 28963, 29801, 136709, 130461, 140348,
    29832, 71498, 272502, 299249, 143881, 180891, 273046, 190074, 284769, 294565, 317106, 340919,
    164559, 131986, 105047, 83615, 170896, 105660, 374451, 218439, 124983, 208531, 241011, 85276,
    211143, 303208, 15976, 279419, 397869, 209705, 16047, 16074, 39828, 235509, 138861, 295087,
    149383, 5242, 350943, 116592, 340683, 30690, 64160, 71513, 294027, 64932, 220449, 42985,
    375425, 112935, 140074, 142872, 71129, 151267, 71217, 340633, 168485, 201600, 3934, 223216,
    340943, 113053, 209083, 68647, 280121, 294255, 13084, 242412, 95838, 223605, 163625, 73011,
    152151, 82419, 233705, 312849, 284725, 82466, 96651, 270915, 52754, 310893, 167130, 299534,
    112725, 229694, 312974, 124712, 85616, 46926, 112745, 50705, 107406, 278135, 53050, 113202,
    186012, 291034, 65525, 339711, 339854, 125904, 73754, 180715, 140451, 125987, 65555, 139488,
    51021, 4671, 221219, 51038, 113343, 113360, 240500, 111669, 29110, 190276, 83930, 236954,
    369277, 181591, 144444, 164764, 303303, 126354, 30422, 85401, 36822, 17593, 85447, 131365,
    137649, 17634, 140562, 105247, 149400, 228129, 422098, 98442, 190720, 327424, 273937, 310354,
    300874, 422127, 422132, 332015, 344711, 288775, 98780, 319712, 422148, 355660, 224079, 146027,
    327691, 418215, 274616, 260124, 383769, 352402, 323296, 375653, 245090, 202686, 219063,
    224239, 153660, 363876, 312402, 368951, 376423, 364509, 387732, 43395, 182933, 164863, 44949,
    291788, 51302, 293158, 164969, 296519, 275160, 177110, 21163, 88493, 172579, 275204, 369843,
    345096, 369312, 380601, 334739, 281743, 275475, 192249, 257160, 422034, 203195, 183697, 33200,
    275739, 258927, 306768, 411887, 22584, 412770, 128175, 377381, 421976, 301110, 366127, 89878,
    382138, 314070, 421992, 168046, 120650, 276128, 328928, 422170, 342479, 219567, 387473,
    156465, 216083, 232411, 24422]
private theorem eq14c0 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, -3, -1) (0, 1, 1)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [77178, 347822, 187026, 307850, 342522, 377468, 124275, 77757, 276961, 354129, 422176, 135647,
    333566, 42477, 135681, 384466, 204837, 409933, 205087, 277675, 363769, 354925, 234981, 284512,
    399593, 284568]
private theorem eq14c450 : m14c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, -3, -1) (0, 1,
  1) c14c450 = m14 := by decide +kernel
private theorem eq14 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, -3, -1) (0, 1, 1)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat :=
  [34330, 26637, 10002, 66778, 78781, 10128, 266331, 205443, 10357, 69990, 107034, 27012, 247943,
    78862, 317548, 161254, 26711, 338053, 169409, 376003, 221997, 79166, 36014, 27245, 312128,
    199608, 95027, 166011, 285439, 78970, 128548, 189506, 37782, 53814, 27613, 279575, 35985,
    107965, 104765, 208820, 3749, 69705, 254642, 11006, 299063, 95631, 63321, 101631, 272408,
    319323, 180386, 42906, 113012, 288175, 160840, 81365, 330799, 212216, 170435, 248618, 80570,
    1425, 48957, 95546, 227850, 53911, 260904, 109356, 12628, 140219, 220794, 261516, 13644,
    280905, 205946, 241222, 127788, 13102, 82238, 169953, 162081, 43143, 378835, 102051, 5435,
    161585, 54654, 31332, 35729, 230048, 236937, 126034, 381659, 84069, 327353, 103850, 143688,
    159595, 348739, 310941, 263308, 240475, 251491, 422205, 312421, 339713, 313706, 422213,
    384642, 257069, 421958, 368762, 413243, 398946, 296814, 323973, 8228, 403412, 231858, 409087,
    237960, 280628, 234411, 373208, 422227, 114730, 405326]
private theorem eq15 : m14 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -5, -1) (0, 1, 1)
  c15 = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [48101, 102998, 315678, 26637, 10002, 66778, 38771, 266331, 37521, 10128, 69746, 150264, 100820,
    27012, 49245, 208654, 10304, 34671, 187, 107038, 64035, 10832, 312128, 27245, 26922, 247943,
    199413, 271373, 287372, 94548, 11461, 43624, 249491, 10772, 63321, 208820, 45944, 176929,
    249729, 69705, 30716, 199769, 319323, 109356, 205946, 205614, 53972, 44017, 35414, 35882,
    150708, 35985, 11059, 124525, 48957, 284661, 44110, 63210, 280362, 222183, 180386, 12628,
    116109, 208868, 211826, 241222, 383511, 117468, 309086, 170871, 161585, 229964, 170434,
    140849, 334199, 148709, 17707, 261488, 63535, 352341, 263308, 202617, 253754, 103917, 155241,
    347329, 173647, 373208, 301251]
private theorem eq16 : m14 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -7, -3) (0, 1, 1)
  c16 = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [26637, 10002, 66778, 260652, 38766, 34383, 10128, 10157, 205443, 199413, 208654, 150264,
    107034, 64035, 78862, 27012, 49245, 338053, 169409, 70010, 186671, 188229, 287372, 78970,
    37782, 94548, 181, 254642, 271373, 44017, 107965, 63625, 95035, 128548, 45944, 11952, 11461,
    308884, 11006, 79932, 249491, 208820, 280362, 235280, 10772, 35414, 199769, 294278, 29608,
    116387, 209189, 170435, 17707, 205614, 1267, 1425, 48957, 101631, 103391, 95546, 70628, 63210,
    222183, 260904, 116109, 261518, 261137, 310178, 222629, 241222, 160840, 82238, 13139, 116409,
    12558, 130067, 72197, 237099, 309006, 140676, 17900, 161585, 112828, 190479, 368899, 31745,
    147849, 143688, 201500, 261488, 322826, 145253, 372452, 202617, 253754, 379930, 422205,
    288909, 312421, 281124, 379951, 332700, 395330, 407292, 403412, 219387, 409087, 347329,
    173643, 373208, 422227, 307590, 414988, 385292, 405326, 414714]
private theorem eq17 : m14 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -5, -3) (0, 1, 1)
  c17 = m17 := by decide +kernel
private theorem sp17 : fastSparse 24 30 m17 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [48101, 102998, 26637, 10002, 26702, 66778, 34330, 34340, 10324, 78781, 69746, 37521, 43606,
    100820, 317548, 69705, 34671, 107038, 247943, 27708, 166011, 285439, 26922, 312128, 53814,
    27245, 267635, 45944, 176929, 249729, 69990, 299063, 150716, 147219, 1425, 127412, 199608,
    319323, 205946, 286215, 330799, 196661, 136902, 131503, 10357, 45218, 35985, 124525, 150764,
    104765, 284661, 222183, 53911, 260904, 109356, 180386, 12628, 288048, 149143, 211826, 201086,
    13102, 38344, 110063, 117468, 268346, 170435, 140857, 230048, 334199, 236937, 311675, 248618,
    201480, 112901, 352341, 336018, 263308, 240475, 251491, 173643, 280628, 234411, 193209,
    380941, 114730, 243107, 26341]
private theorem eq18 : m14 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -7, -1) (0, 1, 1)
  c18 = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [48110, 26587, 93910, 9962, 37526, 63134, 260652, 100819, 63974, 37651, 39076, 205443, 27127,
    161299, 79175, 129704, 64465, 26910, 34427, 169437, 293740, 199453, 247943, 79123, 93989,
    34764, 64146, 382, 34472, 10246, 10330, 108273, 69933, 27904, 142728, 157915, 330954, 103267,
    175745, 103199, 10772, 322433, 208139, 330322, 95177, 27709, 293837, 45750, 95035, 314939,
    300292, 107149, 236155, 195812, 79554, 247826, 95078, 28013, 27766, 409798, 79886, 303858,
    311068, 285698, 61626, 63625, 114824, 61708, 12240, 44778, 70628, 95484, 69451, 147218,
    227851, 71050, 44053, 320576, 46240, 80444, 49909, 158423, 35896, 1267, 294037, 11525, 52902,
    147432, 37875, 269900, 299115, 95546, 260886, 158944, 161491, 136928, 1505, 28405, 48957,
    208820, 54020, 124615, 286163, 287242, 70957, 29278, 107965, 62105, 71036, 199776, 293907,
    1521, 70497, 142189, 70821, 316684, 361566, 338237, 255720, 116387, 3024, 82993, 104935,
    128872, 82397, 128656, 272817, 147624, 127004, 129335, 299232, 103713, 169955, 110080, 168562,
    72197, 304096, 35390, 294278, 81620, 304119, 130307, 3837, 13543, 303669, 38007, 46784,
    142853, 35580, 169671, 3991, 68438, 177349, 294452, 71341, 82955, 82139, 186703, 13080, 95807,
    72988, 201128, 261224, 235311, 268551, 136681, 223627, 304048, 109735, 140165, 211556, 72108,
    250312, 73125, 14300, 42985, 380106, 189638, 392629, 142222, 280408, 101393, 71391, 239819,
    312895, 54518, 269606, 299478, 317605, 242299, 123369, 315615, 36420, 170741, 272909, 229123,
    340966, 117996, 29921, 273044, 127095, 312747, 137181, 113151, 31249, 46210, 360517, 113247,
    162279, 270932, 290198, 30065, 368573, 65602, 36574, 45539, 85718, 131225, 278038, 105787,
    346075, 131253, 190308, 98283, 190546, 309246, 334359, 250724, 147543, 31796, 304965, 181736,
    193642, 17577, 178806, 50334, 158366, 206167, 334925, 178402, 262303, 84273, 97243, 2362,
    69399, 112586, 198345, 81673, 236427, 116109, 40616, 81712, 222734, 400376, 337982, 340655,
    239798, 160920, 170198, 46422, 272868, 67458, 116828, 44869, 40179, 40198, 193705, 143182,
    36435, 294764, 239673, 84458, 180853, 131653, 194126, 341097, 181353, 243835, 72341, 82530,
    190065, 278120, 290911, 261998, 300448, 107420, 15150, 143935, 220549, 187168, 67211, 383535,
    65223, 273112, 139486, 161603, 201270, 180735, 105575, 30113, 16955, 304510, 83585, 72629,
    14529, 390691, 151804, 380026, 35729, 5566, 365466, 320183, 105116, 15598, 248640, 222076,
    3335, 166389, 198175, 320081, 270604, 273513, 218119, 179615, 166404, 187517, 66857, 85166,
    36763, 218134, 187143, 212400, 85227, 281631, 399640, 361658, 47049, 83895, 226953, 171031,
    17406, 416294, 132468, 131297, 16020, 208553, 149339, 187551, 139546, 270817, 55495, 117275,
    363957, 260626, 5084, 193828, 164425, 82773, 158872, 5175, 72743, 322826, 350942, 97203,
    309260, 112892, 149134, 344219, 64840, 142873, 236404, 73239, 117627, 273067, 250476, 161576,
    151833, 108443, 195697, 295045, 55255, 229758, 218373, 4873, 188545, 132179, 132308, 190454,
    313125, 348702, 85793, 261728, 312912, 222680, 187132, 279406, 131284, 143629, 31717, 211033,
    290056, 101488, 320727, 137594, 304983, 105836, 248073, 286996, 295109, 85929, 421542, 32042,
    221511, 147934, 353874, 310541, 230110, 417685, 407974, 390744, 194413, 190754, 355419,
    190839, 319616, 105926, 234043, 372620, 391229, 113908, 422247, 254543, 19045, 86675, 6149,
    241464, 244731, 376237, 262882, 213428, 415088, 402265, 65860, 422259, 271756, 213723, 351196,
    258696, 145800, 124039]
private theorem eq19c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [237748, 422056, 398762, 133691, 19922, 318039, 415359, 355671, 207079, 389207, 256516, 398784,
    422280, 354859, 309627, 148277, 245015, 254763, 332131, 274641, 126580, 207141, 111471,
    350542, 146196, 118905, 332242, 323370, 20425, 41572, 358176, 422303, 106232, 325915, 354696,
    20509, 422306, 422334, 402840, 306834, 173465, 245779, 398330, 197067, 89835, 314059, 398059,
    167932, 406207, 89878, 391853, 178565, 366157, 168766, 409106, 347362, 392306, 228737, 41890,
    332954, 319822, 366185, 336466, 120958, 246042, 376773, 240153, 231941, 278561, 375718,
    215573, 422349, 192734, 422031, 231983, 410383, 192828, 336540, 197127, 422363, 370068,
    198072, 222158, 155912, 342281, 240164, 358765, 77036, 374052, 156029, 360067, 411966, 307296,
    203655, 297330, 366388, 90802, 278617, 412816, 422373, 368013, 276447, 422397, 346518, 398387,
    320375, 422412, 221816, 395644, 264797, 9474, 91044, 232177, 232204, 23878, 60197, 312567,
    292860, 422421, 422435, 225343, 418303, 193070, 333137, 121246, 219537, 361875, 290565,
    342432, 418048, 264879, 232321, 343649, 349744, 24190, 99816, 343846, 403598, 216079, 312592,
    329042, 9521, 99878, 62783, 248465, 177829, 156490, 174530, 339578, 216156, 174572, 69305,
    99994, 372104, 333247, 121713, 361193, 404621, 42074, 340393, 310089, 419601, 265134, 387419,
    326192, 301251, 265183, 146292, 42104, 24642, 128378, 255282, 318879, 24767, 301275, 134333,
    281980, 146353, 249353, 411178, 121951, 229217, 402204, 160241, 122231, 232868, 371825,
    377021, 204477, 33877, 62859, 333347, 422458, 378612, 175131, 249404, 314616, 92743, 422476,
    252558, 260001, 284428, 238973, 324781, 135165, 278949, 185363, 357101, 289854, 138478,
    404765, 405606, 315545, 146772, 316985, 176735, 422481, 285958, 382554, 138525, 363664,
    321948, 290763, 351461, 111189, 146830, 363689, 401850, 269567, 139004, 239167, 175334, 64337,
    93155, 249452, 25958, 149793, 279057, 384466, 327002, 61277, 331578, 122664, 234907, 277605,
    422504, 93595, 205117, 391139, 422516, 266128, 93681, 100478, 142658, 26282, 122855, 122876,
    26341, 217378, 308757, 26353, 239438, 227737, 61491, 217432, 93745, 399591, 325610, 412722,
    314849, 302997, 308786, 373476, 240410, 266274, 363847, 375234, 384544]
private theorem eq19c450 : m19c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat := [9949]
private theorem eq20 : m19 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [9949]
private theorem eq21 : m19 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, 1, -3) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [9949]
private theorem eq22 : m19 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, 3, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 24 30 m22 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [9949]
private theorem eq23 : m19 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, 1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c24c0 : List Nat :=
  [48114, 34330, 93918, 48801, 69658, 78862, 10039, 10084, 27071, 27024, 103093, 63177, 39078,
    94023, 180191, 63167, 69990, 267992, 107034, 64454, 124465, 27245, 66324, 64677, 34764, 69929,
    42936, 247943, 10357, 45788, 157882, 43882, 293180, 53511, 189113, 195802, 104340, 79497,
    169454, 248592, 27374, 178765, 63987, 103199, 39286, 260765, 287327, 303111, 11220, 79598,
    109364, 53635, 254642, 79184, 68364, 79346, 217537, 199514, 129153, 39238, 233566, 80094,
    1625, 1425, 193456, 161277, 70196, 37769, 240978, 68478, 96100, 39401, 11803, 312823, 45831,
    794, 95052, 180270, 388268, 129769, 103360, 1505, 95546, 1045, 1065, 11896, 43836, 115688,
    52916, 378785, 260966, 95027, 80477, 355273, 80240, 330910, 150676, 198333, 282349, 319323,
    205545, 124883, 377297, 139998, 351557, 299113, 66977, 104765, 104613, 988, 221997, 198479,
    236174, 272035, 268237, 111843, 112296, 842, 199608, 104572, 255615, 52711, 11373, 70582,
    11117, 293948, 70907, 163820, 48918, 127401, 71088, 49988, 115921, 260904, 38089, 35231,
    95314, 39880, 163770, 178241, 71141, 280905, 320644, 236099, 71722, 340943, 96349, 68647,
    185849, 169186, 28959, 243985, 201660, 12426, 2122, 29730, 3024, 304040, 104935, 201172,
    136992, 301792, 312849, 73064, 239635, 12596, 277880, 52754, 130346, 208858, 65295, 200075,
    3837, 13543, 36160, 233607, 142853, 261516, 211077, 71129, 101734, 13644, 206321, 348506,
    277926, 67112, 2705, 126072, 163109, 185836, 2061, 82027, 30880, 48960, 268171, 13040, 209500,
    375673, 129170, 2904, 151228, 303155, 302594, 95850, 81401, 379767, 194100, 128845, 243773,
    82419, 150075, 267053, 159138, 143109, 223663, 96651, 272502, 351079, 13437, 95689, 96153,
    255663, 116046, 117360, 12628, 14735, 29452, 228156, 302500, 314951, 80708, 142906, 211738,
    170157, 322488, 206292, 325660, 310865, 95717, 151267, 377324, 272726, 81891, 1984, 340635,
    72919, 81305, 55618, 39987, 299452, 151181, 201114, 101393, 236583, 223605, 261224, 229339,
    54514, 282438, 136709, 286867, 400637, 317605, 291568, 50597, 124966, 169953, 73125, 142316,
    273314, 96686, 270138, 167130, 46901, 282525, 72341, 15102, 117627, 142348, 249587, 84558,
    50705, 56318, 250344, 319474, 4152, 299561, 181402, 55821, 50820, 252878, 16883, 105047,
    281627, 83884, 153464, 85289, 98283, 16152, 382981, 260626, 140562, 153571, 206209, 220449,
    272684, 96184, 2423, 96249, 282721, 378296, 71246, 400865, 170161, 56274, 178938, 13969,
    151197, 73051, 316688, 123689, 272909, 168446, 73183, 229133, 236753, 14362, 152268, 290828,
    43143, 84532, 46926, 112745, 340897, 239865, 72354, 312747, 304462, 178292, 384839, 17944,
    73445, 137232, 139447, 55005, 223390, 73472, 74441, 66553, 198617, 97931, 125282, 97939,
    56364, 105493, 300525, 117705, 117724, 54623, 46208, 65525, 253926, 339840, 140842, 125933,
    142383, 31332, 125966, 201281, 170435, 337621, 132086, 4623, 31484, 41135, 85701, 151844,
    151859, 250511, 239730, 67535, 309134, 3347, 67059, 83729, 300700, 148789, 201375, 230048,
    46608, 144300, 111668, 271652, 236937, 361639, 325759, 29110, 290044, 56476, 36775, 241011,
    271584, 190284, 123842, 226526, 288348, 288243, 85366, 320727, 16047, 31796, 278234, 317812,
    304983, 327353, 36824, 84136, 17577, 137649, 144542, 235509, 68790, 248618, 46230, 233968,
    302568, 363975, 312942, 105247, 153009, 193844, 159595, 5242, 84243, 348739, 354844, 273281,
    130275, 81200, 29801, 40689, 85616, 278135, 303270, 117677, 282666, 402659, 279909, 170059,
    198692]
private theorem eq24c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0, 1, 1)
  c24c0 = m24c0 := by decide +kernel
private noncomputable def c24c450 : List Nat :=
  [116958, 177419, 66574, 311176, 186012, 304807, 4433, 73754, 54654, 150100, 370719, 170896,
    309102, 194223, 72655, 268401, 113317, 36605, 233783, 408418, 248640, 38055, 218075, 309152,
    313002, 273222, 67567, 147504, 273517, 15657, 15676, 15698, 315051, 209336, 83817, 167257,
    138846, 152832, 201383, 280171, 401998, 132406, 271570, 118136, 83930, 397869, 317722, 30422,
    48681, 261845, 62494, 218155, 63798, 67612, 110365, 195441, 124798, 220567, 273264, 30614,
    85574, 356710, 247225, 97294, 130735, 143265, 101454, 97843, 270165, 229085, 55020, 229707,
    376089, 73645, 107476, 389563, 126238, 4709, 31542, 28645, 149295, 30279, 256108, 189921,
    105142, 158352, 421506, 295109, 171302, 415890, 244386, 190616, 305097, 118207, 309279,
    250822, 85985, 305123, 268712, 391285, 125301, 409621, 273870, 190720, 18327, 331749, 383185,
    357233, 273941, 190865, 273980, 262627, 362474, 422541, 421018, 391621, 86325, 410043, 129386,
    256130, 5692, 56629, 422544, 393727, 86374, 343513, 335757, 56668, 322929, 148014, 404101,
    148029, 378942, 18739, 313236, 400984, 320271, 18846, 141193, 105905, 5882, 251083, 107596,
    310779, 374141, 221253, 421600, 56870, 247310, 409973, 359716, 422247, 310354, 254539, 218784,
    335437, 110472, 374683, 106065, 255099, 395126, 395720, 417068, 422568, 381728, 323145,
    288721, 271741, 57266, 64423, 145768, 396870, 334963, 141321, 213763, 407987, 211242, 87307,
    124063, 401135, 207055, 410976, 98805, 389207, 240475, 219019, 57512, 260124, 227893, 356951,
    406711, 221697, 352410, 230761, 146083, 333915, 285079, 227130, 138918, 138158, 245084,
    251491, 245090, 350542, 263445, 422590, 224225, 372287, 66679, 220636, 44415, 408854, 422592,
    172069, 207254, 146254, 296153, 390436, 41572, 379919, 287578, 20511, 309723, 274799, 263530,
    422617, 282160, 312402, 20587, 377855, 32605, 41601, 263578, 302381, 367597, 263602, 176222,
    376423, 87842, 327827, 153753, 389951, 153804, 199311, 224401, 306111, 196886, 312421, 230976,
    391478, 44951, 291788, 228599, 393049, 422624, 57845, 418380, 323592, 153954, 384572, 161073,
    154014, 358305, 191761, 348080, 119268, 367646, 331407, 114315, 88264, 344962, 159770, 293340,
    231134, 289042, 20984, 373853, 154269, 164969, 75425, 379089, 7441, 21217, 21233, 401297,
    191967, 154352, 340435, 21371, 365943, 7519, 7532, 296647, 88645, 386065, 159807, 332586,
    88745, 166540, 254193, 252004, 58463, 391776, 283552, 396983, 58552, 21746, 422651, 418870,
    33040, 159903, 406040, 326045, 378740, 257069, 281743, 368739, 406074, 22050, 368762, 421696,
    231666, 406107, 214690, 421712, 275475, 306604, 173045, 397044, 398946, 345390, 89174, 186954,
    176419, 386807, 89236, 422661, 89283, 348212, 296850, 44492, 194843, 390989, 356741, 108115,
    347184, 371492, 306701, 395386, 162613, 340213, 306768, 59199, 225111, 22429, 51581, 203364,
    412770, 231858, 173418, 409087, 311882, 328450, 399043, 411066, 377381, 89784, 421976, 237938,
    364082, 297041, 240044, 365316, 129584, 186208, 409106, 120650, 128230, 286406, 215392, 47539,
    302830, 109131, 347399, 155513, 90278, 347986, 188941, 297221, 76583, 120841, 248119, 90466,
    23213, 99613, 23296, 110972, 110976, 99621, 393957, 8777, 360898, 8794, 155613, 59633, 276128,
    210309, 375718, 422672, 355078, 332982, 342201, 155681, 192752, 280628, 418998, 47628, 23500,
    342243, 373075, 286447, 163528, 370068, 413307, 422695, 417588, 410385, 373138, 347588,
    199335, 281474, 396217, 292837, 314238, 219488, 281860, 328704, 414490, 319831, 379661,
    395012, 33562, 381429, 307391, 368013, 334303, 393259, 418023, 422709, 381463]
private theorem eq24c450 : m24c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0, 1,
  1) c24c450 = m24c450 := by decide +kernel
private noncomputable def c24c900 : List Nat :=
  [111026, 9415, 68037, 189081, 264761, 422721, 215884, 23825, 222160, 90946, 301212, 69192,
    90996, 405181, 301224, 197385, 91062, 121154, 401561, 246243, 373870, 225346, 276555, 378012,
    227491, 422170, 418318, 361874, 362034, 207758, 121314, 204131, 178909, 422227, 24117, 384166,
    225549, 232372, 422751, 401607, 156465, 227548, 399946, 236254, 350970, 399966, 169079, 60546,
    99918, 186868, 9689, 114730, 374079, 77178, 9712, 77259, 297773, 386383, 350664, 9819, 114746,
    179904, 77376, 77468, 156643, 91680, 321596, 265155, 421497, 252241, 121802, 185051, 342522,
    357317, 134301, 128401, 257791, 377458, 292001, 422759, 124275, 378265, 397312, 240648, 77938,
    326240, 318929, 342738, 384320, 422776, 298029, 265402, 422788, 379359, 254864, 336930,
    278876, 253490, 397374, 257969, 246734, 52111, 226065, 422800, 60787, 265545, 335461, 287880,
    375923, 285913, 382504, 342900, 204618, 255561, 188201, 277306, 281541, 385342, 421886,
    135197, 25608, 277345, 25634, 234727, 406349, 92927, 363636, 387010, 359144, 422822, 308429,
    92946, 413661, 301516, 176705, 377496, 351551, 61151, 34078, 160516, 333493, 25877, 52377,
    62936, 252622, 319165, 419146, 303583, 400253, 388865, 217174, 221032, 277558, 374514, 248548,
    267817, 228946, 337087, 204997, 148958, 277642, 303607, 135921, 135969, 325135, 63047, 363769,
    26224, 236022, 217362, 233451, 26341, 337135, 106902, 422834, 239441, 78579, 211416, 407572,
    415645, 302950, 37493, 61533, 325003, 396376, 26562, 277793, 330166, 239520, 168368]
private theorem eq24c900 : m24c450 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0,
  1, 1) c24c900 = m24 := by decide +kernel
private theorem eq24 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0, 1, 1)
  ((c24c0 ++ c24c450) ++ c24c900) = m24 := (fastChain (fastChain eq24c0 eq24c450) eq24c900)
private noncomputable def c25 : List Nat :=
  [111272, 267834, 60, 66, 26684, 78781, 93929, 127260, 10005, 158, 44568, 106985, 103054, 69835,
    260680, 220087, 69734, 285439, 69771, 279243, 235274, 37669, 301754, 26944, 64648, 161254,
    208509, 108744, 114846, 38929, 293776, 69753, 48518, 94105, 272239, 148650, 64483, 10330,
    52611, 169404, 299006, 43787, 282289, 94847, 10311, 111316, 277817, 193440, 281604, 136217,
    27806, 125578, 63289, 151070, 268034, 27502, 308890, 49725, 851, 293968, 259240, 53775, 10452,
    293194, 317548, 311569, 369526, 160781, 46703, 158404, 34972, 114825, 169505, 80036, 34989,
    260734, 97323, 199776, 197544, 285661, 68224, 205530, 80608, 28332, 44053, 199751, 108872,
    70981, 101631, 150927, 44648, 301785, 403184, 136308, 333725, 64076, 38109, 290019, 140106,
    235294, 67344, 52673, 235407, 28167, 1349, 103519, 300285, 36014, 11839, 43944, 70724, 63321,
    1702, 39650, 260893, 61626, 142743, 303910, 2584, 200133, 348642, 129965, 80570, 139345, 1103,
    193500, 147219, 43682, 196129, 11036, 53749, 266646, 79981, 1799, 27963, 28417, 54191, 197562,
    139074, 82840, 71116, 209465, 299366, 272612, 12902, 351903, 163414, 242942, 14296, 168593,
    229694, 388294, 3253, 200505, 83888, 293837, 294001, 35396, 71513, 150716, 279575, 320590,
    150774, 195351, 49614, 72794, 80452, 49951, 227850, 64932, 39869, 266604, 169239, 46141,
    250140, 288048, 180418, 220794, 271550, 241206, 40661, 205714, 12745, 80772, 116693, 271505,
    54289, 71255, 233619, 243716, 294220, 250288, 55600, 35551, 402249, 74333, 162067, 82353,
    209559, 272843, 378070, 140165, 136796, 16525, 221389, 127862, 73337, 180908, 179095, 193737,
    167445, 131857, 236684, 162195, 73670, 167495, 377571, 112823, 73832, 325053, 113346, 176179,
    315031, 144313, 152861, 260834, 43902, 28506, 68371, 150845, 70957, 11998, 95012, 74287,
    142997, 81673, 127028, 81043, 304160, 103554, 38184, 253739, 270877, 267709, 72805, 35343,
    272737, 151526, 103682, 201202, 81510, 317659, 31094, 71498, 46437, 159182, 116836, 167413,
    44225, 218242, 176075, 341107, 170290, 16535, 16628, 273067, 72402, 137213, 83307, 228393,
    258516, 143300, 48629, 211999, 226667, 126149, 125899, 44263, 127642, 189850, 222955, 83458,
    294581, 3169, 130827, 344123, 31288, 288314, 317703, 322784, 250383, 50963, 161982, 209233,
    126016, 190204, 311639, 44900, 55251, 143460, 5590, 300660, 280149, 144149, 288124, 209306,
    132232, 132255, 310260, 83787, 115166, 244277, 43283, 138827, 309209, 36714, 393432, 178205,
    171031, 416290, 112845, 51153, 212694, 325250, 210793, 396621, 416796, 144801, 182116, 305263,
    248993, 422848, 234052, 316042, 86575, 209812, 332016, 133691, 357567, 145960, 118673, 368951,
    119069, 288908, 127999, 413187, 229176, 422873, 275034, 391752, 258747, 367628, 301008,
    296493, 219244, 422885, 422899, 214444, 322111, 393116, 332421, 67778, 336089, 110754, 313741,
    21328, 365927, 346945, 7625, 7704, 269208, 306446, 394691, 336203, 401387, 332629, 291111,
    180083, 119696, 187440, 178994, 22044, 348100, 383934, 409020, 336306, 292997, 356136, 129624,
    349960, 249372, 265449, 355124, 149723, 292072, 69214, 252406, 318984, 377042, 207878, 233010,
    265791, 414908, 314711, 422485, 394102, 142616, 93046, 330988, 227662, 207931, 334189]
private theorem eq25 : m24 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, -1, 3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [9949]
private theorem eq26 : m25 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -1, 7) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9949]
private theorem eq27 : m25 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -3, 5) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [9949]
private theorem eq28 : m25 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -1, 5) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 24 30 m28 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [48164, 205420, 310425, 63067, 53429, 27222, 325, 516, 34513, 34410, 311016, 136226, 69705,
    94198, 129733, 78980, 79117, 106960, 272351, 94408, 232, 70456, 409793, 53614, 346699, 293907,
    243535, 163701, 125673, 229294, 69908, 38853, 79166, 193352, 45814, 10503, 115568, 316922,
    104429, 61750, 287245, 42642, 63683, 35109, 189127, 26769, 26854, 26974, 260950, 39843,
    112548, 63303, 127412, 70359, 107298, 205906, 81682, 211757, 200977, 346247, 14646, 69954,
    125625, 290990, 180332, 205698, 293890, 272429, 116113, 30772, 206249, 209452, 35319, 327187,
    198199, 104876, 130461, 233705, 140710, 84614, 282697, 72454, 4264, 46990, 280419, 218399,
    197727, 181507, 18046, 31590, 351673, 4914, 170528, 212781, 15976, 327431, 391448, 396742,
    282850, 18766, 383623, 256486, 148297, 119050, 214216, 380559, 296606, 259860, 333992, 422913,
    134425, 253455, 217043, 93298, 61245, 389713]
private theorem eq29 : m25 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -3, 7) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [111274, 266309, 37521, 26684, 48164, 78781, 93929, 26702, 43554, 34340, 127363, 45725, 100820,
    220087, 26944, 104055, 78875, 301754, 27222, 34513, 285439, 69834, 69705, 107787, 103083,
    37669, 26974, 226448, 38929, 79166, 69730, 43677, 53392, 114846, 10385, 64483, 34472, 516,
    232, 10256, 26854, 61583, 382, 26769, 38882, 79123, 52581, 243503, 69954, 106960, 136217,
    26711, 340519, 27792, 129451, 1130, 53921, 27170, 268034, 267656, 100958, 282289, 79266,
    11484, 10820, 46701, 115892, 180303, 53775, 27118, 147121, 100971, 27396, 115541, 128514,
    53594, 129719, 45814, 49381, 140026, 859, 317548, 268158, 311569, 80059, 109356, 284627,
    95177, 53614, 34730, 64670, 104443, 35109, 208703, 10273, 68243, 379751, 28167, 103488, 70724,
    220358, 142761, 267635, 229037, 34989, 126951, 280765, 1539, 71513, 293907, 320576, 1774,
    70981, 95509, 127412, 187051, 1239, 104219, 79682, 95467, 30690, 35188, 80570, 150749, 279575,
    28341, 147219, 101577, 108872, 72795, 53749, 299013, 375425, 54846, 288175, 81987, 54343,
    280317, 1355, 43902, 129965, 64160, 28322, 11998, 70969, 63265, 310438, 63321, 64932, 3724,
    71050, 267850, 29360, 375263, 304153, 3897, 30845, 209083, 163168, 130461, 137022, 286215,
    270915, 31094, 102084, 337635, 126189, 35896, 28506, 150716, 61708, 266639, 96124, 35985,
    28096, 293025, 94610, 49614, 28719, 286163, 130090, 260094, 189313, 253739, 282421, 166989,
    39949, 320612, 13211, 310893, 286673, 40774, 96712, 268346, 115045, 116888, 102078, 65385,
    43158, 304773, 83384, 83411, 97919, 255904, 236911, 181151, 98266, 279419, 51246, 31933, 5223,
    53788, 68371, 70811, 151066, 29306, 53911, 147432, 29321, 112580, 288048, 220794, 112599,
    197562, 139074, 38184, 30806, 140074, 229403, 12374, 45468, 272810, 73011, 312895, 136722,
    233705, 61909, 242299, 17822, 13300, 130178, 381194, 82466, 161566, 360503, 95949, 116836,
    299534, 221389, 322613, 278111, 340919, 72402, 164559, 304439, 197635, 140708, 50763, 42916,
    48629, 116940, 282697, 261627, 83458, 72454, 83524, 16758, 222400, 98023, 236706, 167495,
    67038, 113202, 291034, 50976, 139488, 67048, 151882, 17088, 131028, 30167, 31524, 255830,
    222076, 164322, 105716, 315109, 181507, 110268, 4914, 374451, 41211, 399640, 17301, 109910,
    208531, 17412, 132529, 164734, 206758, 15976, 140525, 126354, 16074, 132662, 206144, 139546,
    302667, 124771, 302674, 299309, 98373, 260104, 5057, 85500, 132742, 295087, 170601, 350943,
    66626, 340683, 262420, 199273, 313194, 273842, 422932, 102430, 396765, 325828, 419724, 282930,
    310941, 372166, 422132, 369157, 398315, 251390, 383769, 191430, 57772, 6875, 422958, 283248,
    417865, 368951, 421677, 74780, 164849, 293158, 75057, 98996, 214335, 119362, 359884, 313706,
    275160, 177110, 245411, 88493, 409550, 416084, 335296, 21328, 380601, 380618, 388038, 21675,
    336203, 291111, 259860, 68955, 333992, 21956, 384642, 381077, 422913, 383934, 345334, 318445,
    106394, 365304, 176905, 183883, 8160, 106461, 385261, 146338, 277007, 330123, 422967, 265449,
    92328, 238751, 226035, 420353, 217043, 25914, 135647, 37408, 135681, 61245, 243107, 234981,
    136029, 100522, 363846, 142717]
private theorem eq30 : m24 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, -3, 1) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [267834, 69607, 9976, 66, 100774, 26838, 53429, 205443, 78980, 161254, 293776, 125578, 260680,
    94105, 10324, 69771, 66349, 43700, 220331, 39029, 279243, 10311, 148644, 125625, 310151,
    277817, 236143, 44053, 272351, 43787, 293194, 35396, 97323, 196129, 199751, 28417, 235294,
    222547, 180386, 250140, 97447, 348642, 44240, 325250, 136308, 293837, 260834, 61750, 103519,
    80608, 1099, 43682, 290019, 1663, 74287, 1702, 1799, 167013, 266604, 104498, 3749, 46265,
    253901, 170684, 271550, 241206, 286922, 116689, 402249, 74333, 272843, 242427, 341107, 16535,
    73337, 179095, 273067, 388294, 344123, 317703, 110182, 319416, 343450, 175841, 416290, 30412,
    210793, 230195, 419888, 133691, 312730, 179136, 127999, 411828, 153848, 414227, 360604,
    306575, 349960]
private theorem eq31 : m30 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -5, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [48101, 298910, 69607, 34396, 66936, 160729, 43606, 66778, 10002, 94010, 26838, 10324, 27613,
    34641, 139305, 78980, 53429, 48155, 115417, 66349, 94105, 358, 220331, 123129, 210882, 268222,
    140313, 49623, 199751, 101103, 180386, 3749, 250140, 74323, 272843, 136902, 45218, 11672,
    35947, 290019, 125774, 1663, 150764, 46265, 180533, 149143, 3869, 46281, 304024, 169752,
    402381, 338250, 130787, 82641, 29172, 322243, 335669, 97126, 311675, 131365, 131503, 112901,
    396085, 382754, 134133, 350704, 342613, 345686, 257876, 422983, 284512, 373476]
private theorem eq32 : m30 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -7, 1) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [69607, 9976, 298910, 34396, 205443, 66936, 43606, 160729, 161254, 94105, 48155, 139305, 66349,
    169409, 293641, 358, 27613, 94010, 198494, 34641, 269886, 180208, 1366, 272408, 279243, 43787,
    220331, 258487, 272265, 268222, 101103, 124528, 42906, 136308, 80608, 49623, 199751, 208820,
    279285, 180386, 3749, 250140, 158974, 368886, 272843, 44240, 31954, 260834, 68494, 266862,
    294027, 161418, 35947, 103519, 168458, 36014, 163881, 1702, 1799, 167013, 46265, 271550,
    149143, 3869, 325017, 71217, 303936, 44135, 170198, 84414, 341107, 317106, 388294, 82641,
    143991, 50200, 309058, 211143, 31717, 29172, 309232, 325250, 85401, 73953, 131365, 124563,
    112901, 290956, 110615, 219144, 411828, 153848, 360604, 192273, 264216, 418446, 350704,
    314522, 42353, 422983, 373476]
private theorem eq33 : m30 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -5, 1) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 24 30 m33 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [48101, 267834, 21, 53429, 43606, 279243, 26838, 10324, 66, 69771, 157828, 48155, 66778, 34641,
    94281, 293776, 148644, 34396, 10002, 52611, 43787, 293194, 10311, 260834, 49623, 266604, 998,
    222547, 250140, 325250, 61750, 35396, 268222, 45218, 11672, 35947, 80608, 168458, 199751,
    36014, 124525, 63303, 11525, 167013, 180386, 253901, 286922, 74323, 169752, 272843, 143300,
    317703, 3472, 310260, 175841, 416290, 30412, 230195, 148814, 345686, 257876]
private theorem eq34 : m30 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -7, 3) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [111274, 69607, 9976, 315673, 78781, 48164, 93929, 285439, 205443, 66936, 78873, 34513, 160729,
    301754, 53392, 260680, 37669, 161254, 232, 79162, 49274, 38929, 158, 279243, 61583, 43787,
    69753, 69771, 107813, 43677, 103083, 26711, 94105, 66349, 169404, 129719, 243503, 27170,
    10330, 382, 125563, 125578, 516, 271407, 43700, 222016, 115892, 272408, 108884, 79123, 220331,
    268034, 293194, 147135, 859, 311569, 64483, 100971, 79266, 333727, 64695, 45814, 369010,
    268158, 115391, 95177, 46701, 301785, 126951, 163042, 998, 142761, 142776, 169413, 79248,
    44053, 28341, 1130, 293837, 80608, 101631, 235294, 53986, 266639, 291514, 151070, 49933,
    95679, 136308, 260834, 294001, 103519, 293907, 1587, 320590, 124599, 36014, 35109, 286163,
    282415, 80570, 70957, 101086, 300285, 101103, 167013, 311097, 29306, 187051, 46265, 189313,
    116655, 200056, 271550, 170118, 197562, 139074, 97400, 205714, 270877, 3897, 28612, 310178,
    348642, 54343, 50135, 220512, 221389, 125987, 3253, 73845, 129965, 1539, 11998, 70811, 158927,
    1702, 64932, 1239, 142997, 193519, 380106, 260094, 170684, 180345, 30806, 286922, 116689,
    2584, 126976, 39949, 163850, 12902, 240961, 272810, 282119, 170198, 272843, 233705, 299232,
    158650, 13300, 31058, 82466, 31094, 218242, 168593, 16525, 277970, 44240, 116888, 180908,
    228393, 337635, 72454, 255904, 344123, 167495, 67038, 84792, 139486, 313119, 319416, 17301,
    343450, 278038, 17412, 55429, 273607, 193828, 158872, 141051, 201512, 31954, 108109, 266862,
    68371, 150845, 63289, 310438, 1799, 44811, 147432, 3749, 244200, 29321, 312866, 180776,
    112599, 253739, 12374, 82862, 250654, 250237, 54289, 233619, 127424, 272737, 35547, 402249,
    140165, 330799, 159182, 116836, 111877, 300437, 340966, 212216, 294539, 16535, 17875, 83155,
    303249, 82561, 290911, 340919, 102051, 16628, 72402, 137213, 65385, 198602, 127464, 388294,
    40233, 286977, 74411, 116940, 304474, 222955, 83458, 162221, 130827, 300652, 67211, 305038,
    15340, 137318, 201252, 46490, 367389, 4671, 159434, 67048, 311639, 280419, 151882, 229969,
    309058, 187143, 153416, 109895, 178201, 152861, 171031, 56492, 416290, 109045, 303208, 164734,
    15976, 111687, 303303, 84069, 30412, 56194, 325250, 139544, 210793, 3576, 124771, 73953,
    139198, 17607, 152039, 82773, 85500, 200677, 132742, 179963, 5223, 97213, 149400, 316196,
    262515, 422932, 295286, 262617, 396742, 416796, 212981, 111955, 343502, 213130, 295374,
    282930, 268921, 322992, 317936, 320284, 98704, 293132, 133691, 404255, 224125, 335999, 263248,
    283192, 327762, 146212, 332218, 182765, 102496, 210057, 134019, 110615, 234276, 162463,
    423005, 43395, 355845, 230970, 153848, 293158, 419772, 393116, 275118, 414227, 296515, 127184,
    323788, 67778, 336089, 411412, 21209, 253315, 67862, 21342, 321530, 115312, 214594, 381077,
    231545, 421958, 423017, 224957, 227355, 418349, 356108, 264097, 275595, 264216, 75858, 245727,
    407311, 257210, 176905, 411050, 8160, 8228, 403412, 89587, 194857, 385261, 356787, 408209,
    413341, 92224, 387981, 355124, 42353, 345797, 252406, 411746, 216943, 298505, 300049, 258234,
    279057, 234894, 135664, 395526, 142655, 204837]
private theorem eq35 : m24 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, -1, 1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat := [9949]
private theorem eq36 : m35 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -1, 3) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [26587, 266309, 26702, 43554, 60, 26684, 94249, 220087, 127363, 63974, 45725, 199453, 114846,
    104055, 27012, 107787, 26769, 293641, 317548, 258487, 53921, 161299, 220358, 104219, 243528,
    69730, 69834, 282289, 38882, 124528, 80207, 61690, 210751, 180208, 70497, 108872, 208243,
    267635, 69705, 136217, 26974, 280307, 28322, 279285, 208703, 3853, 376003, 280765, 49381,
    80485, 68494, 140026, 72795, 299013, 71036, 74287, 375263, 111572, 304164, 308908, 38184,
    158974, 54846, 14378, 229694, 325053, 31717, 79682, 64670, 1355, 43902, 290988, 46121, 104443,
    168458, 294037, 1774, 63265, 29278, 11839, 70724, 70981, 151028, 48957, 5309, 3724, 29360,
    375425, 140219, 220794, 392629, 303910, 80774, 3909, 104814, 45468, 71217, 320073, 196161,
    125729, 17822, 211556, 270915, 341107, 378835, 278111, 73337, 181017, 140857, 188519, 50200,
    374451, 399640, 85276, 279419, 200617, 302667, 62005, 5057, 248073, 170601, 190568, 262303,
    124807, 348705, 288411, 391448, 383769, 32484, 32526, 191510, 421677, 339713, 359884, 313706,
    275160, 177110, 88493, 355945, 369312, 380601, 380619, 384642, 422913, 383934, 421741, 345334,
    318445, 192273, 275776, 365304, 135681, 243107]
private theorem eq37 : m35 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -3, 1) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [9949]
private theorem eq38 : m35 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -1, 1) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 24 30 m38 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [267834, 66, 266309, 26702, 60, 26684, 43554, 220087, 148644, 27271, 114846, 235274, 26944,
    45725, 208509, 10311, 69705, 104055, 48518, 293776, 106985, 27502, 320145, 53614, 310159,
    317548, 205379, 282289, 272239, 277817, 129805, 69834, 259240, 308890, 39029, 26974, 61690,
    280307, 49381, 1355, 1103, 108872, 1663, 61626, 61750, 28332, 147219, 43682, 196129, 199751,
    208243, 28417, 142743, 270915, 101970, 229694, 131857, 325053, 69954, 43902, 71513, 28506,
    61708, 97323, 150749, 46121, 104443, 96124, 150774, 290019, 63265, 11839, 70724, 72795, 74287,
    266604, 109356, 407602, 250140, 288048, 127028, 220794, 304160, 303910, 38184, 206274, 3853,
    236495, 97447, 3909, 45460, 272612, 408405, 243716, 74333, 13211, 82353, 161566, 176075,
    136796, 341107, 50667, 378835, 278111, 73337, 179095, 273067, 102084, 189812, 189860, 162248,
    159328, 317703, 188519, 18030, 399640, 175841, 279419, 200617, 396621, 313194, 391448, 144789,
    102430, 419888, 305263, 383623, 322987, 86575, 394534, 341615, 127999, 332421, 409550, 380601,
    384642, 306575, 348100, 422913, 383934, 318445, 292997, 349960, 37408, 279129]
private theorem eq39 : m35 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -3, 3) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [111274, 267834, 52536, 266309, 66, 78781, 26684, 48164, 93929, 34410, 37521, 26702, 43554,
    34340, 100774, 27222, 69771, 10311, 301754, 26944, 220087, 311016, 53429, 285439, 226448,
    26974, 79166, 148644, 53392, 104055, 69705, 279243, 114846, 78980, 69730, 38929, 26838, 64483,
    516, 52611, 26854, 43787, 34513, 79117, 106960, 277817, 243503, 69954, 193440, 150359, 27792,
    10503, 232, 379751, 27718, 268158, 180303, 53775, 229294, 268034, 317548, 282289, 61583,
    125625, 293194, 35109, 70981, 197544, 26769, 129719, 68243, 34730, 46701, 859, 104499, 109356,
    284627, 136217, 272239, 293776, 53614, 27396, 52673, 97323, 293907, 158404, 169505, 34989,
    222547, 68224, 45814, 136308, 150735, 279575, 28341, 1799, 129805, 104429, 35396, 35188,
    80542, 1539, 80608, 80515, 1099, 101577, 151070, 199751, 36014, 272351, 1663, 53749, 63303,
    63321, 293837, 95467, 61750, 35421, 103519, 287245, 28332, 38109, 104443, 1130, 147219, 43682,
    150774, 290019, 63265, 108872, 70724, 39650, 150927, 127412, 28417, 97447, 130461, 244219,
    102084, 56108, 17401, 260834, 129965, 64174, 35896, 71513, 28506, 49578, 150749, 49614, 95509,
    28719, 64934, 11525, 167013, 260893, 266604, 193519, 250140, 29360, 288048, 197562, 241206,
    139074, 211757, 200977, 272612, 300581, 402249, 300615, 233705, 137022, 335599, 31094, 95949,
    44240, 179095, 102078, 229927, 237124, 255904, 221206, 4250, 369547, 41211, 181151, 416290,
    279419, 62442, 325250, 43902, 11672, 150716, 53788, 38960, 193500, 266639, 96124, 147421,
    196129, 1702, 29306, 3724, 71050, 147432, 211584, 253901, 127028, 30806, 253739, 80772,
    116689, 163090, 12902, 54343, 74333, 73011, 163168, 151526, 169752, 130178, 161566, 242427,
    46437, 300437, 218242, 341107, 273028, 115045, 16535, 73337, 284768, 16582, 340919, 273067,
    72402, 258516, 143300, 43158, 140710, 84614, 42916, 48629, 211999, 319383, 125899, 127642,
    282697, 261627, 72454, 113192, 262117, 67038, 317703, 50976, 74548, 367389, 30167, 280529,
    143460, 132135, 280149, 385191, 218399, 315031, 36648, 310260, 181507, 18046, 115166, 261728,
    138827, 4914, 393432, 399640, 343450, 178205, 109910, 175841, 83888, 273684, 211141, 132529,
    255978, 15976, 206778, 30412, 206144, 317856, 273716, 221511, 313194, 282817, 113764, 419888,
    144980, 310941, 383623, 234052, 316042, 369157, 318039, 423034, 148297, 341615, 411828,
    153848, 98996, 172450, 41741, 21501, 154479, 357396, 202803, 336203, 291111, 259860, 333992,
    384642, 178994, 22044, 319768, 348100, 422913, 231652, 126780, 342613, 349960, 280245, 422967,
    149723, 217043, 142616, 93031, 135647, 61245, 135796, 382907, 334189]
private theorem eq40 : m24 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-4, -3, 3) (0, 1, 1) c40
  = m40 := by decide +kernel
private noncomputable def c41 : List Nat :=
  [127260, 60, 10005, 235274, 260680, 208509, 125578, 103054, 37669, 108744, 42548, 69908, 115576,
    284623, 272429, 243535, 299006, 193352, 48518, 205530, 63683, 107298, 157951, 260734, 281561,
    80570, 139345, 39843, 320590, 95138, 80036, 259240, 409793, 142997, 260094, 67344, 180908,
    388294, 98260, 235407, 44053, 95012, 49725, 293890, 235294, 271550, 189693, 209452, 320461,
    158527, 162067, 299463, 164253, 137036, 136796, 167445, 348682, 181469, 5527, 55251, 300660,
    162011, 170528, 210793, 413417, 295179, 305167, 387588, 288815, 280861, 312768, 119050,
    214216, 229176, 341716, 254220, 347070, 249372, 292072, 265791, 414908, 258234, 308589]
private theorem eq41 : m40 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -5, 7) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [48101, 21, 260680, 103083, 10324, 78875, 43606, 37669, 108744, 100958, 27118, 49381, 104219,
    34472, 38882, 61708, 80570, 320576, 1774, 1239, 220358, 409793, 357476, 137036, 79123, 64670,
    267656, 30690, 45218, 68371, 70969, 124525, 299013, 49956, 126951, 260094, 375263, 30772,
    3897, 38359, 13300, 270915, 236826, 50763, 67048, 170528, 210793, 259789, 171546, 423040,
    419724, 322987, 148814, 315964, 257876, 292072, 291242, 135681]
private theorem eq42 : m40 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -7, 5) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [21, 127363, 235274, 60, 260680, 103083, 10324, 94105, 208509, 125578, 205443, 108744, 37669,
    258416, 142761, 100958, 193352, 79123, 49381, 48518, 260734, 205530, 64670, 80570, 320576,
    1774, 1239, 80036, 409793, 142997, 30772, 388294, 235407, 28167, 1355, 68371, 44053, 286163,
    126951, 260094, 170684, 61849, 271550, 3897, 166989, 45468, 54289, 162067, 272843, 13300,
    270915, 189812, 344150, 55251, 374451, 175824, 164734, 210793, 254220, 249372, 292072, 265791]
private theorem eq43 : m40 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -5, 5) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 24 30 m43 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [48101, 21, 260680, 235274, 10324, 268010, 37669, 284623, 100958, 108744, 281561, 243535, 27118,
    49381, 300231, 64076, 45218, 320576, 409793, 64670, 30690, 70969, 95138, 63683, 95012, 49725,
    124525, 293890, 49956, 260094, 189693, 320461, 103682, 38359, 137036, 236826, 189812, 181469,
    5527, 170528, 98260, 210793, 259789, 86244, 171546, 387588, 415965, 148814, 292072, 265791]
private theorem eq44 : m40 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-8, -7, 7) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R04.flagTab = true := by decide +kernel

private theorem done1 : Certified 23 29 dirs23 dirs29 (2,1,4) (-2,1,1) (0,1,1) R04.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq1
    sp1
private theorem done4 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-1,-1) (0,1,1) R04.union m3 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-3,-3) (0,1,1) R04.union m3 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-1,-3) (0,1,1) R04.union m3 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-3,-1) (0,1,1) R04.union m3 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq7
    sp7
private theorem done3 : Certified 23 29 dirs23 dirs29 (2,1,4) (-4,-1,-1) (0,1,1) R04.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-5,-5) (0,1,1) R04.union m8 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-7,-7) (0,1,1) R04.union m8 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-5,-7) (0,1,1) R04.union m8 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-7,-5) (0,1,1) R04.union m8 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq12
    sp12
private theorem done8 : Certified 23 29 dirs23 dirs29 (2,1,4) (-4,-3,-3) (0,1,1) R04.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done13 : Certified 23 29 dirs23 dirs29 (2,1,4) (-4,-1,-3) (0,1,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done15 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-5,-1) (0,1,1) R04.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-7,-3) (0,1,1) R04.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done17 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-5,-3) (0,1,1) R04.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq17
    sp17
private theorem done18 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-7,-1) (0,1,1) R04.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done14 : Certified 23 29 dirs23 dirs29 (2,1,4) (-4,-3,-1) (0,1,1) R04.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done18
private theorem done2 : Certified 23 29 dirs23 dirs29 (2,1,4) (-2,-1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8
    done13 done14
private theorem done20 : Certified 23 29 dirs23 dirs29 (2,1,4) (-4,3,-1) (0,1,1) R04.union m19 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (2,1,4) (-4,1,-3) (0,1,1) R04.union m19 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done22 : Certified 23 29 dirs23 dirs29 (2,1,4) (-4,3,-3) (0,1,1) R04.union m19 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq22
    sp22
private theorem done23 : Certified 23 29 dirs23 dirs29 (2,1,4) (-4,1,-1) (0,1,1) R04.union m19 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq23
    sp23
private theorem done19 : Certified 23 29 dirs23 dirs29 (2,1,4) (-2,1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done21
    done22 done23
private theorem done26 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-1,7) (0,1,1) R04.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-3,5) (0,1,1) R04.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done28 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-1,5) (0,1,1) R04.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq28
    sp28
private theorem done29 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-3,7) (0,1,1) R04.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done25 : Certified 23 29 dirs23 dirs29 (2,1,4) (-4,-1,3) (0,1,1) R04.union m24 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-5,3) (0,1,1) R04.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-7,1) (0,1,1) R04.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done33 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-5,1) (0,1,1) R04.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq33
    sp33
private theorem done34 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-7,3) (0,1,1) R04.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done30 : Certified 23 29 dirs23 dirs29 (2,1,4) (-4,-3,1) (0,1,1) R04.union m24 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-1,3) (0,1,1) R04.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-3,1) (0,1,1) R04.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done38 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-1,1) (0,1,1) R04.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq38
    sp38
private theorem done39 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-3,3) (0,1,1) R04.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done35 : Certified 23 29 dirs23 dirs29 (2,1,4) (-4,-1,1) (0,1,1) R04.union m24 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-5,7) (0,1,1) R04.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-7,5) (0,1,1) R04.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done43 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-5,5) (0,1,1) R04.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq43
    sp43
private theorem done44 : Certified 23 29 dirs23 dirs29 (2,1,4) (-8,-7,7) (0,1,1) R04.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq44
    sp44
private theorem done40 : Certified 23 29 dirs23 dirs29 (2,1,4) (-4,-3,3) (0,1,1) R04.union m24 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done24 : Certified 23 29 dirs23 dirs29 (2,1,4) (-2,-1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq24 done25 done30
    done35 done40
private theorem done0 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,0,0) (0,1,1) R04.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2
    done19 done24

theorem complete : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,0,0) (0,1,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo8.R04.NegX
